r"""
Standalone Pure-Math Zero-SAT Verifier for Conjecture D at N = 18, (e_1, e_2) = (10, 5)
======================================================================================

Verifies every computational component of N = 18, (10, 5) (paper/paper_conjd.tex,
Proposition 5.8) using ONLY the
Python standard library, exact finite-field arithmetic over GF(2^16) and GF(32),
strict precision-tracked Laurent series arithmetic (with explicit exactness tag
end=None, no finite sentinel threshold), zero SAT solvers, zero assert statements,
zero floating-point math (integer time.monotonic_ns() used solely for runtime logging), and
zero division operators in executable code.

Sections:
  0.0  Field primitivity, raw-mul cross-checks, 0**k rejection, Laurent exactness tests,
       and finite spot-checks of 50x50 B^{(3)}_{18, L}|_{P_{9, 4}} vs 66x66 B_{18, L},
       plus entry-for-entry Seidel-switching and arc-reversal invariance.
  1.1  Finite precision-tracked Laurent spot-checks of Prop. 5.8, Step 1 (exact eps^{-10}
       1-coalesce limit onto 50x50 M^{(1)}_{18, L}).
  1.2  Finite precision-tracked Laurent spot-checks of Prop. 5.8, Step 1 (exact two-scale
       t^{122} a_r^{-20} a_p^{-82} 1-peel factorization onto Prop. 5.6, N = 15, (8, 4)).
  1.3  Finite-field spot-checks across ALL 54 4-part partitions of 15 (12 win / 42 fail)
       + exact closed-form eps^{-12} 4-rainbow-triple + non-monochrome U_3 Laurent
       formula V_4^{-2} (sum_{u in U_3 \cap T_1} lam_u^{(U_3)}) prod(q_k^2 det C_k)
       on ALL 12/12 winning partitions.
  2.0  Exact arithmetic verification of the 4 Case-2 boundary partitions of 15,
       independent brute-force cross-checks of 1-swap/2-swap/Case-1 prefilter logic,
       and non-vacuity check on explicit H_9-free T_4[R_5^3, C_3] (50x50 GF(32) certified).
  2.1  Case 1: Self-contained re-enumeration of all 2,724 H_8-free 17-tournaments
       (390 from T_5[C_3^5]+2 [both orders of the two added vertices] + 2,334 from the
       6 boundary partitions of Prop. 5.7, N = 17, (10, 4)), explicit verified 136-arc
       switching+relabeling+reversal witnesses mapping all 2,724 leaves onto 28 canonical
       classes, and exhaustive scan of all 28 * 2^16 = 1,835,008 1-extensions -> 180
       H_9-free 18-tournament leaves, EVERY leaf directly certified via 50x50 GF(32)
       B*B^{-1}=I_50.
  2.2  Case 2: Exhaustive AC-3 + MRV enumeration of the 4 ranked boundary partitions
       (2,3,3,7) < (2,2,4,7) < (1,3,4,7) < (0,4,4,7) -> 2,906 H_9-free 18-tournament
       leaves, EVERY leaf directly certified via 50x50 GF(32) B*B^{-1}=I_50 (zero
       deduplication, zero caching; 3,086 / 3,086 total leaves certified!).

Usage:
  python3 -B -O -W error verifiers/verify_conjd_n18_105_pure.py
"""

import random
import sys
import time


def fail(msg):
    raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def fmt_elapsed_ns(dt_ns):
    sec, rem = divmod(dt_ns, 1000000000)
    cs, _ = divmod(rem, 10000000)
    return f"{sec}.{cs:02d}s"


def sample_range_int(rng, lo, hi, k):
    n = hi - lo
    if k < 0 or k > n:
        fail("Invalid sample_range_int parameters")
    result = [0] * k
    setsize = 21
    if k > 5:
        power = 1
        while power < 3 * k:
            power *= 4
        setsize += power
    if n <= setsize:
        pool = list(range(lo, hi))
        for i in range(k):
            j = rng.randrange(n - i)
            result[i] = pool[j]
            pool[j] = pool[n - i - 1]
    else:
        selected = set()
        selected_add = selected.add
        for i in range(k):
            j = rng.randrange(n)
            while j in selected:
                j = rng.randrange(n)
            selected_add(j)
            result[i] = lo + j
    return result


# =============================================================================
# Section 0A: Exact Finite Fields GF(2^16) (0x1100b) and GF(32) (0x25)
# =============================================================================
GF16_POLY = 0x1100B  # x^16 + x^12 + x^3 + x + 1 (primitive over GF(2))
GF16_EXP = [0] * 131072
GF16_LOG = [0] * 65536


def _init_gf16():
    x = 1
    for i in range(65535):
        GF16_EXP[i] = x
        GF16_EXP[i + 65535] = x
        GF16_LOG[x] = i
        x <<= 1
        if x & 0x10000:
            x ^= GF16_POLY


_init_gf16()


def gf16_raw_mul(a, b):
    res = 0
    x = a
    y = b
    while y:
        if y & 1:
            res ^= x
        y >>= 1
        x <<= 1
        if x & 0x10000:
            x ^= GF16_POLY
    return res


def gf16_mul(a, b):
    if a == 0 or b == 0:
        return 0
    return GF16_EXP[GF16_LOG[a] + GF16_LOG[b]]


def gf16_inv(a):
    if a == 0:
        raise ZeroDivisionError("Inverse of zero in GF(2^16)")
    return GF16_EXP[65535 - GF16_LOG[a]]


def gf16_pow(a, k):
    if a == 0:
        if k <= 0:
            raise ZeroDivisionError(f"0**{k} is undefined in GF(2^16)")
        return 0
    if k == 0:
        return 1
    e = (GF16_LOG[a] * k) % 65535
    return GF16_EXP[e]


def gf16_det(mat):
    n = len(mat)
    A = [row[:] for row in mat]
    det = 1
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv == -1:
            return 0
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        det = gf16_mul(det, pv)
        inv_pv = gf16_inv(pv)
        rc = A[col]
        for r in range(col + 1, n):
            v = A[r][col]
            if v != 0:
                fac = gf16_mul(v, inv_pv)
                rr = A[r]
                for c in range(col, n):
                    if rc[c] != 0:
                        rr[c] ^= gf16_mul(fac, rc[c])
    return det


def lagrange_weights_gf16(ws):
    n = len(ws)
    out = []
    for i in range(n):
        prod = 1
        wi = ws[i]
        for j in range(n):
            if i != j:
                d = wi ^ ws[j]
                if d == 0:
                    fail("Duplicate points in lagrange_weights_gf16")
                prod = gf16_mul(prod, d)
        out.append(gf16_inv(prod))
    return out


GF32_POLY = 0x25  # x^5 + x^2 + 1 (primitive over GF(2))
GF32_MUL = [[0] * 32 for _ in range(32)]
GF32_INV = [0] * 32


def gf32_raw_mul(a, b):
    res = 0
    x = a
    y = b
    while y:
        if y & 1:
            res ^= x
        y >>= 1
        x <<= 1
        if x & 0x20:
            x ^= GF32_POLY
    return res


def _init_gf32():
    for a in range(32):
        for b in range(32):
            GF32_MUL[a][b] = gf32_raw_mul(a, b)
    for a in range(1, 32):
        for b in range(1, 32):
            if GF32_MUL[a][b] == 1:
                GF32_INV[a] = b
                break


_init_gf32()


# =============================================================================
# Section 0B: Strict Precision-Tracked Laurent Series over GF(2^16)
# =============================================================================
# Representation:
#   - None                : exact zero 0
#   - ('ZERO_O', p)       : truncated zero O(t^p) (known 0 strictly below t^p)
#   - (v, coeffs, end)    : sum_{i>=0} coeffs[i] * t^{v+i} + O(t^end) with coeffs[0] != 0;
#                           end is None for an EXACT polynomial/monomial, or an int
#                           satisfying end >= v + len(coeffs) for a truncated series.

def l_norm(v, coeffs, end):
    k = 0
    n = len(coeffs)
    while k < n and coeffs[k] == 0:
        k += 1
    if k == n:
        if end is None:
            return None
        return ("ZERO_O", end)
    if k > 0:
        v += k
        coeffs = coeffs[k:]
    if end is not None:
        max_len = end - v
        if max_len <= 0:
            return ("ZERO_O", end)
        if len(coeffs) > max_len:
            coeffs = coeffs[:max_len]
    while len(coeffs) > 1 and coeffs[-1] == 0:
        coeffs.pop()
    return (v, coeffs, end)


def l_const(c, v=0):
    if c == 0:
        return None
    return (v, [c], None)


def l_zero_o(p):
    return ("ZERO_O", p)


def l_is_zero_o(a):
    return isinstance(a, tuple) and len(a) == 2 and a[0] == "ZERO_O"


def l_add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    za = l_is_zero_o(a)
    zb = l_is_zero_o(b)
    if za and zb:
        return ("ZERO_O", a[1] if a[1] < b[1] else b[1])
    if za:
        p = a[1]
        vb, cb, eb = b
        end = p if (eb is None or p < eb) else eb
        if end <= vb:
            return ("ZERO_O", end)
        return l_norm(vb, cb[:], end)
    if zb:
        p = b[1]
        va, ca, ea = a
        end = p if (ea is None or p < ea) else ea
        if end <= va:
            return ("ZERO_O", end)
        return l_norm(va, ca[:], end)
    va, ca, ea = a
    vb, cb, eb = b
    if ea is None:
        end = eb
    elif eb is None:
        end = ea
    else:
        end = ea if ea < eb else eb
    v = va if va < vb else vb
    hi_a = va + len(ca)
    hi_b = vb + len(cb)
    hi = hi_a if hi_a > hi_b else hi_b
    if end is not None and hi > end:
        hi = end
    if hi <= v:
        if end is None:
            return None
        return ("ZERO_O", end)
    res = [0] * (hi - v)
    off_a = va - v
    lim_a = hi - va
    if lim_a > len(ca):
        lim_a = len(ca)
    for i in range(lim_a):
        res[off_a + i] ^= ca[i]
    off_b = vb - v
    lim_b = hi - vb
    if lim_b > len(cb):
        lim_b = len(cb)
    for i in range(lim_b):
        res[off_b + i] ^= cb[i]
    return l_norm(v, res, end)


def l_mul(a, b, rel_prec=16):
    if a is None or b is None:
        return None
    za = l_is_zero_o(a)
    zb = l_is_zero_o(b)
    if za and zb:
        return ("ZERO_O", a[1] + b[1])
    if za:
        return ("ZERO_O", a[1] + b[0])
    if zb:
        return ("ZERO_O", a[0] + b[1])
    va, ca, ea = a
    vb, cb, eb = b
    v = va + vb
    end = None
    if ea is not None:
        end = ea + vb
    if eb is not None:
        cand = eb + va
        if end is None or cand < end:
            end = cand
    cap = v + rel_prec
    if end is None:
        if len(ca) + len(cb) - 1 > rel_prec:
            end = cap
    else:
        if cap < end:
            end = cap
    if end is None:
        out_len = len(ca) + len(cb) - 1
    else:
        out_len = end - v
        if out_len <= 0:
            return ("ZERO_O", end)
        max_exact = len(ca) + len(cb) - 1
        if out_len > max_exact:
            out_len = max_exact
    res = [0] * out_len
    for i, ai in enumerate(ca):
        if ai == 0 or i >= out_len:
            continue
        lim = out_len - i
        if lim > len(cb):
            lim = len(cb)
        for j in range(lim):
            bj = cb[j]
            if bj != 0:
                res[i + j] ^= gf16_mul(ai, bj)
    return l_norm(v, res, end)


def l_inv(a, rel_prec=16):
    if a is None:
        raise ZeroDivisionError("Inverse of exact zero Laurent series")
    if l_is_zero_o(a):
        fail(f"Ambiguous inverse of truncated zero {a}")
    va, ca, ea = a
    if ea is not None:
        avail = ea - va
        k = avail if avail < rel_prec else rel_prec
    else:
        k = rel_prec
    inv0 = gf16_inv(ca[0])
    res = [0] * k
    res[0] = inv0
    for n in range(1, k):
        s = 0
        lim = n + 1
        if lim > len(ca):
            lim = len(ca)
        for j in range(1, lim):
            cj = ca[j]
            if cj != 0:
                rn = res[n - j]
                if rn != 0:
                    s ^= gf16_mul(cj, rn)
        if s != 0:
            res[n] = gf16_mul(s, inv0)
    return l_norm(-va, res, -va + k)


def l_det(mat, rel_prec=16):
    n = len(mat)
    A = [row[:] for row in mat]
    det = l_const(1, 0)
    for col in range(n):
        piv = -1
        best_v = None
        min_zero_o = None
        for r in range(col, n):
            entry = A[r][col]
            if entry is None:
                continue
            if l_is_zero_o(entry):
                p = entry[1]
                if min_zero_o is None or p < min_zero_o:
                    min_zero_o = p
            else:
                vr = entry[0]
                if best_v is None or vr < best_v:
                    best_v = vr
                    piv = r
        if piv == -1:
            if min_zero_o is not None:
                fail(f"Ambiguous all-O-zero pivot column {col} (min O-prec={min_zero_o})")
            return None
        if min_zero_o is not None and min_zero_o <= best_v:
            fail(f"Ambiguous pivot at column {col}: O(t^{min_zero_o}) vs t^{best_v}")
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        det = l_mul(det, pv, rel_prec=rel_prec)
        inv_pv = l_inv(pv, rel_prec=rel_prec)
        rc = A[col]
        for r in range(col + 1, n):
            entry = A[r][col]
            if entry is None:
                continue
            fac = l_mul(entry, inv_pv, rel_prec=rel_prec)
            rr = A[r]
            rr[col] = None
            for c in range(col + 1, n):
                if rc[c] is not None:
                    rr[c] = l_add(rr[c], l_mul(fac, rc[c], rel_prec=rel_prec))
    return det


# =============================================================================
# Section 0C: Tournament Validation & Bilinear Form Builders
# =============================================================================
def require_tournament_rows(rows, n):
    if len(rows) != n:
        fail(f"Expected {n} rows, got {len(rows)}")
    full = (1 << n) - 1
    for i in range(n):
        ri = rows[i]
        if ri < 0 or ri > full:
            fail(f"Row {i} out of bit range: {ri}")
        if (ri >> i) & 1:
            fail(f"Self-loop at vertex {i}")
    for i in range(n):
        ri = rows[i]
        for j in range(i + 1, n):
            if ((ri >> j) & 1) == ((rows[j] >> i) & 1):
                fail(f"Invalid tournament pair ({i}, {j})")


def build_B3_gf16(n, d1, d2, L, ws):
    lam = lagrange_weights_gf16(ws)
    deg_max = d1 + d2 + 1
    wp = [[1] for _ in range(n)]
    for u in range(n):
        for _ in range(deg_max):
            wp[u].append(gf16_mul(wp[u][-1], ws[u]))
    S = [[0] * deg_max for _ in range(deg_max)]
    for u in range(n):
        for v in range(n):
            if L[u][v] == 0:
                continue
            d = ws[u] ^ ws[v]
            d3 = gf16_mul(gf16_mul(d, d), d)
            wt = gf16_mul(gf16_mul(lam[u], lam[v]), d3)
            for p in range(deg_max):
                c = gf16_mul(wt, wp[u][p])
                Sp = S[p]
                for q in range(deg_max):
                    Sp[q] ^= gf16_mul(c, wp[v][q])
    pairs = [(i, j) for i in range(d1 + 1) for j in range(d2 + 1)]
    return [[S[i1 + j2][j1 + i2] for (i2, j2) in pairs] for (i1, j1) in pairs]


def build_B1_gf16(n, e1, e2, L, ws):
    lam = lagrange_weights_gf16(ws)
    deg_max = e1 + e2 + 1
    wp = [[1] for _ in range(n)]
    for u in range(n):
        for _ in range(deg_max):
            wp[u].append(gf16_mul(wp[u][-1], ws[u]))
    S = [[0] * deg_max for _ in range(deg_max)]
    for u in range(n):
        for v in range(n):
            if L[u][v] == 0:
                continue
            d = ws[u] ^ ws[v]
            wt = gf16_mul(gf16_mul(lam[u], lam[v]), d)
            for p in range(deg_max):
                c = gf16_mul(wt, wp[u][p])
                Sp = S[p]
                for q in range(deg_max):
                    Sp[q] ^= gf16_mul(c, wp[v][q])
    pairs = [(i, j) for i in range(e1 + 1) for j in range(e2 + 1)]
    return [[S[i1 + j2][j1 + i2] for (i2, j2) in pairs] for (i1, j1) in pairs]


def hankel_rect_gf16(ws, lam, subset, n_rows, n_cols):
    M = [[0] * n_cols for _ in range(n_rows)]
    deg = n_rows + n_cols - 1
    for q in subset:
        w = ws[q]
        v = lam[q]
        pows = [v]
        for _ in range(deg - 1):
            pows.append(gf16_mul(pows[-1], w))
        for r in range(n_rows):
            Mr = M[r]
            for c in range(n_cols):
                Mr[c] ^= pows[r + c]
    return M


def run_section_0():
    print("=== Section 0: Field Primitivity, Laurent Regression & Bridge Invariance ===")
    # 1. Exact primitivity of GF16_POLY (order 65535 = 3 * 5 * 17 * 257):
    if gf16_pow(2, 65535) != 1:
        fail("GF(2^16) generator power 65535 != 1")
    for exp_sub in (21845, 13107, 3855, 255):
        if gf16_pow(2, exp_sub) == 1:
            fail(f"GF(2^16) generator has order dividing {exp_sub}")
    # Raw-mul cross-check & 0**k (k <= 0) rejection:
    rng = random.Random(181050)
    for _ in range(256):
        a = rng.randrange(65536)
        b = rng.randrange(65536)
        if gf16_mul(a, b) != gf16_raw_mul(a, b):
            fail(f"GF(2^16) table/raw mismatch at ({a}, {b})")
        if a != 0 and gf16_mul(a, gf16_inv(a)) != 1:
            fail(f"GF(2^16) inverse mismatch at {a}")
    for bad_k in (0, -1, -7):
        threw = False
        try:
            gf16_pow(0, bad_k)
        except ZeroDivisionError:
            threw = True
        if not threw:
            fail(f"gf16_pow(0, {bad_k}) did not raise ZeroDivisionError")

    # 2. Exact primitivity & full table cross-check of GF(32) (order 31, prime):
    g32 = 1
    for _ in range(31):
        g32 = gf32_raw_mul(g32, 2)
    if g32 != 1 or gf32_raw_mul(1, 2) == 1:
        fail("GF(32) generator primitivity check failed")
    for a in range(32):
        for b in range(32):
            if GF32_MUL[a][b] != gf32_raw_mul(a, b):
                fail(f"GF(32) mul mismatch at ({a}, {b})")
    for a in range(1, 32):
        if GF32_MUL[a][GF32_INV[a]] != 1:
            fail(f"GF(32) inv mismatch at {a}")

    # 3. Strict Laurent exactness-tag regression (including large P):
    for big_p in (10**9, 10**12):
        z1 = l_add(l_zero_o(big_p), l_const(1, 0))
        z2 = l_add(z1, l_const(1, 0))
        if z2 != ("ZERO_O", big_p):
            fail(f"Laurent exactness regression failed at P={big_p}: got {z2}")
    if l_mul(l_zero_o(10), l_const(5, 3)) != ("ZERO_O", 13):
        fail("Laurent ZERO_O * monomial regression failed")
    if l_add(l_const(7, 2), l_const(7, 2)) is not None:
        fail("Exact Laurent cancellation did not produce None")
    amb_threw = False
    try:
        l_det([[l_zero_o(3), l_const(1, 0)], [l_const(1, 3), l_const(1, 0)]], rel_prec=8)
    except RuntimeError:
        amb_threw = True
    if not amb_threw:
        fail("l_det failed to reject ambiguous O(t^3) vs t^3 pivot")

    # 4. Finite spot-check of 50x50 B^{(3)}_{18,L}|_{P_{9,4}} vs 66x66 B_{18,L}|_{P_{10,5}}
    #    plus entry-for-entry Seidel-switching & arc-reversal invariance:
    ws = sample_range_int(rng, 100, 60000, 18)
    L = [[0] * 18 for _ in range(18)]
    for i in range(18):
        for j in range(i + 1, 18):
            b = rng.randrange(2)
            L[i][j] = b
            L[j][i] = 1 - b
    B3 = build_B3_gf16(18, 9, 4, L, ws)
    if len(B3) != 50:
        fail("B3 dimension != 50")
    for i in range(50):
        if B3[i][i] != 0:
            fail(f"B3 diagonal nonzero at {i}")
        for j in range(i + 1, 50):
            if B3[i][j] != B3[j][i]:
                fail(f"B3 not symmetric at ({i}, {j})")
    d50 = gf16_det(B3)
    B1 = build_B1_gf16(18, 10, 5, L, ws)
    d66 = gf16_det(B1)
    if d50 == 0 or d66 == 0:
        fail(f"Bridge spot-check degenerate: det50={d50}, det66={d66}")
    # 5 random Seidel switches:
    for sw_idx in range(5):
        mask = rng.randrange(1, 1 << 18)
        Ls = [[0] * 18 for _ in range(18)]
        for i in range(18):
            si = (mask >> i) & 1
            for j in range(18):
                if i != j:
                    Ls[i][j] = L[i][j] ^ si ^ ((mask >> j) & 1)
        if build_B3_gf16(18, 9, 4, Ls, ws) != B3:
            fail(f"Seidel switching invariance failed on trial {sw_idx}")
    # Arc reversal:
    Lop = [[1 - L[i][j] if i != j else 0 for j in range(18)] for i in range(18)]
    if build_B3_gf16(18, 9, 4, Lop, ws) != B3:
        fail("Arc-reversal invariance failed on B3")
    print(f"  0.0 PASS: GF(2^16)/GF(32) primitive, Laurent exactness OK, det50={hex(d50)}, det66={hex(d66)}, 5 switches + reversal EXACT!")


# =============================================================================
# Section 1.1 & 1.2: Finite Laurent Spot-Checks of 1-Coalesce & Two-Scale 1-Peel
# =============================================================================
def build_M1_18_gf16(L, wVrem):
    # Vrem = [0, 2, 3, ..., 17] (size 17), coalesced a = 1 -> r = 0
    Vrem = [0] + list(range(2, 18))
    lam = lagrange_weights_gf16(wVrem)
    wp = [[1] for _ in range(17)]
    for u in range(17):
        for _ in range(15):
            wp[u].append(gf16_mul(wp[u][-1], wVrem[u]))
    pairs = [(i, j) for i in range(9) for j in range(5)]  # 45
    M = [[0] * 50 for _ in range(50)]
    for ui in range(17):
        u = Vrem[ui]
        for vi in range(17):
            v = Vrem[vi]
            if L[u][v] == 0:
                continue
            d = wVrem[ui] ^ wVrem[vi]
            d3 = gf16_mul(gf16_mul(d, d), d)
            wt = gf16_mul(gf16_mul(lam[ui], lam[vi]), d3)
            for ri, (i1, j1) in enumerate(pairs):
                v1 = gf16_mul(wt, gf16_mul(wp[ui][i1], wp[vi][j1]))
                for ci, (i2, j2) in enumerate(pairs):
                    M[ri][ci] ^= gf16_mul(v1, gf16_mul(wp[vi][i2], wp[ui][j2]))
    for ui in range(1, 17):
        u = Vrem[ui]
        if L[u][1] == L[u][0]:
            continue
        d = wVrem[ui] ^ wVrem[0]
        d3 = gf16_mul(gf16_mul(d, d), d)
        wt = gf16_mul(lam[ui], d3)
        for ri, (i1, j1) in enumerate(pairs):
            b3 = gf16_mul(wt, wp[0][j1])
            for m in range(5):
                val = gf16_mul(b3, wp[ui][i1 + m])
                M[ri][45 + m] ^= val
                M[45 + m][ri] ^= val
    return M


def build_B3_18_1coal_laurent(L, wVrem, alp, rel_prec=10):
    ws = [l_const(wVrem[0], 0), l_add(l_const(wVrem[0], 0), l_const(alp, 1))] + [
        l_const(x, 0) for x in wVrem[1:]
    ]
    lam = []
    for i in range(18):
        p = l_const(1, 0)
        for j in range(18):
            if i != j:
                p = l_mul(p, l_add(ws[i], ws[j]), rel_prec=rel_prec)
        lam.append(l_inv(p, rel_prec=rel_prec))
    wp = [[l_const(1, 0)] for _ in range(18)]
    for u in range(18):
        for _ in range(15):
            wp[u].append(l_mul(wp[u][-1], ws[u], rel_prec=rel_prec))
    S = [[None] * 15 for _ in range(15)]
    for u in range(18):
        for v in range(18):
            if L[u][v] == 0:
                continue
            d = l_add(ws[u], ws[v])
            d3 = l_mul(l_mul(d, d, rel_prec=rel_prec), d, rel_prec=rel_prec)
            wt = l_mul(l_mul(lam[u], lam[v], rel_prec=rel_prec), d3, rel_prec=rel_prec)
            for p in range(15):
                c = l_mul(wt, wp[u][p], rel_prec=rel_prec)
                for q in range(15):
                    S[p][q] = l_add(S[p][q], l_mul(c, wp[v][q], rel_prec=rel_prec))
    pairs = [(i, j) for i in range(10) for j in range(5)]  # 50
    B = [[S[i1 + j2][j1 + i2] for (i2, j2) in pairs] for (i1, j1) in pairs]
    return l_det(B, rel_prec=rel_prec)


def build_M1_18_peel_laurent(L, wR, ar, ap, rel_prec=40):
    Vrem = [0, 2] + list(range(3, 18))
    ws = [l_const(ar, -2), l_const(ap, -1)] + [l_const(x, 0) for x in wR]
    lam = []
    for i in range(17):
        p = l_const(1, 0)
        for j in range(17):
            if i != j:
                p = l_mul(p, l_add(ws[i], ws[j]), rel_prec=rel_prec)
        lam.append(l_inv(p, rel_prec=rel_prec))
    wp = [[l_const(1, 0)] for _ in range(17)]
    for u in range(17):
        for _ in range(15):
            wp[u].append(l_mul(wp[u][-1], ws[u], rel_prec=rel_prec))
    pairs = [(i, j) for i in range(9) for j in range(5)]  # 45
    M = [[None] * 50 for _ in range(50)]
    for ui in range(17):
        u = Vrem[ui]
        for vi in range(17):
            v = Vrem[vi]
            if L[u][v] == 0:
                continue
            d = l_add(ws[ui], ws[vi])
            d3 = l_mul(l_mul(d, d, rel_prec=rel_prec), d, rel_prec=rel_prec)
            wt = l_mul(l_mul(lam[ui], lam[vi], rel_prec=rel_prec), d3, rel_prec=rel_prec)
            for ri, (i1, j1) in enumerate(pairs):
                v1 = l_mul(wt, l_mul(wp[ui][i1], wp[vi][j1], rel_prec=rel_prec), rel_prec=rel_prec)
                for ci, (i2, j2) in enumerate(pairs):
                    M[ri][ci] = l_add(
                        M[ri][ci],
                        l_mul(v1, l_mul(wp[vi][i2], wp[ui][j2], rel_prec=rel_prec), rel_prec=rel_prec),
                    )
    for ui in range(1, 17):
        u = Vrem[ui]
        if L[u][1] == L[u][0]:
            continue
        d = l_add(ws[ui], ws[0])
        d3 = l_mul(l_mul(d, d, rel_prec=rel_prec), d, rel_prec=rel_prec)
        wt = l_mul(lam[ui], d3, rel_prec=rel_prec)
        for ri, (i1, j1) in enumerate(pairs):
            b3 = l_mul(wt, wp[0][j1], rel_prec=rel_prec)
            for m in range(5):
                val = l_mul(b3, wp[ui][i1 + m], rel_prec=rel_prec)
                M[ri][45 + m] = l_add(M[ri][45 + m], val)
                M[45 + m][ri] = l_add(M[45 + m][ri], val)
    return l_det(M, rel_prec=rel_prec)


def run_section_1_1_and_1_2():
    print("\n=== Sections 1.1 & 1.2: Finite Laurent Spot-Checks of 1-Coalesce & Two-Scale 1-Peel ===")
    rng = random.Random(18105)
    wVrem = sample_range_int(rng, 100, 60000, 17)
    L0 = [[0] * 18 for _ in range(18)]
    for i in range(18):
        for j in range(i + 1, 18):
            b = rng.randrange(2)
            L0[i][j] = b
            L0[j][i] = 1 - b

    # Section 1.1 (two seeded trials with distinct alpha):
    lam_r17 = lagrange_weights_gf16(wVrem)[0]
    for tr, alp in enumerate((13, 29)):
        L = [row[:] for row in L0]
        if tr == 1:
            for i in range(2, 18):
                for j in range(i + 1, 18):
                    b = rng.randrange(2)
                    L[i][j] = b
                    L[j][i] = 1 - b
        d_M1 = gf16_det(build_M1_18_gf16(L, wVrem))
        d_coal = build_B3_18_1coal_laurent(L, wVrem, alp, rel_prec=10)
        pred11 = gf16_mul(gf16_pow(gf16_mul(lam_r17, gf16_inv(alp)), 10), d_M1)
        if d_coal is None or l_is_zero_o(d_coal) or d_coal[0] != -10 or d_coal[1][0] != pred11 or pred11 == 0:
            fail(f"Prop. 5.8 Step 1 (1-coalesce) mismatch on trial {tr}: got {d_coal}, pred (-10, {hex(pred11)})")
        print(f"  1.1 trial {tr} (alp={alp}): eps^{d_coal[0]} * {hex(d_coal[1][0])} == pred EXACT!")

    # Section 1.2 (two seeded trials with distinct (ar, ap)):
    wR = wVrem[2:]
    lamR = lagrange_weights_gf16(wR)
    for tr, (ar, ap) in enumerate(((19, 37), (73, 101))):
        L = [row[:] for row in L0]
        if tr == 1:
            for i in range(3, 18):
                for j in range(i + 1, 18):
                    b = rng.randrange(2)
                    L[i][j] = b
                    L[j][i] = 1 - b
        LR = [[L[3 + i][3 + j] for j in range(15)] for i in range(15)]
        d_B15 = gf16_det(build_B3_gf16(15, 7, 3, LR, wR))
        T1 = [i for i in range(15) if L[3 + i][1] != L[3 + i][0]]
        Tp = [i for i in range(15) if L[3 + i][2] != L[3 + i][0]]
        H9 = [
            hankel_rect_gf16(wR, lamR, T1, 9, 5)[r] + hankel_rect_gf16(wR, lamR, Tp, 9, 4)[r]
            for r in range(9)
        ]
        d_H9 = gf16_det(H9)
        d_peel = build_M1_18_peel_laurent(L, wR, ar, ap, rel_prec=40)
        pred12 = gf16_mul(
            gf16_mul(gf16_inv(gf16_mul(gf16_pow(ar, 20), gf16_pow(ap, 82))), gf16_mul(d_H9, d_H9)),
            d_B15,
        )
        if d_peel is None or l_is_zero_o(d_peel) or d_peel[0] != 122 or d_peel[1][0] != pred12 or pred12 == 0:
            fail(f"Prop. 5.8 Step 1 (1-peel) mismatch on trial {tr}: got {d_peel}, pred (122, {hex(pred12)})")
        print(f"  1.2 trial {tr} (ar={ar}, ap={ap}): t^{d_peel[0]} * {hex(d_peel[1][0])} == pred EXACT!")


# =============================================================================
# Section 1.3: All 54 4-Part Partitions of 15 & Exact U_3 + 4-Rainbow eps^{-12}
# =============================================================================
def is_H9_win_15(a, b, c, d):
    if a > b:
        a, b = b, a
    if c > d:
        c, d = d, c
    if a > c:
        a, c = c, a
    if b > d:
        b, d = d, b
    if b > c:
        b, c = c, b
    return d <= 6 and (a + b) >= 4


def run_section_1_3():
    print("\n=== Section 1.3: All 54 4-Part Partitions of 15 & Exact U_3 + 4-Rainbow eps^-12 ===")
    rng = random.Random(181053)
    wR = sample_range_int(rng, 100, 60000, 15)
    lamR = lagrange_weights_gf16(wR)
    win_parts = []
    fail_parts = []
    ord_dep = []
    for c0 in range(16):
        for c1 in range(c0, 16 - c0):
            for c2 in range(c1, 16 - c0 - c1):
                c3 = 15 - c0 - c1 - c2
                if c3 < c2:
                    continue
                atoms = [
                    list(range(0, c0)),
                    list(range(c0, c0 + c1)),
                    list(range(c0 + c1, c0 + c1 + c2)),
                    list(range(c0 + c1 + c2, 15)),
                ]
                bips = [atoms[0] + atoms[1], atoms[0] + atoms[2], atoms[0] + atoms[3]]
                any_nz = False
                all_nz = True
                for i in range(3):
                    for j in range(3):
                        if i == j:
                            continue
                        H9 = [
                            hankel_rect_gf16(wR, lamR, bips[i], 9, 5)[r]
                            + hankel_rect_gf16(wR, lamR, bips[j], 9, 4)[r]
                            for r in range(9)
                        ]
                        if gf16_det(H9) != 0:
                            any_nz = True
                        else:
                            all_nz = False
                pred = is_H9_win_15(c0, c1, c2, c3)
                if any_nz != pred:
                    fail(f"H_9 IFF mismatch on {(c0, c1, c2, c3)}: any_nz={any_nz}, pred={pred}")
                if pred:
                    win_parts.append((c0, c1, c2, c3))
                    if not all_nz:
                        ord_dep.append((c0, c1, c2, c3))
                else:
                    fail_parts.append((c0, c1, c2, c3))
    if len(win_parts) != 12 or len(fail_parts) != 42:
        fail(f"Expected 12 win / 42 fail partitions of 15, got {len(win_parts)} / {len(fail_parts)}")
    if ord_dep != [(0, 4, 5, 6), (1, 3, 5, 6), (2, 2, 5, 6)]:
        fail(f"Unexpected order-dependent partitions: {ord_dep}")

    # Exact closed-form eps^{-12} specialization on ALL 12 winning partitions of 15:
    # T_1 = A_1 U A_3, T_p = A_0 U A_1 (so |T_1| = c_1+c_3 >= 5 and |T_p| = c_0+c_1 >= 4 ALWAYS!).
    z4 = sample_range_int(rng, 100, 10000, 4)
    u3 = sample_range_int(rng, 10001, 20000, 3)
    y_offs = sample_range_int(rng, 20001, 50000, 12)
    V4 = 1
    for i in range(4):
        for j in range(i + 1, 4):
            V4 = gf16_mul(V4, z4[i] ^ z4[j])
    V4_inv2 = gf16_inv(gf16_mul(V4, V4))
    lam_u3 = lagrange_weights_gf16(u3)
    q_sq = []
    for k in range(4):
        Dk = 1
        for ell in range(4):
            if ell != k:
                Dk = gf16_mul(Dk, z4[k] ^ z4[ell])
        Ek = 1
        for wu in u3:
            Ek = gf16_mul(Ek, z4[k] ^ wu)
        qk = gf16_inv(gf16_mul(Dk, Ek))
        q_sq.append(gf16_mul(qk, qk))

    for part in win_parts:
        # Select U_3 (size 3) covering excess e_a = max(0, c_a - 4) and non-monochrome on T_1 = {1, 3}:
        u = [c - 4 if c > 4 else 0 for c in part]
        if u[0] + u[2] == 0:
            u[2] += 1
        if u[1] + u[3] == 0:
            u[3] += 1
        while sum(u) < 3:
            for a in (3, 2, 1, 0):
                if u[a] < part[a]:
                    u[a] += 1
                    break
        rem = [part[a] - u[a] for a in range(4)]
        if sum(u) != 3 or max(rem) > 4 or (u[0] + u[2]) == 0 or (u[1] + u[3]) == 0:
            fail(f"Invalid U_3 choice on {part}: u={u}, rem={rem}")
        u_atoms = [a for a in range(4) for _ in range(u[a])]
        clusters = []
        for _ in range(4):
            order = sorted(range(4), key=lambda a: rem[a], reverse=True)
            tri = order[:3]
            for a in tri:
                if rem[a] <= 0:
                    fail(f"Rainbow packing failed on {part}")
                rem[a] -= 1
            clusters.append(tri)
        if any(x != 0 for x in rem):
            fail(f"Nonzero remainder after rainbow packing on {part}: {rem}")
        ws_L = []
        atom_of = []
        u3_sum = 0
        for j, a in enumerate(u_atoms):
            if a in (1, 3):
                u3_sum ^= lam_u3[j]
        if u3_sum == 0:
            fail(f"U_3 sum vanished on {part}")
        pred = gf16_mul(V4_inv2, u3_sum)
        for ci, tri in enumerate(clusters):
            ys = y_offs[3 * ci : 3 * ci + 3]
            ll = lagrange_weights_gf16(ys)
            c00 = c01 = c10 = c11 = 0
            for j, a in enumerate(tri):
                ws_L.append(l_add(l_const(z4[ci], 0), l_const(ys[j], 1)))
                atom_of.append(a)
                if a in (1, 3):
                    c00 ^= ll[j]
                    c10 ^= gf16_mul(ll[j], ys[j])
                if a in (0, 1):
                    c01 ^= ll[j]
                    c11 ^= gf16_mul(ll[j], ys[j])
            detC = gf16_mul(c00, c11) ^ gf16_mul(c01, c10)
            if detC == 0:
                fail(f"det(C_k) == 0 on {part}, cluster {ci}")
            pred = gf16_mul(pred, gf16_mul(q_sq[ci], detC))
        for j, a in enumerate(u_atoms):
            ws_L.append(l_const(u3[j], 0))
            atom_of.append(a)
        if tuple(atom_of.count(a) for a in range(4)) != part:
            fail(f"Atom count mismatch on {part}")
        lam_L = []
        for i in range(15):
            p = l_const(1, 0)
            for j in range(15):
                if i != j:
                    p = l_mul(p, l_add(ws_L[i], ws_L[j]), rel_prec=10)
            lam_L.append(l_inv(p, rel_prec=10))
        H9_L = [[None] * 9 for _ in range(9)]
        for q in range(15):
            pows = [lam_L[q]]
            for _ in range(13):
                pows.append(l_mul(pows[-1], ws_L[q], rel_prec=10))
            if atom_of[q] in (1, 3):
                for r in range(9):
                    for m in range(5):
                        H9_L[r][m] = l_add(H9_L[r][m], pows[r + m])
            if atom_of[q] in (0, 1):
                for r in range(9):
                    for m in range(4):
                        H9_L[r][5 + m] = l_add(H9_L[r][5 + m], pows[r + m])
        dH = l_det(H9_L, rel_prec=10)
        if dH is None or l_is_zero_o(dH) or dH[0] != -12 or dH[1][0] != pred or pred == 0:
            fail(f"Prop. 5.8 Step 2 eps^-12 mismatch on {part}: got {dH}, pred (-12, {hex(pred)})")
    print(f"  1.3 PASS: All 54 partitions (12 win / 42 fail, 3 order-dep) + ALL 12/12 exact U_3 eps^-12 formulas EXACT!")


# =============================================================================
# Section 2A: Exact 50x50 GF(32) B * B^{-1} = I_50 Certifier (Every Leaf!)
# =============================================================================
WS32_CANDS = (
    list(range(18)),
    list(range(1, 19)),
    list(range(2, 20)),
    [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 1, 3],
    [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 0, 2],
    [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 1, 4, 7, 10, 13, 16, 19],
)
WS32_PRE = []
for _ws in WS32_CANDS:
    if len(set(_ws)) != 18:
        fail("Duplicate GF(32) points")
    _lam = []
    for _i in range(18):
        _p = 1
        for _j in range(18):
            if _i != _j:
                _p = GF32_MUL[_p][_ws[_i] ^ _ws[_j]]
        _lam.append(GF32_INV[_p])
    _wp = [[1] for _ in range(18)]
    for _u in range(18):
        for _ in range(14):
            _wp[_u].append(GF32_MUL[_wp[_u][-1]][_ws[_u]])
    _wt = [[0] * 18 for _ in range(18)]
    for _u in range(18):
        for _v in range(18):
            if _u != _v:
                _d = _ws[_u] ^ _ws[_v]
                _d3 = GF32_MUL[GF32_MUL[_d][_d]][_d]
                _wt[_u][_v] = GF32_MUL[GF32_MUL[_lam[_u]][_lam[_v]]][_d3]
    WS32_PRE.append((_wp, _wt))

PAIRS50 = [(i, j) for i in range(10) for j in range(5)]


def certify_leaf_50_gf32_strict(rows18):
    """Validate 18-tournament and directly certify non-singularity of 50x50 B^{(3)}_{18,L}|_{P_{9,4}}
    over GF(32) via Gauss-Jordan inversion AND full 2,500-entry matrix multiplication B * B^{-1} == I_50.
    """
    require_tournament_rows(rows18, 18)
    for ci, (wp, wt_uv) in enumerate(WS32_PRE):
        S = [[0] * 14 for _ in range(14)]
        for u in range(18):
            ru = rows18[u]
            wpu = wp[u]
            wtu = wt_uv[u]
            for v in range(18):
                if not ((ru >> v) & 1):
                    continue
                wt = wtu[v]
                wpv = wp[v]
                for p in range(14):
                    c = GF32_MUL[wt][wpu[p]]
                    Sp = S[p]
                    mc = GF32_MUL[c]
                    for q in range(14):
                        Sp[q] ^= mc[wpv[q]]
        B = [[S[i1 + j2][j1 + i2] for (i2, j2) in PAIRS50] for (i1, j1) in PAIRS50]
        A = [B[i][:] + [1 if i == j else 0 for j in range(50)] for i in range(50)]
        ok = True
        for col in range(50):
            piv = -1
            for r in range(col, 50):
                if A[r][col] != 0:
                    piv = r
                    break
            if piv == -1:
                ok = False
                break
            if piv != col:
                A[col], A[piv] = A[piv], A[col]
            mul_inv = GF32_MUL[GF32_INV[A[col][col]]]
            rc = A[col]
            for j in range(col, 100):
                rc[j] = mul_inv[rc[j]]
            for r in range(50):
                if r != col and A[r][col] != 0:
                    rr = A[r]
                    mf = GF32_MUL[rr[col]]
                    for j in range(col, 100):
                        if rc[j]:
                            rr[j] ^= mf[rc[j]]
        if not ok:
            continue
        Binv = [A[i][50:] for i in range(50)]
        # Full 2,500-entry verification B * Binv == I_50:
        for i in range(50):
            Bi = B[i]
            acc = [0] * 50
            for k in range(50):
                bik = Bi[k]
                if bik == 0:
                    continue
                mk = GF32_MUL[bik]
                bk = Binv[k]
                for j in range(50):
                    v = bk[j]
                    if v:
                        acc[j] ^= mk[v]
            for j in range(50):
                if acc[j] != (1 if i == j else 0):
                    fail(f"50x50 B * B^{-1} != I_50 at ({i}, {j}) on point set {ci}")
        return ci
    fail("50x50 GF(32) certification failed on all candidate point sets!")


def is_H9_free_18(rows18):
    FULL = (1 << 18) - 1
    for a in range(18):
        ra = rows18[a]
        for b in range(a + 1, 18):
            rb = rows18[b]
            dab = ra ^ rb
            for c in range(b + 1, 18):
                rc = rows18[c]
                dac = ra ^ rc
                m = FULL ^ ((1 << a) | (1 << b) | (1 << c))
                if is_H9_win_15(
                    (m & ~dab & ~dac).bit_count(),
                    (m & ~dab & dac).bit_count(),
                    (m & dab & ~dac).bit_count(),
                    (m & dab & dac).bit_count(),
                ):
                    return False
    return True


# =============================================================================
# Section 2.0: Exact Arithmetic, Table Cross-Checks & Non-Vacuity
# =============================================================================
PARTS_ORD_15 = ((2, 3, 3, 7), (2, 2, 4, 7), (1, 3, 4, 7), (0, 4, 4, 7))
PART_RANK_15 = {p: i for i, p in enumerate(PARTS_ORD_15)}

# 4 internal tournaments on S_0 = {0, 1, 2} with 0 -> 1 (by global arc-reversal symmetry):
S0_4 = []
for _t in range(4):
    _adj = [[0] * 3 for _ in range(3)]
    _b02 = (_t >> 0) & 1
    _b12 = (_t >> 1) & 1
    _adj[0][1] = 1
    _adj[1][0] = 0
    _adj[0][2] = _b02
    _adj[2][0] = 1 - _b02
    _adj[1][2] = _b12
    _adj[2][1] = 1 - _b12
    S0_4.append(_adj)


def kills_part_15(a, b, c, d, my_idx):
    if a > b:
        a, b = b, a
    if c > d:
        c, d = d, c
    if a > c:
        a, c = c, a
    if b > d:
        b, d = d, b
    if b > c:
        b, c = c, b
    if d <= 6 and (a + b) >= 4:
        return True
    if d == 7 and (a + b) >= 4:
        return PART_RANK_15[(a, b, c, d)] < my_idx
    return False


def build_win13_table(my_idx):
    WIN13 = [0] * 4096
    for c0 in range(14):
        for c1 in range(14 - c0):
            for c2 in range(14 - c0 - c1):
                c3 = 13 - c0 - c1 - c2
                mask = 0
                for i in range(4):
                    for j in range(4):
                        d = [c0, c1, c2, c3]
                        d[i] += 1
                        d[j] += 1
                        if kills_part_15(d[0], d[1], d[2], d[3], my_idx):
                            mask |= 1 << (i * 4 + j)
                WIN13[(c0 << 8) | (c1 << 4) | c2] = mask
    return WIN13


def run_section_2_0():
    print("\n=== Section 2.0: Boundary Arithmetic, Table Cross-Checks & Non-Vacuity ===")
    # 1. Exact arithmetic derivation of the 4 Case-2 boundary partitions of 15:
    boundary = set()
    for b0 in range(15):
        for b1 in range(b0, 15 - b0):
            for b2 in range(b1, 15 - b0 - b1):
                b3 = 14 - b0 - b1 - b2
                if b3 < b2:
                    continue
                if b3 <= 6 and (b0 + b1) >= 4:
                    for add_idx in range(4):
                        cc = [b0, b1, b2, b3]
                        cc[add_idx] += 1
                        cc.sort()
                        if not is_H9_win_15(cc[0], cc[1], cc[2], cc[3]):
                            boundary.add(tuple(cc))
    if boundary != set(PARTS_ORD_15):
        fail(f"Case-2 boundary mismatch: got {sorted(boundary)}")

    # 2. Independent brute-force cross-check of 1-swap ok4 and 2-swap WIN13 tables (500 random):
    rng = random.Random(1810520)
    FULL15 = (1 << 15) - 1
    FULL18 = (1 << 18) - 1
    for my_idx in range(4):
        WIN13 = build_win13_table(my_idx)
        for _ in range(125):
            r18 = [0] * 18
            for i in range(18):
                for j in range(i + 1, 18):
                    if rng.randrange(2):
                        r18[i] |= 1 << j
                    else:
                        r18[j] |= 1 << i
            # Normalize 15 -> R (by switching R) and 15 -> 16 (by arc reversal + switching R):
            for u in range(15):
                if not ((r18[15] >> u) & 1):
                    for v in range(18):
                        if v != u:
                            r18[u] ^= 1 << v
                            r18[v] ^= 1 << u
            if not ((r18[15] >> 16) & 1):
                r18 = [FULL18 ^ (1 << u) ^ r18[u] for u in range(18)]
                for u in range(15):
                    for v in range(15, 18):
                        r18[u] ^= 1 << v
                        r18[v] ^= 1 << u
            if (r18[15] & FULL15) != FULL15 or not ((r18[15] >> 16) & 1):
                fail("Section 2.0 normalizer did not achieve 15 -> R and 15 -> 16")
            # Determine t in 0..3 for S_0 = {15, 16, 17}:
            t_actual = (((r18[15] >> 17) & 1) << 0) | (((r18[16] >> 17) & 1) << 1)
            rs = [r18[15] & FULL15, r18[16] & FULL15, r18[17] & FULL15]
            # Check 1-swap at vertex p=0:
            p = 0
            m = r18[p] & FULL15
            m14 = FULL15 ^ (1 << p)
            for sa, sb, sc in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):
                dab = rs[sa] ^ rs[sb]
                dap = (rs[sa] & m14) ^ m
                b0 = (m14 & ~dab & ~dap).bit_count()
                b1 = (m14 & ~dab & dap).bit_count()
                b2 = (m14 & dab & ~dap).bit_count()
                b3 = (m14 & dab & dap).bit_count()
                adj = S0_4[t_actual]
                pat = ((adj[sc][sa] ^ adj[sc][sb]) << 1) | (adj[sc][sa] ^ ((rs[sc] >> p) & 1))
                cc = [b0, b1, b2, b3]
                cc[pat] += 1
                fast_kill = kills_part_15(cc[0], cc[1], cc[2], cc[3], my_idx)
                # Direct brute-force on triple {15+sa, 15+sb, p}:
                va, vb, vc = 15 + sa, 15 + sb, p
                ext = FULL18 ^ ((1 << va) | (1 << vb) | (1 << vc))
                d1 = r18[va] ^ r18[vb]
                d2 = r18[va] ^ r18[vc]
                brute_kill = kills_part_15(
                    (ext & ~d1 & ~d2).bit_count(),
                    (ext & ~d1 & d2).bit_count(),
                    (ext & d1 & ~d2).bit_count(),
                    (ext & d1 & d2).bit_count(),
                    my_idx,
                )
                if fast_kill != brute_kill:
                    fail(f"1-swap cross-check mismatch on my_idx={my_idx}")
            # Check 2-swap at (u=0, v=1):
            u, v = 0, 1
            mu = r18[u] & FULL15
            mv = r18[v] & FULL15
            m13 = FULL15 ^ ((1 << u) | (1 << v))
            duv = mu ^ mv
            m13_0 = m13 & ~duv
            m13_1 = m13 & duv
            for sa, sb, sc in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):
                dsu = rs[sa] ^ mu
                w16 = WIN13[
                    ((m13_0 & ~dsu).bit_count() << 8)
                    | ((m13_1 & ~dsu).bit_count() << 4)
                    | (m13_0 & dsu).bit_count()
                ]
                lsbu = (rs[sb] >> u) & 1
                lsbv = (rs[sb] >> v) & 1
                lscu = (rs[sc] >> u) & 1
                lscv = (rs[sc] >> v) & 1
                adj = S0_4[t_actual]
                p_sb = ((adj[sb][sa] ^ lsbu) << 1) | (lsbu ^ lsbv)
                p_sc = ((adj[sc][sa] ^ lscu) << 1) | (lscu ^ lscv)
                fast_kill2 = bool((w16 >> (p_sb * 4 + p_sc)) & 1)
                va, vb, vc = 15 + sa, u, v
                ext = FULL18 ^ ((1 << va) | (1 << vb) | (1 << vc))
                d1 = r18[va] ^ r18[vb]
                d2 = r18[va] ^ r18[vc]
                brute_kill2 = kills_part_15(
                    (ext & ~d1 & ~d2).bit_count(),
                    (ext & ~d1 & d2).bit_count(),
                    (ext & d1 & ~d2).bit_count(),
                    (ext & d1 & d2).bit_count(),
                    my_idx,
                )
                if fast_kill2 != brute_kill2:
                    fail(f"2-swap WIN13 cross-check mismatch on my_idx={my_idx}")

    # 3. Non-vacuity check on explicit H_9-free T_4[R_5^3, C_3] (blow-up of T_4 by 3 regular 5-tournaments + C_3):
    # Blocks: {0..4}, {5..9}, {10..14} (each R_5: i -> i+1, i+2 mod 5), {15..17} (C_3: 0->1->2->0);
    # between blocks: earlier block beats later block!
    rows_nv = [0] * 18
    blocks = (list(range(0, 5)), list(range(5, 10)), list(range(10, 15)), list(range(15, 18)))
    for bi, B in enumerate(blocks):
        k = len(B)
        for ii in range(k):
            for jj in range(k):
                if ii != jj:
                    diff = (jj - ii) % k
                    if (k == 5 and diff in (1, 2)) or (k == 3 and diff == 1):
                        rows_nv[B[ii]] |= 1 << B[jj]
        for bj in range(bi + 1, 4):
            for u in B:
                for v in blocks[bj]:
                    rows_nv[u] |= 1 << v
    require_tournament_rows(rows_nv, 18)
    if not is_H9_free_18(rows_nv):
        fail("Non-vacuity witness T_4[R_5^3, C_3] is not H_9-free!")
    ci_nv = certify_leaf_50_gf32_strict(rows_nv)
    print(f"  2.0 PASS: 4 Case-2 partitions exact, 500 1-swap/2-swap cross-checks exact, T_4[R_5^3, C_3] H_9-free & GF(32) pt {ci_nv} CERTIFIED!")


# =============================================================================
# Section 2.1: Case 1 — Self-Contained N=17 H_8-Free Enumeration -> 28 Verified
#              Switching+Relabeling+Reversal Classes -> 1,835,008 1-Extensions
# =============================================================================
def is_H8_win_14(a, b, c, d):
    if a > b:
        a, b = b, a
    if c > d:
        c, d = d, c
    if a > c:
        a, c = c, a
    if b > d:
        b, d = d, b
    if b > c:
        b, c = c, b
    return d <= 6 and (a + b) >= 4


def is_H8_free_17(rows17):
    FULL = (1 << 17) - 1
    for a in range(17):
        ra = rows17[a]
        for b in range(a + 1, 17):
            rb = rows17[b]
            dab = ra ^ rb
            for c in range(b + 1, 17):
                rc = rows17[c]
                dac = ra ^ rc
                m = FULL ^ ((1 << a) | (1 << b) | (1 << c))
                if is_H8_win_14(
                    (m & ~dab & ~dac).bit_count(),
                    (m & ~dab & dac).bit_count(),
                    (m & dab & ~dac).bit_count(),
                    (m & dab & dac).bit_count(),
                ):
                    return False
    return True


def rooted_16_tournament(rows17, r):
    sw = 0
    for v in range(17):
        if v != r and not ((rows17[r] >> v) & 1):
            sw |= 1 << v
    verts = [v for v in range(17) if v != r]
    r16 = [0] * 16
    for i, u in enumerate(verts):
        su = (sw >> u) & 1
        ru = rows17[u]
        m = 0
        for j, v in enumerate(verts):
            if i != j and (((ru >> v) & 1) ^ su ^ ((sw >> v) & 1)):
                m |= 1 << j
        r16[i] = m
    return r16, sw, verts


def find_t16_iso(A, B):
    scA = [r.bit_count() for r in A]
    scB = [r.bit_count() for r in B]
    if sorted(scA) != sorted(scB):
        return None
    colA = scA[:]
    colB = scB[:]
    for _ in range(3):
        nA = [(colA[u], tuple(sorted(colA[v] for v in range(16) if (A[u] >> v) & 1))) for u in range(16)]
        nB = [(colB[u], tuple(sorted(colB[v] for v in range(16) if (B[u] >> v) & 1))) for u in range(16)]
        if sorted(nA) != sorted(nB):
            return None
        uniq = {k: i for i, k in enumerate(sorted(set(nA)))}
        colA = [uniq[x] for x in nA]
        colB = [uniq[x] for x in nB]
    cands = [[j for j in range(16) if colB[j] == colA[i]] for i in range(16)]
    order = sorted(range(16), key=lambda i: len(cands[i]))
    perm = [-1] * 16
    used = 0

    def dfs(idx):
        nonlocal used
        if idx == 16:
            return True
        u = order[idx]
        Au = A[u]
        for v in cands[u]:
            if (used >> v) & 1:
                continue
            Bv = B[v]
            ok = True
            for k in range(idx):
                u2 = order[k]
                v2 = perm[u2]
                if ((Au >> u2) & 1) != ((Bv >> v2) & 1):
                    ok = False
                    break
            if not ok:
                continue
            perm[u] = v
            used |= 1 << v
            if dfs(idx + 1):
                return True
            used ^= 1 << v
            perm[u] = -1
        return False

    return perm[:] if dfs(0) else None


def find_switching_rev_iso_17(T1, T2):
    """Find and EXPLICITLY VERIFY on all 136 unordered pairs an exact witness (sw, perm, rev)
    such that applying Seidel(sw), relabeling perm, and arc-reversal rev (0 or 1) maps T1 to T2!
    """
    FULL17 = (1 << 17) - 1
    for rev in (0, 1):
        T1_eff = T1 if rev == 0 else [FULL17 ^ (1 << u) ^ T1[u] for u in range(17)]
        A16, swA, vA = rooted_16_tournament(T1_eff, 0)
        scA_sorted = sorted(r.bit_count() for r in A16)
        for r2 in range(17):
            B16, swB, vB = rooted_16_tournament(T2, r2)
            if sorted(r.bit_count() for r in B16) != scA_sorted:
                continue
            p16 = find_t16_iso(A16, B16)
            if p16 is not None:
                perm = [0] * 17
                perm[0] = r2
                for i in range(16):
                    perm[vA[i]] = vB[p16[i]]
                sw = 0
                for u in range(17):
                    if ((swA >> u) & 1) ^ ((swB >> perm[u]) & 1):
                        sw |= 1 << u
                # Explicit full 136-arc witness verification directly against original T1 and T2!
                if len(set(perm)) != 17:
                    fail("Non-bijective perm in switching-rev iso")
                for u in range(17):
                    su = (sw >> u) & 1
                    pu = perm[u]
                    for v in range(u + 1, 17):
                        lhs = ((T1[u] >> v) & 1) ^ rev ^ su ^ ((sw >> v) & 1)
                        rhs = (T2[pu] >> perm[v]) & 1
                        if lhs != rhs:
                            fail(f"136-arc witness mismatch at ({u}, {v})")
                return sw, perm, rev
    return None


def odd4_sig_17(rows17):
    # Bucket key ONLY for speeding up candidate lookup; EVERY match is certified by full 136-arc witness!
    deg = [0] * 17
    for a in range(17):
        ra = rows17[a]
        for b in range(a + 1, 17):
            rb = rows17[b]
            ab = (ra >> b) & 1
            for c in range(b + 1, 17):
                rc = rows17[c]
                ac = (ra >> c) & 1
                bc = (rb >> c) & 1
                for d in range(c + 1, 17):
                    ad = (ra >> d) & 1
                    bd = (rb >> d) & 1
                    cd = (rc >> d) & 1
                    s0 = ab + ac + ad
                    s1 = (1 - ab) + bc + bd
                    s2 = (1 - ac) + (1 - bc) + cd
                    s3 = (1 - ad) + (1 - bd) + (1 - cd)
                    if s0 * s0 + s1 * s1 + s2 * s2 + s3 * s3 == 12:
                        deg[a] += 1
                        deg[b] += 1
                        deg[c] += 1
                        deg[d] += 1
    return tuple(sorted(deg))


def enumerate_all_H8_free_17_and_classify():
    """Self-contained re-enumeration of all 2,724 H_8-free 17-tournaments from Prop. 5.7 (N=17,(10,4)),
    mapping EVERY single leaf via an explicit 136-arc verified witness (sw, perm, rev) onto its
    canonical switching+relabeling+reversal representative.
    """
    t0 = time.monotonic_ns()
    buckets = {}
    canon_reps = []
    verified_witnesses = 0

    def register_leaf_17(rows17):
        nonlocal verified_witnesses
        require_tournament_rows(rows17, 17)
        sig = odd4_sig_17(rows17)
        for rep_idx in buckets.get(sig, ()):
            if find_switching_rev_iso_17(rows17, canon_reps[rep_idx]) is not None:
                verified_witnesses += 1
                return
        # Route every new canonical representative through the full 136-arc witness verifier as well:
        if find_switching_rev_iso_17(rows17, rows17) is None:
            fail("Identity representative witness failed")
        rep_idx = len(canon_reps)
        canon_reps.append(rows17[:])
        buckets.setdefault(sig, []).append(rep_idx)
        verified_witnesses += 1

    # --- N=17 Case 1: T_5[C_3^5] + 2 vertices ---
    t5c3 = [0] * 15
    for bi in range(5):
        b = 3 * bi
        t5c3[b] |= 1 << (b + 1)
        t5c3[b + 1] |= 1 << (b + 2)
        t5c3[b + 2] |= 1 << b
        for bj in range(bi + 1, 5):
            for u in range(b, b + 3):
                for v in range(3 * bj, 3 * bj + 3):
                    t5c3[u] |= 1 << v
    FULL15 = (1 << 15) - 1
    FULL16 = (1 << 16) - 1
    # Hot triples in T_5[C_3^5] (size 15 -> 12 outside; +2 vertices -> 14):
    hot15_1 = []
    for a in range(15):
        ra = t5c3[a]
        for b in range(a + 1, 15):
            rb = t5c3[b]
            dab = ra ^ rb
            for c in range(b + 1, 15):
                rc = t5c3[c]
                dac = ra ^ rc
                m12 = FULL15 ^ ((1 << a) | (1 << b) | (1 << c))
                cnt = [
                    (m12 & ~dab & ~dac).bit_count(),
                    (m12 & ~dab & dac).bit_count(),
                    (m12 & dab & ~dac).bit_count(),
                    (m12 & dab & dac).bit_count(),
                ]
                # If adding 1 vertex ALREADY forces (max <= 5 and min2 >= 3)? No, check if adding 1 vertex
                # makes EVERY 2nd addition win H_8!
                bad1 = 0
                for c1 in range(4):
                    cnt[c1] += 1
                    all_win2 = True
                    for c2 in range(4):
                        cnt[c2] += 1
                        if not is_H8_win_14(cnt[0], cnt[1], cnt[2], cnt[3]):
                            all_win2 = False
                        cnt[c2] -= 1
                    if all_win2:
                        bad1 |= 1 << c1
                    cnt[c1] -= 1
                if bad1:
                    hot15_1.append((a, b, c, bad1))
    # Also pairs {a, b} in 0..14 + u_1 (13 outside -> +u_2 gives 14):
    pairs15 = []
    for a in range(15):
        ra = t5c3[a]
        for b in range(a + 1, 15):
            dab = ra ^ t5c3[b]
            m13 = FULL15 ^ ((1 << a) | (1 << b))
            pairs15.append((a, b, ra & m13, m13 & ~dab, m13 & dab))

    ext16_list = []
    for m1_hi in range(1 << 14):
        m1 = m1_hi << 1
        dead = False
        for a, b, c, bad1 in hot15_1:
            ma = (m1 >> a) & 1
            code = ((ma ^ ((m1 >> b) & 1)) << 1) | (ma ^ ((m1 >> c) & 1))
            if (bad1 >> code) & 1:
                dead = True
                break
        if dead:
            continue
        for a, b, ram, b0, b1 in pairs15:
            dam = ram ^ m1
            cnt = [
                (b0 & ~dam).bit_count(),
                (b0 & dam).bit_count(),
                (b1 & ~dam).bit_count(),
                (b1 & dam).bit_count(),
            ]
            all_win2 = True
            for c2 in range(4):
                cnt[c2] += 1
                if not is_H8_win_14(cnt[0], cnt[1], cnt[2], cnt[3]):
                    all_win2 = False
                    cnt[c2] -= 1
                    break
                cnt[c2] -= 1
            if all_win2:
                dead = True
                break
        if not dead:
            r16 = [t5c3[u] | ((((m1 >> u) & 1) ^ 1) << 15) for u in range(15)] + [m1]
            ext16_list.append(r16)
    if len(ext16_list) != 30:
        fail(f"Expected 30 valid 1-extensions of T_5[C_3^5], got {len(ext16_list)}")

    c1_17 = 0
    for r16 in ext16_list:
        hot16 = []
        for a in range(16):
            ra = r16[a]
            for b in range(a + 1, 16):
                rb = r16[b]
                dab = ra ^ rb
                for c in range(b + 1, 16):
                    rc = r16[c]
                    dac = ra ^ rc
                    m13 = FULL16 ^ ((1 << a) | (1 << b) | (1 << c))
                    cnt = [
                        (m13 & ~dab & ~dac).bit_count(),
                        (m13 & ~dab & dac).bit_count(),
                        (m13 & dab & ~dac).bit_count(),
                        (m13 & dab & dac).bit_count(),
                    ]
                    wcm = 0
                    for code in range(4):
                        cnt[code] += 1
                        if is_H8_win_14(cnt[0], cnt[1], cnt[2], cnt[3]):
                            wcm |= 1 << code
                        cnt[code] -= 1
                    if wcm:
                        hot16.append((a, b, c, wcm))
        for m2_hi in range(1 << 15):
            m2 = m2_hi << 1
            dead = False
            for a, b, c, wcm in hot16:
                ma = (m2 >> a) & 1
                code = ((ma ^ ((m2 >> b) & 1)) << 1) | (ma ^ ((m2 >> c) & 1))
                if (wcm >> code) & 1:
                    dead = True
                    break
            if dead:
                continue
            r17 = [r16[u] | ((((m2 >> u) & 1) ^ 1) << 16) for u in range(16)] + [m2]
            if is_H8_free_17(r17):
                c1_17 += 1
                register_leaf_17(r17)
    if c1_17 != 390:
        fail(f"Expected 390 N=17 Case-1 leaves (both orders of added pair), got {c1_17}")

    # --- N=17 Case 2: 6 boundary partitions of 14 (exact ok8 enumeration) ---
    S0_8 = []
    for t in range(8):
        adj = [[0] * 3 for _ in range(3)]
        b01 = (t >> 0) & 1
        b02 = (t >> 1) & 1
        b12 = (t >> 2) & 1
        adj[0][1] = b01
        adj[1][0] = 1 - b01
        adj[0][2] = b02
        adj[2][0] = 1 - b02
        adj[1][2] = b12
        adj[2][1] = 1 - b12
        S0_8.append(adj)
    WIN12 = [0] * 4096
    for c0 in range(13):
        for c1 in range(13 - c0):
            for c2 in range(13 - c0 - c1):
                c3 = 12 - c0 - c1 - c2
                mask = 0
                for i in range(4):
                    for j in range(4):
                        d = [c0, c1, c2, c3]
                        d[i] += 1
                        d[j] += 1
                        if is_H8_win_14(d[0], d[1], d[2], d[3]):
                            mask |= 1 << (i * 4 + j)
                WIN12[(c0 << 8) | (c1 << 4) | c2] = mask

    PARTS_14 = ((2, 2, 3, 7), (1, 3, 3, 7), (1, 2, 4, 7), (0, 3, 4, 7), (1, 2, 5, 6), (0, 3, 5, 6))
    FULL14 = (1 << 14) - 1
    c2_17 = 0
    for sizes in PARTS_14:
        atoms = []
        code_of = []
        cur = 0
        for code, sz in enumerate(sizes):
            if sz > 0:
                atoms.append(list(range(cur, cur + sz)))
                code_of.extend([code] * sz)
                cur += sz
        rs = [FULL14, 0, 0]
        for q in range(14):
            c = code_of[q]
            if not ((c >> 1) & 1):
                rs[1] |= 1 << q
            if not ((c >> 0) & 1):
                rs[2] |= 1 << q
        doms = []
        empty_dom = False
        for p in range(14):
            ap = next(A for A in atoms if p in A)
            idx = ap.index(p)
            req1 = (1 << ap[idx + 1]) if idx + 1 < len(ap) else 0
            req0 = (1 << ap[idx - 1]) if idx - 1 >= 0 else 0
            m13 = FULL14 ^ (1 << p)
            free_q = [q for q in range(14) if q != p and not (((req1 | req0) >> q) & 1)]
            nf = len(free_q)
            swap_info = []
            for sa, sb, sc in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):
                dab = rs[sa] ^ rs[sb]
                swap_info.append((sa, sb, sc, m13 & ~dab, m13 & dab, rs[sa] & m13, (rs[sc] >> p) & 1))
            valid = []
            for sub in range(1 << nf):
                m = req1
                for j in range(nf):
                    if (sub >> j) & 1:
                        m |= 1 << free_q[j]
                ok8 = 0xFF
                for sa, sb, sc, m0, m1, rsa, l_sc_p in swap_info:
                    dap = rsa ^ m
                    b0 = (m0 & ~dap).bit_count()
                    b1 = (m0 & dap).bit_count()
                    b2 = (m1 & ~dap).bit_count()
                    b3 = (m1 & dap).bit_count()
                    for t in range(8):
                        if not ((ok8 >> t) & 1):
                            continue
                        adj = S0_8[t]
                        pat = ((adj[sc][sa] ^ adj[sc][sb]) << 1) | (adj[sc][sa] ^ l_sc_p)
                        cc = [b0, b1, b2, b3]
                        cc[pat] += 1
                        if is_H8_win_14(cc[0], cc[1], cc[2], cc[3]):
                            ok8 ^= 1 << t
                            if ok8 == 0:
                                break
                    if ok8 == 0:
                        break
                if ok8 != 0:
                    valid.append((m, ok8))
            if not valid:
                empty_dom = True
                break
            doms.append(valid)
        if empty_dom:
            continue

        def fast_pair_ok8_14(u, mu, oku, v, mv, okv):
            ok = oku & okv
            if ok == 0:
                return 0
            m12 = FULL14 ^ ((1 << u) | (1 << v))
            duv = mu ^ mv
            m12_0 = m12 & ~duv
            m12_1 = m12 & duv
            for sa, sb, sc in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):
                dsu = rs[sa] ^ mu
                w16 = WIN12[
                    ((m12_0 & ~dsu).bit_count() << 8)
                    | ((m12_1 & ~dsu).bit_count() << 4)
                    | (m12_0 & dsu).bit_count()
                ]
                if w16 == 0:
                    continue
                if w16 == 0xFFFF:
                    return 0
                lsbu = (rs[sb] >> u) & 1
                lsbv = (rs[sb] >> v) & 1
                lscu = (rs[sc] >> u) & 1
                lscv = (rs[sc] >> v) & 1
                bb_u = lsbu ^ lsbv
                bc_u = lscu ^ lscv
                for t in range(8):
                    if not ((ok >> t) & 1):
                        continue
                    adj = S0_8[t]
                    p_sb = ((adj[sb][sa] ^ lsbu) << 1) | bb_u
                    p_sc = ((adj[sc][sa] ^ lscu) << 1) | bc_u
                    if (w16 >> (p_sb * 4 + p_sc)) & 1:
                        ok ^= 1 << t
                        if ok == 0:
                            return 0
            return ok

        dead_ac3 = False
        for rd in range(2):
            nD = [len(d) for d in doms]
            alive = [(1 << nD[u]) - 1 for u in range(14)]
            compat = [[None] * 14 for _ in range(14)]
            has_compat = [[False] * 14 for _ in range(14)]
            for u in range(14):
                for v in range(u + 1, 14):
                    if nD[u] * nD[v] > 200000:
                        continue
                    has_compat[u][v] = has_compat[v][u] = True
                    cu = [0] * nD[u]
                    cv = [0] * nD[v]
                    du = doms[u]
                    dv = doms[v]
                    for ui in range(nD[u]):
                        mu, oku = du[ui]
                        bit_uv = (mu >> v) & 1
                        mask_u = 0
                        for vi in range(nD[v]):
                            mv, okv = dv[vi]
                            if ((mv >> u) & 1) == bit_uv:
                                continue
                            if fast_pair_ok8_14(u, mu, oku, v, mv, okv) != 0:
                                mask_u |= 1 << vi
                                cv[vi] |= 1 << ui
                        cu[ui] = mask_u
                    compat[u][v] = cu
                    compat[v][u] = cv
            changed = True
            while changed:
                changed = False
                for u in range(14):
                    for v in range(14):
                        if not has_compat[u][v]:
                            continue
                        al_v = alive[v]
                        cu = compat[u][v]
                        new_al = alive[u]
                        x = new_al
                        while x:
                            b = x & -x
                            ui = b.bit_length() - 1
                            x ^= b
                            if (cu[ui] & al_v) == 0:
                                new_al ^= b
                        if new_al != alive[u]:
                            alive[u] = new_al
                            changed = True
                            if new_al == 0:
                                dead_ac3 = True
                                break
                    if dead_ac3:
                        break
                if dead_ac3:
                    break
            if dead_ac3:
                break
            if rd == 0:
                doms = [[doms[u][ui] for ui in range(nD[u]) if (alive[u] >> ui) & 1] for u in range(14)]
        if dead_ac3:
            continue

        split = [[[0, 0] for _ in range(14)] for _ in range(14)]
        for v in range(14):
            for vi, (mv, _) in enumerate(doms[v]):
                bit = 1 << vi
                for u in range(14):
                    if u != v:
                        split[v][u][(mv >> u) & 1] |= bit
        v_to_s = [
            ((1 - ((rs[0] >> v) & 1)) << 14)
            | ((1 - ((rs[1] >> v) & 1)) << 15)
            | ((1 - ((rs[2] >> v) & 1)) << 16)
            for v in range(14)
        ]
        assigned = [-1] * 14

        def bt14(al, ok8_cur, depth):
            nonlocal c2_17
            if depth == 14:
                for t in range(8):
                    if not ((ok8_cur >> t) & 1):
                        continue
                    adj = S0_8[t]
                    r17 = [doms[u][assigned[u]][0] | v_to_s[u] for u in range(14)]
                    r17.append(rs[0] | (adj[0][1] << 15) | (adj[0][2] << 16))
                    r17.append(rs[1] | (adj[1][0] << 14) | (adj[1][2] << 16))
                    r17.append(rs[2] | (adj[2][0] << 14) | (adj[2][1] << 15))
                    if is_H8_free_17(r17):
                        c2_17 += 1
                        register_leaf_17(r17)
                return
            best_u = -1
            best_c = 10**9
            for u in range(14):
                if assigned[u] == -1:
                    c = al[u].bit_count()
                    if c == 0:
                        return
                    if c < best_c:
                        best_c = c
                        best_u = u
            x = al[best_u]
            prev = [u for u in range(14) if assigned[u] != -1]
            while x:
                b = x & -x
                ui = b.bit_length() - 1
                x ^= b
                mu, ok_u = doms[best_u][ui]
                ok8_nxt = ok8_cur & ok_u
                if ok8_nxt == 0:
                    continue
                for vp in prev:
                    mvp, okvp = doms[vp][assigned[vp]]
                    ok8_nxt = fast_pair_ok8_14(best_u, mu, ok8_nxt, vp, mvp, okvp)
                    if ok8_nxt == 0:
                        break
                if ok8_nxt == 0:
                    continue
                if len(prev) >= 2:
                    ru17 = mu | v_to_s[best_u]
                    p_rows = [(v, doms[v][assigned[v]][0] | v_to_s[v]) for v in prev]
                    bad3 = False
                    for i in range(len(p_rows)):
                        va, ra = p_rows[i]
                        dau = ra ^ ru17
                        for j in range(i + 1, len(p_rows)):
                            vb, rb = p_rows[j]
                            dab = ra ^ rb
                            ext = 0x1FFFF ^ ((1 << va) | (1 << vb) | (1 << best_u))
                            if is_H8_win_14(
                                (ext & ~dab & ~dau).bit_count(),
                                (ext & ~dab & dau).bit_count(),
                                (ext & dab & ~dau).bit_count(),
                                (ext & dab & dau).bit_count(),
                            ):
                                bad3 = True
                                break
                        if bad3:
                            break
                    if bad3:
                        continue
                nxt = al[:]
                nxt[best_u] = b
                dead = False
                for v in range(14):
                    if assigned[v] == -1 and v != best_u:
                        nv = (
                            (nxt[v] & compat[best_u][v][ui])
                            if has_compat[best_u][v]
                            else (nxt[v] & split[v][best_u][1 - ((mu >> v) & 1)])
                        )
                        if nv == 0:
                            dead = True
                            break
                        nxt[v] = nv
                if not dead:
                    assigned[best_u] = ui
                    bt14(nxt, ok8_nxt, depth + 1)
                    assigned[best_u] = -1

        bt14(alive, 0xFF, 0)

    if c2_17 != 2334 or (c1_17 + c2_17) != 2724 or verified_witnesses != 2724:
        fail(f"N=17 H_8-free enumeration mismatch: c1={c1_17}, c2={c2_17}, witnesses={verified_witnesses}")
    if len(canon_reps) != 28:
        fail(f"Expected 28 switching+relabeling+reversal classes of H_8-free 17-tournaments, got {len(canon_reps)}")
    print(
        f"  2.1a PASS: Re-enumerated all 2,724 H_8-free 17-tournaments (390 + 2,334), "
        f"all 2,724/2,724 verified by explicit 136-arc witnesses -> 28 canonical classes ({fmt_elapsed_ns(time.monotonic_ns() - t0)})!",
        flush=True,
    )
    return canon_reps


def run_section_2_1():
    print("\n=== Section 2.1: Case 1 (H_8-Free 17-Subtournament + Exhaustive 1-Extensions) ===")
    canon_reps = enumerate_all_H8_free_17_and_classify()
    t1 = time.monotonic_ns()
    FULL17 = (1 << 17) - 1

    # Soundness cross-check of Case-1 hot_tri + fast_pairs prefilter on 500 random 1-extensions:
    rng = random.Random(1810521)
    rep0 = canon_reps[0]
    hot0 = []
    for a in range(17):
        ra = rep0[a]
        for b in range(a + 1, 17):
            rb = rep0[b]
            dab = ra ^ rb
            for c in range(b + 1, 17):
                rc = rep0[c]
                dac = ra ^ rc
                m14 = FULL17 ^ ((1 << a) | (1 << b) | (1 << c))
                cnt = [
                    (m14 & ~dab & ~dac).bit_count(),
                    (m14 & ~dab & dac).bit_count(),
                    (m14 & dab & ~dac).bit_count(),
                    (m14 & dab & dac).bit_count(),
                ]
                wcm = 0
                for code in range(4):
                    cnt[code] += 1
                    if is_H9_win_15(cnt[0], cnt[1], cnt[2], cnt[3]):
                        wcm |= 1 << code
                    cnt[code] -= 1
                if wcm:
                    hot0.append((a, b, c, wcm))
    fp0 = []
    for a, b in ((0, 1), (0, 2), (0, 5), (0, 8), (1, 6), (2, 9), (3, 10), (4, 11), (5, 12), (6, 13), (7, 14), (8, 15)):
        ra = rep0[a]
        dab = ra ^ rep0[b]
        m15 = FULL17 ^ ((1 << a) | (1 << b))
        fp0.append((ra & m15, m15 & ~dab, m15 & dab))
    for _ in range(500):
        m = rng.randrange(1 << 16) << 1
        r18 = [rep0[u] | ((((m >> u) & 1) ^ 1) << 17) for u in range(17)] + [m]
        rejected = False
        for a, b, c, wcm in hot0:
            ma = (m >> a) & 1
            code = ((ma ^ ((m >> b) & 1)) << 1) | (ma ^ ((m >> c) & 1))
            if (wcm >> code) & 1:
                rejected = True
                break
        if not rejected:
            for ram, b0, b1 in fp0:
                dam = ram ^ m
                if is_H9_win_15(
                    (b0 & ~dam).bit_count(),
                    (b0 & dam).bit_count(),
                    (b1 & ~dam).bit_count(),
                    (b1 & dam).bit_count(),
                ):
                    rejected = True
                    break
        if rejected and is_H9_free_18(r18):
            fail("Case-1 prefilter falsely rejected an H_9-free 1-extension!")

    tot_c1 = 0
    chist = {}
    for r_idx, rows17 in enumerate(canon_reps):
        hot_tri = []
        for a in range(17):
            ra = rows17[a]
            for b in range(a + 1, 17):
                rb = rows17[b]
                dab = ra ^ rb
                for c in range(b + 1, 17):
                    rc = rows17[c]
                    dac = ra ^ rc
                    m14 = FULL17 ^ ((1 << a) | (1 << b) | (1 << c))
                    cnt = [
                        (m14 & ~dab & ~dac).bit_count(),
                        (m14 & ~dab & dac).bit_count(),
                        (m14 & dab & ~dac).bit_count(),
                        (m14 & dab & dac).bit_count(),
                    ]
                    wcm = 0
                    for code in range(4):
                        cnt[code] += 1
                        if is_H9_win_15(cnt[0], cnt[1], cnt[2], cnt[3]):
                            wcm |= 1 << code
                        cnt[code] -= 1
                    if wcm:
                        hot_tri.append((a, b, c, wcm))
        fast_pairs = []
        for a, b in (
            (0, 1), (0, 2), (0, 5), (0, 8), (1, 6), (2, 9),
            (3, 10), (4, 11), (5, 12), (6, 13), (7, 14), (8, 15),
        ):
            ra = rows17[a]
            dab = ra ^ rows17[b]
            m15 = FULL17 ^ ((1 << a) | (1 << b))
            fast_pairs.append((ra & m15, m15 & ~dab, m15 & dab))
        surv = 0
        for m_hi in range(1 << 16):
            m = m_hi << 1
            dead = False
            for a, b, c, wcm in hot_tri:
                ma = (m >> a) & 1
                code = ((ma ^ ((m >> b) & 1)) << 1) | (ma ^ ((m >> c) & 1))
                if (wcm >> code) & 1:
                    dead = True
                    break
            if dead:
                continue
            for ram, b0, b1 in fast_pairs:
                dam = ram ^ m
                if is_H9_win_15(
                    (b0 & ~dam).bit_count(),
                    (b0 & dam).bit_count(),
                    (b1 & ~dam).bit_count(),
                    (b1 & dam).bit_count(),
                ):
                    dead = True
                    break
            if dead:
                continue
            r18 = [rows17[u] | ((((m >> u) & 1) ^ 1) << 17) for u in range(17)] + [m]
            if is_H9_free_18(r18):
                surv += 1
                ci = certify_leaf_50_gf32_strict(r18)
                chist[ci] = chist.get(ci, 0) + 1
        tot_c1 += surv
    if tot_c1 != 180:
        fail(f"Expected 180 Case-1 H_9-free 18-tournament leaves, got {tot_c1}")
    print(
        f"  2.1b PASS: Scanned all 28 * 65,536 = 1,835,008 1-extensions -> 180/180 H_9-free leaves "
        f"DIRECTLY certified via 50x50 GF(32) B*B^-1=I_50 (pts={chist}, {fmt_elapsed_ns(time.monotonic_ns() - t1)})!",
        flush=True,
    )
    return tot_c1


# =============================================================================
# Section 2.2: Case 2 — Exhaustive 4 Ranked Boundary Partitions of 15
# =============================================================================
EXPECTED_C2 = {
    (2, 3, 3, 7): 63,
    (2, 2, 4, 7): 18,
    (1, 3, 4, 7): 501,
    (0, 4, 4, 7): 2324,
}
EXPECTED_C2_NODES = {
    (2, 3, 3, 7): 18336,
    (2, 2, 4, 7): 1332,
    (1, 3, 4, 7): 38864,
    (0, 4, 4, 7): 67307,
}


def run_section_2_2():
    print("\n=== Section 2.2: Case 2 (4 Ranked Boundary Partitions of 15 + Every-Leaf Certification) ===")
    FULL15 = (1 << 15) - 1
    tot_nodes = 0
    tot_leaves = 0
    chist = {}
    t_all = time.monotonic_ns()

    for my_idx, sizes in enumerate(PARTS_ORD_15):
        t0 = time.monotonic_ns()
        WIN13 = build_win13_table(my_idx)
        atoms = []
        code_of = []
        cur = 0
        for code, sz in enumerate(sizes):
            if sz > 0:
                atoms.append(list(range(cur, cur + sz)))
                code_of.extend([code] * sz)
                cur += sz
        rs = [FULL15, 0, 0]
        for q in range(15):
            c = code_of[q]
            if not ((c >> 1) & 1):
                rs[1] |= 1 << q
            if not ((c >> 0) & 1):
                rs[2] |= 1 << q
        doms = []
        for p in range(15):
            ap = next(A for A in atoms if p in A)
            idx = ap.index(p)
            req1 = (1 << ap[idx + 1]) if idx + 1 < len(ap) else 0
            req0 = (1 << ap[idx - 1]) if idx - 1 >= 0 else 0
            m14 = FULL15 ^ (1 << p)
            free_q = [q for q in range(15) if q != p and not (((req1 | req0) >> q) & 1)]
            nf = len(free_q)
            swap_info = []
            for sa, sb, sc in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):
                dab = rs[sa] ^ rs[sb]
                swap_info.append((sa, sb, sc, m14 & ~dab, m14 & dab, rs[sa] & m14, (rs[sc] >> p) & 1))
            valid = []
            for sub in range(1 << nf):
                m = req1
                for j in range(nf):
                    if (sub >> j) & 1:
                        m |= 1 << free_q[j]
                ok4 = 0xF
                for sa, sb, sc, m0, m1, rsa, l_sc_p in swap_info:
                    dap = rsa ^ m
                    b0 = (m0 & ~dap).bit_count()
                    b1 = (m0 & dap).bit_count()
                    b2 = (m1 & ~dap).bit_count()
                    b3 = (m1 & dap).bit_count()
                    for t in range(4):
                        if not ((ok4 >> t) & 1):
                            continue
                        adj = S0_4[t]
                        pat = ((adj[sc][sa] ^ adj[sc][sb]) << 1) | (adj[sc][sa] ^ l_sc_p)
                        cc = [b0, b1, b2, b3]
                        cc[pat] += 1
                        if kills_part_15(cc[0], cc[1], cc[2], cc[3], my_idx):
                            ok4 ^= 1 << t
                            if ok4 == 0:
                                break
                    if ok4 == 0:
                        break
                if ok4 != 0:
                    valid.append((m, ok4))
            if not valid:
                fail(f"Unexpected empty domain on {sizes} at vertex {p}")
            doms.append(valid)

        def fast_pair_ok4(u, mu, oku, v, mv, okv):
            ok = oku & okv
            if ok == 0:
                return 0
            m13 = FULL15 ^ ((1 << u) | (1 << v))
            duv = mu ^ mv
            m13_0 = m13 & ~duv
            m13_1 = m13 & duv
            for sa, sb, sc in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):
                dsu = rs[sa] ^ mu
                w16 = WIN13[
                    ((m13_0 & ~dsu).bit_count() << 8)
                    | ((m13_1 & ~dsu).bit_count() << 4)
                    | (m13_0 & dsu).bit_count()
                ]
                if w16 == 0:
                    continue
                if w16 == 0xFFFF:
                    return 0
                lsbu = (rs[sb] >> u) & 1
                lsbv = (rs[sb] >> v) & 1
                lscu = (rs[sc] >> u) & 1
                lscv = (rs[sc] >> v) & 1
                bb_u = lsbu ^ lsbv
                bc_u = lscu ^ lscv
                for t in range(4):
                    if not ((ok >> t) & 1):
                        continue
                    adj = S0_4[t]
                    p_sb = ((adj[sb][sa] ^ lsbu) << 1) | bb_u
                    p_sc = ((adj[sc][sa] ^ lscu) << 1) | bc_u
                    if (w16 >> (p_sb * 4 + p_sc)) & 1:
                        ok ^= 1 << t
                        if ok == 0:
                            return 0
            return ok

        # 2 rounds of AC-3:
        for rd in range(2):
            nD = [len(d) for d in doms]
            alive = [(1 << nD[u]) - 1 for u in range(15)]
            compat = [[None] * 15 for _ in range(15)]
            has_compat = [[False] * 15 for _ in range(15)]
            for u in range(15):
                for v in range(u + 1, 15):
                    if nD[u] * nD[v] > 200000:
                        continue
                    has_compat[u][v] = has_compat[v][u] = True
                    cu = [0] * nD[u]
                    cv = [0] * nD[v]
                    du = doms[u]
                    dv = doms[v]
                    for ui in range(nD[u]):
                        mu, oku = du[ui]
                        bit_uv = (mu >> v) & 1
                        mask_u = 0
                        for vi in range(nD[v]):
                            mv, okv = dv[vi]
                            if ((mv >> u) & 1) == bit_uv:
                                continue
                            if fast_pair_ok4(u, mu, oku, v, mv, okv) != 0:
                                mask_u |= 1 << vi
                                cv[vi] |= 1 << ui
                        cu[ui] = mask_u
                    compat[u][v] = cu
                    compat[v][u] = cv
            changed = True
            while changed:
                changed = False
                for u in range(15):
                    for v in range(15):
                        if not has_compat[u][v]:
                            continue
                        al_v = alive[v]
                        cu = compat[u][v]
                        new_al = alive[u]
                        x = new_al
                        while x:
                            b = x & -x
                            ui = b.bit_length() - 1
                            x ^= b
                            if (cu[ui] & al_v) == 0:
                                new_al ^= b
                        if new_al != alive[u]:
                            alive[u] = new_al
                            changed = True
                            if new_al == 0:
                                fail(f"Unexpected AC-3 wipeout on {sizes}")
            if rd == 0:
                doms = [[doms[u][ui] for ui in range(nD[u]) if (alive[u] >> ui) & 1] for u in range(15)]

        split = [[[0, 0] for _ in range(15)] for _ in range(15)]
        for v in range(15):
            for vi, (mv, _) in enumerate(doms[v]):
                bit = 1 << vi
                for u in range(15):
                    if u != v:
                        split[v][u][(mv >> u) & 1] |= bit
        v_to_s = [
            ((1 - ((rs[0] >> v) & 1)) << 15)
            | ((1 - ((rs[1] >> v) & 1)) << 16)
            | ((1 - ((rs[2] >> v) & 1)) << 17)
            for v in range(15)
        ]
        assigned = [-1] * 15
        nodes = 0
        leaves = 0

        def bt15(al, ok4_cur, depth):
            nonlocal nodes, leaves
            nodes += 1
            if depth == 15:
                for t in range(4):
                    if not ((ok4_cur >> t) & 1):
                        continue
                    adj = S0_4[t]
                    r18 = [doms[u][assigned[u]][0] | v_to_s[u] for u in range(15)]
                    r18.append(rs[0] | (adj[0][1] << 16) | (adj[0][2] << 17))
                    r18.append(rs[1] | (adj[1][0] << 15) | (adj[1][2] << 17))
                    r18.append(rs[2] | (adj[2][0] << 15) | (adj[2][1] << 16))
                    if is_H9_free_18(r18):
                        leaves += 1
                        ci = certify_leaf_50_gf32_strict(r18)
                        chist[ci] = chist.get(ci, 0) + 1
                return
            best_u = -1
            best_c = 10**9
            for u in range(15):
                if assigned[u] == -1:
                    c = al[u].bit_count()
                    if c == 0:
                        return
                    if c < best_c:
                        best_c = c
                        best_u = u
            x = al[best_u]
            prev = [u for u in range(15) if assigned[u] != -1]
            while x:
                b = x & -x
                ui = b.bit_length() - 1
                x ^= b
                mu, ok_u = doms[best_u][ui]
                ok4_nxt = ok4_cur & ok_u
                if ok4_nxt == 0:
                    continue
                for vp in prev:
                    mvp, okvp = doms[vp][assigned[vp]]
                    ok4_nxt = fast_pair_ok4(best_u, mu, ok4_nxt, vp, mvp, okvp)
                    if ok4_nxt == 0:
                        break
                if ok4_nxt == 0:
                    continue
                if len(prev) >= 2:
                    ru18 = mu | v_to_s[best_u]
                    p_rows = [(v, doms[v][assigned[v]][0] | v_to_s[v]) for v in prev]
                    bad3 = False
                    for i in range(len(p_rows)):
                        va, ra = p_rows[i]
                        dau = ra ^ ru18
                        for j in range(i + 1, len(p_rows)):
                            vb, rb = p_rows[j]
                            dab = ra ^ rb
                            ext = 0x3FFFF ^ ((1 << va) | (1 << vb) | (1 << best_u))
                            if kills_part_15(
                                (ext & ~dab & ~dau).bit_count(),
                                (ext & ~dab & dau).bit_count(),
                                (ext & dab & ~dau).bit_count(),
                                (ext & dab & dau).bit_count(),
                                my_idx,
                            ):
                                bad3 = True
                                break
                        if bad3:
                            break
                    if bad3:
                        continue
                nxt = al[:]
                nxt[best_u] = b
                dead = False
                for v in range(15):
                    if assigned[v] == -1 and v != best_u:
                        nv = (
                            (nxt[v] & compat[best_u][v][ui])
                            if has_compat[best_u][v]
                            else (nxt[v] & split[v][best_u][1 - ((mu >> v) & 1)])
                        )
                        if nv == 0:
                            dead = True
                            break
                        nxt[v] = nv
                if not dead:
                    assigned[best_u] = ui
                    bt15(nxt, ok4_nxt, depth + 1)
                    assigned[best_u] = -1

        bt15(alive, 0xF, 0)
        if nodes != EXPECTED_C2_NODES[sizes]:
            fail(f"Case-2 node count mismatch on {sizes}: expected {EXPECTED_C2_NODES[sizes]}, got {nodes}")
        if leaves != EXPECTED_C2[sizes]:
            fail(f"Case-2 leaf count mismatch on {sizes}: expected {EXPECTED_C2[sizes]}, got {leaves}")
        tot_nodes += nodes
        tot_leaves += leaves
        print(
            f"  [{my_idx + 1}/4] {sizes}: nodes={nodes:6d}, leaves={leaves:4d}/{leaves:4d} CERTIFIED ({fmt_elapsed_ns(time.monotonic_ns() - t0)})",
            flush=True,
        )

    if tot_nodes != 125839:
        fail(f"Expected 125,839 Case-2 nodes, got {tot_nodes}")
    if tot_leaves != 2906:
        fail(f"Expected 2,906 Case-2 leaves, got {tot_leaves}")
    print(
        f"  2.2 PASS: All 4 ranked partitions exhausted ({tot_nodes} nodes), "
        f"2,906/2,906 leaves DIRECTLY certified via 50x50 GF(32) B*B^-1=I_50 (pts={chist}, {fmt_elapsed_ns(time.monotonic_ns() - t_all)})!",
        flush=True,
    )
    return tot_leaves


def main():
    t_start = time.monotonic_ns()
    run_section_0()
    run_section_1_1_and_1_2()
    run_section_1_3()
    run_section_2_0()
    c1 = run_section_2_1()
    c2 = run_section_2_2()
    tot = c1 + c2
    if tot != 3086:
        fail(f"Grand total leaf count mismatch: expected 3086, got {tot}")
    print(
        f"\nALL SECTIONS PASSED (ZERO SAT, ZERO ASSERTS, ZERO FLOAT MATH, {tot}/{tot} LEAVES "
        f"DIRECTLY 50x50 GF(32) CERTIFIED) in {fmt_elapsed_ns(time.monotonic_ns() - t_start)}!"
    )


if __name__ == "__main__":
    main()
