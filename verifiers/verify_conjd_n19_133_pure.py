r"""
Standalone Pure-Math Zero-SAT Verifier for Conjecture D at N = 19, (e_1, e_2) = (13, 3)
======================================================================================

Verifies every computational component of N = 19, (13, 3) (paper/paper_conjd.tex,
Proposition 4.8) using ONLY the
Python standard library, exact finite-field arithmetic over GF(2^16) and GF(32),
strict precision-tracked Laurent series arithmetic (explicit exactness tag end=None,
no finite sentinel threshold), zero SAT solvers, zero assert statements, zero
floating-point math (integer time.monotonic_ns() used solely for runtime logging;
integer-only sampler replacing rng.sample), and zero division operators in executable
code.

Sections:
  0.0  Field primitivity, raw-mul cross-checks, 0**k rejection, Laurent exactness tests,
       and finite spot-checks of 40x40 bordered N_{19, L} on P_{12, 2} + K vs 56x56
       B_{19, L}|_{P_{13, 3}}, plus entry-for-entry Seidel-switching & arc-reversal
       invariance.
  1.1  Finite precision-tracked Laurent spot-checks (two parameter triples) of Prop. 4.8, Step 1
       (exact eps^{-42} 3-coalesce limit onto 40x40 M^{(3)}_{19, L}).
  1.2  Finite precision-tracked Laurent spot-checks (two trials) of Prop. 4.8, Step 1 (exact
       zero-peel single-scale t^{-32} a_r^{32} factorization onto Thm. 3.6, N = 15, (10, 2)).
  1.3  Exhaustive 70-quadruple check of det(C_k) = V_4(y)^{-1}, finite-field spot-checks
       across ALL 1,397 G_{192}-orbits of 15 (467 win / 930 fail, 0 mismatches),
       explicit 3-affine-base + non-monochrome U_3 packings on ALL 467/467 winning
       orbits, and exact closed-form eps^{-18} Laurent checks on 15 diverse orbits.
  2.0  Exact Case-2 orbit generation (85 G_{192}-orbits of 15, 11,256 lookup tuples),
       independent brute-force cross-checks of SWAP1/SWAP2/SWAP3 tables on 500 random
       19-tournaments and Case-1 prefilters on 500 random 1-extensions, and non-vacuity
       checks on T_6[C_3^5, S_4] and T_7[C_3^6, T_1] (both 40x40 GF(32) certified).
  2.1  Case 1: Self-contained re-enumeration of all 403 H_9^(14)-free 18-tournaments
       from Prop. 4.7, N = 18, (12, 3) (222 Case 1 + 181 Case 2), mapping ALL 403/403
       leaves via explicitly verified 153-arc witnesses (sw, perm, rev) onto 61
       canonical switching+relabeling+reversal classes, and exhaustive scan of all
       61 * 2^17 = 7,995,392 1-extensions -> 166 H_10^(15)-free 19-tournament leaves,
       EVERY leaf directly certified via 40x40 GF(32) N * N^{-1} = I_40 (1,600 entries).
  2.2  Case 2: Exhaustive AC-3 + uncapped MRV search across ALL 85 ranked Case-2
       G_{192}-orbits of 15 -> 83 orbits dead at 0 nodes, 102 total MRV nodes,
       0 surviving Case-2 leaves (166/166 grand-total leaves directly GF(32) certified).

Usage:
  python3 -B -O -W error verifiers/verify_conjd_n19_133_pure.py
"""

from itertools import combinations, permutations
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
GF16_POLY = 0x1100B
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


GF32_POLY = 0x25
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
# Section 0C: Tournament Validation & Matrix Builders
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


def build_N19_gf16(L, ws):
    """40x40 bordered alternating matrix N_{19, L} on P_{12, 2} + K (39 + 1 = 40)."""
    lam = lagrange_weights_gf16(ws)
    wp = [[1] for _ in range(19)]
    for u in range(19):
        for _ in range(15):
            wp[u].append(gf16_mul(wp[u][-1], ws[u]))
    S = [[0] * 15 for _ in range(15)]
    P = [[0] * 3 for _ in range(13)]
    for u in range(19):
        for v in range(19):
            if L[u][v] == 0:
                continue
            d = ws[u] ^ ws[v]
            d2 = gf16_mul(d, d)
            d3 = gf16_mul(d2, d)
            ll = gf16_mul(lam[u], lam[v])
            wt3 = gf16_mul(ll, d3)
            wt2 = gf16_mul(ll, d2)
            for p in range(15):
                c3 = gf16_mul(wt3, wp[u][p])
                Sp = S[p]
                for q in range(15):
                    Sp[q] ^= gf16_mul(c3, wp[v][q])
            for p in range(13):
                c2 = gf16_mul(wt2, wp[u][p])
                Pp = P[p]
                for q in range(3):
                    Pp[q] ^= gf16_mul(c2, wp[v][q])
    pairs = [(i, j) for i in range(13) for j in range(3)]
    N = [[0] * 40 for _ in range(40)]
    for ri, (i1, j1) in enumerate(pairs):
        for ci, (i2, j2) in enumerate(pairs):
            N[ri][ci] = S[i1 + j2][j1 + i2]
        N[ri][39] = P[i1][j1]
        N[39][ri] = P[i1][j1]
    return N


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


def run_section_0():
    print("=== Section 0: Field Primitivity, Laurent Regression & Bridge Invariance ===")
    if gf16_pow(2, 65535) != 1:
        fail("GF(2^16) generator power 65535 != 1")
    for exp_sub in (21845, 13107, 3855, 255):
        if gf16_pow(2, exp_sub) == 1:
            fail(f"GF(2^16) generator has order dividing {exp_sub}")
    rng = random.Random(191330)
    for _ in range(256):
        a = rng.randrange(65536)
        b = rng.randrange(65536)
        if gf16_mul(a, b) != gf16_raw_mul(a, b):
            fail(f"GF(2^16) mul mismatch at ({a}, {b})")
        if a != 0 and gf16_mul(a, gf16_inv(a)) != 1:
            fail(f"GF(2^16) inv mismatch at {a}")
    for bad_k in (0, -1, -7):
        threw = False
        try:
            gf16_pow(0, bad_k)
        except ZeroDivisionError:
            threw = True
        if not threw:
            fail(f"gf16_pow(0, {bad_k}) did not raise ZeroDivisionError")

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
    inv_threw = False
    try:
        l_inv(l_zero_o(5), rel_prec=8)
    except RuntimeError:
        inv_threw = True
    if not inv_threw:
        fail("l_inv failed to reject ZERO_O inversion")

    ws = sample_range_int(rng, 100, 60000, 19)
    L = [[0] * 19 for _ in range(19)]
    for i in range(19):
        for j in range(i + 1, 19):
            b = rng.randrange(2)
            L[i][j] = b
            L[j][i] = 1 - b
    N40 = build_N19_gf16(L, ws)
    for i in range(40):
        if N40[i][i] != 0:
            fail(f"N40 diagonal nonzero at {i}")
        for j in range(i + 1, 40):
            if N40[i][j] != N40[j][i]:
                fail(f"N40 not symmetric at ({i}, {j})")
    d40 = gf16_det(N40)
    B1 = build_B1_gf16(19, 13, 3, L, ws)
    d56 = gf16_det(B1)
    if d40 == 0 or d56 == 0:
        fail(f"Bridge spot-check degenerate: det40={d40}, det56={d56}")
    for sw_idx in range(5):
        mask = rng.randrange(1, 1 << 19)
        Ls = [[0] * 19 for _ in range(19)]
        for i in range(19):
            si = (mask >> i) & 1
            for j in range(19):
                if i != j:
                    Ls[i][j] = L[i][j] ^ si ^ ((mask >> j) & 1)
        if build_N19_gf16(Ls, ws) != N40:
            fail(f"Seidel switching invariance failed on trial {sw_idx}")
    Lop = [[1 - L[i][j] if i != j else 0 for j in range(19)] for i in range(19)]
    if build_N19_gf16(Lop, ws) != N40:
        fail("Arc-reversal invariance failed on N40")
    print(f"  0.0 PASS: GF(2^16)/GF(32) primitive, Laurent exactness OK, det40={hex(d40)}, det56={hex(d56)}, 5 switches + reversal EXACT!")


# =============================================================================
# Section 1.1 & 1.2: Finite Laurent Spot-Checks of 3-Coalesce & Zero-Peel
# =============================================================================
def build_N19_3coal_laurent(L, wVrem, a1, a2, a3, rel_prec=16):
    ws = [
        l_const(wVrem[0], 0),
        l_add(l_const(wVrem[0], 0), l_const(a1, 1)),
        l_add(l_const(wVrem[0], 0), l_const(a2, 1)),
        l_add(l_const(wVrem[0], 0), l_const(a3, 1)),
    ] + [l_const(x, 0) for x in wVrem[1:]]
    lam = []
    for i in range(19):
        p = l_const(1, 0)
        for j in range(19):
            if i != j:
                p = l_mul(p, l_add(ws[i], ws[j]), rel_prec=rel_prec)
        lam.append(l_inv(p, rel_prec=rel_prec))
    wp = [[l_const(1, 0)] for _ in range(19)]
    for u in range(19):
        for _ in range(15):
            wp[u].append(l_mul(wp[u][-1], ws[u], rel_prec=rel_prec))
    S = [[None] * 15 for _ in range(15)]
    P = [[None] * 3 for _ in range(13)]
    for u in range(19):
        for v in range(19):
            if L[u][v] == 0:
                continue
            d = l_add(ws[u], ws[v])
            d2 = l_mul(d, d, rel_prec=rel_prec)
            d3 = l_mul(d2, d, rel_prec=rel_prec)
            ll = l_mul(lam[u], lam[v], rel_prec=rel_prec)
            wt3 = l_mul(ll, d3, rel_prec=rel_prec)
            wt2 = l_mul(ll, d2, rel_prec=rel_prec)
            for p in range(15):
                c3 = l_mul(wt3, wp[u][p], rel_prec=rel_prec)
                for q in range(15):
                    S[p][q] = l_add(S[p][q], l_mul(c3, wp[v][q], rel_prec=rel_prec))
            for p in range(13):
                c2 = l_mul(wt2, wp[u][p], rel_prec=rel_prec)
                for q in range(3):
                    P[p][q] = l_add(P[p][q], l_mul(c2, wp[v][q], rel_prec=rel_prec))
    pairs = [(i, j) for i in range(13) for j in range(3)]
    N = [[None] * 40 for _ in range(40)]
    for ri, (i1, j1) in enumerate(pairs):
        for ci, (i2, j2) in enumerate(pairs):
            N[ri][ci] = S[i1 + j2][j1 + i2]
        N[ri][39] = P[i1][j1]
        N[39][ri] = P[i1][j1]
    return l_det(N, rel_prec=rel_prec)


def build_M3_19_gf16(L, wVrem, a1, a2, a3):
    Vrem = [0] + list(range(4, 19))
    lam = lagrange_weights_gf16(wVrem)
    wp = [[1] for _ in range(16)]
    for u in range(16):
        for _ in range(15):
            wp[u].append(gf16_mul(wp[u][-1], wVrem[u]))
    pairs = [(i, j) for i in range(10) for j in range(3)]
    M = [[0] * 40 for _ in range(40)]
    for ui in range(16):
        u = Vrem[ui]
        for vi in range(16):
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
    c_k = [
        gf16_inv(gf16_mul(a1, gf16_mul(a1 ^ a2, a1 ^ a3))),
        gf16_inv(gf16_mul(a2, gf16_mul(a2 ^ a1, a2 ^ a3))),
        gf16_inv(gf16_mul(a3, gf16_mul(a3 ^ a1, a3 ^ a2))),
    ]
    for k in range(3):
        ak = 1 + k
        col0 = 30 + 3 * k
        for ui in range(1, 16):
            u = Vrem[ui]
            if L[u][ak] == L[u][0]:
                continue
            d = wVrem[ui] ^ wVrem[0]
            d2 = gf16_mul(d, d)
            d3 = gf16_mul(d2, d)
            wt3 = gf16_mul(lam[ui], d3)
            wt2 = gf16_mul(c_k[k], gf16_mul(lam[ui], d2))
            for ri, (i1, j1) in enumerate(pairs):
                b3 = gf16_mul(wt3, wp[0][j1])
                for m in range(3):
                    val = gf16_mul(b3, wp[ui][i1 + m])
                    M[ri][col0 + m] ^= val
                    M[col0 + m][ri] ^= val
                val2 = gf16_mul(wt2, gf16_mul(wp[ui][i1], wp[0][j1]))
                M[ri][39] ^= val2
                M[39][ri] ^= val2
    return M


def build_M3_19_peel_laurent(L, wR, ar, a1, a2, a3, rel_prec=24):
    Vrem = [0] + list(range(4, 19))
    ws = [l_const(ar, -1)] + [l_const(x, 0) for x in wR]
    lam = []
    for i in range(16):
        p = l_const(1, 0)
        for j in range(16):
            if i != j:
                p = l_mul(p, l_add(ws[i], ws[j]), rel_prec=rel_prec)
        lam.append(l_inv(p, rel_prec=rel_prec))
    wp = [[l_const(1, 0)] for _ in range(16)]
    for u in range(16):
        for _ in range(15):
            wp[u].append(l_mul(wp[u][-1], ws[u], rel_prec=rel_prec))
    pairs = [(i, j) for i in range(10) for j in range(3)]
    M = [[None] * 40 for _ in range(40)]
    for ui in range(16):
        u = Vrem[ui]
        for vi in range(16):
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
    c_k = [
        l_const(gf16_inv(gf16_mul(a1, gf16_mul(a1 ^ a2, a1 ^ a3))), 0),
        l_const(gf16_inv(gf16_mul(a2, gf16_mul(a2 ^ a1, a2 ^ a3))), 0),
        l_const(gf16_inv(gf16_mul(a3, gf16_mul(a3 ^ a1, a3 ^ a2))), 0),
    ]
    for k in range(3):
        ak = 1 + k
        col0 = 30 + 3 * k
        for ui in range(1, 16):
            u = Vrem[ui]
            if L[u][ak] == L[u][0]:
                continue
            d = l_add(ws[ui], ws[0])
            d2 = l_mul(d, d, rel_prec=rel_prec)
            d3 = l_mul(d2, d, rel_prec=rel_prec)
            wt3 = l_mul(lam[ui], d3, rel_prec=rel_prec)
            wt2 = l_mul(c_k[k], l_mul(lam[ui], d2, rel_prec=rel_prec), rel_prec=rel_prec)
            for ri, (i1, j1) in enumerate(pairs):
                b3 = l_mul(wt3, wp[0][j1], rel_prec=rel_prec)
                for m in range(3):
                    val = l_mul(b3, wp[ui][i1 + m], rel_prec=rel_prec)
                    M[ri][col0 + m] = l_add(M[ri][col0 + m], val)
                    M[col0 + m][ri] = l_add(M[col0 + m][ri], val)
                val2 = l_mul(wt2, l_mul(wp[ui][i1], wp[0][j1], rel_prec=rel_prec), rel_prec=rel_prec)
                M[ri][39] = l_add(M[ri][39], val2)
                M[39][ri] = l_add(M[39][ri], val2)
    return l_det(M, rel_prec=rel_prec)


def run_section_1_1_and_1_2():
    print("\n=== Sections 1.1 & 1.2: Finite Laurent Spot-Checks of 3-Coalesce & Zero-Peel ===")
    rng = random.Random(19133)
    wVrem = sample_range_int(rng, 100, 60000, 16)
    L0 = [[0] * 19 for _ in range(19)]
    for i in range(19):
        for j in range(i + 1, 19):
            b = rng.randrange(2)
            L0[i][j] = b
            L0[j][i] = 1 - b
    lam_r16 = lagrange_weights_gf16(wVrem)[0]
    for tr, (a1, a2, a3) in enumerate(((13, 29, 53), (47, 103, 199))):
        V3 = gf16_mul(gf16_mul(a1 ^ a2, a1 ^ a3), a2 ^ a3)
        d_M3 = gf16_det(build_M3_19_gf16(L0, wVrem, a1, a2, a3))
        d_coal = build_N19_3coal_laurent(L0, wVrem, a1, a2, a3, rel_prec=16)
        denom = gf16_pow(gf16_mul(gf16_mul(gf16_mul(a1, a2), a3), V3), 6)
        pred11 = gf16_mul(gf16_mul(gf16_pow(lam_r16, 20), gf16_inv(denom)), d_M3)
        if d_coal is None or l_is_zero_o(d_coal) or d_coal[0] != -42 or d_coal[1][0] != pred11 or pred11 == 0:
            fail(f"Prop. 4.8 Step 1 (3-coalesce) mismatch on trial {tr}: got {d_coal}, pred (-42, {hex(pred11)})")
        print(f"  1.1 trial {tr} (a={a1},{a2},{a3}): eps^{d_coal[0]} * {hex(d_coal[1][0])} == pred EXACT!")

    wR = wVrem[1:]
    lamR = lagrange_weights_gf16(wR)
    for tr, (ar, a1, a2, a3) in enumerate(((19, 13, 29, 53), (73, 47, 103, 199))):
        L = [row[:] for row in L0]
        if tr == 1:
            for i in range(4, 19):
                for j in range(i + 1, 19):
                    b = rng.randrange(2)
                    L[i][j] = b
                    L[j][i] = 1 - b
        LR = [[L[4 + i][4 + j] for j in range(15)] for i in range(15)]
        d15 = gf16_det(build_B3_gf16(15, 9, 1, LR, wR))
        c_k = [
            gf16_inv(gf16_mul(a1, gf16_mul(a1 ^ a2, a1 ^ a3))),
            gf16_inv(gf16_mul(a2, gf16_mul(a2 ^ a1, a2 ^ a3))),
            gf16_inv(gf16_mul(a3, gf16_mul(a3 ^ a1, a3 ^ a2))),
        ]
        H10 = [[0] * 10 for _ in range(10)]
        for qi in range(15):
            q = 4 + qi
            w = wR[qi]
            v = lamR[qi]
            pows = [v]
            for _ in range(13):
                pows.append(gf16_mul(pows[-1], w))
            for k in range(3):
                if L[q][1 + k] != L[q][0]:
                    for r in range(10):
                        for m in range(3):
                            H10[r][3 * k + m] ^= pows[r + m]
                        H10[r][9] ^= gf16_mul(c_k[k], pows[r + 3])
        dH10 = gf16_det(H10)
        d_peel = build_M3_19_peel_laurent(L, wR, ar, a1, a2, a3, rel_prec=24)
        pred12 = gf16_mul(gf16_mul(gf16_pow(ar, 32), gf16_mul(dH10, dH10)), d15)
        if d_peel is None or l_is_zero_o(d_peel) or d_peel[0] != -32 or d_peel[1][0] != pred12 or pred12 == 0:
            fail(f"Prop. 4.8 Step 1 (telescoping) mismatch on trial {tr}: got {d_peel}, pred (-32, {hex(pred12)})")
        print(f"  1.2 trial {tr} (ar={ar}): t^{d_peel[0]} * {hex(d_peel[1][0])} == pred EXACT!")


# =============================================================================
# Section 1.3: G_{192}, All 1,397 Orbits of 15, Edmonds & Exact eps^{-18} U_3
# =============================================================================
def _build_G192():
    grp = []
    for perm in permutations(range(4)):
        for t in range(8):
            img = []
            for x in range(8):
                b = (0, x & 1, (x >> 1) & 1, (x >> 2) & 1)
                b0 = b[perm[0]]
                y0 = (b[perm[1]] ^ b0) ^ ((t >> 0) & 1)
                y1 = (b[perm[2]] ^ b0) ^ ((t >> 1) & 1)
                y2 = (b[perm[3]] ^ b0) ^ ((t >> 2) & 1)
                img.append(y0 | (y1 << 1) | (y2 << 2))
            grp.append(tuple(img))
    if len(grp) != 192 or len(set(grp)) != 192:
        fail("G192 construction error")
    return tuple(grp)


G192 = _build_G192()
HYPS = tuple(tuple(x for x in range(8) if ((x & mask).bit_count() & 1) == 0) for mask in range(1, 8))


def is_affinely_indep_4(quad):
    a, b, c, d = quad
    v1 = b ^ a
    v2 = c ^ a
    v3 = d ^ a
    if v1 == 0 or v2 == 0 or v3 == 0:
        return False
    if v1 == v2 or v1 == v3 or v2 == v3 or (v1 ^ v2) == v3:
        return False
    return True


AFF4 = tuple(q for q in combinations(range(8), 4) if is_affinely_indep_4(q))


def gen_comps(total, parts):
    if parts == 1:
        yield (total,)
        return
    for x in range(total + 1):
        for rest in gen_comps(total - x, parts - 1):
            yield (x,) + rest


def h9_14_edmonds(c0, c1, c2, c3, c4, c5, c6, c7):
    if c0 > 5 or c1 > 5 or c2 > 5 or c3 > 5 or c4 > 5 or c5 > 5 or c6 > 5 or c7 > 5:
        return False
    m1 = 0
    m2 = 0
    for x in (c0, c1, c2, c3, c4, c5, c6, c7):
        if x >= m1:
            m2 = m1
            m1 = x
        elif x > m2:
            m2 = x
    if m1 + m2 > 8:
        return False
    h1 = c0 + c2 + c4 + c6
    if h1 < 3 or h1 > 11:
        return False
    h2 = c0 + c1 + c4 + c5
    if h2 < 3 or h2 > 11:
        return False
    h3 = c0 + c3 + c4 + c7
    if h3 < 3 or h3 > 11:
        return False
    h4 = c0 + c1 + c2 + c3
    if h4 < 3 or h4 > 11:
        return False
    h5 = c0 + c2 + c5 + c7
    if h5 < 3 or h5 > 11:
        return False
    h6 = c0 + c1 + c6 + c7
    if h6 < 3 or h6 > 11:
        return False
    h7 = c0 + c3 + c5 + c6
    if h7 < 3 or h7 > 11:
        return False
    return True


def h10_15_edmonds(c0, c1, c2, c3, c4, c5, c6, c7):
    if c0 > 5 or c1 > 5 or c2 > 5 or c3 > 5 or c4 > 5 or c5 > 5 or c6 > 5 or c7 > 5:
        return False
    m1 = 0
    m2 = 0
    for x in (c0, c1, c2, c3, c4, c5, c6, c7):
        if x >= m1:
            m2 = m1
            m1 = x
        elif x > m2:
            m2 = x
    if m1 + m2 > 9:
        return False
    h1 = c0 + c2 + c4 + c6
    if h1 < 3 or h1 > 12:
        return False
    h2 = c0 + c1 + c4 + c5
    if h2 < 3 or h2 > 12:
        return False
    h3 = c0 + c3 + c4 + c7
    if h3 < 3 or h3 > 12:
        return False
    h4 = c0 + c1 + c2 + c3
    if h4 < 3 or h4 > 12:
        return False
    h5 = c0 + c2 + c5 + c7
    if h5 < 3 or h5 > 12:
        return False
    h6 = c0 + c1 + c6 + c7
    if h6 < 3 or h6 > 12:
        return False
    h7 = c0 + c3 + c5 + c6
    if h7 < 3 or h7 > 12:
        return False
    return True


def find_3bases_plus_u3(c, bit_mask):
    rem = list(c)
    cands_u3 = []
    for a in range(8):
        if rem[a] == 0:
            continue
        for b in range(a, 8):
            if rem[b] - (1 if b == a else 0) == 0:
                continue
            for d in range(b, 8):
                if rem[d] - (1 if d == a else 0) - (1 if d == b else 0) == 0:
                    continue
                p0 = (a & bit_mask).bit_count() & 1
                p1 = (b & bit_mask).bit_count() & 1
                p2 = (d & bit_mask).bit_count() & 1
                if p0 == p1 == p2:
                    continue
                r12 = rem[:]
                r12[a] -= 1
                r12[b] -= 1
                r12[d] -= 1
                if max(r12) > 3:
                    continue
                if any(sum(r12[x] for x in H) > 9 for H in HYPS):
                    continue
                cands_u3.append(((a, b, d), r12))
    for u3_t, r12 in cands_u3:
        r = r12[:]

        def dfs(k, start_i):
            if k == 3:
                return []
            for i in range(start_i, len(AFF4)):
                q = AFF4[i]
                if r[q[0]] and r[q[1]] and r[q[2]] and r[q[3]]:
                    for x in q:
                        r[x] -= 1
                    res = dfs(k + 1, i)
                    for x in q:
                        r[x] += 1
                    if res is not None:
                        return [q] + res
            return None

        bs = dfs(0, 0)
        if bs is not None:
            return bs, u3_t
    return None


def run_section_1_3():
    print("\n=== Section 1.3: All 1,397 G_192-Orbits of 15, det(C_k)=V_4(y)^-1 & eps^-18 U_3 ===")
    rng = random.Random(191333)
    # 1. Exhaustive 70-quadruple check of det(C_k) == V_4(y)^{-1}:
    yl = sample_range_int(rng, 100, 60000, 4)
    ll = lagrange_weights_gf16(yl)
    V4 = 1
    for i in range(4):
        for j in range(i + 1, 4):
            V4 = gf16_mul(V4, yl[i] ^ yl[j])
    invV4 = gf16_inv(V4)
    n_ind = 0
    n_dep = 0
    for quad in combinations(range(8), 4):
        Ck = [[0] * 3 for _ in range(3)]
        for col in range(3):
            for j, x in enumerate(quad):
                if (x >> col) & 1:
                    y0 = ll[j]
                    y1 = gf16_mul(y0, yl[j])
                    y2 = gf16_mul(y1, yl[j])
                    Ck[0][col] ^= y0
                    Ck[1][col] ^= y1
                    Ck[2][col] ^= y2
        detC = (
            gf16_mul(Ck[0][0], gf16_mul(Ck[1][1], Ck[2][2]) ^ gf16_mul(Ck[1][2], Ck[2][1]))
            ^ gf16_mul(Ck[0][1], gf16_mul(Ck[1][0], Ck[2][2]) ^ gf16_mul(Ck[1][2], Ck[2][0]))
            ^ gf16_mul(Ck[0][2], gf16_mul(Ck[1][0], Ck[2][1]) ^ gf16_mul(Ck[1][1], Ck[2][0]))
        )
        if is_affinely_indep_4(quad):
            n_ind += 1
            if detC != invV4:
                fail(f"det(C_k) != V_4(y)^-1 on {quad}")
        else:
            n_dep += 1
            if detC != 0:
                fail(f"det(C_k) != 0 on dependent {quad}")
    if n_ind != 56 or n_dep != 14:
        fail(f"Expected 56 indep / 14 dep 4-subsets, got {n_ind} / {n_dep}")

    # 2. All 1,397 G_192-orbits of 15 finite-field spot-checks:
    seen = set()
    orbits15 = []
    for comp in gen_comps(15, 8):
        canon = min(tuple(comp[g[i]] for i in range(8)) for g in G192)
        if canon not in seen:
            seen.add(canon)
            orbits15.append(canon)
    if len(orbits15) != 1397:
        fail(f"Expected 1,397 G_192-orbits of 15, got {len(orbits15)}")

    wR = sample_range_int(rng, 100, 60000, 15)
    lamR = lagrange_weights_gf16(wR)
    pows_pre = []
    for q in range(15):
        p = [lamR[q]]
        for _ in range(13):
            p.append(gf16_mul(p[-1], wR[q]))
        pows_pre.append(p)

    win_orbits = []
    fail_orbits = []
    for comp in orbits15:
        pred = h10_15_edmonds(*comp)
        atom_of = [code for code, sz in enumerate(comp) for _ in range(sz)]
        any_nz = False
        for k0 in range(3):
            cols_ord = [k0] + [j for j in range(3) if j != k0]
            H = [[0] * 10 for _ in range(10)]
            for q in range(15):
                a = atom_of[q]
                pq = pows_pre[q]
                if (a >> cols_ord[0]) & 1:
                    for r in range(10):
                        for m in range(4):
                            H[r][m] ^= pq[r + m]
                if (a >> cols_ord[1]) & 1:
                    for r in range(10):
                        for m in range(3):
                            H[r][4 + m] ^= pq[r + m]
                if (a >> cols_ord[2]) & 1:
                    for r in range(10):
                        for m in range(3):
                            H[r][7 + m] ^= pq[r + m]
            if gf16_det(H) != 0:
                any_nz = True
                break
        if any_nz != pred:
            fail(f"H_10^(15) mismatch on {comp}: any_nz={any_nz}, pred={pred}")
        if pred:
            win_orbits.append(comp)
        else:
            fail_orbits.append(comp)
    if len(win_orbits) != 467 or len(fail_orbits) != 930:
        fail(f"Expected 467 win / 930 fail orbits of 15, got {len(win_orbits)} / {len(fail_orbits)}")

    # 3. Verify explicit 3-affine-base + non-monochrome U_3 packing on ALL 467/467 winning orbits,
    #    and verify exact eps^{-18} closed-form Laurent formula on 15 diverse winning orbits!
    laurent_targets = []
    for idx_w, comp in enumerate(win_orbits):
        found = None
        for k0, mask in ((0, 1), (1, 2), (2, 4)):
            res = find_3bases_plus_u3(comp, mask)
            if res is not None:
                found = (k0, res)
                break
        if found is None:
            fail(f"No 3-base + non-monochrome U_3 packing found on winning orbit {comp}")
        if idx_w % 31 == 0 and len(laurent_targets) < 15:
            laurent_targets.append((comp, found))
    if len(laurent_targets) != 15:
        fail(f"Expected 15 diverse Laurent targets, got {len(laurent_targets)}")

    z3 = sample_range_int(rng, 100, 10000, 3)
    u3w = sample_range_int(rng, 10001, 20000, 3)
    ys = sample_range_int(rng, 20001, 55000, 12)
    V3 = gf16_mul(gf16_mul(z3[0] ^ z3[1], z3[0] ^ z3[2]), z3[1] ^ z3[2])
    base_fac = gf16_inv(gf16_pow(V3, 6))
    lam_u3 = lagrange_weights_gf16(u3w)
    for ci in range(3):
        Dk = 1
        for ell in range(3):
            if ell != ci:
                Dk = gf16_mul(Dk, z3[ci] ^ z3[ell])
        Ek = 1
        for wu in u3w:
            Ek = gf16_mul(Ek, z3[ci] ^ wu)
        qk = gf16_inv(gf16_mul(Dk, Ek))
        yl_c = ys[4 * ci : 4 * ci + 4]
        V4y = 1
        for i in range(4):
            for j in range(i + 1, 4):
                V4y = gf16_mul(V4y, yl_c[i] ^ yl_c[j])
        base_fac = gf16_mul(base_fac, gf16_mul(gf16_pow(qk, 3), gf16_inv(V4y)))

    for comp, (k0, (bs, u3_t)) in laurent_targets:
        cols_ord = [k0] + [j for j in range(3) if j != k0]
        ws_L = []
        atom_of = []
        for ci, q in enumerate(bs):
            yl_c = ys[4 * ci : 4 * ci + 4]
            for j, a in enumerate(q):
                ws_L.append(l_add(l_const(z3[ci], 0), l_const(yl_c[j], 1)))
                atom_of.append(a)
        u3_sum = 0
        for j, a in enumerate(u3_t):
            ws_L.append(l_const(u3w[j], 0))
            atom_of.append(a)
            if (a >> k0) & 1:
                u3_sum ^= lam_u3[j]
        if tuple(atom_of.count(a) for a in range(8)) != comp or u3_sum == 0:
            fail(f"Invalid packing or monochrome U_3 on {comp}")
        pred = gf16_mul(base_fac, u3_sum)
        lam_L = []
        for i in range(15):
            p = l_const(1, 0)
            for j in range(15):
                if i != j:
                    p = l_mul(p, l_add(ws_L[i], ws_L[j]), rel_prec=10)
            lam_L.append(l_inv(p, rel_prec=10))
        H10_L = [[None] * 10 for _ in range(10)]
        for q in range(15):
            pows = [lam_L[q]]
            for _ in range(13):
                pows.append(l_mul(pows[-1], ws_L[q], rel_prec=10))
            a = atom_of[q]
            if (a >> cols_ord[0]) & 1:
                for r in range(10):
                    for m in range(4):
                        H10_L[r][m] = l_add(H10_L[r][m], pows[r + m])
            if (a >> cols_ord[1]) & 1:
                for r in range(10):
                    for m in range(3):
                        H10_L[r][4 + m] = l_add(H10_L[r][4 + m], pows[r + m])
            if (a >> cols_ord[2]) & 1:
                for r in range(10):
                    for m in range(3):
                        H10_L[r][7 + m] = l_add(H10_L[r][7 + m], pows[r + m])
        dH = l_det(H10_L, rel_prec=10)
        if dH is None or l_is_zero_o(dH) or dH[0] != -18 or dH[1][0] != pred or pred == 0:
            fail(f"Prop. 4.8 Step 2 eps^-18 mismatch on {comp}: got {dH}, pred (-18, {hex(pred)})")

    print("  1.3 PASS: 56/56 det(C_k)=V_4(y)^-1; 1,397/1,397 orbits (467 win / 930 fail); 467/467 packings; 15/15 eps^-18 EXACT!")
    return orbits15


# =============================================================================
# Section 2A: Exact 40x40 Bordered GF(32) N * N^{-1} = I_40 Certifier
# =============================================================================
WS32_CANDS = (
    list(range(19)),
    list(range(1, 20)),
    list(range(2, 21)),
    [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 1, 3, 5],
    [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 0, 2, 4],
    [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 1, 4, 7, 10, 13, 16, 19, 22],
)
WS32_PRE = []
for _ws in WS32_CANDS:
    if len(set(_ws)) != 19:
        fail("Duplicate GF(32) points")
    _lam = []
    for _i in range(19):
        _p = 1
        for _j in range(19):
            if _i != _j:
                _p = GF32_MUL[_p][_ws[_i] ^ _ws[_j]]
        _lam.append(GF32_INV[_p])
    _wp = [[1] for _ in range(19)]
    for _u in range(19):
        for _ in range(15):
            _wp[_u].append(GF32_MUL[_wp[_u][-1]][_ws[_u]])
    _wt3 = [[0] * 19 for _ in range(19)]
    _wt2 = [[0] * 19 for _ in range(19)]
    for _u in range(19):
        for _v in range(19):
            if _u != _v:
                _d = _ws[_u] ^ _ws[_v]
                _d2 = GF32_MUL[_d][_d]
                _d3 = GF32_MUL[_d2][_d]
                _ll = GF32_MUL[_lam[_u]][_lam[_v]]
                _wt2[_u][_v] = GF32_MUL[_ll][_d2]
                _wt3[_u][_v] = GF32_MUL[_ll][_d3]
    WS32_PRE.append((_wp, _wt3, _wt2))

PAIRS39 = [(i, j) for i in range(13) for j in range(3)]


def certify_leaf_40_gf32_strict(rows19):
    """Validate 19-tournament and directly certify non-singularity of 40x40 bordered N_{19,L}
    over GF(32) via Gauss-Jordan inversion AND full 1,600-entry check N * N^{-1} == I_40.
    """
    require_tournament_rows(rows19, 19)
    for ci, (wp, wt3_uv, wt2_uv) in enumerate(WS32_PRE):
        S = [[0] * 15 for _ in range(15)]
        P = [[0] * 3 for _ in range(13)]
        for u in range(19):
            ru = rows19[u]
            wpu = wp[u]
            w3u = wt3_uv[u]
            w2u = wt2_uv[u]
            for v in range(19):
                if not ((ru >> v) & 1):
                    continue
                wpv = wp[v]
                wt3 = w3u[v]
                wt2 = w2u[v]
                for p in range(15):
                    c3 = GF32_MUL[wt3][wpu[p]]
                    Sp = S[p]
                    mc3 = GF32_MUL[c3]
                    for q in range(15):
                        Sp[q] ^= mc3[wpv[q]]
                for p in range(13):
                    c2 = GF32_MUL[wt2][wpu[p]]
                    Pp = P[p]
                    mc2 = GF32_MUL[c2]
                    for q in range(3):
                        Pp[q] ^= mc2[wpv[q]]
        N = [[0] * 40 for _ in range(40)]
        for ri, (i1, j1) in enumerate(PAIRS39):
            Nr = N[ri]
            for cj, (i2, j2) in enumerate(PAIRS39):
                Nr[cj] = S[i1 + j2][j1 + i2]
            pv = P[i1][j1]
            Nr[39] = pv
            N[39][ri] = pv
        A = [N[i][:] + [1 if i == j else 0 for j in range(40)] for i in range(40)]
        ok = True
        for col in range(40):
            piv = -1
            for r in range(col, 40):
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
            for j in range(col, 80):
                rc[j] = mul_inv[rc[j]]
            for r in range(40):
                if r != col and A[r][col] != 0:
                    rr = A[r]
                    mf = GF32_MUL[rr[col]]
                    for j in range(col, 80):
                        if rc[j]:
                            rr[j] ^= mf[rc[j]]
        if not ok:
            continue
        Ninv = [A[i][40:] for i in range(40)]
        for i in range(40):
            Ni = N[i]
            acc = [0] * 40
            for k in range(40):
                nik = Ni[k]
                if nik == 0:
                    continue
                mk = GF32_MUL[nik]
                nk = Ninv[k]
                for j in range(40):
                    v = nk[j]
                    if v:
                        acc[j] ^= mk[v]
            for j in range(40):
                if acc[j] != (1 if i == j else 0):
                    fail(f"40x40 N * N^-1 != I_40 at ({i}, {j}) on point set {ci}")
        return ci
    fail("40x40 GF(32) certification failed on all candidate point sets!")


def is_H10_free_19(rows19):
    FULL = (1 << 19) - 1
    for a in range(19):
        ra = rows19[a]
        for b in range(a + 1, 19):
            rb = rows19[b]
            dab = ra ^ rb
            for c in range(b + 1, 19):
                rc = rows19[c]
                dac = ra ^ rc
                for d in range(c + 1, 19):
                    rd = rows19[d]
                    dad = ra ^ rd
                    m = FULL ^ ((1 << a) | (1 << b) | (1 << c) | (1 << d))
                    b0 = m & ~dab
                    b1 = m & dab
                    b00 = b0 & ~dac
                    b01 = b1 & ~dac
                    b10 = b0 & dac
                    b11 = b1 & dac
                    if h10_15_edmonds(
                        (b00 & ~dad).bit_count(),
                        (b01 & ~dad).bit_count(),
                        (b10 & ~dad).bit_count(),
                        (b11 & ~dad).bit_count(),
                        (b00 & dad).bit_count(),
                        (b01 & dad).bit_count(),
                        (b10 & dad).bit_count(),
                        (b11 & dad).bit_count(),
                    ):
                        return False
    return True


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
                for d in range(c + 1, 18):
                    rd = rows18[d]
                    dad = ra ^ rd
                    m = FULL ^ ((1 << a) | (1 << b) | (1 << c) | (1 << d))
                    b0 = m & ~dab
                    b1 = m & dab
                    b00 = b0 & ~dac
                    b01 = b1 & ~dac
                    b10 = b0 & dac
                    b11 = b1 & dac
                    if h9_14_edmonds(
                        (b00 & ~dad).bit_count(),
                        (b01 & ~dad).bit_count(),
                        (b10 & ~dad).bit_count(),
                        (b11 & ~dad).bit_count(),
                        (b00 & dad).bit_count(),
                        (b01 & dad).bit_count(),
                        (b10 & dad).bit_count(),
                        (b11 & dad).bit_count(),
                    ):
                        return False
    return True


# =============================================================================
# Section 2B: Precomputed Q32 / SWAP1 / SWAP2 / SWAP3 Tables
# =============================================================================
Q32_ADJ = []
for _t in range(32):
    _adj = [[0] * 4 for _ in range(4)]
    _adj[0][1] = 1
    _adj[1][0] = 0
    _pairs5 = ((0, 2), (0, 3), (1, 2), (1, 3), (2, 3))
    for _bi, (_i, _j) in enumerate(_pairs5):
        _b = (_t >> _bi) & 1
        _adj[_i][_j] = _b
        _adj[_j][_i] = 1 - _b
    Q32_ADJ.append(_adj)

SWAP1_TMASKS = {}
for _qd in range(4):
    _qa, _qb, _qc = [i for i in range(4) if i != _qd]
    for _lp in (0, 1):
        _tm = [0] * 8
        for _t, _adj in enumerate(Q32_ADJ):
            _c = (
                (_adj[_qd][_qa] ^ _adj[_qd][_qb])
                | ((_adj[_qd][_qa] ^ _adj[_qd][_qc]) << 1)
                | ((_adj[_qd][_qa] ^ _lp) << 2)
            )
            _tm[_c] |= 1 << _t
        SWAP1_TMASKS[(_qd, _lp)] = tuple(_tm)

SWAP2_PAIRS = []
for _qa in range(4):
    for _qb in range(_qa + 1, 4):
        _qc, _qd = [i for i in range(4) if i != _qa and i != _qb]
        _tab = []
        for _m4 in range(16):
            _lcu = (_m4 >> 0) & 1
            _lcv = (_m4 >> 1) & 1
            _ldu = (_m4 >> 2) & 1
            _ldv = (_m4 >> 3) & 1
            _by_pair = {}
            for _t, _adj in enumerate(Q32_ADJ):
                _cc = (
                    (_adj[_qc][_qa] ^ _adj[_qc][_qb])
                    | ((_adj[_qc][_qa] ^ _lcu) << 1)
                    | ((_adj[_qc][_qa] ^ _lcv) << 2)
                )
                _cd = (
                    (_adj[_qd][_qa] ^ _adj[_qd][_qb])
                    | ((_adj[_qd][_qa] ^ _ldu) << 1)
                    | ((_adj[_qd][_qa] ^ _ldv) << 2)
                )
                _by_pair[(_cc, _cd)] = _by_pair.get((_cc, _cd), 0) | (1 << _t)
            _tab.append(tuple(_by_pair.items()))
        SWAP2_PAIRS.append((_qa, _qb, _qc, _qd, tuple(_tab)))

SWAP3_QA = []
for _qa in range(4):
    _qb, _qc, _qd = [i for i in range(4) if i != _qa]
    _by_bits = {}
    for _t, _adj in enumerate(Q32_ADJ):
        _key = (_adj[_qb][_qa], _adj[_qc][_qa], _adj[_qd][_qa])
        _by_bits[_key] = _by_bits.get(_key, 0) | (1 << _t)
    _b8 = tuple((k[0], k[1], k[2], km) for k, km in _by_bits.items())
    SWAP3_QA.append((_qa, _qb, _qc, _qd, _b8))


def make_blowup(block_specs):
    n = sum(len(b) for b in block_specs)
    rows = [0] * n
    off = 0
    offs = []
    for b in block_specs:
        offs.append((off, len(b)))
        for i, m in enumerate(b):
            for j in range(len(b)):
                if (m >> j) & 1:
                    rows[off + i] |= 1 << (off + j)
        off += len(b)
    for bi in range(len(offs)):
        o1, l1 = offs[bi]
        for bj in range(bi + 1, len(offs)):
            o2, l2 = offs[bj]
            for u in range(o1, o1 + l1):
                for v in range(o2, o2 + l2):
                    rows[u] |= 1 << v
    return rows


def run_section_2_0(orbits15):
    print("\n=== Section 2.0: Case-2 Orbits, Brute-Force Cross-Checks & Non-Vacuity ===")
    case2_orbs = []
    for canon in orbits15:
        if h10_15_edmonds(*canon):
            continue
        ok_prev = False
        for x in range(8):
            if canon[x] > 0:
                c14 = list(canon)
                c14[x] -= 1
                if h9_14_edmonds(*c14):
                    ok_prev = True
                    break
        if ok_prev:
            case2_orbs.append(canon)
    case2_orbs.sort(key=lambda c: (max(c), -sum(1 for x in c if x > 0), tuple(sorted(c, reverse=True)), c))
    rank_map = {}
    for idx, canon in enumerate(case2_orbs):
        for g in G192:
            rank_map[tuple(canon[g[i]] for i in range(8))] = idx
    if len(case2_orbs) != 85 or len(rank_map) != 11256:
        fail(f"Expected 85 Case-2 orbits (11,256 lookup tuples), got {len(case2_orbs)} ({len(rank_map)})")

    # Independent brute-force cross-check of SWAP1/SWAP2/SWAP3 on 500 random normalized 19-tournaments:
    rng = random.Random(1913320)
    FULL15 = (1 << 15) - 1
    FULL19 = (1 << 19) - 1
    for _ in range(500):
        rows = [0] * 19
        for i in range(19):
            for j in range(i + 1, 19):
                if rng.randrange(2):
                    rows[i] |= 1 << j
                else:
                    rows[j] |= 1 << i
        # Normalize 15 -> U = {0..14}, then if 16 -> 15 reverse all arcs and Seidel-switch U:
        for u in range(15):
            if not ((rows[15] >> u) & 1):
                for v in range(19):
                    if v != u:
                        rows[u] ^= 1 << v
                        rows[v] ^= 1 << u
        if not ((rows[15] >> 16) & 1):
            rows = [FULL19 ^ (1 << u) ^ rows[u] for u in range(19)]
            for u in range(15):
                for v in range(15, 19):
                    rows[u] ^= 1 << v
                    rows[v] ^= 1 << u
        if (rows[15] & FULL15) != FULL15 or not ((rows[15] >> 16) & 1):
            fail("Section 2.0 normalizer did not achieve 15 -> U and 15 -> 16")
        t_true = (
            (((rows[15] >> 17) & 1) << 0)
            | (((rows[15] >> 18) & 1) << 1)
            | (((rows[16] >> 17) & 1) << 2)
            | (((rows[16] >> 18) & 1) << 3)
            | (((rows[17] >> 18) & 1) << 4)
        )
        rf = [rows[15 + k] & FULL15 for k in range(4)]

        def brute_cnt(q0, q1, q2, q3):
            r0, r1, r2, r3 = rows[q0], rows[q1], rows[q2], rows[q3]
            m15 = FULL19 ^ ((1 << q0) | (1 << q1) | (1 << q2) | (1 << q3))
            d1 = r0 ^ r1
            d2 = r0 ^ r2
            d3 = r0 ^ r3
            b0 = m15 & ~d1
            b1 = m15 & d1
            b00 = b0 & ~d2
            b01 = b1 & ~d2
            b10 = b0 & d2
            b11 = b1 & d2
            return (
                (b00 & ~d3).bit_count(),
                (b01 & ~d3).bit_count(),
                (b10 & ~d3).bit_count(),
                (b11 & ~d3).bit_count(),
                (b00 & d3).bit_count(),
                (b01 & d3).bit_count(),
                (b10 & d3).bit_count(),
                (b11 & d3).bit_count(),
            )

        p = rng.randrange(15)
        mp = rows[p] & FULL15
        m14 = FULL15 ^ (1 << p)
        for qd in range(4):
            qa, qb, qc = [i for i in range(4) if i != qd]
            dab = rf[qa] ^ rf[qb]
            dac = rf[qa] ^ rf[qc]
            dp = mp ^ (rf[qa] & m14)
            cnt14 = [
                (m14 & ~dab & ~dac & ~dp).bit_count(),
                (m14 & dab & ~dac & ~dp).bit_count(),
                (m14 & ~dab & dac & ~dp).bit_count(),
                (m14 & dab & dac & ~dp).bit_count(),
                (m14 & ~dab & ~dac & dp).bit_count(),
                (m14 & dab & ~dac & dp).bit_count(),
                (m14 & ~dab & dac & dp).bit_count(),
                (m14 & dab & dac & dp).bit_count(),
            ]
            tmasks = SWAP1_TMASKS[(qd, (rf[qd] >> p) & 1)]
            code_qd = [c for c in range(8) if (tmasks[c] >> t_true) & 1]
            if len(code_qd) != 1:
                fail("SWAP1_TMASKS partition error")
            cnt14[code_qd[0]] += 1
            if tuple(cnt14) != brute_cnt(15 + qa, 15 + qb, 15 + qc, p):
                fail("1-swap cross-check mismatch")

        u, v = sample_range_int(rng, 0, 15, 2)
        mu = rows[u] & FULL15
        mv = rows[v] & FULL15
        m13 = FULL15 ^ ((1 << u) | (1 << v))
        for qa, qb, qc, qd, tab in SWAP2_PAIRS:
            dab = rf[qa] ^ rf[qb]
            dau = rf[qa] ^ mu
            dav = rf[qa] ^ mv
            b0 = m13 & ~dab
            b1 = m13 & dab
            b00 = b0 & ~dau
            b01 = b1 & ~dau
            b10 = b0 & dau
            b11 = b1 & dau
            cnt13 = [
                (b00 & ~dav).bit_count(),
                (b01 & ~dav).bit_count(),
                (b10 & ~dav).bit_count(),
                (b11 & ~dav).bit_count(),
                (b00 & dav).bit_count(),
                (b01 & dav).bit_count(),
                (b10 & dav).bit_count(),
                (b11 & dav).bit_count(),
            ]
            m4 = (
                ((rf[qc] >> u) & 1)
                | (((rf[qc] >> v) & 1) << 1)
                | (((rf[qd] >> u) & 1) << 2)
                | (((rf[qd] >> v) & 1) << 3)
            )
            found_p = [pr for pr, km in tab[m4] if (km >> t_true) & 1]
            if len(found_p) != 1:
                fail("SWAP2_PAIRS partition error")
            cnt13[found_p[0][0]] += 1
            cnt13[found_p[0][1]] += 1
            if tuple(cnt13) != brute_cnt(15 + qa, 15 + qb, u, v):
                fail("2-swap cross-check mismatch")

        va, vb, vc = sample_range_int(rng, 0, 15, 3)
        ma = rows[va] & FULL15
        mb = rows[vb] & FULL15
        mc = rows[vc] & FULL15
        m12 = FULL15 ^ ((1 << va) | (1 << vb) | (1 << vc))
        for qa, qb, qc, qd, b8 in SWAP3_QA:
            d1 = rf[qa] ^ ma
            d2 = rf[qa] ^ mb
            d3 = rf[qa] ^ mc
            b0 = m12 & ~d1
            b1 = m12 & d1
            b00 = b0 & ~d2
            b01 = b1 & ~d2
            b10 = b0 & d2
            b11 = b1 & d2
            cnt12 = [
                (b00 & ~d3).bit_count(),
                (b01 & ~d3).bit_count(),
                (b10 & ~d3).bit_count(),
                (b11 & ~d3).bit_count(),
                (b00 & d3).bit_count(),
                (b01 & d3).bit_count(),
                (b10 & d3).bit_count(),
                (b11 & d3).bit_count(),
            ]
            eb = ((rf[qb] >> va) & 1) | (((rf[qb] >> vb) & 1) << 1) | (((rf[qb] >> vc) & 1) << 2)
            ec = ((rf[qc] >> va) & 1) | (((rf[qc] >> vb) & 1) << 1) | (((rf[qc] >> vc) & 1) << 2)
            ed = ((rf[qd] >> va) & 1) | (((rf[qd] >> vb) & 1) << 1) | (((rf[qd] >> vc) & 1) << 2)
            found3 = [(ba, bb, bc) for ba, bb, bc, km in b8 if (km >> t_true) & 1]
            if len(found3) != 1:
                fail("SWAP3_QA partition error")
            ba, bb, bc = found3[0]
            cnt12[eb ^ (7 if ba else 0)] += 1
            cnt12[ec ^ (7 if bb else 0)] += 1
            cnt12[ed ^ (7 if bc else 0)] += 1
            if tuple(cnt12) != brute_cnt(15 + qa, va, vb, vc):
                fail("3-swap cross-check mismatch")

    # Non-vacuity checks on T_6[C_3^5, S_4] and T_7[C_3^6, T_1]:
    C3 = [0b010, 0b100, 0b001]
    S4 = [0b0110, 0b1100, 0b1000, 0b0001]
    T1 = [0]
    nv1 = make_blowup([C3] * 5 + [S4])
    nv2 = make_blowup([C3] * 6 + [T1])
    if not is_H10_free_19(nv1) or not is_H10_free_19(nv2):
        fail("Non-vacuity witnesses are not H_10^(15)-free")
    ci1 = certify_leaf_40_gf32_strict(nv1)
    ci2 = certify_leaf_40_gf32_strict(nv2)
    print(f"  2.0 PASS: 85 Case-2 orbits (11,256 lookup entries); 500/500 1/2/3-swap cross-checks EXACT; T_6[C_3^5,S_4] (pt #{ci1}) & T_7[C_3^6,T_1] (pt #{ci2}) CERTIFIED!")
    return case2_orbs, rank_map


# =============================================================================
# Section 2.1: Case 1 — Self-Contained N=18,(12,3) Re-Enumeration -> 61 Verified
#              Canonical Classes (403/403 153-Arc Witnesses) -> 166 Certified Leaves
# =============================================================================
def rooted_17(rows18, r):
    sw = 0
    for v in range(18):
        if v != r and not ((rows18[r] >> v) & 1):
            sw |= 1 << v
    verts = [v for v in range(18) if v != r]
    r17 = [0] * 17
    for i, u in enumerate(verts):
        su = (sw >> u) & 1
        ru = rows18[u]
        m = 0
        for j, v in enumerate(verts):
            if i != j and (((ru >> v) & 1) ^ su ^ ((sw >> v) & 1)):
                m |= 1 << j
        r17[i] = m
    return r17, sw, verts


def find_t17_iso(A, B):
    scA = [r.bit_count() for r in A]
    scB = [r.bit_count() for r in B]
    if sorted(scA) != sorted(scB):
        return None
    colA = scA[:]
    colB = scB[:]
    for _ in range(3):
        nA = [(colA[u], tuple(sorted(colA[v] for v in range(17) if (A[u] >> v) & 1))) for u in range(17)]
        nB = [(colB[u], tuple(sorted(colB[v] for v in range(17) if (B[u] >> v) & 1))) for u in range(17)]
        if sorted(nA) != sorted(nB):
            return None
        uniq = {k: i for i, k in enumerate(sorted(set(nA)))}
        colA = [uniq[x] for x in nA]
        colB = [uniq[x] for x in nB]
    cands = [[j for j in range(17) if colB[j] == colA[i]] for i in range(17)]
    order = sorted(range(17), key=lambda i: len(cands[i]))
    perm = [-1] * 17
    used = 0

    def dfs(idx):
        nonlocal used
        if idx == 17:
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


def find_switching_rev_iso_18(T1, T2):
    """Find and EXPLICITLY VERIFY on all 153 unordered pairs an exact witness (sw, perm, rev)
    mapping 18-tournament T1 to T2 under Seidel(sw), relabeling perm, and arc-reversal rev.
    """
    FULL18 = (1 << 18) - 1
    for rev in (0, 1):
        T1e = T1 if rev == 0 else [FULL18 ^ (1 << u) ^ T1[u] for u in range(18)]
        A17, swA, vA = rooted_17(T1e, 0)
        scA = sorted(r.bit_count() for r in A17)
        for r2 in range(18):
            B17, swB, vB = rooted_17(T2, r2)
            if sorted(r.bit_count() for r in B17) != scA:
                continue
            p17 = find_t17_iso(A17, B17)
            if p17 is not None:
                perm = [0] * 18
                perm[0] = r2
                for i in range(17):
                    perm[vA[i]] = vB[p17[i]]
                sw = 0
                for u in range(18):
                    if ((swA >> u) & 1) ^ ((swB >> perm[u]) & 1):
                        sw |= 1 << u
                if len(set(perm)) != 18:
                    fail("Non-bijective perm in 18-vertex witness")
                for u in range(18):
                    su = (sw >> u) & 1
                    pu = perm[u]
                    for v in range(u + 1, 18):
                        lhs = ((T1[u] >> v) & 1) ^ rev ^ su ^ ((sw >> v) & 1)
                        rhs = (T2[pu] >> perm[v]) & 1
                        if lhs != rhs:
                            fail(f"153-arc witness mismatch at ({u}, {v})")
                return sw, perm, rev
    return None


def odd4_sig_18(rows18):
    deg = [0] * 18
    for a in range(18):
        ra = rows18[a]
        for b in range(a + 1, 18):
            rb = rows18[b]
            ab = (ra >> b) & 1
            for c in range(b + 1, 18):
                rc = rows18[c]
                ac = (ra >> c) & 1
                bc = (rb >> c) & 1
                for d in range(c + 1, 18):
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


def h9_cond_13(c0, c1, c2, c3, c4, c5, c6, c7):
    if c0 > 4 or c1 > 4 or c2 > 4 or c3 > 4 or c4 > 4 or c5 > 4 or c6 > 4 or c7 > 4:
        return False
    s0 = c0 + c1
    s1 = c2 + c3
    s2 = c4 + c5
    s3 = c6 + c7
    if s0 > 6 or s1 > 6 or s2 > 6 or s3 > 6:
        return False
    if s0 + s1 > 10 or s0 + s2 > 10 or s0 + s3 > 10 or s1 + s2 > 10 or s1 + s3 > 10 or s2 + s3 > 10:
        return False
    for h in (c0 + c2 + c4 + c6, c0 + c3 + c4 + c7, c0 + c2 + c5 + c7, c0 + c3 + c5 + c6):
        if h < 2 or h > 11:
            return False
    return True


def enumerate_all_H9_free_18_and_classify():
    """Self-contained re-enumeration of all 403 H_9^(14)-free 18-tournaments from Prop. 4.7 (N=18,(12,3)),
    mapping EVERY SINGLE ONE (403/403, including identity checks on all 61 representatives) via an
    explicitly verified 153-arc witness (sw, perm, rev) onto 61 canonical classes.
    """
    t0 = time.monotonic_ns()
    buckets = {}
    canon_reps = []
    verified_witnesses = 0

    def register_leaf_18(rows18):
        nonlocal verified_witnesses
        require_tournament_rows(rows18, 18)
        sig = odd4_sig_18(rows18)
        for rep_idx in buckets.get(sig, ()):
            if find_switching_rev_iso_18(rows18, canon_reps[rep_idx]) is not None:
                verified_witnesses += 1
                return
        if find_switching_rev_iso_18(rows18, rows18) is None:
            fail("Identity 153-arc witness failed on new representative")
        rep_idx = len(canon_reps)
        canon_reps.append(rows18[:])
        buckets.setdefault(sig, []).append(rep_idx)
        verified_witnesses += 1

    # --- N=18,(12,3) Case 1: E_1..E_4 + 1 vertex ---
    C3 = [0b010, 0b100, 0b001]
    S4 = [0b0110, 0b1100, 0b1000, 0b0001]
    T1 = [0]
    CANON_17 = (
        make_blowup([C3, C3, C3, S4, S4]),
        make_blowup([C3, C3, C3, C3, S4, T1]),
        make_blowup([C3, C3, C3, C3, T1, S4]),
        make_blowup([C3, C3, C3, C3, C3, T1, T1]),
    )
    FULL17 = (1 << 17) - 1
    FAST_TRI_17 = (
        (0, 1, 2), (0, 3, 6), (0, 4, 9), (1, 5, 10), (2, 7, 12), (3, 8, 13),
        (4, 11, 14), (5, 12, 15), (6, 13, 16), (0, 6, 12), (1, 8, 15), (2, 9, 16),
    )
    c1_18 = 0
    for rows17 in CANON_17:
        hot4 = []
        for a in range(17):
            ra = rows17[a]
            for b in range(a + 1, 17):
                rb = rows17[b]
                dab = ra ^ rb
                for c in range(b + 1, 17):
                    rc = rows17[c]
                    dac = ra ^ rc
                    for d in range(c + 1, 17):
                        rd = rows17[d]
                        dad = ra ^ rd
                        m13 = FULL17 ^ ((1 << a) | (1 << b) | (1 << c) | (1 << d))
                        b0 = m13 & ~dab
                        b1 = m13 & dab
                        b00 = b0 & ~dac
                        b01 = b1 & ~dac
                        b10 = b0 & dac
                        b11 = b1 & dac
                        cnt = [
                            (b00 & ~dad).bit_count(), (b01 & ~dad).bit_count(),
                            (b10 & ~dad).bit_count(), (b11 & ~dad).bit_count(),
                            (b00 & dad).bit_count(), (b01 & dad).bit_count(),
                            (b10 & dad).bit_count(), (b11 & dad).bit_count(),
                        ]
                        if max(cnt) > 5:
                            continue
                        wcm = 0
                        for code in range(8):
                            cnt[code] += 1
                            if h9_14_edmonds(*cnt):
                                wcm |= 1 << code
                            cnt[code] -= 1
                        if wcm:
                            hot4.append((a, b, c, d, wcm))
        fast3 = []
        for a, b, c in FAST_TRI_17:
            ra = rows17[a]
            dab = ra ^ rows17[b]
            dac = ra ^ rows17[c]
            m14 = FULL17 ^ ((1 << a) | (1 << b) | (1 << c))
            b0 = m14 & ~dab
            b1 = m14 & dab
            fast3.append((ra & m14, b0 & ~dac, b1 & ~dac, b0 & dac, b1 & dac))
        for m_hi in range(1 << 16):
            m = m_hi << 1
            dead = False
            for a, b, c, d, wcm in hot4:
                ma = (m >> a) & 1
                code = (ma ^ ((m >> b) & 1)) | ((ma ^ ((m >> c) & 1)) << 1) | ((ma ^ ((m >> d) & 1)) << 2)
                if (wcm >> code) & 1:
                    dead = True
                    break
            if dead:
                continue
            for ram, b00, b01, b10, b11 in fast3:
                dam = ram ^ m
                if h9_14_edmonds(
                    (b00 & ~dam).bit_count(), (b01 & ~dam).bit_count(),
                    (b10 & ~dam).bit_count(), (b11 & ~dam).bit_count(),
                    (b00 & dam).bit_count(), (b01 & dam).bit_count(),
                    (b10 & dam).bit_count(), (b11 & dam).bit_count(),
                ):
                    dead = True
                    break
            if dead:
                continue
            r18 = [rows17[u] | ((((m >> u) & 1) ^ 1) << 17) for u in range(17)] + [m]
            if is_H9_free_18(r18):
                c1_18 += 1
                register_leaf_18(r18)
    if c1_18 != 222:
        fail(f"Expected 222 N=18 Case-1 leaves, got {c1_18}")

    # --- N=18,(12,3) Case 2: 145 ranked Case-2 G_192-orbits of 14 ---
    seen14 = set()
    c2_orbs_14 = []
    for comp in gen_comps(14, 8):
        canon = min(tuple(comp[g[i]] for i in range(8)) for g in G192)
        if canon in seen14:
            continue
        seen14.add(canon)
        if h9_14_edmonds(*canon) or max(canon) > 5:
            continue
        ok_p = False
        for g in G192:
            cg = [canon[g[i]] for i in range(8)]
            for x in range(8):
                if cg[x] > 0:
                    cg[x] -= 1
                    if h9_cond_13(*cg):
                        ok_p = True
                        break
                    cg[x] += 1
            if ok_p:
                break
        if ok_p:
            c2_orbs_14.append(canon)
    c2_orbs_14.sort(key=lambda c: (max(c), -sum(1 for x in c if x > 0), tuple(sorted(c, reverse=True)), c))
    rmap14 = {}
    for idx, canon in enumerate(c2_orbs_14):
        for g in G192:
            rmap14[tuple(canon[g[i]] for i in range(8))] = idx
    if len(c2_orbs_14) != 145 or len(rmap14) != 18004:
        fail(f"Expected 145 N=18 Case-2 orbits (18,004 lookup tuples), got {len(c2_orbs_14)} ({len(rmap14)})")

    FULL14 = (1 << 14) - 1
    FULL18 = (1 << 18) - 1
    FULL32 = (1 << 32) - 1
    c2_18 = 0
    for my_idx, comp in enumerate(c2_orbs_14):
        atoms = []
        code_of = []
        cur = 0
        for code in range(8):
            if comp[code] > 0:
                atoms.append(list(range(cur, cur + comp[code])))
                code_of.extend([code] * comp[code])
                cur += comp[code]
        rf = [FULL14, 0, 0, 0]
        for q in range(14):
            c = code_of[q]
            if not ((c >> 0) & 1):
                rf[1] |= 1 << q
            if not ((c >> 1) & 1):
                rf[2] |= 1 << q
            if not ((c >> 2) & 1):
                rf[3] |= 1 << q

        def kills14(c0, c1, c2, c3, c4, c5, c6, c7):
            if h9_14_edmonds(c0, c1, c2, c3, c4, c5, c6, c7):
                return True
            r = rmap14.get((c0, c1, c2, c3, c4, c5, c6, c7))
            return r is not None and r < my_idx

        # Build domains in ascending nf order so empty-domain orbits abort immediately (zero change to search set!):
        p_specs = []
        for p in range(14):
            ap = next(A for A in atoms if p in A)
            idx_p = ap.index(p)
            req1 = (1 << ap[idx_p + 1]) if idx_p + 1 < len(ap) else 0
            req0 = (1 << ap[idx_p - 1]) if idx_p - 1 >= 0 else 0
            free_q = [q for q in range(14) if q != p and not (((req1 | req0) >> q) & 1)]
            p_specs.append((len(free_q), p, req1, free_q))
        p_specs.sort()
        doms = [None] * 14
        empty_dom = False
        for nf, p, req1, free_q in p_specs:
            m13 = FULL14 ^ (1 << p)
            sw1 = []
            for qd in range(4):
                qa, qb, qc = [i for i in range(4) if i != qd]
                dab = rf[qa] ^ rf[qb]
                dac = rf[qa] ^ rf[qc]
                b0 = m13 & ~dab
                b1 = m13 & dab
                sw1.append((rf[qa] & m13, b0 & ~dac, b1 & ~dac, b0 & dac, b1 & dac, SWAP1_TMASKS[(qd, (rf[qd] >> p) & 1)]))
            valid = []
            for sub in range(1 << nf):
                m = req1
                for j in range(nf):
                    if (sub >> j) & 1:
                        m |= 1 << free_q[j]
                ok32 = FULL32
                for ra_m, b00, b01, b10, b11, tmasks in sw1:
                    dp = m ^ ra_m
                    c0 = (b00 & ~dp).bit_count()
                    c4 = (b00 & dp).bit_count()
                    c1 = (b01 & ~dp).bit_count()
                    c5 = (b01 & dp).bit_count()
                    c2 = (b10 & ~dp).bit_count()
                    c6 = (b10 & dp).bit_count()
                    c3 = (b11 & ~dp).bit_count()
                    c7 = (b11 & dp).bit_count()
                    if max(c0, c1, c2, c3, c4, c5, c6, c7) > 5:
                        continue
                    cnt13 = [c0, c1, c2, c3, c4, c5, c6, c7]
                    for code in range(8):
                        km = tmasks[code]
                        if (ok32 & km) == 0:
                            continue
                        cnt13[code] += 1
                        if kills14(*cnt13):
                            ok32 &= ~km
                            if ok32 == 0:
                                break
                        cnt13[code] -= 1
                    if ok32 == 0:
                        break
                if ok32 != 0:
                    valid.append((m, ok32))
            if not valid:
                empty_dom = True
                break
            doms[p] = valid
        if empty_dom:
            continue

        def pair_ok32_14(u, mu, vp, mvp, ok_cur):
            m12 = FULL14 ^ ((1 << u) | (1 << vp))
            for qa, qb, qc, qd, tab in SWAP2_PAIRS:
                dab = rf[qa] ^ rf[qb]
                dau = rf[qa] ^ mu
                dav = rf[qa] ^ mvp
                b0 = m12 & ~dab
                b1 = m12 & dab
                b00 = b0 & ~dau
                b01 = b1 & ~dau
                b10 = b0 & dau
                b11 = b1 & dau
                c0 = (b00 & ~dav).bit_count()
                c4 = (b00 & dav).bit_count()
                c1 = (b01 & ~dav).bit_count()
                c5 = (b01 & dav).bit_count()
                c2 = (b10 & ~dav).bit_count()
                c6 = (b10 & dav).bit_count()
                c3 = (b11 & ~dav).bit_count()
                c7 = (b11 & dav).bit_count()
                if max(c0, c1, c2, c3, c4, c5, c6, c7) > 5:
                    continue
                cnt12 = [c0, c1, c2, c3, c4, c5, c6, c7]
                mask4 = (
                    ((rf[qc] >> u) & 1)
                    | (((rf[qc] >> vp) & 1) << 1)
                    | (((rf[qd] >> u) & 1) << 2)
                    | (((rf[qd] >> vp) & 1) << 3)
                )
                for (cc, cd), km in tab[mask4]:
                    if (ok_cur & km) == 0:
                        continue
                    cnt12[cc] += 1
                    cnt12[cd] += 1
                    if kills14(*cnt12):
                        ok_cur &= ~km
                        if ok_cur == 0:
                            return 0
                    cnt12[cc] -= 1
                    cnt12[cd] -= 1
            return ok_cur

        dead_ac3 = False
        for rd in range(2):
            nD = [len(d) for d in doms]
            alive = [(1 << nD[u]) - 1 for u in range(14)]
            compat = [[None] * 14 for _ in range(14)]
            has_compat = [[False] * 14 for _ in range(14)]
            for u in range(14):
                for v in range(u + 1, 14):
                    if nD[u] * nD[v] > 15000:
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
                            ok_uv = oku & okv
                            if ok_uv == 0:
                                continue
                            if pair_ok32_14(u, mu, v, mv, ok_uv) != 0:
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
            x = alive[v]
            while x:
                b = x & -x
                vi = b.bit_length() - 1
                x ^= b
                mv = doms[v][vi][0]
                for u in range(14):
                    if u != v:
                        split[v][u][(mv >> u) & 1] |= b
        v_to_q = [
            ((1 - ((rf[0] >> v) & 1)) << 14)
            | ((1 - ((rf[1] >> v) & 1)) << 15)
            | ((1 - ((rf[2] >> v) & 1)) << 16)
            | ((1 - ((rf[3] >> v) & 1)) << 17)
            for v in range(14)
        ]
        assigned = [-1] * 14

        def bt14(al, ok_cur, depth):
            nonlocal c2_18
            if depth == 14:
                for t in range(32):
                    if not ((ok_cur >> t) & 1):
                        continue
                    adj = Q32_ADJ[t]
                    r18 = [doms[u][assigned[u]][0] | v_to_q[u] for u in range(14)]
                    for qi in range(4):
                        m = rf[qi]
                        for qj in range(4):
                            if qi != qj and adj[qi][qj]:
                                m |= 1 << (14 + qj)
                        r18.append(m)
                    if is_H9_free_18(r18):
                        c2_18 += 1
                        register_leaf_18(r18)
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
            pm = [doms[v][assigned[v]][0] for v in prev]
            np = len(prev)
            while x:
                b = x & -x
                ui = b.bit_length() - 1
                x ^= b
                mu, oku = doms[best_u][ui]
                ok_nxt = ok_cur & oku
                if ok_nxt == 0:
                    continue
                for i in range(np):
                    ok_nxt = pair_ok32_14(best_u, mu, prev[i], pm[i], ok_nxt)
                    if ok_nxt == 0:
                        break
                if ok_nxt == 0:
                    continue
                if np >= 2:
                    for i in range(np):
                        va = prev[i]
                        ma = pm[i]
                        for j in range(i + 1, np):
                            vb = prev[j]
                            mb = pm[j]
                            m11 = FULL14 ^ ((1 << va) | (1 << vb) | (1 << best_u))
                            for qa, qb, qc, qd, b8 in SWAP3_QA:
                                rqa = rf[qa]
                                d1 = rqa ^ ma
                                d2 = rqa ^ mb
                                d3 = rqa ^ mu
                                b0 = m11 & ~d1
                                b1 = m11 & d1
                                b00 = b0 & ~d2
                                b01 = b1 & ~d2
                                b10 = b0 & d2
                                b11 = b1 & d2
                                c0 = (b00 & ~d3).bit_count()
                                c4 = (b00 & d3).bit_count()
                                c1 = (b01 & ~d3).bit_count()
                                c5 = (b01 & d3).bit_count()
                                c2 = (b10 & ~d3).bit_count()
                                c6 = (b10 & d3).bit_count()
                                c3 = (b11 & ~d3).bit_count()
                                c7 = (b11 & d3).bit_count()
                                if max(c0, c1, c2, c3, c4, c5, c6, c7) > 5:
                                    continue
                                cnt11 = [c0, c1, c2, c3, c4, c5, c6, c7]
                                eb = ((rf[qb] >> va) & 1) | (((rf[qb] >> vb) & 1) << 1) | (((rf[qb] >> best_u) & 1) << 2)
                                ec = ((rf[qc] >> va) & 1) | (((rf[qc] >> vb) & 1) << 1) | (((rf[qc] >> best_u) & 1) << 2)
                                ed = ((rf[qd] >> va) & 1) | (((rf[qd] >> vb) & 1) << 1) | (((rf[qd] >> best_u) & 1) << 2)
                                for ba, bb, bc, km in b8:
                                    if (ok_nxt & km) == 0:
                                        continue
                                    cb = eb ^ (7 if ba else 0)
                                    cc = ec ^ (7 if bb else 0)
                                    cd = ed ^ (7 if bc else 0)
                                    cnt11[cb] += 1
                                    cnt11[cc] += 1
                                    cnt11[cd] += 1
                                    if kills14(*cnt11):
                                        ok_nxt &= ~km
                                        if ok_nxt == 0:
                                            break
                                    cnt11[cb] -= 1
                                    cnt11[cc] -= 1
                                    cnt11[cd] -= 1
                                if ok_nxt == 0:
                                    break
                            if ok_nxt == 0:
                                break
                        if ok_nxt == 0:
                            break
                if ok_nxt == 0:
                    continue
                if np >= 3:
                    ru18 = mu | v_to_q[best_u]
                    p18 = [(prev[i], pm[i] | v_to_q[prev[i]]) for i in range(np)]
                    bad4 = False
                    for i in range(np):
                        va, ra = p18[i]
                        dau = ra ^ ru18
                        for j in range(i + 1, np):
                            vb, rb = p18[j]
                            dab = ra ^ rb
                            for k in range(j + 1, np):
                                vc, rc = p18[k]
                                dac = ra ^ rc
                                m14 = FULL18 ^ ((1 << va) | (1 << vb) | (1 << vc) | (1 << best_u))
                                b0 = m14 & ~dab
                                b1 = m14 & dab
                                b00 = b0 & ~dac
                                b01 = b1 & ~dac
                                b10 = b0 & dac
                                b11 = b1 & dac
                                if kills14(
                                    (b00 & ~dau).bit_count(), (b01 & ~dau).bit_count(),
                                    (b10 & ~dau).bit_count(), (b11 & ~dau).bit_count(),
                                    (b00 & dau).bit_count(), (b01 & dau).bit_count(),
                                    (b10 & dau).bit_count(), (b11 & dau).bit_count(),
                                ):
                                    bad4 = True
                                    break
                            if bad4:
                                break
                        if bad4:
                            break
                    if bad4:
                        continue
                nxt = al[:]
                nxt[best_u] = b
                dead = False
                for v in range(14):
                    if assigned[v] == -1 and v != best_u:
                        nm = (
                            (nxt[v] & compat[best_u][v][ui])
                            if has_compat[best_u][v]
                            else (nxt[v] & split[v][best_u][1 - ((mu >> v) & 1)])
                        )
                        if nm == 0:
                            dead = True
                            break
                        nxt[v] = nm
                if not dead:
                    assigned[best_u] = ui
                    bt14(nxt, ok_nxt, depth + 1)
                    assigned[best_u] = -1

        bt14(alive, FULL32, 0)

    if c2_18 != 181 or (c1_18 + c2_18) != 403 or verified_witnesses != 403:
        fail(f"N=18 H_9^(14)-free re-enumeration mismatch: c1={c1_18}, c2={c2_18}, witnesses={verified_witnesses}")
    if len(canon_reps) != 61:
        fail(f"Expected 61 canonical classes of H_9^(14)-free 18-tournaments, got {len(canon_reps)}")
    print(
        f"  2.1a PASS: Re-enumerated all 403 H_9^(14)-free 18-tournaments (222 + 181), "
        f"all 403/403 verified by explicit 153-arc witnesses -> 61 canonical classes ({fmt_elapsed_ns(time.monotonic_ns() - t0)})!",
        flush=True,
    )
    return canon_reps


def run_section_2_1():
    print("\n=== Section 2.1: Case 1 (H_9^(14)-Free 18-Subtournament + Exhaustive 1-Extensions) ===")
    canon_reps = enumerate_all_H9_free_18_and_classify()
    t1 = time.monotonic_ns()
    FULL18 = (1 << 18) - 1
    FAST_TRI_18 = (
        (0, 1, 2), (0, 3, 6), (0, 4, 9), (1, 5, 10), (2, 7, 12), (3, 8, 13),
        (4, 11, 14), (5, 12, 15), (6, 13, 16), (7, 14, 17), (8, 15, 17), (9, 16, 17),
    )

    # Independent soundness cross-check of Case-1 hot4 + fast3 prefilters on 500 random 1-extensions:
    rng = random.Random(1913321)
    rep_chk = canon_reps[1]
    hot_chk = []
    for a in range(18):
        ra = rep_chk[a]
        for b in range(a + 1, 18):
            rb = rep_chk[b]
            dab = ra ^ rb
            for c in range(b + 1, 18):
                rc = rep_chk[c]
                dac = ra ^ rc
                for d in range(c + 1, 18):
                    rd = rep_chk[d]
                    dad = ra ^ rd
                    m14 = FULL18 ^ ((1 << a) | (1 << b) | (1 << c) | (1 << d))
                    b0 = m14 & ~dab
                    b1 = m14 & dab
                    b00 = b0 & ~dac
                    b01 = b1 & ~dac
                    b10 = b0 & dac
                    b11 = b1 & dac
                    cnt = [
                        (b00 & ~dad).bit_count(), (b01 & ~dad).bit_count(),
                        (b10 & ~dad).bit_count(), (b11 & ~dad).bit_count(),
                        (b00 & dad).bit_count(), (b01 & dad).bit_count(),
                        (b10 & dad).bit_count(), (b11 & dad).bit_count(),
                    ]
                    if max(cnt) > 5:
                        continue
                    wcm = 0
                    for code in range(8):
                        cnt[code] += 1
                        if h10_15_edmonds(*cnt):
                            wcm |= 1 << code
                        cnt[code] -= 1
                    if wcm:
                        hot_chk.append((a, b, c, d, wcm))
    fp_chk = []
    for a, b, c in FAST_TRI_18:
        ra = rep_chk[a]
        dab = ra ^ rep_chk[b]
        dac = ra ^ rep_chk[c]
        m15 = FULL18 ^ ((1 << a) | (1 << b) | (1 << c))
        b0 = m15 & ~dab
        b1 = m15 & dab
        fp_chk.append((ra & m15, b0 & ~dac, b1 & ~dac, b0 & dac, b1 & dac))
    for _ in range(500):
        m = rng.randrange(1 << 17) << 1
        r19 = [rep_chk[u] | ((((m >> u) & 1) ^ 1) << 18) for u in range(18)] + [m]
        rej = False
        for a, b, c, d, wcm in hot_chk:
            ma = (m >> a) & 1
            code = (ma ^ ((m >> b) & 1)) | ((ma ^ ((m >> c) & 1)) << 1) | ((ma ^ ((m >> d) & 1)) << 2)
            if (wcm >> code) & 1:
                rej = True
                break
        if not rej:
            for ram, b00, b01, b10, b11 in fp_chk:
                dam = ram ^ m
                if h10_15_edmonds(
                    (b00 & ~dam).bit_count(), (b01 & ~dam).bit_count(),
                    (b10 & ~dam).bit_count(), (b11 & ~dam).bit_count(),
                    (b00 & dam).bit_count(), (b01 & dam).bit_count(),
                    (b10 & dam).bit_count(), (b11 & dam).bit_count(),
                ):
                    rej = True
                    break
        if rej and is_H10_free_19(r19):
            fail("Case-1 prefilter falsely rejected an H_10^(15)-free 1-extension!")

    tot_c1 = 0
    chist = {}
    for rows18 in canon_reps:
        hot4 = []
        for a in range(18):
            ra = rows18[a]
            for b in range(a + 1, 18):
                rb = rows18[b]
                dab = ra ^ rb
                for c in range(b + 1, 18):
                    rc = rows18[c]
                    dac = ra ^ rc
                    for d in range(c + 1, 18):
                        rd = rows18[d]
                        dad = ra ^ rd
                        m14 = FULL18 ^ ((1 << a) | (1 << b) | (1 << c) | (1 << d))
                        b0 = m14 & ~dab
                        b1 = m14 & dab
                        b00 = b0 & ~dac
                        b01 = b1 & ~dac
                        b10 = b0 & dac
                        b11 = b1 & dac
                        cnt = [
                            (b00 & ~dad).bit_count(), (b01 & ~dad).bit_count(),
                            (b10 & ~dad).bit_count(), (b11 & ~dad).bit_count(),
                            (b00 & dad).bit_count(), (b01 & dad).bit_count(),
                            (b10 & dad).bit_count(), (b11 & dad).bit_count(),
                        ]
                        if max(cnt) > 5:
                            continue
                        wcm = 0
                        for code in range(8):
                            cnt[code] += 1
                            if h10_15_edmonds(*cnt):
                                wcm |= 1 << code
                            cnt[code] -= 1
                        if wcm:
                            hot4.append((a, b, c, d, wcm))
        fast3 = []
        for a, b, c in FAST_TRI_18:
            ra = rows18[a]
            dab = ra ^ rows18[b]
            dac = ra ^ rows18[c]
            m15 = FULL18 ^ ((1 << a) | (1 << b) | (1 << c))
            b0 = m15 & ~dab
            b1 = m15 & dab
            fast3.append((ra & m15, b0 & ~dac, b1 & ~dac, b0 & dac, b1 & dac))
        for m_hi in range(1 << 17):
            m = m_hi << 1
            dead = False
            for a, b, c, d, wcm in hot4:
                ma = (m >> a) & 1
                code = (ma ^ ((m >> b) & 1)) | ((ma ^ ((m >> c) & 1)) << 1) | ((ma ^ ((m >> d) & 1)) << 2)
                if (wcm >> code) & 1:
                    dead = True
                    break
            if dead:
                continue
            for ram, b00, b01, b10, b11 in fast3:
                dam = ram ^ m
                if h10_15_edmonds(
                    (b00 & ~dam).bit_count(), (b01 & ~dam).bit_count(),
                    (b10 & ~dam).bit_count(), (b11 & ~dam).bit_count(),
                    (b00 & dam).bit_count(), (b01 & dam).bit_count(),
                    (b10 & dam).bit_count(), (b11 & dam).bit_count(),
                ):
                    dead = True
                    break
            if dead:
                continue
            r19 = [rows18[u] | ((((m >> u) & 1) ^ 1) << 18) for u in range(18)] + [m]
            if is_H10_free_19(r19):
                tot_c1 += 1
                ci = certify_leaf_40_gf32_strict(r19)
                chist[ci] = chist.get(ci, 0) + 1
    if tot_c1 != 166:
        fail(f"Expected 166 Case-1 H_10^(15)-free 19-tournament leaves, got {tot_c1}")
    print(
        f"  2.1b PASS: Scanned all 61 * 131,072 = 7,995,392 1-extensions -> 166/166 H_10^(15)-free leaves "
        f"DIRECTLY certified via 40x40 GF(32) N*N^-1=I_40 (pts={chist}, {fmt_elapsed_ns(time.monotonic_ns() - t1)})!",
        flush=True,
    )
    return tot_c1, chist


# =============================================================================
# Section 2.2: Case 2 — Exhaustive 85 Ranked Case-2 G_192-Orbits of 15
# =============================================================================
def run_section_2_2(case2_orbs, rank_map):
    print("\n=== Section 2.2: Case 2 (All 85 Ranked Case-2 G_192-Orbits of 15) ===")
    t_all = time.monotonic_ns()
    FULL15 = (1 << 15) - 1
    FULL19 = (1 << 19) - 1
    FULL32 = (1 << 32) - 1
    tot_nodes = 0
    tot_leaves = 0
    zero_node_orbs = 0
    chist = {}

    for my_idx, comp in enumerate(case2_orbs):
        atoms = []
        code_of = []
        cur = 0
        for code in range(8):
            if comp[code] > 0:
                atoms.append(list(range(cur, cur + comp[code])))
                code_of.extend([code] * comp[code])
                cur += comp[code]
        rf = [FULL15, 0, 0, 0]
        for q in range(15):
            c = code_of[q]
            if not ((c >> 0) & 1):
                rf[1] |= 1 << q
            if not ((c >> 1) & 1):
                rf[2] |= 1 << q
            if not ((c >> 2) & 1):
                rf[3] |= 1 << q

        def kills15(c0, c1, c2, c3, c4, c5, c6, c7):
            if h10_15_edmonds(c0, c1, c2, c3, c4, c5, c6, c7):
                return True
            r = rank_map.get((c0, c1, c2, c3, c4, c5, c6, c7))
            return r is not None and r < my_idx

        p_specs = []
        for p in range(15):
            ap = next(A for A in atoms if p in A)
            idx_p = ap.index(p)
            req1 = (1 << ap[idx_p + 1]) if idx_p + 1 < len(ap) else 0
            req0 = (1 << ap[idx_p - 1]) if idx_p - 1 >= 0 else 0
            free_q = [q for q in range(15) if q != p and not (((req1 | req0) >> q) & 1)]
            p_specs.append((len(free_q), p, req1, free_q))
        p_specs.sort()
        doms = [None] * 15
        empty_dom = False
        for nf, p, req1, free_q in p_specs:
            m14 = FULL15 ^ (1 << p)
            sw1 = []
            for qd in range(4):
                qa, qb, qc = [i for i in range(4) if i != qd]
                dab = rf[qa] ^ rf[qb]
                dac = rf[qa] ^ rf[qc]
                b0 = m14 & ~dab
                b1 = m14 & dab
                sw1.append((rf[qa] & m14, b0 & ~dac, b1 & ~dac, b0 & dac, b1 & dac, SWAP1_TMASKS[(qd, (rf[qd] >> p) & 1)]))
            valid = []
            for sub in range(1 << nf):
                m = req1
                for j in range(nf):
                    if (sub >> j) & 1:
                        m |= 1 << free_q[j]
                ok32 = FULL32
                for ra_m, b00, b01, b10, b11, tmasks in sw1:
                    dp = m ^ ra_m
                    c0 = (b00 & ~dp).bit_count()
                    c4 = (b00 & dp).bit_count()
                    c1 = (b01 & ~dp).bit_count()
                    c5 = (b01 & dp).bit_count()
                    c2 = (b10 & ~dp).bit_count()
                    c6 = (b10 & dp).bit_count()
                    c3 = (b11 & ~dp).bit_count()
                    c7 = (b11 & dp).bit_count()
                    if max(c0, c1, c2, c3, c4, c5, c6, c7) > 6:
                        continue
                    cnt14 = [c0, c1, c2, c3, c4, c5, c6, c7]
                    for code in range(8):
                        km = tmasks[code]
                        if (ok32 & km) == 0:
                            continue
                        cnt14[code] += 1
                        if kills15(*cnt14):
                            ok32 &= ~km
                            if ok32 == 0:
                                break
                        cnt14[code] -= 1
                    if ok32 == 0:
                        break
                if ok32 != 0:
                    valid.append((m, ok32))
            if not valid:
                empty_dom = True
                break
            doms[p] = valid
        if empty_dom:
            zero_node_orbs += 1
            continue

        def pair_ok32_15(u, mu, vp, mvp, ok_cur):
            m13 = FULL15 ^ ((1 << u) | (1 << vp))
            for qa, qb, qc, qd, tab in SWAP2_PAIRS:
                dab = rf[qa] ^ rf[qb]
                dau = rf[qa] ^ mu
                dav = rf[qa] ^ mvp
                b0 = m13 & ~dab
                b1 = m13 & dab
                b00 = b0 & ~dau
                b01 = b1 & ~dau
                b10 = b0 & dau
                b11 = b1 & dau
                c0 = (b00 & ~dav).bit_count()
                c4 = (b00 & dav).bit_count()
                c1 = (b01 & ~dav).bit_count()
                c5 = (b01 & dav).bit_count()
                c2 = (b10 & ~dav).bit_count()
                c6 = (b10 & dav).bit_count()
                c3 = (b11 & ~dav).bit_count()
                c7 = (b11 & dav).bit_count()
                if max(c0, c1, c2, c3, c4, c5, c6, c7) > 6:
                    continue
                cnt13 = [c0, c1, c2, c3, c4, c5, c6, c7]
                mask4 = (
                    ((rf[qc] >> u) & 1)
                    | (((rf[qc] >> vp) & 1) << 1)
                    | (((rf[qd] >> u) & 1) << 2)
                    | (((rf[qd] >> vp) & 1) << 3)
                )
                for (cc, cd), km in tab[mask4]:
                    if (ok_cur & km) == 0:
                        continue
                    cnt13[cc] += 1
                    cnt13[cd] += 1
                    if kills15(*cnt13):
                        ok_cur &= ~km
                        if ok_cur == 0:
                            return 0
                    cnt13[cc] -= 1
                    cnt13[cd] -= 1
            return ok_cur

        dead_ac3 = False
        for rd in range(2):
            nD = [len(d) for d in doms]
            alive = [(1 << nD[u]) - 1 for u in range(15)]
            compat = [[None] * 15 for _ in range(15)]
            has_compat = [[False] * 15 for _ in range(15)]
            for u in range(15):
                for v in range(u + 1, 15):
                    if nD[u] * nD[v] > 20000:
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
                            ok_uv = oku & okv
                            if ok_uv == 0:
                                continue
                            if pair_ok32_15(u, mu, v, mv, ok_uv) != 0:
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
                                dead_ac3 = True
                                break
                    if dead_ac3:
                        break
                if dead_ac3:
                    break
            if dead_ac3:
                break
            if rd == 0:
                doms = [[doms[u][ui] for ui in range(nD[u]) if (alive[u] >> ui) & 1] for u in range(15)]
        if dead_ac3:
            zero_node_orbs += 1
            continue

        split = [[[0, 0] for _ in range(15)] for _ in range(15)]
        for v in range(15):
            x = alive[v]
            while x:
                b = x & -x
                vi = b.bit_length() - 1
                x ^= b
                mv = doms[v][vi][0]
                for u in range(15):
                    if u != v:
                        split[v][u][(mv >> u) & 1] |= b
        v_to_q = [
            ((1 - ((rf[0] >> v) & 1)) << 15)
            | ((1 - ((rf[1] >> v) & 1)) << 16)
            | ((1 - ((rf[2] >> v) & 1)) << 17)
            | ((1 - ((rf[3] >> v) & 1)) << 18)
            for v in range(15)
        ]
        assigned = [-1] * 15
        nodes = 0
        leaves = 0

        def bt15(al, ok_cur, depth):
            nonlocal nodes, leaves
            nodes += 1
            if depth == 15:
                for t in range(32):
                    if not ((ok_cur >> t) & 1):
                        continue
                    adj = Q32_ADJ[t]
                    r19 = [doms[u][assigned[u]][0] | v_to_q[u] for u in range(15)]
                    for qi in range(4):
                        m = rf[qi]
                        for qj in range(4):
                            if qi != qj and adj[qi][qj]:
                                m |= 1 << (15 + qj)
                        r19.append(m)
                    if is_H10_free_19(r19):
                        leaves += 1
                        ci = certify_leaf_40_gf32_strict(r19)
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
            pm = [doms[v][assigned[v]][0] for v in prev]
            np = len(prev)
            while x:
                b = x & -x
                ui = b.bit_length() - 1
                x ^= b
                mu, oku = doms[best_u][ui]
                ok_nxt = ok_cur & oku
                if ok_nxt == 0:
                    continue
                for i in range(np):
                    ok_nxt = pair_ok32_15(best_u, mu, prev[i], pm[i], ok_nxt)
                    if ok_nxt == 0:
                        break
                if ok_nxt == 0:
                    continue
                if np >= 2:
                    for i in range(np):
                        va = prev[i]
                        ma = pm[i]
                        for j in range(i + 1, np):
                            vb = prev[j]
                            mb = pm[j]
                            m12 = FULL15 ^ ((1 << va) | (1 << vb) | (1 << best_u))
                            for qa, qb, qc, qd, b8 in SWAP3_QA:
                                rqa = rf[qa]
                                d1 = rqa ^ ma
                                d2 = rqa ^ mb
                                d3 = rqa ^ mu
                                b0 = m12 & ~d1
                                b1 = m12 & d1
                                b00 = b0 & ~d2
                                b01 = b1 & ~d2
                                b10 = b0 & d2
                                b11 = b1 & d2
                                c0 = (b00 & ~d3).bit_count()
                                c4 = (b00 & d3).bit_count()
                                c1 = (b01 & ~d3).bit_count()
                                c5 = (b01 & d3).bit_count()
                                c2 = (b10 & ~d3).bit_count()
                                c6 = (b10 & d3).bit_count()
                                c3 = (b11 & ~d3).bit_count()
                                c7 = (b11 & d3).bit_count()
                                if max(c0, c1, c2, c3, c4, c5, c6, c7) > 6:
                                    continue
                                cnt12 = [c0, c1, c2, c3, c4, c5, c6, c7]
                                eb = ((rf[qb] >> va) & 1) | (((rf[qb] >> vb) & 1) << 1) | (((rf[qb] >> best_u) & 1) << 2)
                                ec = ((rf[qc] >> va) & 1) | (((rf[qc] >> vb) & 1) << 1) | (((rf[qc] >> best_u) & 1) << 2)
                                ed = ((rf[qd] >> va) & 1) | (((rf[qd] >> vb) & 1) << 1) | (((rf[qd] >> best_u) & 1) << 2)
                                for ba, bb, bc, km in b8:
                                    if (ok_nxt & km) == 0:
                                        continue
                                    cb = eb ^ (7 if ba else 0)
                                    cc = ec ^ (7 if bb else 0)
                                    cd = ed ^ (7 if bc else 0)
                                    cnt12[cb] += 1
                                    cnt12[cc] += 1
                                    cnt12[cd] += 1
                                    if kills15(*cnt12):
                                        ok_nxt &= ~km
                                        if ok_nxt == 0:
                                            break
                                    cnt12[cb] -= 1
                                    cnt12[cc] -= 1
                                    cnt12[cd] -= 1
                                if ok_nxt == 0:
                                    break
                            if ok_nxt == 0:
                                break
                        if ok_nxt == 0:
                            break
                if ok_nxt == 0:
                    continue
                if np >= 3:
                    ru19 = mu | v_to_q[best_u]
                    p19 = [(prev[i], pm[i] | v_to_q[prev[i]]) for i in range(np)]
                    bad4 = False
                    for i in range(np):
                        va, ra = p19[i]
                        dau = ra ^ ru19
                        for j in range(i + 1, np):
                            vb, rb = p19[j]
                            dab = ra ^ rb
                            for k in range(j + 1, np):
                                vc, rc = p19[k]
                                dac = ra ^ rc
                                m15 = FULL19 ^ ((1 << va) | (1 << vb) | (1 << vc) | (1 << best_u))
                                b0 = m15 & ~dab
                                b1 = m15 & dab
                                b00 = b0 & ~dac
                                b01 = b1 & ~dac
                                b10 = b0 & dac
                                b11 = b1 & dac
                                if kills15(
                                    (b00 & ~dau).bit_count(), (b01 & ~dau).bit_count(),
                                    (b10 & ~dau).bit_count(), (b11 & ~dau).bit_count(),
                                    (b00 & dau).bit_count(), (b01 & dau).bit_count(),
                                    (b10 & dau).bit_count(), (b11 & dau).bit_count(),
                                ):
                                    bad4 = True
                                    break
                            if bad4:
                                break
                        if bad4:
                            break
                    if bad4:
                        continue
                nxt = al[:]
                nxt[best_u] = b
                dead = False
                for v in range(15):
                    if assigned[v] == -1 and v != best_u:
                        nm = (
                            (nxt[v] & compat[best_u][v][ui])
                            if has_compat[best_u][v]
                            else (nxt[v] & split[v][best_u][1 - ((mu >> v) & 1)])
                        )
                        if nm == 0:
                            dead = True
                            break
                        nxt[v] = nm
                if not dead:
                    assigned[best_u] = ui
                    bt15(nxt, ok_nxt, depth + 1)
                    assigned[best_u] = -1

        bt15(alive, FULL32, 0)
        tot_nodes += nodes
        tot_leaves += leaves
        print(f"  Case 2 [{my_idx + 1:2d}/85] {comp}: nodes={nodes:4d}, leaves={leaves:2d}", flush=True)

    if zero_node_orbs != 83 or tot_nodes != 102 or tot_leaves != 0:
        fail(f"Case-2 count guard mismatch: expected (zero=83, nodes=102, leaves=0), got ({zero_node_orbs}, {tot_nodes}, {tot_leaves})")
    print(
        f"  2.2 PASS: All 85/85 Case-2 orbits exhausted (83 dead at 0 nodes, 102 total MRV nodes, "
        f"0 surviving Case-2 leaves, {fmt_elapsed_ns(time.monotonic_ns() - t_all)})!",
        flush=True,
    )
    return tot_leaves, chist


def main():
    t_start = time.monotonic_ns()
    run_section_0()
    run_section_1_1_and_1_2()
    orbits15 = run_section_1_3()
    case2_orbs, rank_map = run_section_2_0(orbits15)
    c1, c1_hist = run_section_2_1()
    c2, c2_hist = run_section_2_2(case2_orbs, rank_map)
    tot = c1 + c2
    if c1 != 166 or c2 != 0 or tot != 166:
        fail(f"Grand-total leaf count guard mismatch: c1={c1}, c2={c2}, tot={tot}")
    print(
        f"\nALL SECTIONS PASSED: Conjecture D at N = 19, (13, 3) CERTIFIED "
        f"(ZERO SAT, ZERO ASSERTS, ZERO FLOAT MATH, {tot}/{tot} LEAVES DIRECTLY 40x40 GF(32) CERTIFIED "
        f"[Case 1: 166 {c1_hist}; Case 2: 0 {c2_hist}]) in {fmt_elapsed_ns(time.monotonic_ns() - t_start)}!"
    )


if __name__ == "__main__":
    main()
