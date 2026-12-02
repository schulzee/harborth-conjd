"""Standalone Zero-SAT verification for Conjecture D at N = 18, (12, 3).

Verifies all computational claims for N = 18, (12, 3) (paper/paper_conjd.tex,
Proposition 4.7) using pure
Python stdlib and exact finite-field arithmetic over GF(2^16) and GF(32)
(zero SAT, zero external libraries, zero assert statements, zero float math;
integer time.monotonic_ns() is used solely for runtime logging):

  Section 0   : Exact field primitivity checks (GF(2^16) and GF(32)), 0**k
                (k <= 0) rejection, strict precision-tracked Laurent regression
                tests (ZERO_O pivot rejection and exactness separation at large
                finite precisions), and finite spot-check of 36x36 B^(3) vs
                52x52 B_{18,L}|_{P_{12,3}} + Seidel-switching & arc-reversal
                invariance.
  Section 1.1 : Finite Laurent spot-checks (two parameter triples on a seeded
                tournament) of the eps^{-36} 3-coalescing identity of 36x36
                B^(3)_{18,L}|_{P_{11,2}} to 36x36 M^{(3)}_{18,L}; universality
                is proved algebraically in Prop. 4.7, Step 1.
  Section 1.2 : Finite Laurent spot-checks (two trials) of the single-scale
                t^{-36} limit of 36x36 M^{(3)}_{18,L} to
                a_r^{36} * (det H_9)^2 * det(B^(3)_{14, L|_R}|_{P_{8,1}});
                universality is proved algebraically in Prop. 4.7, Step 1.
  Section 1.3 : Finite-field spot-checks across ALL 1,012 G_{192}-orbits of
                8-atom compositions of 14 (321 winning, 691 failing; the written
                rank argument establishes necessity), exhaustive 70-quadruple
                check of det(C_k) = V_4(y)^{-1} on all 56 affinely independent
                4-subsets of F_2^3 (and 0 on all 14 dependent ones), and
                explicit 3-affine-base eps^{-18} Laurent specializations checking
                exact atom counts and closed-form leading coefficient
                V^{-6} * prod_{k=1}^3 q_k^3 V_4(y^{(k)})^{-1}.
  Section 2.0 : Exact Case-2 orbit generation (145 G_{192}-orbits, 18,004
                lookup tuples), independent brute-force cross-checks of
                Case-2 1-swap/2-swap/3-swap tables on 500 random
                18-tournaments, and non-vacuity checks on T_6[C_3^6] and
                T_6[C_3^4, S_4, T_2].
  Section 2.1 : Exhaustive Case 1 scan of ALL 4 * 2^16 = 262,144 1-vertex
                extensions of E_1, E_2, E_3, E_4 (from Prop. 4.6, N = 17, (11, 3))
                with direct 36x36 GF(32) B * B^{-1} = I_{36} certification of
                every surviving H_9^{(14)}-free leaf.
  Section 2.2 : Exhaustive Case 2 search across ALL 145 ranked G_{192}-orbits
                (arc-reversal normalization, unique-minimum-orbit pruning,
                2-round AC-3, MRV with 2-swap/3-swap/4-vertex pruning) with
                direct 36x36 GF(32) B * B^{-1} = I_{36} certification of every
                surviving H_9^{(14)}-free leaf (zero caching, zero signature
                deduplication).
"""
from itertools import combinations, permutations
import random
import sys
import time


def fail(msg):
    sys.stderr.write("VERIFICATION FAILED: " + msg + "\n")
    sys.exit(1)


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
# Exact finite-field arithmetic: GF(2^16) = F_2[a]/(a^16 + a^12 + a^3 + a + 1)
# =============================================================================
GF16_POLY = 0x1100B
GF16_EXP = [0] * 131072
GF16_LOG = [-1] * 65536


def gf16_mul_raw(a, b):
    r = 0
    aa = a
    bb = b
    while bb:
        if bb & 1:
            r ^= aa
        aa <<= 1
        if aa & 0x10000:
            aa ^= GF16_POLY
        bb >>= 1
    return r


def _init_gf16():
    x = 1
    seen = bytearray(65536)
    for i in range(65535):
        if x == 0 or seen[x]:
            fail(f"GF16_POLY not primitive at step {i} (x={x})")
        seen[x] = 1
        GF16_EXP[i] = x
        GF16_EXP[i + 65535] = x
        GF16_LOG[x] = i
        x <<= 1
        if x & 0x10000:
            x ^= GF16_POLY
    if x != 1:
        fail(f"GF16_POLY period check failed: alpha^65535 = {x}")


_init_gf16()


def gf16_mul(a, b):
    if a == 0 or b == 0:
        return 0
    return GF16_EXP[GF16_LOG[a] + GF16_LOG[b]]


def gf16_inv(a):
    if a == 0:
        raise ZeroDivisionError("Zero inversion in GF(2^16)")
    return GF16_EXP[65535 - GF16_LOG[a]]


def gf16_pow(a, e):
    if a == 0:
        if e <= 0:
            raise ValueError(f"0**{e} is undefined in GF(2^16)")
        return 0
    if e == 0:
        return 1
    return GF16_EXP[(GF16_LOG[a] * (e % 65535)) % 65535]


def gf16_det(M):
    n = len(M)
    A = [row[:] for row in M]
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
        Ac = A[col]
        for r in range(col + 1, n):
            Ar = A[r]
            f = Ar[col]
            if f != 0:
                fc = gf16_mul(f, inv_pv)
                for c in range(col + 1, n):
                    if Ac[c] != 0:
                        Ar[c] ^= gf16_mul(fc, Ac[c])
    return det


def lagrange_weights_gf16(ws):
    n = len(ws)
    out = []
    for i in range(n):
        p = 1
        wi = ws[i]
        for j in range(n):
            if i != j:
                d = wi ^ ws[j]
                if d == 0:
                    fail("Duplicate nodes in lagrange_weights_gf16")
                p = gf16_mul(p, d)
        out.append(gf16_inv(p))
    return out


# =============================================================================
# Exact finite-field arithmetic: GF(32) = F_2[a]/(a^5 + a^2 + 1)
# =============================================================================
GF32_POLY = 0x25
GF32_MUL = [[0] * 32 for _ in range(32)]
GF32_INV = [0] * 32


def _init_gf32():
    for a in range(32):
        for b in range(32):
            r = 0
            aa = a
            bb = b
            while bb:
                if bb & 1:
                    r ^= aa
                aa <<= 1
                if aa & 32:
                    aa ^= GF32_POLY
                bb >>= 1
            GF32_MUL[a][b] = r
    for a in range(1, 32):
        found = 0
        for b in range(1, 32):
            if GF32_MUL[a][b] == 1:
                found = b
                break
        if found == 0:
            fail(f"No inverse for {a} in GF(32)")
        GF32_INV[a] = found
    x = 1
    for i in range(31):
        if i > 0 and x == 1:
            fail(f"GF32_POLY not primitive: alpha^{i} == 1")
        x = GF32_MUL[x][2]
    if x != 1:
        fail("GF32_POLY did not return to 1 at 31")


_init_gf32()


# =============================================================================
# Strict precision-tracked Laurent series over GF(2^16)
# Represented as:
#   - Exact zero: None
#   - Truncated zero O(t^end): ("ZERO_O", end) with finite integer end
#   - Nonzero series: (val, coeffs, end) with coeffs[0] != 0 and either:
#       * end is None (exact finite Laurent polynomial, no truncation), or
#       * end is a finite integer > val (series known up to O(t^end); trailing
#         known zero coefficients may be omitted, so len(coeffs) <= end - val).
# Exact precision (end=None) is strictly separated from every finite integer end.
# =============================================================================
def _l_min_end(ea, eb):
    if ea is None:
        return eb
    if eb is None:
        return ea
    return ea if ea < eb else eb


def l_zero():
    return None


def l_zero_o(end):
    if end is None:
        fail("l_zero_o requires a finite integer end")
    return ("ZERO_O", end)


def l_const(c, val=0):
    if c == 0:
        return None
    return (val, [c], None)


def _l_norm(val, coeffs, end):
    k = 0
    n = len(coeffs)
    while k < n and coeffs[k] == 0:
        k += 1
    if k == n:
        if end is None:
            return None
        return ("ZERO_O", end)
    new_val = val + k
    if end is not None and new_val >= end:
        return ("ZERO_O", end)
    return (new_val, coeffs[k:], end)


def l_add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    if a[0] == "ZERO_O" and b[0] == "ZERO_O":
        return ("ZERO_O", min(a[1], b[1]))
    if a[0] == "ZERO_O":
        end_a = a[1]
        vb, cb, end_b = b
        end = _l_min_end(end_a, end_b)
        if vb >= end:
            return ("ZERO_O", end)
        keep = min(len(cb), end - vb)
        return _l_norm(vb, cb[:keep], end)
    if b[0] == "ZERO_O":
        return l_add(b, a)
    va, ca, ea = a
    vb, cb, eb = b
    end = _l_min_end(ea, eb)
    v = min(va, vb)
    if end is not None and v >= end:
        return ("ZERO_O", end)
    max_a = va + len(ca)
    max_b = vb + len(cb)
    hi = max(max_a, max_b)
    if end is not None:
        hi = min(hi, end)
    out = [0] * (hi - v)
    da = va - v
    for i, c in enumerate(ca):
        idx = da + i
        if idx < len(out):
            out[idx] ^= c
    db = vb - v
    for i, c in enumerate(cb):
        idx = db + i
        if idx < len(out):
            out[idx] ^= c
    return _l_norm(v, out, end)


def l_mul(a, b, rel_prec=None):
    if a is None or b is None:
        return None
    if a[0] == "ZERO_O" or b[0] == "ZERO_O":
        if a[0] == "ZERO_O" and b[0] == "ZERO_O":
            return ("ZERO_O", a[1] + b[1])
        if a[0] == "ZERO_O":
            return ("ZERO_O", a[1] + b[0])
        return ("ZERO_O", b[1] + a[0])
    va, ca, ea = a
    vb, cb, eb = b
    v = va + vb
    end_a = None if ea is None else ea + vb
    end_b = None if eb is None else eb + va
    end = _l_min_end(end_a, end_b)
    if rel_prec is not None:
        end = _l_min_end(end, v + rel_prec)
    if end is None:
        out_len = len(ca) + len(cb) - 1
    else:
        if v >= end:
            return ("ZERO_O", end)
        out_len = min(len(ca) + len(cb) - 1, end - v)
    out = [0] * out_len
    for i, ci in enumerate(ca):
        if ci == 0 or i >= out_len:
            continue
        lim = min(len(cb), out_len - i)
        for j in range(lim):
            cj = cb[j]
            if cj != 0:
                out[i + j] ^= gf16_mul(ci, cj)
    return _l_norm(v, out, end)


def l_inv(a, rel_prec):
    if a is None:
        raise ZeroDivisionError("Exact zero inversion in Laurent series")
    if a[0] == "ZERO_O":
        raise RuntimeError(f"Unresolved ZERO_O(t^{a[1]}) inversion in Laurent series")
    va, ca, ea = a
    avail = rel_prec if ea is None else min(rel_prec, ea - va)
    if avail <= 0:
        raise RuntimeError("Precision exhausted in l_inv")
    inv0 = gf16_inv(ca[0])
    out = [0] * avail
    out[0] = inv0
    na = len(ca)
    for k in range(1, avail):
        s = 0
        lim = min(k + 1, na)
        for i in range(1, lim):
            ci = ca[i]
            if ci != 0:
                oj = out[k - i]
                if oj != 0:
                    s ^= gf16_mul(ci, oj)
        out[k] = gf16_mul(s, inv0) if s != 0 else 0
    return (-va, out, -va + avail)


def l_det(M, rel_prec):
    n = len(M)
    A = [row[:] for row in M]
    det = l_const(1, 0)
    for col in range(n):
        piv = -1
        best_v = None
        has_zero_o = False
        zero_o_min = None
        for r in range(col, n):
            entry = A[r][col]
            if entry is None:
                continue
            if entry[0] == "ZERO_O":
                has_zero_o = True
                if zero_o_min is None or entry[1] < zero_o_min:
                    zero_o_min = entry[1]
                continue
            vr = entry[0]
            if best_v is None or vr < best_v:
                best_v = vr
                piv = r
        if piv == -1:
            if has_zero_o:
                raise RuntimeError(
                    f"Unresolved ZERO_O(t^{zero_o_min}) pivot at column {col} in l_det"
                )
            return None
        if has_zero_o and zero_o_min <= best_v:
            raise RuntimeError(
                f"Ambiguous pivot at column {col}: nonzero val {best_v} vs ZERO_O(t^{zero_o_min})"
            )
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        det = l_mul(det, pv, rel_prec=rel_prec)
        if det is None or det[0] == "ZERO_O":
            raise RuntimeError(f"Precision exhausted in det product at column {col}")
        inv_pv = l_inv(pv, rel_prec=rel_prec)
        Ac = A[col]
        for r in range(col + 1, n):
            Ar = A[r]
            f = Ar[col]
            if f is None:
                continue
            fc = l_mul(f, inv_pv, rel_prec=rel_prec)
            Ar[col] = None
            for c in range(col + 1, n):
                ac_c = Ac[c]
                if ac_c is not None:
                    Ar[c] = l_add(Ar[c], l_mul(fc, ac_c, rel_prec=rel_prec))
    return det


# =============================================================================
# Tournament validation & exact bridge matrices
# =============================================================================
def require_tournament_mat(L, N):
    if len(L) != N:
        fail(f"Expected {N} rows, got {len(L)}")
    for i in range(N):
        if len(L[i]) != N or L[i][i] != 0:
            fail(f"Invalid diagonal or row length at row {i}")
        for j in range(i + 1, N):
            a = L[i][j]
            b = L[j][i]
            if a not in (0, 1) or b not in (0, 1) or (a ^ b) != 1:
                fail(f"Invalid tournament arc ({i},{j}): {a}, {b}")


def require_tournament_rows(rows, N):
    if len(rows) != N:
        fail(f"Expected {N} bitmask rows, got {len(rows)}")
    full = (1 << N) - 1
    for i in range(N):
        ri = rows[i]
        if ri < 0 or (ri & ~full) != 0 or ((ri >> i) & 1) != 0:
            fail(f"Invalid bitmask row {i}: {bin(ri)}")
        for j in range(i + 1, N):
            a = (ri >> j) & 1
            b = (rows[j] >> i) & 1
            if (a ^ b) != 1:
                fail(f"Invalid bitmask arc ({i},{j}): {a}, {b}")


def build_B1_gf16(N, d1, d2, L, ws):
    require_tournament_mat(L, N)
    lam = lagrange_weights_gf16(ws)
    maxp = d1 + d2 + 1
    wp = [[1] for _ in range(N)]
    for u in range(N):
        for _ in range(maxp):
            wp[u].append(gf16_mul(wp[u][-1], ws[u]))
    S = [[0] * (maxp + 1) for _ in range(maxp + 1)]
    for u in range(N):
        for v in range(N):
            if L[u][v] == 0:
                continue
            wt = gf16_mul(gf16_mul(lam[u], lam[v]), ws[u] ^ ws[v])
            for p in range(maxp + 1):
                c = gf16_mul(wt, wp[u][p])
                Sp = S[p]
                for q in range(maxp + 1):
                    Sp[q] ^= gf16_mul(c, wp[v][q])
    pairs = [(i, j) for i in range(d1 + 1) for j in range(d2 + 1)]
    return [[S[i1 + j2][j1 + i2] for (i2, j2) in pairs] for (i1, j1) in pairs]


def build_B3_gf16(N, d1, d2, L, ws):
    require_tournament_mat(L, N)
    lam = lagrange_weights_gf16(ws)
    maxp = d1 + d2 + 1
    wp = [[1] for _ in range(N)]
    for u in range(N):
        for _ in range(maxp):
            wp[u].append(gf16_mul(wp[u][-1], ws[u]))
    S = [[0] * (maxp + 1) for _ in range(maxp + 1)]
    for u in range(N):
        for v in range(N):
            if L[u][v] == 0:
                continue
            d = ws[u] ^ ws[v]
            d3 = gf16_mul(gf16_mul(d, d), d)
            wt = gf16_mul(gf16_mul(lam[u], lam[v]), d3)
            for p in range(maxp + 1):
                c = gf16_mul(wt, wp[u][p])
                Sp = S[p]
                for q in range(maxp + 1):
                    Sp[q] ^= gf16_mul(c, wp[v][q])
    pairs = [(i, j) for i in range(d1 + 1) for j in range(d2 + 1)]
    return [[S[i1 + j2][j1 + i2] for (i2, j2) in pairs] for (i1, j1) in pairs]


def build_M3_18_gf16(L, wVrem):
    """36x36 coalesced matrix M^{(3)}_{18, L} on P_{8, 2} (27) + L_1 (3) + L_2 (3) + L_3 (3).
    Q = {0, 1, 2, 3} with root r = 0, coalesced a_1=1, a_2=2, a_3=3; Vrem = [0, 4..17].
    """
    require_tournament_mat(L, 18)
    Vrem = [0] + list(range(4, 18))
    lam = lagrange_weights_gf16(wVrem)
    wp = [[1] for _ in range(15)]
    for u in range(15):
        for _ in range(14):
            wp[u].append(gf16_mul(wp[u][-1], wVrem[u]))
    pairs = [(i, j) for i in range(9) for j in range(3)]
    M = [[0] * 36 for _ in range(36)]
    for ui in range(15):
        u = Vrem[ui]
        for vi in range(15):
            v = Vrem[vi]
            if L[u][v] == 0:
                continue
            d = wVrem[ui] ^ wVrem[vi]
            d3 = gf16_mul(gf16_mul(d, d), d)
            wt = gf16_mul(gf16_mul(lam[ui], lam[vi]), d3)
            for r_i, (i1, j1) in enumerate(pairs):
                v1 = gf16_mul(wt, gf16_mul(wp[ui][i1], wp[vi][j1]))
                for c_i, (i2, j2) in enumerate(pairs):
                    M[r_i][c_i] ^= gf16_mul(v1, gf16_mul(wp[vi][i2], wp[ui][j2]))
    for ak_v, col_off in ((1, 27), (2, 30), (3, 33)):
        for ui in range(1, 15):
            u = Vrem[ui]
            if L[u][ak_v] == L[u][0]:
                continue
            d = wVrem[ui] ^ wVrem[0]
            d3 = gf16_mul(gf16_mul(d, d), d)
            wt = gf16_mul(lam[ui], d3)
            for r_i, (i1, j1) in enumerate(pairs):
                b3 = gf16_mul(wt, wp[0][j1])
                for m in range(3):
                    val = gf16_mul(b3, wp[ui][i1 + m])
                    M[r_i][col_off + m] ^= val
                    M[col_off + m][r_i] ^= val
    return M


def build_B3_18_coal_laurent(L, wVrem, a1, a2, a3, rel_prec):
    require_tournament_mat(L, 18)
    ws = [
        l_const(wVrem[0], 0),
        l_add(l_const(wVrem[0], 0), l_const(a1, 1)),
        l_add(l_const(wVrem[0], 0), l_const(a2, 1)),
        l_add(l_const(wVrem[0], 0), l_const(a3, 1)),
    ] + [l_const(x, 0) for x in wVrem[1:]]
    lam = []
    for i in range(18):
        p = l_const(1, 0)
        for j in range(18):
            if i != j:
                p = l_mul(p, l_add(ws[i], ws[j]), rel_prec=rel_prec)
        lam.append(l_inv(p, rel_prec=rel_prec))
    wp = [[l_const(1, 0)] for _ in range(18)]
    for u in range(18):
        for _ in range(14):
            wp[u].append(l_mul(wp[u][-1], ws[u], rel_prec=rel_prec))
    S = [[None] * 14 for _ in range(14)]
    for u in range(18):
        for v in range(18):
            if L[u][v] == 0:
                continue
            d = l_add(ws[u], ws[v])
            d3 = l_mul(l_mul(d, d, rel_prec=rel_prec), d, rel_prec=rel_prec)
            wt = l_mul(l_mul(lam[u], lam[v], rel_prec=rel_prec), d3, rel_prec=rel_prec)
            for p in range(14):
                c = l_mul(wt, wp[u][p], rel_prec=rel_prec)
                for q in range(14):
                    S[p][q] = l_add(S[p][q], l_mul(c, wp[v][q], rel_prec=rel_prec))
    pairs = [(i, j) for i in range(12) for j in range(3)]
    B = [[S[i1 + j2][j1 + i2] for (i2, j2) in pairs] for (i1, j1) in pairs]
    return l_det(B, rel_prec=rel_prec)


def build_M3_18_peel_laurent(L, wR, ar, rel_prec):
    require_tournament_mat(L, 18)
    Vrem = [0] + list(range(4, 18))
    ws = [l_const(ar, -1)] + [l_const(x, 0) for x in wR]
    lam = []
    for i in range(15):
        p = l_const(1, 0)
        for j in range(15):
            if i != j:
                p = l_mul(p, l_add(ws[i], ws[j]), rel_prec=rel_prec)
        lam.append(l_inv(p, rel_prec=rel_prec))
    wp = [[l_const(1, 0)] for _ in range(15)]
    for u in range(15):
        for _ in range(14):
            wp[u].append(l_mul(wp[u][-1], ws[u], rel_prec=rel_prec))
    pairs = [(i, j) for i in range(9) for j in range(3)]
    M = [[None] * 36 for _ in range(36)]
    for ui in range(15):
        u = Vrem[ui]
        for vi in range(15):
            v = Vrem[vi]
            if L[u][v] == 0:
                continue
            d = l_add(ws[ui], ws[vi])
            d3 = l_mul(l_mul(d, d, rel_prec=rel_prec), d, rel_prec=rel_prec)
            wt = l_mul(l_mul(lam[ui], lam[vi], rel_prec=rel_prec), d3, rel_prec=rel_prec)
            for r_i, (i1, j1) in enumerate(pairs):
                v1 = l_mul(wt, l_mul(wp[ui][i1], wp[vi][j1], rel_prec=rel_prec), rel_prec=rel_prec)
                for c_i, (i2, j2) in enumerate(pairs):
                    M[r_i][c_i] = l_add(
                        M[r_i][c_i],
                        l_mul(v1, l_mul(wp[vi][i2], wp[ui][j2], rel_prec=rel_prec), rel_prec=rel_prec),
                    )
    for ak_v, col_off in ((1, 27), (2, 30), (3, 33)):
        for ui in range(1, 15):
            u = Vrem[ui]
            if L[u][ak_v] == L[u][0]:
                continue
            d = l_add(ws[ui], ws[0])
            d3 = l_mul(l_mul(d, d, rel_prec=rel_prec), d, rel_prec=rel_prec)
            wt = l_mul(lam[ui], d3, rel_prec=rel_prec)
            for r_i, (i1, j1) in enumerate(pairs):
                b3 = l_mul(wt, wp[0][j1], rel_prec=rel_prec)
                for m in range(3):
                    val = l_mul(b3, wp[ui][i1 + m], rel_prec=rel_prec)
                    M[r_i][col_off + m] = l_add(M[r_i][col_off + m], val)
                    M[col_off + m][r_i] = l_add(M[col_off + m][r_i], val)
    return l_det(M, rel_prec=rel_prec)


# =============================================================================
# GF(32) direct 36x36 matrix inversion & 1,296-entry B * B^{-1} = I_{36} certifier
# =============================================================================
WS32_CANDS = [
    list(range(18)),
    list(range(1, 19)),
    list(range(2, 20)),
    [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 1, 3],
]
WS32_PRE = []
for _ws in WS32_CANDS:
    if len(set(_ws)) != 18 or any(x < 0 or x >= 32 for x in _ws):
        fail("Invalid GF(32) evaluation point list")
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
    _wt_uv = [[0] * 18 for _ in range(18)]
    for _u in range(18):
        for _v in range(18):
            if _u != _v:
                _d = _ws[_u] ^ _ws[_v]
                _d3 = GF32_MUL[GF32_MUL[_d][_d]][_d]
                _wt_uv[_u][_v] = GF32_MUL[GF32_MUL[_lam[_u]][_lam[_v]]][_d3]
    WS32_PRE.append((_ws, _wp, _wt_uv))

PAIRS36 = [(i, j) for i in range(12) for j in range(3)]


def build_B3_18_gf32(rows18, ci):
    _, wp, wt_uv = WS32_PRE[ci]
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
                for q in range(14):
                    Sp[q] ^= GF32_MUL[c][wpv[q]]
    return [[S[i1 + j2][j1 + i2] for (i2, j2) in PAIRS36] for (i1, j1) in PAIRS36]


def invert_and_verify_36_gf32(B):
    """Exact Gauss-Jordan inverse over GF(32) + full 1,296-entry B * B^{-1} == I_36 check."""
    for i in range(36):
        if B[i][i] != 0:
            fail(f"Nonzero diagonal entry at {i} in B^(3)_{{18,L}}")
        for j in range(i + 1, 36):
            if B[i][j] != B[j][i]:
                fail(f"Asymmetry at ({i},{j}) in B^(3)_{{18,L}}")
    A = [B[i][:] + [1 if i == j else 0 for j in range(36)] for i in range(36)]
    for col in range(36):
        piv = -1
        for r in range(col, 36):
            if A[r][col] != 0:
                piv = r
                break
        if piv == -1:
            return False
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
        inv_p = GF32_INV[A[col][col]]
        row_c = A[col]
        mul_inv = GF32_MUL[inv_p]
        for j in range(col, 72):
            row_c[j] = mul_inv[row_c[j]]
        for r in range(36):
            if r != col and A[r][col] != 0:
                row_r = A[r]
                mul_f = GF32_MUL[row_r[col]]
                for j in range(col, 72):
                    if row_c[j] != 0:
                        row_r[j] ^= mul_f[row_c[j]]
    Binv = [row[36:] for row in A]
    for i in range(36):
        Bi = B[i]
        for j in range(36):
            s = 0
            for k in range(36):
                b_ik = Bi[k]
                if b_ik != 0:
                    s ^= GF32_MUL[b_ik][Binv[k][j]]
            if s != (1 if i == j else 0):
                fail(f"GF(32) inverse verification B * B^-1 != I_36 at ({i},{j})")
    return True


def certify_leaf_18_gf32_strict(rows18):
    require_tournament_rows(rows18, 18)
    for ci in range(len(WS32_PRE)):
        B = build_B3_18_gf32(rows18, ci)
        if invert_and_verify_36_gf32(B):
            return ci
    fail("Surviving H_9^(14)-free 18-tournament failed GF(32) certification at all 4 evaluation points!")


# =============================================================================
# Exact H_9^{(14)} Edmonds 3-base criterion & N = 17 h9_cond_13 predicate
# =============================================================================
def h9_14_edmonds(c0, c1, c2, c3, c4, c5, c6, c7):
    """Exact Edmonds Matroid Union 3-affine-base criterion on |R| = 14:
      (1) max(c) <= 5
      (2) sum of two largest atoms <= 8
      (3) all 7 affine hyperplanes of F_2^3 have weight in [3, 11].
    """
    m1 = c0
    m2 = 0
    for v in (c1, c2, c3, c4, c5, c6, c7):
        if v >= m1:
            m2 = m1
            m1 = v
        elif v > m2:
            m2 = v
    if m1 > 5 or m1 + m2 > 8:
        return False
    h1 = c1 + c3 + c5 + c7
    if h1 < 3 or h1 > 11:
        return False
    h2 = c2 + c3 + c6 + c7
    if h2 < 3 or h2 > 11:
        return False
    h3 = c1 + c2 + c5 + c6
    if h3 < 3 or h3 > 11:
        return False
    h4 = c4 + c5 + c6 + c7
    if h4 < 3 or h4 > 11:
        return False
    h5 = c1 + c3 + c4 + c6
    if h5 < 3 or h5 > 11:
        return False
    h6 = c2 + c3 + c4 + c5
    if h6 < 3 or h6 > 11:
        return False
    h7 = c1 + c2 + c4 + c7
    return 3 <= h7 <= 11


def h9_cond_13(c):
    """Exact H_9 criterion on |R'| = 13 from Proposition 4.6 (N = 17, (11, 3))."""
    if max(c) > 4:
        return False
    s = sorted([c[0] + c[1], c[2] + c[3], c[4] + c[5], c[6] + c[7]])
    if s[3] > 6 or s[0] + s[1] < 3:
        return False
    h0 = c[1] + c[3] + c[5] + c[7]
    h1 = c[1] + c[2] + c[5] + c[6]
    h2 = c[1] + c[3] + c[4] + c[6]
    h3 = c[1] + c[2] + c[4] + c[7]
    return min(h0, 13 - h0, h1, 13 - h1, h2, 13 - h2, h3, 13 - h3) >= 2


def is_H9_14_free_full18(rows18):
    """Exact check across all C(18, 4) = 3,060 4-subsets of {0..17}."""
    FULL18 = (1 << 18) - 1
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


def is_affinely_indep_4(quad):
    a = quad[1] ^ quad[0]
    b = quad[2] ^ quad[0]
    c = quad[3] ^ quad[0]
    return a != 0 and b != 0 and c != 0 and a != b and a != c and b != c and (a ^ b) != c


def find_3_disjoint_affine_bases(comp):
    """Find 3 disjoint affinely independent 4-subsets of codes inside multiset comp (sum=14).
    Returns (clusters_3x4, dropped_2) or None.
    """
    # Exact small backtracking over 56 affine-independent 4-subsets of F_2^3!
    valid_quads = [q for q in combinations(range(8), 4) if is_affinely_indep_4(q)]
    rem = list(comp)
    chosen = []

    def dfs(start_idx, k):
        if k == 3:
            left = []
            for code, cnt in enumerate(rem):
                left.extend([code] * cnt)
            return list(chosen), left
        for idx in range(start_idx, len(valid_quads)):
            q = valid_quads[idx]
            if rem[q[0]] and rem[q[1]] and rem[q[2]] and rem[q[3]]:
                rem[q[0]] -= 1
                rem[q[1]] -= 1
                rem[q[2]] -= 1
                rem[q[3]] -= 1
                chosen.append(q)
                res = dfs(idx, k + 1)
                if res is not None:
                    return res
                chosen.pop()
                rem[q[0]] += 1
                rem[q[1]] += 1
                rem[q[2]] += 1
                rem[q[3]] += 1
        return None

    return dfs(0, 0)


# =============================================================================
# Symmetry group G_{192} = F_2^3 x| S_4 & canonical 17-exceptions E_1..E_4
# =============================================================================
G192 = []
for _perm in permutations(range(4)):
    for _t in range(8):
        _img = []
        for _x in range(8):
            _b = [0, (_x >> 0) & 1, (_x >> 1) & 1, (_x >> 2) & 1]
            _b0 = _b[_perm[0]]
            _img.append(
                (((_b[_perm[1]] ^ _b0) << 0) | ((_b[_perm[2]] ^ _b0) << 1) | ((_b[_perm[3]] ^ _b0) << 2))
                ^ _t
            )
        G192.append(tuple(_img))


def gen_comps(n, k):
    if k == 1:
        yield (n,)
        return
    for x in range(n + 1):
        for rest in gen_comps(n - x, k - 1):
            yield (x,) + rest


def make_blowup_rows(blocks):
    s4_edges = {(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (3, 0)}
    block_of = []
    v_in = []
    for bi, b in enumerate(blocks):
        sz = 3 if b == "C3" else (4 if b == "S4" else (2 if b == "T2" else 1))
        for k in range(sz):
            block_of.append(bi)
            v_in.append(k)
    n = len(block_of)
    rows = [0] * n
    for u in range(n):
        for w in range(n):
            if u == w:
                continue
            if block_of[u] < block_of[w]:
                rows[u] |= 1 << w
            elif block_of[u] == block_of[w]:
                b = blocks[block_of[u]]
                if b == "C3" and (v_in[w] - v_in[u]) % 3 == 1:
                    rows[u] |= 1 << w
                elif b == "S4" and (v_in[u], v_in[w]) in s4_edges:
                    rows[u] |= 1 << w
                elif b == "T2" and v_in[u] < v_in[w]:
                    rows[u] |= 1 << w
    require_tournament_rows(rows, n)
    return rows


CANON_17 = [
    ("E1 = T_5[C_3^3, S_4, S_4]", make_blowup_rows(["C3", "C3", "C3", "S4", "S4"])),
    ("E2 = T_6[C_3^4, S_4, T_1]", make_blowup_rows(["C3", "C3", "C3", "C3", "S4", "T1"])),
    ("E3 = T_6[C_3^4, T_1, S_4]", make_blowup_rows(["C3", "C3", "C3", "C3", "T1", "S4"])),
    ("E4 = T_6[C_3^5, T_2]", make_blowup_rows(["C3", "C3", "C3", "C3", "C3", "T1", "T1"])),
]


# =============================================================================
# Section 0: Field Primitivity, Laurent Regressions, and Bridge Spot-Checks
# =============================================================================
def run_section_0():
    print("=== Section 0: Field Primitivity, Laurent Regression, and Bridge Spot-Checks ===")
    if gf16_pow(2, 65535) != 1:
        fail("alpha^65535 != 1 in GF(2^16)")
    for d in (3, 5, 17, 257):
        if gf16_pow(2, 65535 // d) == 1:
            fail(f"GF16_POLY not primitive: alpha^(65535/{d}) == 1")
    rng = random.Random(18123)
    for _ in range(200):
        a = rng.randrange(65536)
        b = rng.randrange(65536)
        if gf16_mul(a, b) != gf16_mul_raw(a, b):
            fail("GF(2^16) table vs raw mul mismatch")
        if a != 0 and gf16_mul(a, gf16_inv(a)) != 1:
            fail("GF(2^16) inverse check failed")
    for bad_e in (0, -1, -5):
        raised = False
        try:
            gf16_pow(0, bad_e)
        except ValueError:
            raised = True
        if not raised:
            fail(f"gf16_pow(0, {bad_e}) failed to raise ValueError")
    # Strict precision-tracked Laurent regressions (including exactness separation!)
    z_o = l_add(l_const(1, 0), l_inv(l_const(1, 0), rel_prec=4))
    if z_o != ("ZERO_O", 4):
        fail(f"Expected ('ZERO_O', 4), got {z_o}")
    for big_p in (10**9, 10**12):
        a_big = l_add(l_zero_o(big_p), l_const(1, 0))
        z_big = l_add(a_big, l_const(1, 0))
        if z_big != ("ZERO_O", big_p):
            fail(f"Large finite precision {big_p} wrongly promoted to exact: got {z_big}")
    raised_det = False
    try:
        l_det([[z_o, l_const(1, 5)], [l_const(1, 5), l_const(1, 0)]], rel_prec=4)
    except RuntimeError:
        raised_det = True
    if not raised_det:
        fail("l_det failed to reject ambiguous/unresolved ZERO_O pivot")
    raised_inv = False
    try:
        l_inv(z_o, rel_prec=4)
    except RuntimeError:
        raised_inv = True
    if not raised_inv:
        fail("l_inv failed to reject ZERO_O inversion")
    # Finite spot-check of 36x36 B^(3) vs 52x52 B_{18,L}|_{P_{12,3}} + Seidel & arc-reversal invariance
    w18 = sample_range_int(rng, 100, 60000, 18)
    L = [[0] * 18 for _ in range(18)]
    for i in range(18):
        for j in range(i + 1, 18):
            b = rng.randrange(2)
            L[i][j] = b
            L[j][i] = 1 - b
    B3_orig = build_B3_gf16(18, 11, 2, L, w18)
    d36 = gf16_det(B3_orig)
    B1_orig = build_B1_gf16(18, 12, 3, L, w18)
    d52 = gf16_det(B1_orig)
    if d36 == 0 or d52 == 0:
        fail("Seeded 18-tournament unexpectedly singular on B3 or B1")
    for _ in range(5):
        sw = [rng.randrange(2) for _ in range(18)]
        Ls = [[0 if i == j else L[i][j] ^ sw[i] ^ sw[j] for j in range(18)] for i in range(18)]
        if build_B3_gf16(18, 11, 2, Ls, w18) != B3_orig:
            fail("Seidel-switching invariance FAILED on B^(3)_{18,L}|_{P_{11,2}}")
    Lop = [[1 - L[i][j] if i != j else 0 for j in range(18)] for i in range(18)]
    if build_B3_gf16(18, 11, 2, Lop, w18) != B3_orig:
        fail("Arc-reversal invariance FAILED on B^(3)_{18,L}|_{P_{11,2}}")
    print("  PASS: GF(2^16) & GF(32) primitive; 0**k & strict Laurent exactness regressions pass;")
    print(f"  PASS: 36x36 B^(3) det={hex(d36)}, 52x52 B_{{18,L}} det={hex(d52)}; Seidel & reversal exact.")


# =============================================================================
# Section 1.1 & 1.2: Finite Laurent Spot-Checks of 3-Coalesce & Zero-Peel
# =============================================================================
def run_section_1_1_and_1_2():
    print("\n=== Section 1.1 & 1.2: Finite Laurent Spot-Checks of 3-Coalesce (eps^-36) & Peel (t^-36) ===")
    rng = random.Random(18124)
    wVrem = sample_range_int(rng, 100, 60000, 15)
    L0 = [[0] * 18 for _ in range(18)]
    for i in range(18):
        for j in range(i + 1, 18):
            b = rng.randrange(2)
            L0[i][j] = b
            L0[j][i] = 1 - b
    lam_r15 = lagrange_weights_gf16(wVrem)[0]
    d_M3 = gf16_det(build_M3_18_gf16(L0, wVrem))
    for tr, (a1, a2, a3) in enumerate(((13, 29, 53), (47, 103, 199))):
        d_coal = build_B3_18_coal_laurent(L0, wVrem, a1, a2, a3, rel_prec=18)
        V3 = gf16_mul(gf16_mul(a1 ^ a2, a1 ^ a3), a2 ^ a3)
        denom = gf16_pow(gf16_mul(gf16_mul(gf16_mul(a1, a2), a3), V3), 6)
        pred = gf16_mul(gf16_mul(gf16_pow(lam_r15, 18), gf16_inv(denom)), d_M3)
        if d_coal is None or d_coal[0] != -36 or d_coal[1][0] != pred or pred == 0:
            fail(f"Section 1.1 mismatch on trial {tr}: got {d_coal}, pred (-36, {hex(pred)})")
        print(f"  1.1 trial {tr} (a={a1},{a2},{a3}): eps^{d_coal[0]} * {hex(d_coal[1][0])} == pred EXACT!")

    wR = wVrem[1:]
    lamR = lagrange_weights_gf16(wR)
    LR = [[L0[4 + i][4 + j] for j in range(14)] for i in range(14)]
    d_B14 = gf16_det(build_B3_gf16(14, 8, 1, LR, wR))
    H9 = [[0] * 9 for _ in range(9)]
    for k_idx, ak_v in enumerate((1, 2, 3)):
        for qi in range(14):
            if L0[4 + qi][ak_v] != L0[4 + qi][0]:
                w = wR[qi]
                v = lamR[qi]
                pows = [v]
                for _ in range(11):
                    pows.append(gf16_mul(pows[-1], w))
                for r in range(9):
                    for m in range(3):
                        H9[r][3 * k_idx + m] ^= pows[r + m]
    d_H9 = gf16_det(H9)
    for tr, ar in enumerate((19, 73)):
        d_peel = build_M3_18_peel_laurent(L0, wR, ar, rel_prec=24)
        pred = gf16_mul(gf16_mul(gf16_pow(ar, 36), gf16_mul(d_H9, d_H9)), d_B14)
        if d_peel is None or d_peel[0] != -36 or d_peel[1][0] != pred or pred == 0:
            fail(f"Section 1.2 mismatch on trial {tr}: got {d_peel}, pred (-36, {hex(pred)})")
        print(f"  1.2 trial {tr} (ar={ar}): t^{d_peel[0]} * {hex(d_peel[1][0])} == pred EXACT!")


# =============================================================================
# Section 1.3: All 1,012 Orbits, All 70 4-Subsets of F_2^3, & eps^-18 Check
# =============================================================================
def run_section_1_3():
    print("\n=== Section 1.3: All 1,012 G_192-Orbits, det(C_k)=V_4(y)^-1, & eps^-18 Specializations ===")
    # 1. Exhaustive 70-quadruple check of det(C_k) == V_4(y)^{-1}
    rng = random.Random(18123)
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
                fail(f"det(C_k) != V_4(y)^-1 on affinely independent {quad}")
        else:
            n_dep += 1
            if detC != 0:
                fail(f"det(C_k) != 0 on affinely dependent {quad}")
    if n_ind != 56 or n_dep != 14:
        fail(f"Expected 56 indep / 14 dep 4-subsets, got {n_ind} / {n_dep}")

    # 2. All 1,012 G_192-orbits of 8-compositions of 14 finite-field spot-check
    seen = set()
    orbits = []
    for comp in gen_comps(14, 8):
        canon = min(tuple(comp[g[i]] for i in range(8)) for g in G192)
        if canon not in seen:
            seen.add(canon)
            orbits.append(canon)
    if len(orbits) != 1012:
        fail(f"Expected 1012 G_192-orbits of 14, got {len(orbits)}")

    wR = sample_range_int(rng, 100, 60000, 14)
    lamR = lagrange_weights_gf16(wR)
    pows_pre = []
    for q in range(14):
        p = [lamR[q]]
        for _ in range(11):
            p.append(gf16_mul(p[-1], wR[q]))
        pows_pre.append(p)

    win_orbits = []
    fail_orbits = []
    for comp in orbits:
        pred = h9_14_edmonds(*comp)
        atom_of = []
        for code, sz in enumerate(comp):
            atom_of.extend([code] * sz)
        H9 = [[0] * 9 for _ in range(9)]
        for k in range(3):
            for q in range(14):
                if (atom_of[q] >> k) & 1:
                    pq = pows_pre[q]
                    for r in range(9):
                        for m in range(3):
                            H9[r][3 * k + m] ^= pq[r + m]
        nz = gf16_det(H9) != 0
        if nz != pred:
            fail(f"H_9^(14) spot-check mismatch on {comp}: nz={nz}, pred={pred}")
        if pred:
            win_orbits.append(comp)
        else:
            fail_orbits.append(comp)
    if len(win_orbits) != 321 or len(fail_orbits) != 691:
        fail(f"Expected 321 win / 691 fail orbits, got {len(win_orbits)} / {len(fail_orbits)}")

    # 3. Verify explicit 3-disjoint-affine-base packing exists on ALL 321 winning orbits,
    #    and run exact eps^{-18} Laurent closed-form check on 15 diverse winning orbits!
    z3 = sample_range_int(rng, 100, 10000, 3)
    u2 = sample_range_int(rng, 10001, 20000, 2)
    ys = sample_range_int(rng, 20001, 50000, 12)
    V = gf16_mul(gf16_mul(z3[0] ^ z3[1], z3[0] ^ z3[2]), z3[1] ^ z3[2])
    pred_universal = gf16_inv(gf16_pow(V, 6))
    for ci in range(3):
        Dk = 1
        for ell in range(3):
            if ell != ci:
                Dk = gf16_mul(Dk, z3[ci] ^ z3[ell])
        Ek = gf16_mul(z3[ci] ^ u2[0], z3[ci] ^ u2[1])
        qk = gf16_inv(gf16_mul(Dk, Ek))
        yl_c = ys[4 * ci : 4 * ci + 4]
        V4_c = 1
        for i in range(4):
            for j in range(i + 1, 4):
                V4_c = gf16_mul(V4_c, yl_c[i] ^ yl_c[j])
        pred_universal = gf16_mul(pred_universal, gf16_mul(gf16_pow(qk, 3), gf16_inv(V4_c)))

    checked_laurent = 0
    for idx, comp in enumerate(win_orbits):
        packing = find_3_disjoint_affine_bases(comp)
        if packing is None:
            fail(f"3-affine-base packing failed on winning orbit {comp}")
        clusters, dropped = packing
        if len(clusters) != 3 or len(dropped) != 2:
            fail(f"Invalid packing shape on {comp}")
        atom_of = []
        for q in clusters:
            atom_of.extend(q)
        atom_of.extend(dropped)
        if tuple(atom_of.count(a) for a in range(8)) != comp:
            fail(f"Packing atom_of count mismatch on {comp}")
        if idx % 22 == 0:
            ws_L = []
            for ci, quad in enumerate(clusters):
                for j in range(4):
                    ws_L.append(l_add(l_const(z3[ci], 0), l_const(ys[4 * ci + j], 1)))
            ws_L.append(l_const(u2[0], 0))
            ws_L.append(l_const(u2[1], 0))
            lam_L = []
            for i in range(14):
                p = l_const(1, 0)
                for j in range(14):
                    if i != j:
                        p = l_mul(p, l_add(ws_L[i], ws_L[j]), rel_prec=10)
                lam_L.append(l_inv(p, rel_prec=10))
            H9_L = [[None] * 9 for _ in range(9)]
            for k_idx in range(3):
                for q in range(14):
                    if (atom_of[q] >> k_idx) & 1:
                        pows = [lam_L[q]]
                        for _ in range(11):
                            pows.append(l_mul(pows[-1], ws_L[q], rel_prec=10))
                        for r in range(9):
                            for m in range(3):
                                H9_L[r][3 * k_idx + m] = l_add(H9_L[r][3 * k_idx + m], pows[r + m])
            dH9 = l_det(H9_L, rel_prec=10)
            if dH9 is None or dH9[0] != -18 or dH9[1][0] != pred_universal or pred_universal == 0:
                fail(
                    f"eps^-18 mismatch on {comp}: got {dH9}, pred (-18, {hex(pred_universal)})"
                )
            checked_laurent += 1
    print("  PASS: 56/56 affinely independent 4-subsets satisfy det(C_k) == V_4(y)^-1 (14/14 dep == 0);")
    print(f"  PASS: 1,012/1,012 orbits match (321 win / 691 fail); 321/321 explicit 3-base packings verified;")
    print(f"  PASS: {checked_laurent} diverse winning orbits match exact eps^-18 * {hex(pred_universal)}!")
    return orbits


# =============================================================================
# Case-2 orbit ordering & precomputed 32-bit internal Q-tournament tables
# =============================================================================
Q32_ADJ = []
for _t in range(32):
    _adj = [[0] * 4 for _ in range(4)]
    _bits = [1, (_t >> 0) & 1, (_t >> 1) & 1, (_t >> 2) & 1, (_t >> 3) & 1, (_t >> 4) & 1]
    for _idx, (_u, _v) in enumerate(((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))):
        _adj[_u][_v] = _bits[_idx]
        _adj[_v][_u] = 1 - _bits[_idx]
    Q32_ADJ.append(_adj)
FULL32 = (1 << 32) - 1

SWAP1_TMASKS = {}
for _qd in range(4):
    _qa, _qb, _qc = [i for i in range(4) if i != _qd]
    for _ep in (0, 1):
        _arr = [0] * 8
        for _t, _adj in enumerate(Q32_ADJ):
            _code = (
                (_adj[_qd][_qa] ^ _adj[_qd][_qb])
                | ((_adj[_qd][_qa] ^ _adj[_qd][_qc]) << 1)
                | ((_adj[_qd][_qa] ^ _ep) << 2)
            )
            _arr[_code] |= 1 << _t
        SWAP1_TMASKS[(_qd, _ep)] = tuple(_arr)

SWAP2_PAIRS = []
for _qa in range(4):
    for _qb in range(_qa + 1, 4):
        _qc, _qd = [i for i in range(4) if i != _qa and i != _qb]
        _tab = {}
        for _mask4 in range(16):
            _lcu = _mask4 & 1
            _lcv = (_mask4 >> 1) & 1
            _ldu = (_mask4 >> 2) & 1
            _ldv = (_mask4 >> 3) & 1
            _buckets = {}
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
                _key = (_cc, _cd) if _cc <= _cd else (_cd, _cc)
                _buckets[_key] = _buckets.get(_key, 0) | (1 << _t)
            _tab[_mask4] = tuple(_buckets.items())
        SWAP2_PAIRS.append((_qa, _qb, _qc, _qd, _tab))

SWAP3_QA = []
for _qa in range(4):
    _qb, _qc, _qd = [i for i in range(4) if i != _qa]
    _b8 = []
    for _s in range(8):
        _ba = _s & 1
        _bb = (_s >> 1) & 1
        _bc = (_s >> 2) & 1
        _km = sum(
            (1 << _t)
            for _t, _adj in enumerate(Q32_ADJ)
            if _adj[_qb][_qa] == _ba and _adj[_qc][_qa] == _bb and _adj[_qd][_qa] == _bc
        )
        if _km:
            _b8.append((_ba, _bb, _bc, _km))
    SWAP3_QA.append((_qa, _qb, _qc, _qd, tuple(_b8)))


def build_case2_orbits_and_rank(all_orbits_14):
    case2_orbs = []
    for canon in all_orbits_14:
        if max(canon) > 5 or h9_14_edmonds(*canon):
            continue
        ok_from_13 = False
        for g in G192:
            cg = [canon[g[i]] for i in range(8)]
            for x in range(8):
                if cg[x] > 0:
                    cg[x] -= 1
                    if h9_cond_13(cg):
                        ok_from_13 = True
                        break
                    cg[x] += 1
            if ok_from_13:
                break
        if ok_from_13:
            case2_orbs.append(canon)
    case2_orbs.sort(
        key=lambda c: (max(c), -sum(1 for x in c if x > 0), sorted(c, reverse=True), c)
    )
    rank_map = {}
    for idx, canon in enumerate(case2_orbs):
        for g in G192:
            tup = tuple(canon[g[i]] for i in range(8))
            if tup in rank_map and rank_map[tup] != idx:
                fail(f"Orbit collision at {tup}: {rank_map[tup]} vs {idx}")
            rank_map[tup] = idx
    return case2_orbs, rank_map


# =============================================================================
# Section 2.0: Case-2 Orbit Count, Brute-Force Table Cross-Check, Non-Vacuity
# =============================================================================
def run_section_2_0(all_orbits_14):
    print("\n=== Section 2.0: Case-2 Orbits, Brute-Force Swap Cross-Checks, & Non-Vacuity ===")
    case2_orbs, rank_map = build_case2_orbits_and_rank(all_orbits_14)
    if len(case2_orbs) != 145 or len(rank_map) != 18004:
        fail(
            f"Expected 145 Case-2 orbits / 18004 rank entries, got {len(case2_orbs)} / {len(rank_map)}"
        )

    # Independent brute-force cross-check of SWAP1_TMASKS, SWAP2_PAIRS, SWAP3_QA on 500 random 18-tournaments!
    rng = random.Random(202618)
    FULL14 = (1 << 14) - 1
    FULL18 = (1 << 18) - 1
    for _ in range(500):
        rows = [0] * 18
        for i in range(18):
            for j in range(i + 1, 18):
                if rng.randrange(2):
                    rows[i] |= 1 << j
                else:
                    rows[j] |= 1 << i
        # Switch U = {0..13} so 14 -> all of U, and reverse all arcs if 15 -> 14:
        for u in range(14):
            if not ((rows[14] >> u) & 1):
                # switch vertex u
                for v in range(18):
                    if v != u:
                        rows[u] ^= 1 << v
                        rows[v] ^= 1 << u
        if not ((rows[14] >> 15) & 1):
            rows = [(FULL18 ^ (1 << u) ^ rows[u]) for u in range(18)]
            # Seidel-switch U = {0..13} to restore 14 -> U while preserving 14 -> 15 and all pattern codes:
            for u in range(14):
                for v in range(14, 18):
                    rows[u] ^= 1 << v
                    rows[v] ^= 1 << u
        if (rows[14] & FULL14) != FULL14 or not ((rows[14] >> 15) & 1):
            fail("Section 2.0 normalizer did not achieve 14 -> U and 14 -> 15")
        # Identify t_true in 0..31 for Q = {14, 15, 16, 17}:
        t_true = (
            (((rows[14] >> 16) & 1) << 0)
            | (((rows[14] >> 17) & 1) << 1)
            | (((rows[15] >> 16) & 1) << 2)
            | (((rows[15] >> 17) & 1) << 3)
            | (((rows[16] >> 17) & 1) << 4)
        )
        rf = [rows[14 + k] & FULL14 for k in range(4)]

        def brute_cnt(q0, q1, q2, q3):
            r0, r1, r2, r3 = rows[q0], rows[q1], rows[q2], rows[q3]
            m14 = FULL18 ^ ((1 << q0) | (1 << q1) | (1 << q2) | (1 << q3))
            d1 = r0 ^ r1
            d2 = r0 ^ r2
            d3 = r0 ^ r3
            b0 = m14 & ~d1
            b1 = m14 & d1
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

        # 1-swap check on random p in 0..13:
        p = rng.randrange(14)
        mp = rows[p] & FULL14
        m13 = FULL14 ^ (1 << p)
        for qd in range(4):
            qa, qb, qc = [i for i in range(4) if i != qd]
            dab = rf[qa] ^ rf[qb]
            dac = rf[qa] ^ rf[qc]
            dp = mp ^ (rf[qa] & m13)
            cnt13 = [
                (m13 & ~dab & ~dac & ~dp).bit_count(),
                (m13 & dab & ~dac & ~dp).bit_count(),
                (m13 & ~dab & dac & ~dp).bit_count(),
                (m13 & dab & dac & ~dp).bit_count(),
                (m13 & ~dab & ~dac & dp).bit_count(),
                (m13 & dab & ~dac & dp).bit_count(),
                (m13 & ~dab & dac & dp).bit_count(),
                (m13 & dab & dac & dp).bit_count(),
            ]
            tmasks = SWAP1_TMASKS[(qd, (rf[qd] >> p) & 1)]
            code_qd = [c for c in range(8) if (tmasks[c] >> t_true) & 1]
            if len(code_qd) != 1:
                fail("SWAP1_TMASKS failed partition check")
            cnt13[code_qd[0]] += 1
            if tuple(cnt13) != brute_cnt(14 + qa, 14 + qb, 14 + qc, p):
                fail("1-swap SWAP1_TMASKS count mismatch against brute force!")

        # 2-swap check on random pair (u, v) in 0..13:
        u, v = sample_range_int(rng, 0, 14, 2)
        mu = rows[u] & FULL14
        mv = rows[v] & FULL14
        m12 = FULL14 ^ ((1 << u) | (1 << v))
        for qa, qb, qc, qd, tab in SWAP2_PAIRS:
            dab = rf[qa] ^ rf[qb]
            dau = rf[qa] ^ mu
            dav = rf[qa] ^ mv
            b0 = m12 & ~dab
            b1 = m12 & dab
            b00 = b0 & ~dau
            b01 = b1 & ~dau
            b10 = b0 & dau
            b11 = b1 & dau
            cnt12 = [
                (b00 & ~dav).bit_count(),
                (b01 & ~dav).bit_count(),
                (b10 & ~dav).bit_count(),
                (b11 & ~dav).bit_count(),
                (b00 & dav).bit_count(),
                (b01 & dav).bit_count(),
                (b10 & dav).bit_count(),
                (b11 & dav).bit_count(),
            ]
            mask4 = (
                ((rf[qc] >> u) & 1)
                | (((rf[qc] >> v) & 1) << 1)
                | (((rf[qd] >> u) & 1) << 2)
                | (((rf[qd] >> v) & 1) << 3)
            )
            found = [(cc, cd) for (cc, cd), km in tab[mask4] if (km >> t_true) & 1]
            if len(found) != 1:
                fail("SWAP2_PAIRS failed partition check")
            cc, cd = found[0]
            cnt12[cc] += 1
            cnt12[cd] += 1
            if tuple(cnt12) != brute_cnt(14 + qa, 14 + qb, u, v):
                fail("2-swap SWAP2_PAIRS count mismatch against brute force!")

        # 3-swap check on random triple (va, vb, vc) in 0..13:
        va, vb, vc = sample_range_int(rng, 0, 14, 3)
        ma, mb, mc = rows[va] & FULL14, rows[vb] & FULL14, rows[vc] & FULL14
        m11 = FULL14 ^ ((1 << va) | (1 << vb) | (1 << vc))
        for qa, qb, qc, qd, b8 in SWAP3_QA:
            rqa = rf[qa]
            d1 = rqa ^ ma
            d2 = rqa ^ mb
            d3 = rqa ^ mc
            b0 = m11 & ~d1
            b1 = m11 & d1
            b00 = b0 & ~d2
            b01 = b1 & ~d2
            b10 = b0 & d2
            b11 = b1 & d2
            cnt11 = [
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
            found = [(ba, bb, bc) for ba, bb, bc, km in b8 if (km >> t_true) & 1]
            if len(found) != 1:
                fail("SWAP3_QA failed partition check")
            ba, bb, bc = found[0]
            cnt11[eb ^ (7 if ba else 0)] += 1
            cnt11[ec ^ (7 if bb else 0)] += 1
            cnt11[ed ^ (7 if bc else 0)] += 1
            if tuple(cnt11) != brute_cnt(14 + qa, va, vb, vc):
                fail("3-swap SWAP3_QA count mismatch against brute force!")

    # Non-vacuity checks on explicit H_9^(14)-free 18-tournaments T_6[C_3^6] and T_6[C_3^4, S_4, T_2]
    t6_c36 = make_blowup_rows(["C3", "C3", "C3", "C3", "C3", "C3"])
    t6_s4t2 = make_blowup_rows(["C3", "C3", "C3", "C3", "S4", "T2"])
    if not is_H9_14_free_full18(t6_c36) or not is_H9_14_free_full18(t6_s4t2):
        fail("Non-vacuity check failed: expected T_6[C_3^6] and T_6[C_3^4, S_4, T_2] to be H_9^(14)-free")
    ci1 = certify_leaf_18_gf32_strict(t6_c36)
    ci2 = certify_leaf_18_gf32_strict(t6_s4t2)
    print("  PASS: Exactly 145 Case-2 G_192-orbits (18,004 O(1) lookup entries);")
    print("  PASS: 500/500 random 18-tournament brute-force cross-checks of 1/2/3-swap tables match;")
    print(f"  PASS: Non-vacuity T_6[C_3^6] (pt #{ci1}) & T_6[C_3^4, S_4, T_2] (pt #{ci2}) H_9^(14)-free & certified.")
    return case2_orbs, rank_map


# =============================================================================
# Section 2.1: Case 1 (All 4 * 2^16 = 262,144 1-Vertex Extensions of E_1..E_4)
# =============================================================================
def run_section_2_1():
    print("\n=== Section 2.1: Case 1 (All 4 * 2^16 = 262,144 1-Extensions of E_1..E_4) ===")
    expected_counts = (0, 32, 32, 158)
    got_counts = []
    tot_leaves = 0
    cand_hist = {}
    FULL17 = (1 << 17) - 1

    # Fast sound triple prefilter (checking 12 spanning triples {a,b,c} + {17} before full 3,060 check!)
    FAST_TRIPLES = (
        (0, 3, 6),
        (0, 3, 9),
        (0, 3, 12),
        (0, 6, 9),
        (0, 6, 12),
        (3, 6, 9),
        (3, 6, 12),
        (6, 9, 12),
        (0, 9, 15),
        (3, 12, 15),
        (6, 12, 16),
        (0, 6, 15),
    )

    for idx_c, (name, rows17) in enumerate(CANON_17):
        t0 = time.monotonic_ns()
        hot_4sets = []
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
                            (b00 & ~dad).bit_count(),
                            (b01 & ~dad).bit_count(),
                            (b10 & ~dad).bit_count(),
                            (b11 & ~dad).bit_count(),
                            (b00 & dad).bit_count(),
                            (b01 & dad).bit_count(),
                            (b10 & dad).bit_count(),
                            (b11 & dad).bit_count(),
                        ]
                        wcm = 0
                        for code in range(8):
                            cnt[code] += 1
                            if h9_14_edmonds(*cnt):
                                wcm |= 1 << code
                            cnt[code] -= 1
                        if wcm:
                            hot_4sets.append((a, b, c, d, wcm))

        # Precompute bucket masks on {0..16} \ {a,b,c} for FAST_TRIPLES
        fast_tri_data = []
        for a, b, c in FAST_TRIPLES:
            ra = rows17[a]
            dab = ra ^ rows17[b]
            dac = ra ^ rows17[c]
            m14 = FULL17 ^ ((1 << a) | (1 << b) | (1 << c))
            b0 = m14 & ~dab
            b1 = m14 & dab
            fast_tri_data.append(
                (ra & m14, b0 & ~dac, b1 & ~dac, b0 & dac, b1 & dac)
            )

        leaves_c = 0
        ch_c = {}
        for m_hi in range(1 << 16):
            m = m_hi << 1  # bit 0 = 0 (0 -> 17 by switching vertex 17)
            dead = False
            for a, b, c, d, wcm in hot_4sets:
                ma = (m >> a) & 1
                code = (
                    (ma ^ ((m >> b) & 1))
                    | ((ma ^ ((m >> c) & 1)) << 1)
                    | ((ma ^ ((m >> d) & 1)) << 2)
                )
                if (wcm >> code) & 1:
                    dead = True
                    break
            if dead:
                continue
            # Sound fast check on 12 triples {a,b,c,17}:
            # On R = {0..16} \ {a,b,c}, bit 2 of vertex u's code is L[u][a] ^ L[u][17]
            # = (1 - L[a][u]) ^ (1 - L[17][u]) = L[a][u] ^ L[17][u] = ((ra ^ m) >> u) & 1!
            for ra_m, b00, b01, b10, b11 in fast_tri_data:
                dam = ra_m ^ m
                if h9_14_edmonds(
                    (b00 & ~dam).bit_count(),
                    (b01 & ~dam).bit_count(),
                    (b10 & ~dam).bit_count(),
                    (b11 & ~dam).bit_count(),
                    (b00 & dam).bit_count(),
                    (b01 & dam).bit_count(),
                    (b10 & dam).bit_count(),
                    (b11 & dam).bit_count(),
                ):
                    dead = True
                    break
            if dead:
                continue
            r18 = [rows17[u] | ((((m >> u) & 1) ^ 1) << 17) for u in range(17)] + [m]
            require_tournament_rows(r18, 18)
            if is_H9_14_free_full18(r18):
                leaves_c += 1
                ci = certify_leaf_18_gf32_strict(r18)
                ch_c[ci] = ch_c.get(ci, 0) + 1
                cand_hist[ci] = cand_hist.get(ci, 0) + 1
        got_counts.append(leaves_c)
        tot_leaves += leaves_c
        print(
            f"  PASS Case 1 {name:26s}: {leaves_c:3d} H_9^(14)-free leaves -> "
            f"ALL {leaves_c:3d} GF(32) B*B^-1=I_36 CERTIFIED (points={ch_c}, {fmt_elapsed_ns(time.monotonic_ns() - t0)})"
        )
    if tuple(got_counts) != expected_counts or tot_leaves != 222:
        fail(
            f"Case 1 leaf count guard failed: expected {expected_counts} (sum 222), "
            f"got {tuple(got_counts)} (sum {tot_leaves})"
        )
    return tot_leaves, cand_hist


# =============================================================================
# Section 2.2: Case 2 (All 145 Ranked Case-2 G_192-Orbits, Direct GF(32))
# =============================================================================
def solve_case2_orbit_strict(comp, my_idx, rank_map):
    t0 = time.monotonic_ns()
    atoms = []
    code_of = []
    cur = 0
    for code in range(8):
        if comp[code] > 0:
            atoms.append(list(range(cur, cur + comp[code])))
            code_of.extend([code] * comp[code])
            cur += comp[code]
    FULL14 = (1 << 14) - 1
    rf = [FULL14, 0, 0, 0]
    for q in range(14):
        c = code_of[q]
        if not ((c >> 0) & 1):
            rf[1] |= 1 << q
        if not ((c >> 1) & 1):
            rf[2] |= 1 << q
        if not ((c >> 2) & 1):
            rf[3] |= 1 << q

    rank_get = rank_map.get

    def kills(c0, c1, c2, c3, c4, c5, c6, c7):
        if h9_14_edmonds(c0, c1, c2, c3, c4, c5, c6, c7):
            return True
        return rank_get((c0, c1, c2, c3, c4, c5, c6, c7), 999) < my_idx

    # 1. Single-vertex domains with Redei Hamiltonian paths + exact 1-swap pruning
    doms = []
    for p in range(14):
        ap = next(A for A in atoms if p in A)
        idx = ap.index(p)
        req1 = (1 << ap[idx + 1]) if idx + 1 < len(ap) else 0
        req0 = (1 << ap[idx - 1]) if idx - 1 >= 0 else 0
        m13 = FULL14 ^ (1 << p)
        swap_info = []
        for qd in range(4):
            qa, qb, qc = [i for i in range(4) if i != qd]
            dab = rf[qa] ^ rf[qb]
            dac = rf[qa] ^ rf[qc]
            swap_info.append(
                (
                    m13 & ~dab & ~dac,
                    m13 & dab & ~dac,
                    m13 & ~dab & dac,
                    m13 & dab & dac,
                    rf[qa] & m13,
                    SWAP1_TMASKS[(qd, (rf[qd] >> p) & 1)],
                )
            )
        free_q = [q for q in range(14) if q != p and not (((req1 | req0) >> q) & 1)]
        nf = len(free_q)
        valid = []
        for sub in range(1 << nf):
            m = req1
            for j in range(nf):
                if (sub >> j) & 1:
                    m |= 1 << free_q[j]
            ok32 = FULL32
            for b00, b01, b10, b11, rqa, tmasks in swap_info:
                dp = m ^ rqa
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
                    tm = tmasks[code]
                    if (ok32 & tm) == 0:
                        continue
                    cnt13[code] += 1
                    if kills(
                        cnt13[0],
                        cnt13[1],
                        cnt13[2],
                        cnt13[3],
                        cnt13[4],
                        cnt13[5],
                        cnt13[6],
                        cnt13[7],
                    ):
                        ok32 &= ~tm
                        if ok32 == 0:
                            break
                    cnt13[code] -= 1
                if ok32 == 0:
                    break
            if ok32 != 0:
                valid.append((m, ok32))
        if not valid:
            return 0, 0, {}, time.monotonic_ns() - t0
        doms.append(valid)

    def pair_ok32(u, mu, vp, mvp, ok_cur):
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
                if kills(
                    cnt12[0],
                    cnt12[1],
                    cnt12[2],
                    cnt12[3],
                    cnt12[4],
                    cnt12[5],
                    cnt12[6],
                    cnt12[7],
                ):
                    ok_cur &= ~km
                    if ok_cur == 0:
                        return 0
                cnt12[cc] -= 1
                cnt12[cd] -= 1
        return ok_cur

    # 2. Two rounds of pairwise AC-3 on pairs with domain product <= 15,000
    for _rd in range(2):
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
                        if pair_ok32(u, mu, v, mv, ok_uv) != 0:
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
                            return 0, 0, {}, time.monotonic_ns() - t0
        if _rd == 0:
            doms = [
                [doms[u][ui] for ui in range(nD[u]) if (alive[u] >> ui) & 1]
                for u in range(14)
            ]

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

    v_to_q = [sum(((1 - ((rf[k] >> v) & 1)) << (14 + k)) for k in range(4)) for v in range(14)]
    assigned = [-1] * 14
    nodes = 0
    leaves = 0
    chist = {}
    FULL18 = (1 << 18) - 1

    def bt(al, ok32_cur, depth):
        nonlocal nodes, leaves
        nodes += 1
        if depth == 14:
            for t in range(32):
                if not ((ok32_cur >> t) & 1):
                    continue
                adj = Q32_ADJ[t]
                r18 = [doms[u][assigned[u]][0] | v_to_q[u] for u in range(14)]
                for qi in range(4):
                    rq = rf[qi]
                    for qj in range(4):
                        if qi != qj and adj[qi][qj]:
                            rq |= 1 << (14 + qj)
                    r18.append(rq)
                require_tournament_rows(r18, 18)
                if is_H9_14_free_full18(r18):
                    leaves += 1
                    ci = certify_leaf_18_gf32_strict(r18)
                    chist[ci] = chist.get(ci, 0) + 1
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
            ok_nxt = ok32_cur & ok_u
            if ok_nxt == 0:
                continue
            for vp in prev:
                ok_nxt = pair_ok32(best_u, mu, vp, doms[vp][assigned[vp]][0], ok_nxt)
                if ok_nxt == 0:
                    break
            if ok_nxt == 0:
                continue
            if len(prev) >= 2:
                np = len(prev)
                pm = [doms[v][assigned[v]][0] for v in prev]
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
                            eb = (
                                ((rf[qb] >> va) & 1)
                                | (((rf[qb] >> vb) & 1) << 1)
                                | (((rf[qb] >> best_u) & 1) << 2)
                            )
                            ec = (
                                ((rf[qc] >> va) & 1)
                                | (((rf[qc] >> vb) & 1) << 1)
                                | (((rf[qc] >> best_u) & 1) << 2)
                            )
                            ed = (
                                ((rf[qd] >> va) & 1)
                                | (((rf[qd] >> vb) & 1) << 1)
                                | (((rf[qd] >> best_u) & 1) << 2)
                            )
                            for ba, bb, bc, km in b8:
                                if (ok_nxt & km) == 0:
                                    continue
                                cb = eb ^ (7 if ba else 0)
                                cc = ec ^ (7 if bb else 0)
                                cd = ed ^ (7 if bc else 0)
                                cnt11[cb] += 1
                                cnt11[cc] += 1
                                cnt11[cd] += 1
                                if kills(
                                    cnt11[0],
                                    cnt11[1],
                                    cnt11[2],
                                    cnt11[3],
                                    cnt11[4],
                                    cnt11[5],
                                    cnt11[6],
                                    cnt11[7],
                                ):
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
            if len(prev) >= 3:
                ru18 = mu | v_to_q[best_u]
                p18 = [(v, doms[v][assigned[v]][0] | v_to_q[v]) for v in prev]
                np = len(p18)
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
                            c0 = (b00 & ~dau).bit_count()
                            c4 = (b00 & dau).bit_count()
                            c1 = (b01 & ~dau).bit_count()
                            c5 = (b01 & dau).bit_count()
                            c2 = (b10 & ~dau).bit_count()
                            c6 = (b10 & dau).bit_count()
                            c3 = (b11 & ~dau).bit_count()
                            c7 = (b11 & dau).bit_count()
                            if max(c0, c1, c2, c3, c4, c5, c6, c7) <= 5 and kills(
                                c0, c1, c2, c3, c4, c5, c6, c7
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
                    if has_compat[best_u][v]:
                        nm = nxt[v] & compat[best_u][v][ui]
                    else:
                        nm = nxt[v] & split[v][best_u][1 - ((mu >> v) & 1)]
                    if nm == 0:
                        dead = True
                        break
                    nxt[v] = nm
            if not dead:
                assigned[best_u] = ui
                bt(nxt, ok_nxt, depth + 1)
                assigned[best_u] = -1

    bt(alive, FULL32, 0)
    return nodes, leaves, chist, time.monotonic_ns() - t0


def run_section_2_2(case2_orbs, rank_map):
    print("\n=== Section 2.2: Case 2 (All 145 Ranked G_192-Orbits, Direct GF(32) Every Leaf) ===")
    t0 = time.monotonic_ns()
    tot_nodes = 0
    tot_leaves = 0
    zero_node_orbs = 0
    chist = {}
    nonzero_orbs = []
    for idx, comp in enumerate(case2_orbs):
        nd, lv, ch, dt = solve_case2_orbit_strict(comp, idx, rank_map)
        tot_nodes += nd
        tot_leaves += lv
        if nd == 0 and lv == 0:
            zero_node_orbs += 1
        for k, v in ch.items():
            chist[k] = chist.get(k, 0) + v
        if lv > 0:
            nonzero_orbs.append((idx + 1, comp, nd, lv, ch))
            print(
                f"  PASS Case 2 [{idx + 1:3d}/145] {comp}: nodes={nd:4d}, "
                f"H_9^(14)-free leaves={lv:2d} -> ALL {lv:2d} GF(32) B*B^-1=I_36 CERTIFIED "
                f"(points={ch}, {fmt_elapsed_ns(dt)})"
            )
    dt_all = time.monotonic_ns() - t0
    print(
        f"  PASS Case 2 Summary: 145/145 orbits exhausted ({zero_node_orbs} dead at 0 nodes), "
        f"{tot_nodes} total MRV nodes, {tot_leaves}/{tot_leaves} surviving H_9^(14)-free leaves "
        f"directly certified via B*B^-1=I_36 over GF(32) (points={chist}, {fmt_elapsed_ns(dt_all)})."
    )
    if tot_nodes != 9486 or tot_leaves != 181 or zero_node_orbs != 105:
        fail(
            f"Case 2 count guard failed: expected (nodes=9486, leaves=181, zero_node=105), "
            f"got ({tot_nodes}, {tot_leaves}, {zero_node_orbs})"
        )
    return tot_nodes, tot_leaves, chist


def main():
    t_start = time.monotonic_ns()
    run_section_0()
    run_section_1_1_and_1_2()
    all_orbits_14 = run_section_1_3()
    case2_orbs, rank_map = run_section_2_0(all_orbits_14)
    c1_leaves, c1_hist = run_section_2_1()
    c2_nodes, c2_leaves, c2_hist = run_section_2_2(case2_orbs, rank_map)
    tot_leaves = c1_leaves + c2_leaves
    if c1_leaves != 222 or c2_leaves != 181 or tot_leaves != 403 or c2_nodes != 9486:
        fail(
            f"Grand-total count guard failed: c1={c1_leaves}, c2={c2_leaves}, "
            f"tot={tot_leaves}, nodes={c2_nodes}"
        )
    print(
        f"\nALL CHECKS PASSED: Conjecture D at N = 18, (12, 3) CERTIFIED "
        f"(Case 1: {c1_leaves} leaves {c1_hist}; Case 2: 145 orbits, {c2_nodes} MRV nodes, "
        f"{c2_leaves} leaves {c2_hist}; GRAND TOTAL {tot_leaves}/{tot_leaves} surviving "
        f"H_9^(14)-free leaves directly certified via B*B^-1 = I_36 over GF(32); "
        f"total {fmt_elapsed_ns(time.monotonic_ns() - t_start)})."
    )


if __name__ == "__main__":
    main()
