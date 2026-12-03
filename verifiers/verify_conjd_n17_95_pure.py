r"""
Standalone Pure-Math Zero-SAT Verifier for Conjecture D at N = 17, (e_1, e_2) = (9, 5)
======================================================================================

Verifies every computational component of paper/paper_conjd.tex (Proposition 5.10) using ONLY the
Python standard library, exact finite-field arithmetic over GF(2^16) and GF(32),
strict precision-tracked Laurent series arithmetic (with explicit exactness tag
end=None, no finite sentinel threshold), zero SAT solvers, zero assert statements,
zero floating-point math (integer time.monotonic_ns() used solely for runtime logging),
and zero division operators in executable code.

Sections:
  0.0  Field primitivity, raw-mul cross-checks, 0**k rejection, Laurent exactness tests,
       and finite spot-checks of 46x46 N^{(1)}_{17, L}, 46x46 N^{(X^9 Y^4)}_{17, L}, and
       full 60x60 B_{17, L}|_{P_{9, 5}}, plus entry-for-entry Seidel-switching and
       arc-reversal invariance of BOTH 46x46 bordered matrices.
  1.1  Finite precision-tracked Laurent spot-checks of Prop. 5.10, Step 1A (exact 1-source-peel
       limit s^{-92} det N^{(X^9 Y^4)}_{17, L} -> a_r^{-92} det N^{(X^9 Y^4)}_{16, L_r}).
  1.2  Finite precision-tracked Laurent spot-checks of Prop. 5.10, Step 1A (exact equal-scale
       2-peel limit t^{-156} det N^{(X^9 Y^4)}_{16, L_r} ->
       a_1^{-74} a_2^{-74} (a_1 + a_2)^{-10} (det H_9)^2 det B^{(3)}_{14, L_r|_R}|_{P_{6, 3}}).
  1.3  Finite-field spot-checks across ALL 47 4-part partitions of 14 (8 win / 39 fail)
       + S_4-invariance across all permutations + exact closed-form eps^{-12}
       4-rainbow-triple + distinct-U_2 Hermite-Lagrange Laurent formula on ALL 8/8
       winning partitions (with exact atom-count verification).
  1.4  Finite precision-tracked Laurent spot-checks of Prop. 5.10, Step 1B (exact eps^{-32}
       zero-corner 3-target (1, 1, 1) coalescing of N^{(1)}_{17, L} -> M^{(1, 1, 1)}_{17, L}).
  1.5  Finite precision-tracked Laurent spot-checks of Prop. 5.10, Step 1B (exact two-scale
       1-peel t^{158} decoupling of M^{(1, 1, 1)}_{17, L} onto Theorem 3.10 (Section 3.6) N = 10, (5, 2)
       and exact closed-form 18x18 det(H_18) bit-for-bit match).
  1.6  Exact verification of Prop. 5.10, Step 1B (Engine 2 sufficiency criterion): all 8 bit-triples
       (bp, br1, br2) in mu_tilde at t^{42}, 500/500 borderline GF(2^16) trials of the
       2x2 W_p criterion (0 FP, 0 FN), 100/100 adversarial single-p checks against closed-form
       det(H_18) + Seidel-switching invariance, and 10/10 end-to-end det M^{(1, 1, 1)}_{17, L} != 0
       confirmations on random winning 4A triples.
  2.0  Exact arithmetic derivation of the 10 ranked Case-2 boundary partitions of 14 from
       Prop. 4.4 (N = 15, (9, 3)), independent brute-force cross-checks
       of 1-swap / 2-swap / ok4 reversal+U-switch normalization, and non-vacuity checks on
       explicit T_3[C_7, C_7, C_3] (BOTH-free, 46x46 GF(32) certified) and
       T_4[S_4, S_4, S_4, C_5] (H_9-free, killed by Engine 2).
  2.1  Case 1: Exhaustive scan of all 2^14 = 16,384 1-extensions of T_5[C_3^5] -> 760
       valid -> 500 H_9-free -> 20 (H_9 + 4A)-free 17-tournament leaves, EVERY leaf
       validated via require_tournament_rows and directly certified via 46x46 GF(32)
       N * N^{-1} = I_46.
  2.2  Case 2: Exhaustive 6-core sharded AC-3 + MRV + sound Engine-2-pruned enumeration
       of ALL 10 ranked boundary partitions -> 5,707 surviving (H_9 + 4A)-free leaves
       (834,014 total MRV nodes; 5,727 grand total leaves with Case 1), EVERY leaf
       validated and directly certified via 46x46 GF(32) N * N^{-1} = I_46 (zero
       deduplication, zero caching, explicit exact node and leaf count guards!).

Usage:
  python3 -B -O -W error verifiers/verify_conjd_n17_95_pure.py
"""

import multiprocessing
import os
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
GF16_EXP = [0] * 131070
GF16_LOG = [0] * 65536
_x = 1
for _i in range(65535):
    GF16_EXP[_i] = _x
    GF16_EXP[_i + 65535] = _x
    GF16_LOG[_x] = _i
    _x <<= 1
    if _x & 0x10000:
        _x ^= GF16_POLY


def gf16_mul_raw(a, b):
    res = 0
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        if a & 0x10000:
            a ^= GF16_POLY
        b >>= 1
    return res


def gf16_mul(a, b):
    if a == 0 or b == 0:
        return 0
    return GF16_EXP[GF16_LOG[a] + GF16_LOG[b]]


def gf16_inv(a):
    if a == 0:
        fail("GF(2^16) division by zero")
    return GF16_EXP[65535 - GF16_LOG[a]]


def gf16_pow(a, e):
    if e == 0:
        if a == 0:
            fail("GF(2^16) 0**0 is undefined")
        return 1
    if e < 0:
        if a == 0:
            fail("GF(2^16) 0**k with k < 0 is undefined")
        return gf16_inv(gf16_pow(a, -e))
    if a == 0:
        return 0
    _, idx = divmod(GF16_LOG[a] * e, 65535)
    return GF16_EXP[idx]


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
        row_c = A[col]
        for r in range(col + 1, n):
            ar = A[r][col]
            if ar != 0:
                fac = gf16_mul(ar, inv_pv)
                row_r = A[r]
                for j in range(col + 1, n):
                    cj = row_c[j]
                    if cj != 0:
                        row_r[j] ^= gf16_mul(fac, cj)
    return det


GF32_POLY = 0x25  # x^5 + x^2 + 1 (primitive over GF(2))
GF32_EXP = [0] * 62
GF32_LOG = [0] * 32
_x = 1
for _i in range(31):
    GF32_EXP[_i] = _x
    GF32_EXP[_i + 31] = _x
    GF32_LOG[_x] = _i
    _x <<= 1
    if _x & 32:
        _x ^= GF32_POLY


def gf32_mul_raw(a, b):
    res = 0
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        if a & 32:
            a ^= GF32_POLY
        b >>= 1
    return res


def gf32_mul(a, b):
    if a == 0 or b == 0:
        return 0
    return GF32_EXP[GF32_LOG[a] + GF32_LOG[b]]


def gf32_inv(a):
    if a == 0:
        fail("GF(32) division by zero")
    return GF32_EXP[31 - GF32_LOG[a]]


def gf32_pow(a, e):
    if e == 0:
        if a == 0:
            fail("GF(32) 0**0 is undefined")
        return 1
    if e < 0:
        if a == 0:
            fail("GF(32) 0**k with k < 0 is undefined")
        return gf32_inv(gf32_pow(a, -e))
    if a == 0:
        return 0
    _, idx = divmod(GF32_LOG[a] * e, 31)
    return GF32_EXP[idx]


# =============================================================================
# Section 0B: Strict Precision-Tracked Laurent Series over GF(2^16)
# =============================================================================
# Representations:
#   - None                      : exact zero (end = None)
#   - ("ZERO_O", end)           : truncated zero O(t^end)
#   - (val, coeffs, end)        : nonzero series sum_{k>=0} coeffs[k] t^{val+k} (+ O(t^end) if end is not None)
#                                 with coeffs[0] != 0 and (end is None or val + len(coeffs) <= end).


def _l_min_end(e1, e2):
    if e1 is None:
        return e2
    if e2 is None:
        return e1
    return e1 if e1 < e2 else e2


def l_const(c, val=0):
    if c == 0:
        return None
    return (val, [c], None)


def l_zero_o(end):
    return ("ZERO_O", end)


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
    trimmed = coeffs[k:]
    if end is not None and new_val + len(trimmed) > end:
        trimmed = trimmed[: end - new_val]
    return (new_val, trimmed, end)


def l_add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    if a[0] == "ZERO_O" and b[0] == "ZERO_O":
        return ("ZERO_O", a[1] if a[1] < b[1] else b[1])
    if a[0] == "ZERO_O":
        end_a = a[1]
        vb, cb, eb = b
        end = _l_min_end(end_a, eb)
        if vb >= end:
            return ("ZERO_O", end)
        keep = len(cb) if len(cb) <= end - vb else end - vb
        return _l_norm(vb, cb[:keep], end)
    if b[0] == "ZERO_O":
        return l_add(b, a)
    va, ca, ea = a
    vb, cb, eb = b
    end = _l_min_end(ea, eb)
    v = va if va < vb else vb
    if end is not None and v >= end:
        return ("ZERO_O", end)
    hi = va + len(ca)
    hb = vb + len(cb)
    if hb > hi:
        hi = hb
    if end is not None and hi > end:
        hi = end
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
        out_len = len(ca) + len(cb) - 1
        if out_len > end - v:
            out_len = end - v
    out = [0] * out_len
    for i, xa in enumerate(ca):
        if xa == 0:
            continue
        lim = out_len - i
        if lim > len(cb):
            lim = len(cb)
        for j in range(lim):
            xb = cb[j]
            if xb != 0:
                out[i + j] ^= gf16_mul(xa, xb)
    return _l_norm(v, out, end)


def l_inv(a, rel_prec=16):
    if a is None:
        fail("Laurent inversion of exact zero")
    if a[0] == "ZERO_O":
        fail(f"Laurent inversion of truncated zero O(t^{a[1]})")
    va, ca, ea = a
    p = rel_prec if ea is None else (rel_prec if rel_prec <= ea - va else ea - va)
    if p <= 0:
        fail("Insufficient precision for Laurent inversion")
    inv0 = gf16_inv(ca[0])
    res = [inv0]
    lc = len(ca)
    for k in range(1, p):
        s = 0
        lim = k + 1 if k + 1 < lc else lc
        for j in range(1, lim):
            cj = ca[j]
            rk = res[k - j]
            if cj != 0 and rk != 0:
                s ^= gf16_mul(cj, rk)
        res.append(gf16_mul(s, inv0))
    return _l_norm(-va, res, -va + p)


def l_det(M, rel_prec=16):
    n = len(M)
    A = [row[:] for row in M]
    det = l_const(1, 0)
    for col in range(n):
        piv = -1
        best_v = None
        for r in range(col, n):
            e = A[r][col]
            if e is not None and e[0] != "ZERO_O":
                if best_v is None or e[0] < best_v:
                    best_v = e[0]
                    piv = r
        if piv == -1:
            for r in range(col, n):
                e = A[r][col]
                if e is not None and e[0] == "ZERO_O":
                    fail(f"Ambiguous all-zero column {col} with truncated zero O(t^{e[1]})")
            return None
        for r in range(col, n):
            e = A[r][col]
            if e is not None and e[0] == "ZERO_O" and e[1] <= best_v:
                fail(f"Ambiguous pivot at col {col}: truncated zero O(t^{e[1]}) <= best_v {best_v}")
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        det = l_mul(det, pv, rel_prec=rel_prec)
        inv_pv = l_inv(pv, rel_prec=rel_prec)
        row_c = A[col]
        for r in range(col + 1, n):
            ar = A[r][col]
            if ar is None:
                continue
            fac = l_mul(ar, inv_pv, rel_prec=rel_prec)
            row_r = A[r]
            for j in range(col + 1, n):
                cj = row_c[j]
                if cj is not None:
                    row_r[j] = l_add(row_r[j], l_mul(fac, cj, rel_prec=rel_prec))
    return det


# =============================================================================
# Section 0C: Tournament & Matrix Helpers over GF(2^16) and GF(32)
# =============================================================================
ALL17 = (1 << 17) - 1
ALL15 = (1 << 15) - 1
ALL14 = (1 << 14) - 1
PAIRS_45 = [(i, j) for i in range(9) for j in range(5)]


def require_tournament_rows(rows, n):
    if len(rows) != n:
        fail(f"Expected {n} rows, got {len(rows)}")
    mask = (1 << n) - 1
    for i in range(n):
        r = rows[i]
        if r < 0 or r > mask:
            fail(f"Row {i} out of range")
        if (r >> i) & 1:
            fail(f"Self-loop at vertex {i}")
    for i in range(n):
        ri = rows[i]
        for j in range(i + 1, n):
            if ((ri >> j) & 1) == ((rows[j] >> i) & 1):
                fail(f"Invalid tournament edge ({i}, {j})")


def rows_to_mat(rows, n):
    return [[(rows[i] >> j) & 1 for j in range(n)] for i in range(n)]


def mat_to_rows(L):
    n = len(L)
    return [sum((1 << j) for j in range(n) if L[i][j]) for i in range(n)]


def random_tournament_mat(rng, n):
    L = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            b = rng.randrange(2)
            L[i][j] = b
            L[j][i] = 1 - b
    return L


def seidel_switch_mat(L, subset):
    n = len(L)
    in_s = [False] * n
    for v in subset:
        in_s[v] = True
    out = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i != j:
                out[i][j] = L[i][j] ^ (1 if in_s[i] else 0) ^ (1 if in_s[j] else 0)
    return out


def reverse_mat(L):
    n = len(L)
    return [[0 if i == j else (1 - L[i][j]) for j in range(n)] for i in range(n)]


def switch_to_source_mat(L, u):
    n = len(L)
    sw = [v for v in range(n) if v != u and L[u][v] == 0]
    return seidel_switch_mat(L, sw)


def lagrange_weights_gf16(ws):
    n = len(ws)
    lam = []
    for i in range(n):
        p = 1
        wi = ws[i]
        for j in range(n):
            if i != j:
                p = gf16_mul(p, wi ^ ws[j])
        lam.append(gf16_inv(p))
    return lam


def build_B3_gf16(n, d1, d2, L, ws):
    lam = lagrange_weights_gf16(ws)
    maxd = d1 + d2
    wp = [[1] * (maxd + 1) for _ in range(n)]
    for u in range(n):
        for k in range(1, maxd + 1):
            wp[u][k] = gf16_mul(wp[u][k - 1], ws[u])
    pairs = [(i, j) for i in range(d1 + 1) for j in range(d2 + 1)]
    dim = len(pairs)
    M = [[0] * dim for _ in range(dim)]
    for u in range(n):
        for v in range(n):
            if L[u][v] == 0:
                continue
            d = ws[u] ^ ws[v]
            d3 = gf16_mul(gf16_mul(d, d), d)
            wt = gf16_mul(gf16_mul(lam[u], lam[v]), d3)
            for ri, (i1, j1) in enumerate(pairs):
                v1 = gf16_mul(wt, gf16_mul(wp[u][i1], wp[v][j1]))
                for ci, (i2, j2) in enumerate(pairs):
                    M[ri][ci] ^= gf16_mul(v1, gf16_mul(wp[v][i2], wp[u][j2]))
    return M


def build_B_full_gf16(n, e1, e2, L, ws):
    """Full (e1+1)*(e2+1) bilinear form B_{n, L} on P_{e1, e2}."""
    lam = lagrange_weights_gf16(ws)
    maxd = e1 if e1 > e2 else e2
    wp = [[1] * (maxd + 1) for _ in range(n)]
    for u in range(n):
        for k in range(1, maxd + 1):
            wp[u][k] = gf16_mul(wp[u][k - 1], ws[u])
    pairs = [(i, j) for i in range(e1 + 1) for j in range(e2 + 1)]
    dim = len(pairs)
    M = [[0] * dim for _ in range(dim)]
    for u in range(n):
        for v in range(n):
            if L[u][v] == 0:
                continue
            wt = gf16_mul(gf16_mul(lam[u], lam[v]), ws[u] ^ ws[v])
            for ri, (i1, j1) in enumerate(pairs):
                v1 = gf16_mul(wt, gf16_mul(wp[u][i1], wp[v][j1]))
                for ci, (i2, j2) in enumerate(pairs):
                    M[ri][ci] ^= gf16_mul(v1, gf16_mul(wp[v][i2], wp[u][j2]))
    return M


def build_N46_gf16(n, L, ws, ag, bg):
    """46x46 bordered matrix N^{(X^ag Y^bg)}_{n, L} on P_{8, 4} + K."""
    lam = lagrange_weights_gf16(ws)
    maxd = 8 + bg
    if 4 + ag > maxd:
        maxd = 4 + ag
    if 9 > maxd:
        maxd = 9
    wp = [[1] * (maxd + 1) for _ in range(n)]
    for u in range(n):
        for k in range(1, maxd + 1):
            wp[u][k] = gf16_mul(wp[u][k - 1], ws[u])
    M = [[0] * 46 for _ in range(46)]
    for u in range(n):
        for v in range(n):
            if L[u][v] == 0:
                continue
            d = ws[u] ^ ws[v]
            d2 = gf16_mul(d, d)
            d3 = gf16_mul(d2, d)
            ll = gf16_mul(lam[u], lam[v])
            wt3 = gf16_mul(ll, d3)
            wt2 = gf16_mul(ll, d2)
            for ri, (i1, j1) in enumerate(PAIRS_45):
                v1 = gf16_mul(wt3, gf16_mul(wp[u][i1], wp[v][j1]))
                for ci, (i2, j2) in enumerate(PAIRS_45):
                    M[ri][ci] ^= gf16_mul(v1, gf16_mul(wp[v][i2], wp[u][j2]))
                pv = gf16_mul(wt2, gf16_mul(wp[u][i1 + bg], wp[v][j1 + ag]))
                M[ri][45] ^= pv
                M[45][ri] ^= pv
    return M


# =============================================================================
# Section 0D: Fast Direct 46x46 GF(32) N^{(1)}_{17, L} * N^{-1} = I_46 Certifier
# =============================================================================
EVAL_PTS_F32 = (
    tuple(range(17)),
    tuple(range(1, 18)),
    tuple(range(16)) + (17,),
    tuple(2 * i for i in range(16)) + (1,),
)


def _precomp_f32_pt(ws):
    lam = []
    for i in range(17):
        p = 1
        wi = ws[i]
        for j in range(17):
            if i != j:
                p = gf32_mul(p, wi ^ ws[j])
        lam.append(gf32_inv(p))
    wp13 = [[1] * 13 for _ in range(17)]
    for u in range(17):
        for k in range(1, 13):
            wp13[u][k] = gf32_mul(wp13[u][k - 1], ws[u])
    wt3 = [[0] * 17 for _ in range(17)]
    wt2 = [[0] * 17 for _ in range(17)]
    for u in range(17):
        for v in range(17):
            if u == v:
                continue
            d = ws[u] ^ ws[v]
            d2 = gf32_mul(d, d)
            d3 = gf32_mul(d2, d)
            ll = gf32_mul(lam[u], lam[v])
            wt2[u][v] = gf32_mul(ll, d2)
            wt3[u][v] = gf32_mul(ll, d3)
    return wp13, wt2, wt3


F32_TABLES = tuple(_precomp_f32_pt(ws) for ws in EVAL_PTS_F32)


def build_N46_f32_from_rows(rows, pt_idx):
    wp13, wt2, wt3 = F32_TABLES[pt_idx]
    S = [[0] * 13 for _ in range(13)]
    psi_S = [[0] * 5 for _ in range(9)]
    for u in range(17):
        ru = rows[u]
        w3u = wt3[u]
        w2u = wt2[u]
        wpu = wp13[u]
        u3 = [0] * 13
        u2 = [0] * 5
        for v in range(17):
            if (ru >> v) & 1:
                c3 = w3u[v]
                c2 = w2u[v]
                wpv = wp13[v]
                for b in range(13):
                    u3[b] ^= gf32_mul(c3, wpv[b])
                for j in range(5):
                    u2[j] ^= gf32_mul(c2, wpv[j])
        for a in range(13):
            wa = wpu[a]
            Sa = S[a]
            for b in range(13):
                Sa[b] ^= gf32_mul(wa, u3[b])
        for i in range(9):
            wi = wpu[i]
            pi = psi_S[i]
            for j in range(5):
                pi[j] ^= gf32_mul(wi, u2[j])
    M = [[0] * 46 for _ in range(46)]
    for r, (i1, j1) in enumerate(PAIRS_45):
        Mr = M[r]
        for c, (i2, j2) in enumerate(PAIRS_45):
            Mr[c] = S[i1 + j2][j1 + i2]
        pv = psi_S[i1][j1]
        Mr[45] = pv
        M[45][r] = pv
    return M


def invert_and_verify_46_f32(M):
    n = 46
    A = [M[i][:] + [1 if j == i else 0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv == -1:
            return False
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
        inv_p = gf32_inv(A[col][col])
        rc = A[col]
        for j in range(col, 2 * n):
            if rc[j] != 0:
                rc[j] = gf32_mul(rc[j], inv_p)
        for r in range(n):
            if r != col and A[r][col] != 0:
                f = A[r][col]
                rr = A[r]
                for j in range(col, 2 * n):
                    if rc[j] != 0:
                        rr[j] ^= gf32_mul(f, rc[j])
    invM = [A[i][n:] for i in range(n)]
    for i in range(n):
        Mi = M[i]
        for j in range(n):
            s = 0
            for k in range(n):
                if Mi[k] != 0 and invM[k][j] != 0:
                    s ^= gf32_mul(Mi[k], invM[k][j])
            if s != (1 if i == j else 0):
                return False
    return True


def certify_leaf_46_f32(rows):
    require_tournament_rows(rows, 17)
    for pt_idx in range(len(EVAL_PTS_F32)):
        if invert_and_verify_46_f32(build_N46_f32_from_rows(rows, pt_idx)):
            return pt_idx
    fail("Leaf failed 46x46 GF(32) certification at all evaluation points")


# =============================================================================
# Section 0.0: Field, Laurent, Bridge, and Invariance Self-Checks
# =============================================================================
def verify_section_0():
    t0 = time.monotonic_ns()
    print("[Section 0.0] Field primitivity, Laurent exactness, 46x46/60x60 bridge & invariance...", flush=True)
    # Primitivity of GF(2^16) and GF(32)
    if len(set(GF16_EXP[:65535])) != 65535 or GF16_EXP[65535] != 1:
        fail("GF(2^16) generator not primitive")
    if len(set(GF32_EXP[:31])) != 31 or GF32_EXP[31] != 1:
        fail("GF(32) generator not primitive")
    rng = random.Random(179500)
    for _ in range(300):
        a = rng.randrange(65536)
        b = rng.randrange(65536)
        if gf16_mul(a, b) != gf16_mul_raw(a, b):
            fail("GF(2^16) mul mismatch")
    for a in range(32):
        for b in range(32):
            if gf32_mul(a, b) != gf32_mul_raw(a, b):
                fail("GF(32) mul mismatch")
    # 0**k rejection (k <= 0)
    for fn, bad_e in ((gf16_pow, 0), (gf16_pow, -1), (gf32_pow, 0), (gf32_pow, -2)):
        raised = False
        try:
            fn(0, bad_e)
        except RuntimeError:
            raised = True
        if not raised:
            fail("Failed to reject 0**k with k <= 0")
    # Laurent exactness regression at large P = 200000
    z_big = l_add(l_add(l_zero_o(200000), l_const(1, 0)), l_const(1, 0))
    if z_big != ("ZERO_O", 200000):
        fail(f"Laurent exactness regression failed: got {z_big}")
    if l_add(l_const(1, 0), l_const(1, 0)) is not None:
        fail("Exact Laurent cancellation failed")
    # Bridge + Seidel-switching + arc-reversal invariance on 46x46 N^{(1)}, N^{(X^9 Y^4)}, and 60x60 B_{17, L}
    L = random_tournament_mat(rng, 17)
    ws = sample_range_int(rng, 100, 60000, 17)
    L_sw = seidel_switch_mat(L, [0, 3, 5, 8, 12, 16])
    L_rev = reverse_mat(L)
    for tag, ag, bg in (("N^{(1)}", 0, 0), ("N^{(X^9 Y^4)}", 9, 4)):
        M0 = build_N46_gf16(17, L, ws, ag, bg)
        M_sw = build_N46_gf16(17, L_sw, ws, ag, bg)
        M_rev = build_N46_gf16(17, L_rev, ws, ag, bg)
        if M0 != M_sw:
            fail(f"{tag} failed Seidel-switching invariance")
        if M0 != M_rev:
            fail(f"{tag} failed arc-reversal invariance")
        for i in range(46):
            if M0[i][i] != 0:
                fail(f"{tag} non-zero diagonal at {i}")
            for j in range(i + 1, 46):
                if M0[i][j] != M0[j][i]:
                    fail(f"{tag} not symmetric at ({i}, {j})")
        d46 = gf16_det(M0)
        if d46 == 0:
            fail(f"{tag} singular on random 17-tournament")
    d60 = gf16_det(build_B_full_gf16(17, 9, 5, L, ws))
    if d60 == 0:
        fail("Full 60x60 B_{17, L}|_{P_{9, 5}} singular on random 17-tournament")
    # Cross-check fast GF(32) builder against direct GF(32) definition
    rows = mat_to_rows(L)
    M_fast = build_N46_f32_from_rows(rows, 0)
    ws0 = EVAL_PTS_F32[0]
    lam0 = []
    for i in range(17):
        p = 1
        for j in range(17):
            if i != j:
                p = gf32_mul(p, ws0[i] ^ ws0[j])
        lam0.append(gf32_inv(p))
    wp0 = [[1] * 10 for _ in range(17)]
    for u in range(17):
        for k in range(1, 10):
            wp0[u][k] = gf32_mul(wp0[u][k - 1], ws0[u])
    M_ref = [[0] * 46 for _ in range(46)]
    for u in range(17):
        for v in range(17):
            if L[u][v] == 0:
                continue
            d = ws0[u] ^ ws0[v]
            d2 = gf32_mul(d, d)
            d3 = gf32_mul(d2, d)
            ll = gf32_mul(lam0[u], lam0[v])
            wt3 = gf32_mul(ll, d3)
            wt2 = gf32_mul(ll, d2)
            for ri, (i1, j1) in enumerate(PAIRS_45):
                v1 = gf32_mul(wt3, gf32_mul(wp0[u][i1], wp0[v][j1]))
                for ci, (i2, j2) in enumerate(PAIRS_45):
                    M_ref[ri][ci] ^= gf32_mul(v1, gf32_mul(wp0[v][i2], wp0[u][j2]))
                pv = gf32_mul(wt2, gf32_mul(wp0[u][i1], wp0[v][j1]))
                M_ref[ri][45] ^= pv
                M_ref[45][ri] ^= pv
    if M_fast != M_ref:
        fail("Fast GF(32) N46 builder mismatched reference definition")
    dt = fmt_elapsed_ns(time.monotonic_ns() - t0)
    print(f"  PASS: fields, Laurent, 46x46/60x60 bridge (det60={hex(d60)}), switching & reversal ({dt})", flush=True)


# =============================================================================
# Sections 1.1 - 1.3: Engine 1 (Zero-Coalescing 1-Source-Peel + Equal-Scale 2-Peel)
# =============================================================================
def _eval_N46_laurent(n, L, ws_lp, ag, bg, rp):
    lam = []
    for i in range(n):
        p = l_const(1, 0)
        for j in range(n):
            if i != j:
                p = l_mul(p, l_add(ws_lp[i], ws_lp[j]), rel_prec=rp)
        lam.append(l_inv(p, rel_prec=rp))
    maxd = 8 + bg
    if 4 + ag > maxd:
        maxd = 4 + ag
    if 9 > maxd:
        maxd = 9
    wp = [[l_const(1, 0)] for _ in range(n)]
    for u in range(n):
        for _ in range(maxd):
            wp[u].append(l_mul(wp[u][-1], ws_lp[u], rel_prec=rp))
    M = [[None] * 46 for _ in range(46)]
    for u in range(n):
        for v in range(n):
            if L[u][v] == 0:
                continue
            dd = l_add(ws_lp[u], ws_lp[v])
            d2 = l_mul(dd, dd, rel_prec=rp)
            d3 = l_mul(d2, dd, rel_prec=rp)
            ll = l_mul(lam[u], lam[v], rel_prec=rp)
            wt3 = l_mul(ll, d3, rel_prec=rp)
            wt2 = l_mul(ll, d2, rel_prec=rp)
            for ri, (i1, j1) in enumerate(PAIRS_45):
                v1 = l_mul(wt3, l_mul(wp[u][i1], wp[v][j1], rel_prec=rp), rel_prec=rp)
                for ci, (i2, j2) in enumerate(PAIRS_45):
                    M[ri][ci] = l_add(M[ri][ci], l_mul(v1, l_mul(wp[v][i2], wp[u][j2], rel_prec=rp), rel_prec=rp))
                pv = l_mul(wt2, l_mul(wp[u][i1 + bg], wp[v][j1 + ag], rel_prec=rp), rel_prec=rp)
                M[ri][45] = l_add(M[ri][45], pv)
                M[45][ri] = l_add(M[45][ri], pv)
    return l_det(M, rel_prec=rp)


def is_H9_win_14(c0, c1, c2, c3):
    return (
        c0 <= 5 and c1 <= 5 and c2 <= 5 and c3 <= 5 and
        c0 + c1 <= 10 and c0 + c2 <= 10 and c0 + c3 <= 10 and
        c1 + c2 <= 10 and c1 + c3 <= 10 and c2 + c3 <= 10
    )


def verify_section_1_engine_H9():
    t0 = time.monotonic_ns()
    print("[Section 1.1-1.3] Engine 1 (1-Source-Peel + Equal-Scale 2-Peel + H_9 Hermite-Lagrange)...", flush=True)
    rng = random.Random(179511)

    # 1.1: Exact 1-Source-Peel limit on 2 seeded 17-tournaments
    s1_leads = []
    for trial in range(2):
        L17 = switch_to_source_mat(random_tournament_mat(rng, 17), 0)
        ar = 17 + 19 * trial
        xB = sample_range_int(rng, 100, 60000, 16)
        ws_lp = [l_const(ar, -1)] + [l_const(x, 0) for x in xB]
        d_lim = _eval_N46_laurent(17, L17, ws_lp, 9, 4, rp=8)
        LB = [[L17[1 + i][1 + j] for j in range(16)] for i in range(16)]
        d16 = gf16_det(build_N46_gf16(16, LB, xB, 9, 4))
        pred = gf16_mul(gf16_pow(ar, -92), d16)
        if d_lim is None or d_lim[0] != 92 or d_lim[1][0] != pred or pred == 0:
            fail(f"Prop. 5.10 Step 1A (source-peel) mismatch on trial {trial}: got {d_lim}, expected s^92 * {hex(pred)}")
        s1_leads.append(hex(pred))

    # 1.2: Exact Equal-Scale 2-Peel limit on 2 trials (L01=0 and L01=1)
    s2_leads = []
    for target_L01 in (0, 1):
        while True:
            L16 = random_tournament_mat(rng, 16)
            L16[0][1] = target_L01
            L16[1][0] = 1 - target_L01
            cnt = [0, 0, 0, 0]
            for q in range(2, 16):
                cnt[(L16[0][q] << 1) | L16[1][q]] += 1
            sc = sorted(cnt)
            if sc[3] <= 5 and sc[0] + sc[1] >= 4:
                break
        a1 = 17 + 6 * target_L01
        a2 = 43 + 10 * target_L01
        wR = sample_range_int(rng, 100, 60000, 14)
        ws_lp = [l_const(a1, -1), l_const(a2, -1)] + [l_const(x, 0) for x in wR]
        d_lim = _eval_N46_laurent(16, L16, ws_lp, 9, 4, rp=14)
        LR = [[L16[2 + i][2 + j] for j in range(14)] for i in range(14)]
        d14 = gf16_det(build_B3_gf16(14, 6, 3, LR, wR))
        lamR = lagrange_weights_gf16(wR)
        H9 = [[0] * 9 for _ in range(9)]
        for qi in range(14):
            q = 2 + qi
            w = wR[qi]
            pows = [lamR[qi]]
            for _ in range(14):
                pows.append(gf16_mul(pows[-1], w))
            for k in range(2):
                if L16[k][q]:
                    for i in range(9):
                        for j in range(4):
                            H9[i][4 * k + j] ^= pows[i + j]
            for i in range(9):
                if L16[0][q]:
                    H9[i][8] ^= gf16_mul(a1, pows[i + 4])
                if L16[1][q]:
                    H9[i][8] ^= gf16_mul(a2, pows[i + 4])
        dH9 = gf16_det(H9)
        scalar = gf16_mul(gf16_mul(gf16_pow(a1, -74), gf16_pow(a2, -74)), gf16_pow(a1 ^ a2, -10))
        pred = gf16_mul(scalar, gf16_mul(gf16_mul(dH9, dH9), d14))
        if d_lim is None or d_lim[0] != 156 or d_lim[1][0] != pred or pred == 0:
            fail(f"Prop. 5.10 Step 1A (2-peel) mismatch (L01={target_L01}): got {d_lim}, expected t^156 * {hex(pred)}")
        s2_leads.append(hex(pred))

    # 1.3: All 47 4-part partitions of 14 (8 win / 39 fail) + S_4 invariance + exact eps^{-12} Hermite-Lagrange
    wR14 = sample_range_int(rng, 100, 60000, 14)
    lamR14 = lagrange_weights_gf16(wR14)
    a1_h, a2_h = 17, 43

    def det_H9_codes(codes):
        H9 = [[0] * 9 for _ in range(9)]
        for qi in range(14):
            code = codes[qi]
            w = wR14[qi]
            pows = [lamR14[qi]]
            for _ in range(14):
                pows.append(gf16_mul(pows[-1], w))
            for k in range(2):
                if (code >> k) & 1:
                    for i in range(9):
                        for j in range(4):
                            H9[i][4 * k + j] ^= pows[i + j]
            for i in range(9):
                if code & 1:
                    H9[i][8] ^= gf16_mul(a1_h, pows[i + 4])
                if (code >> 1) & 1:
                    H9[i][8] ^= gf16_mul(a2_h, pows[i + 4])
        return gf16_det(H9)

    parts_47 = []
    for a in range(15):
        for b in range(a, 15 - a):
            for c in range(b, 15 - a - b):
                d = 14 - a - b - c
                if d >= c:
                    parts_47.append((a, b, c, d))
    if len(parts_47) != 47:
        fail(f"Expected 47 4-part partitions of 14, got {len(parts_47)}")
    wins9 = []
    for p in parts_47:
        codes = [0] * p[0] + [1] * p[1] + [2] * p[2] + [3] * p[3]
        nz = det_H9_codes(codes) != 0
        pred = is_H9_win_14(p[0], p[1], p[2], p[3])
        if nz != pred:
            fail(f"H_9 partition mismatch on {p}: det!=0 is {nz}, pred is {pred}")
        if nz:
            wins9.append(p)
    if len(wins9) != 8:
        fail(f"Expected 8 winning partitions for H_9, got {len(wins9)}")

    # S_4-invariance across all distinct permutations of all 8 winning partitions
    perms4 = []
    for i0 in range(4):
        for i1 in range(4):
            if i1 == i0:
                continue
            for i2 in range(4):
                if i2 == i0 or i2 == i1:
                    continue
                i3 = 6 - i0 - i1 - i2
                perms4.append((i0, i1, i2, i3))
    for p in wins9:
        seen_p = set()
        for prm in perms4:
            qp = (p[prm[0]], p[prm[1]], p[prm[2]], p[prm[3]])
            if qp in seen_p:
                continue
            seen_p.add(qp)
            codes = [0] * qp[0] + [1] * qp[1] + [2] * qp[2] + [3] * qp[3]
            if det_H9_codes(codes) == 0:
                fail(f"H_9 S_4-invariance failed on {qp}")

    # Exact eps^{-12} 4-rainbow-triple + distinct-U_2 Hermite-Lagrange verification on all 8/8 winning partitions
    zs = [101, 211, 307, 401]
    wu = [503, 607]
    ys = sample_range_int(rng, 1000, 60000, 12)
    V = 1
    for i in range(4):
        for j in range(i + 1, 4):
            V = gf16_mul(V, zs[i] ^ zs[j])
    V2_inv = gf16_inv(gf16_mul(V, V))
    hl_leads = []
    for part in wins9:
        rem = list(part)
        # Pick u1 from largest atom (3), u2 from second largest atom (2) -> distinct atoms & max(rem) <= 4!
        u_atoms = [3, 2]
        rem[3] -= 1
        rem[2] -= 1
        if max(rem) > 4 or min(rem) < 0:
            fail(f"Invalid U_2 removal for {part}: rem={rem}")
        clusters = []
        for _ in range(4):
            top3 = sorted(range(4), key=lambda a: (-rem[a], a))[:3]
            for a in top3:
                rem[a] -= 1
                if rem[a] < 0:
                    fail(f"Greedy rainbow packing failed for {part}")
            clusters.append(top3)
        if sum(rem) != 0:
            fail(f"Leftover vertices after rainbow packing for {part}")
        ws_lp = []
        atom_of = []
        for k in range(4):
            for j in range(3):
                ws_lp.append((0, [zs[k], ys[3 * k + j]], None))
                atom_of.append(clusters[k][j])
        for j in range(2):
            ws_lp.append(l_const(wu[j], 0))
            atom_of.append(u_atoms[j])
        if tuple(atom_of.count(a) for a in range(4)) != part:
            fail(f"Atom counts mismatch for {part}")
        rp = 16
        lam = []
        for i in range(14):
            pr = l_const(1, 0)
            for j in range(14):
                if i != j:
                    pr = l_mul(pr, l_add(ws_lp[i], ws_lp[j]), rel_prec=rp)
            lam.append(l_inv(pr, rel_prec=rp))
        H9_lp = [[None] * 9 for _ in range(9)]
        for qi in range(14):
            code = atom_of[qi]
            pw = [lam[qi]]
            for _ in range(13):
                pw.append(l_mul(pw[-1], ws_lp[qi], rel_prec=rp))
            for k in range(2):
                if (code >> k) & 1:
                    for i in range(9):
                        for m in range(4):
                            H9_lp[i][4 * k + m] = l_add(H9_lp[i][4 * k + m], pw[i + m])
            for i in range(9):
                if code & 1:
                    H9_lp[i][8] = l_add(H9_lp[i][8], l_mul(l_const(a1_h, 0), pw[i + 4], rel_prec=rp))
                if (code >> 1) & 1:
                    H9_lp[i][8] = l_add(H9_lp[i][8], l_mul(l_const(a2_h, 0), pw[i + 4], rel_prec=rp))
        dH = l_det(H9_lp, rel_prec=rp)
        prod_qC = 1
        for k in range(4):
            Dk = 1
            for l in range(4):
                if l != k:
                    Dk = gf16_mul(Dk, zs[k] ^ zs[l])
            Ek = gf16_mul(zs[k] ^ wu[0], zs[k] ^ wu[1])
            qk = gf16_inv(gf16_mul(Dk, Ek))
            yk = ys[3 * k: 3 * k + 3]
            lam_y = [
                gf16_inv(gf16_mul(yk[0] ^ yk[1], yk[0] ^ yk[2])),
                gf16_inv(gf16_mul(yk[1] ^ yk[0], yk[1] ^ yk[2])),
                gf16_inv(gf16_mul(yk[2] ^ yk[0], yk[2] ^ yk[1])),
            ]
            c00 = c01 = c10 = c11 = 0
            for j in range(3):
                if clusters[k][j] & 1:
                    c00 ^= lam_y[j]
                    c10 ^= gf16_mul(lam_y[j], yk[j])
                if (clusters[k][j] >> 1) & 1:
                    c01 ^= lam_y[j]
                    c11 ^= gf16_mul(lam_y[j], yk[j])
            detC = gf16_mul(c00, c11) ^ gf16_mul(c01, c10)
            prod_qC = gf16_mul(prod_qC, gf16_mul(gf16_mul(qk, qk), detC))
        diff_u = u_atoms[0] ^ u_atoms[1]
        u_num = (a1_h if (diff_u & 1) else 0) ^ (a2_h if ((diff_u >> 1) & 1) else 0)
        pred_hl = gf16_mul(gf16_mul(u_num, gf16_inv(wu[0] ^ wu[1])), gf16_mul(V2_inv, prod_qC))
        if dH is None or dH[0] != -12 or dH[1][0] != pred_hl or pred_hl == 0:
            fail(f"Prop. 5.10 Step 1A (H_9) Hermite-Lagrange mismatch on {part}: got {dH}, expected eps^-12 * {hex(pred_hl)}")
        hl_leads.append(hex(pred_hl))

    dt = fmt_elapsed_ns(time.monotonic_ns() - t0)
    print(f"  PASS: Step 1A-s ({s1_leads}), Step 1A-t ({s2_leads}), Step 1A-H9 (47 parts: 8 win / 39 fail, 8/8 eps^-12={hl_leads[0]}) ({dt})", flush=True)


# =============================================================================
# Sections 1.4 - 1.6: Engine 2 (Zero-Corner 3-Target (1, 1, 1) + 1-Peel)
# =============================================================================
def check_4A_airtight(rows_17, r1, a1, r2, a2, r3, a3, allowed_p_mask=ALL17):
    """Exact 100%-sound Seidel-invariant sufficiency check for Engine 2 (Prop. 5.10, Step 1B)."""
    d1 = rows_17[r1] ^ rows_17[a1]
    d2 = rows_17[r2] ^ rows_17[a2]
    d3 = rows_17[r3] ^ rows_17[a3]
    if (
        ((d1 >> r2) & 1) != ((d1 >> a2) & 1) or
        ((d1 >> r3) & 1) != ((d1 >> a3) & 1) or
        ((d2 >> r3) & 1) != ((d2 >> a3) & 1)
    ):
        return False
    w11 = ALL17 ^ (1 << r1) ^ (1 << a1) ^ (1 << r2) ^ (1 << a2) ^ (1 << r3) ^ (1 << a3)
    t1 = d1 & w11
    k1 = t1.bit_count()
    if k1 != 5 and k1 != 6:
        return False
    t2 = d2 & w11
    k2 = t2.bit_count()
    if k2 != 5 and k2 != 6:
        return False
    t3 = d3 & w11
    k3 = t3.bit_count()
    if k3 != 5 and k3 != 6:
        return False
    A = (
        t1 if k1 == 5 else (w11 ^ t1),
        t2 if k2 == 5 else (w11 ^ t2),
        t3 if k3 == 5 else (w11 ^ t3),
    )
    ds = (d1, d2, d3)
    r_idx = (r1, r2, r3)
    rs = (rows_17[r1], rows_17[r2], rows_17[r3])
    x = w11 & allowed_p_mask
    while x:
        pb = x & -x
        p_bit_idx = pb.bit_length() - 1
        x ^= pb
        R = w11 ^ pb
        rp = rows_17[p_bit_idx]
        for k3_i, k1_i, k2_i in ((0, 1, 2), (1, 0, 2), (2, 0, 1)):
            if A[k3_i] & pb:
                continue
            dk3 = ds[k3_i]
            bp = (dk3 >> p_bit_idx) & 1
            br1 = (dk3 >> r_idx[k1_i]) & 1
            br2 = (dk3 >> r_idx[k2_i]) & 1
            if bp == br1 and bp == br2:
                continue
            rem1 = R & ~A[k1_i]
            B1 = (rs[k1_i] ^ rp) & rem1
            C1 = rem1 ^ B1
            if not B1 or not C1:
                continue
            rem2 = R & ~A[k2_i]
            B2 = (rs[k2_i] ^ rp) & rem2
            C2 = rem2 ^ B2
            if not B2 or not C2:
                continue
            if rem1 == rem2 and (B1 == B2 or B1 == C2):
                continue
            s1_v = B1 if B1.bit_count() == 1 else (C1 if C1.bit_count() == 1 else 0)
            s2_v = B2 if B2.bit_count() == 1 else (C2 if C2.bit_count() == 1 else 0)
            if s1_v and s1_v == s2_v:
                continue
            return True
    return False


def has_4A_airtight_17(rows):
    for r1 in range(17):
        for a1 in range(r1 + 1, 17):
            d1 = rows[r1] ^ rows[a1]
            m1 = (1 << r1) | (1 << a1)
            rem1 = ALL17 ^ m1
            s1 = (d1 & rem1).bit_count()
            if s1 < 5 or s1 > 10:
                continue
            cand2 = []
            for bm in (rem1 & ~d1, rem1 & d1):
                vs = [v for v in range(r1 + 1, 17) if (bm >> v) & 1]
                nv = len(vs)
                for i in range(nv):
                    r2 = vs[i]
                    for j in range(i + 1, nv):
                        cand2.append((r2, vs[j]))
            for r2, a2 in cand2:
                d2 = rows[r2] ^ rows[a2]
                m12 = m1 | (1 << r2) | (1 << a2)
                rem12 = ALL17 ^ m12
                s2 = (d2 & rem12).bit_count()
                if s2 < 5 or s2 > 8:
                    continue
                s1_12 = (d1 & rem12).bit_count()
                if s1_12 < 5 or s1_12 > 8:
                    continue
                for bit1 in (0, 1):
                    bm1 = (rem12 & d1) if bit1 else (rem12 & ~d1)
                    for bit2 in (0, 1):
                        bm = (bm1 & d2) if bit2 else (bm1 & ~d2)
                        if bm.bit_count() < 2:
                            continue
                        vs = [v for v in range(r2 + 1, 17) if (bm >> v) & 1]
                        nv = len(vs)
                        for i in range(nv):
                            r3 = vs[i]
                            for j in range(i + 1, nv):
                                if check_4A_airtight(rows, r1, a1, r2, a2, r3, vs[j]):
                                    return True
    return False


def det_M111_gf16(L, ws14, alp):
    """Exact 46x46 M^{(1, 1, 1)}_{17, L} determinant over GF(2^16) (pairs (10,14), (11,15), (12,16))."""
    lam = lagrange_weights_gf16(ws14)
    wp = [[1] * 11 for _ in range(14)]
    for u in range(14):
        for k in range(1, 11):
            wp[u][k] = gf16_mul(wp[u][k - 1], ws14[u])
    pairs = [(i, j) for i in range(6) for j in range(5)]
    M = [[0] * 46 for _ in range(46)]
    for u in range(14):
        for v in range(14):
            if L[u][v] == 0:
                continue
            d = ws14[u] ^ ws14[v]
            d3 = gf16_mul(gf16_mul(d, d), d)
            wt = gf16_mul(gf16_mul(lam[u], lam[v]), d3)
            for ri, (i1, j1) in enumerate(pairs):
                v1 = gf16_mul(wt, gf16_mul(wp[u][i1], wp[v][j1]))
                for ci, (i2, j2) in enumerate(pairs):
                    M[ri][ci] ^= gf16_mul(v1, gf16_mul(wp[v][i2], wp[u][j2]))
    for k in range(3):
        rk = 10 + k
        ak = 14 + k
        p_other = 1
        for l in range(3):
            if l != k:
                p_other = gf16_mul(p_other, ws14[rk] ^ ws14[10 + l])
        ck = gf16_mul(lam[rk], gf16_inv(gf16_mul(alp[k], p_other)))
        for u in range(14):
            if u == rk or L[u][ak] == L[u][rk]:
                continue
            d = ws14[u] ^ ws14[rk]
            d2 = gf16_mul(d, d)
            d3 = gf16_mul(d2, d)
            wt3 = gf16_mul(lam[u], d3)
            wt2 = gf16_mul(ck, gf16_mul(lam[u], d2))
            for ri, (i1, j1) in enumerate(pairs):
                b3 = gf16_mul(wt3, wp[rk][j1])
                for m in range(5):
                    val = gf16_mul(b3, wp[u][i1 + m])
                    M[ri][30 + 5 * k + m] ^= val
                    M[30 + 5 * k + m][ri] ^= val
                vm = gf16_mul(wt2, gf16_mul(wp[u][i1], wp[rk][j1]))
                M[ri][45] ^= vm
                M[45][ri] ^= vm
    return gf16_det(M)


def verify_section_1_engine_4A():
    t0 = time.monotonic_ns()
    print("[Section 1.4-1.6] Engine 2 (Zero-Corner 3-Target (1,1,1) + 1-Peel & H_18 criterion)...", flush=True)
    rng = random.Random(179546)

    # Build a zero-corner 17-tournament with pairs (10,14), (11,15), (12,16) and valid sizes
    L1 = random_tournament_mat(rng, 17)
    pairs_zc = ((10, 14), (11, 15), (12, 16))
    for i1 in range(3):
        r1, a1 = pairs_zc[i1]
        for i2 in range(i1 + 1, 3):
            r2, a2 = pairs_zc[i2]
            val = L1[r1][r2] ^ L1[a1][r2] ^ L1[r1][a2]
            L1[a1][a2] = val
            L1[a2][a1] = 1 - val
    for k, (sz, pin) in enumerate(((5, 0), (5, 1), (6, 1))):
        rk, ak = pairs_zc[k]
        chosen = set(sample_range_int(rng, 0, 10, sz - pin))
        for u in range(10):
            b = 1 if u in chosen else 0
            L1[u][ak] = L1[u][rk] ^ b
            L1[ak][u] = 1 - L1[u][ak]
        L1[13][ak] = L1[13][rk] ^ pin
        L1[ak][13] = 1 - L1[13][ak]

    # 1.4: Exact eps^{-32} coalescing limit on 2 parameter triples
    s4_leads = []
    ws14 = sample_range_int(rng, 100, 60000, 14)
    lam14 = lagrange_weights_gf16(ws14)
    prod_lam = gf16_mul(lam14[10], gf16_mul(lam14[11], lam14[12]))
    for alp in ((17, 43, 89), (23, 59, 103)):
        rp = 6
        w = [l_const(x, 0) for x in ws14] + [(0, [ws14[10 + k], alp[k]], None) for k in range(3)]
        lam = []
        for p in range(17):
            pr = l_const(1, 0)
            for q in range(17):
                if p != q:
                    pr = l_mul(pr, l_add(w[p], w[q]), rel_prec=rp)
            lam.append(l_inv(pr, rel_prec=rp))
        pw = [[l_const(1, 0)] for _ in range(17)]
        for p in range(17):
            for _ in range(9):
                pw[p].append(l_mul(pw[p][-1], w[p], rel_prec=rp))
        eps = l_const(1, 1)
        BX = []
        for i in range(6):
            BX.append([
                l_mul(
                    l_mul(l_add(w[p], w[14]), l_add(w[p], w[15]), rel_prec=rp),
                    l_mul(l_add(w[p], w[16]), pw[p][i], rel_prec=rp),
                    rel_prec=rp,
                )
                for p in range(17)
            ])
        for k in range(3):
            o1, o2 = [14 + l for l in range(3) if l != k]
            BX.append([l_mul(eps, l_mul(l_add(w[p], w[o1]), l_add(w[p], w[o2]), rel_prec=rp), rel_prec=rp) for p in range(17)])
        K3 = [[None] * 17 for _ in range(17)]
        K2 = [[None] * 17 for _ in range(17)]
        for p in range(17):
            for q in range(17):
                if L1[p][q]:
                    d = l_add(w[p], w[q])
                    d2 = l_mul(d, d, rel_prec=rp)
                    ll = l_mul(lam[p], lam[q], rel_prec=rp)
                    K2[p][q] = l_mul(ll, d2, rel_prec=rp)
                    K3[p][q] = l_mul(K2[p][q], d, rel_prec=rp)
        S = [[[None] * 5 for _ in range(9)] for _ in range(17)]
        for p in range(17):
            for q in range(17):
                k3 = K3[p][q]
                if k3 is None:
                    continue
                for b in range(9):
                    bxq = BX[b][q]
                    if bxq is None:
                        continue
                    base = l_mul(k3, bxq, rel_prec=rp)
                    for j1 in range(5):
                        S[p][b][j1] = l_add(S[p][b][j1], l_mul(base, pw[q][j1], rel_prec=rp))
        G = [[None] * 46 for _ in range(46)]
        for a in range(9):
            for j1 in range(5):
                r = a * 5 + j1
                for b in range(9):
                    for j2 in range(5):
                        c = b * 5 + j2
                        s = None
                        for p in range(17):
                            sp = S[p][b][j1]
                            if sp is not None and BX[a][p] is not None:
                                s = l_add(s, l_mul(l_mul(BX[a][p], pw[p][j2], rel_prec=rp), sp, rel_prec=rp))
                        G[r][c] = s
                s = None
                for p in range(17):
                    if BX[a][p] is None:
                        continue
                    bxp = l_mul(eps, BX[a][p], rel_prec=rp)
                    for q in range(17):
                        if K2[p][q] is not None:
                            s = l_add(s, l_mul(K2[p][q], l_mul(bxp, pw[q][j1], rel_prec=rp), rel_prec=rp))
                G[r][45] = s
                G[45][r] = s
        dG = l_det(G, rel_prec=rp)
        dM = det_M111_gf16(L1, ws14, alp)
        prod_alp = gf16_mul(alp[0], gf16_mul(alp[1], alp[2]))
        pred_G = gf16_mul(gf16_mul(gf16_pow(prod_lam, 10), gf16_pow(prod_alp, -10)), dM)
        if dG is None or dG[0] != 0 or dG[1][0] != pred_G or pred_G == 0:
            fail(f"Prop. 5.10 Step 1B (3-coalesce) mismatch for alp={alp}: got {dG}, expected eps^0 * {hex(pred_G)}")
        s4_leads.append(hex(pred_G))

    # 1.5: Exact two-scale 1-peel decoupling onto Theorem 3.10 (Section 3.6) N = 10, (5, 2) on 2 independent L|_R trials
    L2 = [r[:] for r in L1]
    for i in range(10):
        for j in range(i + 1, 10):
            b = rng.randrange(2)
            L2[i][j] = b
            L2[j][i] = 1 - b
    ws10 = sample_range_int(rng, 100, 60000, 10)
    a_rs = (13, 29, 47)
    a_p = 61
    alp5 = (71, 83, 97)

    def eval_M111_two_scale(L, rp=24):
        w = [l_const(x, 0) for x in ws10] + [l_const(a, -2) for a in a_rs] + [l_const(a_p, -1)]
        lam = []
        for p in range(14):
            pr = l_const(1, 0)
            for q in range(14):
                if p != q:
                    pr = l_mul(pr, l_add(w[p], w[q]), rel_prec=rp)
            lam.append(l_inv(pr, rel_prec=rp))
        pw = [[l_const(1, 0)] for _ in range(14)]
        for p in range(14):
            for _ in range(10):
                pw[p].append(l_mul(pw[p][-1], w[p], rel_prec=rp))
        qy = [l_mul(l_mul(l_add(w[u], w[10]), l_add(w[u], w[11]), rel_prec=rp), l_add(w[u], w[12]), rel_prec=rp) for u in range(14)]
        xp = [l_add(w[u], w[13]) for u in range(14)]
        phi = []
        for k in range(3):
            rk = 10 + k
            denom = pw[rk][2]
            for l in range(3):
                if l != k:
                    denom = l_mul(denom, l_add(w[rk], w[10 + l]), rel_prec=rp)
            inv_d = l_inv(denom, rel_prec=rp)
            vals = []
            for u in range(14):
                num = pw[u][2]
                for l in range(3):
                    if l != k:
                        num = l_mul(num, l_add(w[u], w[10 + l]), rel_prec=rp)
                vals.append(l_mul(num, inv_d, rel_prec=rp))
            phi.append(vals)
        basis = []
        for i in range(5):
            for j in range(2):
                basis.append((
                    [l_mul(xp[u], pw[u][i], rel_prec=rp) for u in range(14)],
                    [l_mul(qy[u], pw[u][j], rel_prec=rp) for u in range(14)],
                ))
        for j in range(2):
            basis.append(([pw[u][5] for u in range(14)], [l_mul(qy[u], pw[u][j], rel_prec=rp) for u in range(14)]))
        for k in range(3):
            for i in range(6):
                basis.append(([pw[u][i] for u in range(14)], phi[k]))
        M = [[None] * 46 for _ in range(46)]
        for p in range(14):
            for q in range(14):
                if L[p][q] == 0:
                    continue
                d = l_add(w[p], w[q])
                d3 = l_mul(l_mul(d, d, rel_prec=rp), d, rel_prec=rp)
                wt = l_mul(l_mul(lam[p], lam[q], rel_prec=rp), d3, rel_prec=rp)
                for ri in range(30):
                    fx1, fy1 = basis[ri]
                    if fx1[p] is None or fy1[q] is None:
                        continue
                    v1 = l_mul(wt, l_mul(fx1[p], fy1[q], rel_prec=rp), rel_prec=rp)
                    for ci in range(30):
                        fx2, fy2 = basis[ci]
                        if fx2[q] is None or fy2[p] is None:
                            continue
                        M[ri][ci] = l_add(M[ri][ci], l_mul(v1, l_mul(fx2[q], fy2[p], rel_prec=rp), rel_prec=rp))
        for k in range(3):
            rk = 10 + k
            ak = 14 + k
            Tk = [u for u in range(14) if u != rk and L[u][ak] != L[u][rk]]
            p_other = l_const(1, 0)
            for l in range(3):
                if l != k:
                    p_other = l_mul(p_other, l_add(w[rk], w[10 + l]), rel_prec=rp)
            ck = l_mul(lam[rk], l_inv(l_mul(l_const(alp5[k], 0), p_other, rel_prec=rp), rel_prec=rp), rel_prec=rp)
            for m in range(5):
                col = 30 + 5 * k + m
                for ri in range(30):
                    fx1, fy1 = basis[ri]
                    if fy1[rk] is None:
                        continue
                    s = None
                    for u in Tk:
                        if fx1[u] is None:
                            continue
                        d = l_add(w[u], w[rk])
                        d3 = l_mul(l_mul(d, d, rel_prec=rp), d, rel_prec=rp)
                        s = l_add(s, l_mul(l_mul(lam[u], d3, rel_prec=rp), l_mul(pw[u][m], l_mul(fx1[u], fy1[rk], rel_prec=rp), rel_prec=rp), rel_prec=rp))
                    M[ri][col] = s
                    M[col][ri] = s
            for ri in range(30):
                fx1, fy1 = basis[ri]
                if fy1[rk] is None:
                    continue
                s = M[ri][45]
                for u in Tk:
                    if fx1[u] is None:
                        continue
                    d = l_add(w[u], w[rk])
                    d2 = l_mul(d, d, rel_prec=rp)
                    s = l_add(s, l_mul(l_mul(ck, lam[u], rel_prec=rp), l_mul(d2, l_mul(fx1[u], fy1[rk], rel_prec=rp), rel_prec=rp), rel_prec=rp))
                M[ri][45] = s
                M[45][ri] = s
        for k in range(3):
            rk = 10 + k
            p_other = l_const(1, 0)
            for l in range(3):
                if l != k:
                    p_other = l_mul(p_other, l_add(w[rk], w[10 + l]), rel_prec=rp)
            ck = l_mul(lam[rk], l_inv(l_mul(l_const(alp5[k], 0), p_other, rel_prec=rp), rel_prec=rp), rel_prec=rp)
            for m in range(5):
                col = 30 + 5 * k + m
                fac = l_mul(ck, l_inv(pw[rk][m + 1], rel_prec=rp), rel_prec=rp)
                for ri in range(46):
                    if M[ri][col] is not None:
                        M[ri][45] = l_add(M[ri][45], l_mul(fac, M[ri][col], rel_prec=rp))
                        M[45][ri] = M[ri][45]
        cols18 = list(range(30, 45)) + [10, 11, 45]
        H18 = [[M[12 + r][c] for c in cols18] for r in range(18)]
        return l_det(M, rel_prec=rp), l_det(H18, rel_prec=rp)

    d10_1 = gf16_det(build_B3_gf16(10, 4, 1, [[L1[i][j] for j in range(10)] for i in range(10)], ws10))
    d10_2 = gf16_det(build_B3_gf16(10, 4, 1, [[L2[i][j] for j in range(10)] for i in range(10)], ws10))
    dM1, dH1 = eval_M111_two_scale(L1)
    dM2, dH2 = eval_M111_two_scale(L2)
    if dM1 is None or dH1 is None or dM2 is None or dH2 is None:
        fail("Prop. 5.10 Step 1B (1-peel) returned zero")
    if dM1[0] != 158 or dH1[0] != 79 or dM2[0] != 158 or dH2[0] != 79:
        fail(f"Prop. 5.10 Step 1B (1-peel) valuation mismatch: {dM1[0]}, {dH1[0]}, {dM2[0]}, {dH2[0]}")
    if dH1[1][0] != dH2[1][0]:
        fail("Prop. 5.10 Step 1B H_18 leading coeff depended on L|_R")
    if dM1[1][0] != gf16_mul(d10_1, gf16_mul(dH1[1][0], dH1[1][0])):
        fail("Prop. 5.10 Step 1B L1 factorization mismatch")
    if dM2[1][0] != gf16_mul(d10_2, gf16_mul(dH2[1][0], dH2[1][0])):
        fail("Prop. 5.10 Step 1B L2 factorization mismatch")

    # Closed-form 18x18 H_18 exact determinant check against dH1[1][0]
    lam10 = lagrange_weights_gf16(ws10)
    wp10 = [[1] * 11 for _ in range(10)]
    for u in range(10):
        for e in range(1, 11):
            wp10[u][e] = gf16_mul(wp10[u][e - 1], ws10[u])
    a123 = gf16_mul(a_rs[0], gf16_mul(a_rs[1], a_rs[2]))
    inv_a123 = gf16_inv(a123)
    inv_ap = gf16_inv(a_p)

    def det_H18_closed_gf16(Lt):
        H = [[0] * 18 for _ in range(18)]
        for k in range(3):
            rk = 10 + k
            ak = 14 + k
            ak3 = gf16_pow(a_rs[k], 3)
            cL = gf16_mul(gf16_mul(inv_a123, inv_ap), ak3)
            for i in range(6):
                for m in range(5):
                    s = 0
                    for u in range(10):
                        if Lt[u][ak] != Lt[u][rk]:
                            s ^= gf16_mul(lam10[u], wp10[u][i + m])
                    if i == 5 and m == 4 and Lt[13][ak] != Lt[13][rk]:
                        s ^= 1
                    H[6 * k + i][5 * k + m] = gf16_mul(cL, s)
            p_oth = 1
            for l in range(3):
                if l != k:
                    p_oth = gf16_mul(p_oth, a_rs[k] ^ a_rs[l])
            cWp = gf16_mul(inv_ap, gf16_inv(gf16_mul(ak3, p_oth)))
            for i in range(6):
                for j in range(2):
                    s = 0
                    for u in range(10):
                        if Lt[u][rk] != Lt[u][13]:
                            s ^= gf16_mul(lam10[u], wp10[u][i + j])
                    H[6 * k + i][15 + j] = gf16_mul(cWp, s)
            ls = [l for l in range(3) if l != k]
            l1, l2 = ls[0], ls[1]
            bp = Lt[13][ak] ^ Lt[13][rk]
            br1 = Lt[10 + l1][ak] ^ Lt[10 + l1][rk]
            br2 = Lt[10 + l2][ak] ^ Lt[10 + l2][rk]
            num = 0
            if bp:
                num ^= gf16_mul(gf16_mul(a_rs[k], a_rs[k]), a_rs[l1] ^ a_rs[l2])
            if br1:
                num ^= gf16_mul(gf16_mul(a_rs[k], a_rs[l2]), a_rs[k] ^ a_rs[l1])
            if br2:
                num ^= gf16_mul(gf16_mul(a_rs[k], a_rs[l1]), a_rs[k] ^ a_rs[l2])
            den = gf16_mul(
                gf16_mul(gf16_pow(a_rs[k], 16), alp5[k]),
                gf16_mul(gf16_mul(a123, a_rs[l1] ^ a_rs[l2]), gf16_mul(p_oth, p_oth)),
            )
            H[6 * k + 5][17] = gf16_mul(num, gf16_inv(den))
        return gf16_det(H)

    if det_H18_closed_gf16(L1) != dH1[1][0]:
        fail("Prop. 5.10 Step 1B closed-form det(H_18) mismatched Laurent dH1")

    # 1.6A: All 8 bit-triples (bp, br0, br1) in mu_tilde at t^{42}
    rp6 = 16
    w6 = [l_const(x, 0) for x in ws10] + [l_const(a, -2) for a in a_rs] + [l_const(a_p, -1)]
    lam6 = []
    for p in range(14):
        pr = l_const(1, 0)
        for q in range(14):
            if p != q:
                pr = l_mul(pr, l_add(w6[p], w6[q]), rel_prec=rp6)
        lam6.append(l_inv(pr, rel_prec=rp6))
    pw6 = [[l_const(1, 0)] for _ in range(14)]
    for p in range(14):
        for _ in range(10):
            pw6[p].append(l_mul(pw6[p][-1], w6[p], rel_prec=rp6))
    p_other6 = l_mul(l_add(w6[12], w6[10]), l_add(w6[12], w6[11]), rel_prec=rp6)
    ck6 = l_mul(lam6[12], l_inv(l_mul(l_const(alp5[2], 0), p_other6, rel_prec=rp6), rel_prec=rp6), rel_prec=rp6)
    inv_wr5_6 = l_inv(pw6[12][5], rel_prec=rp6)

    def mu_term(u):
        d = l_add(w6[u], w6[12])
        d2 = l_mul(d, d, rel_prec=rp6)
        return l_mul(l_mul(ck6, lam6[u], rel_prec=rp6), l_mul(d2, l_mul(pw6[u][10], inv_wr5_6, rel_prec=rp6), rel_prec=rp6), rel_prec=rp6)

    tp6, tr0_6, tr1_6 = mu_term(13), mu_term(10), mu_term(11)
    for bp in (0, 1):
        for br0 in (0, 1):
            for br1 in (0, 1):
                s = None
                if bp:
                    s = l_add(s, tp6)
                if br0:
                    s = l_add(s, tr0_6)
                if br1:
                    s = l_add(s, tr1_6)
                is_42 = s is not None and s[0] != "ZERO_O" and s[0] == 42
                expect_42 = not (bp == br0 and bp == br1)
                if is_42 != expect_42:
                    fail(f"Prop. 5.10 Step 1B mu_tilde t^42 mismatch for ({bp},{br0},{br1}): got {s}")

    # 1.6B: 500 borderline GF(2^16) trials of the 2x2 W_p criterion (0 FP, 0 FN)
    ALL10 = (1 << 10) - 1
    wins_wp = 0
    for t in range(500):
        _, m3 = divmod(t, 3)
        q3, _ = divmod(t, 3)
        _, m3b = divmod(q3, 3)
        _, m5 = divmod(t, 5)
        _, m7 = divmod(t, 7)
        sz1 = 4 if m3 == 0 else 5
        sz2 = 4 if m3b == 0 else 5
        A1 = 0
        for i in sample_range_int(rng, 0, 10, sz1):
            A1 |= (1 << i)
        if m5 == 0:
            A2 = A1
        else:
            A2 = 0
            for i in sample_range_int(rng, 0, 10, sz2):
                A2 |= (1 << i)
        r1 = rng.randrange(1 << 10)
        r2 = r1 if m7 == 0 else rng.randrange(1 << 10)
        rem1 = ALL10 ^ A1
        rem2 = ALL10 ^ A2
        B1 = r1 & rem1
        C1 = (~r1) & rem1
        B2 = r2 & rem2
        C2 = (~r2) & rem2
        s1_v = B1 if B1.bit_count() == 1 else (C1 if C1.bit_count() == 1 else 0)
        s2_v = B2 if B2.bit_count() == 1 else (C2 if C2.bit_count() == 1 else 0)
        pred = (
            B1 != 0 and C1 != 0 and B2 != 0 and C2 != 0 and
            not (A1 == A2 and (B1 == B2 or B1 == C2)) and
            not (s1_v and s1_v == s2_v)
        )
        rows_v = []
        for rk_m, Ak_m in ((r1, A1), (r2, A2)):
            roots = [ws10[i] for i in range(10) if (Ak_m >> i) & 1]
            wp0 = 0
            wp1 = 0
            for i in range(10):
                if ((rk_m >> i) & 1) and not ((Ak_m >> i) & 1):
                    wu = ws10[i]
                    ev = 1
                    for rt in roots:
                        ev = gf16_mul(ev, wu ^ rt)
                    term = gf16_mul(lam10[i], ev)
                    wp0 ^= term
                    wp1 ^= gf16_mul(term, wu)
            rows_v.append((wp0, wp1))
        det2 = gf16_mul(rows_v[0][0], rows_v[1][1]) ^ gf16_mul(rows_v[0][1], rows_v[1][0])
        if pred != (det2 != 0):
            fail(f"Prop. 5.10 Step 1B 2x2 W_p mismatch on trial {t}: pred={pred}, det2={det2}")
        if pred:
            wins_wp += 1

    # 1.6C: 100 adversarial single-p (p=13) checks against closed-form det(H_18) (0 FP, 0 FN) + Seidel invariance
    for trial in range(100):
        Lt = random_tournament_mat(rng, 17)
        for k in range(3):
            rk, ak = pairs_zc[k]
            sz = 5 + rng.randrange(2)
            chosen = set(sample_range_int(rng, 0, 11, sz))
            w11_idx = list(range(10)) + [13]
            for idx_u, u in enumerate(w11_idx):
                b = 1 if idx_u in chosen else 0
                Lt[u][ak] = Lt[u][rk] ^ b
                Lt[ak][u] = 1 - Lt[u][ak]
        if trial < 40:
            for u in range(10):
                diff = Lt[u][14] ^ Lt[u][10]
                Lt[10][u] = Lt[13][u]
                Lt[u][10] = 1 - Lt[10][u]
                Lt[u][14] = Lt[u][10] ^ diff
                Lt[14][u] = 1 - Lt[u][14]
        for i1 in range(3):
            r1, a1 = pairs_zc[i1]
            for i2 in range(i1 + 1, 3):
                r2, a2 = pairs_zc[i2]
                val = Lt[r1][r2] ^ Lt[a1][r2] ^ Lt[r1][a2]
                Lt[a1][a2] = val
                Lt[a2][a1] = 1 - val
        rows_t = mat_to_rows(Lt)
        pred_p13 = check_4A_airtight(rows_t, 10, 14, 11, 15, 12, 16, allowed_p_mask=(1 << 13))
        nz_H18 = det_H18_closed_gf16(Lt) != 0
        if pred_p13 != nz_H18:
            fail(f"Prop. 5.10 Step 1B single-p H_18 mismatch on adversarial trial {trial}: pred={pred_p13}, nz={nz_H18}")
        sw_set = [v for v in range(17) if rng.randrange(2)]
        rows_sw = mat_to_rows(seidel_switch_mat(Lt, sw_set))
        if check_4A_airtight(rows_sw, 10, 14, 11, 15, 12, 16, allowed_p_mask=(1 << 13)) != pred_p13:
            fail(f"Prop. 5.10 Step 1B check_4A_airtight failed Seidel invariance on trial {trial}")

    # 1.6D: 10 end-to-end checks that check_4A_airtight => det M^{(1,1,1)}_{17, L} != 0 over GF(2^16)
    e2e_ok = 0
    while e2e_ok < 10:
        Lt = random_tournament_mat(rng, 17)
        for i1 in range(3):
            r1, a1 = pairs_zc[i1]
            for i2 in range(i1 + 1, 3):
                r2, a2 = pairs_zc[i2]
                val = Lt[r1][r2] ^ Lt[a1][r2] ^ Lt[r1][a2]
                Lt[a1][a2] = val
                Lt[a2][a1] = 1 - val
        for k in range(3):
            rk, ak = pairs_zc[k]
            sz = 5 + rng.randrange(2)
            chosen = set(sample_range_int(rng, 0, 11, sz))
            w11_idx = list(range(10)) + [13]
            for idx_u, u in enumerate(w11_idx):
                b = 1 if idx_u in chosen else 0
                Lt[u][ak] = Lt[u][rk] ^ b
                Lt[ak][u] = 1 - Lt[u][ak]
        if check_4A_airtight(mat_to_rows(Lt), 10, 14, 11, 15, 12, 16):
            if det_M111_gf16(Lt, ws14, alp5) == 0:
                fail("End-to-end check_4A_airtight winner gave det M^{(1,1,1)} == 0")
            e2e_ok += 1

    dt = fmt_elapsed_ns(time.monotonic_ns() - t0)
    print(f"  PASS: Step 1B-coal ({s4_leads}), Step 1B-peel (t^158, dH18=t^79*{hex(dH1[1][0])} exact), Step 1B-crit (8/8 mu_t, 500/500 W_p [{wins_wp} wins], 100/100 adv+Seidel, 10/10 e2e) ({dt})", flush=True)


# =============================================================================
# Section 2: Exhaustive Zero-SAT Classification & Direct 46x46 GF(32) Certification
# =============================================================================
PARTS_10 = (
    (2, 3, 3, 6),
    (2, 2, 4, 6),
    (1, 3, 4, 6),
    (0, 4, 4, 6),
    (2, 2, 3, 7),
    (1, 3, 3, 7),
    (1, 2, 4, 7),
    (0, 3, 4, 7),
    (1, 2, 5, 6),
    (0, 3, 5, 6),
)
RANK_OF = {p: i for i, p in enumerate(PARTS_10)}

EXPECTED_C1_VALID1 = 760
EXPECTED_C1_H9 = 500
EXPECTED_C1_BOTH = 20

EXPECTED_C2_STATS = (
    (237734, 6442, 1040),
    (166722, 3720, 816),
    (187791, 4745, 903),
    (227221, 14254, 2907),
    (103, 0, 0),
    (806, 8, 0),
    (11548, 164, 41),
    (1875, 64, 0),
    (62, 0, 0),
    (152, 18, 0),
)
EXPECTED_TOTAL_C2_NODES = 834014
EXPECTED_TOTAL_BOTH = 5727


def sort4(a, b, c, d):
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
    return (a, b, c, d)


def is_H9_free_17(rows):
    for r in range(17):
        rr = rows[r]
        for p1 in range(r + 1, 17):
            d1 = rr ^ rows[p1]
            for p2 in range(p1 + 1, 17):
                d2 = rr ^ rows[p2]
                mask = ALL17 ^ (1 << r) ^ (1 << p1) ^ (1 << p2)
                m1 = d1 & mask
                m2 = d2 & mask
                c3 = (m1 & m2).bit_count()
                c1 = m1.bit_count() - c3
                c2 = m2.bit_count() - c3
                c0 = 14 - c1 - c2 - c3
                if is_H9_win_14(c0, c1, c2, c3):
                    return False
    return True


def make_forb_lut(part_idx):
    lut = bytearray(4096)
    for c0 in range(15):
        for c1 in range(15 - c0):
            for c2 in range(15 - c0 - c1):
                c3 = 14 - c0 - c1 - c2
                forb = is_H9_win_14(c0, c1, c2, c3)
                if not forb and part_idx > 0:
                    if RANK_OF.get(sort4(c0, c1, c2, c3), 999) < part_idx:
                        forb = True
                if forb:
                    lut[(c0 << 8) | (c1 << 4) | c2] = 1
    return bytes(lut)


def make_bad12_lut(forb_lut):
    lut12 = [0] * 4096
    for c0 in range(13):
        for c1 in range(13 - c0):
            for c2 in range(13 - c0 - c1):
                c3 = 12 - c0 - c1 - c2
                base = [c0, c1, c2, c3]
                mask = 0
                for cb in range(4):
                    base[cb] += 1
                    for cc in range(4):
                        base[cc] += 1
                        if forb_lut[(base[0] << 8) | (base[1] << 4) | base[2]]:
                            mask |= (1 << ((cb << 2) | cc))
                        base[cc] -= 1
                    base[cb] -= 1
                lut12[(c0 << 8) | (c1 << 4) | c2] = mask
    return lut12


def make_bad13_lut(forb_lut):
    lut13 = [0] * 4096
    for c0 in range(14):
        for c1 in range(14 - c0):
            for c2 in range(14 - c0 - c1):
                c3 = 13 - c0 - c1 - c2
                base = [c0, c1, c2, c3]
                mask = 0
                for cb in range(4):
                    base[cb] += 1
                    if forb_lut[(base[0] << 8) | (base[1] << 4) | base[2]]:
                        mask |= (1 << cb)
                    base[cb] -= 1
                lut13[(c0 << 8) | (c1 << 4) | c2] = mask
    return lut13


def setup_part(part_idx):
    part = PARTS_10[part_idx]
    forb_lut = make_forb_lut(part_idx)
    bad12_lut = make_bad12_lut(forb_lut)
    bad13_lut = make_bad13_lut(forb_lut)
    code_of = []
    atoms = []
    cur = 0
    for code, sz in enumerate(part):
        atoms.append(list(range(cur, cur + sz)))
        code_of.extend([code] * sz)
        cur += sz
    A_mask = [0, 0, 0, 0]
    for u, c in enumerate(code_of):
        A_mask[c] |= (1 << u)
    rS_U = (ALL14, A_mask[0] | A_mask[2], A_mask[0] | A_mask[1])
    # Reversal + U-switch normalization: restrict S_0 internal tournament to t in {0, 1, 2, 3} (16 -> 15)
    S_mat = []
    for t in range(4):
        e01 = t & 1
        e02 = (t >> 1) & 1
        S_mat.append(((0, e01, e02), (1 - e01, 0, 0), (1 - e02, 1, 0)))
    rS_17 = tuple(
        tuple(
            rS_U[s] | sum((1 << (14 + s2)) for s2 in range(3) if S_mat[t][s][s2])
            for s in range(3)
        )
        for t in range(4)
    )
    atom_pos = {}
    for code, vs in enumerate(atoms):
        for idx, v in enumerate(vs):
            atom_pos[v] = (code, idx, len(vs))

    doms = []
    for u in range(14):
        code, idx, sz = atom_pos[u]
        f1 = (1 << (u + 1)) if (idx + 1 < sz) else 0
        f0 = (1 << u) | ((1 << (u - 1)) if idx > 0 else 0)
        free_bits = [v for v in range(14) if not (((f1 | f0) >> v) & 1)]
        umask = ALL14 ^ (1 << u)
        swaps = ((1, 2, 0), (0, 2, 1), (0, 1, 2))
        d_ab = [(rS_U[a] ^ rS_U[b_]) & umask for a, b_, c in swaps]
        rSa = [rS_U[a] & umask for a, b_, c in swaps]
        surv_1 = []
        for a, b_, c in swaps:
            lu_c = 1 - ((rS_U[c] >> u) & 1)
            ct = [((S_mat[t][a][c] ^ lu_c) << 1) | (S_mat[t][a][c] ^ S_mat[t][b_][c]) for t in range(4)]
            surv_1.append([sum((1 << t) for t in range(4) if not ((bi >> ct[t]) & 1)) for bi in range(16)])
        u_to_S0 = sum((1 << (14 + s)) for s in range(3) if not ((rS_U[s] >> u) & 1))
        u_dom = []
        pcs = [x.bit_count() for x in d_ab]
        for comb in range(1 << len(free_bits)):
            m = f1
            x = comb
            while x:
                lsb = x & -x
                m |= (1 << free_bits[lsb.bit_length() - 1])
                x ^= lsb
            ok4 = 0x0F
            for si in range(3):
                m2 = (rSa[si] ^ m) & umask
                c3 = (d_ab[si] & m2).bit_count()
                c1 = pcs[si] - c3
                c2 = m2.bit_count() - c3
                c0 = 13 - c1 - c2 - c3
                ok4 &= surv_1[si][bad13_lut[(c0 << 8) | (c1 << 4) | c2]]
                if not ok4:
                    break
            if ok4:
                u_dom.append((m | u_to_S0, ok4))
        doms.append(u_dom)

    pair_info = [[None] * 14 for _ in range(14)]
    for u in range(14):
        for v in range(u + 1, 14):
            umask = ALL14 ^ (1 << u) ^ (1 << v)
            tri = []
            for a, b_, c in ((0, 1, 2), (1, 0, 2), (2, 0, 1)):
                lu_b = 1 - ((rS_U[b_] >> u) & 1)
                lv_b = 1 - ((rS_U[b_] >> v) & 1)
                lu_c = 1 - ((rS_U[c] >> u) & 1)
                lv_c = 1 - ((rS_U[c] >> v) & 1)
                pt = tuple(
                    (
                        1 << t,
                        1 << (
                            (((S_mat[t][a][b_] ^ lv_b) << 1) | (S_mat[t][a][b_] ^ lu_b)) << 2 |
                            (((S_mat[t][a][c] ^ lv_c) << 1) | (S_mat[t][a][c] ^ lu_c))
                        ),
                    )
                    for t in range(4)
                )
                tri.append((rS_U[a], pt))
            pair_info[u][v] = (umask, tri[0], tri[1], tri[2])

    def pok(u, mu17, oku, v, mv17, okv):
        if ((mu17 >> v) & 1) == ((mv17 >> u) & 1):
            return 0
        ok = oku & okv
        if not ok:
            return 0
        if u > v:
            u, mu17, v, mv17 = v, mv17, u, mu17
        mu = mu17 & ALL14
        mv = mv17 & ALL14
        umask, t0, t1, t2 = pair_info[u][v]
        for rSa_, pt in (t0, t1, t2):
            m1 = (rSa_ ^ mu) & umask
            m2 = (rSa_ ^ mv) & umask
            c3 = (m1 & m2).bit_count()
            c1 = m1.bit_count() - c3
            c2 = m2.bit_count() - c3
            c0 = 12 - c1 - c2 - c3
            b12 = bad12_lut[(c0 << 8) | (c1 << 4) | c2]
            if b12 == 0xFFFF:
                return 0
            if b12:
                for tb, bm in pt:
                    if (ok & tb) and (b12 & bm):
                        ok ^= tb
                if not ok:
                    return 0
        return ok

    if all(doms):
        for _ in range(2):
            changed = False
            for u in range(14):
                for v in range(u + 1, 14):
                    du = doms[u]
                    dv = doms[v]
                    if len(du) * len(dv) > 400000:
                        continue
                    dv0 = [(j, mv, okv) for j, (mv, okv) in enumerate(dv) if not ((mv >> u) & 1)]
                    dv1 = [(j, mv, okv) for j, (mv, okv) in enumerate(dv) if ((mv >> u) & 1)]
                    new_du = []
                    dv_sup = [0] * len(dv)
                    for mu, oku in du:
                        bucket = dv0 if ((mu >> v) & 1) else dv1
                        best_ok = 0
                        for j, mv, okv in bucket:
                            o = pok(u, mu, oku, v, mv, okv)
                            if o:
                                best_ok |= o
                                dv_sup[j] |= o
                        if best_ok:
                            new_du.append((mu, best_ok))
                    new_dv = [(dv[j][0], dv_sup[j]) for j in range(len(dv)) if dv_sup[j]]
                    if len(new_du) < len(du) or len(new_dv) < len(dv):
                        doms[u] = new_du
                        doms[v] = new_dv
                        changed = True
                        if not new_du or not new_dv:
                            break
                if any(not d for d in doms):
                    break
            if not changed or any(not d for d in doms):
                break
    return forb_lut, bad12_lut, rS_U, rS_17, pair_info, doms


_WORKER_STATE = {}


def _init_worker(part_idx, data):
    _WORKER_STATE["part_idx"] = part_idx
    _WORKER_STATE["data"] = data


def _run_shard(branch_indices):
    part_idx = _WORKER_STATE["part_idx"]
    forb_lut, bad12_lut, rS_U, rS_17, pair_info, doms, root_u = _WORKER_STATE["data"]
    S0_pairs = ((0, 1, 2), (0, 2, 1), (1, 2, 0))
    dS0_U = (rS_U[0] ^ rS_U[1], rS_U[0] ^ rS_U[2], rS_U[1] ^ rS_U[2])
    rS1 = rS_U[1]
    rS2 = rS_U[2]
    use_4A = part_idx < 4

    def pok(u, mu17, oku, v, mv17, okv):
        if ((mu17 >> v) & 1) == ((mv17 >> u) & 1):
            return 0
        ok = oku & okv
        if not ok:
            return 0
        if u > v:
            u, mu17, v, mv17 = v, mv17, u, mu17
        mu = mu17 & ALL14
        mv = mv17 & ALL14
        umask, t0, t1, t2 = pair_info[u][v]
        for rSa_, pt in (t0, t1, t2):
            m1 = (rSa_ ^ mu) & umask
            m2 = (rSa_ ^ mv) & umask
            c3 = (m1 & m2).bit_count()
            c1 = m1.bit_count() - c3
            c2 = m2.bit_count() - c3
            c0 = 12 - c1 - c2 - c3
            b12 = bad12_lut[(c0 << 8) | (c1 << 4) | c2]
            if b12 == 0xFFFF:
                return 0
            if b12:
                for tb, bm in pt:
                    if (ok & tb) and (b12 & bm):
                        ok ^= tb
                if not ok:
                    return 0
        return ok

    assigned = [-1] * 17
    nodes = 0
    lh9 = 0
    lboth = 0
    pts = {}

    def prune_4A(u_new, mu17, avs, cur_ok4):
        assigned[u_new] = mu17
        amask = (1 << 14) | (1 << 15) | (1 << 16) | (1 << u_new)
        for v_ in avs:
            amask |= (1 << v_)
        ok = cur_ok4
        for s_idx, (a, b_, c) in enumerate(S0_pairs):
            d1_U = dS0_U[s_idx]
            pc1 = d1_U.bit_count()
            if pc1 < 4 or pc1 > 10:
                continue
            u_bit1 = (d1_U >> u_new) & 1
            for z in avs:
                if ((d1_U >> z) & 1) != u_bit1:
                    continue
                d3 = assigned[z] ^ mu17
                m13 = (1 << (14 + a)) | (1 << (14 + b_)) | (1 << z) | (1 << u_new)
                s3_13 = (d3 & (ALL17 ^ m13)).bit_count()
                if s3_13 < 5 or s3_13 > 8:
                    continue
                bk = [[], [], [], []]
                for x in avs:
                    if x != z:
                        bk[(((d1_U >> x) & 1) << 1) | ((d3 >> x) & 1)].append(x)
                for bl in bk:
                    nb = len(bl)
                    for i in range(nb):
                        x = bl[i]
                        for j in range(i + 1, nb):
                            y = bl[j]
                            w10_U = ALL14 ^ (1 << x) ^ (1 << y) ^ (1 << z) ^ (1 << u_new)
                            k1_U = (d1_U & w10_U).bit_count()
                            if k1_U < 4 or k1_U > 6:
                                continue
                            w11 = w10_U | (1 << (14 + c))
                            if (d3 & w11).bit_count() not in (5, 6):
                                continue
                            if ((assigned[x] ^ assigned[y]) & w11).bit_count() not in (5, 6):
                                continue
                            for t in range(4):
                                if not ((ok >> t) & 1):
                                    continue
                                assigned[14], assigned[15], assigned[16] = rS_17[t]
                                if check_4A_airtight(assigned, 14 + a, 14 + b_, x, y, z, u_new, allowed_p_mask=amask):
                                    ok ^= (1 << t)
                            if not ok:
                                assigned[u_new] = -1
                                return 0
        assigned[u_new] = -1
        return ok

    def dfs(depth, rem_doms, cur_ok4):
        nonlocal nodes, lh9, lboth
        if depth == 14:
            for t in range(4):
                if not ((cur_ok4 >> t) & 1):
                    continue
                rows = assigned[:14] + list(rS_17[t])
                if is_H9_free_17(rows):
                    lh9 += 1
                    if not has_4A_airtight_17(rows):
                        lboth += 1
                        p = certify_leaf_46_f32(rows)
                        pts[p] = pts.get(p, 0) + 1
            return
        bu = -1
        blen = 1000000000
        for u in range(14):
            if assigned[u] == -1:
                l = len(rem_doms[u])
                if l < blen:
                    blen = l
                    bu = u
                    if l <= 1:
                        break
        if blen == 0:
            return
        nodes += 1
        avs = [v for v in range(14) if assigned[v] != -1]
        na = len(avs)
        for m17, o_u in rem_doms[bu]:
            nok = cur_ok4 & o_u
            if not nok:
                continue
            mu = m17 & ALL14
            bad3 = False
            for ia in range(na):
                v1 = avs[ia]
                m1_ = assigned[v1] & ALL14
                for ib in range(ia + 1, na):
                    v2 = avs[ib]
                    m2_ = assigned[v2] & ALL14
                    umask = ALL14 ^ (1 << v1) ^ (1 << v2) ^ (1 << bu)
                    x1 = (m1_ ^ m2_) & umask
                    x2 = (m1_ ^ mu) & umask
                    c3 = (x1 & x2).bit_count()
                    c1 = x1.bit_count() - c3
                    c2 = x2.bit_count() - c3
                    c0 = 11 - c1 - c2 - c3
                    cnt = [c0 + 1, c1, c2, c3]
                    cnt[((((rS1 >> v1) & 1) ^ ((rS1 >> bu) & 1)) << 1) | (((rS1 >> v1) & 1) ^ ((rS1 >> v2) & 1))] += 1
                    cnt[((((rS2 >> v1) & 1) ^ ((rS2 >> bu) & 1)) << 1) | (((rS2 >> v1) & 1) ^ ((rS2 >> v2) & 1))] += 1
                    if forb_lut[(cnt[0] << 8) | (cnt[1] << 4) | cnt[2]]:
                        bad3 = True
                        break
                if bad3:
                    break
            if bad3:
                continue
            if use_4A and na >= 3:
                nok = prune_4A(bu, m17, avs, nok)
                if not nok:
                    continue
            assigned[bu] = m17
            ndoms = [None] * 14
            dead = False
            for w in range(14):
                if assigned[w] != -1:
                    continue
                nd = []
                for mw, okw in rem_doms[w]:
                    o = pok(bu, m17, nok, w, mw, okw)
                    if o:
                        nd.append((mw, o))
                if not nd:
                    dead = True
                    break
                ndoms[w] = nd
            if not dead:
                dfs(depth + 1, ndoms, nok)
            assigned[bu] = -1

    for bi in branch_indices:
        mu17, oku = doms[root_u][bi]
        assigned[root_u] = mu17
        ndoms = [None] * 14
        dead = False
        for w in range(14):
            if w == root_u:
                continue
            nd = []
            for mw, okw in doms[w]:
                o = pok(root_u, mu17, oku, w, mw, okw)
                if o:
                    nd.append((mw, o))
            if not nd:
                dead = True
                break
            ndoms[w] = nd
        if not dead:
            dfs(1, ndoms, oku)
        assigned[root_u] = -1
    return (nodes, lh9, lboth, pts)


def verify_section_2_0():
    t0 = time.monotonic_ns()
    print("[Section 2.0] Exact 10-partition boundary derivation, brute-force cross-checks & non-vacuity...", flush=True)
    # Derive exact Case-2 boundary partitions from Prop. 4.4 (N=15, (9, 3)) (b_3 <= 5, b_0 + b_1 >= 3)
    derived = set()
    for b0 in range(13):
        for b1 in range(b0, 13 - b0):
            for b2 in range(b1, 13 - b0 - b1):
                b3 = 12 - b0 - b1 - b2
                if b3 < b2:
                    continue
                if b3 <= 5 and b0 + b1 >= 3:
                    for i1 in range(4):
                        for i2 in range(4):
                            vec = [b0, b1, b2, b3]
                            vec[i1] += 1
                            vec[i2] += 1
                            s = sort4(vec[0], vec[1], vec[2], vec[3])
                            if not is_H9_win_14(s[0], s[1], s[2], s[3]):
                                derived.add(s)
    if derived != set(PARTS_10):
        fail(f"Derived Case-2 boundary partitions mismatch: {sorted(derived)} != {sorted(PARTS_10)}")

    # Verify reversal + U-switch normalization on 200 random 17-tournaments
    rng = random.Random(179520)
    for _ in range(200):
        L = random_tournament_mat(rng, 17)
        # Switch U = {0..13} so 14 -> U
        sw0 = [u for u in range(14) if L[14][u] == 0]
        L = seidel_switch_mat(L, sw0)
        codes_before = [(L[15][u] ^ 1) | ((L[16][u] ^ 1) << 1) for u in range(14)]
        t_before = L[14][15] | (L[14][16] << 1) | (L[15][16] << 2)
        L_norm = seidel_switch_mat(reverse_mat(L), list(range(14)))
        for u in range(14):
            if L_norm[14][u] != 1:
                fail("Reversal + U-switch failed to restore 14 -> U")
        codes_after = [(L_norm[15][u] ^ 1) | ((L_norm[16][u] ^ 1) << 1) for u in range(14)]
        t_after = L_norm[14][15] | (L_norm[14][16] << 1) | (L_norm[15][16] << 2)
        if codes_after != codes_before:
            fail("Reversal + U-switch changed exterior atom codes")
        if t_after != (7 ^ t_before):
            fail("Reversal + U-switch failed to send t -> 7 ^ t")

    # Brute-force cross-check of 1-swap, 2-swap, and forb_lut on 500 random tournaments for Part 2 (1, 3, 4, 6)
    part_idx = 2
    part = PARTS_10[part_idx]
    forb_lut = make_forb_lut(part_idx)
    bad12_lut = make_bad12_lut(forb_lut)
    bad13_lut = make_bad13_lut(forb_lut)
    code_of = []
    for code, sz in enumerate(part):
        code_of.extend([code] * sz)
    A_mask = [0, 0, 0, 0]
    for u, c in enumerate(code_of):
        A_mask[c] |= (1 << u)
    rS_U = (ALL14, A_mask[0] | A_mask[2], A_mask[0] | A_mask[1])

    def triple_is_forb_bf(rows, a, b_, c):
        mask = ALL17 ^ (1 << a) ^ (1 << b_) ^ (1 << c)
        m1 = (rows[a] ^ rows[b_]) & mask
        m2 = (rows[a] ^ rows[c]) & mask
        c3 = (m1 & m2).bit_count()
        c1 = m1.bit_count() - c3
        c2 = m2.bit_count() - c3
        c0 = 14 - c1 - c2 - c3
        s = sort4(c0, c1, c2, c3)
        return is_H9_win_14(s[0], s[1], s[2], s[3]) or RANK_OF.get(s, 999) < part_idx

    for _ in range(500):
        # Build a random 17-tournament matching Part 2 on S_0 = {14, 15, 16} with 16 -> 15
        L = random_tournament_mat(rng, 17)
        for u in range(14):
            for s in range(3):
                val = (rS_U[s] >> u) & 1
                L[14 + s][u] = val
                L[u][14 + s] = 1 - val
        L[15][16] = 0
        L[16][15] = 1
        rows = mat_to_rows(L)
        t_val = L[14][15] | (L[14][16] << 1)
        # Check 1-swap for random u in U
        u = rng.randrange(14)
        mu = rows[u] & ALL14
        umask = ALL14 ^ (1 << u)
        for a, b_, c in ((1, 2, 0), (0, 2, 1), (0, 1, 2)):
            m1 = (rS_U[a] ^ rS_U[b_]) & umask
            m2 = (rS_U[a] ^ mu) & umask
            c3 = (m1 & m2).bit_count()
            c1 = m1.bit_count() - c3
            c2 = m2.bit_count() - c3
            c0 = 13 - c1 - c2 - c3
            lu_c = 1 - ((rS_U[c] >> u) & 1)
            sc_c = ((L[14 + a][14 + c] ^ lu_c) << 1) | (L[14 + a][14 + c] ^ L[14 + b_][14 + c])
            lut_forb = ((bad13_lut[(c0 << 8) | (c1 << 4) | c2] >> sc_c) & 1) == 1
            bf_forb = triple_is_forb_bf(rows, 14 + a, 14 + b_, u)
            if lut_forb != bf_forb:
                fail("1-swap LUT mismatched brute force")
        # Check 2-swap for random pair (u, v) in U
        u, v = sample_range_int(rng, 0, 14, 2)
        if u > v:
            u, v = v, u
        mu = rows[u] & ALL14
        mv = rows[v] & ALL14
        umask2 = ALL14 ^ (1 << u) ^ (1 << v)
        for a, b_, c in ((0, 1, 2), (1, 0, 2), (2, 0, 1)):
            m1 = (rS_U[a] ^ mu) & umask2
            m2 = (rS_U[a] ^ mv) & umask2
            c3 = (m1 & m2).bit_count()
            c1 = m1.bit_count() - c3
            c2 = m2.bit_count() - c3
            c0 = 12 - c1 - c2 - c3
            cb = ((L[14 + a][14 + b_] ^ (1 - ((rS_U[b_] >> v) & 1))) << 1) | (L[14 + a][14 + b_] ^ (1 - ((rS_U[b_] >> u) & 1)))
            cc = ((L[14 + a][14 + c] ^ (1 - ((rS_U[c] >> v) & 1))) << 1) | (L[14 + a][14 + c] ^ (1 - ((rS_U[c] >> u) & 1)))
            lut_forb = ((bad12_lut[(c0 << 8) | (c1 << 4) | c2] >> ((cb << 2) | cc)) & 1) == 1
            bf_forb = triple_is_forb_bf(rows, 14 + a, u, v)
            if lut_forb != bf_forb:
                fail(f"2-swap LUT mismatched brute force (t={t_val})")

    # Non-vacuity checks: T_3[C_7, C_7, C_3] (BOTH-free, certified over GF(32)) and T_4[S_4^3, C_5] (H_9-free, killed by 4A)
    def make_cyc(n):
        half = (n - 1) >> 1
        return [[1 if 1 <= divmod(j - i, n)[1] <= half else 0 for j in range(n)] for i in range(n)]

    def make_blowup(Q, blocks):
        N = sum(len(B) for B in blocks)
        L_out = [[0] * N for _ in range(N)]
        offs = []
        cur = 0
        for B in blocks:
            offs.append(cur)
            cur += len(B)
        for bi, B in enumerate(blocks):
            for i in range(len(B)):
                for j in range(len(B)):
                    L_out[offs[bi] + i][offs[bi] + j] = B[i][j]
        for bi in range(len(blocks)):
            for bj in range(len(blocks)):
                if bi != bj and Q[bi][bj]:
                    for i in range(len(blocks[bi])):
                        for j in range(len(blocks[bj])):
                            L_out[offs[bi] + i][offs[bj] + j] = 1
        return L_out

    C3 = make_cyc(3)
    C5 = make_cyc(5)
    C7 = make_cyc(7)
    S4 = [[0, 1, 1, 0], [0, 0, 1, 1], [0, 0, 0, 1], [1, 0, 0, 0]]
    T3 = [[1 if i < j else 0 for j in range(3)] for i in range(3)]
    T4 = [[1 if i < j else 0 for j in range(4)] for i in range(4)]

    rows_c773 = mat_to_rows(make_blowup(T3, [C7, C7, C3]))
    if not is_H9_free_17(rows_c773) or has_4A_airtight_17(rows_c773):
        fail("Non-vacuity: T_3[C_7, C_7, C_3] expected to be BOTH-free")
    pt_c773 = certify_leaf_46_f32(rows_c773)

    rows_s4445 = mat_to_rows(make_blowup(T4, [S4, S4, S4, C5]))
    if not is_H9_free_17(rows_s4445) or not has_4A_airtight_17(rows_s4445):
        fail("Non-vacuity: T_4[S_4^3, C_5] expected to be H_9-free and killed by Engine 4A")

    dt = fmt_elapsed_ns(time.monotonic_ns() - t0)
    print(f"  PASS: 10 exact boundary partitions, 200/200 reversal+U-switch, 500/500 1/2-swap LUT, non-vacuity (T_3[C_7^2,C_3] cert pt #{pt_c773}) ({dt})", flush=True)


def verify_section_2_1_case1():
    t0 = time.monotonic_ns()
    print("[Section 2.1] Case 1 (T_5[C_3^5] + 2): exhaustive scan + direct 46x46 GF(32) certification...", flush=True)
    C3 = ((0, 1, 0), (0, 0, 1), (1, 0, 0))
    T15 = [0] * 15
    for bi in range(5):
        for i in range(3):
            u = 3 * bi + i
            m = 0
            for j in range(3):
                if C3[i][j]:
                    m |= (1 << (3 * bi + j))
            for bj in range(bi + 1, 5):
                for j in range(3):
                    m |= (1 << (3 * bj + j))
            T15[u] = m
    valid1 = []
    for m in range(1 << 14):
        m15 = m << 1
        ok = True
        for a in range(15):
            ra = T15[a]
            for b_ in range(a + 1, 15):
                d1 = ra ^ T15[b_]
                d2 = ra ^ m15
                mask = ALL15 ^ (1 << a) ^ (1 << b_)
                x1 = d1 & mask
                x2 = d2 & mask
                c3 = (x1 & x2).bit_count()
                c1 = x1.bit_count() - c3
                c2 = x2.bit_count() - c3
                c0 = 13 - c1 - c2 - c3
                if (
                    is_H9_win_14(c0 + 1, c1, c2, c3) and
                    is_H9_win_14(c0, c1 + 1, c2, c3) and
                    is_H9_win_14(c0, c1, c2 + 1, c3) and
                    is_H9_win_14(c0, c1, c2, c3 + 1)
                ):
                    ok = False
                    break
            if not ok:
                break
        if ok:
            valid1.append(m15)
    if len(valid1) != EXPECTED_C1_VALID1:
        fail(f"Case 1 valid1 count mismatch: got {len(valid1)}, expected {EXPECTED_C1_VALID1}")
    h9_cnt = 0
    both_cnt = 0
    pts = {}
    nv = len(valid1)
    for i in range(nv):
        m15 = valid1[i]
        for j in range(i, nv):
            m16 = valid1[j]
            for e1516 in (0, 1):
                rows = [0] * 17
                for u in range(15):
                    r = T15[u]
                    if not ((m15 >> u) & 1):
                        r |= (1 << 15)
                    if not ((m16 >> u) & 1):
                        r |= (1 << 16)
                    rows[u] = r
                rows[15] = m15 | ((1 << 16) if e1516 else 0)
                rows[16] = m16 | (0 if e1516 else (1 << 15))
                if is_H9_free_17(rows):
                    h9_cnt += 1
                    if not has_4A_airtight_17(rows):
                        both_cnt += 1
                        p = certify_leaf_46_f32(rows)
                        pts[p] = pts.get(p, 0) + 1
    if h9_cnt != EXPECTED_C1_H9:
        fail(f"Case 1 H_9-free count mismatch: got {h9_cnt}, expected {EXPECTED_C1_H9}")
    if both_cnt != EXPECTED_C1_BOTH:
        fail(f"Case 1 BOTH-free count mismatch: got {both_cnt}, expected {EXPECTED_C1_BOTH}")
    dt = fmt_elapsed_ns(time.monotonic_ns() - t0)
    print(f"  PASS: Case 1 valid1={nv}, H_9-free={h9_cnt}, BOTH-free={both_cnt}/{both_cnt} GF(32) certified pts={pts} ({dt})", flush=True)
    return both_cnt, pts


def verify_section_2_2_case2():
    t0 = time.monotonic_ns()
    cpu_cnt = os.cpu_count()
    n_workers = 6 if (cpu_cnt is None or cpu_cnt >= 6) else cpu_cnt
    print(f"[Section 2.2] Case 2 (10 ranked boundary partitions, {n_workers} workers) + direct 46x46 GF(32) certification...", flush=True)
    tot_nodes = 0
    tot_h9 = 0
    tot_both = 0
    tot_pts = {}
    for part_idx in range(10):
        tp = time.monotonic_ns()
        forb_lut, bad12_lut, rS_U, rS_17, pair_info, doms = setup_part(part_idx)
        exp_n, exp_h9, exp_b = EXPECTED_C2_STATS[part_idx]
        if any(not d for d in doms):
            pn = 0
            ph9 = 0
            pb = 0
            ppts = {}
        else:
            root_u = min(range(14), key=lambda u: len(doms[u]))
            n_root = len(doms[root_u])
            chunk, _ = divmod(n_root + 29, 30)
            if chunk < 1:
                chunk = 1
            shards = [list(range(i, min(n_root, i + chunk))) for i in range(0, n_root, chunk)]
            data = (forb_lut, bad12_lut, rS_U, rS_17, pair_info, doms, root_u)
            pn = 1
            ph9 = 0
            pb = 0
            ppts = {}
            with multiprocessing.Pool(n_workers, initializer=_init_worker, initargs=(part_idx, data)) as pool:
                for n_, h9_, b_, pts_ in pool.imap_unordered(_run_shard, shards):
                    pn += n_
                    ph9 += h9_
                    pb += b_
                    for k, v in pts_.items():
                        ppts[k] = ppts.get(k, 0) + v
        if pn != exp_n or ph9 != exp_h9 or pb != exp_b:
            fail(f"Part {part_idx} {PARTS_10[part_idx]} count mismatch: got ({pn}, {ph9}, {pb}), expected ({exp_n}, {exp_h9}, {exp_b})")
        tot_nodes += pn
        tot_h9 += ph9
        tot_both += pb
        for k, v in ppts.items():
            tot_pts[k] = tot_pts.get(k, 0) + v
        dtp = fmt_elapsed_ns(time.monotonic_ns() - tp)
        print(f"  Part {part_idx} {str(PARTS_10[part_idx]):14s}: nodes={pn:7d}, H_9={ph9:5d}, BOTH={pb:4d}/{pb:4d} GF(32) PASS, pts={ppts} ({dtp})", flush=True)
    if tot_nodes != EXPECTED_TOTAL_C2_NODES:
        fail(f"Total Case 2 nodes mismatch: got {tot_nodes}, expected {EXPECTED_TOTAL_C2_NODES}")
    dt = fmt_elapsed_ns(time.monotonic_ns() - t0)
    print(f"  PASS: Case 2 total nodes={tot_nodes:,d}, H_9-free={tot_h9:,d}, BOTH-free={tot_both:,d}/{tot_both:,d} GF(32) certified ({dt})", flush=True)
    return tot_both, tot_pts


def main():
    t_start = time.monotonic_ns()
    print("=========================================================================", flush=True)
    print("Standalone Zero-SAT Verifier: Conjecture D at N = 17, (e_1, e_2) = (9, 5)", flush=True)
    print("=========================================================================", flush=True)
    verify_section_0()
    verify_section_1_engine_H9()
    verify_section_1_engine_4A()
    verify_section_2_0()
    c1_both, c1_pts = verify_section_2_1_case1()
    c2_both, c2_pts = verify_section_2_2_case2()
    grand_both = c1_both + c2_both
    if grand_both != EXPECTED_TOTAL_BOTH:
        fail(f"Grand total BOTH-free leaves mismatch: got {grand_both}, expected {EXPECTED_TOTAL_BOTH}")
    grand_pts = {}
    for d_ in (c1_pts, c2_pts):
        for k, v in d_.items():
            grand_pts[k] = grand_pts.get(k, 0) + v
    dt_all = fmt_elapsed_ns(time.monotonic_ns() - t_start)
    print("=========================================================================", flush=True)
    print(f"ALL SECTIONS PASSED: {grand_both:,d} / {grand_both:,d} leaves directly 46x46 GF(32) certified!", flush=True)
    print(f"Eval-point breakdown: {dict(sorted(grand_pts.items()))} | Total wall time: {dt_all}", flush=True)
    print("=========================================================================", flush=True)


if __name__ == "__main__":
    main()
