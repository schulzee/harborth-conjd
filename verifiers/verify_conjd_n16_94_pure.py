r"""
Standalone Pure-Math Zero-SAT Verifier for Conjecture D at N = 16, (e_1, e_2) = (9, 4)
======================================================================================

Verifies every computational component of paper/paper_conjd.tex (Proposition 5.9) using ONLY the
Python standard library, exact finite-field arithmetic over GF(2^16) and GF(32),
strict precision-tracked Laurent series arithmetic (with explicit exactness tag
end=None, no finite sentinel threshold), zero SAT solvers, zero assert statements,
zero floating-point math (integer time.monotonic_ns() used solely for runtime logging),
and zero division operators in executable code.

Sections:
  0.0  Field primitivity, raw-mul cross-checks, 0**k rejection, Laurent exactness tests,
       finite spot-checks of 36x36 B^{(3)}_{16, L}|_{P_{8, 3}}, 38x38 double-bordered
       N^{(g_1, g_2)}_{16, L}, and full 50x50 B_{16, L}|_{P_{9, 4}}, plus entry-for-entry
       Seidel-switching and arc-reversal invariance, and fast GF(32) builder cross-check.
  1.1  Finite precision-tracked Laurent spot-checks of Prop. 5.9, Step 1 (exact eps^{-10}
       1-coalescing of 38x38 N^{(g_1, g_2)}_{16, L} with g_1 = (X+w_a)(X+w_p)(Y+w_r),
       g_2 = 1 -> M^{(1)}_{38, L}).
  1.2  Finite precision-tracked Laurent spot-checks of Prop. 5.9, Step 1 (exact two-scale
       1-peel factorization of M^{(1)}_{38, L} onto Prop. 4.2 22x22 N^{(1)}_{13, L|_R}
       times (det H_8)^2, verified on two independent L|_R).
  1.3  Finite-field spot-checks across ALL 39 4-part partitions of 13 (9 win / 30 fail
       for H_8 = [H_5(T_1) | H_3(T_p)] across orderings) + exact closed-form eps^{-9}
       3-rainbow-triple + U_4 Hermite-Lagrange Laurent formula on ALL 9/9 winning
       partitions (with exact atom-count verification).
  2.0  Exact arithmetic derivation of the 4 ranked Case-2 boundary partitions of 13 from
       Prop. 4.4 (N = 15, (9, 3)), independent brute-force cross-checks
       of 1-swap / 2-swap / ok4 reversal+U-switch normalization, and non-vacuity check on
       an explicit H_8-free 16-tournament leaf.
  2.1  Case 1: Exhaustive scan of ALL 2^14 = 16,384 1-vertex extensions of T_5[C_3^5]
       (mod switching v = 15) -> 0 H_8-free 16-tournaments!
  2.2  Case 2: Exhaustive AC-3 + MRV enumeration of ALL 4 ranked boundary partitions
       (2, 2, 3, 6) < (1, 3, 3, 6) < (1, 2, 4, 6) < (0, 3, 4, 6) -> 1,487 total MRV nodes
       and 67 surviving H_8-free 16-tournament leaves (0 + 0 + 27 + 40), EVERY leaf
       validated via require_tournament_rows and directly certified via 36x36 GF(32)
       B * B^{-1} = I_36 (zero deduplication, zero caching, exact runtime count guards!).

Usage:
  python3 -B -O -W error verifiers/verify_conjd_n16_94_pure.py
"""

import random
import sys
import time


def fail(msg):
    raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def fmt_elapsed_ns(ns):
    cs, _ = divmod(ns, 10000000)
    sec, rem = divmod(cs, 100)
    return f"{sec}.{rem:02d}s"


def sample_range_int(rng, lo, hi, k):
    """Integer-only uniform sampling without replacement from range(lo, hi) (zero float)."""
    span = hi - lo
    if k < 0 or k > span:
        fail(f"Invalid sample_range_int({lo}, {hi}, {k})")
    chosen = set()
    out = []
    while len(out) < k:
        x = lo + rng.randrange(span)
        if x not in chosen:
            chosen.add(x)
            out.append(x)
    return out


# =============================================================================
# Exact Finite Fields GF(2^16) and GF(32)
# =============================================================================
GF16_POLY = 0x1100B
GF16_EXP = [0] * 131072
GF16_LOG = [0] * 65536
_x = 1
for _i in range(65535):
    GF16_EXP[_i] = GF16_EXP[_i + 65535] = _x
    GF16_LOG[_x] = _i
    _x <<= 1
    if _x & 0x10000:
        _x ^= GF16_POLY
GF16_EXP[65535] = 1


def gf16_mul_raw(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        if a & 0x10000:
            a ^= GF16_POLY
        b >>= 1
    return r


def gf16_mul(a, b):
    if a == 0 or b == 0:
        return 0
    return GF16_EXP[GF16_LOG[a] + GF16_LOG[b]]


def gf16_inv(a):
    if a == 0:
        fail("GF(2^16) division by zero")
    return GF16_EXP[65535 - GF16_LOG[a]]


def gf16_pow(a, e):
    if a == 0:
        if e <= 0:
            fail(f"GF(2^16) undefined 0**{e}")
        return 0
    if e == 0:
        return 1
    _, em = divmod(GF16_LOG[a] * e, 65535)
    return GF16_EXP[em]


def gf16_det(M):
    n = len(M)
    A = [r[:] for r in M]
    det = 1
    for c in range(n):
        piv = -1
        for r in range(c, n):
            if A[r][c]:
                piv = r
                break
        if piv == -1:
            return 0
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
        pv = A[c][c]
        det = gf16_mul(det, pv)
        ip = gf16_inv(pv)
        for r in range(c + 1, n):
            if A[r][c]:
                fac = gf16_mul(A[r][c], ip)
                row_r = A[r]
                row_c = A[c]
                for j in range(c, n):
                    if row_c[j]:
                        row_r[j] ^= gf16_mul(fac, row_c[j])
    return det


def lagrange_weights_gf16(ws):
    n = len(ws)
    out = []
    for i in range(n):
        p = 1
        wi = ws[i]
        for j in range(n):
            if i != j:
                p = gf16_mul(p, wi ^ ws[j])
        out.append(gf16_inv(p))
    return out


GF32_POLY = 0x25
GF32_EXP = [0] * 64
GF32_LOG = [0] * 32
_x = 1
for _i in range(31):
    GF32_EXP[_i] = GF32_EXP[_i + 31] = _x
    GF32_LOG[_x] = _i
    _x <<= 1
    if _x & 0x20:
        _x ^= GF32_POLY
GF32_EXP[31] = 1


def gf32_mul_raw(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        if a & 0x20:
            a ^= GF32_POLY
        b >>= 1
    return r


GF32_MUL = [[gf32_mul_raw(a, b) for b in range(32)] for a in range(32)]
GF32_INV = [0] + [GF32_EXP[31 - GF32_LOG[a]] for a in range(1, 32)]


def gf32_mul(a, b):
    return GF32_MUL[a][b]


def gf32_inv(a):
    if a == 0:
        fail("GF(32) division by zero")
    return GF32_INV[a]


def gf32_pow(a, e):
    if a == 0:
        if e <= 0:
            fail(f"GF(32) undefined 0**{e}")
        return 0
    if e == 0:
        return 1
    _, em = divmod(GF32_LOG[a] * e, 31)
    return GF32_EXP[em]


# =============================================================================
# Strict Precision-Tracked Laurent Series over GF(2^16) (True Exact Tag end=None)
# =============================================================================
# Representation:
#   - None            : exact zero
#   - ("ZERO_O", P)   : truncated zero O(t^P)
#   - (v, cs, end)    : sum_{k=0}^{len(cs)-1} cs[k] t^{v+k} + (0 if end is None else O(t^end))
#                       invariant: cs[0] != 0; if end is not None, len(cs) == end - v.

def l_const(c, v=0):
    if c == 0:
        return None
    return (v, [c], None)


def l_zero_o(P):
    return ("ZERO_O", P)


def _l_norm(v, cs, end):
    if end is not None and v >= end:
        return ("ZERO_O", end)
    k = 0
    n = len(cs)
    while k < n and cs[k] == 0:
        k += 1
    if k == n:
        if end is None:
            return None
        return ("ZERO_O", end)
    if k > 0:
        v += k
        cs = cs[k:]
    if end is not None:
        if v >= end:
            return ("ZERO_O", end)
        need = end - v
        if len(cs) > need:
            cs = cs[:need]
        elif len(cs) < need:
            cs = cs + [0] * (need - len(cs))
    else:
        while len(cs) > 1 and cs[-1] == 0:
            cs.pop()
    return (v, cs, end)


def _l_end_min(e1, e2):
    if e1 is None:
        return e2
    if e2 is None:
        return e1
    return e1 if e1 < e2 else e2


def l_add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    if a[0] == "ZERO_O" and b[0] == "ZERO_O":
        return ("ZERO_O", a[1] if a[1] < b[1] else b[1])
    if a[0] == "ZERO_O":
        P = a[1]
        vb, cb, eb = b
        end = _l_end_min(P, eb)
        return _l_norm(vb, cb[:], end)
    if b[0] == "ZERO_O":
        P = b[1]
        va, ca, ea = a
        end = _l_end_min(P, ea)
        return _l_norm(va, ca[:], end)
    va, ca, ea = a
    vb, cb, eb = b
    end = _l_end_min(ea, eb)
    v = va if va < vb else vb
    if end is not None:
        if v >= end:
            return ("ZERO_O", end)
        length = end - v
    else:
        ta = va + len(ca)
        tb = vb + len(cb)
        length = (ta if ta > tb else tb) - v
    out = [0] * length
    off_a = va - v
    for i, c in enumerate(ca):
        idx = off_a + i
        if idx < length:
            out[idx] ^= c
    off_b = vb - v
    for i, c in enumerate(cb):
        idx = off_b + i
        if idx < length:
            out[idx] ^= c
    return _l_norm(v, out, end)


def l_mul(a, b, rel_prec=16):
    if a is None or b is None:
        return None
    if a[0] == "ZERO_O" and b[0] == "ZERO_O":
        return ("ZERO_O", a[1] + b[1])
    if a[0] == "ZERO_O":
        return ("ZERO_O", a[1] + b[0])
    if b[0] == "ZERO_O":
        return ("ZERO_O", a[0] + b[1])
    va, ca, ea = a
    vb, cb, eb = b
    v = va + vb
    end = None
    if ea is not None:
        end = _l_end_min(end, ea + vb)
    if eb is not None:
        end = _l_end_min(end, va + eb)
    if end is not None:
        cap = v + rel_prec
        if end > cap:
            end = cap
        length = end - v
        if length <= 0:
            return ("ZERO_O", end)
        out = [0] * length
        for i, xa in enumerate(ca):
            if xa == 0 or i >= length:
                continue
            lim = length - i
            if lim > len(cb):
                lim = len(cb)
            for j in range(lim):
                xb = cb[j]
                if xb:
                    out[i + j] ^= gf16_mul(xa, xb)
        return _l_norm(v, out, end)
    full_len = len(ca) + len(cb) - 1
    if full_len <= rel_prec:
        out = [0] * full_len
        for i, xa in enumerate(ca):
            if xa == 0:
                continue
            for j, xb in enumerate(cb):
                if xb:
                    out[i + j] ^= gf16_mul(xa, xb)
        return _l_norm(v, out, None)
    length = rel_prec
    out = [0] * length
    for i, xa in enumerate(ca):
        if xa == 0 or i >= length:
            continue
        lim = length - i
        if lim > len(cb):
            lim = len(cb)
        for j in range(lim):
            xb = cb[j]
            if xb:
                out[i + j] ^= gf16_mul(xa, xb)
    return _l_norm(v, out, v + length)


def l_inv(a, rel_prec=16):
    if a is None or a[0] == "ZERO_O":
        fail(f"Laurent inversion of zero: {a}")
    va, ca, ea = a
    p = rel_prec
    if ea is not None and ea - va < p:
        p = ea - va
    if p <= 0:
        fail("Insufficient precision in l_inv")
    inv0 = gf16_inv(ca[0])
    if len(ca) == 1 and ea is None:
        return (-va, [inv0], None)
    b = [0] * p
    b[0] = inv0
    na = len(ca)
    for k in range(1, p):
        s = 0
        lim = na if na <= k + 1 else k + 1
        for j in range(1, lim):
            cj = ca[j]
            if cj and b[k - j]:
                s ^= gf16_mul(cj, b[k - j])
        b[k] = gf16_mul(s, inv0)
    return _l_norm(-va, b, -va + p)


def l_det(M, rel_prec=16):
    n = len(M)
    A = [row[:] for row in M]
    det = l_const(1, 0)
    for col in range(n):
        piv = -1
        best_v = None
        for r in range(col, n):
            e = A[r][col]
            if e is None or e[0] == "ZERO_O":
                continue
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
            e = A[r][col]
            if e is None:
                continue
            if e[0] == "ZERO_O":
                fac = ("ZERO_O", e[1] + inv_pv[0])
            else:
                fac = l_mul(e, inv_pv, rel_prec=rel_prec)
            row_r = A[r]
            row_r[col] = None
            for j in range(col + 1, n):
                rcj = row_c[j]
                if rcj is not None:
                    row_r[j] = l_add(row_r[j], l_mul(fac, rcj, rel_prec=rel_prec))
    return det


# =============================================================================
# Tournament Utilities & Exact Matrix Builders
# =============================================================================
ALL16 = (1 << 16) - 1
ALL13 = (1 << 13) - 1
PAIRS_36 = tuple((i, j) for i in range(9) for j in range(4))


def require_tournament_rows(rows, n):
    if len(rows) != n:
        fail(f"Expected {n} tournament rows, got {len(rows)}")
    full = (1 << n) - 1
    for i in range(n):
        ri = rows[i]
        if ri < 0 or ri > full:
            fail(f"Row {i} out of bitmask range")
        if (ri >> i) & 1:
            fail(f"Self-loop at vertex {i}")
    for i in range(n):
        ri = rows[i]
        for j in range(i + 1, n):
            if ((ri >> j) & 1) == ((rows[j] >> i) & 1):
                fail(f"Invalid tournament edge at ({i}, {j})")


def random_tournament_mat(rng, n):
    L = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            b = rng.randrange(2)
            L[i][j] = b
            L[j][i] = 1 - b
    return L


def mat_to_rows(L):
    n = len(L)
    return [sum((1 << j) for j in range(n) if L[i][j]) for i in range(n)]


def seidel_switch_mat(L, subset):
    n = len(L)
    S = set(subset)
    out = [r[:] for r in L]
    for i in range(n):
        in_i = i in S
        for j in range(n):
            if i != j and (in_i != (j in S)):
                out[i][j] ^= 1
    return out


def reverse_mat(L):
    n = len(L)
    return [[(1 - L[i][j]) if i != j else 0 for j in range(n)] for i in range(n)]


def build_B3_gf16(N, d1, d2, L, ws):
    lam = lagrange_weights_gf16(ws)
    mx = d1 + d2 + 2
    wp = [[1] * mx for _ in range(N)]
    for u in range(N):
        for k in range(1, mx):
            wp[u][k] = gf16_mul(wp[u][k - 1], ws[u])
    pairs = [(i, j) for i in range(d1 + 1) for j in range(d2 + 1)]
    dim = len(pairs)
    M = [[0] * dim for _ in range(dim)]
    for p in range(N):
        for q in range(N):
            if L[p][q] == 0:
                continue
            d = ws[p] ^ ws[q]
            d3 = gf16_mul(gf16_mul(d, d), d)
            wt = gf16_mul(gf16_mul(lam[p], lam[q]), d3)
            for ri, (i1, j1) in enumerate(pairs):
                v1 = gf16_mul(wt, gf16_mul(wp[p][i1], wp[q][j1]))
                for ci, (i2, j2) in enumerate(pairs):
                    M[ri][ci] ^= gf16_mul(v1, gf16_mul(wp[q][i2], wp[p][j2]))
    return M


def build_B_full_gf16(N, e1, e2, L, ws):
    lam = lagrange_weights_gf16(ws)
    mx = e1 + e2 + 2
    wp = [[1] * mx for _ in range(N)]
    for u in range(N):
        for k in range(1, mx):
            wp[u][k] = gf16_mul(wp[u][k - 1], ws[u])
    pairs = [(i, j) for i in range(e1 + 1) for j in range(e2 + 1)]
    dim = len(pairs)
    M = [[0] * dim for _ in range(dim)]
    for p in range(N):
        for q in range(N):
            if L[p][q] == 0:
                continue
            d = ws[p] ^ ws[q]
            wt = gf16_mul(gf16_mul(lam[p], lam[q]), d)
            for ri, (i1, j1) in enumerate(pairs):
                v1 = gf16_mul(wt, gf16_mul(wp[p][i1], wp[q][j1]))
                for ci, (i2, j2) in enumerate(pairs):
                    M[ri][ci] ^= gf16_mul(v1, gf16_mul(wp[q][i2], wp[p][j2]))
    return M


def build_N38_g1g2_gf16(L, ws):
    """38x38 double-bordered N^{(g_1, g_2)}_{16, L} with g_1=(X+w_15)(X+w_14)(Y+w_13), g_2=1."""
    lam = lagrange_weights_gf16(ws)
    wp = [[1] * 13 for _ in range(16)]
    for u in range(16):
        for k in range(1, 13):
            wp[u][k] = gf16_mul(wp[u][k - 1], ws[u])
    M = [[0] * 38 for _ in range(38)]
    for p in range(16):
        for q in range(16):
            if L[p][q] == 0:
                continue
            d = ws[p] ^ ws[q]
            d2 = gf16_mul(d, d)
            d3 = gf16_mul(d2, d)
            ll = gf16_mul(lam[p], lam[q])
            wt3 = gf16_mul(ll, d3)
            wt2 = gf16_mul(ll, d2)
            g1_qp = gf16_mul(gf16_mul(ws[q] ^ ws[15], ws[q] ^ ws[14]), ws[p] ^ ws[13])
            wt2_g1 = gf16_mul(wt2, g1_qp)
            for ri, (i1, j1) in enumerate(PAIRS_36):
                v1 = gf16_mul(wt3, gf16_mul(wp[p][i1], wp[q][j1]))
                for ci, (i2, j2) in enumerate(PAIRS_36):
                    M[ri][ci] ^= gf16_mul(v1, gf16_mul(wp[q][i2], wp[p][j2]))
                v2_1 = gf16_mul(wt2_g1, gf16_mul(wp[p][i1], wp[q][j1]))
                M[ri][36] ^= v2_1
                M[36][ri] ^= v2_1
                v2_2 = gf16_mul(wt2, gf16_mul(wp[p][i1], wp[q][j1]))
                M[ri][37] ^= v2_2
                M[37][ri] ^= v2_2
    return M


def build_N22_13_gf16(L13, ws):
    """Prop. 4.2 22x22 bordered N^{(1)}_{13, L13} for N = 13, (7, 3)."""
    lam = lagrange_weights_gf16(ws)
    wp = [[1] * 10 for _ in range(13)]
    for u in range(13):
        for k in range(1, 10):
            wp[u][k] = gf16_mul(wp[u][k - 1], ws[u])
    pairs = [(i, j) for i in range(7) for j in range(3)]
    M = [[0] * 22 for _ in range(22)]
    for p in range(13):
        for q in range(13):
            if L13[p][q] == 0:
                continue
            d = ws[p] ^ ws[q]
            d2 = gf16_mul(d, d)
            d3 = gf16_mul(d2, d)
            ll = gf16_mul(lam[p], lam[q])
            wt3 = gf16_mul(ll, d3)
            wt2 = gf16_mul(ll, d2)
            for ri, (i1, j1) in enumerate(pairs):
                v1 = gf16_mul(wt3, gf16_mul(wp[p][i1], wp[q][j1]))
                for ci, (i2, j2) in enumerate(pairs):
                    M[ri][ci] ^= gf16_mul(v1, gf16_mul(wp[q][i2], wp[p][j2]))
                v2 = gf16_mul(wt2, gf16_mul(wp[p][i1], wp[q][j1]))
                M[ri][21] ^= v2
                M[21][ri] ^= v2
    return M


# =============================================================================
# Direct 36x36 GF(32) Certificate Engine (Exact B * B^{-1} = I_36)
# =============================================================================
def _make_eval_points_f32(n_pts=8):
    rng = random.Random(169432)
    out = []
    for _ in range(n_pts):
        out.append(tuple(sample_range_int(rng, 0, 32, 16)))
    return tuple(out)


EVAL_PTS_F32 = _make_eval_points_f32(8)


def _precompute_f32_tables():
    tables = []
    for ws in EVAL_PTS_F32:
        lam = []
        for i in range(16):
            p = 1
            wi = ws[i]
            for j in range(16):
                if i != j:
                    p = gf32_mul(p, wi ^ ws[j])
            lam.append(gf32_inv(p))
        wp = [[1] * 9 for _ in range(16)]
        for u in range(16):
            wu = ws[u]
            for k in range(1, 9):
                wp[u][k] = gf32_mul(wp[u][k - 1], wu)
        wt3 = [[0] * 16 for _ in range(16)]
        for u in range(16):
            for v in range(16):
                if u != v:
                    d = ws[u] ^ ws[v]
                    d3 = gf32_mul(gf32_mul(d, d), d)
                    wt3[u][v] = gf32_mul(gf32_mul(lam[u], lam[v]), d3)
        tables.append((wp, wt3))
    return tables


F32_TABLES = _precompute_f32_tables()


def build_B36_f32_from_rows(rows, pt_idx):
    wp, wt3 = F32_TABLES[pt_idx]
    GM = GF32_MUL
    # S[u][k][j] = sum_{v : u -> v} wt3[u][v] * w_v^k * (w_u^j? no: w_v^{i2} * w_v^{j1} = w_v^{i2 + j1}!)
    # Notice B^{(3)}[(i1, j1), (i2, j2)] = sum_{u -> v} wt3[u][v] * w_u^{i1 + j2} * w_v^{j1 + i2}!
    # Precompute T[u][s] = sum_{v : u -> v} wt3[u][v] * w_v^s for 0 <= s <= 11!
    T = [[0] * 12 for _ in range(16)]
    for u in range(16):
        ru = rows[u]
        wtu = wt3[u]
        Tu = T[u]
        for v in range(16):
            if (ru >> v) & 1:
                w = wtu[v]
                wpv = wp[v]
                # Precompute powers up to 11 on the fly from wp[v][0..8]
                w8 = wpv[8]
                w1 = wpv[1]
                w9 = GM[w8][w1]
                w10 = GM[w9][w1]
                w11 = GM[w10][w1]
                for s in range(9):
                    Tu[s] ^= GM[w][wpv[s]]
                Tu[9] ^= GM[w][w9]
                Tu[10] ^= GM[w][w10]
                Tu[11] ^= GM[w][w11]
    # Now G[a][b] = sum_u w_u^a * T[u][b] for 0 <= a, b <= 11!
    G = [[0] * 12 for _ in range(12)]
    for u in range(16):
        wpu = wp[u]
        w8 = wpu[8]
        w1 = wpu[1]
        w9 = GM[w8][w1]
        w10 = GM[w9][w1]
        w11 = GM[w10][w1]
        pu12 = (wpu[0], wpu[1], wpu[2], wpu[3], wpu[4], wpu[5], wpu[6], wpu[7], w8, w9, w10, w11)
        Tu = T[u]
        for a in range(12):
            pua = pu12[a]
            Ga = G[a]
            for b in range(12):
                if Tu[b]:
                    Ga[b] ^= GM[pua][Tu[b]]
    M = [[0] * 36 for _ in range(36)]
    for ri, (i1, j1) in enumerate(PAIRS_36):
        Mr = M[ri]
        for ci, (i2, j2) in enumerate(PAIRS_36):
            Mr[ci] = G[i1 + j2][j1 + i2]
    return M


def gf32_invert_and_verify(M):
    n = len(M)
    GM = GF32_MUL
    GI = GF32_INV
    aug = [M[i][:] + [1 if j == i else 0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if aug[r][col]:
                piv = r
                break
        if piv == -1:
            return None
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        inv_p = GI[aug[col][col]]
        rc = aug[col]
        if inv_p != 1:
            for j in range(col, 2 * n):
                rc[j] = GM[rc[j]][inv_p]
        for r in range(n):
            if r != col and aug[r][col]:
                fac = aug[r][col]
                rr = aug[r]
                for j in range(col, 2 * n):
                    if rc[j]:
                        rr[j] ^= GM[fac][rc[j]]
    invM = [row[n:] for row in aug]
    for i in range(n):
        Mi = M[i]
        for j in range(n):
            s = 0
            for k in range(n):
                if Mi[k] and invM[k][j]:
                    s ^= GM[Mi[k]][invM[k][j]]
            if s != (1 if i == j else 0):
                fail(f"GF(32) inverse verification failed at ({i}, {j})")
    return invM


def certify_leaf_36_f32(rows):
    require_tournament_rows(rows, 16)
    for pt_idx in range(len(EVAL_PTS_F32)):
        M = build_B36_f32_from_rows(rows, pt_idx)
        if gf32_invert_and_verify(M) is not None:
            return pt_idx
    fail("Failed to certify 16-tournament leaf over GF(32) across all 8 evaluation points")


# =============================================================================
# Section 0.0: Field Primitivity, Laurent Exactness, 36x36/38x38/50x50 Bridge
# =============================================================================
def verify_section_0():
    t0 = time.monotonic_ns()
    print("[Section 0.0] Field primitivity, Laurent exactness, 36x36/38x38/50x50 bridge & invariance...", flush=True)
    if len(set(GF16_EXP[:65535])) != 65535 or GF16_EXP[65535] != 1:
        fail("GF(2^16) generator not primitive")
    if len(set(GF32_EXP[:31])) != 31 or GF32_EXP[31] != 1:
        fail("GF(32) generator not primitive")
    rng = random.Random(169400)
    for _ in range(300):
        a = rng.randrange(65536)
        b = rng.randrange(65536)
        if gf16_mul(a, b) != gf16_mul_raw(a, b):
            fail("GF(2^16) mul mismatch")
    for a in range(32):
        for b in range(32):
            if gf32_mul(a, b) != gf32_mul_raw(a, b):
                fail("GF(32) mul mismatch")
    for fn, bad_e in ((gf16_pow, 0), (gf16_pow, -1), (gf32_pow, 0), (gf32_pow, -2)):
        raised = False
        try:
            fn(0, bad_e)
        except RuntimeError:
            raised = True
        if not raised:
            fail("Failed to reject 0**k with k <= 0")
    z_big = l_add(l_add(l_zero_o(200000), l_const(1, 0)), l_const(1, 0))
    if z_big != ("ZERO_O", 200000):
        fail(f"Laurent exactness regression failed: got {z_big}")
    if l_add(l_const(1, 0), l_const(1, 0)) is not None:
        fail("Exact Laurent cancellation failed")

    L = random_tournament_mat(rng, 16)
    ws = sample_range_int(rng, 100, 60000, 16)
    L_sw = seidel_switch_mat(L, [0, 3, 5, 8, 12, 15])
    L_rev = reverse_mat(L)
    B0 = build_B3_gf16(16, 8, 3, L, ws)
    if B0 != build_B3_gf16(16, 8, 3, L_sw, ws):
        fail("36x36 B^{(3)} failed Seidel-switching invariance")
    if B0 != build_B3_gf16(16, 8, 3, L_rev, ws):
        fail("36x36 B^{(3)} failed arc-reversal invariance")
    N0 = build_N38_g1g2_gf16(L, ws)
    if N0 != build_N38_g1g2_gf16(L_sw, ws):
        fail("38x38 N^{(g_1, g_2)} failed Seidel-switching invariance")
    if N0 != build_N38_g1g2_gf16(L_rev, ws):
        fail("38x38 N^{(g_1, g_2)} failed arc-reversal invariance")
    for i in range(38):
        if N0[i][i] != 0:
            fail(f"38x38 N^{(g_1, g_2)} non-zero diagonal at {i}")
        for j in range(i + 1, 38):
            if N0[i][j] != N0[j][i]:
                fail(f"38x38 N^{(g_1, g_2)} not symmetric at ({i}, {j})")
    d36 = gf16_det(B0)
    d38 = gf16_det(N0)
    d50 = gf16_det(build_B_full_gf16(16, 9, 4, L, ws))
    if d36 == 0 or d38 == 0 or d50 == 0:
        fail("Random 16-tournament gave singular 36x36 / 38x38 / 50x50 matrix")

    # Cross-check fast GF(32) 36x36 builder against direct definition
    rows = mat_to_rows(L)
    M_fast = build_B36_f32_from_rows(rows, 0)
    ws0 = EVAL_PTS_F32[0]
    lam0 = []
    for i in range(16):
        p = 1
        for j in range(16):
            if i != j:
                p = gf32_mul(p, ws0[i] ^ ws0[j])
        lam0.append(gf32_inv(p))
    wp0 = [[1] * 9 for _ in range(16)]
    for u in range(16):
        for k in range(1, 9):
            wp0[u][k] = gf32_mul(wp0[u][k - 1], ws0[u])
    M_ref = [[0] * 36 for _ in range(36)]
    for u in range(16):
        for v in range(16):
            if L[u][v] == 0:
                continue
            d = ws0[u] ^ ws0[v]
            d3 = gf32_mul(gf32_mul(d, d), d)
            wt = gf32_mul(gf32_mul(lam0[u], lam0[v]), d3)
            for ri, (i1, j1) in enumerate(PAIRS_36):
                v1 = gf32_mul(wt, gf32_mul(wp0[u][i1], wp0[v][j1]))
                for ci, (i2, j2) in enumerate(PAIRS_36):
                    M_ref[ri][ci] ^= gf32_mul(v1, gf32_mul(wp0[v][i2], wp0[u][j2]))
    if M_fast != M_ref:
        fail("Fast GF(32) 36x36 builder mismatched reference definition")
    dt = fmt_elapsed_ns(time.monotonic_ns() - t0)
    print(f"  PASS: fields, Laurent, 36x36/38x38/50x50 (det38={hex(d38)}, det50={hex(d50)}), switching & reversal ({dt})", flush=True)


# =============================================================================
# Sections 1.1 - 1.3: Double-Border (g_1, g_2) 1-Coalesce + 1-Peel & H_8 Criterion
# =============================================================================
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


def is_H8_win_13(a, b, c, d):
    s = sort4(a, b, c, d)
    return s[3] <= 5 and s[0] + s[1] >= 3


def verify_section_1():
    t0 = time.monotonic_ns()
    print("[Section 1.1-1.3] Double-border 1-Coalesce + 1-Peel -> Prop. 4.2 N=13 (7,3) & H_8 criterion...", flush=True)
    rng = random.Random(169411)

    # 1.1: Exact eps^{-10} 1-coalescing of raw 38x38 N^{(g_1, g_2)}_{16, L} on 2 trials
    L1 = random_tournament_mat(rng, 16)
    # Assign (2, 3, 4, 4) atom codes on R = {0..12} for triple (r, p, a) = (13, 14, 15)
    # with T1 = A1 u A3 (size 7) and Tp = A0 u A1 (size 5) so det H_8 != 0.
    atom_codes_13 = [0] * 2 + [1] * 3 + [2] * 4 + [3] * 4
    for u, code in enumerate(atom_codes_13):
        b_r = L1[u][13]
        b_a = b_r ^ (1 if code in (1, 3) else 0)
        b_p = b_r ^ (1 if code in (0, 1) else 0)
        L1[u][15] = b_a
        L1[15][u] = 1 - b_a
        L1[u][14] = b_p
        L1[14][u] = 1 - b_p
    ws15 = sample_range_int(rng, 100, 60000, 15)
    lam15 = lagrange_weights_gf16(ws15)
    wp15 = [[1] * 12 for _ in range(15)]
    for u in range(15):
        for k in range(1, 12):
            wp15[u][k] = gf16_mul(wp15[u][k - 1], ws15[u])
    pairs32 = [(i, j) for i in range(8) for j in range(4)]
    M1_gf = [[0] * 38 for _ in range(38)]
    for p in range(15):
        for q in range(15):
            if L1[p][q] == 0:
                continue
            d = ws15[p] ^ ws15[q]
            d2 = gf16_mul(d, d)
            d3 = gf16_mul(d2, d)
            ll = gf16_mul(lam15[p], lam15[q])
            wt3 = gf16_mul(ll, d3)
            wt2 = gf16_mul(ll, gf16_mul(d2, gf16_mul(ws15[q] ^ ws15[14], ws15[p] ^ ws15[13])))
            for ri, (i1, j1) in enumerate(pairs32):
                v1 = gf16_mul(wt3, gf16_mul(wp15[p][i1], wp15[q][j1]))
                for ci, (i2, j2) in enumerate(pairs32):
                    M1_gf[ri][ci] ^= gf16_mul(v1, gf16_mul(wp15[q][i2], wp15[p][j2]))
                v2 = gf16_mul(wt2, gf16_mul(wp15[p][i1], wp15[q][j1]))
                M1_gf[ri][32] ^= v2
                M1_gf[32][ri] ^= v2
    T1 = [u for u in range(15) if u != 13 and L1[u][15] != L1[u][13]]
    for u in T1:
        d = ws15[u] ^ ws15[13]
        d2 = gf16_mul(d, d)
        d3 = gf16_mul(d2, d)
        wt3 = gf16_mul(lam15[u], d3)
        wt2 = gf16_mul(lam15[u], d2)
        for ri, (i1, j1) in enumerate(pairs32):
            b3 = gf16_mul(wt3, wp15[13][j1])
            for m in range(4):
                val = gf16_mul(b3, wp15[u][i1 + m])
                M1_gf[ri][33 + m] ^= val
                M1_gf[33 + m][ri] ^= val
            vm = gf16_mul(wt2, gf16_mul(wp15[u][i1], wp15[13][j1]))
            M1_gf[ri][37] ^= vm
            M1_gf[37][ri] ^= vm
    dM1_gf = gf16_det(M1_gf)
    if dM1_gf == 0:
        fail("Seeded M^{(1)}_{38, L1} was singular")

    s1_leads = []
    for alp in (37, 73):
        rp = 6
        ws_lp = [l_const(x, 0) for x in ws15] + [(0, [ws15[13], alp], None)]
        lam_lp = []
        for p in range(16):
            pr = l_const(1, 0)
            for q in range(16):
                if p != q:
                    pr = l_mul(pr, l_add(ws_lp[p], ws_lp[q]), rel_prec=rp)
            lam_lp.append(l_inv(pr, rel_prec=rp))
        pw_lp = [[l_const(1, 0)] for _ in range(16)]
        for p in range(16):
            for _ in range(13):
                pw_lp[p].append(l_mul(pw_lp[p][-1], ws_lp[p], rel_prec=rp))
        M38 = [[None] * 38 for _ in range(38)]
        for p in range(16):
            for q in range(16):
                if L1[p][q] == 0:
                    continue
                d = l_add(ws_lp[p], ws_lp[q])
                d2 = l_mul(d, d, rel_prec=rp)
                d3 = l_mul(d2, d, rel_prec=rp)
                ll = l_mul(lam_lp[p], lam_lp[q], rel_prec=rp)
                wt3 = l_mul(ll, d3, rel_prec=rp)
                wt2 = l_mul(ll, d2, rel_prec=rp)
                g1_qp = l_mul(
                    l_mul(l_add(ws_lp[q], ws_lp[15]), l_add(ws_lp[q], ws_lp[14]), rel_prec=rp),
                    l_add(ws_lp[p], ws_lp[13]),
                    rel_prec=rp,
                )
                wt2_g1 = l_mul(wt2, g1_qp, rel_prec=rp)
                for ri, (i1, j1) in enumerate(PAIRS_36):
                    v1 = l_mul(wt3, l_mul(pw_lp[p][i1], pw_lp[q][j1], rel_prec=rp), rel_prec=rp)
                    for ci, (i2, j2) in enumerate(PAIRS_36):
                        M38[ri][ci] = l_add(M38[ri][ci], l_mul(v1, l_mul(pw_lp[q][i2], pw_lp[p][j2], rel_prec=rp), rel_prec=rp))
                    v2_1 = l_mul(wt2_g1, l_mul(pw_lp[p][i1], pw_lp[q][j1], rel_prec=rp), rel_prec=rp)
                    M38[ri][36] = l_add(M38[ri][36], v2_1)
                    M38[36][ri] = M38[ri][36]
                    v2_2 = l_mul(wt2, l_mul(pw_lp[p][i1], pw_lp[q][j1], rel_prec=rp), rel_prec=rp)
                    M38[ri][37] = l_add(M38[ri][37], v2_2)
                    M38[37][ri] = M38[ri][37]
        d_coal = l_det(M38, rel_prec=rp)
        pred1 = gf16_mul(gf16_pow(gf16_mul(lam15[13], gf16_inv(alp)), 10), dM1_gf)
        if d_coal is None or d_coal[0] != -10 or d_coal[1][0] != pred1:
            fail(f"Prop. 5.9 Step 1 (1-coalesce) mismatch for alp={alp}: got {d_coal}, expected eps^-10 * {hex(pred1)}")
        s1_leads.append(hex(pred1))

    # 1.2: Exact two-scale 1-peel factorization on 2 independent L|_R (t^{-52} in transformed basis)
    L2 = [r[:] for r in L1]
    for i in range(13):
        for j in range(i + 1, 13):
            b = rng.randrange(2)
            L2[i][j] = b
            L2[j][i] = 1 - b
    wR13 = ws15[:13]
    lamR13 = lagrange_weights_gf16(wR13)
    wp13 = [[1] * 13 for _ in range(13)]
    for u in range(13):
        for e in range(1, 13):
            wp13[u][e] = gf16_mul(wp13[u][e - 1], wR13[u])
    T1_R = [u for u in range(13) if L1[u][15] != L1[u][13]]
    Tp_R = [u for u in range(13) if L1[u][14] != L1[u][13]]
    H8_gf = [[0] * 8 for _ in range(8)]
    for u in T1_R:
        for i in range(8):
            for m in range(5):
                H8_gf[i][m] ^= gf16_mul(lamR13[u], wp13[u][i + m])
    for u in Tp_R:
        for i in range(8):
            for m in range(3):
                H8_gf[i][5 + m] ^= gf16_mul(lamR13[u], wp13[u][i + m])
    dH8_gf = gf16_det(H8_gf)
    if dH8_gf == 0:
        fail("Seeded H_8 was singular")
    ar, ap = 13, 29

    def eval_M1_two_scale(L, rp=22):
        w = [l_const(x, 0) for x in wR13] + [l_const(ar, -2), l_const(ap, -1)]
        lam = []
        for p in range(15):
            pr = l_const(1, 0)
            for q in range(15):
                if p != q:
                    pr = l_mul(pr, l_add(w[p], w[q]), rel_prec=rp)
            lam.append(l_inv(pr, rel_prec=rp))
        pw = [[l_const(1, 0)] for _ in range(15)]
        for p in range(15):
            for _ in range(12):
                pw[p].append(l_mul(pw[p][-1], w[p], rel_prec=rp))
        xp = [l_add(w[u], w[14]) for u in range(15)]
        yr = [l_add(w[u], w[13]) for u in range(15)]
        basis = []
        for i in range(7):
            for j in range(3):
                basis.append((
                    [l_mul(xp[u], pw[u][i], rel_prec=rp) for u in range(15)],
                    [l_mul(yr[u], pw[u][j], rel_prec=rp) for u in range(15)],
                ))
        for j in range(3):
            basis.append(([pw[u][7] for u in range(15)], [l_mul(yr[u], pw[u][j], rel_prec=rp) for u in range(15)]))
        for i in range(8):
            basis.append(([pw[u][i] for u in range(15)], [pw[u][3] for u in range(15)]))
        M = [[None] * 38 for _ in range(38)]
        for p in range(15):
            for q in range(15):
                if L[p][q] == 0:
                    continue
                d = l_add(w[p], w[q])
                d2 = l_mul(d, d, rel_prec=rp)
                d3 = l_mul(d2, d, rel_prec=rp)
                ll = l_mul(lam[p], lam[q], rel_prec=rp)
                wt3 = l_mul(ll, d3, rel_prec=rp)
                wt2 = l_mul(ll, l_mul(d2, l_mul(xp[q], yr[p], rel_prec=rp), rel_prec=rp), rel_prec=rp)
                for ri in range(32):
                    fx1, fy1 = basis[ri]
                    if fx1[p] is None or fy1[q] is None:
                        continue
                    v1 = l_mul(wt3, l_mul(fx1[p], fy1[q], rel_prec=rp), rel_prec=rp)
                    for ci in range(32):
                        fx2, fy2 = basis[ci]
                        if fx2[q] is None or fy2[p] is None:
                            continue
                        M[ri][ci] = l_add(M[ri][ci], l_mul(v1, l_mul(fx2[q], fy2[p], rel_prec=rp), rel_prec=rp))
                    v2 = l_mul(wt2, l_mul(fx1[p], fy1[q], rel_prec=rp), rel_prec=rp)
                    M[ri][32] = l_add(M[ri][32], v2)
                    M[32][ri] = M[ri][32]
        T1_loc = [u for u in range(15) if u != 13 and L[u][15] != L[u][13]]
        for ri in range(32):
            fx1, fy1 = basis[ri]
            if fy1[13] is None:
                continue
            for m in range(4):
                s = None
                for u in T1_loc:
                    if fx1[u] is None:
                        continue
                    d = l_add(w[u], w[13])
                    d3 = l_mul(l_mul(d, d, rel_prec=rp), d, rel_prec=rp)
                    s = l_add(s, l_mul(l_mul(lam[u], d3, rel_prec=rp), l_mul(pw[u][m], l_mul(fx1[u], fy1[13], rel_prec=rp), rel_prec=rp), rel_prec=rp))
                M[ri][33 + m] = s
                M[33 + m][ri] = s
            s = None
            for u in T1_loc:
                if fx1[u] is None:
                    continue
                d = l_add(w[u], w[13])
                d2 = l_mul(d, d, rel_prec=rp)
                s = l_add(s, l_mul(l_mul(lam[u], d2, rel_prec=rp), l_mul(fx1[u], fy1[13], rel_prec=rp), rel_prec=rp))
            M[ri][37] = s
            M[37][ri] = s
        for m in range(4):
            fac = l_inv(pw[13][m + 1], rel_prec=rp)
            for ri in range(38):
                if M[ri][33 + m] is not None:
                    M[ri][37] = l_add(M[ri][37], l_mul(fac, M[ri][33 + m], rel_prec=rp))
                    M[37][ri] = M[ri][37]
        return l_det(M, rel_prec=rp)

    b1 = gf16_det(build_N22_13_gf16([[L1[i][j] for j in range(13)] for i in range(13)], wR13))
    b2 = gf16_det(build_N22_13_gf16([[L2[i][j] for j in range(13)] for i in range(13)], wR13))
    d1 = eval_M1_two_scale(L1)
    d2 = eval_M1_two_scale(L2)
    pred_r = gf16_mul(gf16_mul(gf16_pow(ar, 34), gf16_pow(ap, -16)), gf16_mul(dH8_gf, dH8_gf))
    if d1 is None or d2 is None or d1[0] != -52 or d2[0] != -52:
        fail(f"Prop. 5.9 Step 1 (1-peel) valuation mismatch: {d1}, {d2}")
    if d1[1][0] != gf16_mul(b1, pred_r) or d2[1][0] != gf16_mul(b2, pred_r):
        fail("Prop. 5.9 Step 1 (1-peel) exact factorization mismatch")

    # 1.3: ALL 39 4-part partitions of 13 (9 win / 30 fail) + exact eps^{-9} Hermite-Lagrange on 9/9
    parts39 = []
    for a in range(14):
        for b in range(a, 14 - a):
            for c in range(b, 14 - a - b):
                d = 13 - a - b - c
                if d >= c:
                    parts39.append((a, b, c, d))
    if len(parts39) != 39:
        fail(f"Expected 39 partitions of 13, got {len(parts39)}")
    bips = ({0, 1}, {0, 2}, {0, 3})
    wins9 = []
    for part in parts39:
        codes = [0] * part[0] + [1] * part[1] + [2] * part[2] + [3] * part[3]
        any_win = False
        for i1 in range(3):
            for i2 in range(3):
                if i1 == i2:
                    continue
                S1 = bips[i1]
                Sp = bips[i2]
                H = [[0] * 8 for _ in range(8)]
                for u in range(13):
                    c = codes[u]
                    if c in S1:
                        for i in range(8):
                            for m in range(5):
                                H[i][m] ^= gf16_mul(lamR13[u], wp13[u][i + m])
                    if c in Sp:
                        for i in range(8):
                            for m in range(3):
                                H[i][5 + m] ^= gf16_mul(lamR13[u], wp13[u][i + m])
                if gf16_det(H) != 0:
                    any_win = True
                    break
            if any_win:
                break
        if any_win != is_H8_win_13(part[0], part[1], part[2], part[3]):
            fail(f"H_8 partition mismatch on {part}: any_win={any_win}")
        if any_win:
            wins9.append(part)
    if len(wins9) != 9:
        fail(f"Expected 9 winning partitions of 13, got {len(wins9)}")

    zs = [101, 211, 307]
    wu = [401, 503, 607, 709]
    ys = sample_range_int(rng, 1000, 60000, 9)
    V3 = gf16_mul(zs[0] ^ zs[1], gf16_mul(zs[0] ^ zs[2], zs[1] ^ zs[2]))
    V3_2_inv = gf16_inv(gf16_mul(V3, V3))
    lam_U4 = lagrange_weights_gf16(wu)
    hl_leads = []
    for part in wins9:
        if part[1] <= 3:
            u_counts = [0, 0, 2, 2]
            S1 = {1, 3}
            Sp = {0, 1}
        else:
            u_counts = [0, 1, 1, 2]
            S1 = {0, 3}
            Sp = {0, 1}
        rem = [part[a] - u_counts[a] for a in range(4)]
        if max(rem) > 3 or min(rem) < 0 or sum(rem) != 9:
            fail(f"Invalid U_4 removal for {part}: rem={rem}")
        clusters = []
        for _ in range(3):
            top3 = sorted(range(4), key=lambda a: (-rem[a], a))[:3]
            for a in top3:
                rem[a] -= 1
                if rem[a] < 0:
                    fail(f"Rainbow packing failed for {part}")
            clusters.append(top3)
        u_atoms = []
        for a in range(4):
            u_atoms.extend([a] * u_counts[a])
        ws_lp = []
        atom_of = []
        for k in range(3):
            for j in range(3):
                ws_lp.append((0, [zs[k], ys[3 * k + j]], None))
                atom_of.append(clusters[k][j])
        for j in range(4):
            ws_lp.append(l_const(wu[j], 0))
            atom_of.append(u_atoms[j])
        if tuple(atom_of.count(a) for a in range(4)) != part:
            fail(f"Atom counts mismatch for {part}")
        rp = 16
        lam = []
        for i in range(13):
            pr = l_const(1, 0)
            for j in range(13):
                if i != j:
                    pr = l_mul(pr, l_add(ws_lp[i], ws_lp[j]), rel_prec=rp)
            lam.append(l_inv(pr, rel_prec=rp))
        H8_lp = [[None] * 8 for _ in range(8)]
        for qi in range(13):
            code = atom_of[qi]
            pw = [lam[qi]]
            for _ in range(12):
                pw.append(l_mul(pw[-1], ws_lp[qi], rel_prec=rp))
            if code in S1:
                for i in range(8):
                    for m in range(5):
                        H8_lp[i][m] = l_add(H8_lp[i][m], pw[i + m])
            if code in Sp:
                for i in range(8):
                    for m in range(3):
                        H8_lp[i][5 + m] = l_add(H8_lp[i][5 + m], pw[i + m])
        dH = l_det(H8_lp, rel_prec=rp)
        prod_qC = 1
        for k in range(3):
            Dk = 1
            for l in range(3):
                if l != k:
                    Dk = gf16_mul(Dk, zs[k] ^ zs[l])
            Ek = 1
            for u in wu:
                Ek = gf16_mul(Ek, zs[k] ^ u)
            qk = gf16_inv(gf16_mul(Dk, Ek))
            yk = ys[3 * k: 3 * k + 3]
            lam_y = [
                gf16_inv(gf16_mul(yk[0] ^ yk[1], yk[0] ^ yk[2])),
                gf16_inv(gf16_mul(yk[1] ^ yk[0], yk[1] ^ yk[2])),
                gf16_inv(gf16_mul(yk[2] ^ yk[0], yk[2] ^ yk[1])),
            ]
            c00 = c01 = c10 = c11 = 0
            for j in range(3):
                if clusters[k][j] in S1:
                    c00 ^= lam_y[j]
                    c10 ^= gf16_mul(lam_y[j], yk[j])
                if clusters[k][j] in Sp:
                    c01 ^= lam_y[j]
                    c11 ^= gf16_mul(lam_y[j], yk[j])
            detC = gf16_mul(c00, c11) ^ gf16_mul(c01, c10)
            prod_qC = gf16_mul(prod_qC, gf16_mul(gf16_mul(qk, qk), detC))
        t1_u = [j for j in range(4) if u_atoms[j] in S1]
        if len(t1_u) != 2:
            fail(f"Expected 2 U_4 vertices in T_1 for {part}")
        j1, j2 = t1_u
        du = wu[j1] ^ wu[j2]
        det_U4 = gf16_mul(gf16_mul(lam_U4[j1], lam_U4[j2]), gf16_mul(du, du))
        pred_hl = gf16_mul(V3_2_inv, gf16_mul(det_U4, prod_qC))
        if dH is None or dH[0] != -9 or dH[1][0] != pred_hl or pred_hl == 0:
            fail(f"Prop. 5.9 Step 2 Hermite-Lagrange mismatch on {part}: got {dH}, expected eps^-9 * {hex(pred_hl)}")
        hl_leads.append(hex(pred_hl))

    dt = fmt_elapsed_ns(time.monotonic_ns() - t0)
    print(f"  PASS: Step 1a ({s1_leads}), Step 1b (t^-52, r={hex(pred_r)}), Step 2 (39 parts: 9 win / 30 fail, 9/9 eps^-9={hl_leads[0]}) ({dt})", flush=True)


# =============================================================================
# Section 2: Exhaustive Zero-SAT Classification & Direct 36x36 GF(32) Certification
# =============================================================================
PARTS_4 = (
    (2, 2, 3, 6),
    (1, 3, 3, 6),
    (1, 2, 4, 6),
    (0, 3, 4, 6),
)
RANK_OF = {p: i for i, p in enumerate(PARTS_4)}

EXPECTED_C1_LEAVES = 0
EXPECTED_C2_STATS = (
    (353, 0),
    (310, 0),
    (403, 27),
    (421, 40),
)
EXPECTED_TOTAL_C2_NODES = 1487
EXPECTED_TOTAL_LEAVES = 67


def is_H8_free_16(rows):
    for a in range(16):
        ra = rows[a]
        for b in range(a + 1, 16):
            d1 = ra ^ rows[b]
            for c in range(b + 1, 16):
                d2 = ra ^ rows[c]
                mask = ALL16 ^ (1 << a) ^ (1 << b) ^ (1 << c)
                m1 = d1 & mask
                m2 = d2 & mask
                c3 = (m1 & m2).bit_count()
                c1 = m1.bit_count() - c3
                c2 = m2.bit_count() - c3
                c0 = 13 - c1 - c2 - c3
                if is_H8_win_13(c0, c1, c2, c3):
                    return False
    return True


def make_forb_lut(part_idx):
    lut = bytearray(4096)
    for c0 in range(14):
        for c1 in range(14 - c0):
            for c2 in range(14 - c0 - c1):
                c3 = 13 - c0 - c1 - c2
                forb = is_H8_win_13(c0, c1, c2, c3)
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
                    if forb_lut[(base[0] << 8) | (base[1] << 4) | base[2]]:
                        mask |= (1 << cb)
                    base[cb] -= 1
                lut12[(c0 << 8) | (c1 << 4) | c2] = mask
    return lut12


def make_bad11_lut(forb_lut):
    lut11 = [0] * 4096
    for c0 in range(12):
        for c1 in range(12 - c0):
            for c2 in range(12 - c0 - c1):
                c3 = 11 - c0 - c1 - c2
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
                lut11[(c0 << 8) | (c1 << 4) | c2] = mask
    return lut11


def verify_section_2_0():
    t0 = time.monotonic_ns()
    print("[Section 2.0] Exact 4-partition boundary derivation & brute-force cross-checks...", flush=True)
    # Derive exact Case-2 boundary partitions of 13 from Prop. 4.4 (N=15, (9, 3)) (b_3 <= 5, b_0 + b_1 >= 3)
    derived = set()
    for b0 in range(13):
        for b1 in range(b0, 13 - b0):
            for b2 in range(b1, 13 - b0 - b1):
                b3 = 12 - b0 - b1 - b2
                if b3 < b2:
                    continue
                if b3 <= 5 and b0 + b1 >= 3:
                    for i1 in range(4):
                        vec = [b0, b1, b2, b3]
                        vec[i1] += 1
                        s = sort4(vec[0], vec[1], vec[2], vec[3])
                        if not is_H8_win_13(s[0], s[1], s[2], s[3]):
                            derived.add(s)
    if derived != set(PARTS_4):
        fail(f"Derived Case-2 boundary partitions mismatch: {sorted(derived)} != {sorted(PARTS_4)}")

    # Verify reversal + U-switch normalization on 200 random 16-tournaments
    rng = random.Random(169420)
    for _ in range(200):
        L = random_tournament_mat(rng, 16)
        sw0 = [u for u in range(13) if L[13][u] == 0]
        L = seidel_switch_mat(L, sw0)
        codes_before = [(L[14][u] ^ 1) | ((L[15][u] ^ 1) << 1) for u in range(13)]
        t_before = L[13][14] | (L[13][15] << 1) | (L[14][15] << 2)
        L_norm = seidel_switch_mat(reverse_mat(L), list(range(13)))
        for u in range(13):
            if L_norm[13][u] != 1:
                fail("Reversal + U-switch failed to restore 13 -> U")
        codes_after = [(L_norm[14][u] ^ 1) | ((L_norm[15][u] ^ 1) << 1) for u in range(13)]
        t_after = L_norm[13][14] | (L_norm[13][15] << 1) | (L_norm[14][15] << 2)
        if codes_after != codes_before:
            fail("Reversal + U-switch changed exterior atom codes")
        if t_after != (7 ^ t_before):
            fail("Reversal + U-switch failed to send t -> 7 ^ t")

    # Brute-force cross-check of 1-swap and 2-swap LUTs on 500 random 16-tournaments for Part 2 (1, 2, 4, 6)
    part_idx = 2
    part = PARTS_4[part_idx]
    forb_lut = make_forb_lut(part_idx)
    bad12_lut = make_bad12_lut(forb_lut)
    bad11_lut = make_bad11_lut(forb_lut)
    code_of = []
    for code, sz in enumerate(part):
        code_of.extend([code] * sz)
    A_mask = [0, 0, 0, 0]
    for u, c in enumerate(code_of):
        A_mask[c] |= (1 << u)
    rS_U = (ALL13, A_mask[0] | A_mask[2], A_mask[0] | A_mask[1])

    def triple_is_forb_bf(rows, a, b_, c):
        mask = ALL16 ^ (1 << a) ^ (1 << b_) ^ (1 << c)
        m1 = (rows[a] ^ rows[b_]) & mask
        m2 = (rows[a] ^ rows[c]) & mask
        c3 = (m1 & m2).bit_count()
        c1 = m1.bit_count() - c3
        c2 = m2.bit_count() - c3
        c0 = 13 - c1 - c2 - c3
        s = sort4(c0, c1, c2, c3)
        return is_H8_win_13(s[0], s[1], s[2], s[3]) or RANK_OF.get(s, 999) < part_idx

    for _ in range(500):
        L = random_tournament_mat(rng, 16)
        for u in range(13):
            for s in range(3):
                val = (rS_U[s] >> u) & 1
                L[13 + s][u] = val
                L[u][13 + s] = 1 - val
        L[14][15] = 0
        L[15][14] = 1
        rows = mat_to_rows(L)
        u = rng.randrange(13)
        mu = rows[u] & ALL13
        umask = ALL13 ^ (1 << u)
        for a, b_, c in ((1, 2, 0), (0, 2, 1), (0, 1, 2)):
            m1 = (rS_U[a] ^ rS_U[b_]) & umask
            m2 = (rS_U[a] ^ mu) & umask
            c3 = (m1 & m2).bit_count()
            c1 = m1.bit_count() - c3
            c2 = m2.bit_count() - c3
            c0 = 12 - c1 - c2 - c3
            lu_c = 1 - ((rS_U[c] >> u) & 1)
            sc_c = ((L[13 + a][13 + c] ^ lu_c) << 1) | (L[13 + a][13 + c] ^ L[13 + b_][13 + c])
            lut_forb = ((bad12_lut[(c0 << 8) | (c1 << 4) | c2] >> sc_c) & 1) == 1
            bf_forb = triple_is_forb_bf(rows, 13 + a, 13 + b_, u)
            if lut_forb != bf_forb:
                fail("1-swap LUT mismatched brute force")
        u, v = sample_range_int(rng, 0, 13, 2)
        if u > v:
            u, v = v, u
        mu = rows[u] & ALL13
        mv = rows[v] & ALL13
        umask2 = ALL13 ^ (1 << u) ^ (1 << v)
        for a, b_, c in ((0, 1, 2), (1, 0, 2), (2, 0, 1)):
            m1 = (rS_U[a] ^ mu) & umask2
            m2 = (rS_U[a] ^ mv) & umask2
            c3 = (m1 & m2).bit_count()
            c1 = m1.bit_count() - c3
            c2 = m2.bit_count() - c3
            c0 = 11 - c1 - c2 - c3
            cb = ((L[13 + a][13 + b_] ^ (1 - ((rS_U[b_] >> v) & 1))) << 1) | (L[13 + a][13 + b_] ^ (1 - ((rS_U[b_] >> u) & 1)))
            cc = ((L[13 + a][13 + c] ^ (1 - ((rS_U[c] >> v) & 1))) << 1) | (L[13 + a][13 + c] ^ (1 - ((rS_U[c] >> u) & 1)))
            lut_forb = ((bad11_lut[(c0 << 8) | (c1 << 4) | c2] >> ((cb << 2) | cc)) & 1) == 1
            bf_forb = triple_is_forb_bf(rows, 13 + a, u, v)
            if lut_forb != bf_forb:
                fail("2-swap LUT mismatched brute force")

    # Non-vacuity check: T_3[QR_7, QR_7, T_2] is H_8-free and directly certified over GF(32)
    def make_qr7():
        sq = {divmod(x * x, 7)[1] for x in range(1, 7)}
        return [[1 if divmod(j - i, 7)[1] in sq else 0 for j in range(7)] for i in range(7)]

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

    QR7 = make_qr7()
    T2 = [[0, 1], [0, 0]]
    T3 = [[0, 1, 1], [0, 0, 1], [0, 0, 0]]
    rows_qr772 = mat_to_rows(make_blowup(T3, [QR7, QR7, T2]))
    if not is_H8_free_16(rows_qr772):
        fail("Non-vacuity: T_3[QR_7, QR_7, T_2] expected to be H_8-free")
    pt_nv = certify_leaf_36_f32(rows_qr772)

    dt = fmt_elapsed_ns(time.monotonic_ns() - t0)
    print(f"  PASS: 4 exact boundary partitions, 200/200 reversal+U-switch, 500/500 1/2-swap LUT, non-vacuity (T_3[QR_7^2,T_2] cert pt #{pt_nv}) ({dt})", flush=True)


def verify_section_2_1_case1():
    t0 = time.monotonic_ns()
    print("[Section 2.1] Case 1 (T_5[C_3^5] + 1): exhaustive 2^14 = 16,384 scan...", flush=True)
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
    surv = 0
    for m in range(1 << 14):
        m15 = m << 1
        rows = [T15[u] | (0 if ((m15 >> u) & 1) else (1 << 15)) for u in range(15)] + [m15]
        if is_H8_free_16(rows):
            surv += 1
    if surv != EXPECTED_C1_LEAVES:
        fail(f"Case 1 H_8-free count mismatch: got {surv}, expected {EXPECTED_C1_LEAVES}")
    dt = fmt_elapsed_ns(time.monotonic_ns() - t0)
    print(f"  PASS: Case 1 scanned 16,384 / 16,384 extensions -> {surv} H_8-free 16-tournaments ({dt})", flush=True)
    return surv


def verify_section_2_2_case2():
    t0 = time.monotonic_ns()
    print("[Section 2.2] Case 2 (4 ranked boundary partitions) + direct 36x36 GF(32) certification...", flush=True)
    tot_nodes = 0
    tot_leaves = 0
    tot_pts = {}
    for part_idx in range(4):
        tp = time.monotonic_ns()
        part = PARTS_4[part_idx]
        forb_lut = make_forb_lut(part_idx)
        bad12_lut = make_bad12_lut(forb_lut)
        bad11_lut = make_bad11_lut(forb_lut)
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
        rS_U = (ALL13, A_mask[0] | A_mask[2], A_mask[0] | A_mask[1])
        S_mat = tuple(
            ((0, t & 1, (t >> 1) & 1), (1 - (t & 1), 0, 0), (1 - ((t >> 1) & 1), 1, 0))
            for t in range(4)
        )
        rS_16 = tuple(
            tuple(
                rS_U[s] | sum((1 << (13 + s2)) for s2 in range(3) if S_mat[t][s][s2])
                for s in range(3)
            )
            for t in range(4)
        )
        atom_pos = {}
        for code, vs in enumerate(atoms):
            for idx, v in enumerate(vs):
                atom_pos[v] = (code, idx, len(vs))
        doms = []
        for u in range(13):
            code, idx, sz = atom_pos[u]
            f1 = (1 << (u + 1)) if (idx + 1 < sz) else 0
            f0 = (1 << u) | ((1 << (u - 1)) if idx > 0 else 0)
            free_bits = [v for v in range(13) if not (((f1 | f0) >> v) & 1)]
            umask = ALL13 ^ (1 << u)
            swaps = ((1, 2, 0), (0, 2, 1), (0, 1, 2))
            d_ab = [(rS_U[a] ^ rS_U[b_]) & umask for a, b_, c in swaps]
            rSa = [rS_U[a] & umask for a, b_, c in swaps]
            pcs = [x.bit_count() for x in d_ab]
            surv_1 = []
            for a, b_, c in swaps:
                lu_c = 1 - ((rS_U[c] >> u) & 1)
                ct = [((S_mat[t][a][c] ^ lu_c) << 1) | (S_mat[t][a][c] ^ S_mat[t][b_][c]) for t in range(4)]
                surv_1.append([sum((1 << t) for t in range(4) if not ((bi >> ct[t]) & 1)) for bi in range(16)])
            u_to_S0 = sum((1 << (13 + s)) for s in range(3) if not ((rS_U[s] >> u) & 1))
            u_dom = []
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
                    c0 = 12 - c1 - c2 - c3
                    ok4 &= surv_1[si][bad12_lut[(c0 << 8) | (c1 << 4) | c2]]
                    if not ok4:
                        break
                if ok4:
                    u_dom.append((m | u_to_S0, ok4))
            doms.append(u_dom)
        pair_info = [[None] * 13 for _ in range(13)]
        for u in range(13):
            for v in range(u + 1, 13):
                umask = ALL13 ^ (1 << u) ^ (1 << v)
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

        def pok(u, mu16, oku, v, mv16, okv):
            if ((mu16 >> v) & 1) == ((mv16 >> u) & 1):
                return 0
            ok = oku & okv
            if not ok:
                return 0
            if u > v:
                u, mu16, v, mv16 = v, mv16, u, mu16
            mu = mu16 & ALL13
            mv = mv16 & ALL13
            umask, t0_, t1_, t2_ = pair_info[u][v]
            for rSa_, pt in (t0_, t1_, t2_):
                m1 = (rSa_ ^ mu) & umask
                m2 = (rSa_ ^ mv) & umask
                c3 = (m1 & m2).bit_count()
                c1 = m1.bit_count() - c3
                c2 = m2.bit_count() - c3
                c0 = 11 - c1 - c2 - c3
                b11 = bad11_lut[(c0 << 8) | (c1 << 4) | c2]
                if b11 == 0xFFFF:
                    return 0
                if b11:
                    for tb, bm in pt:
                        if (ok & tb) and (b11 & bm):
                            ok ^= tb
                    if not ok:
                        return 0
            return ok

        if all(doms):
            for _ in range(2):
                changed = False
                for u in range(13):
                    for v in range(u + 1, 13):
                        du = doms[u]
                        dv = doms[v]
                        if not du or not dv or len(du) * len(dv) > 400000:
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
                if not changed or any(not d for d in doms):
                    break

        assigned = [-1] * 13
        nodes = 0
        leaves = 0
        ppts = {}
        rS1 = rS_U[1]
        rS2 = rS_U[2]

        def dfs(depth, rem_doms, cur_ok4):
            nonlocal nodes, leaves
            if depth == 13:
                for t in range(4):
                    if not ((cur_ok4 >> t) & 1):
                        continue
                    rows = assigned + list(rS_16[t])
                    if is_H8_free_16(rows):
                        leaves += 1
                        pt_id = certify_leaf_36_f32(rows)
                        ppts[pt_id] = ppts.get(pt_id, 0) + 1
                return
            bu = -1
            blen = 1000000000
            for u in range(13):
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
            avs = [v for v in range(13) if assigned[v] != -1]
            na = len(avs)
            for m16, o_u in rem_doms[bu]:
                nok = cur_ok4 & o_u
                if not nok:
                    continue
                mu = m16 & ALL13
                bad3 = False
                for ia in range(na):
                    v1 = avs[ia]
                    m1_ = assigned[v1] & ALL13
                    for ib in range(ia + 1, na):
                        v2 = avs[ib]
                        m2_ = assigned[v2] & ALL13
                        umask = ALL13 ^ (1 << v1) ^ (1 << v2) ^ (1 << bu)
                        x1 = (m1_ ^ m2_) & umask
                        x2 = (m1_ ^ mu) & umask
                        c3 = (x1 & x2).bit_count()
                        c1 = x1.bit_count() - c3
                        c2 = x2.bit_count() - c3
                        c0 = 10 - c1 - c2 - c3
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
                assigned[bu] = m16
                ndoms = [None] * 13
                dead = False
                for w in range(13):
                    if assigned[w] != -1:
                        continue
                    nd = []
                    for mw, okw in rem_doms[w]:
                        o = pok(bu, m16, nok, w, mw, okw)
                        if o:
                            nd.append((mw, o))
                    if not nd:
                        dead = True
                        break
                    ndoms[w] = nd
                if not dead:
                    dfs(depth + 1, ndoms, nok)
                assigned[bu] = -1

        if all(doms):
            dfs(0, doms, 0x0F)
        exp_n, exp_l = EXPECTED_C2_STATS[part_idx]
        if nodes != exp_n or leaves != exp_l:
            fail(f"Part {part_idx} {part} count mismatch: got ({nodes}, {leaves}), expected ({exp_n}, {exp_l})")
        tot_nodes += nodes
        tot_leaves += leaves
        for k, v in ppts.items():
            tot_pts[k] = tot_pts.get(k, 0) + v
        dtp = fmt_elapsed_ns(time.monotonic_ns() - tp)
        print(f"  Part {part_idx} {str(part):14s}: nodes={nodes:4d}, H_8-free={leaves:2d}/{leaves:2d} GF(32) PASS, pts={ppts} ({dtp})", flush=True)

    if tot_nodes != EXPECTED_TOTAL_C2_NODES:
        fail(f"Total Case 2 nodes mismatch: got {tot_nodes}, expected {EXPECTED_TOTAL_C2_NODES}")
    dt = fmt_elapsed_ns(time.monotonic_ns() - t0)
    print(f"  PASS: Case 2 total nodes={tot_nodes:,d}, H_8-free={tot_leaves}/{tot_leaves} GF(32) certified ({dt})", flush=True)
    return tot_leaves, tot_pts


def main():
    t_start = time.monotonic_ns()
    print("=========================================================================", flush=True)
    print("Standalone Zero-SAT Verifier: Conjecture D at N = 16, (e_1, e_2) = (9, 4)", flush=True)
    print("=========================================================================", flush=True)
    verify_section_0()
    verify_section_1()
    verify_section_2_0()
    c1_leaves = verify_section_2_1_case1()
    c2_leaves, tot_pts = verify_section_2_2_case2()
    grand = c1_leaves + c2_leaves
    if grand != EXPECTED_TOTAL_LEAVES:
        fail(f"Grand total leaves mismatch: got {grand}, expected {EXPECTED_TOTAL_LEAVES}")
    dt_all = fmt_elapsed_ns(time.monotonic_ns() - t_start)
    print("=========================================================================", flush=True)
    print(f"ALL SECTIONS PASSED: {grand} / {grand} H_8-free leaves directly 36x36 GF(32) certified!", flush=True)
    print(f"Eval-point breakdown: {dict(sorted(tot_pts.items()))} | Total wall time: {dt_all}", flush=True)
    print("=========================================================================", flush=True)


if __name__ == "__main__":
    main()
