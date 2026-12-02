"""
Independent verification suite for paper/paper_conjd.tex (Section 4.3, N = 14, (8, 3)):
Complete Proof of Conjecture D at N = 14, (8, 3)
(Zero SAT; Single Explicit F_16 Witness for T_5[C_3^4, T_2]).

Stdlib-only, zero assert statements, strict precision-tracking Laurent
arithmetic over GF(2^16) (GF_POLY = 0x1100B), plus independent GF(16)
(0x13) verification with explicit inverse check B * B^{-1} = I_24.
"""

from itertools import combinations, product
import random
import time


def require(cond, msg):
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def require_tournament(adj, n):
    require(len(adj) == n, f"expected {n} rows, got {len(adj)}")
    for i in range(n):
        require(len(adj[i]) == n, f"row {i} has length {len(adj[i])} != {n}")
        require(adj[i][i] == 0, f"diagonal adj[{i}][{i}] = {adj[i][i]} != 0")
        for j in range(i + 1, n):
            a, b = adj[i][j], adj[j][i]
            require(a in (0, 1) and b in (0, 1) and a + b == 1,
                    f"invalid tournament edge ({i},{j}): {a}, {b}")


# ============================================================================
# 1. Exact GF(2^16) Arithmetic (GF_POLY = 0x1100B)
# ============================================================================

GF_POLY = 0x1100B
GF_EXP = [0] * 131072
GF_LOG = [0] * 65536


def _init_gf216():
    x = 1
    for i in range(65535):
        GF_EXP[i] = x
        GF_EXP[i + 65535] = x
        GF_LOG[x] = i
        x <<= 1
        if x & 0x10000:
            x ^= GF_POLY
    require(x == 1, "GF_POLY 0x1100B failed period 65535 check")
    for p in (3, 5, 17, 257):
        require(GF_EXP[65535 // p] != 1, f"GF_POLY failed primitivity divisor {p}")
    require(len(set(GF_EXP[:65535])) == 65535, "GF_EXP not bijective on nonzero elements")


_init_gf216()


def gf_mul(a, b):
    if a == 0 or b == 0:
        return 0
    return GF_EXP[GF_LOG[a] + GF_LOG[b]]


def gf_inv(a):
    require(a != 0, "division by zero in GF(2^16)")
    return GF_EXP[65535 - GF_LOG[a]]


def gf_div(a, b):
    require(b != 0, "division by zero in GF(2^16)")
    if a == 0:
        return 0
    return GF_EXP[GF_LOG[a] + 65535 - GF_LOG[b]]


def gf_pow(a, e):
    if e == 0:
        return 1
    if a == 0:
        require(e > 0, "0^negative in GF(2^16)")
        return 0
    return GF_EXP[(GF_LOG[a] * e) % 65535]


def gf_det(M):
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
        det = gf_mul(det, pv)
        inv_pv = gf_inv(pv)
        for r in range(col + 1, n):
            f = A[r][col]
            if f != 0:
                m = gf_mul(f, inv_pv)
                row_c = A[col]
                row_r = A[r]
                for c in range(col, n):
                    if row_c[c]:
                        row_r[c] ^= gf_mul(m, row_c[c])
    return det


# ============================================================================
# 2. Strict Precision-Tracking Laurent Series over GF(2^16)
#    Representation: (val, prec, coeffs)
#      - Nonzero series: val < prec, coeffs[0] != 0, 1 <= len(coeffs) <= prec - val
#        (trailing known zeros up to prec may be omitted)
#      - Zero-to-precision ZERO_O(p): (p, p, ())
#    Any unresolved pivot (val >= prec) is rejected with RuntimeError.
# ============================================================================

L_INF = 10**9


def l_zero(prec=L_INF):
    return (prec, prec, ())


def l_const(c, prec=L_INF):
    if c == 0:
        return (prec, prec, ())
    return (0, prec, (c,))


def l_var(e, c=1, prec=L_INF):
    if c == 0:
        return (prec, prec, ())
    return (e, prec, (c,))


def _l_norm(val, prec, coeffs):
    if not coeffs or val >= prec:
        return (prec, prec, ())
    max_len = prec - val
    if len(coeffs) > max_len:
        coeffs = coeffs[:max_len]
    i = 0
    lc = len(coeffs)
    while i < lc and coeffs[i] == 0:
        i += 1
    if i == lc:
        return (prec, prec, ())
    val += i
    if val >= prec:
        return (prec, prec, ())
    return (val, prec, tuple(coeffs[i:]))


def l_add(a, b):
    va, pa, ca = a
    vb, pb, cb = b
    p = min(pa, pb)
    if not ca or va >= p:
        return _l_norm(vb, p, cb)
    if not cb or vb >= p:
        return _l_norm(va, p, ca)
    v = min(va, vb)
    end = min(p, max(va + len(ca), vb + len(cb)))
    out = [0] * (end - v)
    for i, c in enumerate(ca):
        idx = va + i - v
        if idx < len(out):
            out[idx] ^= c
    for i, c in enumerate(cb):
        idx = vb + i - v
        if idx < len(out):
            out[idx] ^= c
    return _l_norm(v, p, out)


def l_mul(a, b, max_terms=40):
    va, pa, ca = a
    vb, pb, cb = b
    if not ca:
        if not cb:
            return (pa + pb, pa + pb, ())
        return (pa + vb, pa + vb, ())
    if not cb:
        return (va + pb, va + pb, ())
    v = va + vb
    p = min(pa + vb, pb + va, v + max_terms)
    L = min(p - v, len(ca) + len(cb) - 1)
    if L <= 0:
        return (p, p, ())
    out = [0] * L
    for i, x in enumerate(ca):
        if x == 0:
            continue
        lim = min(len(cb), L - i)
        for j in range(lim):
            y = cb[j]
            if y:
                out[i + j] ^= gf_mul(x, y)
    return _l_norm(v, p, out)


def l_inv(a, max_terms=40):
    va, pa, ca = a
    require(bool(ca) and va < pa, "Laurent inversion of unresolved/zero series")
    terms = min(pa - va, max_terms)
    c0_inv = gf_inv(ca[0])
    res = [0] * terms
    res[0] = c0_inv
    for k in range(1, terms):
        s = 0
        lim = min(k + 1, len(ca))
        for j in range(1, lim):
            if ca[j] and res[k - j]:
                s ^= gf_mul(ca[j], res[k - j])
        res[k] = gf_mul(s, c0_inv)
    return _l_norm(-va, -va + terms, res)


def l_div(a, b, max_terms=40):
    return l_mul(a, l_inv(b, max_terms=max_terms), max_terms=max_terms)


def l_det(M, max_terms=40):
    """
    Precision-tracking Gaussian elimination determinant over GF(2^16)((t)).
    Rejects any unresolved column or ambiguous pivot (best_v >= min_zero_p) and
    propagates ZERO_O(p) precision through all elimination updates.
    """
    n = len(M)
    A = [row[:] for row in M]
    det = l_const(1)
    for col in range(n):
        best_r = -1
        best_v = L_INF
        min_zero_p = L_INF
        for r in range(col, n):
            vr, pr, cr = A[r][col]
            if cr and vr < pr:
                if vr < best_v:
                    best_v = vr
                    best_r = r
            else:
                if pr < min_zero_p:
                    min_zero_p = pr
        if best_r == -1:
            raise RuntimeError(
                f"l_det unresolved column {col}: all entries ZERO_O(p) with min p={min_zero_p}"
            )
        require(best_v < min_zero_p,
                f"l_det ambiguous pivot at col {col}: best_v={best_v} >= min_zero_p={min_zero_p}")
        if best_r != col:
            A[col], A[best_r] = A[best_r], A[col]
        pv = A[col][col]
        det = l_mul(det, pv, max_terms=max_terms)
        inv_pv = l_inv(pv, max_terms=max_terms)
        for r in range(col + 1, n):
            f = A[r][col]
            m = l_mul(f, inv_pv, max_terms=max_terms)
            row_c = A[col]
            row_r = A[r]
            for c in range(col, n):
                row_r[c] = l_add(row_r[c], l_mul(m, row_c[c], max_terms=max_terms))
    require(bool(det[2]) and det[0] < det[1], f"l_det returned unresolved det {det}")
    return det


# ============================================================================
# 3. Tournament Constructors, Seidel Switching, and Bilinear Form Builders
# ============================================================================

def seidel_switch(adj, S):
    n = len(adj)
    Sset = set(S)
    out = [row[:] for row in adj]
    for i in range(n):
        for j in range(n):
            if i != j:
                out[i][j] = adj[i][j] ^ (1 if i in Sset else 0) ^ (1 if j in Sset else 0)
    return out


def op_tourn(adj):
    n = len(adj)
    return [[0 if i == j else 1 - adj[i][j] for j in range(n)] for i in range(n)]


def swap_verts(adj, u, v):
    n = len(adj)
    p = list(range(n))
    p[u], p[v] = p[v], p[u]
    return [[adj[p[i]][p[j]] for j in range(n)] for i in range(n)]


def make_transitive(n):
    adj = [[1 if i < j else 0 for j in range(n)] for i in range(n)]
    require_tournament(adj, n)
    return adj


def make_circulant_14():
    """Near-regular circulant 14-tournament (not Seidel-equivalent to T14)."""
    n = 14
    adj = [[0] * n for _ in range(n)]
    for i in range(n):
        for d in range(1, 7):
            adj[i][(i + d) % n] = 1
        if i < 7:
            adj[i][i + 7] = 1
    require_tournament(adj, n)
    return adj


def make_random_tournament(n, rng):
    adj = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if rng.randint(0, 1):
                adj[i][j] = 1
            else:
                adj[j][i] = 1
    require_tournament(adj, n)
    return adj


def make_L_star():
    """Canonical L_* = T_5[C_3, C_3, C_3, C_3, T_2] on {0..13}."""
    adj = [[0] * 14 for _ in range(14)]
    blocks = [[0, 1, 2], [3, 4, 5], [6, 7, 8], [9, 10, 11], [12, 13]]
    for bi in range(len(blocks)):
        for bj in range(bi + 1, len(blocks)):
            for u in blocks[bi]:
                for v in blocks[bj]:
                    adj[u][v] = 1
    for blk in blocks[:4]:
        a, b, c = blk
        adj[a][b] = 1
        adj[b][c] = 1
        adj[c][a] = 1
    adj[12][13] = 1
    require_tournament(adj, 14)
    return adj


def lagrange_weights_gf(ws):
    n = len(ws)
    lam = [0] * n
    for i in range(n):
        prod = 1
        wi = ws[i]
        for j in range(n):
            if j != i:
                diff = wi ^ ws[j]
                require(diff != 0, "duplicate weight in lagrange_weights_gf")
                prod = gf_mul(prod, diff)
        lam[i] = gf_inv(prod)
    return lam


def build_B3_gf(adj, ws, d1, d2):
    """Build B^{(3)}_{N, L}|_{P_{d1, d2}} over GF(2^16)."""
    n = len(adj)
    require_tournament(adj, n)
    lam = lagrange_weights_gf(ws)
    basis = [(a, b) for a in range(d1 + 1) for b in range(d2 + 1)]
    dim = len(basis)
    max_p = d1 + d2 + 3
    pows = [[1] * (max_p + 1) for _ in range(n)]
    for i in range(n):
        for k in range(1, max_p + 1):
            pows[i][k] = gf_mul(pows[i][k - 1], ws[i])
    M = [[0] * dim for _ in range(dim)]
    for p in range(n):
        for q in range(n):
            if adj[p][q] == 1:
                wdiff = ws[p] ^ ws[q]
                w3 = gf_mul(wdiff, gf_mul(wdiff, wdiff))
                wt = gf_mul(gf_mul(lam[p], lam[q]), w3)
                for i, (a1, b1) in enumerate(basis):
                    fv = gf_mul(pows[p][a1], pows[q][b1])
                    wf = gf_mul(wt, fv)
                    if wf == 0:
                        continue
                    row_i = M[i]
                    for j, (a2, b2) in enumerate(basis):
                        gv = gf_mul(pows[q][a2], pows[p][b2])
                        row_i[j] ^= gf_mul(wf, gv)
    return M


def build_B1_gf(adj, ws, e1, e2):
    """Build full local-detector form B_{N, L}|_{P_{e1, e2}} over GF(2^16)."""
    n = len(adj)
    require_tournament(adj, n)
    lam = lagrange_weights_gf(ws)
    basis = [(a, b) for a in range(e1 + 1) for b in range(e2 + 1)]
    dim = len(basis)
    max_p = e1 + e2 + 1
    pows = [[1] * (max_p + 1) for _ in range(n)]
    for i in range(n):
        for k in range(1, max_p + 1):
            pows[i][k] = gf_mul(pows[i][k - 1], ws[i])
    M = [[0] * dim for _ in range(dim)]
    for p in range(n):
        for q in range(n):
            if adj[p][q] == 1:
                wt = gf_mul(gf_mul(lam[p], lam[q]), ws[p] ^ ws[q])
                for i, (a1, b1) in enumerate(basis):
                    fv = gf_mul(pows[p][a1], pows[q][b1])
                    wf = gf_mul(wt, fv)
                    if wf == 0:
                        continue
                    row_i = M[i]
                    for j, (a2, b2) in enumerate(basis):
                        gv = gf_mul(pows[q][a2], pows[p][b2])
                        row_i[j] ^= gf_mul(wf, gv)
    return M


def build_H_23_gf(adj, S, ws):
    """Build 6x6 border matrix H^{(2, 3)}_S = [H_3(T_{a1}) | H_3(T_{a2})] on R = V \\ S."""
    r, a1, a2 = S
    n = len(adj)
    R = [u for u in range(n) if u not in S]
    ws_R = [ws[u] for u in R]
    lam_R = lagrange_weights_gf(ws_R)
    H = [[0] * 6 for _ in range(6)]
    for idx_u, u in enumerate(R):
        wu = ws[u]
        lu = lam_R[idx_u]
        pows = [1] * 9
        for k in range(1, 9):
            pows[k] = gf_mul(pows[k - 1], wu)
        e1 = adj[u][a1] ^ adj[u][r]
        e2 = adj[u][a2] ^ adj[u][r]
        for row in range(6):
            if e1:
                for m in range(3):
                    H[row][m] ^= gf_mul(lu, pows[row + m])
            if e2:
                for m in range(3):
                    H[row][3 + m] ^= gf_mul(lu, pows[row + m])
    return H


def build_M2_laurent(adj, S, ws_R_map, alpha_r, max_terms=36):
    """
    Build the exact 24x24 coalesced matrix M^{(2)}_{14, L} on P_{5, 2} + K^6
    as Laurent series in t = tau^{-1} with w_r = alpha_r * t^{-1} and fixed w_u (u in R).
    """
    r, a1, a2 = S
    n = len(adj)
    require(n == 14, "build_M2_laurent expects N=14")
    R = [u for u in range(n) if u not in S]
    # Basis: 18 bulk functions (a, b) in {0..5}x{0..2}, then 6 borders (k in {0,1}, m in {0,1,2})
    bulk = [(a, b) for a in range(6) for b in range(3)]
    dim = 24
    # U = R U {r} (12 vertices)
    U = R + [r]
    wL = {u: l_const(ws_R_map[u]) for u in R}
    wL[r] = l_var(-1, alpha_r)

    # Lagrange weights lambda_p^{(U)} in Laurent series
    lamL = {}
    for p in U:
        prod = l_const(1)
        for q in U:
            if q != p:
                prod = l_mul(prod, l_add(wL[p], wL[q]), max_terms=max_terms)
        lamL[p] = l_inv(prod, max_terms=max_terms)

    # Powers of w_p for p in U
    pows = {}
    for p in U:
        arr = [l_const(1)]
        for _ in range(1, 10):
            arr.append(l_mul(arr[-1], wL[p], max_terms=max_terms))
        pows[p] = arr

    M = [[l_zero() for _ in range(dim)] for _ in range(dim)]

    # 1. Bulk-Bulk block (18x18): B^{(3)}_{U, L|_U} on P_{5, 2}
    for p in U:
        for q in U:
            if p != q and adj[p][q] == 1:
                wd = l_add(wL[p], wL[q])
                w3 = l_mul(wd, l_mul(wd, wd, max_terms=max_terms), max_terms=max_terms)
                wt = l_mul(l_mul(lamL[p], lamL[q], max_terms=max_terms), w3, max_terms=max_terms)
                for i, (a1b, b1b) in enumerate(bulk):
                    fv = l_mul(pows[p][a1b], pows[q][b1b], max_terms=max_terms)
                    wf = l_mul(wt, fv, max_terms=max_terms)
                    for j, (a2b, b2b) in enumerate(bulk):
                        gv = l_mul(pows[q][a2b], pows[p][b2b], max_terms=max_terms)
                        M[i][j] = l_add(M[i][j], l_mul(wf, gv, max_terms=max_terms))

    # 2. Bulk-Border & Border-Bulk blocks (18x6 and 6x18) from Theorem 2.5(a):
    #    Border (k, m) pairs with bulk F(X, Y) = X^a Y^b via
    #    sum_{u in T_{a_k}} lambda_u^{(U)} (w_u + w_r)^3 w_u^{a+m} w_r^b.
    a_targets = [a1, a2]
    for k, ak in enumerate(a_targets):
        T_ak = [u for u in R if adj[u][ak] != adj[u][r]]
        for i, (a_idx, b_idx) in enumerate(bulk):
            wrb = pows[r][b_idx]
            for m in range(3):
                col = 18 + 3 * k + m
                s = l_zero()
                for u in T_ak:
                    wd = l_add(wL[u], wL[r])
                    w3 = l_mul(wd, l_mul(wd, wd, max_terms=max_terms), max_terms=max_terms)
                    term = l_mul(lamL[u], w3, max_terms=max_terms)
                    term = l_mul(term, pows[u][a_idx + m], max_terms=max_terms)
                    s = l_add(s, term)
                val = l_mul(s, wrb, max_terms=max_terms)
                M[i][col] = val
                M[col][i] = val
    return M


def phi3_triple(adj, S):
    r, a1, a2 = S
    cnt = [0, 0, 0, 0]
    for u in range(len(adj)):
        if u in S:
            continue
        b1 = adj[u][a1] ^ adj[u][r]
        b2 = adj[u][a2] ^ adj[u][r]
        cnt[(b1 << 1) | b2] += 1
    return sum(min(c, 3) for c in cnt), tuple(sorted(cnt))


# ============================================================================
# 4. Independent GF(16) Arithmetic (F_2[alpha] / (alpha^4 + alpha + 1), 0x13)
# ============================================================================

F16_POLY = 0x13


def f16_mul(a, b):
    res = 0
    for _ in range(4):
        if b & 1:
            res ^= a
        a <<= 1
        if a & 0x10:
            a ^= F16_POLY
        b >>= 1
    return res


def f16_inv(a):
    require(1 <= a <= 15, f"invalid nonzero GF(16) element {a}")
    # a^14 = a^{-1} in GF(16)*
    x = 1
    for _ in range(14):
        x = f16_mul(x, a)
    require(f16_mul(a, x) == 1, "f16_inv check failed")
    return x


def f16_det_and_inv(M):
    """Compute det(M) and explicit M^{-1} in GF(16) via Gauss-Jordan."""
    n = len(M)
    A = [row[:] + [1 if i == j else 0 for j in range(n)] for i, row in enumerate(M)]
    det = 1
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv == -1:
            return 0, None
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        det = f16_mul(det, pv)
        inv_pv = f16_inv(pv)
        A[col] = [f16_mul(v, inv_pv) for v in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                f = A[r][col]
                A[r] = [A[r][c] ^ f16_mul(f, A[col][c]) for c in range(2 * n)]
    invM = [row[n:] for row in A]
    return det, invM


def build_B3_f16(adj, ws, d1, d2):
    """Build B^{(3)}_{N, L}|_{P_{d1, d2}} directly over GF(16)."""
    n = len(adj)
    require_tournament(adj, n)
    lam = [0] * n
    for i in range(n):
        prod = 1
        for j in range(n):
            if j != i:
                diff = ws[i] ^ ws[j]
                require(diff != 0, "duplicate weight in GF(16)")
                prod = f16_mul(prod, diff)
        lam[i] = f16_inv(prod)
    basis = [(a, b) for a in range(d1 + 1) for b in range(d2 + 1)]
    dim = len(basis)
    max_p = d1 + d2 + 3
    pows = [[1] * (max_p + 1) for _ in range(n)]
    for i in range(n):
        for k in range(1, max_p + 1):
            pows[i][k] = f16_mul(pows[i][k - 1], ws[i])
    M = [[0] * dim for _ in range(dim)]
    for p in range(n):
        for q in range(n):
            if adj[p][q] == 1:
                wd = ws[p] ^ ws[q]
                w3 = f16_mul(wd, f16_mul(wd, wd))
                wt = f16_mul(f16_mul(lam[p], lam[q]), w3)
                for i, (a1, b1) in enumerate(basis):
                    wf = f16_mul(wt, f16_mul(pows[p][a1], pows[q][b1]))
                    if wf == 0:
                        continue
                    row_i = M[i]
                    for j, (a2, b2) in enumerate(basis):
                        row_i[j] ^= f16_mul(wf, f16_mul(pows[q][a2], pows[p][b2]))
    return M


# ============================================================================
# 5. Verification Sections 0 - 3
# ============================================================================

def run_section_0():
    print("\n=== Section 0: Theorem 2.3 (Exact Seidel-Switching Invariance) & Direct Form Checks ===")
    rng = random.Random(20261400)
    ws = rng.sample(range(1, 65536), 14)

    tours = [
        ("T14", make_transitive(14)),
        ("Circ14", make_circulant_14()),
        ("L_star", make_L_star()),
        ("Rand14_a", make_random_tournament(14, rng)),
        ("Rand14_b", make_random_tournament(14, rng)),
    ]
    for name, adj in tours:
        B3 = build_B3_gf(adj, ws, 7, 2)
        require(len(B3) == 24, "B3 dim != 24")
        # Symmetry & zero diagonal
        for i in range(24):
            require(B3[i][i] == 0, f"{name}: B3 diagonal nonzero")
            for j in range(i + 1, 24):
                require(B3[i][j] == B3[j][i], f"{name}: B3 not symmetric")
        d3 = gf_det(B3)
        require(d3 != 0, f"{name}: det B3 == 0")

        # Full 36x36 B_{14, L}|_{P_{8, 3}}
        B1 = build_B1_gf(adj, ws, 8, 3)
        require(len(B1) == 36, "B1 dim != 36")
        d1 = gf_det(B1)
        require(d1 != 0, f"{name}: det B1 == 0")

        # Entry-for-entry Seidel-switching invariance across 3 random subsets
        for trial in range(3):
            S = [v for v in range(14) if rng.randint(0, 1)]
            adj_sw = seidel_switch(adj, S)
            require_tournament(adj_sw, 14)
            B3_sw = build_B3_gf(adj_sw, ws, 7, 2)
            require(B3_sw == B3, f"{name} trial {trial}: Seidel switching altered B3!")
        print(f"  [PASS] {name:10s}: det(B3_24)={d3:#06x}, det(B1_36)={d1:#06x}, "
              f"exact Seidel invariance on 3 random switchings")


def run_section_1():
    print("\n=== Section 1: Proposition 4.3, Step 1 (Zero-Peel tau^{-24} Limit & All 364 Partitions) ===")
    rng = random.Random(20261401)
    ws = rng.sample(range(1, 65536), 14)
    alpha_r = rng.randint(1, 65535)

    # 1a. Verify exact tau^{-24} factorization on winning triples of T14 and Rand14
    T14 = make_transitive(14)
    R14 = make_random_tournament(14, rng)
    # Pick winning triples with Phi_3 >= 9
    tests = [
        ("T14_win", T14, (2, 7, 12)),
        ("Rand14_win", R14, None),
    ]
    for name, adj, S in tests:
        if S is None:
            for cand in combinations(range(14), 3):
                if phi3_triple(adj, cand)[0] >= 9:
                    S = cand
                    break
        p, srt = phi3_triple(adj, S)
        require(p >= 9, f"{name}: chosen triple {S} has phi3={p} < 9")
        R = [u for u in range(14) if u not in S]
        ws_R_map = {u: ws[u] for u in R}
        M = build_M2_laurent(adj, S, ws_R_map, alpha_r, max_terms=36)
        detM = l_det(M, max_terms=36)
        # Predict: val = -24 (since t = tau^{-1}, tau^{+24} = t^{-24}),
        # coeff = alpha_r^24 * (det H^{(2,3)}_S)^2 * det B^{(3)}_{11, L|_R}|_{P_{5,1}}
        H = build_H_23_gf(adj, S, ws)
        detH = gf_det(H)
        require(detH != 0, f"{name}: det H == 0")
        adj_R = [[adj[u][v] for v in R] for u in R]
        ws_R = [ws[u] for u in R]
        detB11 = gf_det(build_B3_gf(adj_R, ws_R, 5, 1))
        require(detB11 != 0, f"{name}: det B11 == 0")
        pred = gf_mul(gf_pow(alpha_r, 24), gf_mul(gf_mul(detH, detH), detB11))
        require(detM[0] == -24, f"{name}: expected val -24, got {detM[0]}")
        require(detM[2][0] == pred, f"{name}: leading coeff {detM[2][0]} != pred {pred}")
        print(f"  [PASS] {name:10s} S={S} part={srt} (Phi_3={p}): "
              f"val={detM[0]}, coeff={detM[2][0]:#06x} == pred")

    # 1b. Exhaustive check of ALL 364 4-compositions of 11 for det H^{(2,3)}_S != 0 <=> Phi_3 >= 9
    ws_11 = rng.sample(range(1, 65536), 14)
    total_comp = 0
    win_comp = 0
    for c0 in range(12):
        for c1 in range(12 - c0):
            for c2 in range(12 - c0 - c1):
                c3 = 11 - c0 - c1 - c2
                total_comp += 1
                # Build 14-tournament where S = (0, 1, 2) has atom sizes (c0, c1, c2, c3)
                adj = make_transitive(14)
                # Set edges from u in R = 3..13 to {0, 1, 2}
                idx = 3
                for pat_idx, sz in enumerate((c0, c1, c2, c3)):
                    b1 = (pat_idx >> 1) & 1
                    b2 = pat_idx & 1
                    for _ in range(sz):
                        u = idx
                        idx += 1
                        adj[u][0] = 0; adj[0][u] = 1
                        adj[u][1] = b1; adj[1][u] = 1 - b1
                        adj[u][2] = b2; adj[2][u] = 1 - b2
                p, _ = phi3_triple(adj, (0, 1, 2))
                detH = gf_det(build_H_23_gf(adj, (0, 1, 2), ws_11))
                expected_nz = (p >= 9)
                require((detH != 0) == expected_nz,
                        f"composition {(c0,c1,c2,c3)}: phi3={p}, detH={detH}")
                if expected_nz:
                    win_comp += 1
    require(total_comp == 364, f"expected 364 compositions, got {total_comp}")
    print(f"  [PASS] All {total_comp} 4-compositions of 11 verified: "
          f"det(H^(2,3)_S) != 0 <=> Phi_3 >= 9 ({win_comp} winning, 0 mismatches)")


def run_section_2():
    print("\n=== Section 2: Proposition 4.3, Step 2 (Facts F1/F2/F4, Involution rho, Steps A-C & Substep C4) ===")

    # 2a. Exhaustive Facts (F1), (F2) over all 1,024 5-tournaments, and (F4) over all 64 4-tournaments
    edges5 = list(combinations(range(5), 2))
    allowed_no3 = {(2, 2, 2, 2, 2), (0, 2, 2, 2, 4), (1, 1, 2, 2, 4)}
    for mask in range(1 << 10):
        indeg = [0] * 5
        for idx, (u, v) in enumerate(edges5):
            if (mask >> idx) & 1:
                indeg[v] += 1
            else:
                indeg[u] += 1
        require(any(d in (1, 2) for d in indeg), f"F1a failed on {indeg}")
        require(any(d in (2, 3) for d in indeg), f"F1b failed on {indeg}")
        if 3 not in indeg:
            require(tuple(sorted(indeg)) in allowed_no3, f"F2 failed on {indeg}")

    edges4 = list(combinations(range(4), 2))
    allowed_4 = {(0, 1, 2, 3), (0, 2, 2, 2), (1, 1, 1, 3), (1, 1, 2, 2)}
    for mask in range(1 << 6):
        indeg = [0] * 4
        for idx, (u, v) in enumerate(edges4):
            if (mask >> idx) & 1:
                indeg[v] += 1
            else:
                indeg[u] += 1
        require(tuple(sorted(indeg)) in allowed_4, f"F4a failed on {indeg}")
        require(sum(1 for d in indeg if d in (1, 2)) >= 2, f"F4b failed on {indeg}")
    print("  [PASS] Facts (F1)-(F2) (all 1,024 5-tournaments) & (F4) (all 64 4-tournaments)")

    # 2b. Step A involution rho on all 4 orientations of S0
    for e02, e12 in ((0, 0), (0, 1), (1, 0), (1, 1)):
        adj = [[0] * 14 for _ in range(14)]
        def se(u, v, val):
            adj[u][v] = val
            adj[v][u] = 1 - val
        se(0, 1, 0); se(0, 2, e02); se(1, 2, e12)
        for u in range(3, 14): se(u, 0, 0)
        for u in range(3, 8): se(u, 1, 0); se(u, 2, 0)
        for u in range(8, 12): se(u, 1, 0); se(u, 2, 1)
        se(12, 1, 1); se(12, 2, 0)
        se(13, 1, 1); se(13, 2, 1)
        t = seidel_switch(op_tourn(seidel_switch(swap_verts(adj, 0, 1), [12, 13])), range(3, 14))
        require(all(t[u][0] == 0 for u in range(3, 14)), "rho: 0 not source")
        require(all((t[u][1], t[u][2]) == (0, 0) for u in range(3, 8)), "rho: A00 moved")
        require(all((t[u][1], t[u][2]) == (0, 1) for u in range(8, 12)), "rho: A01 moved")
        require((t[12][1], t[12][2]) == (1, 1) and (t[13][1], t[13][2]) == (1, 0), "rho: b,q not swapped")
        require((t[0][1], t[0][2], t[1][2]) == (0, 1 - e12, 1 - e02), "rho: S0 image wrong")
    print("  [PASS] Step A involution rho verified on all 4 orientations of S_0")

    # 2c. Exact local verification of Steps A, B, and C1 using the exact triple sets in paper/paper_conjd.tex (Section 4.3)
    def make_local(case, s0, d_k, deg_a):
        a = [[0] * 14 for _ in range(14)]
        def se(u, v, val):
            a[u][v] = val
            a[v][u] = 1 - val
        se(0, 1, s0[0]); se(0, 2, s0[1]); se(1, 2, s0[2])
        for u in range(3, 14): se(u, 0, 0)
        for u in range(3, 8): se(u, 1, 0); se(u, 2, 0)
        for u in range(8, 12): se(u, 1, 0); se(u, 2, 1)
        se(12, 1, 1); se(12, 2, 0)
        se(13, 1, 1); se(13, 2, 1 if case == 1 else 0)
        for i, u in enumerate((4, 5, 6, 7)): se(u, 3, 1 if i < d_k else 0)
        for i, u in enumerate((9, 10, 11)): se(u, 8, 1 if i < deg_a else 0)
        return a, se

    T_K = [(0, 1, 3), (0, 2, 3), (1, 2, 3)]
    free_k = [(u, 3) for u in (8, 9, 10, 11, 12, 13)]
    free_all = free_k + [(u, 8) for u in (4, 5, 6, 7, 12, 13)]

    def count_surv(case, s0, d_k, deg_a, triples, free_edges):
        a, se = make_local(case, s0, d_k, deg_a)
        sols = []
        for bits in product((0, 1), repeat=len(free_edges)):
            for (u, v), val in zip(free_edges, bits):
                se(u, v, val)
            if all(phi3_triple(a, S)[0] <= 8 for S in triples):
                sols.append(bits)
        return sols

    # Step A.1 & A.2 (1-swaps on k only)
    for s0, ds in (((0, 0, 1), (1, 2)), ((0, 1, 0), (2, 3))):
        for dk in ds:
            require(len(count_surv(1, s0, dk, 1, T_K, free_k)) == 0, f"Step A {s0} d={dk} survived")
    # Step A.3 (Case 1, (0,1,1))
    for dk, triples in ((2, T_K + [(1, 2, 8), (0, 3, 8), (1, 3, 8)]),
                        (3, T_K + [(1, 2, 8), (1, 3, 8), (2, 3, 8)])):
        for da in (1, 2):
            require(len(count_surv(1, (0, 1, 1), dk, da, triples, free_all)) == 0,
                    f"Step A.3 d={dk} da={da} survived")
    # Step B.1, B.2, B.3
    for s0, ds in (((0, 0, 1), (1, 3)), ((0, 1, 0), (1, 3))):
        for dk in ds:
            require(len(count_surv(2, s0, dk, 1, T_K, free_k)) == 0, f"Step B {s0} d={dk} survived")
    for s0, dk, triples in (
        ((0, 0, 1), 2, T_K + [(1, 2, 8), (0, 3, 8)]),
        ((0, 1, 0), 2, T_K + [(0, 1, 8), (0, 2, 8), (1, 2, 8), (0, 3, 8), (1, 3, 8)]),
        ((0, 0, 0), 1, T_K + [(0, 2, 8), (1, 2, 8), (0, 3, 8), (1, 3, 8)]),
        ((0, 0, 0), 2, T_K + [(0, 2, 8), (1, 2, 8), (0, 3, 8), (1, 3, 8)]),
    ):
        for da in (1, 2):
            require(len(count_surv(2, s0, dk, da, triples, free_all)) == 0,
                    f"Step B {s0} d={dk} da={da} survived")
    # Step C1
    for da in (1, 2):
        require(len(count_surv(2, (0, 1, 1), 3, da, T_K + [(1, 2, 8), (1, 3, 8), (2, 3, 8)], free_all)) == 0,
                f"Step C1 d=3 da={da} survived")
        sols = count_surv(2, (0, 1, 1), 2, da, T_K + [(1, 2, 8), (0, 3, 8)], free_all)
        require(sols == [(1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0)],
                f"Step C1 d=2 da={da} unexpected sols={sols}")
    print("  [PASS] Steps A, B, and C1 exact local forcing verified on all branches (0 leaks)")

    # 2d. Step C2 (C5 and (1,1,2,2,4)), Step C3 (SC4 + 3 forcing chains), Step C4 (Seidel -> L_*)
    a01_types = {
        "T4": [(8, 9), (8, 10), (8, 11), (9, 10), (9, 11), (10, 11)],
        "src->C3": [(8, 9), (8, 10), (8, 11), (9, 10), (10, 11), (11, 9)],
        "C3->sink": [(8, 9), (9, 10), (10, 8), (8, 11), (9, 11), (10, 11)],
        "SC4": [(8, 9), (9, 10), (10, 11), (11, 8), (8, 10), (11, 9)],
    }

    def set_e(a, u, v, val):
        a[u][v] = val
        a[v][u] = 1 - val

    # C5 single triple (0, 3, 5)
    a_c5 = [[0] * 14 for _ in range(14)]
    set_e(a_c5, 0, 1, 0); set_e(a_c5, 0, 2, 1); set_e(a_c5, 1, 2, 1)
    for u in range(3, 14): set_e(a_c5, u, 0, 0)
    for u in range(3, 8): set_e(a_c5, u, 1, 0); set_e(a_c5, u, 2, 0)
    for u in range(8, 12): set_e(a_c5, u, 1, 0); set_e(a_c5, u, 2, 1)
    for u in (12, 13): set_e(a_c5, u, 1, 1); set_e(a_c5, u, 2, 0)
    c5v = [3, 4, 5, 6, 7]
    for i in range(5):
        set_e(a_c5, c5v[i], c5v[(i + 1) % 5], 1)
        set_e(a_c5, c5v[i], c5v[(i + 2) % 5], 1)
    for y in range(8, 12):
        for x in range(3, 8): set_e(a_c5, y, x, 1)
    for x in range(3, 8):
        for b in (12, 13): set_e(a_c5, x, b, 1)
    p_c5, srt_c5 = phi3_triple(a_c5, (0, 3, 5))
    require(p_c5 == 9 and srt_c5 == (1, 2, 3, 5), f"C5 triple (0,3,5) gave {p_c5}, {srt_c5}")

    # (1,1,2,2,4) across all 4 A01 types
    for name, edges_a01 in a01_types.items():
        a2 = [[0] * 14 for _ in range(14)]
        set_e(a2, 0, 1, 0); set_e(a2, 0, 2, 1); set_e(a2, 1, 2, 1)
        for u in range(3, 14): set_e(a2, u, 0, 0)
        for u in range(3, 8): set_e(a2, u, 1, 0); set_e(a2, u, 2, 0)
        for u in range(8, 12): set_e(a2, u, 1, 0); set_e(a2, u, 2, 1)
        for u in (12, 13): set_e(a2, u, 1, 1); set_e(a2, u, 2, 0)
        set_e(a2, 4, 3, 1)
        for x in (5, 6, 7): set_e(a2, 3, x, 1)
        for x, y in edges_a01: set_e(a2, x, y, 1)
        indeg = {y: sum(a2[z][y] for z in range(8, 12) if z != y) for y in range(8, 12)}
        mids = [y for y in range(8, 12) if indeg[y] in (1, 2)]
        mids_1 = [y for y in mids if indeg[y] == 1]
        astar = mids_1[0] if mids_1 else mids[0]
        for y in mids:
            for x in (3, 4, 5, 6, 7, 12, 13): set_e(a2, y, x, 1)
        non_mids = [y for y in range(8, 12) if y not in mids]
        free = [(y, 3) for y in non_mids] + [(b, 3) for b in (12, 13)]
        for bits in product((0, 1), repeat=len(free)):
            for (x, y), val in zip(free, bits): set_e(a2, x, y, val)
            require(phi3_triple(a2, (1, 2, 3))[0] >= 9 or phi3_triple(a2, (1, 3, astar))[0] >= 9,
                    f"C2 (1,1,2,2,4) leaked on A01={name}")

    # Step C3 & C4
    def build_c3_base(name):
        a = [[0] * 14 for _ in range(14)]
        set_e(a, 0, 1, 0); set_e(a, 0, 2, 1); set_e(a, 1, 2, 1)
        for u in range(3, 14): set_e(a, u, 0, 0)
        for u in range(3, 8): set_e(a, u, 1, 0); set_e(a, u, 2, 0)
        for u in range(8, 12): set_e(a, u, 1, 0); set_e(a, u, 2, 1)
        for u in (12, 13): set_e(a, u, 1, 1); set_e(a, u, 2, 0)
        set_e(a, 12, 13, 1)
        for x in (4, 5, 6, 7): set_e(a, 3, x, 1)
        set_e(a, 4, 5, 1); set_e(a, 5, 6, 1); set_e(a, 6, 4, 1)
        for x in (4, 5, 6): set_e(a, x, 7, 1)
        for y in range(8, 12):
            for x in (4, 5, 6): set_e(a, y, x, 1)
        for x in (4, 5, 6):
            for b in (12, 13): set_e(a, x, b, 1)
        for x, y in a01_types[name]: set_e(a, x, y, 1)
        indeg = {y: sum(a[z][y] for z in range(8, 12) if z != y) for y in range(8, 12)}
        mids = [y for y in range(8, 12) if indeg[y] in (1, 2)]
        for y in mids:
            for x in (3, 4, 5, 6, 7, 12, 13): set_e(a, y, x, 1)
        return a, [y for y in range(8, 12) if y not in mids]

    # SC4 killed by single triple (3, 11, 12)
    a_sc4, nonm_sc4 = build_c3_base("SC4")
    require(nonm_sc4 == [], "SC4 should have 0 non-middle vertices")
    for bits in product((0, 1), repeat=4):
        for (x, b), val in zip(((3, 12), (3, 13), (7, 12), (7, 13)), bits):
            set_e(a_sc4, x, b, val)
        require(phi3_triple(a_sc4, (3, 11, 12))[0] >= 9, "SC4 (3,11,12) failed")

    chains = {
        "T4": ([(0, 4, 11), (0, 3, 4), (2, 7, 8), (4, 9, 13), (0, 2, 7)],
               [0, 1, 8], [[9, 10], [2, 3, 11], [4, 5, 6], [1, 7, 12], [0, 8, 13]]),
        "src->C3": ([(1, 3, 9), (2, 7, 8), (4, 9, 13), (0, 2, 7)],
                    [0, 1, 8, 9, 10, 11], [[2, 3], [4, 5, 6], [1, 7, 12], [0, 8, 13], [9, 10, 11]]),
        "C3->sink": ([(0, 4, 11), (0, 3, 4), (4, 8, 12), (4, 7, 8)],
                     [0, 1], [[8, 9, 10], [2, 3, 11], [4, 5, 6], [1, 7, 12], [13, 0]]),
    }
    survivor_reps = {}
    for name, (chain, sw_S, blocks) in chains.items():
        a, nonm = build_c3_base(name)
        free = [(y, x) for y in nonm for x in (3, 7, 12, 13)] + [(x, b) for x in (3, 7) for b in (12, 13)]
        sols = []
        for bits in product((0, 1), repeat=len(free)):
            for (x, y), val in zip(free, bits): set_e(a, x, y, val)
            if all(phi3_triple(a, S)[0] <= 8 for S in chain):
                sols.append([row[:] for row in a])
        require(len(sols) == 1, f"C3 {name}: expected 1 survivor, got {len(sols)}")
        sol = sols[0]
        require_tournament(sol, 14)
        wins = sum(1 for S in combinations(range(14), 3) if phi3_triple(sol, S)[0] >= 9)
        require(wins == 0, f"C3 {name}: unique survivor has {wins} winning triples")
        # Verify Substep C4 Seidel switching isomorphism to T_5[C_3^4, T_2]
        sw = seidel_switch(sol, sw_S)
        require_tournament(sw, 14)
        for bi in range(len(blocks)):
            for bj in range(bi + 1, len(blocks)):
                for u in blocks[bi]:
                    for v in blocks[bj]:
                        require(sw[u][v] == 1, f"C4 {name}: block edge {u}->{v} failed")
        c3_cnt = 0
        for blk in blocks:
            if len(blk) == 3:
                degs = sorted(sum(sw[u][v] for u in blk if u != v) for v in blk)
                require(degs == [1, 1, 1], f"C4 {name}: block {blk} not C3")
                c3_cnt += 1
        require(c3_cnt == 4, f"C4 {name}: expected 4 C3 blocks, got {c3_cnt}")
        survivor_reps[name] = sol
        print(f"  [PASS] C3/C4 {name:8s}: {1 << len(free):4d} -> 1 survivor, 0/364 winning triples, "
              f"Seidel({sw_S}) == T_5[C_3^4, T_2]")

    # Verify canonical L_* has 0/364 winning triples and 50 random 14-tournaments all win
    L_star = make_L_star()
    w_star = sum(1 for S in combinations(range(14), 3) if phi3_triple(L_star, S)[0] >= 9)
    require(w_star == 0, f"L_* should have 0 winning triples, got {w_star}")
    rng = random.Random(20261402)
    min_wins = 364
    for _ in range(50):
        R = make_random_tournament(14, rng)
        w = sum(1 for S in combinations(range(14), 3) if phi3_triple(R, S)[0] >= 9)
        require(w >= 1, "random 14-tournament had 0 winning triples!")
        if w < min_wins:
            min_wins = w
    print(f"  [PASS] Canonical L_* has 0/364 winning triples; 50/50 random 14-tournaments win (min={min_wins}/364)")
    return survivor_reps


def run_section_3(survivor_reps):
    print("\n=== Section 3: Proposition 4.3, Step 3 (Exact GF(16) Certificate for L_* = T_5[C_3^4, T_2]) ===")
    # Verify alpha = 2 is primitive in GF(16) = F_2[alpha]/(alpha^4 + alpha + 1)
    ws = [1]
    for _ in range(13):
        ws.append(f16_mul(ws[-1], 2))
    alpha14 = f16_mul(ws[-1], 2)
    alpha15 = f16_mul(alpha14, 2)
    require(alpha15 == 1 and ws[3] != 1 and ws[5] != 1, "GF(16) primitivity failed")
    require(len(set(ws)) == 14, "GF(16) evaluation points not pairwise distinct")

    L_star = make_L_star()
    B = build_B3_f16(L_star, ws, 7, 2)
    require(len(B) == 24, "B dim != 24")
    for i in range(24):
        require(B[i][i] == 0, "GF(16) B diagonal nonzero")
        for j in range(i + 1, 24):
            require(B[i][j] == B[j][i], "GF(16) B not symmetric")

    detB, invB = f16_det_and_inv(B)
    require(detB == 2, f"expected det(B) = alpha (2) in GF(16), got {detB}")
    require(invB is not None, "invB is None")

    # Direct verification B * invB = I_24 in GF(16)
    for i in range(24):
        for j in range(24):
            s = 0
            for k in range(24):
                s ^= f16_mul(B[i][k], invB[k][j])
            expected = 1 if i == j else 0
            require(s == expected, f"(B * B^-1)[{i}][{j}] = {s} != {expected}")
    print(f"  [PASS] L_* at w_k = alpha^k in GF(16): det(B^(3)_[24x24]) = alpha ({detB}) != 0, "
          f"explicit B * B^(-1) == I_24 verified!")

    # Verify Seidel-switching invariance on 10 random switchings of L_* in GF(16)
    rng = random.Random(20261403)
    for trial in range(10):
        S = [v for v in range(14) if rng.randint(0, 1)]
        L_sw = seidel_switch(L_star, S)
        B_sw = build_B3_f16(L_sw, ws, 7, 2)
        require(B_sw == B, f"GF(16) Seidel invariance failed on trial {trial}")
    print("  [PASS] Exact entry-for-entry Seidel invariance verified on 10 random switchings of L_* in GF(16)")

    # Cross-check all 3 Substep C4 survivors directly in GF(16)
    for name, sol in survivor_reps.items():
        B_rep = build_B3_f16(sol, ws, 7, 2)
        d_rep, _ = f16_det_and_inv(B_rep)
        require(d_rep != 0, f"GF(16) det == 0 on Substep C4 survivor {name}")
        print(f"  [PASS] Substep C4 survivor {name:8s}: det(B^(3)_[24x24]) in GF(16) = {d_rep} != 0")


def main():
    t0 = time.perf_counter()
    print("Verifying Section 4.3 of paper/paper_conjd.tex (Conjecture D at N = 14, (8, 3))...")
    # Precision-propagation self-tests for l_det
    d_t1 = l_det([[l_const(1), l_zero(1)], [l_const(1), l_const(1)]])
    require(d_t1 == (0, 1, (1,)), f"l_det precision-propagation test 1 failed: {d_t1}")
    d_t2 = l_det([[l_const(1), l_const(1)], [l_zero(3), l_const(1)]])
    require(d_t2 == (0, 3, (1,)), f"l_det precision-propagation test 2 failed: {d_t2}")
    d_t3 = l_det([[l_const(1), l_var(1 - L_INF)], [l_zero(L_INF), l_const(1)]])
    require(d_t3 == (0, 1, (1,)), f"l_det sentinel precision test 3 failed: {d_t3}")
    run_section_0()
    run_section_1()
    survivor_reps = run_section_2()
    run_section_3(survivor_reps)
    dt = time.perf_counter() - t0
    print(f"\nALL 4 SECTIONS PASSED in {dt:.2f}s (0 errors).")


if __name__ == "__main__":
    main()
