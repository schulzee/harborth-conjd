"""Standalone finite-field corroboration for paper/paper_conjd.tex (Section 4.2, N = 13, (7, 3)).

Scope (exact):
  The proof in Section 4.2 of paper/paper_conjd.tex is 100% pure mathematics with zero
  computer assistance. This script independently corroborates, over GF(2^16)
  with strict precision-tracking Laurent arithmetic (including ZERO_O tracking
  and unresolved-pivot rejection):
    - Section 0: Direct non-degeneracy of B_{13, L}|_{P_{7,3}} (32x32) and
      symmetry/alternation/non-degeneracy of N_{13, L} (22x22) (Lemma 2.2 & Theorem 2.3).
    - Section 1: Exact eps^-8 1-pair coalescing of N_{13, L} to M^(1)_{13, L}
      (Proposition 4.2, Step 1), exact tau^-4 limit to M^lim_22, and exact z^-32 peeling
      to (det H_mixed_6x6)^2 * det(B^(3)_{10}|_{P_{4,1}}), for
      both v1 not in T_a and v1 in T_a.
    - Section 2: Exact closed-form Hermite-Lagrange eps^-8 pole formula for
      det H_mixed_6x6 across all 7 valid c_3 <= 4 partitions of 10 (Proposition 4.2, Step 2),
      plus verification of Delta_HL on the normalized atom assignment
      T_a^(1) = A_0 cup A_3 (achieved after choosing the bipartition and
      complementing E_a if needed, which leaves H_4 unchanged by Lagrange vanishing).
    - Section 3: Exact corroboration of Proposition 4.2, Step 3: all 4,096 extensions of
      T_4[C_3^4] + v_0 using solely the explicit Subcase 0a/0b triples, all
      1,024 5-tournaments for Facts (F1)-(F2), and winning-triple coverage
      across structured and random 13-tournaments.

Run: python3 -O -W error verify_conjd_n13_73_pure.py
"""
import itertools
import random
import time


def require(cond, msg):
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


# =============================================================================
# GF(2^16) arithmetic: primitive polynomial x^16 + x^12 + x^3 + x + 1 (0x1100B)
# =============================================================================
GF_POLY = 0x1100B
EXP_TBL = [0] * 131072
LOG_TBL = [0] * 65536
_x = 1
for _i in range(65535):
    EXP_TBL[_i] = _x
    LOG_TBL[_x] = _i
    _x <<= 1
    if _x & 0x10000:
        _x ^= GF_POLY
require(_x == 1 and len(set(EXP_TBL[:65535])) == 65535, "GF(2^16) polynomial not primitive")
for _i in range(65535, 131072):
    EXP_TBL[_i] = EXP_TBL[_i - 65535]


def gf_mul(a, b):
    return 0 if (a == 0 or b == 0) else EXP_TBL[LOG_TBL[a] + LOG_TBL[b]]


def gf_inv(a):
    require(a != 0, "division by zero in GF(2^16)")
    return EXP_TBL[65535 - LOG_TBL[a]]


def gf_pow(a, n):
    if n == 0:
        return 1
    if a == 0:
        require(n > 0, "zero to negative power in GF(2^16)")
        return 0
    return EXP_TBL[(LOG_TBL[a] * n) % 65535]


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
        ip = gf_inv(pv)
        for r in range(col + 1, n):
            if A[r][col]:
                fac = gf_mul(A[r][col], ip)
                row_r = A[r]
                row_c = A[col]
                for c in range(col + 1, n):
                    if row_c[c]:
                        row_r[c] ^= gf_mul(fac, row_c[c])
    return det


# =============================================================================
# Strict precision-tracking Laurent series over GF(2^16)
# Representation: (val, coeffs_tuple, prec_end)
#   - Nonzero series: sum_{i=0}^{len-1} coeffs[i] * t^{val + i} + O(t^{prec_end})
#     with coeffs[0] != 0 and val + len(coeffs) <= prec_end.
#   - Exact zero: (INF_VAL, (), INF_VAL).
#   - Truncated zero O(t^P): (P, (), P) with P < INF_VAL.
# =============================================================================
INF_VAL = 10**9
L_ZERO = (INF_VAL, (), INF_VAL)


def l_zero_o(prec_end):
    if prec_end >= INF_VAL:
        return L_ZERO
    return (prec_end, (), prec_end)


def l_norm(val, coeffs, prec_end):
    if prec_end >= INF_VAL:
        # Exact polynomial/series
        i = 0
        n = len(coeffs)
        while i < n and coeffs[i] == 0:
            i += 1
        if i == n:
            return L_ZERO
        j = n
        while j > i and coeffs[j - 1] == 0:
            j -= 1
        return (val + i, tuple(coeffs[i:j]), INF_VAL)
    max_len = prec_end - val
    if max_len <= 0:
        return l_zero_o(prec_end)
    lim = min(len(coeffs), max_len)
    i = 0
    while i < lim and coeffs[i] == 0:
        i += 1
    if i == lim:
        return l_zero_o(prec_end)
    j = lim
    while j > i and coeffs[j - 1] == 0:
        j -= 1
    return (val + i, tuple(coeffs[i:j]), prec_end)


def l_const(a):
    return L_ZERO if a == 0 else (0, (a,), INF_VAL)


def l_add(p, q):
    vp, cp, pp = p
    vq, cq, pq = q
    pe = min(pp, pq)
    if not cp and not cq:
        return l_zero_o(pe)
    if not cp:
        return l_norm(vq, cq, pe)
    if not cq:
        return l_norm(vp, cp, pe)
    v = min(vp, vq)
    hi = max(vp + len(cp), vq + len(cq))
    if pe < INF_VAL:
        hi = min(hi, pe)
    if hi <= v:
        return l_zero_o(pe)
    out = [0] * (hi - v)
    for i, a in enumerate(cp):
        idx = vp - v + i
        if idx < len(out):
            out[idx] ^= a
    for i, a in enumerate(cq):
        idx = vq - v + i
        if idx < len(out):
            out[idx] ^= a
    return l_norm(v, out, pe)


def l_mul(p, q, rel_prec=16):
    vp, cp, pp = p
    vq, cq, pq = q
    if not cp:
        if pp >= INF_VAL:
            return L_ZERO
        if not cq:
            return L_ZERO if pq >= INF_VAL else l_zero_o(pp + pq)
        return l_zero_o(pp + vq)
    if not cq:
        if pq >= INF_VAL:
            return L_ZERO
        return l_zero_o(vp + pq)
    pe_candidates = [INF_VAL]
    if pp < INF_VAL:
        pe_candidates.append(pp + vq)
    if pq < INF_VAL:
        pe_candidates.append(vp + pq)
    pe = min(pe_candidates)
    if pe >= INF_VAL and len(cp) + len(cq) - 1 > rel_prec:
        pe = vp + vq + rel_prec
    max_len = (len(cp) + len(cq) - 1) if pe >= INF_VAL else max(0, pe - (vp + vq))
    if max_len <= 0:
        return l_zero_o(pe)
    out = [0] * max_len
    for i, a in enumerate(cp):
        if a == 0:
            continue
        for j, b in enumerate(cq):
            if i + j < max_len and b:
                out[i + j] ^= gf_mul(a, b)
    return l_norm(vp + vq, out, pe)


def l_inv(p, rel_prec=16):
    vp, cp, pp = p
    require(bool(cp), f"unresolved or zero Laurent inversion: {p}")
    avail = rel_prec if pp >= INF_VAL else min(rel_prec, pp - vp)
    require(avail >= 1, "insufficient precision for Laurent inversion")
    a0 = gf_inv(cp[0])
    out = [a0] + [0] * (avail - 1)
    for k in range(1, avail):
        s = 0
        for i in range(1, min(k + 1, len(cp))):
            if cp[i] and out[k - i]:
                s ^= gf_mul(cp[i], out[k - i])
        out[k] = gf_mul(s, a0)
    return l_norm(-vp, out, -vp + avail)


def l_pow(p, e, rel_prec=16):
    require(e >= 0, "negative exponent in l_pow")
    res = l_const(1)
    base = p
    n = e
    while n > 0:
        if n & 1:
            res = l_mul(res, base, rel_prec)
        n >>= 1
        if n:
            base = l_mul(base, base, rel_prec)
    return res


def l_det(M, rel_prec=16):
    """Exact precision-tracking Gaussian elimination with unresolved-pivot rejection."""
    n = len(M)
    A = [row[:] for row in M]
    det = l_const(1)
    for col in range(n):
        piv = -1
        best_v = INF_VAL
        min_zero_o = INF_VAL
        for r in range(col, n):
            vr, cr, pr = A[r][col]
            if cr:
                if vr < best_v:
                    best_v = vr
                    piv = r
            else:
                if pr < min_zero_o:
                    min_zero_o = pr
        if piv == -1:
            require(min_zero_o >= INF_VAL, f"unresolved ZERO_O column at col={col}: O(t^{min_zero_o})")
            return L_ZERO
        require(min_zero_o > best_v, f"ambiguous pivot at col={col}: best_v={best_v} vs ZERO_O(t^{min_zero_o})")
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        det = l_mul(det, pv, rel_prec)
        ip = l_inv(pv, rel_prec)
        row_c = A[col]
        for r in range(col + 1, n):
            vr, cr, pr = A[r][col]
            if not cr:
                if pr < INF_VAL:
                    # Propagate ZERO_O elimination uncertainty into trailing entries
                    fac_o = l_zero_o(pr - pv[0])
                    for c in range(col + 1, n):
                        if row_c[c][1] or row_c[c][2] < INF_VAL:
                            A[r][c] = l_add(A[r][c], l_mul(fac_o, row_c[c], rel_prec))
                continue
            fac = l_mul(A[r][col], ip, rel_prec)
            A[r][col] = L_ZERO
            for c in range(col + 1, n):
                if row_c[c][1] or row_c[c][2] < INF_VAL:
                    A[r][c] = l_add(A[r][c], l_mul(fac, row_c[c], rel_prec))
    require(bool(det[1]) or det[2] >= INF_VAL, f"unresolved ZERO_O determinant: {det}")
    return det


# =============================================================================
# Tournament constructors and validation
# =============================================================================
def require_tournament(L, name):
    n = len(L)
    for i in range(n):
        require(len(L[i]) == n and L[i][i] == 0, f"{name}: bad diagonal or shape at {i}")
        for j in range(i + 1, n):
            require(L[i][j] in (0, 1) and L[j][i] in (0, 1) and (L[i][j] ^ L[j][i]) == 1,
                    f"{name}: non-tournament entry at ({i},{j})")


def transitive_tournament(n):
    L = [[1 if i < j else 0 for j in range(n)] for i in range(n)]
    require_tournament(L, f"T{n}")
    return L


def cyclic_tournament(n):
    L = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            d = (j - i) % n
            if 2 * d < n or (2 * d == n and i < j):
                L[i][j] = 1
    require_tournament(L, f"C{n}")
    return L


def paley13_tournament():
    # Quadratic residues mod 13: 1, 3, 4, 9, 10, 12 -> wait -1 is QR mod 13!
    # Use a non-symmetric circulant: {1, 2, 3, 5, 6, 9} mod 13 (size 6, disjoint from negatives {12,11,10,8,7,4})!
    S = {1, 2, 3, 5, 6, 9}
    L = [[1 if ((j - i) % 13) in S else 0 for j in range(13)] for i in range(13)]
    require_tournament(L, "Circ13_noncyc")
    return L


def blowup_t4_c3_plus_v0(mask):
    C3 = [[0, 1, 0], [0, 0, 1], [1, 0, 0]]
    L = [[0] * 13 for _ in range(13)]
    for bi in range(4):
        for bj in range(4):
            for i in range(3):
                for j in range(3):
                    u, v = 3 * bi + i, 3 * bj + j
                    if bi < bj:
                        L[u][v] = 1
                    elif bi == bj:
                        L[u][v] = C3[i][j]
    for i in range(12):
        bit = (mask >> i) & 1
        L[i][12] = bit
        L[12][i] = 1 - bit
    require_tournament(L, f"T4C3_plus_{mask}")
    return L


def random_tournament(n, rng):
    L = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            b = rng.randint(0, 1)
            L[i][j] = b
            L[j][i] = 1 - b
    require_tournament(L, f"Rand{n}")
    return L


# =============================================================================
# Matrix builders (scalar GF(2^16) and Laurent)
# =============================================================================
def lagrange_weights_gf(ws):
    n = len(ws)
    lam = []
    for i in range(n):
        pr = 1
        for j in range(n):
            if i != j:
                pr = gf_mul(pr, ws[i] ^ ws[j])
        lam.append(gf_inv(pr))
    return lam


def build_B1_gf(L, ws, d1, d2):
    """Build B_{N, L}|_{P_{d1, d2}} with kernel (w_p + w_q)^1."""
    n = len(L)
    lam = lagrange_weights_gf(ws)
    basis = [(i, j) for i in range(d1 + 1) for j in range(d2 + 1)]
    dim = len(basis)
    pw = [[gf_pow(ws[p], k) for k in range(d1 + d2 + 1)] for p in range(n)]
    # Precompute pair weights W[p][q] = L[p][q] * lam[p] * lam[q] * (w_p + w_q)
    W = [[0] * n for _ in range(n)]
    for p in range(n):
        for q in range(n):
            if L[p][q]:
                W[p][q] = gf_mul(gf_mul(lam[p], lam[q]), ws[p] ^ ws[q])
    M = [[0] * dim for _ in range(dim)]
    for r, (i1, j1) in enumerate(basis):
        for c, (i2, j2) in enumerate(basis):
            s = 0
            for p in range(n):
                fp = pw[p][i1 + j2]
                if not fp:
                    continue
                rowW = W[p]
                t = 0
                for q in range(n):
                    if rowW[q]:
                        t ^= gf_mul(rowW[q], pw[q][j1 + i2])
                s ^= gf_mul(fp, t)
            M[r][c] = s
    return M


def build_B3_gf(L, ws, d1, d2):
    """Build B^(3)_{N, L}|_{P_{d1, d2}} with kernel (w_p + w_q)^3."""
    n = len(L)
    lam = lagrange_weights_gf(ws)
    basis = [(i, j) for i in range(d1 + 1) for j in range(d2 + 1)]
    dim = len(basis)
    pw = [[gf_pow(ws[p], k) for k in range(d1 + d2 + 1)] for p in range(n)]
    W = [[0] * n for _ in range(n)]
    for p in range(n):
        for q in range(n):
            if L[p][q]:
                d = ws[p] ^ ws[q]
                W[p][q] = gf_mul(gf_mul(lam[p], lam[q]), gf_mul(d, gf_mul(d, d)))
    M = [[0] * dim for _ in range(dim)]
    for r, (i1, j1) in enumerate(basis):
        for c, (i2, j2) in enumerate(basis):
            s = 0
            for p in range(n):
                fp = pw[p][i1 + j2]
                rowW = W[p]
                t = 0
                for q in range(n):
                    if rowW[q]:
                        t ^= gf_mul(rowW[q], pw[q][j1 + i2])
                s ^= gf_mul(fp, t)
            M[r][c] = s
    return M


def build_N13_gf(L, ws):
    """Build 22x22 bordered matrix N_{13, L} over GF(2^16)."""
    B3 = build_B3_gf(L, ws, 6, 2)
    n = 13
    lam = lagrange_weights_gf(ws)
    basis = [(i, j) for i in range(7) for j in range(3)]
    pw = [[gf_pow(ws[p], k) for k in range(7)] for p in range(n)]
    W2 = [[0] * n for _ in range(n)]
    for p in range(n):
        for q in range(n):
            if L[p][q]:
                d = ws[p] ^ ws[q]
                W2[p][q] = gf_mul(gf_mul(lam[p], lam[q]), gf_mul(d, d))
    psi = []
    for (i, j) in basis:
        s = 0
        for p in range(n):
            rowW = W2[p]
            t = 0
            for q in range(n):
                if rowW[q]:
                    t ^= gf_mul(rowW[q], pw[q][j])
            s ^= gf_mul(pw[p][i], t)
        psi.append(s)
    M = [row[:] + [psi[idx]] for idx, row in enumerate(B3)]
    M.append(psi[:] + [0])
    return M


def build_N13_laurent(L, ws_L, rel_prec=16):
    """Build 22x22 N_{13, L} with Laurent entries."""
    n = 13
    lam = []
    for i in range(n):
        pr = l_const(1)
        for j in range(n):
            if i != j:
                pr = l_mul(pr, l_add(ws_L[i], ws_L[j]), rel_prec)
        lam.append(l_inv(pr, rel_prec))
    basis = [(i, j) for i in range(7) for j in range(3)]
    pw = [[l_const(1)] for _ in range(n)]
    for p in range(n):
        for k in range(1, 9):
            pw[p].append(l_mul(pw[p][-1], ws_L[p], rel_prec))
    W3 = [[L_ZERO] * n for _ in range(n)]
    W2 = [[L_ZERO] * n for _ in range(n)]
    for p in range(n):
        for q in range(n):
            if L[p][q]:
                ll = l_mul(lam[p], lam[q], rel_prec)
                d = l_add(ws_L[p], ws_L[q])
                d2 = l_mul(d, d, rel_prec)
                d3 = l_mul(d2, d, rel_prec)
                W2[p][q] = l_mul(ll, d2, rel_prec)
                W3[p][q] = l_mul(ll, d3, rel_prec)
    M = [[L_ZERO] * 22 for _ in range(22)]
    for r, (i1, j1) in enumerate(basis):
        for c in range(r + 1, 21):
            i2, j2 = basis[c]
            s = L_ZERO
            for p in range(n):
                t = L_ZERO
                for q in range(n):
                    if L[p][q]:
                        t = l_add(t, l_mul(W3[p][q], pw[q][j1 + i2], rel_prec))
                s = l_add(s, l_mul(pw[p][i1 + j2], t, rel_prec))
            M[r][c] = s
            M[c][r] = s
        sp = L_ZERO
        for p in range(n):
            t = L_ZERO
            for q in range(n):
                if L[p][q]:
                    t = l_add(t, l_mul(W2[p][q], pw[q][j1], rel_prec))
            sp = l_add(sp, l_mul(pw[p][i1], t, rel_prec))
        M[r][21] = sp
        M[21][r] = sp
    return M


def build_M1_13_gf(L_rem, ws_rem, r_idx, T_a_idxs):
    """Build 22x22 M^(1)_{13, L} on V_rem (size 12) over GF(2^16)."""
    B3 = build_B3_gf(L_rem, ws_rem, 5, 2)
    lam = lagrange_weights_gf(ws_rem)
    wr = ws_rem[r_idx]
    basis = [(i, j) for i in range(6) for j in range(3)]
    M = [row[:] + [0, 0, 0, 0] for row in B3]
    for _ in range(4):
        M.append([0] * 22)
    for row_i, (i, j) in enumerate(basis):
        wrj = gf_pow(wr, j)
        for m in range(3):
            s = 0
            for p in T_a_idxs:
                d = ws_rem[p] ^ wr
                d3 = gf_mul(d, gf_mul(d, d))
                s ^= gf_mul(gf_mul(lam[p], d3), gf_mul(gf_pow(ws_rem[p], i + m), wrj))
            M[row_i][18 + m] = s
            M[18 + m][row_i] = s
        sm = 0
        for p in T_a_idxs:
            d = ws_rem[p] ^ wr
            d2 = gf_mul(d, d)
            sm ^= gf_mul(gf_mul(lam[p], d2), gf_mul(gf_pow(ws_rem[p], i), wrj))
        M[row_i][21] = sm
        M[21][row_i] = sm
    return M


def build_M1_13_laurent(L_rem, ws_rem_L, r_idx, T_a_idxs, rel_prec=16):
    """Build 22x22 M^(1)_{13, L} with Laurent entries (e.g. w_r = alpha_r * t^-1)."""
    n = 12
    lam = []
    for i in range(n):
        pr = l_const(1)
        for j in range(n):
            if i != j:
                pr = l_mul(pr, l_add(ws_rem_L[i], ws_rem_L[j]), rel_prec)
        lam.append(l_inv(pr, rel_prec))
    basis = [(i, j) for i in range(6) for j in range(3)]
    pw = [[l_const(1)] for _ in range(n)]
    for p in range(n):
        for k in range(1, 9):
            pw[p].append(l_mul(pw[p][-1], ws_rem_L[p], rel_prec))
    W3 = [[L_ZERO] * n for _ in range(n)]
    for p in range(n):
        for q in range(n):
            if L_rem[p][q]:
                d = l_add(ws_rem_L[p], ws_rem_L[q])
                d3 = l_mul(d, l_mul(d, d, rel_prec), rel_prec)
                W3[p][q] = l_mul(l_mul(lam[p], lam[q], rel_prec), d3, rel_prec)
    M = [[L_ZERO] * 22 for _ in range(22)]
    for r, (i1, j1) in enumerate(basis):
        for c in range(r + 1, 18):
            i2, j2 = basis[c]
            s = L_ZERO
            for p in range(n):
                t = L_ZERO
                for q in range(n):
                    if L_rem[p][q]:
                        t = l_add(t, l_mul(W3[p][q], pw[q][j1 + i2], rel_prec))
                s = l_add(s, l_mul(pw[p][i1 + j2], t, rel_prec))
            M[r][c] = s
            M[c][r] = s
    wr = ws_rem_L[r_idx]
    for row_i, (i, j) in enumerate(basis):
        wrj = pw[r_idx][j]
        for m in range(3):
            s = L_ZERO
            for p in T_a_idxs:
                d = l_add(ws_rem_L[p], wr)
                d3 = l_mul(d, l_mul(d, d, rel_prec), rel_prec)
                s = l_add(s, l_mul(l_mul(lam[p], d3, rel_prec), l_mul(pw[p][i + m], wrj, rel_prec), rel_prec))
            M[row_i][18 + m] = s
            M[18 + m][row_i] = s
        sm = L_ZERO
        for p in T_a_idxs:
            d = l_add(ws_rem_L[p], wr)
            d2 = l_mul(d, d, rel_prec)
            sm = l_add(sm, l_mul(l_mul(lam[p], d2, rel_prec), l_mul(pw[p][i], wrj, rel_prec), rel_prec))
        M[row_i][21] = sm
        M[21][row_i] = sm
    return M


def build_Mlim22_gf(L_R, ws_R, L_r_to_R, T_a_R):
    """Build 22x22 M^lim_22 on R (size 11) over GF(2^16)."""
    n = 11
    lam = lagrange_weights_gf(ws_R)
    pw = [[gf_pow(ws_R[p], k) for k in range(10)] for p in range(n)]
    W3 = [[0] * n for _ in range(n)]
    for p in range(n):
        for q in range(n):
            if L_R[p][q]:
                d = ws_R[p] ^ ws_R[q]
                W3[p][q] = gf_mul(gf_mul(lam[p], lam[q]), gf_mul(d, gf_mul(d, d)))
    def B3_entry(i1, j1, i2, j2):
        s = 0
        for p in range(n):
            t = 0
            rowW = W3[p]
            for q in range(n):
                if rowW[q]:
                    t ^= gf_mul(rowW[q], pw[q][j1 + i2])
            s ^= gf_mul(pw[p][i1 + j2], t)
        return s
    Wg1 = [(i, j) for i in range(6) for j in range(2)]  # dim 12
    W0 = [i for i in range(6)]                           # dim 6
    M = [[0] * 22 for _ in range(22)]
    # Wg1 x Wg1
    for r, (i1, j1) in enumerate(Wg1):
        for c in range(r + 1, 12):
            i2, j2 = Wg1[c]
            v = B3_entry(i1, j1, i2, j2)
            M[r][c] = v
            M[c][r] = v
    # Wg1 x W0
    for r, (i1, j1) in enumerate(Wg1):
        for c, i2 in enumerate(W0):
            v = B3_entry(i1, j1, i2, 2)
            if i1 == 5:
                for p in range(n):
                    if L_r_to_R[p]:
                        v ^= gf_mul(lam[p], pw[p][i2 + j1])
            M[r][12 + c] = v
            M[12 + c][r] = v
    # W0 x W0
    for r, i1 in enumerate(W0):
        for c in range(r + 1, 6):
            i2 = W0[c]
            v = B3_entry(i1, 2, i2, 2)
            if i2 == 5:
                for p in range(n):
                    if L_r_to_R[p] == 0:  # L_{p, r} = 1
                        v ^= gf_mul(lam[p], pw[p][i1 + 2])
            if i1 == 5:
                for p in range(n):
                    if L_r_to_R[p] == 1:  # L_{r, p} = 1
                        v ^= gf_mul(lam[p], pw[p][i2 + 2])
            M[12 + r][12 + c] = v
            M[12 + c][12 + r] = v
    # W0 x L_r (shifts m = 0..3)
    for r, i in enumerate(W0):
        for m in range(4):
            s = 0
            for p in T_a_R:
                s ^= gf_mul(lam[p], pw[p][i + m])
            M[12 + r][18 + m] = s
            M[18 + m][12 + r] = s
    return M


def build_Mlim22_laurent(L_R, ws_R_L, L_r_to_R, T_a_R, rel_prec=16):
    """Build 22x22 M^lim_22 with Laurent entries (e.g. w_{v1} = b1 * t^-1)."""
    n = 11
    lam = []
    for i in range(n):
        pr = l_const(1)
        for j in range(n):
            if i != j:
                pr = l_mul(pr, l_add(ws_R_L[i], ws_R_L[j]), rel_prec)
        lam.append(l_inv(pr, rel_prec))
    pw = [[l_const(1)] for _ in range(n)]
    for p in range(n):
        for k in range(1, 10):
            pw[p].append(l_mul(pw[p][-1], ws_R_L[p], rel_prec))
    W3 = [[L_ZERO] * n for _ in range(n)]
    for p in range(n):
        for q in range(n):
            if L_R[p][q]:
                d = l_add(ws_R_L[p], ws_R_L[q])
                d3 = l_mul(d, l_mul(d, d, rel_prec), rel_prec)
                W3[p][q] = l_mul(l_mul(lam[p], lam[q], rel_prec), d3, rel_prec)
    def B3_entry(i1, j1, i2, j2):
        s = L_ZERO
        for p in range(n):
            t = L_ZERO
            for q in range(n):
                if L_R[p][q]:
                    t = l_add(t, l_mul(W3[p][q], pw[q][j1 + i2], rel_prec))
            s = l_add(s, l_mul(pw[p][i1 + j2], t, rel_prec))
        return s
    Wg1 = [(i, j) for i in range(6) for j in range(2)]
    W0 = [i for i in range(6)]
    M = [[L_ZERO] * 22 for _ in range(22)]
    for r, (i1, j1) in enumerate(Wg1):
        for c in range(r + 1, 12):
            i2, j2 = Wg1[c]
            v = B3_entry(i1, j1, i2, j2)
            M[r][c] = v
            M[c][r] = v
    for r, (i1, j1) in enumerate(Wg1):
        for c, i2 in enumerate(W0):
            v = B3_entry(i1, j1, i2, 2)
            if i1 == 5:
                for p in range(n):
                    if L_r_to_R[p]:
                        v = l_add(v, l_mul(lam[p], pw[p][i2 + j1], rel_prec))
            M[r][12 + c] = v
            M[12 + c][r] = v
    for r, i1 in enumerate(W0):
        for c in range(r + 1, 6):
            i2 = W0[c]
            v = B3_entry(i1, 2, i2, 2)
            if i2 == 5:
                for p in range(n):
                    if L_r_to_R[p] == 0:
                        v = l_add(v, l_mul(lam[p], pw[p][i1 + 2], rel_prec))
            if i1 == 5:
                for p in range(n):
                    if L_r_to_R[p] == 1:
                        v = l_add(v, l_mul(lam[p], pw[p][i2 + 2], rel_prec))
            M[12 + r][12 + c] = v
            M[12 + c][12 + r] = v
    for r, i in enumerate(W0):
        for m in range(4):
            s = L_ZERO
            for p in T_a_R:
                s = l_add(s, l_mul(lam[p], pw[p][i + m], rel_prec))
            M[12 + r][18 + m] = s
            M[18 + m][12 + r] = s
    return M


def build_Hmixed6_gf(ws_R1, Ta1, Tv1):
    lam = lagrange_weights_gf(ws_R1)
    M = [[0] * 6 for _ in range(6)]
    for i in range(6):
        for m in range(4):
            s = 0
            for q in Ta1:
                s ^= gf_mul(lam[q], gf_pow(ws_R1[q], i + m))
            M[i][m] = s
        for j in range(2):
            s = 0
            for q in Tv1:
                s ^= gf_mul(lam[q], gf_pow(ws_R1[q], i + j))
            M[i][4 + j] = s
    return M


# =============================================================================
# Run all 4 verification sections
# =============================================================================
def main():
    t0 = time.time()
    rng = random.Random(20261202)

    # -------------------------------------------------------------------------
    # SECTION 0: Direct B_{13, L}|_{P_{7,3}} and N_{13, L} bridge (Lemma 2.2 & Theorem 2.3)
    # -------------------------------------------------------------------------
    print("=== SECTION 0: Lemma 2.2 & Theorem 2.3 (B_{13,L}|_{P_{7,3}} and bordered N_{13,L}) ===")
    ws13 = rng.sample(range(1, 65535), 13)
    test_tours = [
        ("T13", transitive_tournament(13)),
        ("C13", cyclic_tournament(13)),
        ("Circ13", paley13_tournament()),
        ("T4C3_src", blowup_t4_c3_plus_v0(0)),
        ("T4C3_mix", blowup_t4_c3_plus_v0(0b101100110101)),
        ("Rand13_1", random_tournament(13, rng)),
        ("Rand13_2", random_tournament(13, rng)),
    ]
    for name, L in test_tours:
        N13 = build_N13_gf(L, ws13)
        # Verify exact symmetry and zero diagonal
        for i in range(22):
            require(N13[i][i] == 0, f"{name}: nonzero diagonal in N13 at {i}")
            for j in range(i + 1, 22):
                require(N13[i][j] == N13[j][i], f"{name}: asymmetric N13 at ({i},{j})")
        dN = gf_det(N13)
        B1 = build_B1_gf(L, ws13, 7, 3)
        dB1 = gf_det(B1)
        require(dN != 0 and dB1 != 0, f"{name}: singular N13 ({dN}) or B1 ({dB1})")
        print(f"  [{name:10s}] det(N_13)={dN:5d}, det(B_13|P_7,3)={dB1:5d}, sym/alt=OK")
    print("[PASS] Section 0\n")

    # -------------------------------------------------------------------------
    # SECTION 1: Proposition 4.2, Step 1 (eps^-8, tau^-4, and z^-32)
    # -------------------------------------------------------------------------
    print("=== SECTION 1: Proposition 4.2, Step 1 (eps^-8, tau^-4, z^-32 exact identities) ===")
    # Test on 3 distinct tournaments including BOTH v1 not in T_a and v1 in T_a!
    s1_cases = [
        ("T13", test_tours[0][1], (2, 7, 10)),
        ("T13_inTa", test_tours[0][1], (2, 10, 7)),
        ("Circ13", test_tours[2][1], (0, 1, 2)),
        ("Rand13_1", test_tours[5][1], (0, 1, 2)),
        ("Rand13_1_alt", test_tours[5][1], (0, 1, 3)),
    ]
    seen_in_Ta = set()
    for cname, L, (r, a, v1) in s1_cases:
        R_verts = [u for u in range(13) if u not in (r, a)]
        Vrem_verts = [r] + R_verts
        r_idx_rem = 0
        R1_verts = [u for u in R_verts if u != v1]
        v1_idx_R = R_verts.index(v1)

        L_rem = [[L[u][v] for v in Vrem_verts] for u in Vrem_verts]
        L_R = [[L[u][v] for v in R_verts] for u in R_verts]
        L_R1 = [[L[u][v] for v in R1_verts] for u in R1_verts]
        T_a_rem = [idx for idx, u in enumerate(Vrem_verts) if u != r and (L[u][a] ^ L[u][r]) == 1]
        T_a_R = [idx for idx, u in enumerate(R_verts) if (L[u][a] ^ L[u][r]) == 1]
        L_r_to_R = [L[r][u] for u in R_verts]
        Ta1 = [idx for idx, u in enumerate(R1_verts) if (L[u][a] ^ L[u][r]) == 1]
        Tv1 = [idx for idx, u in enumerate(R1_verts) if (L[u][v1] ^ L[u][r]) == 1]
        in_Ta = 1 if (L[v1][a] ^ L[v1][r]) == 1 else 0
        seen_in_Ta.add(in_Ta)

        ws_rem = rng.sample(range(1, 65535), 12)
        alpha = rng.randint(1, 65535)

        # (1a) Proposition 4.2, Step 1 (eps^-8): eps^-8 coalescing w_a = w_r + eps * alpha on N_{13, L}
        ws_13_L = [None] * 13
        for idx, u in enumerate(Vrem_verts):
            ws_13_L[u] = l_const(ws_rem[idx])
        ws_13_L[a] = (0, (ws_rem[r_idx_rem], alpha), INF_VAL)
        det_N_L = l_det(build_N13_laurent(L, ws_13_L, rel_prec=12), rel_prec=12)
        det_M1_gf = gf_det(build_M1_13_gf(L_rem, ws_rem, r_idx_rem, T_a_rem))
        lam_r_rem = lagrange_weights_gf(ws_rem)[r_idx_rem]
        pred_1a = gf_mul(gf_pow(gf_mul(lam_r_rem, gf_inv(alpha)), 8), det_M1_gf)
        require(det_M1_gf != 0 and det_N_L[0] == -8 and det_N_L[1][0] == pred_1a,
                f"{cname} Prop 4.2 Step 1 (eps^-8) mismatch: got {det_N_L[:2]}, pred (-8, {pred_1a})")

        # (1b) Proposition 4.2, Step 1 (tau^-4): tau -> inf (u = tau^-1 -> 0), w_r = alpha_r * u^-1
        alpha_r = rng.randint(1, 65535)
        ws_R = ws_rem[1:]
        ws_rem_L = [(-1, (alpha_r,), INF_VAL)] + [l_const(w) for w in ws_R]
        det_M1_L = l_det(build_M1_13_laurent(L_rem, ws_rem_L, 0, T_a_rem, rel_prec=12), rel_prec=12)
        det_Mlim_gf = gf_det(build_Mlim22_gf(L_R, ws_R, L_r_to_R, T_a_R))
        pred_1b = gf_mul(gf_pow(gf_inv(alpha_r), 4), det_Mlim_gf)
        # Note: tau^4 * det M1 = u^-4 * det M1 -> det M1 has u-valuation +4!
        require(det_Mlim_gf != 0 and det_M1_L[0] == 4 and det_M1_L[1][0] == pred_1b,
                f"{cname} Prop 4.2 Step 1 (tau^-4) mismatch: got {det_M1_L[:2]}, pred (4, {pred_1b})")

        # (1c) Proposition 4.2, Step 1 (z^-32): z -> inf (u = z^-1 -> 0), w_{v1} = b1 * u^-1
        b1 = rng.randint(1, 65535)
        ws_R1 = [ws_R[i] for i in range(11) if i != v1_idx_R]
        ws_R_L = [(-1, (b1,), INF_VAL) if i == v1_idx_R else l_const(ws_R[i]) for i in range(11)]
        det_Mlim_L = l_det(build_Mlim22_laurent(L_R, ws_R_L, L_r_to_R, T_a_R, rel_prec=12), rel_prec=12)
        det_H6 = gf_det(build_Hmixed6_gf(ws_R1, Ta1, Tv1))
        det_B10 = gf_det(build_B3_gf(L_R1, ws_R1, 4, 1))
        pred_1c = gf_mul(gf_pow(gf_inv(b1), 32), gf_mul(gf_mul(det_H6, det_H6), det_B10))
        require(det_H6 != 0 and det_B10 != 0 and det_Mlim_L[0] == 32 and det_Mlim_L[1][0] == pred_1c,
                f"{cname} Prop 4.2 Step 1 (z^-32) mismatch: got {det_Mlim_L[:2]}, pred (32, {pred_1c}), detH6={det_H6}")
        print(f"  [{cname:12s}] in_Ta={in_Ta} | eps^-8:{det_N_L[1][0]==pred_1a} | tau^-4:{det_M1_L[1][0]==pred_1b} | z^-32:{det_Mlim_L[0]==32 and det_Mlim_L[1][0]==pred_1c} (detH6={det_H6})")
    require(seen_in_Ta == {0, 1}, f"expected both in_Ta=0 and in_Ta=1, got {seen_in_Ta}")
    print("[PASS] Section 1\n")

    # -------------------------------------------------------------------------
    # SECTION 2: Proposition 4.2, Step 2 (Hermite-Lagrange eps^-8 formula on all 7 partitions)
    # -------------------------------------------------------------------------
    print("=== SECTION 2: Proposition 4.2, Step 2 (H_mixed_6x6 exact HL eps^-8 on all 7 c_3<=4 partitions) ===")
    valid_parts = [(2,2,3,3), (2,2,2,4), (1,3,3,3), (1,2,3,4), (1,1,4,4), (0,3,3,4), (0,2,4,4)]

    # Verify Delta_HL identity explicitly first
    def poly_mul_gf(p, q):
        r = [0] * (len(p) + len(q) - 1)
        for i, a in enumerate(p):
            for j, b in enumerate(q):
                r[i + j] ^= gf_mul(a, b)
        return r

    zs = rng.sample(range(1, 65535), 4)
    z0, z1, z2, z3 = zs
    Ls = [[z, 1] for z in zs]
    L2s = poly_mul_gf(Ls[2], Ls[2])
    L3s = poly_mul_gf(Ls[3], Ls[3])
    Ps = [
        poly_mul_gf(Ls[1], poly_mul_gf(L2s, L3s)),
        poly_mul_gf(Ls[0], poly_mul_gf(L2s, L3s)),
        poly_mul_gf(Ls[0], poly_mul_gf(Ls[1], L3s)),
        poly_mul_gf(Ls[0], poly_mul_gf(Ls[1], poly_mul_gf(Ls[2], L3s))),
        poly_mul_gf(Ls[0], poly_mul_gf(Ls[1], L2s)),
        poly_mul_gf(Ls[0], poly_mul_gf(Ls[1], poly_mul_gf(L2s, Ls[3]))),
    ]
    dHL_mat = gf_det([p + [0] * (6 - len(p)) for p in Ps])
    dHL_pred = gf_mul(
        z0 ^ z1,
        gf_mul(
            gf_mul(gf_pow(z0 ^ z2, 2), gf_pow(z0 ^ z3, 2)),
            gf_mul(gf_mul(gf_pow(z1 ^ z2, 2), gf_pow(z1 ^ z3, 2)), gf_pow(z2 ^ z3, 4)),
        ),
    )
    require(dHL_mat == dHL_pred and dHL_mat != 0, "Delta_HL mismatch")

    # Apply the exact Proposition 4.2, Step 2 constructive packing rule on all 7 partitions!
    # Atoms labeled A_0, A_1, A_2, A_3 with sizes c0 <= c1 <= c2 <= c3.
    # Ordering: T_a^(1) = A_0 cup A_3 -> patterns: A_0=(1,0), A_3=(1,1), A_1=(0,0), A_2=(0,1)!
    atom_pat = {0: (1, 0), 1: (0, 0), 2: (0, 1), 3: (1, 1)}
    denom_z = gf_mul(
        gf_pow(z0 ^ z1, 2),
        gf_mul(
            gf_mul(gf_pow(z0 ^ z2, 4), gf_pow(z0 ^ z3, 4)),
            gf_mul(gf_mul(gf_pow(z1 ^ z2, 4), gf_pow(z1 ^ z3, 4)), gf_pow(z2 ^ z3, 6)),
        ),
    )
    for part in valid_parts:
        rem = list(part)
        # Construct B0, B0' by Proposition 4.2, Step 2 rule
        if rem[2] == 4:
            B0 = [3, 2]; B0p = [3, 2]
            rem[3] -= 2; rem[2] -= 2
        else:
            B0 = [3, 2]; B0p = [3, 1]
            rem[3] -= 2; rem[2] -= 1; rem[1] -= 1
        require(all(0 <= c <= 2 for c in rem) and sum(rem) == 6, f"bad rem for {part}: {rem}")
        # Greedy 3-bases B1, B2
        order = sorted(range(4), key=lambda k: -rem[k])
        B1 = order[:3]
        for k in B1:
            rem[k] -= 1
        B2 = [k for k in range(4) if rem[k] == 1]
        require(len(B2) == 3 and all(rem[k] in (0, 1) for k in range(4)), f"bad B2 for {part}")
        clusters = [B0, B0p, B1, B2]
        pats = [atom_pat[a_idx] for cl in clusters for a_idx in cl]

        ys = [rng.sample(range(1, 65535), len(cl)) for cl in clusters]
        w_L = []
        for k, cl in enumerate(clusters):
            for y in ys[k]:
                w_L.append((0, (zs[k], y), INF_VAL))
        # Build Laurent H_mixed_6x6
        lam_L = []
        for i in range(10):
            pr = l_const(1)
            for j in range(10):
                if i != j:
                    pr = l_mul(pr, l_add(w_L[i], w_L[j]), rel_prec=12)
            lam_L.append(l_inv(pr, rel_prec=12))
        H_L = [[L_ZERO] * 6 for _ in range(6)]
        for deg in range(6):
            for col in range(6):
                s = L_ZERO
                for i in range(10):
                    ia, ib = pats[i]
                    if col < 4 and ia == 1:
                        s = l_add(s, l_mul(lam_L[i], l_pow(w_L[i], deg + col, 12), 12))
                    elif col >= 4 and ib == 1:
                        s = l_add(s, l_mul(lam_L[i], l_pow(w_L[i], deg + col - 4, 12), 12))
                H_L[deg][col] = s
        det_H_L = l_det(H_L, rel_prec=12)

        # Closed-form prediction from Proposition 4.2, Step 2:
        # c0 * c1 * det(W1) * det(W2) / denom_z, where det(Wk) = V(C_{k+1}; y)^-1!
        c0_v = gf_inv(ys[0][0] ^ ys[0][1])
        c1_v = gf_inv(ys[1][0] ^ ys[1][1])
        V1 = gf_mul(ys[2][0] ^ ys[2][1], gf_mul(ys[2][0] ^ ys[2][2], ys[2][1] ^ ys[2][2]))
        V2 = gf_mul(ys[3][0] ^ ys[3][1], gf_mul(ys[3][0] ^ ys[3][2], ys[3][1] ^ ys[3][2]))
        pred = gf_mul(gf_mul(c0_v, c1_v), gf_inv(gf_mul(gf_mul(V1, V2), denom_z)))
        require(det_H_L[0] == -8 and det_H_L[1][0] == pred and pred != 0,
                f"HL mismatch on {part}: got {det_H_L[:2]}, pred (-8, {pred})")
        print(f"  part={str(part):12s} | val={det_H_L[0]} | coeff={det_H_L[1][0]:5d} == pred={pred:5d}")
    print("[PASS] Section 2\n")

    # -------------------------------------------------------------------------
    # SECTION 3: Proposition 4.2, Step 3 (Case 0 exhaustive + Facts (F1)-(F2) + random/struct)
    # -------------------------------------------------------------------------
    print("=== SECTION 3: Proposition 4.2, Step 3 (Case 0 all 4,096 + Facts F1/F2 + 13-tournaments) ===")
    def c3_triple(L, r, a, b):
        c = [0, 0, 0, 0]
        for u in range(13):
            if u in (r, a, b):
                continue
            c[(L[u][a] ^ L[u][r]) * 2 + (L[u][b] ^ L[u][r])] += 1
        return max(c)

    # 3a. Exhaustive check of ALL 4,096 extensions T4[C3^4] + v0 using ONLY Subcase 0a/0b triples!
    cnt_0a = 0
    cnt_0b = 0
    for mask in range(4096):
        L = blowup_t4_c3_plus_v0(mask)
        nonconst = [bi for bi in range(4) if len({L[3 * bi + t][12] for t in range(3)}) == 2]
        if not nonconst:
            cnt_0a += 1
            b = [L[3 * bi][12] for bi in range(4)]
            if b[0] == b[1] and b[2] != b[3]:
                t = (12, 0, 3)
            elif b[0] != b[1] and b[2] == b[3]:
                t = (12, 6, 9)
            elif b[1] == b[2]:
                require(b[0] == b[3], "Subcase 0a parity failure")
                t = (12, 3, 6)
            else:
                require(b[0] != b[3], "Subcase 0a parity failure")
                t = (12, 0, 9)
            require(c3_triple(L, *t) <= 4, f"Subcase 0a failed on mask={mask}")
        else:
            cnt_0b += 1
            bi = nonconst[0]
            bj = (bi + 2) % 4
            bits_bi = [L[3 * bi + t][12] for t in range(3)]
            maj = 1 if sum(bits_bi) == 2 else 0
            xs = [3 * bi + t for t in range(3) if bits_bi[t] == maj]
            bits_bj = [L[3 * bj + t][12] for t in range(3)]
            y = next(3 * bj + t for t in range(3) if bits_bj[(t + 1) % 3] == bits_bj[(t + 2) % 3])
            ok = (c3_triple(L, 12, xs[0], y) <= 4) or (c3_triple(L, 12, xs[1], y) <= 4)
            require(ok, f"Subcase 0b failed on mask={mask}")
    require(cnt_0a == 16 and cnt_0b == 4080, "bad Case 0 counts")
    print(f"  Case 0 (T4[C3^4]+v0): {cnt_0a}/16 Subcase 0a + {cnt_0b}/4080 Subcase 0b PASS (0 failures)")

    # 3b. Exhaustive check of ALL 2^10 = 1,024 5-tournaments for Facts (F1) and (F2)
    edges5 = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    cnt_f2 = 0
    for m5 in range(1024):
        indeg = [0] * 5
        for idx, (i, j) in enumerate(edges5):
            if (m5 >> idx) & 1:
                indeg[j] += 1
            else:
                indeg[i] += 1
        require(any(d in (1, 2) for d in indeg), f"F1(1,2) failed on {indeg}")
        require(any(d in (2, 3) for d in indeg), f"F1(2,3) failed on {indeg}")
        if all(d in (0, 2, 4) for d in indeg):
            cnt_f2 += 1
            sdeg = tuple(sorted(indeg))
            require(sdeg in ((2, 2, 2, 2, 2), (0, 2, 2, 2, 4)), f"F2 failed on {sdeg}")
    print(f"  Facts (F1)-(F2): all 1,024 5-tournaments verified ({cnt_f2} in F2: only C5 and src->C3->sink)")

    # 3c. Verify winning triple exists on all structured + 100 random 13-tournaments
    batch = [L for _, L in test_tours] + [random_tournament(13, rng) for _ in range(100)]
    min_wins = 286
    for L in batch:
        wins = sum(1 for r, a, b in itertools.combinations(range(13), 3) if c3_triple(L, r, a, b) <= 4)
        require(wins >= 1, "found 13-tournament with zero c_3 <= 4 triples!")
        if wins < min_wins:
            min_wins = wins
    print(f"  13-tournament winning-triple sweep ({len(batch)} tournaments): min_wins = {min_wins} >= 1")
    print("[PASS] Section 3\n")
    print(f"ALL 4 SECTIONS PASSED IN {time.time() - t0:.2f}s!")


if __name__ == "__main__":
    main()
