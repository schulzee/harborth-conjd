"""
Standalone precision-tracking verifier for the 100% pure-math (zero-SAT) proof
of Conjecture D at N = 12, (6, 3) in paper/paper_conjd.tex (Section 4.1).

Zero external dependencies (Python stdlib only), zero SAT solvers, zero asserts,
zero temporary files. Designed to run cleanly under `python3 -O -W error`.

Sections corroborated on finite-field specializations (exact mathematical proofs are
in paper/paper_conjd.tex, Section 4.1):
  Section 1 (Proposition 4.1, Link 1): 1-pair + 1-peel two-scale factorization checked at selected
    GF(2^16) specializations using strict precision-tracking GF(2^16)((s)) Laurent
    arithmetic across BOTH v1 not in T_a and v1 in T_a, on T12, C12, Barrier12,
    Paley11+src, ExplicitStress12, and random 12-tournaments.
  Section 2 (Proposition 4.1, Link 2): Hermite-Lagrange criterion for H_mixed_5x5:
    - Corroboration over all 220 4-compositions of 9 at a fixed GF(2^16) node
      assignment (56 nonzero, 164 zero, matching matroid-union packing).
    - Leading-order Delta_HL and eps^{-7} pole specialization checks across all 6
      valid partition types.
  Section 3 (Proposition 4.1, Link 3): Unique-Exception N = 12 Triple Classification:
    - Exhaustive verification of Case 2 Step 3 (all 64 C5 completions killed by
      {0, k, a2} and {1, k, a2}) and Step 4 (all 4,096 src->C3->sink completions
      uniquely forced to mask 3470 = Seidel(T4[C3^4], {1, b2})).
    - Stress test across all 64 4-block blowups, 40 unordered-multiset 3-block
      blowups (combinations_with_replacement), Barrier12, ExplicitStress12, Paley11+src,
      and 100 random 12-tournaments.
  Section 4 (Proposition 4.1, Link 4): Explicit D=0 3-pair witness
    P1={0,6}, P2={1,8}, P3={2,7} on T4[C3, C3, C3, C3], Seidel-switching invariance
    across 50 random switchings, and tau^18 Laurent specialization check.
"""

import itertools
import random
import time


def require(cond, msg):
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


# ==============================================================================
# GF(2^16) exact finite-field arithmetic (primitive polynomial x^16+x^12+x^3+x+1)
# ==============================================================================
GF_POLY = 0x1100B
EXP_TBL = [0] * 131072
LOG_TBL = [0] * 65536
_x = 1
for _i in range(65535):
    EXP_TBL[_i] = _x
    EXP_TBL[_i + 65535] = _x
    LOG_TBL[_x] = _i
    _x <<= 1
    if _x & 0x10000:
        _x ^= GF_POLY
require(_x == 1 and len(set(EXP_TBL[:65535])) == 65535, "GF(2^16) generator is not primitive")


def gmul(a, b):
    if a == 0 or b == 0:
        return 0
    return EXP_TBL[LOG_TBL[a] + LOG_TBL[b]]


def ginv(a):
    if a == 0:
        raise ZeroDivisionError("Inverse of 0 in GF(2^16)")
    return EXP_TBL[65535 - LOG_TBL[a]]


def gpow(a, e):
    if e == 0:
        return 1
    if a == 0:
        return 0
    if e < 0:
        return ginv(gpow(a, -e))
    return EXP_TBL[(LOG_TBL[a] * e) % 65535]


def det_gf(mat):
    n = len(mat)
    A = [row[:] for row in mat]
    det = 1
    for c in range(n):
        piv = None
        for r in range(c, n):
            if A[r][c]:
                piv = r
                break
        if piv is None:
            return 0
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
        pv = A[c][c]
        det = gmul(det, pv)
        invp = ginv(pv)
        for r in range(c + 1, n):
            if A[r][c]:
                fac = gmul(A[r][c], invp)
                for k in range(c, n):
                    A[r][k] ^= gmul(fac, A[c][k])
    return det


# ==============================================================================
# Strict precision-tracking Laurent arithmetic over GF(2^16)((s))
#
# Representation:
#   - Resolved nonzero series: (val, coeffs, prec) with len(coeffs) == prec >= 1,
#     coeffs[0] != 0, representing sum_{k=0}^{prec-1} coeffs[k] s^{val+k} + O(s^{val+prec}).
#   - Exact zero: (None, (), None)
#   - Truncated / unresolved zero O(s^cutoff): (cutoff, (), 0)
#
# In l_det, ANY pivot that is an unresolved ZERO_O raises RuntimeError immediately!
# ==============================================================================
EXACT_ZERO = (None, (), None)


def l_const(c, prec):
    if c == 0:
        return EXACT_ZERO
    return (0, (c,) + (0,) * (prec - 1), prec)


def l_monomial(c, exp, prec):
    if c == 0:
        return EXACT_ZERO
    return (exp, (c,) + (0,) * (prec - 1), prec)


def l_zero_o(cutoff):
    return (cutoff, (), 0)


def l_is_exact_zero(a):
    return a[0] is None


def l_is_zero_o(a):
    return a[0] is not None and a[2] == 0


def l_cutoff(a):
    if a[0] is None:
        return None
    return a[0] + a[2]


def l_normalize(val, arr):
    n = len(arr)
    idx = 0
    while idx < n and arr[idx] == 0:
        idx += 1
    if idx == n:
        return (val + n, (), 0)
    return (val + idx, tuple(arr[idx:]), n - idx)


def l_add(a, b):
    if a[0] is None:
        return b
    if b[0] is None:
        return a
    ca = a[0] + a[2]
    cb = b[0] + b[2]
    cut = ca if ca < cb else cb
    if a[2] == 0 and b[2] == 0:
        return (cut, (), 0)
    if a[2] == 0:
        if b[0] >= cut:
            return (cut, (), 0)
        rem = cut - b[0]
        return (b[0], b[1][:rem], rem)
    if b[2] == 0:
        if a[0] >= cut:
            return (cut, (), 0)
        rem = cut - a[0]
        return (a[0], a[1][:rem], rem)
    vmin = a[0] if a[0] < b[0] else b[0]
    if vmin >= cut:
        return (cut, (), 0)
    length = cut - vmin
    arr = [0] * length
    da = a[0] - vmin
    for i in range(min(a[2], length - da)):
        arr[da + i] ^= a[1][i]
    db = b[0] - vmin
    for i in range(min(b[2], length - db)):
        arr[db + i] ^= b[1][i]
    return l_normalize(vmin, arr)


def l_mul(a, b):
    if a[0] is None or b[0] is None:
        return EXACT_ZERO
    if a[2] == 0 and b[2] == 0:
        return (a[0] + b[0], (), 0)
    if a[2] == 0:
        return (a[0] + b[0], (), 0)
    if b[2] == 0:
        return (a[0] + b[0], (), 0)
    p = a[2] if a[2] < b[2] else b[2]
    va, ca = a[0], a[1]
    vb, cb = b[0], b[1]
    arr = [0] * p
    for i in range(p):
        ai = ca[i]
        if ai:
            for j in range(p - i):
                bj = cb[j]
                if bj:
                    arr[i + j] ^= gmul(ai, bj)
    return l_normalize(va + vb, arr)


def l_inv(a):
    if a[0] is None:
        raise ZeroDivisionError("l_inv of EXACT_ZERO")
    if a[2] == 0:
        raise RuntimeError(f"Precision loss: attempted l_inv of unresolved ZERO_O(s^{a[0]})")
    va, ca, p = a
    inv0 = ginv(ca[0])
    out = [0] * p
    out[0] = inv0
    for k in range(1, p):
        s = 0
        for i in range(1, k + 1):
            if ca[i] and out[k - i]:
                s ^= gmul(ca[i], out[k - i])
        out[k] = gmul(s, inv0)
    return (-va, tuple(out), p)


def l_det(mat):
    """Gaussian elimination with minimum-valuation pivoting and strict ZERO_O rejection."""
    n = len(mat)
    A = [row[:] for row in mat]
    det = None
    for c in range(n):
        best_r = None
        best_v = None
        unresolved_min = None
        for r in range(c, n):
            entry = A[r][c]
            if entry[0] is None:
                continue
            if entry[2] == 0:
                if unresolved_min is None or entry[0] < unresolved_min:
                    unresolved_min = entry[0]
            else:
                if best_v is None or entry[0] < best_v:
                    best_v = entry[0]
                    best_r = r
        if best_r is None:
            if unresolved_min is not None:
                raise RuntimeError(
                    f"Precision loss in l_det at col {c}: only unresolved ZERO_O(s^{unresolved_min}) entries remain"
                )
            return EXACT_ZERO
        if unresolved_min is not None and unresolved_min <= best_v:
            raise RuntimeError(
                f"Ambiguous pivot in l_det at col {c}: resolved s^{best_v} vs unresolved ZERO_O(s^{unresolved_min})"
            )
        if best_r != c:
            A[c], A[best_r] = A[best_r], A[c]
        piv = A[c][c]
        det = piv if det is None else l_mul(det, piv)
        invp = l_inv(piv)
        row_c = A[c]
        for r in range(c + 1, n):
            entry = A[r][c]
            if entry[0] is None:
                continue
            fac = l_mul(entry, invp)
            row_r = A[r]
            row_r[c] = EXACT_ZERO
            for k in range(c + 1, n):
                if row_c[k][0] is not None:
                    row_r[k] = l_add(row_r[k], l_mul(fac, row_c[k]))
    if det is None:
        return EXACT_ZERO
    if det[2] == 0:
        raise RuntimeError(f"Precision loss: final determinant resolved to ZERO_O(s^{det[0]})")
    return det


# ==============================================================================
# Tournament constructors and matrix builders
# ==============================================================================
def trans_tournament(n):
    return [[1 if i < j else 0 for j in range(n)] for i in range(n)]


def cyclic_tournament(n):
    L = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            d = (j - i) % n
            if d < n / 2 or (2 * d == n and i < j):
                L[i][j] = 1
            else:
                L[j][i] = 1
    return L


def require_tournament(L, name):
    n = len(L)
    for i in range(n):
        require(L[i][i] == 0, f"{name}: nonzero diagonal at {i}")
        for j in range(i + 1, n):
            require(L[i][j] in (0, 1) and L[j][i] in (0, 1) and L[i][j] + L[j][i] == 1,
                    f"{name}: invalid tournament arc at ({i}, {j})")


def paley_tournament(p):
    qr = {(x * x) % p for x in range(1, p)}
    return [[1 if ((j - i) % p) in qr else 0 for j in range(p)] for i in range(p)]


def random_tournament(n, rng):
    L = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if rng.randint(0, 1):
                L[i][j] = 1
            else:
                L[j][i] = 1
    return L


def make_block_tour(outer, blocks):
    sizes = [len(b) for b in blocks]
    offsets = []
    acc = 0
    for s in sizes:
        offsets.append(acc)
        acc += s
    L = [[0] * acc for _ in range(acc)]
    for bi in range(len(blocks)):
        for bj in range(len(blocks)):
            for i in range(sizes[bi]):
                for j in range(sizes[bj]):
                    u, v = offsets[bi] + i, offsets[bj] + j
                    if bi == bj:
                        L[u][v] = blocks[bi][i][j]
                    else:
                        L[u][v] = outer[bi][bj]
    return L


def seidel_switch(L, subset):
    n = len(L)
    sw = [1 if i in subset else 0 for i in range(n)]
    return [[L[i][j] ^ sw[i] ^ sw[j] if i != j else 0 for j in range(n)] for i in range(n)]


def make_barrier_12():
    c3 = cyclic_tournament(3)
    b0c3 = [[0, 1, 1, 1], [0, 0, 1, 0], [0, 0, 0, 1], [0, 1, 0, 0]]
    bc33 = [[0, 1, 0, 1], [0, 0, 1, 1], [1, 0, 0, 1], [0, 0, 0, 0]]
    return make_block_tour(c3, [b0c3, b0c3, bc33])


def make_t4_c3():
    return make_block_tour(trans_tournament(4), [cyclic_tournament(3)] * 4)


def make_explicit_stress_12():
    # Explicit 12-tournament stress test (c100 = 0, c000 = 3)
    rows = [
        "011111111111",
        "001100110011",
        "000110110101",
        "000011011001",
        "010001101100",
        "011000110011",
        "000100011011",
        "000010001110",
        "011001000111",
        "010101100011",
        "001110000001",
        "000010010000",
    ]
    return [[int(c) for c in r] for r in rows]


def build_B3_box_gf(L, d1, d2, w):
    m = len(L)
    lam = []
    for i in range(m):
        pr = 1
        for j in range(m):
            if i != j:
                pr = gmul(pr, w[i] ^ w[j])
        lam.append(ginv(pr))
    W = [[0] * m for _ in range(m)]
    for p in range(m):
        for q in range(m):
            if p != q and L[p][q]:
                W[p][q] = gmul(gmul(lam[p], lam[q]), gpow(w[p] ^ w[q], 3))
    wp = [[gpow(w[p], e) for e in range(max(d1, d2) + 1)] for p in range(m)]
    basis = [(i, j) for i in range(d1 + 1) for j in range(d2 + 1)]
    dim = len(basis)
    M = [[0] * dim for _ in range(dim)]
    for r1, (i1, j1) in enumerate(basis):
        for r2 in range(r1 + 1, dim):
            i2, j2 = basis[r2]
            s = 0
            for p in range(m):
                for q in range(m):
                    if W[p][q]:
                        t = gmul(gmul(wp[p][i1], wp[q][j1]), gmul(wp[q][i2], wp[p][j2]))
                        s ^= gmul(W[p][q], t)
            M[r1][r2] = s
            M[r2][r1] = s
    return M


def build_mixed_H_gf(w9, T_mask, P_mask):
    """Build 5 x 5 H_mixed_5x5 = [H_3 | H_2] on 9 vertices."""
    m = len(w9)
    lam = []
    for i in range(m):
        pr = 1
        for j in range(m):
            if i != j:
                pr = gmul(pr, w9[i] ^ w9[j])
        lam.append(ginv(pr))
    M = [[0] * 5 for _ in range(5)]
    for row in range(5):
        for sh in range(3):
            s = 0
            for i in range(m):
                if (T_mask >> i) & 1:
                    s ^= gmul(lam[i], gpow(w9[i], row + sh))
            M[row][sh] = s
        for sh in range(2):
            s = 0
            for i in range(m):
                if (P_mask >> i) & 1:
                    s ^= gmul(lam[i], gpow(w9[i], row + sh))
            M[row][3 + sh] = s
    return M


def build_M1_12_laurent(L, r, a, w_rem_l, prec):
    """
    Build exact 18 x 18 bordered matrix M^{(1)}_{12, L} on P_{4, 2} + F^3
    in precision-tracking Laurent arithmetic.
    rem = sorted(V minus {a}); w_rem_l aligns with rem.
    """
    rem = [u for u in range(12) if u != a]
    m = len(rem)  # 11
    r_idx = rem.index(r)
    ONE = l_const(1, prec)
    lam = []
    for i in range(m):
        pr = ONE
        for j in range(m):
            if i != j:
                pr = l_mul(pr, l_add(w_rem_l[i], w_rem_l[j]))
        lam.append(l_inv(pr))
    wp = [[ONE] for _ in range(m)]
    for p in range(m):
        for _ in range(1, 8):
            wp[p].append(l_mul(wp[p][-1], w_rem_l[p]))
    W = [[EXACT_ZERO] * m for _ in range(m)]
    for p in range(m):
        for q in range(m):
            if p != q and L[rem[p]][rem[q]]:
                d = l_add(w_rem_l[p], w_rem_l[q])
                d3 = l_mul(l_mul(d, d), d)
                W[p][q] = l_mul(l_mul(lam[p], lam[q]), d3)

    basis = [(i, j) for i in range(5) for j in range(3)]  # dim 15
    M = [[EXACT_ZERO] * 18 for _ in range(18)]
    # Box x Box
    for b1, (i1, j1) in enumerate(basis):
        for b2 in range(b1 + 1, 15):
            i2, j2 = basis[b2]
            s = EXACT_ZERO
            for p in range(m):
                for q in range(m):
                    if W[p][q][0] is not None:
                        t = l_mul(l_mul(wp[p][i1], wp[q][j1]), l_mul(wp[q][i2], wp[p][j2]))
                        s = l_add(s, l_mul(W[p][q], t))
            M[b1][b2] = s
            M[b2][b1] = s
    # Box x Borders (3 borders for T_a)
    T_idx = [p for p, u in enumerate(rem) if u != r and (L[u][a] ^ L[u][r])]
    for b1, (i1, j1) in enumerate(basis):
        w_r_j1 = wp[r_idx][j1]
        for sh in range(3):
            s = EXACT_ZERO
            for p in T_idx:
                d = l_add(w_rem_l[p], w_rem_l[r_idx])
                d3 = l_mul(l_mul(d, d), d)
                term = l_mul(l_mul(lam[p], d3), l_mul(wp[p][i1 + sh], w_r_j1))
                s = l_add(s, term)
            M[b1][15 + sh] = s
            M[15 + sh][b1] = s
    return M


def build_Mlim_18_laurent(L, R, r, a, wR_l, prec):
    """Build exact 18 x 18 limiting matrix M^{lim}_{18} from Proposition 4.1, Link 1."""
    m = len(R)  # 10
    ONE = l_const(1, prec)
    lam = []
    for i in range(m):
        pr = ONE
        for j in range(m):
            if i != j:
                pr = l_mul(pr, l_add(wR_l[i], wR_l[j]))
        lam.append(l_inv(pr))
    wp = [[ONE] for _ in range(m)]
    for p in range(m):
        for _ in range(1, 8):
            wp[p].append(l_mul(wp[p][-1], wR_l[p]))
    W = [[EXACT_ZERO] * m for _ in range(m)]
    for p in range(m):
        for q in range(m):
            if p != q and L[R[p]][R[q]]:
                d = l_add(wR_l[p], wR_l[q])
                d3 = l_mul(l_mul(d, d), d)
                W[p][q] = l_mul(l_mul(lam[p], lam[q]), d3)

    M = [[EXACT_ZERO] * 18 for _ in range(18)]
    # 0..9: W_{>=1} = (i, j) for 0<=i<=4, j in {0, 1}
    # 10..14: W_0 = X^i Y^2 for 0<=i<=4
    # 15..17: L_r for sh in {0, 1, 2}
    for i1 in range(5):
        for j1 in range(2):
            r1 = i1 * 2 + j1
            for i2 in range(5):
                for j2 in range(2):
                    r2 = i2 * 2 + j2
                    if r1 >= r2:
                        continue
                    s = EXACT_ZERO
                    for p in range(m):
                        for q in range(m):
                            if W[p][q][0] is not None:
                                t = l_mul(l_mul(wp[p][i1], wp[q][j1]), l_mul(wp[q][i2], wp[p][j2]))
                                s = l_add(s, l_mul(W[p][q], t))
                    M[r1][r2] = s
                    M[r2][r1] = s
    for i1 in range(5):
        for j1 in range(2):
            r1 = i1 * 2 + j1
            for i2 in range(5):
                r2 = 10 + i2
                s = EXACT_ZERO
                for p in range(m):
                    for q in range(m):
                        if W[p][q][0] is not None:
                            t = l_mul(l_mul(wp[p][i1 + 2], wp[q][j1]), wp[q][i2])
                            s = l_add(s, l_mul(W[p][q], t))
                if i1 == 4:
                    for p in range(m):
                        if L[r][R[p]]:
                            s = l_add(s, l_mul(lam[p], wp[p][i2 + j1]))
                M[r1][r2] = s
                M[r2][r1] = s
    for i1 in range(5):
        r1 = 10 + i1
        for i2 in range(i1 + 1, 5):
            r2 = 10 + i2
            s = EXACT_ZERO
            for p in range(m):
                for q in range(m):
                    if W[p][q][0] is not None:
                        s = l_add(s, l_mul(W[p][q], l_mul(wp[p][i1 + 2], wp[q][i2 + 2])))
            if i2 == 4:
                for p in range(m):
                    if L[R[p]][r]:
                        s = l_add(s, l_mul(lam[p], wp[p][i1 + 2]))
            if i1 == 4:
                for p in range(m):
                    if L[r][R[p]]:
                        s = l_add(s, l_mul(lam[p], wp[p][i2 + 2]))
            M[r1][r2] = s
            M[r2][r1] = s
    T_idx = [p for p, u in enumerate(R) if L[u][a] ^ L[u][r]]
    for i1 in range(5):
        r1 = 10 + i1
        for sh in range(3):
            s = EXACT_ZERO
            for p in T_idx:
                s = l_add(s, l_mul(lam[p], wp[p][i1 + sh]))
            M[r1][15 + sh] = s
            M[15 + sh][r1] = s
    return M


def build_Mlim_18_gf(L, R, r, a, wR):
    """Evaluate det(M^{lim}_{18}) directly in GF(2^16) at finite wR."""
    m = len(R)
    lam = []
    for i in range(m):
        pr = 1
        for j in range(m):
            if i != j:
                pr = gmul(pr, wR[i] ^ wR[j])
        lam.append(ginv(pr))
    wp = [[gpow(wR[p], e) for e in range(8)] for p in range(m)]
    W = [[0] * m for _ in range(m)]
    for p in range(m):
        for q in range(m):
            if p != q and L[R[p]][R[q]]:
                W[p][q] = gmul(gmul(lam[p], lam[q]), gpow(wR[p] ^ wR[q], 3))
    M = [[0] * 18 for _ in range(18)]
    for i1 in range(5):
        for j1 in range(2):
            r1 = i1 * 2 + j1
            for i2 in range(5):
                for j2 in range(2):
                    r2 = i2 * 2 + j2
                    if r1 >= r2:
                        continue
                    s = 0
                    for p in range(m):
                        for q in range(m):
                            if W[p][q]:
                                s ^= gmul(W[p][q], gmul(gmul(wp[p][i1], wp[q][j1]), gmul(wp[q][i2], wp[p][j2])))
                    M[r1][r2] = s
                    M[r2][r1] = s
    for i1 in range(5):
        for j1 in range(2):
            r1 = i1 * 2 + j1
            for i2 in range(5):
                r2 = 10 + i2
                s = 0
                for p in range(m):
                    for q in range(m):
                        if W[p][q]:
                            s ^= gmul(W[p][q], gmul(gmul(wp[p][i1 + 2], wp[q][j1]), wp[q][i2]))
                if i1 == 4:
                    for p in range(m):
                        if L[r][R[p]]:
                            s ^= gmul(lam[p], wp[p][i2 + j1])
                M[r1][r2] = s
                M[r2][r1] = s
    for i1 in range(5):
        r1 = 10 + i1
        for i2 in range(i1 + 1, 5):
            r2 = 10 + i2
            s = 0
            for p in range(m):
                for q in range(m):
                    if W[p][q]:
                        s ^= gmul(W[p][q], gmul(wp[p][i1 + 2], wp[q][i2 + 2]))
            if i2 == 4:
                for p in range(m):
                    if L[R[p]][r]:
                        s ^= gmul(lam[p], wp[p][i1 + 2])
            if i1 == 4:
                for p in range(m):
                    if L[r][R[p]]:
                        s ^= gmul(lam[p], wp[p][i2 + 2])
            M[r1][r2] = s
            M[r2][r1] = s
    T_idx = [p for p, u in enumerate(R) if L[u][a] ^ L[u][r]]
    for i1 in range(5):
        r1 = 10 + i1
        for sh in range(3):
            s = 0
            for p in T_idx:
                s ^= gmul(lam[p], wp[p][i1 + sh])
            M[r1][15 + sh] = s
            M[15 + sh][r1] = s
    return M


# ==============================================================================
# SECTION 1: Proposition 4.1 (Link 1) — Exact 1-Pair + 1-Peel Two-Scale Factorization
# ==============================================================================
def section1_verify_lemma_1_1():
    print("=== SECTION 1: Proposition 4.1 (Link 1) — Exact 1-Pair + 1-Peel Two-Scale Factorization ===")
    rng = random.Random(2026)
    p11 = paley_tournament(11)
    p11_src = [row[:] + [0] for row in p11] + [[1] * 11 + [0]]
    tours = [
        ("T12", trans_tournament(12)),
        ("C12", cyclic_tournament(12)),
        ("Barrier12", make_barrier_12()),
        ("Paley11+src", p11_src),
        ("ExplicitStress12", make_explicit_stress_12()),
        ("Rand12_A", random_tournament(12, rng)),
        ("Rand12_B", random_tournament(12, rng)),
    ]

    PREC = 10
    tested_in = 0
    tested_out = 0
    for name, L in tours:
        require_tournament(L, name)
        # Find winning ordered triples (r, a, v1) with BOTH v1 not in T_a and v1 in T_a (where available)
        w9 = rng.sample(range(100, 60000), 9)
        found_pair = {}
        for r, a, v1 in itertools.permutations(range(12), 3):
            in_T = L[v1][a] ^ L[v1][r]
            if in_T in found_pair:
                continue
            R1 = [u for u in range(12) if u not in (r, a, v1)]
            Tm = sum(((L[u][a] ^ L[u][r]) << i) for i, u in enumerate(R1))
            Pm = sum(((L[u][v1] ^ L[u][r]) << i) for i, u in enumerate(R1))
            dH = det_gf(build_mixed_H_gf(w9, Tm, Pm))
            if dH != 0:
                found_pair[in_T] = (r, a, v1, R1, dH)
            if len(found_pair) == 2:
                break
        require(len(found_pair) >= 1, f"No winning triple found on {name}")
        for in_T, (r, a, v1, R1, dH) in sorted(found_pair.items()):
            R = [u for u in range(12) if u not in (r, a)]
            # 1a. Verify Step 1: lim_{tau->inf} det M^{(1)}_{12, L} == det M^{lim}_{18} (val == 0, independent of alpha_r!)
            wR = rng.sample(range(100, 60000), 10)
            det_lim_gf = det_gf(build_Mlim_18_gf(L, R, r, a, wR))
            require(det_lim_gf != 0, f"det(M^{{lim}}_18) unexpectedly 0 on {name}")
            rem = [u for u in range(12) if u != a]
            vmap_R = {u: wR[i] for i, u in enumerate(R)}
            for alpha_r in (777, 1313):
                w_tau = [
                    l_monomial(alpha_r, -1, PREC) if u == r else l_const(vmap_R[u], PREC)
                    for u in rem
                ]
                res_tau = l_det(build_M1_12_laurent(L, r, a, w_tau, PREC))
                require(
                    res_tau[0] == 0 and res_tau[1][0] == det_lim_gf,
                    f"Step 1 mismatch on {name} (alpha_r={alpha_r}): {res_tau[0]}, {res_tau[1][0]} vs 0, {det_lim_gf}",
                )

            # 1b. Verify Step 2: lim_{z->inf} z^26 det M^{lim}_{18} == b1^{-26} (det H_mixed_5x5)^2 det B^{(3)}_9(P_{3,1})
            vmap_R1 = {u: w9[i] for i, u in enumerate(R1)}
            L9 = [[L[u][v] for v in R1] for u in R1]
            dB9 = det_gf(build_B3_box_gf(L9, 3, 1, w9))
            require(dB9 != 0, f"det B3_9 unexpectedly 0 on {name}")
            for b1 in (555, 919):
                w_z = [
                    l_monomial(b1, -1, PREC) if u == v1 else l_const(vmap_R1[u], PREC)
                    for u in R
                ]
                res_z = l_det(build_Mlim_18_laurent(L, R, r, a, w_z, PREC))
                pred = gmul(gpow(b1, -26), gmul(gpow(dH, 2), dB9))
                require(
                    res_z[0] == 26 and res_z[1][0] == pred and pred != 0,
                    f"Step 2 mismatch on {name} (in_T={in_T}, b1={b1}): {res_z[0]}, {res_z[1][0]} vs 26, {pred}",
                )
            if in_T:
                tested_in += 1
            else:
                tested_out += 1
    print(
        f"  [PASS] Exact Step 1 (tau^0, alpha_r-independent) & Step 2 (z^-26 * b1^-26 * (det H_mixed)^2 * det B3_9) "
        f"verified across {len(tours)} tournaments ({tested_out} with v1 not in T_a, {tested_in} with v1 in T_a)!"
    )


# ==============================================================================
# SECTION 2: Proposition 4.1 (Link 2) — Exact Hermite-Lagrange Criterion for H_mixed_5x5
# ==============================================================================
def section2_verify_lemma_2_1():
    print("\n=== SECTION 2: Proposition 4.1 (Link 2) — Exact Hermite-Lagrange Criterion for H_mixed_5x5 ===")
    rng = random.Random(2026)
    w9 = rng.sample(range(100, 60000), 9)

    # 2a. Exhaustive check of all 220 4-compositions of 9
    total_comp = 0
    nz_comp = 0
    for c00 in range(10):
        for c01 in range(10 - c00):
            for c10 in range(10 - c00 - c01):
                c11 = 9 - c00 - c01 - c10
                total_comp += 1
                Tm, Pm, idx = 0, 0, 0
                for b0, b1, cnt in [(0, 0, c00), (0, 1, c01), (1, 0, c10), (1, 1, c11)]:
                    for _ in range(cnt):
                        if b0:
                            Tm |= 1 << idx
                        if b1:
                            Pm |= 1 << idx
                        idx += 1
                d = det_gf(build_mixed_H_gf(w9, Tm, Pm))
                # Matroid-union packing: remove 1 from {00,01} and 1 from {10,11} leaving sum min(c',2) >= 6
                can_pack = False
                for r0 in (0, 1):
                    for r1 in (2, 3):
                        cc = [c00, c01, c10, c11]
                        if cc[r0] >= 1 and cc[r1] >= 1:
                            cc[r0] -= 1
                            cc[r1] -= 1
                            if sum(min(x, 2) for x in cc) >= 6:
                                can_pack = True
                                break
                    if can_pack:
                        break
                require((d != 0) == can_pack, f"Composition {(c00, c01, c10, c11)} mismatch: det!=0 is {d != 0} vs {can_pack}")
                if d != 0:
                    nz_comp += 1
    require(total_comp == 220 and nz_comp == 56, f"Unexpected counts: {nz_comp}/{total_comp}")
    print(f"  [PASS] All 220 4-compositions of 9 verified: {nz_comp} nonzero, {total_comp - nz_comp} zero, 0 mismatches!")

    # 2b. Verify Delta_HL and exact eps^{-7} Hermite-Lagrange pole across all 6 valid partition types!
    valid_parts = [(2, 2, 2, 3), (1, 2, 3, 3), (1, 2, 2, 4), (1, 1, 3, 4), (0, 3, 3, 3), (0, 2, 3, 4)]
    z0, z1, z2 = 101, 202, 303

    # Verify Delta_HL = (z0+z1)^2 (z0+z2)^2 (z1+z2)^4 explicitly on polynomial coefficients
    def poly_mul(p, q):
        out = [0] * (len(p) + len(q) - 1)
        for i, a in enumerate(p):
            for j, b in enumerate(q):
                out[i + j] ^= gmul(a, b)
        return out

    p_z0 = [z0, 1]
    p_z1 = [z1, 1]
    p_z2 = [z2, 1]
    p_z1_2 = poly_mul(p_z1, p_z1)
    p_z2_2 = poly_mul(p_z2, p_z2)
    hl_polys = [
        poly_mul(p_z1_2, p_z2_2),
        poly_mul(p_z0, p_z2_2) + [0],
        poly_mul(poly_mul(p_z0, p_z2_2), p_z1),
        poly_mul(p_z0, p_z1_2) + [0],
        poly_mul(poly_mul(p_z0, p_z1_2), p_z2),
    ]
    d_hl = det_gf(hl_polys)
    d_hl_pred = gmul(gmul(gpow(z0 ^ z1, 2), gpow(z0 ^ z2, 2)), gpow(z1 ^ z2, 4))
    require(d_hl == d_hl_pred and d_hl != 0, f"Delta_HL mismatch: {d_hl} vs {d_hl_pred}")

    PREC = 8
    ONE = l_const(1, PREC)
    for part in valid_parts:
        # Place two largest atoms (part[3], part[2]) into (0, 0) and (1, 0) (opposite sides of T_a!)
        # and (part[1], part[0]) into (0, 1) and (1, 1)
        atom_counts = [(0, 0, part[3]), (1, 0, part[2]), (0, 1, part[1]), (1, 1, part[0])]
        # Extract B0 (1 from (0,0), 1 from (1,0)), then greedily extract two 3-bases B1, B2 from remaining 7!
        rem_atoms = {(b0, b1): cnt for b0, b1, cnt in atom_counts}
        B0 = [(0, 0), (1, 0)]
        rem_atoms[(0, 0)] -= 1
        rem_atoms[(1, 0)] -= 1
        # Pick 3 distinct atoms twice (always pick from the 3 largest remaining counts)
        B_list = []
        for _ in range(2):
            avail = sorted([(cnt, key) for key, cnt in rem_atoms.items() if cnt > 0], reverse=True)
            require(len(avail) >= 3, f"Failed to extract 3-base for partition {part}")
            blk = [avail[k][1] for k in range(3)]
            for key in blk:
                rem_atoms[key] -= 1
            B_list.append(blk)
        B1, B2 = B_list
        pts = B0 + B1 + B2  # 8 points on R0
        ys = rng.sample(range(10, 50000), 8)
        zs = [z0, z0, z1, z1, z1, z2, z2, z2]
        w_l = [l_add(l_const(zs[i], PREC), l_monomial(ys[i], 1, PREC)) for i in range(8)]
        lam = []
        for i in range(8):
            pr = ONE
            for j in range(8):
                if i != j:
                    pr = l_mul(pr, l_add(w_l[i], w_l[j]))
            lam.append(l_inv(pr))
        wp = [[ONE] for _ in range(8)]
        for i in range(8):
            for _ in range(1, 8):
                wp[i].append(l_mul(wp[i][-1], w_l[i]))
        H_l = [[EXACT_ZERO] * 5 for _ in range(5)]
        for row in range(5):
            for sh in range(3):
                s = EXACT_ZERO
                for i in range(8):
                    if pts[i][0]:
                        s = l_add(s, l_mul(lam[i], wp[i][row + sh]))
                H_l[row][sh] = s
            for sh in range(2):
                s = EXACT_ZERO
                for i in range(8):
                    if pts[i][1]:
                        s = l_add(s, l_mul(lam[i], wp[i][row + sh]))
                H_l[row][3 + sh] = s
        res = l_det(H_l)
        # Compute closed-form prediction: c0 * det(W1) * det(W2) / ((z0+z1)^4 (z0+z2)^4 (z1+z2)^6)
        c0 = ginv(ys[0] ^ ys[1])

        def det_W(yb, blk):
            lm = []
            for i in range(3):
                pr = 1
                for j in range(3):
                    if i != j:
                        pr = gmul(pr, yb[i] ^ yb[j])
                lm.append(ginv(pr))
            W2 = [[0, 0], [0, 0]]
            for r in range(2):
                for i in range(3):
                    if blk[i][0]:
                        W2[r][0] ^= gmul(lm[i], gpow(yb[i], r))
                    if blk[i][1]:
                        W2[r][1] ^= gmul(lm[i], gpow(yb[i], r))
            return det_gf(W2)

        dW1 = det_W(ys[2:5], B1)
        dW2 = det_W(ys[5:8], B2)
        denom = gmul(gmul(gpow(z0 ^ z1, 4), gpow(z0 ^ z2, 4)), gpow(z1 ^ z2, 6))
        pred = gmul(ginv(denom), gmul(c0, gmul(dW1, dW2)))
        require(
            res[0] == -7 and res[1][0] == pred and pred != 0,
            f"Hermite-Lagrange mismatch on {part}: {res[0]}, {res[1][0]} vs -7, {pred}",
        )
    print("  [PASS] Exact Delta_HL & eps^{-7} closed-form Hermite-Lagrange identity verified on all 6/6 valid partition types!")


# ==============================================================================
# SECTION 3: Proposition 4.1 (Link 3) — Unique-Exception N = 12 Triple Classification
# ==============================================================================
def is_winning_triple(L, r, a, b):
    R1 = [u for u in range(12) if u not in (r, a, b)]
    c = [0, 0, 0, 0]
    for u in R1:
        c[(L[u][a] ^ L[u][r]) * 2 + (L[u][b] ^ L[u][r])] += 1
    c.sort()
    return c[3] <= 4 and sum(min(x, 2) for x in c) >= 6


def count_winning_triples(L):
    return sum(1 for r, a, b in itertools.combinations(range(12), 3) if is_winning_triple(L, r, a, b))


def section3_verify_lemma_3_1():
    print("\n=== SECTION 3: Proposition 4.1 (Link 3) — Unique-Exception N = 12 Triple Classification ===")
    # 3a. Exhaustive verification of Case 2 Step 3 (all 64 completions of A00 = C5)
    edges_4 = list(itertools.combinations([8, 9, 10, 11], 2))
    c5_ok = 0
    for mask in range(64):
        M = [[0] * 12 for _ in range(12)]
        M[1][0] = M[0][2] = M[1][2] = 1
        for u in range(3, 12):
            M[0][u] = 1
        for u in range(3, 8):
            M[1][u] = M[2][u] = 1
        for u in (8, 9):
            M[1][u] = 1
            M[u][2] = 1
        for u in (10, 11):
            M[u][1] = 1
            M[2][u] = 1
        for i in range(5):
            for d in (1, 2):
                M[3 + i][3 + (i + d) % 5] = 1
        for x in range(3, 8):
            for y in (8, 9):
                M[y][x] = 1
            for z in (10, 11):
                M[x][z] = 1
        for bit, (u, v) in enumerate(edges_4):
            if (mask >> bit) & 1:
                M[u][v] = 1
            else:
                M[v][u] = 1
        # Identify sink a2 of A01={8,9}
        a2 = 9 if M[8][9] else 8
        if is_winning_triple(M, 0, 3, a2) or is_winning_triple(M, 1, 3, a2):
            c5_ok += 1
    require(c5_ok == 64, f"C5 2-triple cover failed: {c5_ok}/64")
    print("  [PASS] Case 2 Step 3 (A00 = C5): 64/64 completions killed by ONLY {0, k, a2} and {1, k, a2}!")

    # 3b. Exhaustive verification of Case 2 Step 4 (all 4,096 completions of src -> C3 -> sink with 8->9, 10->11)
    edges_12 = [
        (4, 8), (4, 9), (4, 10), (4, 11),
        (7, 8), (7, 9), (7, 10), (7, 11),
        (8, 10), (8, 11), (9, 10), (9, 11),
    ]

    def make_sc3t(mask12):
        M = [[0] * 12 for _ in range(12)]
        M[1][0] = M[0][2] = M[1][2] = 1
        for u in range(3, 12):
            M[0][u] = 1
        for u in range(3, 8):
            M[1][u] = M[2][u] = 1
        for u in (8, 9):
            M[1][u] = 1
            M[u][2] = 1
        for u in (10, 11):
            M[u][1] = 1
            M[2][u] = 1
        for u in (3, 5, 6, 7):
            M[4][u] = 1
        for u in (3, 5, 6):
            M[u][7] = 1
        M[3][5] = M[5][6] = M[6][3] = 1
        for u in (3, 5, 6):
            for y in (8, 9):
                M[y][u] = 1
            for z in (10, 11):
                M[u][z] = 1
        M[8][9] = 1
        M[10][11] = 1
        for bit, (u, v) in enumerate(edges_12):
            if (mask12 >> bit) & 1:
                M[u][v] = 1
            else:
                M[v][u] = 1
        return M

    surv = list(range(4096))
    # Step 4.1: 1-swaps on s=4, t=7
    surv = [m for m in surv if not any(is_winning_triple(make_sc3t(m), *t) for t in [(0, 1, 4), (1, 2, 4), (0, 2, 7), (1, 2, 7)])]
    require(len(surv) == 144, f"Step 4.1 expected 144 survivors, got {len(surv)}")
    # Step 4.2: 2-swaps {0, k, y}
    surv = [m for m in surv if not any(is_winning_triple(make_sc3t(m), *t) for t in [(0, 3, 9), (0, 3, 10), (0, 3, 8), (0, 3, 11)])]
    require(len(surv) == 5, f"Step 4.2 expected 5 survivors, got {len(surv)}")
    # Step 4.3: 2-swaps {1, k, a2} and {1, k, a1}
    surv = [m for m in surv if not any(is_winning_triple(make_sc3t(m), *t) for t in [(1, 3, 9), (1, 3, 8)])]
    require(len(surv) == 1, f"Step 4.3 expected 1 unique survivor, got {len(surv)}")
    M_uniq = make_sc3t(surv[0])
    require(count_winning_triples(M_uniq) == 0, "Unique survivor unexpectedly had a winning triple!")

    # Verify Seidel-switching {1, b2=11} transforms M_uniq EXACTLY into canonical T4[C3, C3, C3, C3]!
    M_sw = seidel_switch(M_uniq, {1, 11})
    # Exact vertex order: K0=[0, 8, 11], K1=[2, 4, 9], K2=[3, 5, 6], K3=[1, 10, 7]
    # Check each C3 orientation: 0->8->11->0, 2->4->9->2, 3->5->6->3, 1->10->7->1, and Ki -> Kj for i < j!
    order = [0, 8, 11, 2, 4, 9, 3, 5, 6, 1, 10, 7]
    L_canon = make_t4_c3()
    for i in range(12):
        for j in range(12):
            require(
                M_sw[order[i]][order[j]] == L_canon[i][j],
                f"Seidel-switch isomorphism mismatch at ({i}, {j}): {M_sw[order[i]][order[j]]} vs {L_canon[i][j]}",
            )
    print("  [PASS] Case 2 Step 4 (src->C3->sink): 4,096 -> 144 -> 5 -> 1 unique tournament, exact Seidel({1, b2}) == T4[C3^4]!")

    # 3c. Stress test across 200+ diverse 12-tournaments (all 64 4-block blowups, 40 3-block blowups, extremes, random)
    rng = random.Random(2026)
    T3 = trans_tournament(3)
    C3 = cyclic_tournament(3)
    T4 = trans_tournament(4)
    B_0C3 = [[0, 1, 1, 1], [0, 0, 1, 0], [0, 0, 0, 1], [0, 1, 0, 0]]
    B_C33 = [[0, 1, 0, 1], [0, 0, 1, 1], [1, 0, 0, 1], [0, 0, 0, 0]]
    B_St4 = [[0, 1, 1, 0], [0, 0, 1, 1], [0, 0, 0, 1], [1, 0, 0, 0]]
    zero_hits = 0
    total_tested = 0
    for outer_name, outer in [("T4", T4), ("0C3", B_0C3), ("C33", B_C33), ("St4", B_St4)]:
        for comb in itertools.product((T3, C3), repeat=4):
            L = make_block_tour(outer, comb)
            c = count_winning_triples(L)
            total_tested += 1
            if c == 0:
                require(outer_name in ("T4", "St4") and all(b is C3 for b in comb), f"Unexpected 0-witness 4-block blowup: {outer_name}")
                if outer_name == "St4":
                    # St4 = Seidel(T4, {3}) -> switching block 3 ({9,10,11}) yields T4[C3^4] in block order [0, 3, 1, 2]!
                    L_sw = seidel_switch(L, {9, 10, 11})
                    ord_st4 = [0, 1, 2, 9, 10, 11, 3, 4, 5, 6, 7, 8]
                    for ii in range(12):
                        for jj in range(12):
                            require(L_sw[ord_st4[ii]][ord_st4[jj]] == L_canon[ii][jj], "St4[C3^4] Seidel equivalence failed")
                zero_hits += 1
    require(zero_hits == 2, f"Expected exactly 2 zero-witness 4-block blowups (T4[C3^4] & St4[C3^4]), got {zero_hits}")

    for outer in (T3, C3):
        for comb in itertools.combinations_with_replacement((T4, B_0C3, B_C33, B_St4), 3):
            L = make_block_tour(outer, comb)
            total_tested += 1
            require(count_winning_triples(L) >= 1, "3-block blowup had 0 winning triples!")

    p11 = paley_tournament(11)
    extras = [
        trans_tournament(12),
        cyclic_tournament(12),
        make_barrier_12(),
        make_explicit_stress_12(),
        [row[:] + [0] for row in p11] + [[1] * 11 + [0]],
        [row[:] + [1] for row in p11] + [[0] * 11 + [0]],
    ] + [random_tournament(12, rng) for _ in range(100)]
    for L in extras:
        total_tested += 1
        require(count_winning_triples(L) >= 1, "Extreme/random 12-tournament had 0 winning triples!")
    print(f"  [PASS] Stress test across {total_tested} 12-tournaments (64 4-block, 40 3-block, 106 extreme+random): ONLY T4[C3^4] has 0 winning triples!")


# ==============================================================================
# SECTION 4: Closing the Unique Exception T4[C3, C3, C3, C3] via Proposition 4.1 (Link 4)
# ==============================================================================
def build_M3pair_12_laurent(L, P1, P2, P3, w_rem_l, prec):
    """Build exact 18 x 18 3-pair coalesced matrix (Proposition 4.1, Link 4, D = 0) on P_{2, 2} + F^9."""
    pairs = [P1, P2, P3]  # each (a_k, r_k)
    dropped = {a for a, _ in pairs}
    rem = [u for u in range(12) if u not in dropped]
    m = len(rem)  # 9
    r_idxs = [rem.index(r) for _, r in pairs]
    ONE = l_const(1, prec)
    lam = []
    for i in range(m):
        pr = ONE
        for j in range(m):
            if i != j:
                pr = l_mul(pr, l_add(w_rem_l[i], w_rem_l[j]))
        lam.append(l_inv(pr))
    wp = [[ONE] for _ in range(m)]
    for p in range(m):
        for _ in range(1, 6):
            wp[p].append(l_mul(wp[p][-1], w_rem_l[p]))
    W = [[EXACT_ZERO] * m for _ in range(m)]
    for p in range(m):
        for q in range(m):
            if p != q and L[rem[p]][rem[q]]:
                d = l_add(w_rem_l[p], w_rem_l[q])
                d3 = l_mul(l_mul(d, d), d)
                W[p][q] = l_mul(l_mul(lam[p], lam[q]), d3)

    basis = [(i, j) for i in range(3) for j in range(3)]  # dim 9
    M = [[EXACT_ZERO] * 18 for _ in range(18)]
    for b1, (i1, j1) in enumerate(basis):
        for b2 in range(b1 + 1, 9):
            i2, j2 = basis[b2]
            s = EXACT_ZERO
            for p in range(m):
                for q in range(m):
                    if W[p][q][0] is not None:
                        t = l_mul(l_mul(wp[p][i1], wp[q][j1]), l_mul(wp[q][i2], wp[p][j2]))
                        s = l_add(s, l_mul(W[p][q], t))
            M[b1][b2] = s
            M[b2][b1] = s
    # Borders (3 per pair; D == 0 verified below)
    for k, (ak, rk) in enumerate(pairs):
        ridx = r_idxs[k]
        T_idx = [p for p, u in enumerate(rem) if u != rk and (L[u][ak] ^ L[u][rk])]
        for b1, (i1, j1) in enumerate(basis):
            wrj = wp[ridx][j1]
            for sh in range(3):
                s = EXACT_ZERO
                for p in T_idx:
                    d = l_add(w_rem_l[p], w_rem_l[ridx])
                    d3 = l_mul(l_mul(d, d), d)
                    s = l_add(s, l_mul(l_mul(lam[p], d3), l_mul(wp[p][i1 + sh], wrj)))
                col = 9 + 3 * k + sh
                M[b1][col] = s
                M[col][b1] = s
    return M


def section4_verify_t4_c3_closure():
    print("\n=== SECTION 4: Closing the Unique Exception T4[C3, C3, C3, C3] via Proposition 4.1 (Link 4) ===")
    rng = random.Random(2026)
    L_star = make_t4_c3()
    P1, P2, P3 = (0, 6), (1, 8), (2, 7)
    R6 = [3, 4, 5, 9, 10, 11]

    # 4a. Check D = 0 and |T(P_k) cap R6| = 3 across L_star and 50 random Seidel switchings!
    switch_sets = [set(), {1, 11}] + [
        {v for v in range(12) if rng.randint(0, 1)} for _ in range(50)
    ]
    for sw in switch_sets:
        L = seidel_switch(L_star, sw)
        for Pa, Pb in [(P1, P2), (P1, P3), (P2, P3)]:
            f_ab = L[Pb[0]][Pa[0]] ^ L[Pb[0]][Pa[1]] ^ L[Pb[1]][Pa[0]] ^ L[Pb[1]][Pa[1]]
            require(f_ab == 0, f"f({Pa}, {Pb}) != 0 after Seidel switch {sw}")
        for Pk in (P1, P2, P3):
            sz = sum(L[u][Pk[0]] ^ L[u][Pk[1]] for u in R6)
            require(sz == 3, f"|T({Pk}) cap R6| = {sz} != 3 after Seidel switch {sw}")
    print(f"  [PASS] Explicit D=0 witness P1={P1}, P2={P2}, P3={P3} verified on T4[C3^4] and {len(switch_sets)-1} Seidel switchings!")

    # 4b. Exact tau^18 Proposition 4.1 (Link 4) Laurent identity on T4[C3^4] and a random Seidel switching!
    PREC = 8
    w6 = rng.sample(range(100, 60000), 6)
    lam6 = []
    for i in range(6):
        pr = 1
        for j in range(6):
            if i != j:
                pr = gmul(pr, w6[i] ^ w6[j])
        lam6.append(ginv(pr))
    rem = sorted([6, 8, 7] + R6)
    vmap = {u: w6[i] for i, u in enumerate(R6)}
    a1, a2, a3 = 101, 202, 303
    vmap[6], vmap[8], vmap[7] = a1, a2, a3
    w_tau = [
        l_monomial(vmap[u], -1, PREC) if u in (6, 8, 7) else l_const(vmap[u], PREC)
        for u in rem
    ]
    for label, sw in [("T4[C3^4]", set()), ("Seidel-switched T4[C3^4]", {0, 1, 5, 7, 11})]:
        L = seidel_switch(L_star, sw)
        res = l_det(build_M3pair_12_laurent(L, P1, P2, P3, w_tau, PREC))
        # Predicted: ((a1+a2)(a1+a3)(a2+a3))^6 * (det H1 det H2 det H3)^2
        dH_prod = 1
        for ak, rk in (P1, P2, P3):
            H3 = [[0] * 3 for _ in range(3)]
            for row in range(3):
                for sh in range(3):
                    s = 0
                    for i, u in enumerate(R6):
                        if L[u][ak] ^ L[u][rk]:
                            s ^= gmul(lam6[i], gpow(w6[i], row + sh))
                    H3[row][sh] = s
            dH = det_gf(H3)
            require(dH != 0, f"det(H3) == 0 on {label}")
            dH_prod = gmul(dH_prod, dH)
        V = gmul(gmul(a1 ^ a2, a1 ^ a3), a2 ^ a3)
        pred = gmul(gpow(V, 6), gpow(dH_prod, 2))
        require(
            res[0] == -18 and res[1][0] == pred and pred != 0,
            f"Proposition 4.1 (Link 4) tau^18 mismatch on {label}: {res[0]}, {res[1][0]} vs -18, {pred}",
        )
    print("  [PASS] Exact tau^18 Proposition 4.1 (Link 4) factorization verified in strict Laurent arithmetic on T4[C3^4] & Seidel switch!")


def main():
    t0 = time.perf_counter()
    section1_verify_lemma_1_1()
    section2_verify_lemma_2_1()
    section3_verify_lemma_3_1()
    section4_verify_t4_c3_closure()
    elapsed = time.perf_counter() - t0
    print(f"\nALL 4 SECTIONS PASSED with 0 errors in {elapsed:.2f}s!")


if __name__ == "__main__":
    main()
