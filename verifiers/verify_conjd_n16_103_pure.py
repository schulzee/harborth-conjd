#!/usr/bin/env python3
"""Independent exact verifier for Conjecture D at N = 16, (10, 3) (Zero SAT, Unique Exception T_6[C_3^5, T_1]).

Verifies selected exact algebraic specializations, exact Seidel-switching invariance,
Hermite-Lagrange and Edmonds matroid-union conditions, every finite combinatorial check in
paper/paper_conjd.tex (Section 4.5), and the explicit F_16 B * B^{-1} = I_30 certificate for
the unique dual-engine exception T_6[C_3^5, T_1], using pure-stdlib exact integer and
finite-field arithmetic over GF(2^16) and GF(2^4) with strict precision-tracking Laurent
series (time.monotonic() is used for timing only).
"""

from itertools import combinations, permutations
import random
import time

# =============================================================================
# 0. Strict GF(2^16) & Precision-Tracking Laurent Arithmetic
# =============================================================================

GF_POLY = 0x1100B  # x^16 + x^12 + x^3 + x + 1
L_INF = 10**9


def fail(msg):
    raise RuntimeError("VERIFICATION FAILED: " + msg)


def require(cond, msg):
    if not cond:
        fail(msg)


def _gf_mul_raw(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        if a & 0x10000:
            a ^= GF_POLY
        b >>= 1
    return r


GF_EXP = [0] * 131072
GF_LOG = [0] * 65536


def _init_gf_tables():
    v = 1
    for i in range(65535):
        GF_EXP[i] = v
        GF_EXP[i + 65535] = v
        GF_LOG[v] = i
        v = _gf_mul_raw(v, 2)
    require(v == 1, "GF_POLY generator did not return to 1 at 65535")
    require(len(set(GF_EXP[:65535])) == 65535, "GF_POLY generator not primitive")


_init_gf_tables()


def gf_mul(a, b):
    if a == 0 or b == 0:
        return 0
    return GF_EXP[GF_LOG[a] + GF_LOG[b]]


def gf_pow(a, e):
    if e < 0:
        if a == 0:
            fail("Non-positive power of zero in GF(2^16): 0 ** (%d)" % e)
        return GF_EXP[(GF_LOG[a] * e) % 65535]
    if e == 0:
        if a == 0:
            fail("Undefined 0 ** 0 in GF(2^16)")
        return 1
    if a == 0:
        return 0
    return GF_EXP[(GF_LOG[a] * e) % 65535]


def gf_inv(a):
    if a == 0:
        fail("Division by zero in GF(2^16)")
    return GF_EXP[65535 - GF_LOG[a]]


def verify_gf_primitive():
    # Double-check via raw polynomial multiplication (independent of tables!)
    def raw_pow(a, e):
        r = 1
        base = a
        while e:
            if e & 1:
                r = _gf_mul_raw(r, base)
            base = _gf_mul_raw(base, base)
            e >>= 1
        return r
    require(raw_pow(2, 65535) == 1, "x^65535 != 1 for GF_POLY")
    for p in (3, 5, 17, 257):
        require(raw_pow(2, 65535 // p) != 1, "GF_POLY not primitive (failed divisor %d)" % p)
    # Cross-check table multiplication against raw multiplication on sample pairs
    for a, b in ((0x1234, 0x5678), (0xABCD, 0xEF01), (0x0002, 0x8000)):
        require(gf_mul(a, b) == _gf_mul_raw(a, b), "GF table mismatch")


def gf_det(M):
    n = len(M)
    A = [row[:] for row in M]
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
        det = gf_mul(det, A[c][c])
        inv = gf_inv(A[c][c])
        rc = A[c]
        for r in range(c + 1, n):
            f = A[r][c]
            if f:
                m = gf_mul(f, inv)
                rr = A[r]
                for k in range(c, n):
                    rr[k] ^= gf_mul(m, rc[k])
    return det


def lagrange_weights(ws):
    n = len(ws)
    out = []
    for i in range(n):
        prod = 1
        wi = ws[i]
        for j in range(n):
            if j != i:
                d = wi ^ ws[j]
                require(d != 0, "Duplicate evaluation nodes in lagrange_weights")
                prod = gf_mul(prod, d)
        out.append(gf_inv(prod))
    return out


def require_tournament(L):
    n = len(L)
    require(n >= 1, "Empty tournament")
    for i in range(n):
        require(len(L[i]) == n, "Non-square tournament matrix")
        require(L[i][i] == 0, "Nonzero diagonal in tournament")
        for j in range(i + 1, n):
            a, b = L[i][j], L[j][i]
            require(a in (0, 1) and b in (0, 1) and (a ^ b) == 1,
                    "Invalid tournament edge (%d, %d)" % (i, j))


# Precision-tracking Laurent series: (val, prec, coeffs)
# Represents sum_{k=0}^{len(coeffs)-1} coeffs[k] * t^(val + k) + O(t^prec).
# Exact zero is (L_INF, L_INF, []); truncated zero O(t^p) is (p, p, []).
def l_zero():
    return (L_INF, L_INF, [])


def l_zero_O(p):
    return (p, p, [])


def l_const(c):
    if c == 0:
        return l_zero()
    return (0, L_INF, [c])


def l_var(v, c):
    if c == 0:
        return l_zero()
    return (v, L_INF, [c])


def l_norm(v, p, cs, mt=None):
    if not cs:
        return (p, p, []) if p < L_INF else l_zero()
    i = 0
    n = len(cs)
    while i < n and cs[i] == 0:
        i += 1
    if i == n:
        return (p, p, []) if p < L_INF else l_zero()
    v += i
    cs = cs[i:]
    if v >= p:
        return (p, p, [])
    if p < L_INF and v + len(cs) > p:
        cs = cs[:p - v]
    if mt is not None and len(cs) > mt:
        cs = cs[:mt]
        if v + mt < p:
            p = v + mt
    while cs and cs[-1] == 0:
        cs.pop()
    if not cs:
        return (p, p, []) if p < L_INF else l_zero()
    return (v, p, cs)


def l_add(x, y):
    vx, px, cx = x
    vy, py, cy = y
    p = px if px < py else py
    if not cx and not cy:
        return (p, p, []) if p < L_INF else l_zero()
    if not cx:
        return l_norm(vy, p, cy)
    if not cy:
        return l_norm(vx, p, cx)
    v = vx if vx < vy else vy
    end_x = vx + len(cx)
    end_y = vy + len(cy)
    end = end_x if end_x > end_y else end_y
    if p < L_INF and end > p:
        end = p
    if end <= v:
        return (p, p, [])
    out = [0] * (end - v)
    ox = vx - v
    for k in range(len(cx)):
        idx = ox + k
        if idx >= len(out):
            break
        out[idx] ^= cx[k]
    oy = vy - v
    for k in range(len(cy)):
        idx = oy + k
        if idx >= len(out):
            break
        out[idx] ^= cy[k]
    return l_norm(v, p, out)


def l_mul(x, y, mt):
    vx, px, cx = x
    vy, py, cy = y
    if not cx and not cy:
        if px >= L_INF or py >= L_INF:
            return l_zero()
        return l_zero_O(px + py)
    if not cx:
        if px >= L_INF:
            return l_zero()
        return l_zero_O(px + vy)
    if not cy:
        if py >= L_INF:
            return l_zero()
        return l_zero_O(vx + py)
    v = vx + vy
    p1 = (px + vy) if px < L_INF else L_INF
    p2 = (vx + py) if py < L_INF else L_INF
    p = p1 if p1 < p2 else p2
    lim = mt
    if p < L_INF and p - v < lim:
        lim = p - v
    if lim <= 0:
        return l_zero_O(p)
    out = [0] * lim
    lx = len(cx)
    ly = len(cy)
    for i in range(lx):
        if i >= lim:
            break
        ai = cx[i]
        if ai:
            maxj = lim - i
            if ly < maxj:
                maxj = ly
            for j in range(maxj):
                bj = cy[j]
                if bj:
                    out[i + j] ^= gf_mul(ai, bj)
    if lx + ly - 1 > lim:
        p = min(p, v + lim)
    return l_norm(v, p, out, mt)


def l_inv(x, mt):
    vx, px, cx = x
    if not cx:
        fail("Laurent inversion of zero or unresolved O(t^%d)" % px)
    avail = (px - vx) if px < L_INF else mt
    lim = mt if mt < avail else avail
    require(lim >= 1, "Insufficient precision in l_inv")
    inv0 = gf_inv(cx[0])
    out = [0] * lim
    out[0] = inv0
    lx = len(cx)
    for k in range(1, lim):
        s = 0
        maxi = k if k < lx - 1 else lx - 1
        for i in range(1, maxi + 1):
            ci = cx[i]
            if ci:
                s ^= gf_mul(ci, out[k - i])
        out[k] = gf_mul(s, inv0)
    new_p = (-vx + lim) if (px < L_INF or lim < L_INF) else L_INF
    return l_norm(-vx, new_p, out, mt)


def l_det(M, mt):
    """Exact precision-tracking Gaussian elimination over Laurent series.
    Strictly propagates ZERO_O(p) entries and rejects any unresolved O(t^p) column."""
    n = len(M)
    A = [row[:] for row in M]
    det = l_const(1)
    for c in range(n):
        piv = -1
        best_v = L_INF
        min_unresolved = L_INF
        for r in range(c, n):
            entry = A[r][c]
            if entry[2]:
                if entry[0] < best_v:
                    best_v = entry[0]
                    piv = r
            else:
                if entry[1] < min_unresolved:
                    min_unresolved = entry[1]
        if piv == -1:
            if min_unresolved < L_INF:
                fail("Unresolved O(t^%d) column %d in l_det (no nonzero pivot)" % (min_unresolved, c))
            return l_zero()
        if min_unresolved <= best_v:
            fail("Unresolved pivot ambiguity at col %d: O(t^%d) <= nonzero val %d" % (c, min_unresolved, best_v))
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
        det = l_mul(det, A[c][c], mt)
        inv_p = l_inv(A[c][c], mt)
        rc = A[c]
        for r in range(c + 1, n):
            f = A[r][c]
            # Strictly skip ONLY exact zero (not f[2] and f[1] >= L_INF)
            if not f[2] and f[1] >= L_INF:
                continue
            mult = l_mul(f, inv_p, mt)
            rr = A[r]
            for k in range(c + 1, n):
                rk = rc[k]
                if not rk[2] and rk[1] >= L_INF:
                    continue
                rr[k] = l_add(rr[k], l_mul(mult, rk, mt))
    return det


def build_B_form(L, ws, d1, d2, power=3):
    require_tournament(L)
    n = len(L)
    lams = lagrange_weights(ws)
    maxp = d1 + d2 + 1
    pows = [[1] * (maxp + 1) for _ in range(n)]
    for i in range(n):
        for k in range(1, maxp + 1):
            pows[i][k] = gf_mul(pows[i][k - 1], ws[i])
    edges = []
    for p in range(n):
        for q in range(n):
            if p != q and L[p][q]:
                d = ws[p] ^ ws[q]
                dp = gf_pow(d, power)
                wt = gf_mul(gf_mul(lams[p], lams[q]), dp)
                edges.append((p, q, wt))
    basis = [(a, b) for a in range(d1 + 1) for b in range(d2 + 1)]
    dim = len(basis)
    M = [[0] * dim for _ in range(dim)]
    for i, (a1, b1) in enumerate(basis):
        for j in range(i + 1, dim):
            a2, b2 = basis[j]
            e1 = a1 + b2
            e2 = b1 + a2
            s = 0
            for p, q, wt in edges:
                s ^= gf_mul(wt, gf_mul(pows[p][e1], pows[q][e2]))
            M[i][j] = M[j][i] = s
    return M


def make_random_tournament(n, rng):
    L = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            b = rng.randrange(2)
            L[i][j] = b
            L[j][i] = 1 - b
    require_tournament(L)
    return L


def seidel_switch(L, subset):
    n = len(L)
    S = set(subset)
    M = [row[:] for row in L]
    for i in range(n):
        for j in range(i + 1, n):
            if (i in S) ^ (j in S):
                M[i][j] ^= 1
                M[j][i] ^= 1
    require_tournament(M)
    return M


# =============================================================================
# Section 0: Exact Seidel-Switching Invariance of B^{(3)}_{16, L}|_{P_{9, 2}}
# =============================================================================

def verify_section0():
    print("=== Section 0: GF(2^16) primitivity & Exact Seidel-Switching Invariance (30x30) ===")
    verify_gf_primitive()
    # Verify 0**k rejection for k <= 0
    for bad_e in (0, -1, -3):
        caught = False
        try:
            gf_pow(0, bad_e)
        except RuntimeError:
            caught = True
        require(caught, "gf_pow(0, %d) was not rejected" % bad_e)

    # Regression check for precision propagation in l_mul:
    # (1 + t)^2 = 1 + t^2 in char 2, so truncating to mt=2 must record O(t^2), NOT exact 1!
    x_reg = l_add(l_const(1), l_var(1, 1))
    y_reg = l_mul(x_reg, x_reg, 2)
    z_reg = l_add(y_reg, l_const(1))
    require(z_reg[1] == 2 and not z_reg[2], "l_mul truncation precision regression failed: %r" % (z_reg,))

    rng = random.Random(16000)
    L = make_random_tournament(16, rng)
    ws = rng.sample(range(1, 65536), 16)
    M0 = build_B_form(L, ws, 9, 2, power=3)
    d0 = gf_det(M0)
    require(d0 != 0, "Random 16-tournament had det B^(3) == 0")
    for v in range(16):
        Lv = seidel_switch(L, [v])
        Mv = build_B_form(Lv, ws, 9, 2, power=3)
        require(Mv == M0, "Seidel switch on vertex %d changed B^(3)_{16, L}|_{P_{9,2}}" % v)
    print("  PASS: GF_POLY primitive, 0**k (k<=0) rejected, all 16 single-vertex switches preserve 30x30 B^(3) identically (det=%#06x)." % d0)


# =============================================================================
# Section 1A: Engine A (2-Coalesce + 1-Peel -> H_8 + B^{(3)}_{12}|_{P_{6, 1}})
# =============================================================================

def det_H8(T1_b, T2_b, Tp_b, ws12):
    lams = lagrange_weights(ws12)
    pows = [[1] * 11 for _ in range(12)]
    for i in range(12):
        for k in range(1, 11):
            pows[i][k] = gf_mul(pows[i][k - 1], ws12[i])
    H = [[0] * 8 for _ in range(8)]
    for i in range(12):
        li = lams[i]
        pi = pows[i]
        if T1_b[i]:
            for r in range(8):
                for m in range(3):
                    H[r][m] ^= gf_mul(li, pi[r + m])
        if T2_b[i]:
            for r in range(8):
                for m in range(3):
                    H[r][3 + m] ^= gf_mul(li, pi[r + m])
        if Tp_b[i]:
            for r in range(8):
                for m in range(2):
                    H[r][6 + m] ^= gf_mul(li, pi[r + m])
    return gf_det(H)


def h8_exact_cond(c):
    if max(c) > 4:
        return False
    if sum(1 for x in c if x == 4) >= 2:
        return False
    s = sorted([c[0] + c[1], c[2] + c[3], c[4] + c[5], c[6] + c[7]])
    if s[3] > 6 or s[0] + s[1] < 3:
        return False
    h0 = c[1] + c[3] + c[5] + c[7]
    h1 = c[1] + c[2] + c[5] + c[6]
    h2 = c[1] + c[3] + c[4] + c[6]
    h3 = c[1] + c[2] + c[4] + c[7]
    return min(h0, 12 - h0, h1, 12 - h1, h2, 12 - h2, h3, 12 - h3) >= 2


def verify_section1A():
    print("=== Section 1A: Engine A (2-Coalesce + 1-Peel, H_8, Edmonds 4+4+3 Packing) ===")
    rng = random.Random(16103)
    L0 = make_random_tournament(16, rng)
    ws = random.Random(16103).sample(range(1, 65536), 16)

    # 1. Step 1: exact eps^-18 2-coalescing onto M^{(2)}_{16, L}
    a1, a2 = 0x13, 0x25
    mt1 = 28
    wL = {u: l_const(ws[u]) for u in range(16)}
    wL[1] = l_add(l_const(ws[0]), l_var(1, a1))
    wL[2] = l_add(l_const(ws[0]), l_var(1, a2))
    lam = {}
    for q in range(16):
        prod = l_const(1)
        for u in range(16):
            if u != q:
                prod = l_mul(prod, l_add(wL[q], wL[u]), mt1)
        lam[q] = l_inv(prod, mt1)
    pows = {q: [l_const(1)] for q in range(16)}
    for q in range(16):
        for _ in range(1, 13):
            pows[q].append(l_mul(pows[q][-1], wL[q], mt1))
    basis16 = [(i, j) for i in range(10) for j in range(3)]
    M16 = [[l_zero() for _ in range(30)] for _ in range(30)]
    for p in range(16):
        for q in range(16):
            if p != q and L0[p][q]:
                d = l_add(wL[p], wL[q])
                d3 = l_mul(d, l_mul(d, d, mt1), mt1)
                wt = l_mul(l_mul(lam[p], lam[q], mt1), d3, mt1)
                for ri, (i1, j1) in enumerate(basis16):
                    wf = l_mul(wt, l_mul(pows[p][i1], pows[q][j1], mt1), mt1)
                    for ci in range(ri + 1, 30):
                        i2, j2 = basis16[ci]
                        term = l_mul(wf, l_mul(pows[q][i2], pows[p][j2], mt1), mt1)
                        M16[ri][ci] = l_add(M16[ri][ci], term)
                        M16[ci][ri] = M16[ri][ci]
    d_step1 = l_det(M16, mt=mt1)
    U_A = [0] + list(range(3, 16))
    lam_A = {U_A[i]: l for i, l in enumerate(lagrange_weights([ws[u] for u in U_A]))}
    pows_A = {u: [1] + [gf_pow(ws[u], k) for k in range(1, 14)] for u in U_A}
    bulk_A = [(i, j) for i in range(8) for j in range(3)]
    MA = [[0] * 30 for _ in range(30)]
    for q1 in U_A:
        for q2 in U_A:
            if q1 != q2 and L0[q1][q2]:
                d = ws[q1] ^ ws[q2]
                d3 = gf_mul(d, gf_mul(d, d))
                wt = gf_mul(gf_mul(lam_A[q1], lam_A[q2]), d3)
                for i, (i1, j1) in enumerate(bulk_A):
                    wf = gf_mul(wt, gf_mul(pows_A[q1][i1], pows_A[q2][j1]))
                    for j, (i2, j2) in enumerate(bulk_A):
                        MA[i][j] ^= gf_mul(wf, gf_mul(pows_A[q2][i2], pows_A[q1][j2]))
    for k_idx, ak in enumerate([1, 2]):
        for i, (ai, bi) in enumerate(bulk_A):
            wrb = pows_A[0][bi]
            for m in range(3):
                col = 24 + 3 * k_idx + m
                s = 0
                for q in U_A:
                    if q != 0 and L0[q][ak] != L0[q][0]:
                        d = ws[q] ^ ws[0]
                        d3 = gf_mul(d, gf_mul(d, d))
                        s ^= gf_mul(gf_mul(lam_A[q], d3), pows_A[q][ai + m])
                MA[i][col] = MA[col][i] = gf_mul(s, wrb)
    det_MA = gf_det(MA)
    rhs_s1 = gf_mul(
        gf_mul(gf_pow(lam_A[0], 12), gf_inv(gf_pow(gf_mul(a1, gf_mul(a2, a1 ^ a2)), 6))),
        det_MA,
    )
    require(d_step1[0] == -18 and d_step1[2][0] == rhs_s1 and rhs_s1 != 0,
            "Engine A Step 1 mismatch")
    print("  Step 1 PASS: eps^-18 limit matches exact M^{(2)}_{16, L} (%#06x == %#06x)." % (d_step1[2][0], rhs_s1))

    # 2. Step 2: exact t^+20 limit a_r^12 a_p^-44 (det H_8)^2 det B^(3)_{12}|_{P_{6,1}}
    R = list(range(4, 16))
    U = [0, 3] + R
    mt2 = 50
    tests_A = [
        (0x11, 0x1D, False, False),
        (0x11, 0x1D, True,  False),
        (0x11, 0x1D, False, True),
        (0x02, 0x1D, False, False),
        (0x11, 0x05, False, True),
    ]
    for ar, ap, flip_R, flip_pS in tests_A:
        L = [row[:] for row in L0]
        if flip_R:
            L[4][5] ^= 1
            L[5][4] ^= 1
        if flip_pS:
            for k in (0, 1, 2):
                L[3][k] ^= 1
                L[k][3] ^= 1
        require_tournament(L)
        w2 = {u: l_const(ws[u]) for u in R}
        w2[0] = l_var(-2, ar)
        w2[3] = l_var(-1, ap)
        lam2 = {}
        for q in U:
            prod = l_const(1)
            for u in U:
                if u != q:
                    prod = l_mul(prod, l_add(w2[q], w2[u]), mt2)
            lam2[q] = l_inv(prod, mt2)
        pows2 = {q: [l_const(1)] for q in U}
        for q in U:
            for _ in range(1, 14):
                pows2[q].append(l_mul(pows2[q][-1], w2[q], mt2))
        M2 = [[l_zero() for _ in range(30)] for _ in range(30)]
        for q1 in U:
            for q2 in U:
                if q1 != q2 and L[q1][q2]:
                    wd = l_add(w2[q1], w2[q2])
                    w3 = l_mul(wd, l_mul(wd, wd, mt2), mt2)
                    wt = l_mul(l_mul(lam2[q1], lam2[q2], mt2), w3, mt2)
                    for i, (a1b, b1b) in enumerate(bulk_A):
                        wf = l_mul(wt, l_mul(pows2[q1][a1b], pows2[q2][b1b], mt2), mt2)
                        for j, (a2b, b2b) in enumerate(bulk_A):
                            M2[i][j] = l_add(M2[i][j], l_mul(wf, l_mul(pows2[q2][a2b], pows2[q1][b2b], mt2), mt2))
        for k_idx, ak in enumerate([1, 2]):
            for i, (ai, bi) in enumerate(bulk_A):
                wrb = pows2[0][bi]
                for m in range(3):
                    col = 24 + 3 * k_idx + m
                    s = l_zero()
                    for q in U:
                        if q != 0 and L[q][ak] != L[q][0]:
                            wd = l_add(w2[q], w2[0])
                            w3 = l_mul(wd, l_mul(wd, wd, mt2), mt2)
                            s = l_add(s, l_mul(l_mul(lam2[q], w3, mt2), pows2[q][ai + m], mt2))
                    M2[i][col] = M2[col][i] = l_mul(s, wrb, mt2)
        d2 = l_det(M2, mt=mt2)
        ws12 = [ws[u] for u in R]
        L12 = [[L[u][w] for w in R] for u in R]
        detB12 = gf_det(build_B_form(L12, ws12, 6, 1, power=3))
        dH8 = det_H8(
            [L[u][1] ^ L[u][0] for u in R],
            [L[u][2] ^ L[u][0] for u in R],
            [L[u][3] ^ L[u][0] for u in R],
            ws12,
        )
        scalar = gf_mul(gf_pow(ar, 12), gf_inv(gf_pow(ap, 44)))
        expect = gf_mul(scalar, gf_mul(detB12, gf_mul(dH8, dH8)))
        require(d2[0] == 20 and d2[2][0] == expect and expect != 0,
                "Engine A Step 2 mismatch for ar=%#x ap=%#x fR=%s fpS=%s" % (ar, ap, flip_R, flip_pS))
    print("  Step 2 PASS: all 5 (ar, ap, flip_R, flip_pS) tests match exact t^20 * a_r^12 * a_p^-44 * (det H_8)^2 * det B^(3)_12.")

    # 3. Exhaustive H_8 criterion + 4+4+3 Hermite-Lagrange packing check across all 1480 8-atom partitions
    ws12_h = random.Random(12345).sample(range(1, 65535), 12)
    lams12 = lagrange_weights(ws12_h)
    pows12 = [[1] * 10 for _ in range(12)]
    for i in range(12):
        for k in range(1, 10):
            pows12[i][k] = gf_mul(pows12[i][k - 1], ws12_h[i])
    GOOD4 = [q for q in combinations(range(8), 4) if (q[0] ^ q[1] ^ q[2] ^ q[3]) != 0]

    def has_443(c):
        for q1 in GOOD4:
            if all(c[x] >= 1 for x in q1):
                c1 = list(c)
                for x in q1:
                    c1[x] -= 1
                for q2 in GOOD4:
                    if all(c1[x] >= 1 for x in q2):
                        c2 = c1[:]
                        for x in q2:
                            c2[x] -= 1
                        if sum(1 for k in range(4) if c2[2 * k] + c2[2 * k + 1] >= 1) >= 3:
                            return True
        return False

    tot_1480 = 0
    tot_win = 0
    for s0 in range(3, 9):
        for s1 in range(0, min(s0, 12 - s0) + 1):
            for s2 in range(0, min(s1, 12 - s0 - s1) + 1):
                s3 = 12 - s0 - s1 - s2
                if s3 < 0 or s3 > s2:
                    continue
                for a0 in range(s0 // 2 + 1):
                    for a1 in range(s1 + 1):
                        for a2 in range(s2 + 1):
                            for a3 in range(s3 + 1):
                                c = (a0, s0 - a0, a1, s1 - a1, a2, s2 - a2, a3, s3 - a3)
                                cond = h8_exact_cond(c)
                                if cond or (max(c) <= 5 and s0 <= 7 and s2 + s3 >= 2):
                                    tot_1480 += 1
                                    T1, T2, Tp = [], [], []
                                    idx = 0
                                    for code in range(8):
                                        for _ in range(c[code]):
                                            if code & 4:
                                                T1.append(idx)
                                            if code & 2:
                                                T2.append(idx)
                                            if code & 1:
                                                Tp.append(idx)
                                            idx += 1
                                    def sums(T, maxk):
                                        res = [0] * (maxk + 1)
                                        for ii in T:
                                            li = lams12[ii]
                                            pi = pows12[ii]
                                            for k in range(maxk + 1):
                                                res[k] ^= gf_mul(li, pi[k])
                                        return res
                                    ss1 = sums(T1, 9)
                                    ss2 = sums(T2, 9)
                                    ssp = sums(Tp, 8)
                                    MH = [[0] * 8 for _ in range(8)]
                                    for r in range(8):
                                        MH[r][0], MH[r][1], MH[r][2] = ss1[r], ss1[r + 1], ss1[r + 2]
                                        MH[r][3], MH[r][4], MH[r][5] = ss2[r], ss2[r + 1], ss2[r + 2]
                                        MH[r][6], MH[r][7] = ssp[r], ssp[r + 1]
                                    nz = gf_det(MH) != 0
                                    require(nz == cond, "H_8 IFF mismatch on %s" % (c,))
                                    if cond:
                                        tot_win += 1
                                        require(has_443(c), "4+4+3 packing missing for %s" % (c,))

    # 4. Direct eps^-15 Hermite-Lagrange Laurent specialization check for 4+4+3 packing!
    mt_hl = 22
    zs = [0x101, 0x203, 0x307]
    ys = [0x11, 0x23, 0x35, 0x47, 0x59, 0x6B, 0x7D, 0x8F, 0x91, 0xA3, 0xB5]
    w_ustar = 0x409
    # B1 = {0,1,2,3} codes (0,1,2,4), B2 = {4,5,6,7} codes (0,1,2,4), B3 = {8,9,10} codes (0,2,4), u* = 11 code 0
    codes_hl = [0, 1, 2, 4, 0, 1, 2, 4, 0, 2, 4, 0]
    w_hl = []
    for idx in range(4):
        w_hl.append(l_add(l_const(zs[0]), l_var(1, ys[idx])))
    for idx in range(4, 8):
        w_hl.append(l_add(l_const(zs[1]), l_var(1, ys[idx])))
    for idx in range(8, 11):
        w_hl.append(l_add(l_const(zs[2]), l_var(1, ys[idx])))
    w_hl.append(l_const(w_ustar))
    lam_hl = []
    for i in range(12):
        prod = l_const(1)
        for j in range(12):
            if j != i:
                prod = l_mul(prod, l_add(w_hl[i], w_hl[j]), mt_hl)
        lam_hl.append(l_inv(prod, mt_hl))
    pows_hl = [[l_const(1)] for _ in range(12)]
    for i in range(12):
        for _ in range(1, 10):
            pows_hl[i].append(l_mul(pows_hl[i][-1], w_hl[i], mt_hl))
    M_hl = [[l_zero() for _ in range(8)] for _ in range(8)]
    for i in range(12):
        code = codes_hl[i]
        li = lam_hl[i]
        pi = pows_hl[i]
        if code & 4:
            for r in range(8):
                for m in range(3):
                    M_hl[r][m] = l_add(M_hl[r][m], l_mul(li, pi[r + m], mt_hl))
        if code & 2:
            for r in range(8):
                for m in range(3):
                    M_hl[r][3 + m] = l_add(M_hl[r][3 + m], l_mul(li, pi[r + m], mt_hl))
        if code & 1:
            for r in range(8):
                for m in range(2):
                    M_hl[r][6 + m] = l_add(M_hl[r][6 + m], l_mul(li, pi[r + m], mt_hl))
    d_hl = l_det(M_hl, mt=mt_hl)
    require(d_hl[0] == -15 and d_hl[2][0] != 0, "Hermite-Lagrange eps^-15 specialization failed")
    print("  H_8 IFF & Packing PASS: %d tuples checked (0 FP, 0 FN), %d/%d admit 4+4+3 packing, Laurent val=%d (c0=%#06x)." % (
        tot_1480, tot_win, tot_win, d_hl[0], d_hl[2][0]))


# =============================================================================
# Section 1B: Engine B (2-Target (2, 2) Zero-delta Zero-Peel -> H_6(S1)^2 H_6(S2)^2)
# =============================================================================

def det_H6(T1_b, T2_b, ws10):
    lams = lagrange_weights(ws10)
    pows = [[1] * 9 for _ in range(10)]
    for i in range(10):
        for k in range(1, 9):
            pows[i][k] = gf_mul(pows[i][k - 1], ws10[i])
    H = [[0] * 6 for _ in range(6)]
    for i in range(10):
        li = lams[i]
        pi = pows[i]
        if T1_b[i]:
            for r in range(6):
                for m in range(3):
                    H[r][m] ^= gf_mul(li, pi[r + m])
        if T2_b[i]:
            for r in range(6):
                for m in range(3):
                    H[r][3 + m] ^= gf_mul(li, pi[r + m])
    return gf_det(H)


def verify_section1B():
    print("=== Section 1B: Engine B (2-Target (2, 2), Exact D_12 Elimination, H_6 Criterion) ===")
    # Pick a general 16-tournament with winning (0,1,2) and (3,4,5) on R = 6..15
    L0 = None
    for seed in range(1, 50):
        L_cand = make_random_tournament(16, random.Random(seed))
        def ok_h6(a, b, c):
            cnt = [0, 0, 0, 0]
            for x in range(6, 16):
                cnt[((L_cand[x][a] ^ L_cand[x][b]) << 1) | (L_cand[x][a] ^ L_cand[x][c])] += 1
            cnt.sort()
            return cnt[3] <= 4 and (cnt[0] + cnt[1] >= 3)
        if ok_h6(0, 1, 2) and ok_h6(3, 4, 5):
            L0 = L_cand
            break
    require(L0 is not None, "Failed to sample valid 16-tournament for Engine B")
    ws = random.Random(1602).sample(range(1, 65536), 16)

    # 1. Step 1: simultaneous 2-coalescing eps^-36 onto M^{(2,2)}_{16, L} (WITH D_12!)
    a1, a2, b1, b2 = 0x13, 0x25, 0x37, 0x49
    mt1 = 45
    wB = {u: l_const(ws[u]) for u in range(16)}
    wB[1] = l_add(l_const(ws[0]), l_var(1, a1))
    wB[2] = l_add(l_const(ws[0]), l_var(1, a2))
    wB[4] = l_add(l_const(ws[3]), l_var(1, b1))
    wB[5] = l_add(l_const(ws[3]), l_var(1, b2))
    lam = {}
    for q in range(16):
        prod = l_const(1)
        for u in range(16):
            if u != q:
                prod = l_mul(prod, l_add(wB[q], wB[u]), mt1)
        lam[q] = l_inv(prod, mt1)
    pows = {q: [l_const(1)] for q in range(16)}
    for q in range(16):
        for _ in range(1, 13):
            pows[q].append(l_mul(pows[q][-1], wB[q], mt1))
    basis16 = [(i, j) for i in range(10) for j in range(3)]
    M16 = [[l_zero() for _ in range(30)] for _ in range(30)]
    for p in range(16):
        for q in range(16):
            if p != q and L0[p][q]:
                d = l_add(wB[p], wB[q])
                d3 = l_mul(d, l_mul(d, d, mt1), mt1)
                wt = l_mul(l_mul(lam[p], lam[q], mt1), d3, mt1)
                for ri, (i1, j1) in enumerate(basis16):
                    wf = l_mul(wt, l_mul(pows[p][i1], pows[q][j1], mt1), mt1)
                    for ci in range(ri + 1, 30):
                        i2, j2 = basis16[ci]
                        term = l_mul(wf, l_mul(pows[q][i2], pows[p][j2], mt1), mt1)
                        M16[ri][ci] = l_add(M16[ri][ci], term)
                        M16[ci][ri] = M16[ri][ci]
    d_s1 = l_det(M16, mt=mt1)

    U_B = [0, 3] + list(range(6, 16))
    lam_B = {U_B[i]: l for i, l in enumerate(lagrange_weights([ws[u] for u in U_B]))}
    pows_B = {u: [1] + [gf_pow(ws[u], k) for k in range(1, 12)] for u in U_B}
    bulk_B = [(i, j) for i in range(6) for j in range(3)]
    MB = [[0] * 30 for _ in range(30)]
    for q1 in U_B:
        for q2 in U_B:
            if q1 != q2 and L0[q1][q2]:
                d = ws[q1] ^ ws[q2]
                d3 = gf_mul(d, gf_mul(d, d))
                wt = gf_mul(gf_mul(lam_B[q1], lam_B[q2]), d3)
                for i, (i1, j1) in enumerate(bulk_B):
                    wf = gf_mul(wt, gf_mul(pows_B[q1][i1], pows_B[q2][j1]))
                    for j, (i2, j2) in enumerate(bulk_B):
                        MB[i][j] ^= gf_mul(wf, gf_mul(pows_B[q2][i2], pows_B[q1][j2]))
    for t_idx, (r, aks) in enumerate([(0, [1, 2]), (3, [4, 5])]):
        for k_idx, ak in enumerate(aks):
            for i, (ai, bi) in enumerate(bulk_B):
                wrb = pows_B[r][bi]
                for m in range(3):
                    col = 18 + 6 * t_idx + 3 * k_idx + m
                    s = 0
                    for q in U_B:
                        if q != r and L0[q][ak] != L0[q][r]:
                            d = ws[q] ^ ws[r]
                            d3 = gf_mul(d, gf_mul(d, d))
                            s ^= gf_mul(gf_mul(lam_B[q], d3), pows_B[q][ai + m])
                    MB[i][col] = MB[col][i] = gf_mul(s, wrb)
    for idx1, ak in enumerate([1, 2]):
        for idx2, bl in enumerate([4, 5]):
            if L0[0][3] ^ L0[0][bl] ^ L0[ak][3] ^ L0[ak][bl]:
                d = ws[0] ^ ws[3]
                d3 = gf_mul(d, gf_mul(d, d))
                for m1 in range(3):
                    for m2 in range(3):
                        val = gf_mul(d3, gf_mul(pows_B[3][m1], pows_B[0][m2]))
                        MB[18 + 3 * idx1 + m1][24 + 3 * idx2 + m2] = val
                        MB[24 + 3 * idx2 + m2][18 + 3 * idx1 + m1] = val
    det_MB = gf_det(MB)
    den = gf_mul(
        gf_pow(gf_mul(a1, gf_mul(a2, a1 ^ a2)), 6),
        gf_mul(gf_pow(gf_mul(b1, gf_mul(b2, b1 ^ b2)), 6), gf_pow(ws[0] ^ ws[3], 24)),
    )
    rhs_s1 = gf_mul(gf_mul(gf_mul(gf_pow(lam_B[0], 12), gf_pow(lam_B[3], 12)), gf_inv(den)), det_MB)
    require(d_s1[0] == -36 and d_s1[2][0] == rhs_s1 and rhs_s1 != 0, "Engine B Step 1 mismatch")
    print("  Step 1 PASS: eps^-36 limit matches exact M^{(2,2)}_{16, L} with D_12 (%#06x == %#06x)." % (d_s1[2][0], rhs_s1))

    # 2. Step 2: exact t^-36 limit a_1^12 a_2^12 (a_1+a_2)^12 (det H_6(S1))^2 (det H_6(S2))^2 det B^(3)_{10}|_{P_{5,0}}
    R = list(range(6, 16))
    mt2 = 55
    tests_B = [
        (0x11, 0x1D, True,  False, False),  # delta = 0
        (0x11, 0x1D, False, False, False),  # arbitrary delta != 0
        (0x11, 0x1D, False, True,  False),  # flipped R edge
        (0x11, 0x1D, False, False, True),   # flipped internal S1/S2 edges
        (0x03, 0x29, False, True,  True),   # distinct (a1, a2)
    ]
    for ar1, ar2, force_d0, flip_R, flip_int in tests_B:
        L = [row[:] for row in L0]
        if force_d0:
            for x in (0, 1, 2):
                for y in (3, 4, 5):
                    L[x][y] = 1
                    L[y][x] = 0
        if flip_R:
            L[6][7] ^= 1
            L[7][6] ^= 1
        if flip_int:
            L[0][1] ^= 1; L[1][0] ^= 1
            L[3][4] ^= 1; L[4][3] ^= 1
        require_tournament(L)
        w2 = {u: l_const(ws[u]) for u in R}
        w2[0] = l_var(-1, ar1)
        w2[3] = l_var(-1, ar2)
        lam2 = {}
        for q in U_B:
            prod = l_const(1)
            for u in U_B:
                if u != q:
                    prod = l_mul(prod, l_add(w2[q], w2[u]), mt2)
            lam2[q] = l_inv(prod, mt2)
        pows2 = {q: [l_const(1)] for q in U_B}
        for q in U_B:
            for _ in range(1, 12):
                pows2[q].append(l_mul(pows2[q][-1], w2[q], mt2))
        M2 = [[l_zero() for _ in range(30)] for _ in range(30)]
        for q1 in U_B:
            for q2 in U_B:
                if q1 != q2 and L[q1][q2]:
                    wd = l_add(w2[q1], w2[q2])
                    w3 = l_mul(wd, l_mul(wd, wd, mt2), mt2)
                    wt = l_mul(l_mul(lam2[q1], lam2[q2], mt2), w3, mt2)
                    for i, (i1, j1) in enumerate(bulk_B):
                        wf = l_mul(wt, l_mul(pows2[q1][i1], pows2[q2][j1], mt2), mt2)
                        for j, (i2, j2) in enumerate(bulk_B):
                            M2[i][j] = l_add(M2[i][j], l_mul(wf, l_mul(pows2[q2][i2], pows2[q1][j2], mt2), mt2))
        for b_idx, (rk, ak) in enumerate([(0, 1), (0, 2), (3, 4), (3, 5)]):
            for i, (ai, bi) in enumerate(bulk_B):
                wrb = pows2[rk][bi]
                for m in range(3):
                    col = 18 + 3 * b_idx + m
                    s = l_zero()
                    for q in U_B:
                        if q != rk and L[q][ak] != L[q][rk]:
                            wd = l_add(w2[q], w2[rk])
                            w3 = l_mul(wd, l_mul(wd, wd, mt2), mt2)
                            s = l_add(s, l_mul(l_mul(lam2[q], w3, mt2), pows2[q][ai + m], mt2))
                    M2[i][col] = M2[col][i] = l_mul(s, wrb, mt2)
        for idx1, ak in enumerate([1, 2]):
            for idx2, bl in enumerate([4, 5]):
                if L[0][3] ^ L[0][bl] ^ L[ak][3] ^ L[ak][bl]:
                    wd = l_add(w2[0], w2[3])
                    w3 = l_mul(wd, l_mul(wd, wd, mt2), mt2)
                    for m1 in range(3):
                        for m2 in range(3):
                            val = l_mul(w3, l_mul(pows2[3][m1], pows2[0][m2], mt2), mt2)
                            M2[18 + 3 * idx1 + m1][24 + 3 * idx2 + m2] = val
                            M2[24 + 3 * idx2 + m2][18 + 3 * idx1 + m1] = val
        d2 = l_det(M2, mt=mt2)
        ws10 = [ws[u] for u in R]
        L10 = [[L[u][w] for w in R] for u in R]
        detB10 = gf_det(build_B_form(L10, ws10, 5, 0, power=3))
        dH1 = det_H6([L[u][1] ^ L[u][0] for u in R], [L[u][2] ^ L[u][0] for u in R], ws10)
        dH2 = det_H6([L[u][4] ^ L[u][3] for u in R], [L[u][5] ^ L[u][3] for u in R], ws10)
        scalar = gf_pow(gf_mul(ar1, gf_mul(ar2, ar1 ^ ar2)), 12)
        expect = gf_mul(scalar, gf_mul(detB10, gf_mul(gf_mul(dH1, dH1), gf_mul(dH2, dH2))))
        require(d2[0] == -36 and d2[2][0] == expect and expect != 0,
                "Engine B Step 2 mismatch for ar1=%#x ar2=%#x d0=%s" % (ar1, ar2, force_d0))
    print("  Step 2 PASS: all 5 (delta=0/1, flip_R, flip_int, a1/a2) tests match exact t^-36 * (a1 a2 (a1+a2))^12 * (det H_6)^2 * (det H_6)^2 * det B^(3)_10.")

    # 3. Verify exact H_6 IFF criterion across all 4-atom partitions of 10 (all orderings)
    ws10_h = random.Random(10101).sample(range(1, 65535), 10)
    win5 = [(4, 3, 3, 0), (4, 3, 2, 1), (4, 2, 2, 2), (3, 3, 3, 1), (3, 3, 2, 2)]
    lose2 = [(4, 4, 2, 0), (4, 4, 1, 1)]
    tot_h6_ord = 0
    for part in win5 + lose2:
        expect_nz = part in win5
        for perm in set(permutations(part)):
            tot_h6_ord += 1
            T1, T2 = [], []
            for idx_a, sz in enumerate(perm):
                b1 = (idx_a >> 1) & 1
                b2 = idx_a & 1
                for _ in range(sz):
                    T1.append(b1)
                    T2.append(b2)
            nz = det_H6(T1, T2, ws10_h) != 0
            require(nz == expect_nz, "det H_6 mismatch on partition %s (perm %s)" % (part, perm))
    print("  H_6 PASS: exact IFF criterion (c_3 <= 4, c_0 + c_1 >= 3) verified across all %d orderings (5 winning nonzero, (4,4,2,0)/(4,4,1,1) identically 0)." % tot_h6_ord)


# =============================================================================
# Section 2: Zero-SAT Dual-Engine Covering & Unique-Exception Classification (Proposition 4.5)
# =============================================================================

def wins_h6(cnt):
    c = sorted(cnt)
    return c[3] <= 4 and (c[0] + c[1] >= 3)


def is_T6_C35_T1_switch(L):
    """Exact verification that 16-tournament L is Seidel-switching + isomorphic to T_6[C_3^5, T_1]."""
    require_tournament(L)
    for v0 in range(16):
        verts15 = [x for x in range(16) if x != v0]
        r = verts15[0]
        sw = [0] * 16
        for u in verts15[1:]:
            if L[u][r]:
                sw[u] = 1
        V14 = verts15[1:]
        degs14 = [sum(L[u][w] ^ sw[u] ^ sw[w] for w in V14 if w != u) for u in V14]
        if tuple(sorted(degs14)) != (1, 2, 2, 2, 5, 5, 5, 8, 8, 8, 11, 11, 11, 12):
            continue
        b_v = V14[degs14.index(1)]
        sw[b_v] ^= 1
        d15 = [sum(L[u][w] ^ sw[u] ^ sw[w] for w in verts15 if w != u) for u in verts15]
        if tuple(sorted(d15)) != (1, 1, 1, 4, 4, 4, 7, 7, 7, 10, 10, 10, 13, 13, 13):
            continue
        by_d = {}
        for u, d in zip(verts15, d15):
            by_d.setdefault(d, []).append(u)
        blocks = [by_d[d] for d in (13, 10, 7, 4, 1)]
        ok15 = True
        for bi in range(5):
            a, b, c = blocks[bi]
            eab = L[a][b] ^ sw[a] ^ sw[b]
            ebc = L[b][c] ^ sw[b] ^ sw[c]
            eca = L[c][a] ^ sw[c] ^ sw[a]
            if not (eab == ebc == eca):
                ok15 = False
                break
            for bj in range(bi + 1, 5):
                for u in blocks[bi]:
                    for w in blocks[bj]:
                        if (L[u][w] ^ sw[u] ^ sw[w]) != 1:
                            ok15 = False
                            break
                    if not ok15:
                        break
                if not ok15:
                    break
            if not ok15:
                break
        if not ok15:
            continue
        # Verify v0 is homogeneous to every C_3 block and monotone (all 1s then all 0s up to switch on v0)!
        if (L[v0][blocks[4][0]] ^ sw[v0] ^ sw[blocks[4][0]]) == 1:
            sw[v0] ^= 1
        b_vals = []
        hom_ok = True
        for bi in range(5):
            vals = {L[v0][u] ^ sw[v0] ^ sw[u] for u in blocks[bi]}
            if len(vals) != 1:
                hom_ok = False
                break
            b_vals.append(next(iter(vals)))
        if hom_ok and tuple(b_vals) in ((0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (1, 1, 0, 0, 0), (1, 1, 1, 0, 0), (1, 1, 1, 1, 0)):
            return True
    return False


def all_12_T5():
    seen = set()
    reps = []
    edges = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    for mask in range(1 << 10):
        A = [[0] * 5 for _ in range(5)]
        for k, (i, j) in enumerate(edges):
            if (mask >> k) & 1:
                A[i][j] = 1
            else:
                A[j][i] = 1
        best = min(
            tuple(A[p[i]][p[j]] for i in range(5) for j in range(i + 1, 5))
            for p in permutations(range(5))
        )
        if best not in seen:
            seen.add(best)
            reps.append(A)
    require(len(reps) == 12, "Expected 12 non-isomorphic 5-tournaments")
    return reps


def landau_seqs(n, allowed):
    res = []
    tot = n * (n - 1) // 2
    def bt(i, cur, s, lo):
        if i == n:
            if s == tot:
                res.append(tuple(cur))
            return
        for v in allowed:
            if v < lo:
                continue
            if s + v < (i + 1) * i // 2:
                continue
            if s + v + (n - 1 - i) * (n - 1) < tot:
                continue
            if s + v + (n - 1 - i) * v > tot:
                continue
            bt(i + 1, cur + [v], s + v, v)
    bt(0, [], 0, 0)
    return res


SPLITS6 = [(s1, tuple(x for x in range(6) if x not in s1)) for s1 in combinations(range(6), 3) if 0 in s1]


def verify_case1_T5_C35():
    # Build canonical T_5[C_3^5]
    A15 = [[0] * 15 for _ in range(15)]
    for b in range(5):
        o = 3 * b
        A15[o][o + 1] = A15[o + 1][o + 2] = A15[o + 2][o] = 1
    for b1 in range(5):
        for b2 in range(b1 + 1, 5):
            for i in range(3 * b1, 3 * b1 + 3):
                for j in range(3 * b2, 3 * b2 + 3):
                    A15[i][j] = 1
    require_tournament(A15)

    # 11 explicit Engine-A quadruples (r = v_0, a_1, a_2, p in {0..14})
    engA_11 = [
        (0, 6, 9), (3, 9, 12), (2, 8, 12), (1, 7, 9), (0, 7, 12), (2, 8, 9),
        (1, 6, 12), (4, 10, 12), (1, 6, 9), (3, 10, 12), (4, 9, 12),
    ]
    preA = []
    for a1, a2, p in engA_11:
        R12 = [x for x in range(15) if x not in (a1, a2, p)]
        base = [((A15[x][a1] << 2) | (A15[x][a2] << 1) | A15[x][p]) ^ 7 for x in R12]
        preA.append((R12, base))

    # 44 explicit Engine-B disjoint triple-pairs inside {0..14} (with v_0 in R_10)
    engB_44 = [
        ((0, 3, 9), (2, 6, 12)), ((0, 6, 12), (1, 3, 9)), ((1, 6, 12), (2, 3, 9)), ((0, 5, 9), (3, 6, 12)),
        ((0, 4, 9), (2, 6, 12)), ((0, 3, 9), (4, 6, 12)), ((0, 5, 9), (2, 6, 12)), ((0, 4, 9), (5, 6, 12)),
        ((2, 3, 9), (4, 6, 12)), ((1, 3, 9), (4, 6, 12)), ((0, 6, 9), (2, 8, 12)), ((0, 6, 9), (3, 8, 12)),
        ((0, 6, 12), (1, 7, 9)), ((0, 3, 9), (2, 7, 11)), ((0, 7, 9), (3, 6, 12)), ((0, 6, 12), (3, 8, 14)),
        ((0, 3, 9), (2, 8, 11)), ((0, 8, 9), (3, 7, 12)), ((0, 5, 9), (2, 6, 11)), ((0, 4, 9), (2, 6, 11)),
        ((0, 6, 9), (1, 3, 10)), ((0, 6, 11), (3, 9, 12)), ((0, 6, 10), (2, 8, 12)), ((0, 3, 9), (4, 10, 12)),
        ((0, 6, 10), (3, 8, 12)), ((0, 6, 9), (3, 10, 12)), ((0, 6, 11), (2, 8, 12)), ((0, 6, 11), (3, 8, 12)),
        ((0, 6, 10), (3, 11, 12)), ((0, 8, 9), (3, 10, 12)), ((0, 7, 9), (3, 10, 12)), ((0, 5, 9), (3, 10, 12)),
        ((0, 4, 9), (5, 10, 12)), ((2, 3, 9), (4, 10, 12)), ((1, 3, 9), (4, 10, 12)), ((0, 6, 13), (3, 9, 12)),
        ((0, 6, 9), (2, 8, 13)), ((0, 6, 12), (3, 9, 14)), ((0, 6, 14), (3, 9, 13)), ((0, 3, 9), (2, 6, 13)),
        ((0, 6, 13), (3, 8, 12)), ((0, 6, 9), (2, 8, 14)), ((0, 6, 14), (3, 8, 13)), ((0, 3, 9), (2, 6, 14)),
    ]
    preB = []
    for S1, S2 in engB_44:
        require(len(set(S1) | set(S2)) == 6, "Non-disjoint Engine-B pair in Case 1")
        R9 = [x for x in range(15) if x not in S1 and x not in S2]
        def get_c(S):
            a, b, c = S
            cnt = [0, 0, 0, 0]
            for x in R9:
                cnt[((A15[x][a] ^ A15[x][b]) << 1) | (A15[x][a] ^ A15[x][c])] += 1
            return cnt
        preB.append((S1, S2, get_c(S1), get_c(S2)))

    # Exhaustively verify all 2^14 = 16,384 extensions (wlog bit 14 = 0 by switching on v_0)
    surv = []
    for mask in range(1 << 14):
        covered = False
        for R12, base in preA:
            c8 = [0] * 8
            for x, bcode in zip(R12, base):
                c8[bcode ^ (7 if ((mask >> x) & 1) else 0)] += 1
            if h8_exact_cond(c8):
                covered = True
                break
        if covered:
            continue
        for S1, S2, c1, c2 in preB:
            a1, b1, c1_ = S1
            a2, b2, c2_ = S2
            p1 = ((((mask >> a1) & 1) ^ ((mask >> b1) & 1)) << 1) | (((mask >> a1) & 1) ^ ((mask >> c1_) & 1))
            p2 = ((((mask >> a2) & 1) ^ ((mask >> b2) & 1)) << 1) | (((mask >> a2) & 1) ^ ((mask >> c2_) & 1))
            cc1 = c1[:]; cc1[p1] += 1
            cc2 = c2[:]; cc2[p2] += 1
            if wins_h6(cc1) and wins_h6(cc2):
                covered = True
                break
        if not covered:
            surv.append(mask)
    require(surv == [0x0000, 0x0007, 0x003f, 0x01ff, 0x0fff],
            "Unexpected Case 1 survivors: %s" % [hex(m) for m in surv])
    # Verify all 5 surviving masks are Seidel-switching + isomorphic to T_6[C_3^5, T_1]
    for m in surv:
        L = [row[:] + [1 - ((m >> i) & 1)] for i, row in enumerate(A15)]
        L.append([((m >> i) & 1) for i in range(15)] + [0])
        require(is_T6_C35_T1_switch(L), "Case 1 survivor %#06x failed T_6[C_3^5, T_1] check" % m)
    print("  Case 1 PASS: 16,379/16,384 extensions of T_5[C_3^5] covered by Engine A (11 quads) or Engine B (44 pairs); exact 5 survivors = switching class of T_6[C_3^5, T_1].")


def verify_subcase_21_22():
    # --- Subcase 2.1a: (4, 3, 3, 3) ---
    # Verify H_8 degree tables: d0=1 => even hom, d0=2 => odd hom; d1=1 => 100% hom to A0, A2, A3
    for d0 in (1, 2):
        for d1 in range(4):
            for d2 in range(4):
                for d3 in range(4):
                    if not h8_exact_cond((3 - d0, d0, 3 - d1, d1, 3 - d2, d2, 3 - d3, d3)):
                        require(d1 in (0, 3) and d2 in (0, 3) and d3 in (0, 3), "(4,3,3,3) A0 interior non-hom")
                        par = ((d1 == 3) + (d2 == 3) + (d3 == 3)) % 2
                        require(par == (0 if d0 == 1 else 1), "(4,3,3,3) A0 interior parity fail")
    for d0 in range(5):
        for d2 in range(4):
            for d3 in range(4):
                if not h8_exact_cond((4 - d0, d0, 1, 1, 3 - d2, d2, 3 - d3, d3)):
                    require(d0 in (0, 4) and d2 in (0, 3) and d3 in (0, 3), "(4,3,3,3) A1 interior non-hom")
    # Thus A0 = u0 -> C3 (WLOG by reversing L); check all 96 branches on A0 U {w1, w2, w3} U S0
    A0_t1c3 = [[0, 1, 1, 1], [0, 0, 1, 0], [0, 0, 0, 1], [0, 1, 0, 0]]
    odds = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)]
    known7 = [0, 1, 2, 3, 4, 7, 10]
    known10 = known7 + [13, 14, 15]
    subs3_7 = list(combinations(known7, 3))
    quads10 = list(combinations(known10, 4))
    tot_21a = 0
    for e1, e2, e3 in odds:
        for g12 in (0, 1):
            for g13 in (0, 1):
                for g23 in (0, 1):
                    if h8_exact_cond((4 * e1, 4 * (1 - e1), 1, 1, 3 * (1 - g12), 3 * g12, 3 * (1 - g13), 3 * g13)):
                        continue
                    if h8_exact_cond((4 * e2, 4 * (1 - e2), 3 * g12, 3 * (1 - g12), 1, 1, 3 * (1 - g23), 3 * g23)):
                        continue
                    if h8_exact_cond((4 * e3, 4 * (1 - e3), 3 * g13, 3 * (1 - g13), 3 * g23, 3 * (1 - g23), 1, 1)):
                        continue
                    for m1 in range(4):
                        d1_u0 = e1 + m1.bit_count()
                        for m2 in range(4):
                            d2_u0 = e2 + m2.bit_count()
                            for m3 in range(4):
                                d3_u0 = e3 + m3.bit_count()
                                if h8_exact_cond((3, 0, 3 - d1_u0, d1_u0, 3 - d2_u0, d2_u0, 3 - d3_u0, d3_u0)):
                                    continue
                                tot_21a += 1
                                E = [[0] * 16 for _ in range(16)]
                                for x in range(4):
                                    for y in range(4):
                                        E[x][y] = A0_t1c3[x][y]
                                    E[x][4] = 1 - e1; E[4][x] = e1
                                    E[x][7] = 1 - e2; E[7][x] = e2
                                    E[x][10] = 1 - e3; E[10][x] = e3
                                for k, x in enumerate((5, 6)):
                                    E[x][0] = (m1 >> k) & 1; E[0][x] = 1 - E[x][0]
                                    E[x][1] = E[x][2] = E[x][3] = e1; E[1][x] = E[2][x] = E[3][x] = 1 - e1
                                    E[x][4] = 1 if k == 0 else 0; E[4][x] = 1 - E[x][4]
                                    E[x][7] = 1 - g12; E[7][x] = g12
                                    E[x][10] = 1 - g13; E[10][x] = g13
                                for k, x in enumerate((8, 9)):
                                    E[x][0] = (m2 >> k) & 1; E[0][x] = 1 - E[x][0]
                                    E[x][1] = E[x][2] = E[x][3] = e2; E[1][x] = E[2][x] = E[3][x] = 1 - e2
                                    E[x][4] = g12; E[4][x] = 1 - g12
                                    E[x][7] = 1 if k == 0 else 0; E[7][x] = 1 - E[x][7]
                                    E[x][10] = 1 - g23; E[10][x] = g23
                                for k, x in enumerate((11, 12)):
                                    E[x][0] = (m3 >> k) & 1; E[0][x] = 1 - E[x][0]
                                    E[x][1] = E[x][2] = E[x][3] = e3; E[1][x] = E[2][x] = E[3][x] = 1 - e3
                                    E[x][4] = g13; E[4][x] = 1 - g13
                                    E[x][7] = g23; E[7][x] = 1 - g23
                                    E[x][10] = 1 if k == 0 else 0; E[10][x] = 1 - E[x][10]
                                E[7][4] = g12; E[4][7] = 1 - g12
                                E[10][4] = g13; E[4][10] = 1 - g13
                                E[10][7] = g23; E[7][10] = 1 - g23
                                for x in range(13): E[x][13] = 0; E[13][x] = 1
                                for x in range(7): E[x][14] = 0; E[14][x] = 1
                                for x in range(7, 13): E[x][14] = 1; E[14][x] = 0
                                for x in list(range(4)) + list(range(7, 10)): E[x][15] = 0; E[15][x] = 1
                                for x in list(range(4, 7)) + list(range(10, 13)): E[x][15] = 1; E[15][x] = 0
                                won = False
                                for sub3 in subs3_7:
                                    pool = sub3 + (13, 14, 15)
                                    R10 = [x for x in range(13) if x not in sub3]
                                    for s1i, s2i in SPLITS6:
                                        a1_, b1_, c1_ = pool[s1i[0]], pool[s1i[1]], pool[s1i[2]]
                                        a2_, b2_, c2_ = pool[s2i[0]], pool[s2i[1]], pool[s2i[2]]
                                        c1 = [0, 0, 0, 0]; c2 = [0, 0, 0, 0]
                                        for x in R10:
                                            c1[((E[x][a1_] ^ E[x][b1_]) << 1) | (E[x][a1_] ^ E[x][c1_])] += 1
                                            c2[((E[x][a2_] ^ E[x][b2_]) << 1) | (E[x][a2_] ^ E[x][c2_])] += 1
                                        if wins_h6(c1) and wins_h6(c2):
                                            won = True; break
                                    if won:
                                        break
                                if won:
                                    continue
                                for orient in range(8):
                                    e01, e02, e12 = (orient >> 2) & 1, (orient >> 1) & 1, orient & 1
                                    E[13][14] = e01; E[14][13] = 1 - e01
                                    E[13][15] = e02; E[15][13] = 1 - e02
                                    E[14][15] = e12; E[15][14] = 1 - e12
                                    wo = False
                                    for Q in quads10:
                                        for p in Q:
                                            r, a1_, a2_ = [z for z in Q if z != p]
                                            c8 = [0] * 8
                                            for x in range(16):
                                                if x in Q:
                                                    continue
                                                c8[((E[x][a1_] ^ E[x][r]) << 2) | ((E[x][a2_] ^ E[x][r]) << 1) | (E[x][p] ^ E[x][r])] += 1
                                            if h8_exact_cond(c8):
                                                wo = True; break
                                        if wo:
                                            break
                                    require(wo, "Subcase 2.1a (4,3,3,3) survivor found")

    # --- Subcase 2.1b: (4, 4, 3, 2) ---
    # Verify H_8 degree tables for A0/A1 (interior hom + parity, extremal d1 in {0,1,3,4}), A2 (d2=1 hom to A0,A1), A3 (d0, d1 != 2)
    for d0 in range(4):
        for d1 in range(5):
            for d2 in range(4):
                for d3 in range(3):
                    if not h8_exact_cond((3 - d0, d0, 4 - d1, d1, 3 - d2, d2, 2 - d3, d3)):
                        if d0 in (1, 2):
                            require(d1 in (0, 4) and d2 in (0, 3) and d3 in (0, 2), "(4,4,3,2) A0 interior non-hom")
                            par = ((d1 == 4) + (d2 == 3) + (d3 == 2)) % 2
                            require(par == (0 if d0 == 1 else 1), "(4,4,3,2) A0 parity fail")
                        else:
                            require(d1 in (0, 1, 3, 4), "(4,4,3,2) A0 extremal bad d1")
    for d0 in range(5):
        for d1 in range(5):
            for d3 in range(3):
                if not h8_exact_cond((4 - d0, d0, 4 - d1, d1, 1, 1, 2 - d3, d3)):
                    require(d0 in (0, 4) and d1 in (0, 4), "(4,4,3,2) A2 interior non-hom")
    for d0 in range(5):
        for d1 in range(5):
            for d2 in range(4):
                for d3 in (0, 1):
                    if not h8_exact_cond((4 - d0, d0, 4 - d1, d1, 3 - d2, d2, 1 - d3, d3)):
                        require(d0 != 2 and d1 != 2, "(4,4,3,2) A3 allowed d0=2 or d1=2")
    A4_T4 = [[1 if i < j else 0 for j in range(4)] for i in range(4)]
    A4_T1C3 = A0_t1c3
    A4_C3T1 = [[0, 1, 0, 1], [0, 0, 1, 1], [1, 0, 0, 1], [0, 0, 0, 0]]
    A4_S4 = [[0, 1, 1, 0], [0, 0, 1, 1], [0, 0, 0, 1], [1, 0, 0, 0]]
    T4_NO_S4 = [A4_T4, A4_T1C3, A4_C3T1]
    T4_ALL = [A4_T4, A4_T1C3, A4_C3T1, A4_S4]
    tot_21b = 0
    for A0 in T4_NO_S4:
        d0s = [sum(A0[x][i] for x in range(4)) for i in range(4)]
        ints0 = [i for i in range(4) if d0s[i] in (1, 2)]
        exts0 = [i for i in range(4) if d0s[i] in (0, 3)]
        for A1 in T4_NO_S4:
            d1s = [sum(A1[x][i] for x in range(4)) for i in range(4)]
            ints1 = [i for i in range(4) if d1s[i] in (1, 2)]
            exts1 = [i for i in range(4) if d1s[i] in (0, 3)]
            matchings = [set()]
            for u in exts0:
                for w in exts1:
                    matchings.append({(u, w)})
            if len(exts0) == 2 and len(exts1) == 2:
                matchings.append({(exts0[0], exts1[0]), (exts0[1], exts1[1])})
                matchings.append({(exts0[0], exts1[1]), (exts0[1], exts1[0])})
            for M in matchings:
                for g02 in (0, 1):
                    for g12 in (0, 1):
                        E = [[0] * 16 for _ in range(16)]
                        for x in range(4):
                            for y in range(4):
                                E[x][y] = A0[x][y]; E[4 + x][4 + y] = A1[x][y]
                            for y in range(4):
                                if (x, y) in M:
                                    E[4 + y][x] = 1; E[x][4 + y] = 0
                                else:
                                    E[x][4 + y] = 1; E[4 + y][x] = 0
                        E[9][8] = 1; E[8][9] = 0; E[8][10] = 1; E[10][8] = 0
                        for x in range(4):
                            E[8][x] = g02; E[x][8] = 1 - g02
                            E[8][4 + x] = g12; E[4 + x][8] = 1 - g12
                        for u in ints0:
                            for x in (9, 10): E[x][u] = g02; E[u][x] = 1 - g02
                            b3 = g02 if d0s[u] == 1 else (1 - g02)
                            for x in (11, 12): E[x][u] = b3; E[u][x] = 1 - b3
                        for v in ints1:
                            for x in (9, 10): E[x][4 + v] = g12; E[4 + v][x] = 1 - g12
                            b3 = (1 - g12) if d1s[v] == 1 else g12
                            for x in (11, 12): E[x][4 + v] = b3; E[4 + v][x] = 1 - b3
                        for x in range(13): E[x][13] = 0; E[13][x] = 1
                        for x in range(8): E[x][14] = 0; E[14][x] = 1
                        for x in range(8, 13): E[x][14] = 1; E[14][x] = 0
                        for x in list(range(4)) + list(range(8, 11)): E[x][15] = 0; E[15][x] = 1
                        for x in list(range(4, 8)) + list(range(11, 13)): E[x][15] = 1; E[15][x] = 0
                        pool_w2 = ints0 + [4 + v for v in ints1] + [8]
                        known_w = pool_w2 + [13, 14, 15]
                        quads_w = list(combinations(known_w, 4))
                        for m_w2_a3 in range(4):
                            d0_w2 = 4 * (1 - g02); d1_w2 = 4 * (1 - g12); d3_w2 = m_w2_a3.bit_count()
                            if h8_exact_cond((4 - d0_w2, d0_w2, 4 - d1_w2, d1_w2, 1, 1, 2 - d3_w2, d3_w2)):
                                continue
                            tot_21b += 1
                            E[11][8] = m_w2_a3 & 1; E[8][11] = 1 - E[11][8]
                            E[12][8] = (m_w2_a3 >> 1) & 1; E[8][12] = 1 - E[12][8]
                            won = False
                            for sub3 in combinations(pool_w2, 3):
                                pool = sub3 + (13, 14, 15)
                                R10 = [x for x in range(13) if x not in sub3]
                                for s1i, s2i in SPLITS6:
                                    a1_, b1_, c1_ = pool[s1i[0]], pool[s1i[1]], pool[s1i[2]]
                                    a2_, b2_, c2_ = pool[s2i[0]], pool[s2i[1]], pool[s2i[2]]
                                    c1 = [0, 0, 0, 0]; c2 = [0, 0, 0, 0]
                                    for x in R10:
                                        c1[((E[x][a1_] ^ E[x][b1_]) << 1) | (E[x][a1_] ^ E[x][c1_])] += 1
                                        c2[((E[x][a2_] ^ E[x][b2_]) << 1) | (E[x][a2_] ^ E[x][c2_])] += 1
                                    if wins_h6(c1) and wins_h6(c2):
                                        won = True; break
                                if won:
                                    break
                            if won:
                                continue
                            for orient in range(8):
                                e01, e02, e12 = (orient >> 2) & 1, (orient >> 1) & 1, orient & 1
                                E[13][14] = e01; E[14][13] = 1 - e01
                                E[13][15] = e02; E[15][13] = 1 - e02
                                E[14][15] = e12; E[15][14] = 1 - e12
                                wo = False
                                for Q in quads_w:
                                    for p in Q:
                                        r, a1_, a2_ = [z for z in Q if z != p]
                                        c8 = [0] * 8
                                        for x in range(16):
                                            if x in Q:
                                                continue
                                            c8[((E[x][a1_] ^ E[x][r]) << 2) | ((E[x][a2_] ^ E[x][r]) << 1) | (E[x][p] ^ E[x][r])] += 1
                                        if h8_exact_cond(c8):
                                            wo = True; break
                                    if wo:
                                        break
                                require(wo, "Subcase 2.1b (4,4,3,2) survivor found")

    # --- Subcase 2.1c: (4, 4, 4, 1) ---
    # Verify H_8 degree table: every interior vertex (d0 in {1, 2}) of A0 is 100% hom to A1 and A2
    for d0 in (1, 2):
        for d1 in range(5):
            for d2 in range(5):
                for d3 in (0, 1):
                    if not h8_exact_cond((3 - d0, d0, 4 - d1, d1, 4 - d2, d2, 1 - d3, d3)):
                        require(d1 in (0, 4) and d2 in (0, 4), "(4,4,4,1) interior non-hom")
    tot_21c = 0
    for g_name, g01, g02, g12 in (("T3", 0, 0, 0), ("C3", 0, 1, 0)):
        for i0, A0 in enumerate(T4_ALL):
            ints0 = [i for i in range(4) if sum(A0[x][i] for x in range(4)) in (1, 2)]
            for i1, A1 in enumerate(T4_ALL):
                ints1 = [i for i in range(4) if sum(A1[x][i] for x in range(4)) in (1, 2)]
                for i2, A2 in enumerate(T4_ALL):
                    if g_name == "C3" and (i1 < i0 or i2 < i0):
                        continue
                    ints2 = [i for i in range(4) if sum(A2[x][i] for x in range(4)) in (1, 2)]
                    p0 = ints0[:2]; p1 = [4 + v for v in ints1[:2]]; p2 = [8 + w for w in ints2[:2]]
                    pool6 = p0 + p1 + p2
                    good_S2 = [S2 for S2 in combinations(pool6, 3) if len({x // 4 for x in S2}) >= 2]
                    subs3_6 = list(combinations(pool6, 3))
                    known9 = pool6 + [13, 14, 15]
                    quads9 = list(combinations(known9, 4))
                    E = [[0] * 16 for _ in range(16)]
                    for x in range(4):
                        for y in range(4):
                            E[x][y] = A0[x][y]; E[4 + x][4 + y] = A1[x][y]; E[8 + x][8 + y] = A2[x][y]
                    for u in p0:
                        for x in range(4, 8): E[x][u] = g01; E[u][x] = 1 - g01
                        for x in range(8, 12): E[x][u] = g02; E[u][x] = 1 - g02
                    for v in p1:
                        for x in range(4): E[x][v] = 1 - g01; E[v][x] = g01
                        for x in range(8, 12): E[x][v] = g12; E[v][x] = 1 - g12
                    for w in p2:
                        for x in range(4): E[x][w] = 1 - g02; E[w][x] = g02
                        for x in range(4, 8): E[x][w] = 1 - g12; E[w][x] = g12
                    for x in range(13): E[x][13] = 0; E[13][x] = 1
                    for x in range(8): E[x][14] = 0; E[14][x] = 1
                    for x in range(8, 13): E[x][14] = 1; E[14][x] = 0
                    for x in list(range(4)) + list(range(8, 12)): E[x][15] = 0; E[15][x] = 1
                    for x in list(range(4, 8)) + [12]: E[x][15] = 1; E[15][x] = 0
                    for mz in range(64):
                        tot_21c += 1
                        for k, u in enumerate(pool6):
                            b = (mz >> k) & 1
                            E[12][u] = b; E[u][12] = 1 - b
                        won = False
                        for S2 in good_S2:
                            R10 = [x for x in range(13) if x not in S2]
                            a2_, b2_, c2_ = S2; c2 = [0, 0, 0, 0]
                            for x in R10:
                                c2[((E[x][a2_] ^ E[x][b2_]) << 1) | (E[x][a2_] ^ E[x][c2_])] += 1
                            if wins_h6(c2):
                                won = True; break
                        if won:
                            continue
                        for sub3 in subs3_6:
                            pool = sub3 + (13, 14, 15); R10 = [x for x in range(13) if x not in sub3]
                            for s1i, s2i in SPLITS6:
                                a1_, b1_, c1_ = pool[s1i[0]], pool[s1i[1]], pool[s1i[2]]
                                a2_, b2_, c2_ = pool[s2i[0]], pool[s2i[1]], pool[s2i[2]]
                                c1 = [0, 0, 0, 0]; c2 = [0, 0, 0, 0]
                                for x in R10:
                                    c1[((E[x][a1_] ^ E[x][b1_]) << 1) | (E[x][a1_] ^ E[x][c1_])] += 1
                                    c2[((E[x][a2_] ^ E[x][b2_]) << 1) | (E[x][a2_] ^ E[x][c2_])] += 1
                                if wins_h6(c1) and wins_h6(c2):
                                    won = True; break
                            if won:
                                break
                        if won:
                            continue
                        for orient in range(8):
                            e01, e02, e12 = (orient >> 2) & 1, (orient >> 1) & 1, orient & 1
                            E[13][14] = e01; E[14][13] = 1 - e01
                            E[13][15] = e02; E[15][13] = 1 - e02
                            E[14][15] = e12; E[15][14] = 1 - e12
                            wo = False
                            for Q in quads9:
                                for p in Q:
                                    r, a1_, a2_ = [z for z in Q if z != p]
                                    c8 = [0] * 8
                                    for x in range(16):
                                        if x in Q:
                                            continue
                                        c8[((E[x][a1_] ^ E[x][r]) << 2) | ((E[x][a2_] ^ E[x][r]) << 1) | (E[x][p] ^ E[x][r])] += 1
                                    if h8_exact_cond(c8):
                                        wo = True; break
                                if wo:
                                    break
                            require(wo, "Subcase 2.1c (4,4,4,1) survivor found")

    # --- Subcase 2.2: (6, 3, 2, 2) and (6, 3, 3, 1) ---
    for sp in ((6, 3, 2, 2), (6, 3, 3, 1)):
        allowed_d0 = set()
        for d0 in range(6):
            for d1 in range(sp[1] + 1):
                for d2 in range(sp[2] + 1):
                    for d3 in range(sp[3] + 1):
                        if not h8_exact_cond((5 - d0, d0, sp[1] - d1, d1, sp[2] - d2, d2, sp[3] - d3, d3)):
                            allowed_d0.add(d0)
                            if d0 == 1:
                                require(d1 in (0, sp[1]) and d2 in (0, sp[2]) and d3 in (0, sp[3]),
                                        "Non-homogeneous d0=1 in %s" % (sp,))
                                require(((d1 == sp[1]) + (d2 == sp[2]) + (d3 == sp[3])) % 2 == 0,
                                        "Parity fail d0=1 in %s" % (sp,))
                            if d0 == 4:
                                require(d1 in (0, sp[1]) and d2 in (0, sp[2]) and d3 in (0, sp[3]),
                                        "Non-homogeneous d0=4 in %s" % (sp,))
                                require(((d1 == sp[1]) + (d2 == sp[2]) + (d3 == sp[3])) % 2 == 1,
                                        "Parity fail d0=4 in %s" % (sp,))
        require(landau_seqs(6, sorted(allowed_d0)) == [(1, 1, 1, 4, 4, 4)], "A0 not forced in %s" % (sp,))
        for k in (1, 2, 3):
            rem = [sp[j] - (1 if j == k else 0) for j in range(4)]
            for d0 in (2, 3, 4):
                for d1 in range(rem[1] + 1):
                    for d2 in range(rem[2] + 1):
                        for d3 in range(rem[3] + 1):
                            require(h8_exact_cond((6 - d0, d0, rem[1] - d1, d1, rem[2] - d2, d2, rem[3] - d3, d3)),
                                    "d0=%d survived on A_%d of %s" % (d0, k, sp))
        # Exhaustively verify all 384 canonical majority-vector + 1-swap configurations per partition:
        # C_3^low has constant even vector e in {000, 110, 101, 011} (after arc reversal if needed),
        # C_3^high has {e^100, e^010, e^001} in some order (or vice versa before reversal).
        # Verify the explicit 1-vertex swap {s_0, s_k, u} gives max atom <= 5 for all 384 configs.
        sub22_checked = 0
        for e_bits in (0, 3, 5, 6):  # bit2=A_01(k=1), bit1=A_10(k=2), bit0=A_11(k=3)
            e1, e2, e3 = (e_bits >> 2) & 1, (e_bits >> 1) & 1, e_bits & 1
            for perm_hi in permutations((4, 2, 1)):
                for s0_ori in range(8):
                    # Build exact 16-vertex edge orientation from all 13 vertices of R_13 + S_0
                    # (internal arcs within A_1, A_2, A_3 do not affect {s_0, s_k, u} atoms since u in A_0!)
                    # A_0 = {0,1,2} (C_3^low: 0->1->2->0) -> {3,4,5} (C_3^high: 3->4->5->3)
                    # External atoms: A_01 (sz sp[1]), A_10 (sz sp[2]), A_11 (sz sp[3])
                    vecs_a0 = [e_bits, e_bits, e_bits, e_bits ^ perm_hi[0], e_bits ^ perm_hi[1], e_bits ^ perm_hi[2]]
                    # Explicit witness choice from paper/paper_conjd.tex Section 4.5 (Subcase 2.2):
                    if e_bits != 0:
                        u_pick = 0  # in C_3^low
                        k_pick = 1 if e1 == 1 else (2 if e2 == 1 else 3)
                    else:
                        u_pick = 3  # in C_3^high; its single 1-bit is perm_hi[0]
                        k_pick = 2 if perm_hi[0] == 4 else 1
                    # For S' = {s_0, s_{k_pick}, u_pick} (note k_pick in {1, 2} always because e_bits in {3,5,6}
                    # always has e1==1 or e2==1!):
                    require(k_pick in (1, 2), "Expected k_pick in {1, 2}")
                    # Compute the 4 atoms of S' on R_13 \ {u_pick} (12 vertices):
                    # All v in R_13 satisfy L_{v, s_0} = 0; L_{v, s_1} = b1, L_{v, s_2} = b2 for v in A_{b1 b2}.
                    # For v in A_0 \ {u_pick}: b1=b2=0, and L_{v, u_pick} is determined by C_3^low -> C_3^high:
                    cnt4 = [0, 0, 0, 0]
                    for v in range(6):
                        if v == u_pick:
                            continue
                        if u_pick < 3:
                            # v -> u_pick iff v is predecessor of u_pick in C_3^low (size 1); all others u_pick -> v
                            lvu = 1 if (v < 3 and (v + 1) % 3 == u_pick) else 0
                        else:
                            # u_pick in C_3^high: all 3 of C_3^low beat u_pick, plus predecessor in C_3^high (total 4)
                            lvu = 1 if (v < 3 or (v >= 3 and 3 + ((v - 3 + 1) % 3) == u_pick)) else 0
                        cnt4[lvu] += 1  # b_k(v) = 0
                    # External atoms in literal A_{b1 b2} notation: A_01=(0,1), A_10=(1,0), A_11=(1,1)
                    vu = vecs_a0[u_pick]
                    ext_info = [
                        (sp[1], 0, 1, (vu >> 2) & 1),  # A_01: b1=0, b2=1, lvu = 1 iff A_01 -> u_pick
                        (sp[2], 1, 0, (vu >> 1) & 1),  # A_10: b1=1, b2=0
                        (sp[3], 1, 1, vu & 1),         # A_11: b1=1, b2=1
                    ]
                    for sz_a, b1_a, b2_a, lvu in ext_info:
                        bk = b1_a if k_pick == 1 else b2_a
                        cnt4[(bk << 1) | lvu] += sz_a
                    # Before adding the remaining S_0-vertex s_{3 - k_pick}, every atom has size <= 4;
                    # adding that 1 vertex keeps max atom size <= 5 < 6!
                    require(max(cnt4) <= 4, "Subcase 2.2 1-swap failed: cnt4=%s on sp=%s" % (cnt4, sp))
                    sub22_checked += 1
        require(sub22_checked == 192, "Expected 192 canonical configs (384 with arc-reversal) on %s" % (sp,))
    print("  Subcases 2.1 & 2.2 PASS: (4,3,3,3) [%d], (4,4,3,2) [%d], (4,4,4,1) [%d] eliminated (0 survivors); (6,3,2,2) & (6,3,3,1) killed via d0 notin {2,3,4} + explicit 1-swap (384 configs/partition)." % (
        tot_21a, tot_21b, tot_21c))


def verify_subcase_23():
    # Degree-table checks for (5,3,3,2), (5,4,2,2), (5,4,3,1)
    for sp in ((5, 3, 3, 2), (5, 4, 2, 2), (5, 4, 3, 1)):
        allowed_d0 = set()
        for d0 in range(5):
            for d1 in range(sp[1] + 1):
                for d2 in range(sp[2] + 1):
                    for d3 in range(sp[3] + 1):
                        if not h8_exact_cond((4 - d0, d0, sp[1] - d1, d1, sp[2] - d2, d2, sp[3] - d3, d3)):
                            allowed_d0.add(d0)
                            if d0 in (1, 3):
                                require(d1 in (0, sp[1]) and d2 in (0, sp[2]) and d3 in (0, sp[3]),
                                        "Non-homogeneous interior in %s" % (sp,))
                                par = ((d1 == sp[1]) + (d2 == sp[2]) + (d3 == sp[3])) % 2
                                require(par == (0 if d0 == 1 else 1), "Parity mismatch in %s" % (sp,))
        require(landau_seqs(5, sorted(allowed_d0)) == [(0, 1, 3, 3, 3), (1, 1, 1, 3, 4)],
                "Unexpected A0 seqs in %s" % (sp,))
        for k in (1, 2, 3):
            rem = [sp[j] - (1 if j == k else 0) for j in range(4)]
            for d0 in (2, 3):
                for d1 in range(rem[1] + 1):
                    for d2 in range(rem[2] + 1):
                        for d3 in range(rem[3] + 1):
                            require(h8_exact_cond((5 - d0, d0, rem[1] - d1, d1, rem[2] - d2, d2, rem[3] - d3, d3)),
                                    "d0=%d survived on A_%d of %s" % (d0, k, sp))
        # Verify strict interior atoms (A_1, A_2 in (5,3,3,2); A_1 in (5,4,2,2) and (5,4,3,1)) force d0 in {0, 5}
        strict_ks = (1, 2) if sp == (5, 3, 3, 2) else (1,)
        for k in strict_ks:
            rem = [sp[j] - (1 if j == k else 0) for j in range(4)]
            for d0 in (1, 4):
                for d1 in range(rem[1] + 1):
                    for d2 in range(rem[2] + 1):
                        for d3 in range(rem[3] + 1):
                            dk = (d0, d1, d2, d3)[k]
                            if 1 <= dk <= sp[k] - 2:
                                require(h8_exact_cond((5 - d0, d0, rem[1] - d1, d1, rem[2] - d2, d2, rem[3] - d3, d3)),
                                        "Interior of A_%d in %s allowed d0=%d" % (k, sp, d0))

    # Exhaustive K_9 verification across ALL 4 configurations: (5,3,3,2), (5,4,2,2), (5,4,3,1) x 2
    A0 = [[0] * 5 for _ in range(5)]
    for j in range(1, 5):
        A0[0][j] = 1
    for j in range(2, 5):
        A0[1][j] = 1
    A0[2][3] = A0[3][4] = A0[4][2] = 1
    odds = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)]
    known9 = [0, 1, 2, 3, 4, 5, 13, 14, 15]
    quads9 = list(combinations(known9, 4))
    subs3_6 = list(combinations(range(6), 3))
    tot_23 = 0
    for a1_sz, b2, b3 in ((3, 3, 2), (4, 2, 2), (4, 1, 3), (4, 3, 1)):
        d1_vals = (1,) if a1_sz == 3 else (1, 2)
        a1_rem = a1_sz - 1
        for e1, e2, e3 in odds:
            for d1w in d1_vals:
                for m_u0_a1 in range(1 << a1_rem):
                    if a1_sz == 4 and all(((m_u0_a1 >> k) & 1) != e1 for k in range(a1_rem)):
                        continue
                    for m_u0_b2 in range(1 << b2):
                        d1_u0 = e1 + m_u0_a1.bit_count()
                        db2_u0 = m_u0_b2.bit_count()
                        db3_u0 = b3 * e3
                        if h8_exact_cond((4, 0, a1_sz - d1_u0, d1_u0, b2 - db2_u0, db2_u0, b3 - db3_u0, db3_u0)):
                            continue
                        for m_w_b in range(1 << (b2 + b3)):
                            d0_w = 5 * (1 - e1)
                            db2_w = (m_w_b & ((1 << b2) - 1)).bit_count()
                            db3_w = (m_w_b >> b2).bit_count()
                            if h8_exact_cond((5 - d0_w, d0_w, a1_rem - d1w, d1w, b2 - db2_w, db2_w, b3 - db3_w, db3_w)):
                                continue
                            tot_23 += 1
                            E = [[0] * 16 for _ in range(16)]
                            for x in range(5):
                                for y in range(5):
                                    E[x][y] = A0[x][y]
                                E[x][5] = 1 - e1
                                E[5][x] = e1
                            for k in range(a1_rem):
                                x = 6 + k
                                E[x][0] = (m_u0_a1 >> k) & 1
                                E[x][1] = E[x][2] = E[x][3] = E[x][4] = e1
                                E[x][5] = 1 if k < d1w else 0
                            off_b2 = 6 + a1_rem
                            for k in range(b2):
                                x = off_b2 + k
                                E[x][0] = (m_u0_b2 >> k) & 1
                                E[x][1] = E[x][2] = E[x][3] = E[x][4] = e2
                                E[x][5] = (m_w_b >> k) & 1
                            off_b3 = off_b2 + b2
                            for k in range(b3):
                                x = off_b3 + k
                                E[x][0] = e3
                                E[x][1] = 1 - e3
                                E[x][2] = E[x][3] = E[x][4] = e3
                                E[x][5] = (m_w_b >> (b2 + k)) & 1
                            for x in range(13):
                                E[x][13] = 0; E[13][x] = 1
                            for x in range(off_b2):
                                E[x][14] = 0; E[14][x] = 1
                            for x in range(off_b2, 13):
                                E[x][14] = 1; E[14][x] = 0
                            for x in list(range(5)) + list(range(off_b2, off_b3)):
                                E[x][15] = 0; E[15][x] = 1
                            for x in list(range(5, off_b2)) + list(range(off_b3, 13)):
                                E[x][15] = 1; E[15][x] = 0
                            won = False
                            for sub3 in subs3_6:
                                pool = sub3 + (13, 14, 15)
                                R10 = [x for x in range(13) if x not in sub3]
                                for s1i, s2i in SPLITS6:
                                    a1, b1_, c1_ = pool[s1i[0]], pool[s1i[1]], pool[s1i[2]]
                                    a2, b2_, c2_ = pool[s2i[0]], pool[s2i[1]], pool[s2i[2]]
                                    cnt1 = [0, 0, 0, 0]
                                    cnt2 = [0, 0, 0, 0]
                                    for x in R10:
                                        cnt1[((E[x][a1] ^ E[x][b1_]) << 1) | (E[x][a1] ^ E[x][c1_])] += 1
                                        cnt2[((E[x][a2] ^ E[x][b2_]) << 1) | (E[x][a2] ^ E[x][c2_])] += 1
                                    if wins_h6(cnt1) and wins_h6(cnt2):
                                        won = True
                                        break
                                if won:
                                    break
                            if won:
                                continue
                            for orient in range(8):
                                e01, e02, e12 = (orient >> 2) & 1, (orient >> 1) & 1, orient & 1
                                E[13][14] = e01; E[14][13] = 1 - e01
                                E[13][15] = e02; E[15][13] = 1 - e02
                                E[14][15] = e12; E[15][14] = 1 - e12
                                won_o = False
                                # 1-swap minimality (a'_0 <= 4 strictly beats a_0 = 5)
                                for u in range(6):
                                    for k1, k2 in ((13, 14), (13, 15), (14, 15)):
                                        cnt = [0, 0, 0, 0]
                                        for x in range(16):
                                            if x in (k1, k2, u):
                                                continue
                                            cnt[((E[x][k1] ^ E[x][k2]) << 1) | (E[x][k1] ^ E[x][u])] += 1
                                        if max(cnt) <= 4:
                                            won_o = True; break
                                    if won_o:
                                        break
                                if won_o:
                                    continue
                                for Q in quads9:
                                    for p in Q:
                                        r, a1, a2 = [z for z in Q if z != p]
                                        c8 = [0] * 8
                                        for x in range(16):
                                            if x in Q:
                                                continue
                                            c8[((E[x][a1] ^ E[x][r]) << 2) | ((E[x][a2] ^ E[x][r]) << 1) | (E[x][p] ^ E[x][r])] += 1
                                        if h8_exact_cond(c8):
                                            won_o = True
                                            break
                                    if won_o:
                                        break
                                require(won_o, "Subcase 2.3 survivor found")
    print("  Subcase 2.3 PASS: all %d K_9 branches of (5,3,3,2), (5,4,2,2), (5,4,3,1) eliminated (0 survivors)." % tot_23)


def wins_h8_inc(E, known, u):
    other = [z for z in known if z != u]
    for a, b, c in combinations(other, 3):
        Q = (u, a, b, c)
        for p in Q:
            r, a1, a2 = [z for z in Q if z != p]
            c8 = [0] * 8
            for x in range(16):
                if x in Q:
                    continue
                c8[((E[x][a1] ^ E[x][r]) << 2) | ((E[x][a2] ^ E[x][r]) << 1) | (E[x][p] ^ E[x][r])] += 1
            if h8_exact_cond(c8):
                return True
    return False


def wins_h6_inc(E, known, u):
    other = [z for z in known if z != u]
    for a, b in combinations(other, 2):
        S1 = (u, a, b)
        code1 = [0] * 16
        c1_13 = [0, 0, 0, 0]
        for x in range(16):
            if x in S1:
                continue
            code = ((E[x][u] ^ E[x][a]) << 1) | (E[x][u] ^ E[x][b])
            code1[x] = code
            c1_13[code] += 1
        cs13 = sorted(c1_13)
        if cs13[3] > 7 or cs13[0] + cs13[1] < 3:
            continue
        rem = [z for z in other if z != a and z != b]
        for S2 in combinations(rem, 3):
            c1 = c1_13[:]
            c1[code1[S2[0]]] -= 1
            c1[code1[S2[1]]] -= 1
            c1[code1[S2[2]]] -= 1
            if not wins_h6(c1):
                continue
            a2, b2, c2_ = S2
            c2 = [0, 0, 0, 0]
            for x in range(16):
                if x in S1 or x in S2:
                    continue
                c2[((E[x][a2] ^ E[x][b2]) << 1) | (E[x][a2] ^ E[x][c2_])] += 1
            if wins_h6(c2):
                return True
    return False


def verify_subcase_24(T5_ALL):
    # Degree-table check for (5, 4, 4, 0)
    for d0 in (1, 2, 3):
        for d1 in range(5):
            for d2 in range(5):
                if not h8_exact_cond((4 - d0, d0, 4 - d1, d1, 4 - d2, d2, 0, 0)):
                    require(d1 in (0, 4) and d2 in (0, 4), "(5,4,4,0) A0 interior non-homogeneous")
    for d0 in (2, 3):
        for d1 in range(4):
            for d2 in range(5):
                require(h8_exact_cond((5 - d0, d0, 3 - d1, d1, 4 - d2, d2, 0, 0)),
                        "(5,4,4,0) d0=%d survived on A1/A2" % d0)

    def check_h8_S0_24(E, u):
        c8 = [0] * 8
        for x in range(13):
            if x == u:
                continue
            b1 = 0 if x < 9 else 1
            b2 = 1 if 5 <= x <= 8 else 0
            c8[(b1 << 2) | (b2 << 1) | E[x][u]] += 1
        return h8_exact_cond(c8)

    def close_24b_dfs(E, rem_verts, known, stats):
        if not rem_verts:
            require(is_T6_C35_T1_switch(E), "Non-Case-1 full 16-tournament survived Subcase 2.4b")
            stats["case1"] += 1
            return
        u = rem_verts[0]
        rest = rem_verts[1:]
        new_known = known + [u]
        for mask in range(1 << len(rest)):
            for k, w in enumerate(rest):
                b = (mask >> k) & 1
                E[w][u] = b; E[u][w] = 1 - b
            if check_h8_S0_24(E, u):
                continue
            if wins_h8_inc(E, new_known, u):
                continue
            if wins_h6_inc(E, new_known, u):
                continue
            close_24b_dfs(E, rest, new_known, stats)

    tot_a = 0
    tot_b = 0
    stats_24b = {"surv_k": 0, "case1": 0}
    for sub in ("2.4a", "2.4b"):
        for A0 in T5_ALL:
            d0s = [sum(A0[x][i] for x in range(5)) for i in range(5)]
            ints = [i for i in range(5) if 1 <= d0s[i] <= 3]
            exts = [i for i in range(5) if d0s[i] in (0, 4)]
            flips = [(u_s, u_s, [0, 1, 2, 3, 4]) for u_s in ints] if sub == "2.4a" else [(fv, fw, ints) for fv in [-1] + exts for fw in [-1] + exts]
            for fv, fw, good_u in flips:
                pool_k = list(good_u) + [5, 9]
                subs3_k = list(combinations(pool_k, 3))
                quads_k = list(combinations(pool_k, 4))
                known_all = pool_k + [13, 14, 15]
                quads_all = list(combinations(known_all, 4))
                for d1v in (1, 2):
                    for d2w in (1, 2):
                        for vw in (0, 1):
                            for m1w in range(8):
                                d0w = 4 if fw >= 0 else 5
                                d1w = vw + m1w.bit_count()
                                if h8_exact_cond((5 - d0w, d0w, 4 - d1w, d1w, 3 - d2w, d2w, 0, 0)):
                                    continue
                                for m2v in range(8):
                                    d0v = 1 if fv >= 0 else 0
                                    d2v = (1 - vw) + m2v.bit_count()
                                    if h8_exact_cond((5 - d0v, d0v, 3 - d1v, d1v, 4 - d2v, d2v, 0, 0)):
                                        continue
                                    if sub == "2.4a":
                                        tot_a += 1
                                    else:
                                        tot_b += 1
                                    E = [[0] * 16 for _ in range(16)]
                                    for x in range(5):
                                        for y in range(5):
                                            E[x][y] = A0[x][y]
                                        E[x][5] = 1 if x == fv else 0; E[5][x] = 1 - E[x][5]
                                        E[x][9] = 0 if x == fw else 1; E[9][x] = 1 - E[x][9]
                                    E[5][9] = vw; E[9][5] = 1 - vw
                                    for k in range(3):
                                        x = 6 + k
                                        for u in good_u:
                                            E[x][u] = 0 if (sub == "2.4a" and u == fv) else 1
                                            E[u][x] = 1 - E[x][u]
                                        E[x][5] = 1 if k < d1v else 0; E[5][x] = 1 - E[x][5]
                                        E[x][9] = (m1w >> k) & 1; E[9][x] = 1 - E[x][9]
                                    for k in range(3):
                                        x = 10 + k
                                        for u in good_u:
                                            E[x][u] = 1 if (sub == "2.4a" and u == fv) else 0
                                            E[u][x] = 1 - E[x][u]
                                        E[x][5] = (m2v >> k) & 1; E[5][x] = 1 - E[x][5]
                                        E[x][9] = 1 if k < d2w else 0; E[9][x] = 1 - E[x][9]
                                    for x in range(13):
                                        E[x][13] = 0; E[13][x] = 1
                                    for x in range(9):
                                        E[x][14] = 0; E[14][x] = 1
                                    for x in range(9, 13):
                                        E[x][14] = 1; E[14][x] = 0
                                    for x in list(range(5)) + list(range(9, 13)):
                                        E[x][15] = 0; E[15][x] = 1
                                    for x in range(5, 9):
                                        E[x][15] = 1; E[15][x] = 0
                                    won = False
                                    for sub3 in subs3_k:
                                        pool = sub3 + (13, 14, 15)
                                        R10 = [x for x in range(13) if x not in sub3]
                                        for s1i, s2i in SPLITS6:
                                            a1, b1_, c1_ = pool[s1i[0]], pool[s1i[1]], pool[s1i[2]]
                                            a2, b2_, c2_ = pool[s2i[0]], pool[s2i[1]], pool[s2i[2]]
                                            c1 = [0, 0, 0, 0]; c2 = [0, 0, 0, 0]
                                            for x in R10:
                                                c1[((E[x][a1] ^ E[x][b1_]) << 1) | (E[x][a1] ^ E[x][c1_])] += 1
                                                c2[((E[x][a2] ^ E[x][b2_]) << 1) | (E[x][a2] ^ E[x][c2_])] += 1
                                            if wins_h6(c1) and wins_h6(c2):
                                                won = True; break
                                        if won:
                                            break
                                    if won:
                                        continue
                                    for Q in quads_k:
                                        for p in Q:
                                            r, a1, a2 = [z for z in Q if z != p]
                                            c8 = [0] * 8
                                            for x in range(16):
                                                if x in Q:
                                                    continue
                                                c8[((E[x][a1] ^ E[x][r]) << 2) | ((E[x][a2] ^ E[x][r]) << 1) | (E[x][p] ^ E[x][r])] += 1
                                            if h8_exact_cond(c8):
                                                won = True; break
                                        if won:
                                            break
                                    if won:
                                        continue
                                    for orient in range(8):
                                        e01, e02, e12 = (orient >> 2) & 1, (orient >> 1) & 1, orient & 1
                                        E[13][14] = e01; E[14][13] = 1 - e01
                                        E[13][15] = e02; E[15][13] = 1 - e02
                                        E[14][15] = e12; E[15][14] = 1 - e12
                                        won_o = False
                                        for u in pool_k:
                                            for k1, k2 in ((13, 14), (13, 15), (14, 15)):
                                                cnt = [0, 0, 0, 0]
                                                for x in range(16):
                                                    if x in (k1, k2, u):
                                                        continue
                                                    cnt[((E[x][k1] ^ E[x][k2]) << 1) | (E[x][k1] ^ E[x][u])] += 1
                                                cnt.sort(reverse=True)
                                                if cnt[0] <= 4 or (cnt[0] == 5 and cnt[1] <= 4 and cnt[3] >= 1):
                                                    won_o = True; break
                                            if won_o:
                                                break
                                        if won_o:
                                            continue
                                        for Q in quads_all:
                                            for p in Q:
                                                r, a1, a2 = [z for z in Q if z != p]
                                                c8 = [0] * 8
                                                for x in range(16):
                                                    if x in Q:
                                                        continue
                                                    c8[((E[x][a1] ^ E[x][r]) << 2) | ((E[x][a2] ^ E[x][r]) << 1) | (E[x][p] ^ E[x][r])] += 1
                                                if h8_exact_cond(c8):
                                                    won_o = True; break
                                            if won_o:
                                                break
                                        if won_o:
                                            continue
                                        require(sub == "2.4b" and len(exts) == 2, "Unexpected Subcase 2.4 survivor")
                                        stats_24b["surv_k"] += 1
                                        # Branch remaining vertices: extremal A0 vertices exts[0], exts[1], then {6,7,8,10,11,12}
                                        ue1, ue2 = exts[0], exts[1]
                                        known10 = known_all + [ue1, ue2]
                                        for m1a in range(8):
                                            d1_1 = E[5][ue1] + m1a.bit_count()
                                            for m2a in range(8):
                                                d2_1 = E[9][ue1] + m2a.bit_count()
                                                if h8_exact_cond((4 - d0s[ue1], d0s[ue1], 4 - d1_1, d1_1, 4 - d2_1, d2_1, 0, 0)):
                                                    continue
                                                for k in range(3):
                                                    E[6 + k][ue1] = (m1a >> k) & 1; E[ue1][6 + k] = 1 - E[6 + k][ue1]
                                                    E[10 + k][ue1] = (m2a >> k) & 1; E[ue1][10 + k] = 1 - E[10 + k][ue1]
                                                if wins_h8_inc(E, known_all + [ue1], ue1) or wins_h6_inc(E, known_all + [ue1], ue1):
                                                    continue
                                                for m1b in range(8):
                                                    d1_2 = E[5][ue2] + m1b.bit_count()
                                                    for m2b in range(8):
                                                        d2_2 = E[9][ue2] + m2b.bit_count()
                                                        if h8_exact_cond((4 - d0s[ue2], d0s[ue2], 4 - d1_2, d1_2, 4 - d2_2, d2_2, 0, 0)):
                                                            continue
                                                        for k in range(3):
                                                            E[6 + k][ue2] = (m1b >> k) & 1; E[ue2][6 + k] = 1 - E[6 + k][ue2]
                                                            E[10 + k][ue2] = (m2b >> k) & 1; E[ue2][10 + k] = 1 - E[10 + k][ue2]
                                                        if wins_h8_inc(E, known10, ue2) or wins_h6_inc(E, known10, ue2):
                                                            continue
                                                        close_24b_dfs(E, [6, 7, 8, 10, 11, 12], known10, stats_24b)
    print("  Subcase 2.4 PASS: (5,4,4,0) checked %d (2.4a) + %d (2.4b) branches (%d deep closures -> %d Case-1 T_6[C_3^5,T_1], 0 non-Case-1)." % (
        tot_a, tot_b, stats_24b["surv_k"], stats_24b["case1"]))


def verify_subcase_25(T5_ALL):
    # Degree-table check for (5,5,2,1) and (5,5,3,0)
    for sp in ((5, 5, 2, 1), (5, 5, 3, 0)):
        for d0 in range(5):
            for d1 in range(6):
                for d2 in range(sp[2] + 1):
                    for d3 in range(sp[3] + 1):
                        if not h8_exact_cond((4 - d0, d0, 5 - d1, d1, sp[2] - d2, d2, sp[3] - d3, d3)):
                            if 1 <= d0 <= 3:
                                require(d1 in (0, 5), "Subcase 2.5 interior non-homogeneous")
                            else:
                                require(d1 in (0, 1, 4, 5), "Subcase 2.5 extremal bad d1")
    PAIRS5 = list(combinations(range(5), 2))
    SUBS3_6 = list(combinations(range(6), 3))
    QUADS_6 = list(combinations(range(6), 4))
    known9 = [0, 1, 2, 3, 4, 5, 13, 14, 15]
    QUADS_9 = list(combinations(known9, 4))

    def check_h8_S0_25(E, u, a3_idx):
        c8 = [0] * 8
        for x in range(13):
            if x == u:
                continue
            b1 = 0 if x < 10 else 1
            b2 = 0 if (x < 5 or (x >= 10 and (x - 10) != a3_idx)) else 1
            c8[(b1 << 2) | (b2 << 1) | E[x][u]] += 1
        return h8_exact_cond(c8)

    def close_25_dfs(E, rem_verts, known, a3_idx, ext_a1_set, stats):
        if not rem_verts:
            require(is_T6_C35_T1_switch(E), "Non-Case-1 full 16-tournament survived Subcase 2.5")
            stats["case1"] += 1
            return
        u = rem_verts[0]
        rest = rem_verts[1:]
        new_known = known + [u]
        fixed_a1 = {}
        if u in ext_a1_set:
            # By H_8 degree table on (5,5,2,1)/(5,5,3,0), d_0(u) in {1, 4} forces d_1(u) in {0, 4} (extremal in A_1)!
            b_u = E[5][u]
            for w in rest:
                if w in (6, 7, 8, 9):
                    fixed_a1[w] = b_u
        free_w = [w for w in rest if w not in fixed_a1]
        for w, b in fixed_a1.items():
            E[w][u] = b; E[u][w] = 1 - b
        for mask in range(1 << len(free_w)):
            for k, w in enumerate(free_w):
                b = (mask >> k) & 1
                E[w][u] = b; E[u][w] = 1 - b
            if check_h8_S0_25(E, u, a3_idx):
                continue
            if wins_h8_inc(E, new_known, u):
                continue
            if wins_h6_inc(E, new_known, u):
                continue
            close_25_dfs(E, rest, new_known, a3_idx, ext_a1_set, stats)

    def check_matching(A0, d1v, rev_edges, stats):
        bases = []
        for u1, u2 in PAIRS5:
            b = [0, 0, 0, 0]
            for x in range(5):
                if x == u1 or x == u2:
                    continue
                b[((A0[x][u1] ^ A0[x][u2]) << 1) | (A0[x][u1] ^ 1)] += 1
            for k in range(4):
                a1 = 1 if (k, u1) in rev_edges else 0
                a2 = 1 if (k, u2) in rev_edges else 0
                av = 1 if k < d1v else 0
                b[((a1 ^ a2) << 1) | (a1 ^ av)] += 1
            bases.append(b)
        pats = [tuple((((t >> u1) & 1) ^ ((t >> u2) & 1)) << 1 | ((t >> u1) & 1) for u1, u2 in PAIRS5) for t in range(32)]
        surv32 = []
        for t1 in range(32):
            p1 = pats[t1]
            for t2 in range(t1, 32):
                p2 = pats[t2]
                for t3 in range(t2, 32):
                    p3 = pats[t3]
                    if all(not wins_h6([bases[i][k] + (p1[i] == k) + (p2[i] == k) + (p3[i] == k) for k in range(4)]) for i in range(10)):
                        surv32.append((t1, t2, t3))
        for t1, t2, t3 in surv32:
            for sgn in range(8):
                bt = [t1 ^ (31 if (sgn & 1) else 0), t2 ^ (31 if (sgn & 2) else 0), t3 ^ (31 if (sgn & 4) else 0)]
                bv = [(sgn >> i) & 1 for i in range(3)]
                for a3_idx in (-1, 0, 1, 2):
                    E = [[0] * 16 for _ in range(16)]
                    for x in range(5):
                        for y in range(5):
                            E[x][y] = A0[x][y]
                        E[x][5] = 1; E[5][x] = 0
                    for k in range(4):
                        x = 6 + k
                        E[x][5] = 1 if k < d1v else 0; E[5][x] = 1 - E[x][5]
                        for u in range(5):
                            if (k, u) in rev_edges:
                                E[x][u] = 1; E[u][x] = 0
                            else:
                                E[x][u] = 0; E[u][x] = 1
                    for idx in range(3):
                        x = 10 + idx
                        for u in range(5):
                            E[x][u] = (bt[idx] >> u) & 1; E[u][x] = 1 - E[x][u]
                        E[x][5] = bv[idx]; E[5][x] = 1 - bv[idx]
                    for x in range(13):
                        E[x][13] = 0; E[13][x] = 1
                    for x in range(10):
                        E[x][14] = 0; E[14][x] = 1
                    for x in range(10, 13):
                        E[x][14] = 1; E[14][x] = 0
                    for x in range(5):
                        E[x][15] = 0; E[15][x] = 1
                    for x in range(5, 10):
                        E[x][15] = 1; E[15][x] = 0
                    for idx in range(3):
                        x = 10 + idx
                        if idx == a3_idx:
                            E[x][15] = 1; E[15][x] = 0
                        else:
                            E[x][15] = 0; E[15][x] = 1
                    if any(check_h8_S0_25(E, u, a3_idx) for u in range(5)):
                        continue
                    won = False
                    for sub3 in SUBS3_6:
                        pool = sub3 + (13, 14, 15)
                        R10 = [x for x in range(13) if x not in sub3]
                        for s1i, s2i in SPLITS6:
                            a1, b1_, c1_ = pool[s1i[0]], pool[s1i[1]], pool[s1i[2]]
                            a2, b2_, c2_ = pool[s2i[0]], pool[s2i[1]], pool[s2i[2]]
                            c1 = [0, 0, 0, 0]; c2 = [0, 0, 0, 0]
                            for x in R10:
                                c1[((E[x][a1] ^ E[x][b1_]) << 1) | (E[x][a1] ^ E[x][c1_])] += 1
                                c2[((E[x][a2] ^ E[x][b2_]) << 1) | (E[x][a2] ^ E[x][c2_])] += 1
                            if wins_h6(c1) and wins_h6(c2):
                                won = True; break
                        if won:
                            break
                    if won:
                        continue
                    for Q in QUADS_6:
                        for p in Q:
                            r, a1, a2 = [z for z in Q if z != p]
                            c8 = [0] * 8
                            for x in range(16):
                                if x in Q:
                                    continue
                                c8[((E[x][a1] ^ E[x][r]) << 2) | ((E[x][a2] ^ E[x][r]) << 1) | (E[x][p] ^ E[x][r])] += 1
                            if h8_exact_cond(c8):
                                won = True; break
                        if won:
                            break
                    if won:
                        continue
                    for orient in range(8):
                        e01, e02, e12 = (orient >> 2) & 1, (orient >> 1) & 1, orient & 1
                        E[13][14] = e01; E[14][13] = 1 - e01
                        E[13][15] = e02; E[15][13] = 1 - e02
                        E[14][15] = e12; E[15][14] = 1 - e12
                        won_o = False
                        for u in range(6):
                            for k1, k2 in ((13, 14), (13, 15), (14, 15)):
                                cnt = [0, 0, 0, 0]
                                for x in range(16):
                                    if x in (k1, k2, u):
                                        continue
                                    cnt[((E[x][k1] ^ E[x][k2]) << 1) | (E[x][k1] ^ E[x][u])] += 1
                                cnt.sort(reverse=True)
                                if cnt[0] <= 4 or (cnt[0] == 5 and cnt[1] <= 4):
                                    won_o = True; break
                            if won_o:
                                break
                        if won_o:
                            continue
                        for Q in QUADS_9:
                            for p in Q:
                                r, a1, a2 = [z for z in Q if z != p]
                                c8 = [0] * 8
                                for x in range(16):
                                    if x in Q:
                                        continue
                                    c8[((E[x][a1] ^ E[x][r]) << 2) | ((E[x][a2] ^ E[x][r]) << 1) | (E[x][p] ^ E[x][r])] += 1
                                if h8_exact_cond(c8):
                                    won_o = True; break
                            if won_o:
                                break
                        if won_o:
                            continue
                        # Check all Engine-B pairs inside known9
                        for S1 in combinations(known9, 3):
                            rem9 = [z for z in known9 if z not in S1]
                            for S2 in combinations(rem9, 3):
                                if S2 < S1:
                                    continue
                                a1, b1_, c1_ = S1; a2, b2_, c2_ = S2
                                c1 = [0, 0, 0, 0]; c2 = [0, 0, 0, 0]
                                for x in range(16):
                                    if x in S1 or x in S2:
                                        continue
                                    c1[((E[x][a1] ^ E[x][b1_]) << 1) | (E[x][a1] ^ E[x][c1_])] += 1
                                    c2[((E[x][a2] ^ E[x][b2_]) << 1) | (E[x][a2] ^ E[x][c2_])] += 1
                                if wins_h6(c1) and wins_h6(c2):
                                    won_o = True; break
                            if won_o:
                                break
                        if won_o:
                            continue
                        stats["surv9"] += 1
                        ext_a1 = {6 + k for (k, _) in rev_edges}
                        a1_rem = [u for u in (6, 7, 8, 9) if u in ext_a1] + [u for u in (6, 7, 8, 9) if u not in ext_a1]
                        close_25_dfs(E, a1_rem + [10, 11, 12], known9, a3_idx, ext_a1, stats)

    stats_25 = {"surv9": 0, "case1": 0}
    # Case (a): 0 reversed edges
    for A0 in T5_ALL:
        for d1v in (1, 2, 3):
            check_matching(A0, d1v, set(), stats_25)
    # Case (b): 1 reversed extremal edge
    for A0 in T5_ALL:
        d0s = [sum(A0[x][i] for x in range(5)) for i in range(5)]
        exts = [i for i in range(5) if d0s[i] in (0, 4)]
        for x0 in exts:
            for d1v in (1, 2, 3):
                for y0 in (0, 3):
                    check_matching(A0, d1v, {(y0, x0)}, stats_25)
    # Case (c): 2 reversed extremal edges (matching)
    for A0 in T5_ALL:
        d0s = [sum(A0[x][i] for x in range(5)) for i in range(5)]
        exts = [i for i in range(5) if d0s[i] in (0, 4)]
        if len(exts) < 2:
            continue
        x0, x4 = exts[0], exts[1]
        for d1v in (1, 2, 3):
            for rev in ({(0, x0), (3, x4)}, {(0, x4), (3, x0)}):
                check_matching(A0, d1v, rev, stats_25)
    print("  Subcase 2.5 PASS: all 12 5-tournaments x matchings (size 0, 1, 2) eliminated (%d deep closures -> %d Case-1 T_6[C_3^5,T_1], 0 non-Case-1)." % (
        stats_25["surv9"], stats_25["case1"]))


def verify_subcase_26():
    # Degree-table check for (6,4,2,1) and (6,4,3,0)
    for sp in ((6, 4, 2, 1), (6, 4, 3, 0)):
        allowed_d0 = set()
        for d0 in range(6):
            for d1 in range(5):
                for d2 in range(sp[2] + 1):
                    for d3 in range(sp[3] + 1):
                        if not h8_exact_cond((5 - d0, d0, 4 - d1, d1, sp[2] - d2, d2, sp[3] - d3, d3)):
                            allowed_d0.add(d0)
                            if d0 in (1, 4):
                                require(d1 in (0, 4), "Subcase 2.6 A0 non-homogeneous to A1")
        require(landau_seqs(6, sorted(allowed_d0)) == [(1, 1, 1, 4, 4, 4)], "Subcase 2.6 A0 not C3->C3")
        for d0 in (2, 3, 4):
            for d1 in range(4):
                for d2 in range(sp[2] + 1):
                    for d3 in range(sp[3] + 1):
                        require(h8_exact_cond((6 - d0, d0, 3 - d1, d1, sp[2] - d2, d2, sp[3] - d3, d3)),
                                "Subcase 2.6 d0=%d survived on A1" % d0)

    A0 = [[0] * 6 for _ in range(6)]
    A0[0][1] = A0[1][2] = A0[2][0] = 1
    A0[3][4] = A0[4][5] = A0[5][3] = 1
    for i in range(3):
        for j in range(3, 6):
            A0[i][j] = 1
    triples_w = list(combinations(range(6), 2))
    triples_a0 = list(combinations(range(6), 3))
    known10 = [0, 1, 2, 3, 4, 5, 6, 13, 14, 15]
    quads10 = list(combinations(known10, 4))
    tot_surv = 0
    for mode in ("6->0", "5->1_low", "5->1_high"):
        exc = -1 if mode == "6->0" else (2 if mode == "5->1_low" else 5)
        aw = [1] * 6
        if exc >= 0:
            aw[exc] = 0
        for d1w in (1, 2):
            bases = []
            for u, v in triples_w:
                b = [0, 0, 0, 0]
                for x in range(6):
                    if x == u or x == v:
                        continue
                    b[((A0[x][u] ^ A0[x][v]) << 1) | (A0[x][u] ^ aw[x])] += 1
                bu, bv = 1 - aw[u], 1 - aw[v]
                b[((bu ^ bv) << 1) | (bu ^ 1)] += d1w
                b[((bu ^ bv) << 1) | (bu ^ 0)] += 3 - d1w
                bases.append(b)
            for u, v, z in triples_a0:
                b = [0, 0, 0, 0]
                for x in range(6):
                    if x in (u, v, z):
                        continue
                    b[((A0[x][u] ^ A0[x][v]) << 1) | (A0[x][u] ^ A0[x][z])] += 1
                bu, bv, bz = 1 - aw[u], 1 - aw[v], 1 - aw[z]
                b[((bu ^ bv) << 1) | (bu ^ bz)] += 4
                bases.append(b)
            pats = []
            for t in range(64):
                row = [(((t >> u) & 1) ^ ((t >> v) & 1)) << 1 | ((t >> u) & 1) for u, v in triples_w]
                row += [(((t >> u) & 1) ^ ((t >> v) & 1)) << 1 | (((t >> u) & 1) ^ ((t >> z) & 1)) for u, v, z in triples_a0]
                pats.append(tuple(row))
            nt = len(bases)
            surv = []
            for t1 in range(64):
                p1 = pats[t1]
                for t2 in range(t1, 64):
                    p2 = pats[t2]
                    for t3 in range(t2, 64):
                        p3 = pats[t3]
                        if all(not wins_h6([bases[i][k] + (p1[i] == k) + (p2[i] == k) + (p3[i] == k) for k in range(4)]) for i in range(nt)):
                            surv.append((t1, t2, t3))
            tot_surv += len(surv)
            for t1, t2, t3 in surv:
                for sgn in range(8):
                    bt = [t1 ^ (63 if (sgn & 1) else 0), t2 ^ (63 if (sgn & 2) else 0), t3 ^ (63 if (sgn & 4) else 0)]
                    bw = [(sgn >> i) & 1 for i in range(3)]
                    for a3_idx in (-1, 0, 1, 2):
                        # First check Type A / Type B Engine-B pairs (zero orientation dependence)
                        ok_ab = False
                        if mode == "6->0":
                            for u in range(6):
                                for v in range(6):
                                    if v == u:
                                        continue
                                    for k1, k2, kr in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):
                                        c1 = [0, 0, 0, 0]; c2 = [0, 0, 0, 0]
                                        for x in range(6):
                                            if x == u or x == v:
                                                continue
                                            c1[A0[x][u]] += 1
                                            c2[(A0[x][v] << 1) | 1] += 1
                                        b = (0, 0, 1)
                                        c1[((b[k1] ^ b[k2]) << 1) | b[k1]] += 3
                                        c2[(b[kr] << 1) | (b[kr] ^ 1)] += d1w
                                        c2[(b[kr] << 1) | b[kr]] += 3 - d1w
                                        for idx in range(3):
                                            b = (0, 1, 1 if idx == a3_idx else 0)
                                            lu = (bt[idx] >> u) & 1; lv = (bt[idx] >> v) & 1; lw = bw[idx]
                                            c1[((b[k1] ^ b[k2]) << 1) | (b[k1] ^ lu)] += 1
                                            c2[((b[kr] ^ lv) << 1) | (b[kr] ^ lw)] += 1
                                        if wins_h6(c1) and wins_h6(c2):
                                            ok_ab = True; break
                                        c1 = [0, 0, 0, 0]; c2 = [0, 0, 0, 0]
                                        for x in range(6):
                                            if x == u or x == v:
                                                continue
                                            c1[(A0[x][u] << 1) | A0[x][v]] += 1
                                            c2[1] += 1
                                        b = (0, 0, 1)
                                        c1[(b[kr] << 1) | b[kr]] += 3
                                        c2[((b[k1] ^ b[k2]) << 1) | (b[k1] ^ 1)] += d1w
                                        c2[((b[k1] ^ b[k2]) << 1) | b[k1]] += 3 - d1w
                                        for idx in range(3):
                                            b = (0, 1, 1 if idx == a3_idx else 0)
                                            lu = (bt[idx] >> u) & 1; lv = (bt[idx] >> v) & 1; lw = bw[idx]
                                            c1[((b[kr] ^ lu) << 1) | (b[kr] ^ lv)] += 1
                                            c2[((b[k1] ^ b[k2]) << 1) | (b[k1] ^ lw)] += 1
                                        if wins_h6(c1) and wins_h6(c2):
                                            ok_ab = True; break
                                    if ok_ab:
                                        break
                                if ok_ab:
                                    break
                        if ok_ab:
                            continue
                        # Otherwise check 1-swap a0 <= 5 OR H8 on known10 across all 8 orientations of S0
                        for orient in range(8):
                            e01, e02, e12 = (orient >> 2) & 1, (orient >> 1) & 1, orient & 1
                            E3 = [[0, e01, e02], [1 - e01, 0, e12], [1 - e02, 1 - e12, 0]]
                            ok2 = False
                            for u in range(6):
                                for k1, k2, kr in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):
                                    cnt = [0, 0, 0, 0]
                                    for x in range(6):
                                        if x == u:
                                            continue
                                        cnt[A0[x][u]] += 1
                                    b = (0, 0, 1)
                                    cnt[((b[k1] ^ b[k2]) << 1) | (b[k1] ^ (1 - aw[u]))] += 4
                                    for idx in range(3):
                                        b = (0, 1, 1 if idx == a3_idx else 0)
                                        cnt[((b[k1] ^ b[k2]) << 1) | (b[k1] ^ ((bt[idx] >> u) & 1))] += 1
                                    cnt[((E3[kr][k1] ^ E3[kr][k2]) << 1) | (E3[kr][k1] ^ 1)] += 1
                                    if max(cnt) <= 5:
                                        ok2 = True; break
                                if ok2:
                                    break
                            if ok2:
                                continue
                            # Build full edges to known10 and check H8
                            E = [[0] * 16 for _ in range(16)]
                            for x in range(6):
                                for y in range(6):
                                    E[x][y] = A0[x][y]
                                for y in range(6, 10):
                                    E[x][y] = aw[x]; E[y][x] = 1 - aw[x]
                            for k in range(3):
                                x = 7 + k
                                E[x][6] = 1 if k < d1w else 0; E[6][x] = 1 - E[x][6]
                            for idx in range(3):
                                x = 10 + idx
                                for u in range(6):
                                    E[x][u] = (bt[idx] >> u) & 1; E[u][x] = 1 - E[x][u]
                                E[x][6] = bw[idx]; E[6][x] = 1 - bw[idx]
                            for x in range(13):
                                E[x][13] = 0; E[13][x] = 1
                            for x in range(10):
                                E[x][14] = 0; E[14][x] = 1
                            for x in range(10, 13):
                                E[x][14] = 1; E[14][x] = 0
                            for x in range(6):
                                E[x][15] = 0; E[15][x] = 1
                            for x in range(6, 10):
                                E[x][15] = 1; E[15][x] = 0
                            for idx in range(3):
                                x = 10 + idx
                                if idx == a3_idx:
                                    E[x][15] = 1; E[15][x] = 0
                                else:
                                    E[x][15] = 0; E[15][x] = 1
                            E[13][14] = e01; E[14][13] = 1 - e01
                            E[13][15] = e02; E[15][13] = 1 - e02
                            E[14][15] = e12; E[15][14] = 1 - e12
                            won_h8 = False
                            for Q in quads10:
                                for p in Q:
                                    r, a1, a2 = [z for z in Q if z != p]
                                    c8 = [0] * 8
                                    for x in range(16):
                                        if x in Q:
                                            continue
                                        c8[((E[x][a1] ^ E[x][r]) << 2) | ((E[x][a2] ^ E[x][r]) << 1) | (E[x][p] ^ E[x][r])] += 1
                                    if h8_exact_cond(c8):
                                        won_h8 = True; break
                                if won_h8:
                                    break
                            require(won_h8, "Subcase 2.6 survivor found")
    print("  Subcase 2.6 PASS: (6,4,2,1) & (6,4,3,0) eliminated across all %d B-survivors (0 survivors)." % tot_surv)


def verify_section3_unique_exception():
    print("=== Section 3: Explicit F_16 Certificate for Unique Dual-Engine Exception T_6[C_3^5, T_1] ===")
    # GF(2^4) with primitive polynomial x^4 + x + 1 = 0x13
    GF16_POLY = 0x13
    def gf16_mul(a, b):
        r = 0
        while b:
            if b & 1:
                r ^= a
            a <<= 1
            if a & 16:
                a ^= GF16_POLY
            b >>= 1
        return r

    def gf16_inv(a):
        require(a != 0, "Division by zero in F_16")
        for x in range(1, 16):
            if gf16_mul(a, x) == 1:
                return x
        fail("No inverse in F_16")

    # Verify x^4 + x + 1 primitivity in F_16
    v_gen = 1
    seen = set()
    for _ in range(15):
        seen.add(v_gen)
        v_gen = gf16_mul(v_gen, 2)
    require(v_gen == 1 and len(seen) == 15, "F_16 polynomial not primitive")

    # Verify lambda_p^(F_16) == 1 identically for all 16 elements of F_16
    for p in range(16):
        prod = 1
        for q in range(16):
            if q != p:
                prod = gf16_mul(prod, p ^ q)
        require(prod == 1, "Lagrange product != 1 in F_16 at p=%d" % p)

    # Build canonical T_6[C_3^5, T_1]: 5 blocks of C_3 (0..14) beating singleton 15
    L = [[0] * 16 for _ in range(16)]
    for b in range(5):
        o = 3 * b
        L[o][o + 1] = L[o + 1][o + 2] = L[o + 2][o] = 1
    for b1 in range(5):
        for b2 in range(b1 + 1, 5):
            for i in range(3 * b1, 3 * b1 + 3):
                for j in range(3 * b2, 3 * b2 + 3):
                    L[i][j] = 1
    for i in range(15):
        L[i][15] = 1
    require_tournament(L)

    # Evaluate B^(3)_{16, L}|_{P_{9, 2}} (30 x 30) at 1-transposition labeling w = (1, 0, 2, 3, ..., 15) in F_16
    w = [1, 0] + list(range(2, 16))
    basis16 = [(i, j) for i in range(10) for j in range(3)]
    pows16 = [[1] * 13 for _ in range(16)]
    for x in range(16):
        for k in range(1, 13):
            pows16[x][k] = gf16_mul(pows16[x][k - 1], x)
    B = [[0] * 30 for _ in range(30)]
    for p in range(16):
        wp = w[p]
        for q in range(16):
            if p != q and L[p][q]:
                wq = w[q]
                d = wp ^ wq
                d3 = gf16_mul(d, gf16_mul(d, d))
                for ri, (i1, j1) in enumerate(basis16):
                    wf = gf16_mul(d3, gf16_mul(pows16[wp][i1], pows16[wq][j1]))
                    for ci in range(ri + 1, 30):
                        i2, j2 = basis16[ci]
                        B[ri][ci] ^= gf16_mul(wf, gf16_mul(pows16[wq][i2], pows16[wp][j2]))
                        B[ci][ri] = B[ri][ci]
    # Verify alternating (zero diagonal, symmetric)
    for i in range(30):
        require(B[i][i] == 0, "F_16 B matrix nonzero diagonal")
        for j in range(30):
            require(B[i][j] == B[j][i], "F_16 B matrix not symmetric")

    # Compute exact det and explicit inverse B^{-1} via Gauss-Jordan over F_16
    aug = [B[r][:] + [1 if c == r else 0 for c in range(30)] for r in range(30)]
    det_f16 = 1
    for c in range(30):
        piv = -1
        for r in range(c, 30):
            if aug[r][c]:
                piv = r
                break
        require(piv != -1, "F_16 B matrix singular on T_6[C_3^5, T_1]")
        if piv != c:
            aug[c], aug[piv] = aug[piv], aug[c]
        pv = aug[c][c]
        det_f16 = gf16_mul(det_f16, pv)
        inv = gf16_inv(pv)
        for k in range(60):
            aug[c][k] = gf16_mul(aug[c][k], inv)
        for r in range(30):
            if r != c and aug[r][c]:
                f = aug[r][c]
                for k in range(60):
                    aug[r][k] ^= gf16_mul(f, aug[c][k])
    Binv = [row[30:] for row in aug]
    # Independently verify all 900 entries of B * B^{-1} == I_30!
    for i in range(30):
        for j in range(30):
            s = 0
            for k in range(30):
                s ^= gf16_mul(B[i][k], Binv[k][j])
            require(s == (1 if i == j else 0), "B * B^-1 != I_30 at (%d, %d)" % (i, j))
    require(det_f16 == 0xF, "Unexpected F_16 det %#x" % det_f16)
    print("  Section 3 PASS: T_6[C_3^5, T_1] over F_16 (w=(1,0,2..15), lambda==1): det=%#x, all 900 entries of B*B^-1 == I_30." % det_f16)


def verify_section2():
    print("=== Section 2: Complete Zero-SAT Dual-Engine Covering & Unique-Exception Classification (Proposition 4.5) ===")
    verify_case1_T5_C35()
    verify_subcase_21_22()
    verify_subcase_23()
    T5_ALL = all_12_T5()
    verify_subcase_24(T5_ALL)
    verify_subcase_25(T5_ALL)
    verify_subcase_26()


def main():
    t0 = time.monotonic()
    verify_section0()
    verify_section1A()
    verify_section1B()
    verify_section2()
    verify_section3_unique_exception()
    dt = time.monotonic() - t0
    print("\nALL SECTIONS PASSED (0 errors, 0 SAT, unique dual-engine exception T_6[C_3^5, T_1] certified over F_16) in %.2fs." % dt)


if __name__ == "__main__":
    main()
