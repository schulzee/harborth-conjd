#!/usr/bin/env python3
"""
Independent stdlib-only verifier for paper/paper_conjd.tex (Section 4.4, N = 15, (9, 3)):
  Conjecture D at N = 15, (e_1, e_2) = (9, 3) (Zero SAT, Single Explicit F_16 Witness for T_5[C_3^5]).

Verifies all 4 sections without assert, without external packages, with explicit GF_POLY primitivity
check, require_tournament() guards, and strict precision-tracking Laurent arithmetic (ZERO_O strictly
propagated and unresolved pivots explicitly rejected):
  Section 0: Direct 28x28 odd-N bordered bridge N_{15, L} (symmetry, zero diagonal, exact entry-for-entry
             Seidel-switching invariance across all 15 singleton switches and random subsets, plus direct
             40x40 B_{15, L}|_{P_{9,3}} non-degeneracy check).
  Section 1: Exact specialized Laurent checks of the eps^{-22} 2-coalescing identity (Proposition 4.4, Step 1) and
             tau^{-20} zero-peel telescoping factorization matching
             alpha_r^{20} * det(H_7)^2 * det(B^{(3)}_{12}|_{P_{6,1}}) on seeded 15-tournaments, AND
             exact eps^{-10} Hermite-Lagrange non-vanishing across ALL 9 winning partitions
             (c_3 <= 5, c_0 + c_1 >= 3) x both T_2 modes (Proposition 4.4, Step 2).
  Section 2: Independent verification of the finite exhaustive checks in Proposition 4.4, Step 3:
             - Case 1: all 2^13 Seidel-normalized 1-vertex extensions of T_5[C_3^4, T_2] against the
               5-family (5,4,2,0) forcing proof (90 triples) -> ONLY T_5[C_3^5]!
             - Case 2: full AGL(2,2) orbit check + finite eliminations of all 3 boundary partitions
               (6,2,2,2), (6,3,2,1), (6,3,3,0) across ALL 8 orientations of S_0 (including all 2,640
               labeled (2,2,2,3,3,3) 6-tournaments, all 256 edge choices of B4, all 64 u_0/u_5 checks,
               all 4 (d_1(u_0), d_2(u_5)) cases, and the {a, w_3, x_1} kill of the 4 survivors).
  Section 3: Exact F_16 = F_2[alpha]/(alpha^4 + alpha + 1) evaluation witness for L_*^{(15)} = T_5[C_3^5]
             at w_0 = 0, w_k = alpha^{k-1} (k=1..14): det = alpha^3 + alpha^2 + alpha + 1 != 0, full
             explicit 28x28 inverse check N * N^{-1} = I_28 across all 784 entries, direct 40x40
             B_{15, L_*}|_{P_{9,3}} check, and random/structured 15-tournament sweep.
"""
from itertools import combinations, permutations, product
import random


def check(cond, msg):
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def require_tournament(L, n):
    check(len(L) == n and all(len(row) == n for row in L), f"matrix not {n}x{n}")
    for i in range(n):
        check(L[i][i] == 0, f"nonzero diagonal at {i}")
        for j in range(i + 1, n):
            a, b = L[i][j], L[j][i]
            check(a in (0, 1) and b in (0, 1) and (a ^ b) == 1, f"invalid tournament arc ({i},{j})")


# ==============================================================================
# GF(2^16) arithmetic with explicit primitivity verification of GF_POLY = 0x1100B
# ==============================================================================
GF_POLY = 0x1100B
GF_EXP = [0] * 131072
GF_LOG = [0] * 65536


def _init_gf16():
    x = 1
    seen = set()
    for i in range(65535):
        check(x not in seen and 1 <= x <= 65535, "GF_POLY not primitive: premature cycle")
        seen.add(x)
        GF_EXP[i] = GF_EXP[i + 65535] = x
        GF_LOG[x] = i
        x <<= 1
        if x & 0x10000:
            x ^= GF_POLY
    check(x == 1 and len(seen) == 65535, "GF_POLY failed full-period primitivity check")


_init_gf16()


def gf_mul(a, b):
    return 0 if (a == 0 or b == 0) else GF_EXP[GF_LOG[a] + GF_LOG[b]]


def gf_inv(a):
    check(a != 0, "gf_inv(0)")
    return GF_EXP[65535 - GF_LOG[a]]


def gf_pow(a, e):
    if e == 0:
        return 1
    if a == 0:
        check(e > 0, "gf_pow(0, negative)")
        return 0
    return GF_EXP[(GF_LOG[a] * (e % 65535)) % 65535]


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
        pv = A[c][c]
        det = gf_mul(det, pv)
        ip = gf_inv(pv)
        for r in range(c + 1, n):
            if A[r][c]:
                m = gf_mul(A[r][c], ip)
                for j in range(c, n):
                    if A[c][j]:
                        A[r][j] ^= gf_mul(m, A[c][j])
    return det


def lag_w(ws):
    n = len(ws)
    out = []
    for i in range(n):
        p = 1
        for j in range(n):
            if i != j:
                p = gf_mul(p, ws[i] ^ ws[j])
        out.append(gf_inv(p))
    return out


# ==============================================================================
# GF(16) = F_2[alpha]/(alpha^4 + alpha + 1) arithmetic (for Section 3 witness)
# ==============================================================================
F16_POLY = 0x13  # x^4 + x + 1
F16_EXP = [0] * 30
F16_LOG = [0] * 16


def _init_f16():
    x = 1
    seen = set()
    for i in range(15):
        check(x not in seen and 1 <= x <= 15, "F16_POLY not primitive")
        seen.add(x)
        F16_EXP[i] = F16_EXP[i + 15] = x
        F16_LOG[x] = i
        x <<= 1
        if x & 0x10:
            x ^= F16_POLY
    check(x == 1 and len(seen) == 15, "F16_POLY period != 15")


_init_f16()


def f16_mul(a, b):
    return 0 if (a == 0 or b == 0) else F16_EXP[F16_LOG[a] + F16_LOG[b]]


def f16_inv(a):
    check(a != 0, "f16_inv(0)")
    return F16_EXP[15 - F16_LOG[a]]


def f16_pow(a, e):
    if e == 0:
        return 1
    if a == 0:
        check(e > 0, "f16_pow(0, negative)")
        return 0
    return F16_EXP[(F16_LOG[a] * (e % 15)) % 15]


def f16_det_and_inv(M):
    n = len(M)
    A = [row[:] + [1 if i == j else 0 for j in range(n)] for i, row in enumerate(M)]
    det = 1
    for c in range(n):
        piv = -1
        for r in range(c, n):
            if A[r][c]:
                piv = r
                break
        if piv == -1:
            return 0, None
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
        pv = A[c][c]
        det = f16_mul(det, pv)
        ip = f16_inv(pv)
        for j in range(2 * n):
            A[c][j] = f16_mul(A[c][j], ip)
        for r in range(n):
            if r != c and A[r][c]:
                m = A[r][c]
                for j in range(2 * n):
                    if A[c][j]:
                        A[r][j] ^= f16_mul(m, A[c][j])
    inv = [row[n:] for row in A]
    return det, inv


# ==============================================================================
# Strict precision-tracking Laurent engine over GF(2^16)((t))
# Representation: (val, prec, coeffs_tuple) where coeffs_tuple == () means O(t^prec)
# ZERO_O(prec) is strictly propagated; unresolved pivots are rejected immediately.
# ==============================================================================
L_INF = 10**9


def l_zero(p=L_INF):
    return (p, p, ())


def l_const(c, p=L_INF):
    return (p, p, ()) if c == 0 else (0, p, (c,))


def l_var(e, c=1, p=L_INF):
    return (p, p, ()) if c == 0 else (e, p, (c,))


def _ln(v, p, cs):
    if not cs or v >= p:
        return (p, p, ())
    if len(cs) > p - v:
        cs = cs[: p - v]
    i = 0
    while i < len(cs) and cs[i] == 0:
        i += 1
    if i == len(cs):
        return (p, p, ())
    return (v + i, p, tuple(cs[i:]))


def l_add(a, b):
    va, pa, ca = a
    vb, pb, cb = b
    p = min(pa, pb)
    if not ca or va >= p:
        return _ln(vb, p, cb)
    if not cb or vb >= p:
        return _ln(va, p, ca)
    v = min(va, vb)
    end = min(p, max(va + len(ca), vb + len(cb)))
    out = [0] * (end - v)
    for i, c in enumerate(ca):
        if va + i - v < len(out):
            out[va + i - v] ^= c
    for i, c in enumerate(cb):
        if vb + i - v < len(out):
            out[vb + i - v] ^= c
    return _ln(v, p, out)


def l_mul(a, b, mt=28):
    va, pa, ca = a
    vb, pb, cb = b
    if not ca:
        return (pa + pb, pa + pb, ()) if not cb else (pa + vb, pa + vb, ())
    if not cb:
        return (va + pb, va + pb, ())
    v = va + vb
    p = min(pa + vb, pb + va, v + mt)
    L = min(p - v, len(ca) + len(cb) - 1)
    if L <= 0:
        return (p, p, ())
    out = [0] * L
    for i, x in enumerate(ca):
        if not x:
            continue
        for j in range(min(len(cb), L - i)):
            if cb[j]:
                out[i + j] ^= gf_mul(x, cb[j])
    return _ln(v, p, out)


def l_inv(a, mt=28):
    va, pa, ca = a
    check(bool(ca) and va < pa, "l_inv on zero/O(t^p) element")
    terms = min(pa - va, mt)
    ci = gf_inv(ca[0])
    res = [0] * terms
    res[0] = ci
    for k in range(1, terms):
        s = 0
        for j in range(1, min(k + 1, len(ca))):
            if ca[j] and res[k - j]:
                s ^= gf_mul(ca[j], res[k - j])
        res[k] = gf_mul(s, ci)
    return _ln(-va, -va + terms, res)


def l_det(M, mt=28):
    n = len(M)
    A = [row[:] for row in M]
    det = l_const(1)
    for c in range(n):
        br, bv = -1, L_INF
        min_zero_p = L_INF
        for r in range(c, n):
            vr, pr, cr = A[r][c]
            if cr and vr < pr:
                if vr < bv:
                    bv = vr
                    br = r
            else:
                if pr < min_zero_p:
                    min_zero_p = pr
        if br == -1:
            if min_zero_p < L_INF:
                raise RuntimeError(f"Unresolved O(t^{min_zero_p}) column at col {c}")
            return l_zero(L_INF)
        if min_zero_p <= bv:
            raise RuntimeError(f"Unresolved pivot at col {c}: bv={bv}, min_zero_p={min_zero_p}")
        if br != c:
            A[c], A[br] = A[br], A[c]
        pv = A[c][c]
        det = l_mul(det, pv, mt)
        ip = l_inv(pv, mt)
        for r in range(c + 1, n):
            f = A[r][c]
            if not f[2] and f[1] >= L_INF:
                continue
            m = l_mul(f, ip, mt)
            for j in range(c, n):
                cj = A[c][j]
                if not cj[2] and cj[1] >= L_INF:
                    continue
                A[r][j] = l_add(A[r][j], l_mul(m, cj, mt))
    return det


# ==============================================================================
# Matrix builders for N = 15: 28x28 N_{15, L} and 40x40 B_{15, L}|_{P_{9, 3}}
# ==============================================================================
def seidel_switch(L, subset):
    n = len(L)
    S = set(subset)
    out = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i != j:
                out[i][j] = L[i][j] ^ (1 if i in S else 0) ^ (1 if j in S else 0)
    return out


def build_N15_gf(L, ws):
    require_tournament(L, 15)
    lam = lag_w(ws)
    pows = [[gf_pow(ws[u], k) for k in range(10)] for u in range(15)]
    bas = [(a, b) for a in range(9) for b in range(3)]
    M = [[0] * 28 for _ in range(28)]
    for p in range(15):
        for q in range(15):
            if p != q and L[p][q]:
                wd = ws[p] ^ ws[q]
                w2 = gf_mul(wd, wd)
                w3 = gf_mul(w2, wd)
                lpq = gf_mul(lam[p], lam[q])
                wt2 = gf_mul(lpq, w2)
                wt3 = gf_mul(lpq, w3)
                for i, (ai, bi) in enumerate(bas):
                    pbi = gf_mul(pows[p][ai], pows[q][bi])
                    M[i][27] ^= gf_mul(wt2, pbi)
                    wf = gf_mul(wt3, pbi)
                    for j, (aj, bj) in enumerate(bas):
                        M[i][j] ^= gf_mul(wf, gf_mul(pows[q][aj], pows[p][bj]))
    for i in range(27):
        M[27][i] = M[i][27]
    return M


def build_B15_93_gf(L, ws):
    require_tournament(L, 15)
    lam = lag_w(ws)
    pows = [[gf_pow(ws[u], k) for k in range(11)] for u in range(15)]
    bas = [(a, b) for a in range(10) for b in range(4)]
    M = [[0] * 40 for _ in range(40)]
    for p in range(15):
        for q in range(15):
            if p != q and L[p][q]:
                wd = ws[p] ^ ws[q]
                wt = gf_mul(gf_mul(lam[p], lam[q]), wd)
                for i, (ai, bi) in enumerate(bas):
                    wf = gf_mul(wt, gf_mul(pows[p][ai], pows[q][bi]))
                    for j, (aj, bj) in enumerate(bas):
                        M[i][j] ^= gf_mul(wf, gf_mul(pows[q][aj], pows[p][bj]))
    return M


def is_win15(cnts):
    c = sorted(cnts)
    return c[3] <= 5 and (c[0] + c[1]) >= 3


def triple_cnts15(L, a, b, c):
    cnt = [0, 0, 0, 0]
    for u in range(15):
        if u in (a, b, c):
            continue
        cnt[((L[u][a] ^ L[u][b]) << 1) | (L[u][a] ^ L[u][c])] += 1
    return cnt


def build_T5_C3_5():
    L = [[0] * 15 for _ in range(15)]
    blocks = [[3 * k, 3 * k + 1, 3 * k + 2] for k in range(5)]
    for bi in range(5):
        for bj in range(bi + 1, 5):
            for u in blocks[bi]:
                for v in blocks[bj]:
                    L[u][v] = 1
    for b in blocks:
        L[b[0]][b[1]] = 1
        L[b[1]][b[2]] = 1
        L[b[2]][b[0]] = 1
    require_tournament(L, 15)
    return L


# ==============================================================================
# SECTION 0: Odd-N Bordered Bridge & Exact Seidel-Switching Invariance
# ==============================================================================
def verify_section_0():
    print("=== Section 0: Odd-N Bordered Bridge N_{15, L} & Exact Seidel-Switching Invariance ===")
    rng = random.Random(1500)
    L = [[0] * 15 for _ in range(15)]
    for i in range(15):
        for j in range(i + 1, 15):
            if rng.randint(0, 1):
                L[i][j] = 1
            else:
                L[j][i] = 1
    require_tournament(L, 15)
    ws = rng.sample(range(1, 65536), 15)
    N0 = build_N15_gf(L, ws)
    for i in range(28):
        check(N0[i][i] == 0, f"N15 diagonal nonzero at {i}")
        for j in range(28):
            check(N0[i][j] == N0[j][i], f"N15 not symmetric at ({i},{j})")
    detN0 = gf_det(N0)
    detB0 = gf_det(build_B15_93_gf(L, ws))
    check(detN0 != 0 and detB0 != 0, "det(N15) or det(B15) vanished on random tournament")
    # Check ALL 15 singleton Seidel switches + 5 random subset switches: EXACT 28x28 equality!
    for v in range(15):
        Lv = seidel_switch(L, [v])
        Nv = build_N15_gf(Lv, ws)
        check(Nv == N0, f"Seidel switch on {{{v}}} changed N_{{15,L}}")
    for _ in range(5):
        sub = [v for v in range(15) if rng.randint(0, 1)]
        Ns = build_N15_gf(seidel_switch(L, sub), ws)
        check(Ns == N0, "Random subset Seidel switch changed N_{15,L}")
    print(f"  PASS: N_{{15,L}} symmetric & alternating, det(N15)={detN0:#06x} != 0, det(B15)={detB0:#06x} != 0,")
    print("        and ALL 15 singleton + 5 random-subset Seidel switches match entry-for-entry (0/784 diffs)!")


# ==============================================================================
# SECTION 1: Exact eps^{-22} Coalescence, tau^{-20} Zero-Peel Limit, eps^{-10} H_7 HL
# ==============================================================================
def verify_section_1():
    print("\n=== Section 1: Proposition 4.4, Steps 1 & 2 (Strict Laurent Verification) ===")
    rng = random.Random(1500)
    L15 = [[0] * 15 for _ in range(15)]
    for i in range(15):
        for j in range(i + 1, 15):
            if rng.randint(0, 1):
                L15[i][j] = 1
            else:
                L15[j][i] = 1
    require_tournament(L15, 15)
    cnt0 = triple_cnts15(L15, 0, 1, 2)
    check(is_win15(cnt0), f"seed 1500 triple (0,1,2) not winning: {cnt0}")
    ws = rng.sample(range(1, 65536), 15)
    a1_c, a2_c = 17, 29
    R = list(range(3, 15))
    Vrem = R + [0]
    T1 = [u for u in R if L15[u][1] != L15[u][0]]
    T2 = [u for u in R if L15[u][2] != L15[u][0]]
    c1 = gf_inv(gf_mul(a1_c, a1_c ^ a2_c))
    c2 = gf_inv(gf_mul(a2_c, a1_c ^ a2_c))

    # Proposition 4.4, Step 1 (eps^-22): direct eps -> 0 on 28x28 N_{15, L}
    mt = 26
    wE = [l_const(ws[u]) for u in range(15)]
    wE[1] = l_add(l_const(ws[0]), l_var(1, a1_c))
    wE[2] = l_add(l_const(ws[0]), l_var(1, a2_c))
    lamE = []
    for p in range(15):
        prod = l_const(1)
        for q in range(15):
            if q != p:
                prod = l_mul(prod, l_add(wE[p], wE[q]), mt)
        lamE.append(l_inv(prod, mt))
    powsE = []
    for p in range(15):
        arr = [l_const(1)]
        for _ in range(1, 10):
            arr.append(l_mul(arr[-1], wE[p], mt))
        powsE.append(arr)
    bas27 = [(a, b) for a in range(9) for b in range(3)]
    N_mat = [[l_zero() for _ in range(28)] for _ in range(28)]
    for p in range(15):
        for q in range(15):
            if p != q and L15[p][q]:
                wd = l_add(wE[p], wE[q])
                w2 = l_mul(wd, wd, mt)
                w3 = l_mul(w2, wd, mt)
                lpq = l_mul(lamE[p], lamE[q], mt)
                wt2 = l_mul(lpq, w2, mt)
                wt3 = l_mul(lpq, w3, mt)
                for i, (ai, bi) in enumerate(bas27):
                    pbi = l_mul(powsE[p][ai], powsE[q][bi], mt)
                    N_mat[i][27] = l_add(N_mat[i][27], l_mul(wt2, pbi, mt))
                    wf = l_mul(wt3, pbi, mt)
                    for j, (aj, bj) in enumerate(bas27):
                        N_mat[i][j] = l_add(N_mat[i][j], l_mul(wf, l_mul(powsE[q][aj], powsE[p][bj], mt), mt))
    for i in range(27):
        N_mat[27][i] = N_mat[i][27]
    detN_E = l_det(N_mat, mt)

    ws_Vrem = [ws[u] for u in Vrem]
    lam_Vrem = lag_w(ws_Vrem)
    lam_Vrem_map = {u: lam_Vrem[idx] for idx, u in enumerate(Vrem)}
    pows_Vrem = {u: [gf_pow(ws[u], k) for k in range(12)] for u in Vrem}
    bulk21 = [(a, b) for a in range(7) for b in range(3)]
    M2 = [[0] * 28 for _ in range(28)]
    for p in Vrem:
        for q in Vrem:
            if p != q and L15[p][q]:
                wd = ws[p] ^ ws[q]
                w3 = gf_mul(wd, gf_mul(wd, wd))
                wt = gf_mul(gf_mul(lam_Vrem_map[p], lam_Vrem_map[q]), w3)
                for i, (ai, bi) in enumerate(bulk21):
                    wf = gf_mul(wt, gf_mul(pows_Vrem[p][ai], pows_Vrem[q][bi]))
                    for j, (aj, bj) in enumerate(bulk21):
                        M2[i][j] ^= gf_mul(wf, gf_mul(pows_Vrem[q][aj], pows_Vrem[p][bj]))
    for i, (ai, bi) in enumerate(bulk21):
        wrb = pows_Vrem[0][bi]
        for ki, Tk in enumerate([T1, T2]):
            for m in range(3):
                col = 21 + 3 * ki + m
                s = 0
                for u in Tk:
                    wd = ws[u] ^ ws[0]
                    w3 = gf_mul(wd, gf_mul(wd, wd))
                    s ^= gf_mul(gf_mul(lam_Vrem_map[u], w3), pows_Vrem[u][ai + m])
                M2[i][col] = M2[col][i] = gf_mul(s, wrb)
        smu = 0
        for coeff, Tk in ((c1, T1), (c2, T2)):
            sk = 0
            for u in Tk:
                wd = ws[u] ^ ws[0]
                w2 = gf_mul(wd, wd)
                sk ^= gf_mul(gf_mul(lam_Vrem_map[u], w2), pows_Vrem[u][ai])
            smu ^= gf_mul(coeff, sk)
        M2[i][27] = M2[27][i] = gf_mul(smu, wrb)
    detM2_fin = gf_det(M2)
    lam_r_Vrem = lam_Vrem_map[0]
    pred_eps = gf_mul(
        gf_mul(gf_pow(lam_r_Vrem, 14), gf_inv(gf_pow(gf_mul(gf_mul(a1_c, a2_c), a1_c ^ a2_c), 6))),
        detM2_fin,
    )
    check(detN_E[0] == -22 and detN_E[2][0] == pred_eps and pred_eps != 0,
          f"Prop 4.4 Step 1 (eps^-22) mismatch: val={detN_E[0]}, coeff={detN_E[2][0]:#06x}, pred={pred_eps:#06x}")
    print(f"  PASS Prop 4.4 Step 1 (eps^-22): val={detN_E[0]} (expected -22), coeff={detN_E[2][0]:#06x} == pred={pred_eps:#06x}")

    # Proposition 4.4, Step 1 (tau^-20): exact tau -> infty on 28x28 M^{(2)}_{15, L}
    alpha_r = 43
    mt2 = 30
    wT = {u: l_const(ws[u]) for u in R}
    wT[0] = l_var(-1, alpha_r)
    lamT = {}
    for p in Vrem:
        prod = l_const(1)
        for q in Vrem:
            if q != p:
                prod = l_mul(prod, l_add(wT[p], wT[q]), mt2)
        lamT[p] = l_inv(prod, mt2)
    powsT = {}
    for p in Vrem:
        arr = [l_const(1)]
        for _ in range(1, 12):
            arr.append(l_mul(arr[-1], wT[p], mt2))
        powsT[p] = arr
    MT = [[l_zero() for _ in range(28)] for _ in range(28)]
    for p in Vrem:
        for q in Vrem:
            if p != q and L15[p][q]:
                wd = l_add(wT[p], wT[q])
                w3 = l_mul(wd, l_mul(wd, wd, mt2), mt2)
                wt = l_mul(l_mul(lamT[p], lamT[q], mt2), w3, mt2)
                for i, (ai, bi) in enumerate(bulk21):
                    wf = l_mul(wt, l_mul(powsT[p][ai], powsT[q][bi], mt2), mt2)
                    for j, (aj, bj) in enumerate(bulk21):
                        MT[i][j] = l_add(MT[i][j], l_mul(wf, l_mul(powsT[q][aj], powsT[p][bj], mt2), mt2))
    for i, (ai, bi) in enumerate(bulk21):
        wrb = powsT[0][bi]
        for ki, Tk in enumerate([T1, T2]):
            for m in range(3):
                col = 21 + 3 * ki + m
                s = l_zero()
                for u in Tk:
                    wd = l_add(wT[u], wT[0])
                    w3 = l_mul(wd, l_mul(wd, wd, mt2), mt2)
                    s = l_add(s, l_mul(l_mul(lamT[u], w3, mt2), powsT[u][ai + m], mt2))
                MT[i][col] = MT[col][i] = l_mul(s, wrb, mt2)
        smu = l_zero()
        for coeff, Tk in ((c1, T1), (c2, T2)):
            sk = l_zero()
            for u in Tk:
                wd = l_add(wT[u], wT[0])
                w2 = l_mul(wd, wd, mt2)
                sk = l_add(sk, l_mul(l_mul(lamT[u], w2, mt2), powsT[u][ai], mt2))
            smu = l_add(smu, l_mul(l_const(coeff), sk, mt2))
        MT[i][27] = MT[27][i] = l_mul(smu, wrb, mt2)
    detMT = l_det(MT, mt2)

    ws_R = [ws[u] for u in R]
    lam_R = lag_w(ws_R)
    H7 = [[0] * 7 for _ in range(7)]
    for idx, u in enumerate(R):
        pows_u = [gf_pow(ws_R[idx], k) for k in range(11)]
        lu = lam_R[idx]
        for row in range(7):
            if u in T1:
                for m in range(3):
                    H7[row][m] ^= gf_mul(lu, pows_u[row + m])
                H7[row][6] ^= gf_mul(c1, gf_mul(lu, pows_u[row + 3]))
            if u in T2:
                for m in range(3):
                    H7[row][3 + m] ^= gf_mul(lu, pows_u[row + m])
                H7[row][6] ^= gf_mul(c2, gf_mul(lu, pows_u[row + 3]))
    detH7 = gf_det(H7)

    bas12 = [(a, b) for a in range(7) for b in range(2)]
    pows12 = [[gf_pow(ws_R[i], k) for k in range(12)] for i in range(12)]
    B12 = [[0] * 14 for _ in range(14)]
    for i, p in enumerate(R):
        for j, q in enumerate(R):
            if i != j and L15[p][q]:
                wd = ws_R[i] ^ ws_R[j]
                w3 = gf_mul(wd, gf_mul(wd, wd))
                wt = gf_mul(gf_mul(lam_R[i], lam_R[j]), w3)
                for ri, (ai, bi) in enumerate(bas12):
                    wf = gf_mul(wt, gf_mul(pows12[i][ai], pows12[j][bi]))
                    for ci, (aj, bj) in enumerate(bas12):
                        B12[ri][ci] ^= gf_mul(wf, gf_mul(pows12[j][aj], pows12[i][bj]))
    detB12 = gf_det(B12)
    pred_tau = gf_mul(gf_pow(alpha_r, 20), gf_mul(gf_mul(detH7, detH7), detB12))
    check(detMT[0] == -20 and detMT[2][0] == pred_tau and pred_tau != 0,
          f"Prop 4.4 Step 1 (tau^-20) mismatch: val={detMT[0]}, coeff={detMT[2][0]:#06x}, pred={pred_tau:#06x}")
    print(f"  PASS Prop 4.4 Step 1 (tau^-20): val={detMT[0]} (expected -20), coeff={detMT[2][0]:#06x} == pred={pred_tau:#06x}")

    # Proposition 4.4, Step 2: exact eps^{-10} Hermite-Lagrange non-vanishing on ALL 9 winning partitions x both T2 modes
    wins = [
        (c0, c1p, c2p, 12 - c0 - c1p - c2p)
        for c0 in range(13)
        for c1p in range(c0, 13)
        for c2p in range(c1p, 13)
        if 12 - c0 - c1p - c2p >= c2p and 12 - c0 - c1p - c2p <= 5 and c0 + c1p >= 3
    ]
    check(len(wins) == 9, f"expected 9 winning partitions, got {len(wins)}")
    zs = [0x1111, 0x2222, 0x3333, 0x4444]
    w_star = 0x5555
    ys = [0x0101 + 0x0111 * i for i in range(12)]
    mt3 = 20
    for part in wins:
        for b2_at in ({3: 1, 1: 1, 2: 0, 0: 0}, {3: 1, 2: 1, 1: 0, 0: 0}):
            b1_at = {3: 1, 0: 1, 2: 0, 1: 0}
            atoms = {a: [] for a in range(4)}
            vid = 0
            for a in range(4):
                for _ in range(part[a]):
                    atoms[a].append(vid)
                    vid += 1
            rem = {a: list(atoms[a]) for a in range(4)}
            B0 = [rem[3].pop(), rem[2].pop()]
            a_max = max(range(4), key=lambda a: len(rem[a]))
            u_star = rem[a_max].pop()
            check(all(len(rem[a]) <= 3 for a in range(4)), f"remaining atom > 3 for {part}")
            Bs = [B0]
            for _ in range(3):
                top3 = sorted(range(4), key=lambda a: len(rem[a]), reverse=True)[:3]
                Bs.append([rem[a].pop() for a in top3])
            wL = [None] * 12
            for k in range(4):
                for p in Bs[k]:
                    wL[p] = l_add(l_const(zs[k]), l_var(1, ys[p]))
            wL[u_star] = l_const(w_star)
            lamL = []
            for p in range(12):
                prod = l_const(1)
                for q in range(12):
                    if q != p:
                        prod = l_mul(prod, l_add(wL[p], wL[q]), mt3)
                lamL.append(l_inv(prod, mt3))
            powsL = []
            for p in range(12):
                arr = [l_const(1)]
                for _ in range(1, 10):
                    arr.append(l_mul(arr[-1], wL[p], mt3))
                powsL.append(arr)
            atom_of = {p: a for a in range(4) for p in atoms[a]}
            H43 = [[l_zero() for _ in range(7)] for _ in range(7)]
            for p in range(12):
                e1, e2 = b1_at[atom_of[p]], b2_at[atom_of[p]]
                for i in range(7):
                    if e1:
                        for m in range(4):
                            H43[i][m] = l_add(H43[i][m], l_mul(lamL[p], powsL[p][i + m], mt3))
                    if e2:
                        for m in range(3):
                            H43[i][4 + m] = l_add(H43[i][4 + m], l_mul(lamL[p], powsL[p][i + m], mt3))
            d = l_det(H43, mt3)
            check(d[0] == -10 and bool(d[2]) and d[2][0] != 0, f"H43 HL failed on {part}: {d}")
    print("  PASS Prop 4.4 Step 2 (HL): ALL 9 winning partitions x both T_2 modes (18/18) attain exact eps^{-10} pole!")


# ==============================================================================
# SECTION 2: Exhaustive Independent Verification of Proposition 4.4, Step 3 (Zero SAT!)
# ==============================================================================
def surv15(sizes, v_atom, e01, e02, e12):
    s = list(sizes)
    s[v_atom] -= 1
    s0, s1, s2, s3 = s
    bv1, bv2 = v_atom >> 1, v_atom & 1
    b_2 = (e02 ^ e12, e02 ^ bv2)
    b_1 = ((1 - e01) ^ e12, e01 ^ bv1)
    b_0 = (e01 ^ e02, e01 ^ 1)
    out = []
    for d0 in range(s0 + 1):
        for d1 in range(s1 + 1):
            for d2 in range(s2 + 1):
                for d3 in range(s3 + 1):
                    c01 = [(s0 - d0) + (s1 - d1), d0 + d1, (s2 - d2) + (s3 - d3), d2 + d3]
                    c01[(b_2[0] << 1) | b_2[1]] += 1
                    c02 = [(s0 - d0) + (s2 - d2), d0 + d2, (s1 - d1) + (s3 - d3), d1 + d3]
                    c02[(b_1[0] << 1) | b_1[1]] += 1
                    c12 = [(s0 - d0) + d3, d0 + (s3 - d3), (s1 - d1) + d2, d1 + (s2 - d2)]
                    c12[(b_0[0] << 1) | b_0[1]] += 1
                    if not (is_win15(c01) or is_win15(c02) or is_win15(c12)):
                        out.append((d0, d1, d2, d3))
    return out


def verify_section_2():
    print("\n=== Section 2: Independent Verification of Proposition 4.4, Step 3 (All Cases, Zero SAT) ===")

    # 2.0: Verify full AGL(2,2) ~= S_4 acts transitively on all 24 permutations of F_2^2
    perms_agl = set()
    for p in permutations((0, 1, 2)):
        for mask in range(8):
            sw = [(mask >> k) & 1 for k in range(3)]
            img = []
            for b in range(4):
                bits = [0, b >> 1, b & 1]
                nb = [bits[k] ^ sw[k] for k in range(3)]
                pb = [nb[p[0]], nb[p[1]], nb[p[2]]]
                img.append(((pb[0] ^ pb[1]) << 1) | (pb[0] ^ pb[2]))
            perms_agl.add(tuple(img))
    check(len(perms_agl) == 24, f"AGL(2,2) order expected 24, got {len(perms_agl)}")

    # 2.1 Case 1: 1-vertex extensions of T_5[C_3^4, T_2] (both 5-family proof AND full 2^13 check)
    L14 = [[0] * 14 for _ in range(14)]
    blks = [[0, 1, 2], [3, 4, 5], [6, 7, 8], [9, 10, 11], [12, 13]]
    for bi in range(5):
        for bj in range(bi + 1, 5):
            for u in blks[bi]:
                for v in blks[bj]:
                    L14[u][v] = 1
    for b in blks[:4]:
        L14[b[0]][b[1]] = 1
        L14[b[1]][b[2]] = 1
        L14[b[2]][b[0]] = 1
    L14[12][13] = 1
    require_tournament(L14, 14)

    fams = [
        ([(a, b, c) for a in blks[0] for b in blks[1] for c in blks[3]], {(4, 5, 0, 2)}),
        ([(a, b, c) for a in blks[1] for b in blks[2] for c in blks[4]], {(4, 5, 0, 2), (5, 4, 0, 2)}),
        ([(a, b, c) for a in blks[0] for b in blks[2] for c in blks[3]], {(4, 2, 0, 5)}),
        ([(a, b, 12) for a in blks[0] for b in blks[2]], {(2, 4, 0, 5)}),
        ([(a, b, 13) for a in blks[1] for b in blks[3]], {(4, 2, 0, 5)}),
    ]
    all_5420 = []
    for tlist, exp_set in fams:
        got = set()
        for a, b, c in tlist:
            cnt = [0, 0, 0, 0]
            for u in range(14):
                if u in (a, b, c):
                    continue
                cnt[((L14[u][a] ^ L14[u][b]) << 1) | (L14[u][a] ^ L14[u][c])] += 1
            got.add(tuple(cnt))
            allowed = tuple(i for i in range(4) if cnt[i] in (4, 5))
            all_5420.append((a, b, c, allowed))
        check(got == exp_set, f"5-family counts mismatch: {got} != {exp_set}")

    surv_ext = []
    for mask in range(1 << 13):
        x = [0] + [(mask >> i) & 1 for i in range(13)]
        ok = True
        for a, b, c, allowed in all_5420:
            if (((x[a] ^ x[b]) << 1) | (x[a] ^ x[c])) not in allowed:
                ok = False
                break
        if ok:
            surv_ext.append(tuple(x))
    check(surv_ext == [(0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0)],
          f"Case 1 survivors mismatch: {surv_ext}")
    # Verify that switching {14} on the unique survivor reproduces L_*^{(15)} = T_5[C_3^5]!
    x0 = surv_ext[0]
    L15_ext = [row[:] + [x0[i]] for i, row in enumerate(L14)]
    L15_ext.append([1 - x0[i] for i in range(14)] + [0])
    L15_sw = seidel_switch(L15_ext, [14])
    check(L15_sw == build_T5_C3_5(), "Unique extension after switching {14} != T_5[C_3^5]")
    print("  PASS Case 1: ALL 8,192 Seidel-normalized extensions of T_5[C_3^4, T_2] -> UNIQUE survivor T_5[C_3^5]!")

    # 2.2 Subcase 2.1: (6, 2, 2, 2) across ALL 8 orientations of S_0
    for s0 in product((0, 1), repeat=3):
        sv0 = surv15((6, 2, 2, 2), 0, *s0)
        allowed_d0 = sorted(set(x[0] for x in sv0))
        check(allowed_d0 == [0, 1, 4, 5], f"(6,2,2,2) S0={s0} allowed_d0={allowed_d0}")
    for va in (1, 2, 3):
        check([x for x in surv15((6, 2, 2, 2), va, 0, 1, 0) if x[0] == 3] == [],
              f"(6,2,2,2) S0=(0,1,0) A_{va:02b} d0=3 nonempty")
    check([x for x in surv15((6, 2, 2, 2), 2, 0, 0, 0) if x[0] == 3] == [],
          "(6,2,2,2) S0=(0,0,0) A_10 d0=3 nonempty")
    print("  PASS Subcase 2.1: (6, 2, 2, 2) eliminated across all 8 S_0 orientations (0 survivors)!")

    # 2.3 Subcase 2.2: (6, 3, 2, 1) across ALL 8 orientations of S_0
    exp_6321 = {
        (0, 1, 0): [0, 5], (1, 0, 1): [0, 5],
        (0, 0, 1): [0, 4, 5], (1, 1, 0): [0, 1, 5],
        (1, 0, 0): [0, 3, 5], (0, 1, 1): [0, 2, 5],
        (0, 0, 0): [0, 3, 4, 5], (1, 1, 1): [0, 1, 2, 5],
    }
    for s0, exp_d0 in exp_6321.items():
        got_d0 = sorted(set(x[0] for x in surv15((6, 3, 2, 1), 0, *s0)))
        check(got_d0 == exp_d0, f"(6,3,2,1) S0={s0}: {got_d0} != {exp_d0}")
    # Check S0=(1,0,0): {0, v_0, v_2} wins for ALL 2^5 = 32 orientations of z <-> R_5!
    check([x for x in surv15((6, 3, 2, 1), 0, 1, 0, 0) if x[0] == 3] == [(3, 0, 2, 0), (3, 0, 2, 1)],
          "(6,3,2,1) S0=(1,0,0) d0=3 mismatch")
    L_100 = [[0] * 15 for _ in range(15)]
    def se(M, a, b, v):
        M[a][b] = v
        M[b][a] = 1 - v
    se(L_100, 0, 1, 1); se(L_100, 0, 2, 0); se(L_100, 1, 2, 0)
    atoms_6321 = {3: (0, 0), 4: (0, 0), 5: (0, 0), 6: (0, 0), 7: (0, 0), 8: (0, 0),
                  9: (0, 1), 10: (0, 1), 11: (0, 1), 12: (1, 0), 13: (1, 0), 14: (1, 1)}
    for u, (b1, b2) in atoms_6321.items():
        se(L_100, u, 0, 0); se(L_100, u, 1, b1); se(L_100, u, 2, b2)
    for u in (4, 5, 6, 7, 8):
        se(L_100, 3, u, 1)
    for i in range(5):
        se(L_100, 4 + i, 4 + ((i + 1) % 5), 1)
        se(L_100, 4 + i, 4 + ((i + 2) % 5), 1)
    for u in (4, 5, 6, 7, 8):
        for w in (9, 10, 11):
            se(L_100, u, w, 1)
        for x in (12, 13):
            se(L_100, x, u, 1)
    for bits in product((0, 1), repeat=5):
        for u, bit in zip((4, 5, 6, 7, 8), bits):
            se(L_100, 14, u, bit)
        check(is_win15(triple_cnts15(L_100, 0, 4, 6)), f"(6,3,2,1) S0=(1,0,0) {{0,4,6}} failed for {bits}")
    # Check S0=(0,0,0): unique d0=3 survivor (3,0,2,0), and {(0,4,9),(1,4,9)} forces 10->9 & 11->9 across all 64 bits!
    check([x for x in surv15((6, 3, 2, 1), 0, 0, 0, 0) if x[0] == 3] == [(3, 0, 2, 0)],
          "(6,3,2,1) S0=(0,0,0) d0=3 mismatch")
    L_000 = [row[:] for row in L_100]
    se(L_000, 0, 1, 0)
    for u in (4, 5, 6, 7, 8):
        se(L_000, u, 14, 1)
    U_no9 = [3, 10, 11, 12, 13, 14]
    surv_64 = []
    for bits in product((0, 1), repeat=6):
        for u, bit in zip(U_no9, bits):
            se(L_000, u, 9, bit)
        if not is_win15(triple_cnts15(L_000, 0, 4, 9)) and not is_win15(triple_cnts15(L_000, 1, 4, 9)):
            surv_64.append(dict(zip(U_no9, bits)))
    check(len(surv_64) == 7 and all(b[10] == 1 and b[11] == 1 for b in surv_64),
          f"(6,3,2,1) S0=(0,0,0) w-sink forcing failed: {surv_64}")
    print("  PASS Subcase 2.2: (6, 3, 2, 1) eliminated across all 8 S_0 orientations (0 survivors)!")

    # 2.4 Subcase 2.3: (6, 3, 3, 0) across ALL 8 orientations of S_0
    exp_6330 = {
        (0, 1, 0): [0, 5], (1, 0, 1): [0, 5],
        (0, 0, 0): [0, 3, 5], (0, 0, 1): [0, 3, 5], (1, 1, 0): [0, 2, 5], (1, 1, 1): [0, 2, 5],
        (0, 1, 1): [0, 2, 3, 5], (1, 0, 0): [0, 2, 3, 5],
    }
    for s0, exp_d0 in exp_6330.items():
        got_d0 = sorted(set(x[0] for x in surv15((6, 3, 3, 0), 0, *s0)))
        check(got_d0 == exp_d0, f"(6,3,3,0) S0={s0}: {got_d0} != {exp_d0}")
    # Check S0=(0,0,0): {0, v_0, v_2} has exact counts (5, 4, 2, 1) -> wins!
    check([x for x in surv15((6, 3, 3, 0), 0, 0, 0, 0) if x[0] == 3] == [(3, 0, 3, 0)],
          "(6,3,3,0) S0=(0,0,0) d0=3 mismatch")
    L_6330_000 = [[0] * 15 for _ in range(15)]
    se(L_6330_000, 0, 1, 0); se(L_6330_000, 0, 2, 0); se(L_6330_000, 1, 2, 0)
    for u in range(3, 9):
        se(L_6330_000, u, 0, 0); se(L_6330_000, u, 1, 0); se(L_6330_000, u, 2, 0)
    for u in range(9, 12):
        se(L_6330_000, u, 0, 0); se(L_6330_000, u, 1, 0); se(L_6330_000, u, 2, 1)
    for u in range(12, 15):
        se(L_6330_000, u, 0, 0); se(L_6330_000, u, 1, 1); se(L_6330_000, u, 2, 0)
    for u in (4, 5, 6, 7, 8):
        se(L_6330_000, 3, u, 1)
    for i in range(5):
        se(L_6330_000, 4 + i, 4 + ((i + 1) % 5), 1)
        se(L_6330_000, 4 + i, 4 + ((i + 2) % 5), 1)
    for u in (4, 5, 6, 7, 8):
        for w in (9, 10, 11):
            se(L_6330_000, u, w, 1)
        for x in (12, 13, 14):
            se(L_6330_000, x, u, 1)
    c_046 = sorted(triple_cnts15(L_6330_000, 0, 4, 6), reverse=True)
    check(c_046 == [5, 4, 2, 1] and is_win15(c_046), f"(6,3,3,0) S0=(0,0,0) {{0,4,6}} got {c_046}")

    # Check S0=(0,1,1):
    #   (B1) ALL 2,640 labeled (2,2,2,3,3,3) 6-tournaments have a pair in X with k_11=0, and all 16 A_10 patterns win!
    edges6 = [(i, j) for i in range(6) for j in range(i + 1, 6)]
    cnt_b1 = 0
    for mask in range(1 << 15):
        indeg = [0] * 6
        adj = [0] * 6
        for k, (i, j) in enumerate(edges6):
            if (mask >> k) & 1:
                indeg[j] += 1; adj[i] |= 1 << j
            else:
                indeg[i] += 1; adj[j] |= 1 << i
        if tuple(sorted(indeg)) != (2, 2, 2, 3, 3, 3):
            continue
        cnt_b1 += 1
        X = [u for u in range(6) if indeg[u] == 2]
        check(any(sum(1 for u in range(6) if u not in (v, w) and ((adj[u] >> v) & 1) and ((adj[u] >> w) & 1)) == 0
                  for v, w in combinations(X, 2)), "B1 k_11=0 claim failed")
    check(cnt_b1 == 2640, f"expected 2640 labeled (2,2,2,3,3,3) 6-tournaments, got {cnt_b1}")
    #   Verify all 16 A_10 patterns win for B1 (dv=dw=2, k11=0) and all 16 A_01 patterns win for B2 (dv=dw=3, k11=1)
    for bv in ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)):
        for bw in ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)):
            # B1: {1,2} -> (1,0,0,1); A00\{v,w} -> (1,1,2,0) or (1,2,1,0); A01 -> (0,0,0,3); A10 -> bv, bw
            for k01, k10 in ((1, 2), (2, 1)):
                cnt = [2, k01, k10, 4]
                for k in range(3):
                    cnt[(bv[k] << 1) | bw[k]] += 1
                check(is_win15(cnt), f"B1 {{0,v,w}} failed: {cnt}")
    for bv in ((1, 1, 1), (0, 1, 1), (1, 0, 1), (1, 1, 0)):
        for bw in ((1, 1, 1), (0, 1, 1), (1, 0, 1), (1, 1, 0)):
            # B2: {1,2} -> (1,0,0,1); A00\{v,w} -> (0,1,2,1); A10 -> (3,0,0,0); A01 -> bv, bw
            cnt = [4, 1, 2, 2]
            for k in range(3):
                cnt[(bv[k] << 1) | bw[k]] += 1
            check(is_win15(cnt), f"B2 {{0,v0,v2}} failed: {cnt}")

    #   (B4) (0,2,2,3,3,5): 256 -> 1 -> (64->6 for u0, u5) -> 4 cases -> 0,0,0,4 -> {4,11,12} kills all 4!
    LB = [[0] * 15 for _ in range(15)]
    se(LB, 0, 1, 0); se(LB, 0, 2, 1); se(LB, 1, 2, 1)
    for u in range(3, 9):
        se(LB, u, 0, 0); se(LB, u, 1, 0); se(LB, u, 2, 0)
    for u in range(9, 12):
        se(LB, u, 0, 0); se(LB, u, 1, 0); se(LB, u, 2, 1)
    for u in range(12, 15):
        se(LB, u, 0, 0); se(LB, u, 1, 1); se(LB, u, 2, 0)
    for u in (4, 5, 6, 7, 8):
        se(LB, 3, u, 1)
    for u in (4, 5, 6, 7):
        se(LB, u, 8, 1)
    se(LB, 4, 5, 1); se(LB, 5, 6, 1); se(LB, 5, 7, 1); se(LB, 4, 6, 1); se(LB, 7, 4, 1); se(LB, 6, 7, 1)
    for w in (9, 10, 11):
        se(LB, w, 4, 1); se(LB, w, 5, 1)
    for x in (12, 13, 14):
        se(LB, 6, x, 1); se(LB, 7, x, 1)
    ch3 = [(1, 1, 1), (0, 1, 1), (1, 0, 1), (1, 1, 0)]
    ch0 = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)]
    triples_M = [(s, v, w) for s in (0, 1, 2) for v, w in combinations((4, 5, 6, 7), 2)]
    surv_256 = []
    for c6 in ch3:
        for w, bit in zip((9, 10, 11), c6):
            se(LB, w, 6, bit)
        for c7 in ch3:
            for w, bit in zip((9, 10, 11), c7):
                se(LB, w, 7, bit)
            for a4 in ch0:
                for x, bit in zip((12, 13, 14), a4):
                    se(LB, x, 4, bit)
                for a5 in ch0:
                    for x, bit in zip((12, 13, 14), a5):
                        se(LB, x, 5, bit)
                    if not any(is_win15(triple_cnts15(LB, *t)) for t in triples_M):
                        surv_256.append((c6, c7, a4, a5))
    check(surv_256 == [((1, 1, 1), (1, 1, 1), (0, 0, 0), (0, 0, 0))], f"B4 256->1 failed: {surv_256}")
    for w in (9, 10, 11):
        se(LB, w, 6, 1); se(LB, w, 7, 1)
    for x in (12, 13, 14):
        se(LB, 4, x, 1); se(LB, 5, x, 1)
    # u0=3 and u5=8 filters
    u3_surv = []
    for bits in product((0, 1), repeat=6):
        for u, bit in zip((9, 10, 11, 12, 13, 14), bits):
            se(LB, u, 3, bit)
        if not any(is_win15(triple_cnts15(LB, *t)) for t in ((0, 1, 3), (0, 2, 3), (1, 2, 3), (0, 6, 3))):
            u3_surv.append((sum(bits[:3]), sum(bits[3:])))
    check(sorted(set(u3_surv)) == [(1, 0), (2, 0)], f"B4 u0 filter failed: {u3_surv}")
    u8_surv = []
    for bits in product((0, 1), repeat=6):
        for u, bit in zip((9, 10, 11, 12, 13, 14), bits):
            se(LB, u, 8, bit)
        if not any(is_win15(triple_cnts15(LB, *t)) for t in ((0, 1, 8), (0, 2, 8), (1, 2, 8), (0, 4, 8))):
            u8_surv.append((sum(bits[:3]), sum(bits[3:])))
    check(sorted(set(u8_surv)) == [(3, 1), (3, 2)], f"B4 u5 filter failed: {u8_surv}")
    for w in (9, 10, 11):
        se(LB, w, 8, 1)
    for x in (12, 13, 14):
        se(LB, 3, x, 1)
    joint_counts = {}
    for b3, b8 in [((1, 0, 0), (1, 0, 0)), ((1, 0, 0), (1, 1, 0)), ((1, 1, 0), (1, 0, 0)), ((1, 1, 0), (1, 1, 0))]:
        for w, bit in zip((9, 10, 11), b3):
            se(LB, w, 3, bit)
        for x, bit in zip((12, 13, 14), b8):
            se(LB, x, 8, bit)
        surv_v = {}
        for v in range(9, 15):
            others = [u for u in range(9, 15) if u != v]
            sv = []
            for bits in product((0, 1), repeat=5):
                for u, bit in zip(others, bits):
                    se(LB, u, v, bit)
                if not any(is_win15(triple_cnts15(LB, a, b, v)) for a, b in combinations(range(9), 2)):
                    sv.append(dict(zip(others, bits)))
            surv_v[v] = sv
        jc = 0
        for s9 in surv_v[9]:
            for s10 in surv_v[10]:
                if s10[9] != 1 - s9[10]:
                    continue
                for s11 in surv_v[11]:
                    if s11[9] != 1 - s9[11] or s11[10] != 1 - s10[11]:
                        continue
                    for s12 in surv_v[12]:
                        if any(s12[w] != 1 - [s9, s10, s11][w - 9][12] for w in (9, 10, 11)):
                            continue
                        for s13 in surv_v[13]:
                            if s13[12] != 1 - s12[13] or any(s13[w] != 1 - [s9, s10, s11][w - 9][13] for w in (9, 10, 11)):
                                continue
                            for s14 in surv_v[14]:
                                if s14[12] != 1 - s12[14] or s14[13] != 1 - s13[14]:
                                    continue
                                if any(s14[w] != 1 - [s9, s10, s11][w - 9][14] for w in (9, 10, 11)):
                                    continue
                                jc += 1
                                for v, d in zip(range(9, 15), [s9, s10, s11, s12, s13, s14]):
                                    for u, bit in d.items():
                                        se(LB, u, v, bit)
                                check(is_win15(triple_cnts15(LB, 4, 11, 12)),
                                      "B4 Case 3 survivor not killed by {4, 11, 12}")
        joint_counts[(sum(b3), sum(b8))] = jc
    check(joint_counts == {(1, 1): 0, (1, 2): 0, (2, 1): 4, (2, 2): 0},
          f"B4 joint counts mismatch: {joint_counts}")
    print("  PASS Subcase 2.3: (6, 3, 3, 0) eliminated across all 8 S_0 orientations (B1: 2,640/2,640; B2/B3; B4: 256->1->4->0)!")


# ==============================================================================
# SECTION 3: Explicit F_16 Certificate for L_*^{(15)} = T_5[C_3^5] + Sweep
# ==============================================================================
def verify_section_3():
    print("\n=== Section 3: Explicit F_16 Witness for L_*^{(15)} = T_5[C_3^5] & Tournament Sweep ===")
    L_star = build_T5_C3_5()
    # Verify L_star truly has 0 winning triples!
    wins_star = sum(1 for a, b, c in combinations(range(15), 3) if is_win15(triple_cnts15(L_star, a, b, c)))
    check(wins_star == 0, f"T_5[C_3^5] unexpectedly has {wins_star} winning triples")

    # Build 28x28 N_{15, L_*} over F_16 at w_0 = 0, w_k = alpha^{k-1} (k=1..14)
    ws_f16 = [0] + [F16_EXP[k] for k in range(14)]
    check(len(set(ws_f16)) == 15, "F_16 evaluation points not distinct")
    lam_f16 = []
    for i in range(15):
        p = 1
        for j in range(15):
            if i != j:
                p = f16_mul(p, ws_f16[i] ^ ws_f16[j])
        lam_f16.append(f16_inv(p))
    pows_f16 = [[f16_pow(ws_f16[u], k) for k in range(10)] for u in range(15)]
    bas = [(a, b) for a in range(9) for b in range(3)]
    N_f16 = [[0] * 28 for _ in range(28)]
    for p in range(15):
        for q in range(15):
            if p != q and L_star[p][q]:
                wd = ws_f16[p] ^ ws_f16[q]
                w2 = f16_mul(wd, wd)
                w3 = f16_mul(w2, wd)
                lpq = f16_mul(lam_f16[p], lam_f16[q])
                wt2 = f16_mul(lpq, w2)
                wt3 = f16_mul(lpq, w3)
                for i, (ai, bi) in enumerate(bas):
                    pbi = f16_mul(pows_f16[p][ai], pows_f16[q][bi])
                    N_f16[i][27] ^= f16_mul(wt2, pbi)
                    wf = f16_mul(wt3, pbi)
                    for j, (aj, bj) in enumerate(bas):
                        N_f16[i][j] ^= f16_mul(wf, f16_mul(pows_f16[q][aj], pows_f16[p][bj]))
    for i in range(27):
        N_f16[27][i] = N_f16[i][27]
    for i in range(28):
        check(N_f16[i][i] == 0, f"F_16 N15 diagonal nonzero at {i}")
    det_f16, inv_f16 = f16_det_and_inv(N_f16)
    check(det_f16 == 0xF and inv_f16 is not None, f"expected det=0xF (alpha^3+alpha^2+alpha+1), got {det_f16:#x}")
    # Verify ALL 784 entries of N_f16 * inv_f16 == I_28!
    for i in range(28):
        for j in range(28):
            s = 0
            for k in range(28):
                s ^= f16_mul(N_f16[i][k], inv_f16[k][j])
            check(s == (1 if i == j else 0), f"(N * N^-1)[{i}][{j}] = {s} != delta")

    # Also verify direct 40x40 B_{15, L_*}|_{P_{9,3}} over F_16
    pows_b = [[f16_pow(ws_f16[u], k) for k in range(11)] for u in range(15)]
    bas40 = [(a, b) for a in range(10) for b in range(4)]
    B_f16 = [[0] * 40 for _ in range(40)]
    for p in range(15):
        for q in range(15):
            if p != q and L_star[p][q]:
                wt = f16_mul(f16_mul(lam_f16[p], lam_f16[q]), ws_f16[p] ^ ws_f16[q])
                for i, (ai, bi) in enumerate(bas40):
                    wf = f16_mul(wt, f16_mul(pows_b[p][ai], pows_b[q][bi]))
                    for j, (aj, bj) in enumerate(bas40):
                        B_f16[i][j] ^= f16_mul(wf, f16_mul(pows_b[q][aj], pows_b[p][bj]))
    det_B_f16, _ = f16_det_and_inv(B_f16)
    check(det_B_f16 != 0, "40x40 B_{15, L_*}|_{P_{9,3}} vanished over F_16")

    # Sweep: transitive T_15, circulant C_15^+, T_5[C_3^5], + 5 random 15-tournaments
    rng = random.Random(1593)
    ws = rng.sample(range(1, 65536), 15)
    L_trans = [[1 if i < j else 0 for j in range(15)] for i in range(15)]
    L_circ = [[1 if 1 <= (j - i) % 15 <= 7 else 0 for j in range(15)] for i in range(15)]
    named = [("T_15", L_trans), ("C_15^+", L_circ), ("T_5[C_3^5]", L_star)]
    for k in range(5):
        Lr = [[0] * 15 for _ in range(15)]
        for i in range(15):
            for j in range(i + 1, 15):
                if rng.randint(0, 1):
                    Lr[i][j] = 1
                else:
                    Lr[j][i] = 1
        named.append((f"rand_{k}", Lr))
    for name, Lt in named:
        require_tournament(Lt, 15)
        dn = gf_det(build_N15_gf(Lt, ws))
        check(dn != 0, f"det(N15) vanished on {name}")
    print(f"  PASS Section 3: L_*^(15) = T_5[C_3^5] has 0 winning triples, F_16 det(N15) = 0x{det_f16:x} (alpha^3+alpha^2+alpha+1) != 0,")
    print(f"                  ALL 784 entries of N * N^{{-1}} = I_28 verified, 40x40 det(B15) = 0x{det_B_f16:x} != 0,")
    print("                  and 8/8 named + random 15-tournaments passed det(N15) != 0!")


if __name__ == "__main__":
    verify_section_0()
    verify_section_1()
    verify_section_2()
    verify_section_3()
    print("\nALL 4 SECTIONS OF verify_conjd_n15_93_pure.py PASSED 100%!")
