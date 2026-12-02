#!/usr/bin/env python3
"""
Independent stdlib-only verifier for paper/paper_conjd.tex (Section 4.6, Proposition 4.6):
  Conjecture D at N = 17, (e_1, e_2) = (11, 3) (Zero SAT, Exact Classification of All 4
  H_9-Free Switching Classes on N = 17 + Explicit F_32 Certificates N * N^{-1} = I_34).

Pure stdlib Python; exact integer and finite-field mathematical arithmetic over F_{2^16}
and F_32 with strict precision-tracking Laurent series (time.monotonic() is used solely
for runtime logging; no assertions, no SAT solvers, no external packages).

Sections:
  Section 0: Direct 34x34 odd-N bordered bridge N_{17, L} (symmetry, zero diagonal,
             exact entry-for-entry Seidel-switching invariance across all 17 singleton
             switches and random subsets, exact entry-for-entry arc-reversal invariance
             N_{17, L^op} == N_{17, L}, plus direct 48x48 B_{17, L}|_{P_{11, 3}} check)
             and strict Laurent ZERO_O propagation / unresolved-pivot regression tests.
  Section 1: Exact specialized Laurent checks of the eps^{-22} 2-coalescing identity
             (Proposition 4.6, Step 1) and the two-scale t^{34} factorization matching
             a_r^8 / a_p^{50} * (det H_9)^2 * det(B^{(3)}_{13, L|_R}|_{P_{7, 1}}) on
             seeded 17-tournaments, PLUS exact Edmonds 4+4+3+2 verification across all
             22,072 h9_cond-passing 8-tuples and exact eps^{-16} Hermite-Lagrange
             specialization check (Proposition 4.6, Step 2).
  Section 2: Complete Zero-SAT classification of ALL H_9-free 17-tournaments (Proposition 4.6, Step 3):
             - Direct check of the 4-line odd-4-subset invariance on all 64 labeled
               4-tournaments and T_5[C_3^5] odd-4 counts (60, vertex deg 16, pair degs 12/2).
             - Exact verification of Landau's theorem on all 56 iso-6 and all 456 iso-7
               tournaments (Case A: 8 partitions eliminated with zero search).
             - Exact verification of all 5 Case-B partitions: (4,4,4,2), (4,4,3,3),
               (5,3,3,3), (5,4,3,2), (5,4,4,1) -> 0 survivors.
             - Exact verification of all 5 Case-C partitions: (6,5,3,0), (6,5,2,1),
               (5,5,4,0), (5,5,3,1), (5,5,2,2), completing every interior solution to
               full 17-vertex tournaments and certifying EVERY survivor by an EXPLICIT
               switching subset S and vertex permutation pi matching (L^S)^pi == L_*
               entry-for-entry against one of the 4 canonical blowups:
                 E1 = T_5[C_3^3, S_4, S_4],
                 E2 = T_6[C_3^4, S_4, T_1],
                 E3 = T_6[C_3^4, T_1, S_4] (~ E2^op),
                 E4 = T_6[C_3^5, T_2].
             - Verification that the 4 classes are closed under arc reversal L -> L^op
               and are pairwise switching-inequivalent.
  Section 3: Explicit F_32 = F_2[alpha]/(alpha^5 + alpha^2 + 1) evaluation certificates
             at ws = [0, 1, ..., 16] for ALL 4 canonical H_9-free blowups:
             det(N_17) = 0x01, 0x1f, 0x05, 0x16 (all nonzero!), full 34x34 inverse check
             N * N^{-1} = I_34 across all 1,156 entries for each, direct 48x48
             B_{17, L}|_{P_{11, 3}} non-degeneracy check, and random 17-tournament sweep.
"""
from itertools import combinations, permutations, product
import random
import time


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
# GF(2^16) arithmetic with primitivity check + bit-by-bit cross-check
# ==============================================================================
GF_POLY = 0x1100B
GF_EXP = [0] * 131072
GF_LOG = [0] * 65536


def _gf_mul_bit(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        if a & 0x10000:
            a ^= GF_POLY
        b >>= 1
    return r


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
    # Cross-check log/exp table against bit-by-bit multiplication on 500 seeded pairs
    rng = random.Random(17001)
    for _ in range(500):
        a = rng.randrange(65536)
        b = rng.randrange(65536)
        tab = 0 if (a == 0 or b == 0) else GF_EXP[GF_LOG[a] + GF_LOG[b]]
        check(tab == _gf_mul_bit(a, b), f"GF(2^16) table mismatch at ({a},{b})")


_init_gf16()


def gf_mul(a, b):
    return 0 if (a == 0 or b == 0) else GF_EXP[GF_LOG[a] + GF_LOG[b]]


def gf_inv(a):
    check(a != 0, "gf_inv(0)")
    return GF_EXP[65535 - GF_LOG[a]]


def gf_pow(a, e):
    if e == 0:
        check(a != 0, "gf_pow(0, 0) forbidden; use explicit 1")
        return 1
    if a == 0:
        check(e > 0, "gf_pow(0, negative)")
        return 0
    return GF_EXP[(GF_LOG[a] * (e % 65535)) % 65535]


def gf_pows(a, max_k):
    out = [1]
    for _ in range(max_k):
        out.append(gf_mul(out[-1], a))
    return out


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
# GF(32) = F_2[alpha]/(alpha^5 + alpha^2 + 1) arithmetic with primitivity check
# ==============================================================================
F32_POLY = 0x25  # x^5 + x^2 + 1
F32_EXP = [0] * 62
F32_LOG = [0] * 32


def _f32_mul_bit(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        if a & 0x20:
            a ^= F32_POLY
        b >>= 1
    return r


def _init_f32():
    x = 1
    seen = set()
    for i in range(31):
        check(x not in seen and 1 <= x <= 31, "F32_POLY not primitive")
        seen.add(x)
        F32_EXP[i] = F32_EXP[i + 31] = x
        F32_LOG[x] = i
        x <<= 1
        if x & 0x20:
            x ^= F32_POLY
    check(x == 1 and len(seen) == 31, "F32_POLY period != 31")
    for a in range(32):
        for b in range(32):
            tab = 0 if (a == 0 or b == 0) else F32_EXP[F32_LOG[a] + F32_LOG[b]]
            check(tab == _f32_mul_bit(a, b), f"F32 table mismatch at ({a},{b})")


_init_f32()


def f32_mul(a, b):
    return 0 if (a == 0 or b == 0) else F32_EXP[F32_LOG[a] + F32_LOG[b]]


def f32_inv(a):
    check(a != 0, "f32_inv(0)")
    return F32_EXP[31 - F32_LOG[a]]


def f32_pows(a, max_k):
    out = [1]
    for _ in range(max_k):
        out.append(f32_mul(out[-1], a))
    return out


def f32_lag_w(ws):
    n = len(ws)
    out = []
    for i in range(n):
        p = 1
        for j in range(n):
            if i != j:
                p = f32_mul(p, ws[i] ^ ws[j])
        out.append(f32_inv(p))
    return out


def f32_det_and_inv(M):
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
        det = f32_mul(det, pv)
        ip = f32_inv(pv)
        for j in range(2 * n):
            A[c][j] = f32_mul(A[c][j], ip)
        for r in range(n):
            if r != c and A[r][c]:
                m = A[r][c]
                for j in range(2 * n):
                    if A[c][j]:
                        A[r][j] ^= f32_mul(m, A[c][j])
    inv = [row[n:] for row in A]
    return det, inv


# ==============================================================================
# Strict precision-tracking Laurent engine over GF(2^16)((t))
# Representation: (val, prec, coeffs_tuple), coeffs_tuple == () means ZERO_O(prec)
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


def l_mul(a, b, mt=45):
    va, pa, ca = a
    vb, pb, cb = b
    if not ca:
        return (pa + pb, pa + pb, ()) if not cb else (pa + vb, pa + vb, ())
    if not cb:
        return (va + pb, va + pb, ())
    v = va + vb
    p = min(pa + vb, va + pb, v + mt)
    if v >= p:
        return (p, p, ())
    n = min(p - v, len(ca) + len(cb) - 1)
    out = [0] * n
    for i, x in enumerate(ca):
        if not x:
            continue
        for j, y in enumerate(cb):
            if i + j >= n:
                break
            if y:
                out[i + j] ^= gf_mul(x, y)
    return _ln(v, p, out)


def l_inv(a, mt=45):
    va, pa, ca = a
    check(bool(ca), "l_inv on ZERO_O")
    k = min(mt, pa - va)
    check(k > 0, "l_inv zero precision")
    inv0 = gf_inv(ca[0])
    out = [inv0]
    for m in range(1, k):
        s = 0
        for i in range(1, min(m + 1, len(ca))):
            if ca[i] and out[m - i]:
                s ^= gf_mul(ca[i], out[m - i])
        out.append(gf_mul(s, inv0))
    return (-va, -va + k, tuple(out))


def l_det(M, mt=45):
    n = len(M)
    A = [row[:] for row in M]
    det = l_const(1)
    for c in range(n):
        piv = -1
        best_v = L_INF
        for r in range(c, n):
            vr, pr, cr = A[r][c]
            if cr and vr < best_v:
                best_v = vr
                piv = r
        check(piv != -1, f"l_det singular or unresolved column {c}")
        for r in range(c, n):
            vr, pr, cr = A[r][c]
            if not cr and pr <= best_v:
                raise RuntimeError(f"unresolved ZERO_O at ({r},{c}) prec={pr} <= pivot val={best_v}")
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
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


def lag_w_l(ws, mt=45):
    n = len(ws)
    out = []
    for i in range(n):
        p = l_const(1)
        for j in range(n):
            if i != j:
                p = l_mul(p, l_add(ws[i], ws[j]), mt)
        out.append(l_inv(p, mt))
    return out


# ==============================================================================
# Tournament helpers & Matrix builders for N = 17, (11, 3)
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


def reverse_tournament(L):
    n = len(L)
    return [[(1 - L[i][j]) if i != j else 0 for j in range(n)] for i in range(n)]


def permute_tournament(L, perm):
    n = len(L)
    return [[L[perm[i]][perm[j]] for j in range(n)] for i in range(n)]


def build_N17_gf(L, ws):
    require_tournament(L, 17)
    lam = lag_w(ws)
    pows = [gf_pows(ws[u], 11) for u in range(17)]
    bas = [(a, b) for a in range(11) for b in range(3)]
    M = [[0] * 34 for _ in range(34)]
    for p in range(17):
        for q in range(17):
            if p != q and L[p][q]:
                wd = ws[p] ^ ws[q]
                w2 = gf_mul(wd, wd)
                w3 = gf_mul(w2, wd)
                lpq = gf_mul(lam[p], lam[q])
                wt2 = gf_mul(lpq, w2)
                wt3 = gf_mul(lpq, w3)
                for i, (ai, bi) in enumerate(bas):
                    pbi = gf_mul(pows[p][ai], pows[q][bi])
                    M[i][33] ^= gf_mul(wt2, pbi)
                    wf = gf_mul(wt3, pbi)
                    for j, (aj, bj) in enumerate(bas):
                        M[i][j] ^= gf_mul(wf, gf_mul(pows[q][aj], pows[p][bj]))
    for i in range(33):
        M[33][i] = M[i][33]
    return M


def build_N17_f32(L, ws):
    require_tournament(L, 17)
    lam = f32_lag_w(ws)
    pows = [f32_pows(ws[u], 11) for u in range(17)]
    bas = [(a, b) for a in range(11) for b in range(3)]
    M = [[0] * 34 for _ in range(34)]
    for p in range(17):
        for q in range(17):
            if p != q and L[p][q]:
                wd = ws[p] ^ ws[q]
                w2 = f32_mul(wd, wd)
                w3 = f32_mul(w2, wd)
                lpq = f32_mul(lam[p], lam[q])
                wt2 = f32_mul(lpq, w2)
                wt3 = f32_mul(lpq, w3)
                for i, (ai, bi) in enumerate(bas):
                    pbi = f32_mul(pows[p][ai], pows[q][bi])
                    M[i][33] ^= f32_mul(wt2, pbi)
                    wf = f32_mul(wt3, pbi)
                    for j, (aj, bj) in enumerate(bas):
                        M[i][j] ^= f32_mul(wf, f32_mul(pows[q][aj], pows[p][bj]))
    for i in range(33):
        M[33][i] = M[i][33]
    return M


def build_B17_113_gf(L, ws):
    require_tournament(L, 17)
    lam = lag_w(ws)
    pows = [gf_pows(ws[u], 12) for u in range(17)]
    bas = [(a, b) for a in range(12) for b in range(4)]
    M = [[0] * 48 for _ in range(48)]
    for p in range(17):
        for q in range(17):
            if p != q and L[p][q]:
                wd = ws[p] ^ ws[q]
                wt = gf_mul(gf_mul(lam[p], lam[q]), wd)
                for i, (ai, bi) in enumerate(bas):
                    wf = gf_mul(wt, gf_mul(pows[p][ai], pows[q][bi]))
                    for j, (aj, bj) in enumerate(bas):
                        M[i][j] ^= gf_mul(wf, gf_mul(pows[q][aj], pows[p][bj]))
    return M


def build_N17_l(L, ws, mt=45):
    require_tournament(L, 17)
    lam = lag_w_l(ws, mt)
    pows = [[l_const(1)] for _ in range(17)]
    for u in range(17):
        for _ in range(10):
            pows[u].append(l_mul(pows[u][-1], ws[u], mt))
    bas = [(a, b) for a in range(11) for b in range(3)]
    M = [[l_zero() for _ in range(34)] for _ in range(34)]
    for p in range(17):
        for q in range(17):
            if p != q and L[p][q]:
                wd = l_add(ws[p], ws[q])
                w2 = l_mul(wd, wd, mt)
                w3 = l_mul(w2, wd, mt)
                lpq = l_mul(lam[p], lam[q], mt)
                wt2 = l_mul(lpq, w2, mt)
                wt3 = l_mul(lpq, w3, mt)
                for i, (ai, bi) in enumerate(bas):
                    pbi = l_mul(pows[p][ai], pows[q][bi], mt)
                    M[i][33] = l_add(M[i][33], l_mul(wt2, pbi, mt))
                    wf = l_mul(wt3, pbi, mt)
                    for j, (aj, bj) in enumerate(bas):
                        M[i][j] = l_add(M[i][j], l_mul(wf, l_mul(pows[q][aj], pows[p][bj], mt), mt))
    for i in range(33):
        M[33][i] = M[i][33]
    return M


def build_M2_17_gf(L, ws_rem, a1, a2, r_idx, a1_v, a2_v, r_v, rem_verts):
    lam = lag_w(ws_rem)
    pows = [gf_pows(ws_rem[u], 11) for u in range(15)]
    bas = [(a, b) for a in range(9) for b in range(3)]
    M = [[0] * 34 for _ in range(34)]
    for pi in range(15):
        for qi in range(15):
            if pi != qi and L[rem_verts[pi]][rem_verts[qi]]:
                wd = ws_rem[pi] ^ ws_rem[qi]
                w3 = gf_mul(gf_mul(wd, wd), wd)
                wt3 = gf_mul(gf_mul(lam[pi], lam[qi]), w3)
                for i, (ai, bi) in enumerate(bas):
                    wf = gf_mul(wt3, gf_mul(pows[pi][ai], pows[qi][bi]))
                    for j, (aj, bj) in enumerate(bas):
                        M[i][j] ^= gf_mul(wf, gf_mul(pows[qi][aj], pows[pi][bj]))
    c1 = gf_inv(gf_mul(a1, a1 ^ a2))
    c2 = gf_inv(gf_mul(a2, a1 ^ a2))
    wr = ws_rem[r_idx]
    for ui in range(15):
        if ui == r_idx:
            continue
        u = rem_verts[ui]
        t1 = L[u][a1_v] ^ L[u][r_v]
        t2 = L[u][a2_v] ^ L[u][r_v]
        wd = ws_rem[ui] ^ wr
        w2 = gf_mul(wd, wd)
        w3 = gf_mul(w2, wd)
        l2 = gf_mul(lam[ui], w2)
        l3 = gf_mul(lam[ui], w3)
        for i, (ai, bi) in enumerate(bas):
            fval = gf_mul(pows[ui][ai], pows[r_idx][bi])
            if t1:
                for m in range(3):
                    M[i][27 + m] ^= gf_mul(l3, gf_mul(pows[ui][m], fval))
                M[i][33] ^= gf_mul(c1, gf_mul(l2, fval))
            if t2:
                for m in range(3):
                    M[i][30 + m] ^= gf_mul(l3, gf_mul(pows[ui][m], fval))
                M[i][33] ^= gf_mul(c2, gf_mul(l2, fval))
    for i in range(27):
        for j in range(27, 34):
            M[j][i] = M[i][j]
    return M


def build_M2_17_l(L, ws_rem, a1, a2, r_idx, a1_v, a2_v, r_v, rem_verts, mt=45):
    lam = lag_w_l(ws_rem, mt)
    pows = [[l_const(1)] for _ in range(15)]
    for u in range(15):
        for _ in range(11):
            pows[u].append(l_mul(pows[u][-1], ws_rem[u], mt))
    bas = [(a, b) for a in range(9) for b in range(3)]
    M = [[l_zero() for _ in range(34)] for _ in range(34)]
    for pi in range(15):
        for qi in range(15):
            if pi != qi and L[rem_verts[pi]][rem_verts[qi]]:
                wd = l_add(ws_rem[pi], ws_rem[qi])
                w3 = l_mul(l_mul(wd, wd, mt), wd, mt)
                wt3 = l_mul(l_mul(lam[pi], lam[qi], mt), w3, mt)
                for i, (ai, bi) in enumerate(bas):
                    wf = l_mul(wt3, l_mul(pows[pi][ai], pows[qi][bi], mt), mt)
                    for j, (aj, bj) in enumerate(bas):
                        M[i][j] = l_add(M[i][j], l_mul(wf, l_mul(pows[qi][aj], pows[pi][bj], mt), mt))
    c1 = l_const(gf_inv(gf_mul(a1, a1 ^ a2)))
    c2 = l_const(gf_inv(gf_mul(a2, a1 ^ a2)))
    wr = ws_rem[r_idx]
    for ui in range(15):
        if ui == r_idx:
            continue
        u = rem_verts[ui]
        t1 = L[u][a1_v] ^ L[u][r_v]
        t2 = L[u][a2_v] ^ L[u][r_v]
        wd = l_add(ws_rem[ui], wr)
        w2 = l_mul(wd, wd, mt)
        w3 = l_mul(w2, wd, mt)
        l2 = l_mul(lam[ui], w2, mt)
        l3 = l_mul(lam[ui], w3, mt)
        for i, (ai, bi) in enumerate(bas):
            fval = l_mul(pows[ui][ai], pows[r_idx][bi], mt)
            if t1:
                for m in range(3):
                    M[i][27 + m] = l_add(M[i][27 + m], l_mul(l3, l_mul(pows[ui][m], fval, mt), mt))
                M[i][33] = l_add(M[i][33], l_mul(c1, l_mul(l2, fval, mt), mt))
            if t2:
                for m in range(3):
                    M[i][30 + m] = l_add(M[i][30 + m], l_mul(l3, l_mul(pows[ui][m], fval, mt), mt))
                M[i][33] = l_add(M[i][33], l_mul(c2, l_mul(l2, fval, mt), mt))
    for i in range(27):
        for j in range(27, 34):
            M[j][i] = M[i][j]
    return M


def build_B3_13_71_gf(L, R_verts, ws_R):
    lam = lag_w(ws_R)
    pows = [gf_pows(ws_R[u], 7) for u in range(13)]
    bas = [(a, b) for a in range(8) for b in range(2)]
    M = [[0] * 16 for _ in range(16)]
    for pi in range(13):
        for qi in range(13):
            if pi != qi and L[R_verts[pi]][R_verts[qi]]:
                wd = ws_R[pi] ^ ws_R[qi]
                w3 = gf_mul(gf_mul(wd, wd), wd)
                wt3 = gf_mul(gf_mul(lam[pi], lam[qi]), w3)
                for i, (ai, bi) in enumerate(bas):
                    wf = gf_mul(wt3, gf_mul(pows[pi][ai], pows[qi][bi]))
                    for j, (aj, bj) in enumerate(bas):
                        M[i][j] ^= gf_mul(wf, gf_mul(pows[qi][aj], pows[pi][bj]))
    return M


def build_H9_gf(L, R_verts, ws_R, a1, a2, r_v, a1_v, a2_v, p_v):
    lam = lag_w(ws_R)
    pows = [gf_pows(ws_R[u], 11) for u in range(13)]
    c1 = gf_inv(gf_mul(a1, a1 ^ a2))
    c2 = gf_inv(gf_mul(a2, a1 ^ a2))
    H = [[0] * 9 for _ in range(9)]
    for ui, u in enumerate(R_verts):
        t1 = L[u][a1_v] ^ L[u][r_v]
        t2 = L[u][a2_v] ^ L[u][r_v]
        tp = L[u][p_v] ^ L[u][r_v]
        lu = lam[ui]
        for i in range(9):
            if t1:
                for m in range(3):
                    H[i][m] ^= gf_mul(lu, pows[ui][i + m])
                H[i][6] ^= gf_mul(c1, gf_mul(lu, pows[ui][i + 3]))
            if t2:
                for m in range(3):
                    H[i][3 + m] ^= gf_mul(lu, pows[ui][i + m])
                H[i][6] ^= gf_mul(c2, gf_mul(lu, pows[ui][i + 3]))
            if tp:
                for j in range(2):
                    H[i][7 + j] ^= gf_mul(lu, pows[ui][i + j])
    return H


def make_blowup_17(blocks):
    s4_edges = {(0, 1), (1, 2), (2, 0), (3, 0), (1, 3), (2, 3)}
    v_blk = []
    v_in = []
    for bi, b in enumerate(blocks):
        sz = 3 if b == "C3" else (4 if b == "S4" else 1)
        for k in range(sz):
            v_blk.append((bi, b))
            v_in.append(k)
    check(len(v_blk) == 17, "blowup must have 17 vertices")
    L = [[0] * 17 for _ in range(17)]
    for u in range(17):
        for w in range(17):
            if u == w:
                continue
            if v_blk[u][0] < v_blk[w][0]:
                L[u][w] = 1
            elif v_blk[u][0] == v_blk[w][0]:
                b = v_blk[u][1]
                if b == "C3" and (v_in[w] - v_in[u]) % 3 == 1:
                    L[u][w] = 1
                elif b == "S4" and (v_in[u], v_in[w]) in s4_edges:
                    L[u][w] = 1
    require_tournament(L, 17)
    return L


CANON_SPECS = [
    ("E1 = T_5[C_3^3, S_4, S_4]", ["C3", "C3", "C3", "S4", "S4"]),
    ("E2 = T_6[C_3^4, S_4, T_1]", ["C3", "C3", "C3", "C3", "S4", "T1"]),
    ("E3 = T_6[C_3^4, T_1, S_4]", ["C3", "C3", "C3", "C3", "T1", "S4"]),
    ("E4 = T_6[C_3^5, T_2]",      ["C3", "C3", "C3", "C3", "C3", "T1", "T1"]),
]
CANON_MATS = [(name, blks, make_blowup_17(blks)) for name, blks in CANON_SPECS]


def h9_cond(c):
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


# ==============================================================================
# SECTION 0: Odd-N Bordered Bridge, Seidel & Reversal Invariance, Laurent Regressions
# ==============================================================================
def run_section0():
    t0 = time.monotonic()
    print("=== SECTION 0: Odd-N Bordered Bridge N_{17, L}, Seidel/Reversal Invariance & Laurent Tests ===")
    # Laurent strict ZERO_O propagation & unresolved-pivot regression tests
    z_ok = l_mul(l_zero(5), l_var(2, 1))
    check(z_ok == (7, 7, ()), f"ZERO_O mul failed: {z_ok}")
    z_both = l_mul(l_zero(4), l_zero(6))
    check(z_both == (10, 10, ()), f"ZERO_O * ZERO_O failed: {z_both}")
    # Unresolved pivot must raise RuntimeError
    raised = False
    try:
        l_det([[l_zero(2), l_const(1)], [l_var(3, 1), l_const(1)]])
    except RuntimeError:
        raised = True
    check(raised, "l_det failed to reject unresolved ZERO_O pivot")
    # gf_pow(0, negative) and gf_pow(0, 0) must raise
    for bad_e in (0, -1):
        r_bad = False
        try:
            gf_pow(0, bad_e)
        except RuntimeError:
            r_bad = True
        check(r_bad, f"gf_pow(0, {bad_e}) not rejected")

    rng = random.Random(17000)
    L = [[0] * 17 for _ in range(17)]
    for i in range(17):
        for j in range(i + 1, 17):
            if rng.randrange(2):
                L[i][j] = 1
            else:
                L[j][i] = 1
    ws = rng.sample(range(1, 65536), 17)
    N17 = build_N17_gf(L, ws)
    for i in range(34):
        check(N17[i][i] == 0, f"N17 nonzero diagonal at {i}")
        for j in range(i + 1, 34):
            check(N17[i][j] == N17[j][i], f"N17 not symmetric at ({i},{j})")
    dN = gf_det(N17)
    check(dN != 0, "N17 singular on seeded random tournament")
    dB = gf_det(build_B17_113_gf(L, ws))
    check(dB != 0, "48x48 B_{17,L}|_{P_{11,3}} singular on seeded random tournament")
    # All 17 singleton Seidel switches + 5 random subsets + full arc reversal L^op
    for v in range(17):
        check(build_N17_gf(seidel_switch(L, [v]), ws) == N17, f"Singleton switch {v} changed N17")
    for _ in range(5):
        sub = [v for v in range(17) if rng.randrange(2)]
        check(build_N17_gf(seidel_switch(L, sub), ws) == N17, "Random Seidel switch changed N17")
    check(build_N17_gf(reverse_tournament(L), ws) == N17, "Arc reversal L^op changed N17")
    print(f"  [PASS] N17 34x34 symmetric/zero-diag (det=0x{dN:04x}), B17 48x48 (det=0x{dB:04x}), "
          f"all 17 singleton + 5 random Seidel switches + L^op exact equality, Laurent regressions ({time.monotonic()-t0:.2f}s)")


# ==============================================================================
# SECTION 1: Exact Laurent Checks & Edmonds + HL (Proposition 4.6, Steps 1 & 2)
# ==============================================================================
def run_section1():
    t0 = time.monotonic()
    print("=== SECTION 1: Exact Laurent Checks + Edmonds 4+4+3+2 & HL (Proposition 4.6, Steps 1 & 2) ===")
    # Test Proposition 4.6, Step 1 (eps^-22 and t^34) on 2 seeded 17-tournaments with winning quadruple
    checked_pairs = 0
    for seed in range(1, 20):
        rng = random.Random(1000 + seed)
        L = [[0] * 17 for _ in range(17)]
        for i in range(17):
            for j in range(i + 1, 17):
                if rng.randrange(2):
                    L[i][j] = 1
                else:
                    L[j][i] = 1
        rem_verts = list(range(15))
        R_verts = list(range(13))
        ws_rem = rng.sample(range(1, 65536), 15)
        ws_R = ws_rem[:13]
        a1, a2, ar, ap = 0x1234, 0x5678, 0x2345, 0x6789
        d_H9 = gf_det(build_H9_gf(L, R_verts, ws_R, a1, a2, 14, 15, 16, 13))
        if d_H9 == 0:
            continue
        # Proposition 4.6, Step 1 (eps^-22 2-coalescing)
        ws17_l = [l_const(ws_rem[i]) for i in range(15)] + [
            l_add(l_const(ws_rem[14]), l_var(1, a1)),
            l_add(l_const(ws_rem[14]), l_var(1, a2)),
        ]
        d_N17_l = l_det(build_N17_l(L, ws17_l, mt=32), mt=32)
        d_M2 = gf_det(build_M2_17_gf(L, ws_rem, a1, a2, 14, 15, 16, 14, rem_verts))
        lam_r = lag_w(ws_rem)[14]
        rhs1 = gf_mul(
            gf_mul(gf_pow(lam_r, 14), gf_inv(gf_pow(gf_mul(gf_mul(a1, a2), a1 ^ a2), 6))),
            d_M2,
        )
        check(d_N17_l[0] == -22 and d_N17_l[2][0] == rhs1, f"Prop 4.6 Step 1 (eps^-22) mismatch on seed {seed}")

        # Proposition 4.6, Step 1 (t^34 two-scale limit) at w_r = a_r t^{-2}, w_p = a_p t^{-1}
        ws_rem_l = [l_const(w) for w in ws_R] + [l_var(-1, ap), l_var(-2, ar)]
        d_M2_l = l_det(build_M2_17_l(L, ws_rem_l, a1, a2, 14, 15, 16, 14, rem_verts, mt=45), mt=45)
        d_B13 = gf_det(build_B3_13_71_gf(L, R_verts, ws_R))
        rhs2 = gf_mul(
            gf_mul(gf_pow(ar, 8), gf_inv(gf_pow(ap, 50))),
            gf_mul(gf_mul(d_H9, d_H9), d_B13),
        )
        check(d_M2_l[0] == 34 and d_M2_l[2][0] == rhs2, f"Prop 4.6 Step 1 (t^34) mismatch on seed {seed}")
        print(f"  [PASS] Seed {seed}: Prop 4.6, Step 1 eps^-22 (0x{d_N17_l[2][0]:04x}==0x{rhs1:04x}), "
              f"Prop 4.6, Step 1 t^34 (0x{d_M2_l[2][0]:04x}==0x{rhs2:04x})")
        checked_pairs += 1
        if checked_pairs == 2:
            break
    check(checked_pairs == 2, "Did not find 2 winning seeds for Section 1")

    # Proposition 4.6, Step 2: Verify Edmonds 4+4+3+2 sufficiency across ALL 22,072 h9_cond-passing 8-tuples!
    def r_aff_atoms(mask):
        vecs = [(1 << 3) | i for i in range(8) if (mask >> i) & 1]
        basis = []
        for v in vecs:
            x = v
            for b in basis:
                if (x ^ b) < x:
                    x ^= b
            if x:
                basis.append(x)
        return len(basis)

    RA = [r_aff_atoms(m) for m in range(256)]
    RS = [min(3, len({i >> 1 for i in range(8) if (m >> i) & 1})) for m in range(256)]
    RT1 = [len({(i >> 2) & 1 for i in range(8) if (m >> i) & 1}) for m in range(256)]
    RT2 = [len({(i >> 1) & 1 for i in range(8) if (m >> i) & 1}) for m in range(256)]

    def edmonds_ok(c, RT):
        for m in range(1, 256):
            sz = sum(c[i] for i in range(8) if (m >> i) & 1)
            if sz > 2 * RA[m] + RS[m] + RT[m]:
                return False
        return True

    def gen_c(idx, rem, cur):
        if idx == 7:
            if 0 <= rem <= 4:
                yield cur + (rem,)
            return
        for x in range(min(4, rem) + 1):
            yield from gen_c(idx + 1, rem - x, cur + (x,))

    tot_h9 = 0
    for c in gen_c(0, 13, ()):
        if not h9_cond(c):
            continue
        tot_h9 += 1
        check(edmonds_ok(c, RT1) or edmonds_ok(c, RT2), f"Edmonds failed on {c}")
    check(tot_h9 == 22072, f"Expected 22,072 h9_cond 8-tuples, got {tot_h9}")

    # Direct eps^-16 Hermite-Lagrange specialization check for a 4+4+3+2 packing of H_{4,3,2}
    # B1 (aff basis: 0,1,2,4), B2 (aff basis: 0,1,2,4), B3 (S0 basis: 0,2,4), B4 (T1 basis: 0,4)
    pats = [0, 1, 2, 4, 0, 1, 2, 4, 0, 2, 4, 0, 4]
    check(r_aff_atoms((1 << 0) | (1 << 1) | (1 << 2) | (1 << 4)) == 4, "B1 not an affine basis")
    rng = random.Random(17113)
    zs = rng.sample(range(1, 65536), 4)
    ys = rng.sample(range(1, 65536), 13)
    ws_hl = []
    for u in range(13):
        k = 0 if u < 4 else (1 if u < 8 else (2 if u < 11 else 3))
        ws_hl.append(l_add(l_const(zs[k]), l_var(1, ys[u])))
    lam_hl = lag_w_l(ws_hl, mt=24)
    pows_hl = [[l_const(1)] for _ in range(13)]
    for u in range(13):
        for _ in range(12):
            pows_hl[u].append(l_mul(pows_hl[u][-1], ws_hl[u], mt=24))
    H432 = [[l_zero() for _ in range(9)] for _ in range(9)]
    for u in range(13):
        t1 = (pats[u] >> 2) & 1
        t2 = (pats[u] >> 1) & 1
        tp = pats[u] & 1
        lu = lam_hl[u]
        for i in range(9):
            if t1:
                for m in range(4):
                    H432[i][m] = l_add(H432[i][m], l_mul(lu, pows_hl[u][i + m], mt=24))
            if t2:
                for m in range(3):
                    H432[i][4 + m] = l_add(H432[i][4 + m], l_mul(lu, pows_hl[u][i + m], mt=24))
            if tp:
                for j in range(2):
                    H432[i][7 + j] = l_add(H432[i][7 + j], l_mul(lu, pows_hl[u][i + j], mt=24))
    d_hl = l_det(H432, mt=24)
    check(d_hl[0] == -16 and bool(d_hl[2]), f"Hermite-Lagrange H432 expected val=-16, got {d_hl[0]}")
    print(f"  [PASS] All {tot_h9} h9_cond 8-tuples satisfy Edmonds 4+4+3+2 (0 failures); "
          f"HL H_432 exact val={d_hl[0]} (lead=0x{d_hl[2][0]:04x}) ({time.monotonic()-t0:.2f}s)")


# ==============================================================================
# SECTION 2: Complete Zero-SAT Classification of All H_9-Free 17-Tournaments
# ==============================================================================
ALL17 = (1 << 17) - 1


def quad_wins_h9_cols(vs, cs):
    rm = ALL17 ^ (1 << vs[0]) ^ (1 << vs[1]) ^ (1 << vs[2]) ^ (1 << vs[3])
    for pi in range(4):
        rem3 = [k for k in range(4) if k != pi]
        cr = cs[rem3[0]]
        ca1 = cs[rem3[1]]
        ca2 = cs[rem3[2]]
        cp = cs[pi]
        b0 = (ca1 ^ cr) & rm
        n0 = rm ^ b0
        b1 = (ca2 ^ cr) & rm
        n1 = rm ^ b1
        b2 = (cp ^ cr) & rm
        n2 = rm ^ b2
        c00 = n0 & n1
        c01 = n0 & b1
        c10 = b0 & n1
        c11 = b0 & b1
        c8 = [
            (c00 & n2).bit_count(), (c00 & b2).bit_count(),
            (c01 & n2).bit_count(), (c01 & b2).bit_count(),
            (c10 & n2).bit_count(), (c10 & b2).bit_count(),
            (c11 & n2).bit_count(), (c11 & b2).bit_count(),
        ]
        if h9_cond(c8):
            return True
    return False


def full_h9_check_cols(cols):
    for a in range(17):
        ca = cols[a]
        for b in range(a + 1, 17):
            cb = cols[b]
            for c in range(b + 1, 17):
                cc = cols[c]
                for d in range(c + 1, 17):
                    if quad_wins_h9_cols((a, b, c, d), (ca, cb, cc, cols[d])):
                        return True
    return False


def get_iso_tournaments(n):
    edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
    if n <= 5:
        perms = list(permutations(range(n)))
        reps = {}
        for mask in range(1 << len(edges)):
            adj = [0] * n
            for idx, (i, j) in enumerate(edges):
                if (mask >> idx) & 1:
                    adj[i] |= (1 << j)
                else:
                    adj[j] |= (1 << i)
            best = min(
                sum(((adj[p[i]] >> p[j]) & 1) << idx for idx, (i, j) in enumerate(edges))
                for p in perms
            )
            if best not in reps:
                reps[best] = adj
        return list(reps.values())
    prev = get_iso_tournaments(n - 1)
    reps = {}
    for adj_p in prev:
        for m in range(1 << (n - 1)):
            adj = adj_p[:] + [m]
            for i in range(n - 1):
                if not ((m >> i) & 1):
                    adj[i] |= (1 << (n - 1))
            sc = tuple(sorted(a.bit_count() for a in adj))
            by_sc = {}
            for i in range(n):
                by_sc.setdefault(adj[i].bit_count(), []).append(i)
            groups = [by_sc[s] for s in sorted(by_sc.keys())]
            best = None
            for prod in product(*(permutations(g) for g in groups)):
                p = [x for g in prod for x in g]
                bits = 0
                for idx, (i, j) in enumerate(edges):
                    if (adj[p[i]] >> p[j]) & 1:
                        bits |= (1 << idx)
                if best is None or bits < best:
                    best = bits
            if (sc, best) not in reps:
                reps[(sc, best)] = adj
    return list(reps.values())


def cols_to_mat(cols):
    L = [[0] * 17 for _ in range(17)]
    for w in range(17):
        c = cols[w]
        for u in range(17):
            if (c >> u) & 1:
                L[u][w] = 1
    require_tournament(L, 17)
    return L


def certify_switching_iso_to_canon(L):
    """Construct an explicit switching subset S and permutation pi with (L^S)^pi == L_*."""
    require_tournament(L, 17)
    out0 = [0] * 17
    in0 = [0] * 17
    for u in range(17):
        for w in range(17):
            if L[u][w]:
                out0[u] |= (1 << w)
                in0[w] |= (1 << u)
    # Try starting switches making each vertex v a source, then greedy 1-vertex switches minimizing c3
    for v_start in range(17):
        sw_mask = in0[v_start]
        nout = [0] * 17
        for u in range(17):
            r = (out0[u] ^ sw_mask) if not ((sw_mask >> u) & 1) else (out0[u] ^ sw_mask ^ ALL17)
            nout[u] = r & (ALL17 ^ (1 << u))
        while True:
            cur_c3 = 17 * 16 * 15 // 6 - sum(r.bit_count() * (r.bit_count() - 1) // 2 for r in nout)
            improved = False
            for x in range(17):
                tout = nout[:]
                for u in range(17):
                    if u == x:
                        tout[u] = (ALL17 ^ (1 << x)) ^ tout[u]
                    else:
                        tout[u] ^= (1 << x)
                tc3 = 17 * 16 * 15 // 6 - sum(r.bit_count() * (r.bit_count() - 1) // 2 for r in tout)
                if tc3 < cur_c3:
                    nout = tout
                    sw_mask ^= (1 << x)
                    improved = True
                    break
            if not improved:
                break
        # Find SCCs in topological order
        reach = [nout[u] | (1 << u) for u in range(17)]
        for _ in range(17):
            for u in range(17):
                m = reach[u]
                while m:
                    bit = m & -m
                    w = bit.bit_length() - 1
                    m ^= bit
                    reach[u] |= reach[w]
        seen = set()
        sccs = []
        for u in range(17):
            if u in seen:
                continue
            comp = [w for w in range(17) if ((reach[u] >> w) & 1) and ((reach[w] >> u) & 1)]
            for w in comp:
                seen.add(w)
            sccs.append(comp)
        sccs.sort(key=lambda comp: -nout[comp[0]].bit_count())
        sizes = [len(c) for c in sccs]
        # Try every cyclic shift of SCCs (implemented by Seidel-switching the prefix blocks!)
        k_scc = len(sccs)
        for shift in range(k_scc):
            shifted = sccs[shift:] + sccs[:shift]
            sh_sizes = [len(c) for c in shifted]
            prefix_mask = 0
            for comp in sccs[:shift]:
                for x in comp:
                    prefix_mask |= (1 << x)
            cand_sw = sw_mask ^ prefix_mask
            S_set = [x for x in range(17) if (cand_sw >> x) & 1]
            L_sw = seidel_switch(L, S_set)
            # Match shifted block sizes against CANON_MATS
            for name, blks, L_canon in CANON_MATS:
                tgt_sizes = [3 if b == "C3" else (4 if b == "S4" else 1) for b in blks]
                if sh_sizes != tgt_sizes:
                    continue
                # Align each block internally to L_canon!
                perm = []
                off = 0
                ok_all = True
                for comp, sz in zip(shifted, sh_sizes):
                    matched_p = None
                    for p_loc in permutations(comp):
                        good_b = True
                        for i in range(sz):
                            for j in range(sz):
                                if L_sw[p_loc[i]][p_loc[j]] != L_canon[off + i][off + j]:
                                    good_b = False
                                    break
                            if not good_b:
                                break
                        if good_b:
                            matched_p = p_loc
                            break
                    if matched_p is None:
                        ok_all = False
                        break
                    perm.extend(matched_p)
                    off += sz
                if ok_all and permute_tournament(L_sw, perm) == L_canon:
                    return name, S_set, perm
    raise RuntimeError("Survivor did not match any of the 4 canonical H_9-free switching classes!")


def odd4_invariants(L):
    n = len(L)
    tot = 0
    vdeg = [0] * n
    pdeg = [[0] * n for _ in range(n)]
    for a, b, c, d in combinations(range(n), 4):
        vs = (a, b, c, d)
        s2 = 0
        for u in vs:
            dg = sum(L[u][w] for w in vs if w != u)
            s2 += dg * (dg - 1) // 2
        if (4 - s2) & 1:
            tot += 1
            for i in range(4):
                vdeg[vs[i]] += 1
                for j in range(i + 1, 4):
                    pdeg[vs[i]][vs[j]] += 1
                    pdeg[vs[j]][vs[i]] += 1
    return tot, sorted(vdeg), pdeg


def run_section2():
    t0 = time.monotonic()
    print("=== SECTION 2: Complete Zero-SAT Classification of All H_9-Free 17-Tournaments ===")

    # 2.0: Verify odd4 invariance on all 64 labeled 4-tournaments + T_5[C_3^5] odd4 counts (Proposition 4.6, Step 3)
    edges4 = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    for mask in range(64):
        T4 = [[0] * 4 for _ in range(4)]
        for idx, (i, j) in enumerate(edges4):
            if (mask >> idx) & 1:
                T4[i][j] = 1
            else:
                T4[j][i] = 1
        c3_0 = 4 - sum(sum(T4[u]) * (sum(T4[u]) - 1) // 2 for u in range(4))
        for v in range(4):
            T4s = seidel_switch(T4, [v])
            c3_s = 4 - sum(sum(T4s[u]) * (sum(T4s[u]) - 1) // 2 for u in range(4))
            check((c3_0 & 1) == (c3_s & 1), "odd4 parity not Seidel-invariant on N=4")
    # Build T_5[C_3^5] and check odd4 = 60, every vertex deg = 16, pair degs in {2, 12}
    T15 = [[0] * 15 for _ in range(15)]
    for u in range(15):
        for w in range(15):
            if u != w and (u // 3 < w // 3 or (u // 3 == w // 3 and (w - u) % 3 == 1)):
                T15[u][w] = 1
    tot15, vdeg15, pdeg15 = odd4_invariants(T15)
    check(tot15 == 60 and vdeg15 == [16] * 15, f"T_5[C_3^5] odd4 mismatch: {tot15}, {vdeg15}")
    for u in range(15):
        p_vals = sorted(pdeg15[u][w] for w in range(15) if w != u)
        check(p_vals == [2] * 12 + [12] * 2, f"T_5[C_3^5] pair odd4 mismatch at {u}: {p_vals}")
    print(f"  [PASS] Proposition 4.6 (Step 3) base facts: odd4 invariant on all 64 4-tournaments; "
          f"T_5[C_3^5] has odd4=60, vdeg=16, pair-degs={{12^2, 2^12}}")

    # 2.1: Case A (8 partitions) — verify Landau bounds directly on all iso-6 (56) and iso-7 (456)
    iso4 = get_iso_tournaments(4)
    iso5 = get_iso_tournaments(5)
    iso6 = get_iso_tournaments(6)
    iso7 = get_iso_tournaments(7)
    check(len(iso4) == 4 and len(iso5) == 12 and len(iso6) == 56 and len(iso7) == 456,
          f"Unexpected iso counts: {len(iso4)}, {len(iso5)}, {len(iso6)}, {len(iso7)}")
    for adj in iso7:
        check(any(a.bit_count() in (2, 3, 4) for a in adj), "Landau failed on iso-7")
    no_d23_iso6 = [adj for adj in iso6 if not any(a.bit_count() in (2, 3) for a in adj)]
    check(len(no_d23_iso6) == 1, f"Expected unique no-d23 iso-6 (T2[C3,C3]), got {len(no_d23_iso6)}")
    check(tuple(sorted(a.bit_count() for a in no_d23_iso6[0])) == (1, 1, 1, 4, 4, 4),
          "Unique no-d23 iso-6 is not T2[C3,C3]")
    no_d2_iso5 = [adj for adj in iso5 if not any(a.bit_count() == 2 for a in adj)]
    check(len(no_d2_iso5) == 2, f"Expected 2 iso-5 without d=2, got {len(no_d2_iso5)}")
    for adj in no_d2_iso5:
        sc = tuple(sorted(a.bit_count() for a in adj))
        check(sc in ((0, 1, 3, 3, 3), (1, 1, 1, 3, 4)), f"Unexpected no-d2 iso-5 score {sc}")

    # Subcase A2: Eliminate the unique no-d23 iso-6 tournament A0 = T2[C3,C3] across all 4 (6,<=4) partitions
    def triple_a0_le_5(v0, c0, v1, c1, v2, c2):
        rm = ALL17 ^ (1 << v0) ^ (1 << v1) ^ (1 << v2)
        d1_ = (c1 ^ c0) & rm
        n1_ = rm ^ d1_
        d2_ = (c2 ^ c0) & rm
        n2_ = rm ^ d2_
        c4 = sorted([(n1_ & n2_).bit_count(), (n1_ & d2_).bit_count(),
                     (d1_ & n2_).bit_count(), (d1_ & d2_).bit_count()], reverse=True)
        return c4[0] <= 5 and (c4[2] + c4[3]) >= 3

    adj6_t2 = no_d23_iso6[0]
    codes4 = [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1)]
    for part in ((6, 4, 4, 0), (6, 4, 3, 1), (6, 4, 2, 2), (6, 3, 3, 2)):
        a0, a1, a2, a3 = part
        atoms = [list(range(0, 6)), list(range(6, 6 + a1)),
                 list(range(6 + a1, 6 + a1 + a2)), list(range(6 + a1 + a2, 14))]
        full_surv_a2 = [0]
        for s0_o in range(8):
            e01, e02, e12 = (s0_o >> 2) & 1, (s0_o >> 1) & 1, s0_o & 1
            L_S0 = [[0, e01, e02], [1 - e01, 0, e12], [1 - e02, 1 - e12, 0]]
            s_cols = [0, 0, 0]
            for ai, at in enumerate(atoms):
                for x in at:
                    for j in range(3):
                        if codes4[ai][j]:
                            s_cols[j] |= (1 << x)
            for i in range(3):
                for j in range(3):
                    if L_S0[i][j]:
                        s_cols[j] |= (1 << (14 + i))
            cands6 = []
            for u in range(6):
                base = 7 << 14
                for x in range(6):
                    if x != u and ((adj6_t2[x] >> u) & 1):
                        base |= (1 << x)
                uc = []
                for bits in range(8):
                    if a3 == 0 and ((bits >> 2) & 1):
                        continue
                    col = base
                    for ai in (1, 2, 3):
                        if (bits >> (ai - 1)) & 1:
                            for x in atoms[ai]:
                                col |= (1 << x)
                    if quad_wins_h9_cols((14, 15, 16, u), (s_cols[0], s_cols[1], s_cols[2], col)):
                        continue
                    if any(triple_a0_le_5(14 + sa, s_cols[sa], 14 + sb, s_cols[sb], u, col)
                           for sa, sb in ((0, 1), (0, 2), (1, 2))):
                        continue
                    uc.append(col)
                cands6.append(uc)

            def bt_a2(pos, chosen_a2):
                if pos == 6:
                    if part != (6, 4, 4, 0):
                        full_surv_a2[0] += 1
                        return
                    known_a2 = [(14, s_cols[0]), (15, s_cols[1]), (16, s_cols[2])] + [
                        (u, c) for u, c in enumerate(chosen_a2)
                    ]
                    for adj1 in iso4:
                        vcands = []
                        for v in range(4):
                            base_v = 3 << 14
                            for u in range(6):
                                if not ((chosen_a2[u] >> (6 + v)) & 1):
                                    base_v |= (1 << u)
                            for x in range(4):
                                if x != v and ((adj1[x] >> v) & 1):
                                    base_v |= (1 << (6 + x))
                            vl = []
                            for m4 in range(16):
                                cv = base_v | (m4 << 10)
                                good = True
                                for a_i in range(len(known_a2)):
                                    for b_i in range(a_i + 1, len(known_a2)):
                                        if triple_a0_le_5(known_a2[a_i][0], known_a2[a_i][1],
                                                          known_a2[b_i][0], known_a2[b_i][1], 6 + v, cv):
                                            good = False
                                            break
                                        for c_i in range(b_i + 1, len(known_a2)):
                                            if quad_wins_h9_cols(
                                                (known_a2[a_i][0], known_a2[b_i][0], known_a2[c_i][0], 6 + v),
                                                (known_a2[a_i][1], known_a2[b_i][1], known_a2[c_i][1], cv),
                                            ):
                                                good = False
                                                break
                                        if not good:
                                            break
                                    if not good:
                                        break
                                if good:
                                    vl.append(cv)
                            vcands.append(vl)
                        if any(len(vl) == 0 for vl in vcands):
                            continue
                        for vt in product(*vcands):
                            good = True
                            for i in range(4):
                                for j in range(i + 1, 4):
                                    for a_i in range(len(known_a2)):
                                        if triple_a0_le_5(known_a2[a_i][0], known_a2[a_i][1],
                                                          6 + i, vt[i], 6 + j, vt[j]):
                                            good = False
                                            break
                                        for b_i in range(a_i + 1, len(known_a2)):
                                            if quad_wins_h9_cols(
                                                (known_a2[a_i][0], known_a2[b_i][0], 6 + i, 6 + j),
                                                (known_a2[a_i][1], known_a2[b_i][1], vt[i], vt[j]),
                                            ):
                                                good = False
                                                break
                                        if not good:
                                            break
                                    if not good:
                                        break
                                if not good:
                                    break
                            if not good:
                                continue
                            cols17 = [0] * 17
                            for vid, col in known_a2:
                                cols17[vid] = col
                            for v in range(4):
                                cols17[6 + v] = vt[v]
                            for w in range(10, 14):
                                cw = 0
                                for x in list(range(10)) + [14, 15, 16]:
                                    if not ((cols17[x] >> w) & 1):
                                        cw |= (1 << x)
                                cols17[w] = cw
                            pairs2 = [(10 + i, 10 + j) for i in range(4) for j in range(i + 1, 4)]
                            for bm in range(64):
                                cc = cols17[:]
                                for idx_p, (u2, v2) in enumerate(pairs2):
                                    if (bm >> idx_p) & 1:
                                        cc[v2] |= (1 << u2)
                                    else:
                                        cc[u2] |= (1 << v2)
                                killed = False
                                for a_i in range(17):
                                    for b_i in range(a_i + 1, 17):
                                        for c_i in range(b_i + 1, 17):
                                            if triple_a0_le_5(a_i, cc[a_i], b_i, cc[b_i], c_i, cc[c_i]):
                                                killed = True
                                                break
                                            for d_i in range(c_i + 1, 17):
                                                if quad_wins_h9_cols((a_i, b_i, c_i, d_i),
                                                                     (cc[a_i], cc[b_i], cc[c_i], cc[d_i])):
                                                    killed = True
                                                    break
                                            if killed:
                                                break
                                        if killed:
                                            break
                                    if killed:
                                        break
                                if not killed:
                                    full_surv_a2[0] += 1
                    return
                for col in cands6[pos]:
                    ok = True
                    for vp, cp in enumerate(chosen_a2):
                        for sa in range(3):
                            if triple_a0_le_5(14 + sa, s_cols[sa], vp, cp, pos, col):
                                ok = False
                                break
                        if not ok:
                            break
                        for sa, sb in ((0, 1), (0, 2), (1, 2)):
                            if quad_wins_h9_cols((14 + sa, 14 + sb, vp, pos), (s_cols[sa], s_cols[sb], cp, col)):
                                ok = False
                                break
                        if not ok:
                            break
                    if not ok:
                        continue
                    for i in range(len(chosen_a2)):
                        c1 = chosen_a2[i]
                        for j in range(i + 1, len(chosen_a2)):
                            c2 = chosen_a2[j]
                            if triple_a0_le_5(i, c1, j, c2, pos, col):
                                ok = False
                                break
                            for sa in range(3):
                                if quad_wins_h9_cols((14 + sa, i, j, pos), (s_cols[sa], c1, c2, col)):
                                    ok = False
                                    break
                            if not ok:
                                break
                        if not ok:
                            break
                    if not ok:
                        continue
                    if len(chosen_a2) >= 3:
                        for i in range(len(chosen_a2)):
                            c1 = chosen_a2[i]
                            for j in range(i + 1, len(chosen_a2)):
                                c2 = chosen_a2[j]
                                for k in range(j + 1, len(chosen_a2)):
                                    c3 = chosen_a2[k]
                                    if quad_wins_h9_cols((i, j, k, pos), (c1, c2, c3, col)):
                                        ok = False
                                        break
                                if not ok:
                                    break
                            if not ok:
                                break
                    if ok:
                        bt_a2(pos + 1, chosen_a2 + [col])

            bt_a2(0, [])
        check(full_surv_a2[0] == 0, f"Subcase A2 partition {part} with T2[C3,C3] had {full_surv_a2[0]} survivors")
    print(f"  [PASS] Case A (8 partitions): Landau verified on all 456 iso-7 (d in {{2,3,4}}) and "
          f"55/56 iso-6 (d in {{2,3}}); unique exception T2[C3,C3] eliminated on all 4 (6,<=4) partitions (0 surv) "
          f"({time.monotonic()-t0:.2f}s)")

    # 2.2: Case B (5 partitions: (4,4,4,2), (4,4,3,3), (5,3,3,3), (5,4,3,2), (5,4,4,1)) -> 0 survivors
    t_b = time.monotonic()
    # Subcase B1: (4,4,4,2) and (4,4,3,3)
    for part in ((4, 4, 4, 2), (4, 4, 3, 3)):
        a0, a1, a2, a3 = part
        atoms = [list(range(0, 4)), list(range(4, 8)), list(range(8, 8 + a2)), list(range(8 + a2, 14))]
        surv_partial = 0
        surv_mid = 0
        surv_full = 0
        for adj0 in iso4:
            in0 = [3 - adj0[u].bit_count() for u in range(4)]
            ints0 = [u for u in range(4) if 1 <= in0[u] <= 2]
            for adj1 in iso4:
                in1 = [3 - adj1[v].bit_count() for v in range(4)]
                ints1 = [v for v in range(4) if 1 <= in1[v] <= 2]
                for s0_o in range(8):
                    e01, e02, e12 = (s0_o >> 2) & 1, (s0_o >> 1) & 1, s0_o & 1
                    L_S0 = [[0, e01, e02], [1 - e01, 0, e12], [1 - e02, 1 - e12, 0]]
                    s_cols = [0, 0, 0]
                    for ai, at in enumerate(atoms):
                        for x in at:
                            for j in range(3):
                                if codes4[ai][j]:
                                    s_cols[j] |= (1 << x)
                    for i in range(3):
                        for j in range(3):
                            if L_S0[i][j]:
                                s_cols[j] |= (1 << (14 + i))
                    cands0 = []
                    for u in ints0:
                        base = 7 << 14
                        for x in range(4):
                            if x != u and ((adj0[x] >> u) & 1):
                                base |= (1 << x)
                        uc = []
                        for b2 in (0, 1):
                            for b3 in (0, 1):
                                col = base
                                if b2:
                                    for x in atoms[2]:
                                        col |= (1 << x)
                                if b3:
                                    for x in atoms[3]:
                                        col |= (1 << x)
                                if not quad_wins_h9_cols((14, 15, 16, u), (s_cols[0], s_cols[1], s_cols[2], col)):
                                    uc.append(((b2, b3), col))
                        cands0.append(uc)
                    cands1 = []
                    for v in ints1:
                        base = ((1 << 4) - 1) | (3 << 14)
                        for x in range(4):
                            if x != v and ((adj1[x] >> v) & 1):
                                base |= (1 << (4 + x))
                        vc = []
                        for b2 in (0, 1):
                            for b3 in (0, 1):
                                col = base
                                if b2:
                                    for x in atoms[2]:
                                        col |= (1 << x)
                                if b3:
                                    for x in atoms[3]:
                                        col |= (1 << x)
                                if not quad_wins_h9_cols((14, 15, 16, 4 + v), (s_cols[0], s_cols[1], s_cols[2], col)):
                                    vc.append(((b2, b3), col))
                        cands1.append(vc)
                    verts = ints0 + [4 + v for v in ints1]
                    for t_0 in product(*cands0):
                        b2_0, b3_0 = t_0[0][0]
                        if any(t[0][0] != b2_0 for t in t_0[1:]):
                            continue
                        if a3 >= 3 and any(t[0][1] != b3_0 for t in t_0[1:]):
                            continue
                        for t_1 in product(*cands1):
                            b2_1, b3_1 = t_1[0][0]
                            if any(t[0][0] != b2_1 for t in t_1[1:]):
                                continue
                            if a3 >= 3 and any(t[0][1] != b3_1 for t in t_1[1:]):
                                continue
                            cols_v = [t[1] for t in t_0] + [t[1] for t in t_1]
                            known = [(14, s_cols[0]), (15, s_cols[1]), (16, s_cols[2])] + list(zip(verts, cols_v))
                            nk = len(known)
                            if any(quad_wins_h9_cols((known[a_i][0], known[b_i][0], known[c_i][0], known[d_i][0]),
                                                     (known[a_i][1], known[b_i][1], known[c_i][1], known[d_i][1]))
                                   for a_i, b_i, c_i, d_i in combinations(range(nk), 4)):
                                continue
                            surv_partial += 1
                            if part == (4, 4, 3, 3):
                                # Adjoin 1 interior vertex w=8 in A2 (split (1,1)) and 1 interior vertex z=11 in A3 (split (1,1))
                                for b3_w in (0, 1):
                                    cw = (5 << 14) | (15 if b2_0 == 0 else 0) | ((15 << 4) if b2_1 == 0 else 0) | (1 << 9) | ((7 << 11) if b3_w else 0)
                                    cz = (1 << 14) | (15 if b3_0 == 0 else 0) | ((15 << 4) if b3_1 == 0 else 0) | ((7 << 8) if b3_w == 0 else 0) | (1 << 12)
                                    kn2 = known + [(8, cw), (11, cz)]
                                    if not any(quad_wins_h9_cols((kn2[a_i][0], kn2[b_i][0], kn2[c_i][0], kn2[d_i][0]),
                                                                 (kn2[a_i][1], kn2[b_i][1], kn2[c_i][1], kn2[d_i][1]))
                                               for a_i, b_i, c_i, d_i in combinations(range(len(kn2)), 4) if d_i >= nk):
                                        surv_full += 1
                            else:
                                # (4,4,4,2): adjoin all interior vertices of A2 across all 4 iso4 classes, then exhaustively complete rem_v
                                for adj2 in iso4:
                                    in2 = [3 - adj2[w].bit_count() for w in range(4)]
                                    ints2 = [w for w in range(4) if 1 <= in2[w] <= 2]
                                    wcands = []
                                    for w in ints2:
                                        bw = (5 << 14) | (15 if b2_0 == 0 else 0) | ((15 << 4) if b2_1 == 0 else 0)
                                        for x in range(4):
                                            if x != w and ((adj2[x] >> w) & 1):
                                                bw |= (1 << (8 + x))
                                        wl = []
                                        for b3_w in (0, 1):
                                            cw = bw | ((3 << 12) if b3_w else 0)
                                            if not any(quad_wins_h9_cols((known[a_i][0], known[b_i][0], known[c_i][0], 8 + w),
                                                                         (known[a_i][1], known[b_i][1], known[c_i][1], cw))
                                                       for a_i, b_i, c_i in combinations(range(nk), 3)):
                                                wl.append(cw)
                                        wcands.append(wl)
                                    if any(len(wl) == 0 for wl in wcands):
                                        continue
                                    for wt in product(*wcands):
                                        kn2 = known + [(8 + ints2[k], wt[k]) for k in range(len(ints2))]
                                        if any(quad_wins_h9_cols((kn2[a_i][0], kn2[b_i][0], kn2[c_i][0], kn2[d_i][0]),
                                                                 (kn2[a_i][1], kn2[b_i][1], kn2[c_i][1], kn2[d_i][1]))
                                               for a_i, b_i, c_i, d_i in combinations(range(len(kn2)), 4) if d_i >= nk):
                                            continue
                                        surv_mid += 1
                                        kn_set = {v for v, _ in kn2}
                                        rem_v = [v for v in range(17) if v not in kn_set]
                                        cols_base = [0] * 17
                                        for v, col in kn2:
                                            cols_base[v] = col
                                        for rv in rem_v:
                                            cb = 0
                                            for v, col in kn2:
                                                if not ((col >> rv) & 1):
                                                    cb |= (1 << v)
                                            cols_base[rv] = cb
                                        rpairs = [(rem_v[i], rem_v[j]) for i in range(len(rem_v))
                                                  for j in range(i + 1, len(rem_v))]
                                        for mask in range(1 << len(rpairs)):
                                            cc = cols_base[:]
                                            for idx_p, (u_, v_) in enumerate(rpairs):
                                                if (mask >> idx_p) & 1:
                                                    cc[v_] |= (1 << u_)
                                                else:
                                                    cc[u_] |= (1 << v_)
                                            if not full_h9_check_cols(cc):
                                                surv_full += 1
        exp_partial = 44 if part == (4, 4, 4, 2) else 24
        check(surv_partial == exp_partial, f"Non-vacuity check failed on {part}: got {surv_partial}, expected {exp_partial}")
        if part == (4, 4, 4, 2):
            check(surv_mid == 2, f"Expected 2 12-vertex configurations on (4,4,4,2), got {surv_mid}")
        check(surv_full == 0, f"Case B1 partition {part} had {surv_full} full survivors")

    # Subcase B2: (5,3,3,3), (5,4,3,2), (5,4,4,1)
    for part in ((5, 3, 3, 3), (5, 4, 3, 2), (5, 4, 4, 1)):
        a0, a1, a2, a3 = part
        hom_atoms = [ai for ai, sz in enumerate(part) if ai > 0 and sz >= 3]
        atoms = [list(range(0, 5)), list(range(5, 5 + a1)),
                 list(range(5 + a1, 5 + a1 + a2)), list(range(5 + a1 + a2, 14))]
        surv = 0
        for adj0 in no_d2_iso5:
            in0 = [4 - adj0[u].bit_count() for u in range(5)]
            ints0 = [u for u in range(5) if 1 <= in0[u] <= 3]
            for s0_o in range(8):
                e01, e02, e12 = (s0_o >> 2) & 1, (s0_o >> 1) & 1, s0_o & 1
                L_S0 = [[0, e01, e02], [1 - e01, 0, e12], [1 - e02, 1 - e12, 0]]
                s_cols = [0, 0, 0]
                for ai, at in enumerate(atoms):
                    for x in at:
                        for j in range(3):
                            if codes4[ai][j]:
                                s_cols[j] |= (1 << x)
                for i in range(3):
                    for j in range(3):
                        if L_S0[i][j]:
                            s_cols[j] |= (1 << (14 + i))
                cands = []
                for u in ints0:
                    base = 7 << 14
                    for x in range(5):
                        if x != u and ((adj0[x] >> u) & 1):
                            base |= (1 << x)
                    uc = []
                    for bits in range(8):
                        col = base
                        for ai in (1, 2, 3):
                            if (bits >> (ai - 1)) & 1:
                                for x in atoms[ai]:
                                    col |= (1 << x)
                        if not quad_wins_h9_cols((14, 15, 16, u), (s_cols[0], s_cols[1], s_cols[2], col)):
                            uc.append((bits, col))
                    cands.append(uc)
                for tup in product(*cands):
                    bad_h = False
                    for ai in hom_atoms:
                        b_ref = (tup[0][0] >> (ai - 1)) & 1
                        if any(((t[0] >> (ai - 1)) & 1) != b_ref for t in tup[1:]):
                            bad_h = True
                            break
                    if bad_h:
                        continue
                    cols_u = [t[1] for t in tup]
                    known = [(14, s_cols[0]), (15, s_cols[1]), (16, s_cols[2])] + list(zip(ints0, cols_u))
                    ok = True
                    for a_i in range(len(known)):
                        for b_i in range(a_i + 1, len(known)):
                            for c_i in range(b_i + 1, len(known)):
                                for d_i in range(c_i + 1, len(known)):
                                    if quad_wins_h9_cols(
                                        (known[a_i][0], known[b_i][0], known[c_i][0], known[d_i][0]),
                                        (known[a_i][1], known[b_i][1], known[c_i][1], known[d_i][1]),
                                    ):
                                        ok = False
                                        break
                                if not ok:
                                    break
                            if not ok:
                                break
                        if not ok:
                            break
                    if not ok:
                        continue
                    if part == (5, 3, 3, 3):
                        surv += 1
                        continue
                    # For (5,4,3,2) and (5,4,4,1): add 1 interior vertex v=5 in A1 and 1 interior vertex w=9 in A2
                    b1 = tup[0][0] & 1
                    b2 = (tup[0][0] >> 1) & 1
                    base_v = (3 << 14) | (31 if b1 == 0 else 0)
                    valid_v = []
                    for a1_in in ((1 << 6), (1 << 6) | (1 << 7)):
                        for m5 in range(32):
                            cv = base_v | a1_in | (m5 << 9)
                            good = True
                            for a_i in range(len(known)):
                                for b_i in range(a_i + 1, len(known)):
                                    for c_i in range(b_i + 1, len(known)):
                                        if quad_wins_h9_cols(
                                            (known[a_i][0], known[b_i][0], known[c_i][0], 5),
                                            (known[a_i][1], known[b_i][1], known[c_i][1], cv),
                                        ):
                                            good = False
                                            break
                                    if not good:
                                        break
                                if not good:
                                    break
                            if good:
                                valid_v.append(cv)
                    if not valid_v:
                        continue
                    base_w = (5 << 14) | (31 if b2 == 0 else 0)
                    a2_ins = ((1 << 10), (1 << 10) | (1 << 11)) if a2 == 4 else ((1 << 10),)
                    valid_w = []
                    for a2_in in a2_ins:
                        for m_a1 in range(16):
                            for m_a3 in range(1 << a3):
                                cw = base_w | a2_in | (m_a1 << 5) | (m_a3 << (9 + a2))
                                good = True
                                for a_i in range(len(known)):
                                    for b_i in range(a_i + 1, len(known)):
                                        for c_i in range(b_i + 1, len(known)):
                                            if quad_wins_h9_cols(
                                                (known[a_i][0], known[b_i][0], known[c_i][0], 9),
                                                (known[a_i][1], known[b_i][1], known[c_i][1], cw),
                                            ):
                                                good = False
                                                break
                                        if not good:
                                            break
                                    if not good:
                                        break
                                if good:
                                    valid_w.append(cw)
                    if not valid_w:
                        continue
                    found_vw = False
                    for cv in valid_v:
                        w_beats_v = (cv >> 9) & 1
                        for cw in valid_w:
                            if ((cw >> 5) & 1) == w_beats_v:
                                continue
                            good = True
                            for a_i in range(len(known)):
                                for b_i in range(a_i + 1, len(known)):
                                    if quad_wins_h9_cols(
                                        (known[a_i][0], known[b_i][0], 5, 9),
                                        (known[a_i][1], known[b_i][1], cv, cw),
                                    ):
                                        good = False
                                        break
                                if not good:
                                    break
                            if good:
                                found_vw = True
                                break
                        if found_vw:
                            break
                    if found_vw:
                        surv += 1
        check(surv == 0, f"Case B partition {part} had {surv} survivors")
    print(f"  [PASS] Case B (5 partitions: (4,4,4,2), (4,4,3,3), (5,3,3,3), (5,4,3,2), (5,4,4,1)): "
          f"ALL 0 survivors ({time.monotonic()-t_b:.2f}s)")

    # 2.3: Case C (5 final partitions: (6,5,3,0), (6,5,2,1), (5,5,4,0), (5,5,3,1), (5,5,2,2))
    all_class_counts = {}
    for name_p, a0, part_B in [
        ("(6,5,3,0)", 6, (3, 0)),
        ("(6,5,2,1)", 6, (2, 1)),
        ("(5,5,4,0)", 5, (4, 0)),
        ("(5,5,3,1)", 5, (3, 1)),
        ("(5,5,2,2)", 5, (2, 2)),
    ]:
        tp = time.monotonic()
        nb = part_B[0] + part_B[1]
        b_codes_S0 = [(0, 1, 0)] * part_B[0] + [(0, 1, 1)] * part_B[1]
        init_b_groups = tuple(g for g in (tuple(range(part_B[0])), tuple(range(part_B[0], nb))) if len(g) > 1)
        all_b = [tuple((x >> (nb - 1 - j)) & 1 for j in range(nb)) for x in range(1 << nb)]
        A0_list = iso6 if a0 == 6 else iso5
        A1_list = iso5
        d0_range = range(1, a0 - 1)
        d1_range = (1, 2, 3)
        b_off = a0 + 5
        part_surv = 0
        part_classes = {}

        def triple_lex_smaller(v0, c0, v1, c1, v2, c2):
            rm = ALL17 ^ (1 << v0) ^ (1 << v1) ^ (1 << v2)
            d1_ = (c1 ^ c0) & rm
            n1_ = rm ^ d1_
            d2_ = (c2 ^ c0) & rm
            n2_ = rm ^ d2_
            c4 = sorted([(n1_ & n2_).bit_count(), (n1_ & d2_).bit_count(),
                         (d1_ & n2_).bit_count(), (d1_ & d2_).bit_count()], reverse=True)
            return (c4[0] <= 5 or (c4[0] == 6 and c4[1] <= 4)) if a0 == 6 else (c4[0] <= 4 or (c4[0] == 5 and c4[1] <= 4))

        for s0_o in range(8):
            e01, e02, e12 = (s0_o >> 2) & 1, (s0_o >> 1) & 1, s0_o & 1
            L_S0 = [[0, e01, e02], [1 - e01, 0, e12], [1 - e02, 1 - e12, 0]]
            L_S0_u = (1, 1, 1)
            L_S0_v = (1, 1, 0)
            s_cols = [0, 0, 0]
            for x in range(a0, a0 + 5):
                s_cols[2] |= (1 << x)
            for idx in range(nb):
                for j in range(3):
                    if b_codes_S0[idx][j]:
                        s_cols[j] |= (1 << (b_off + idx))
            for i in range(3):
                for j in range(3):
                    if L_S0[i][j]:
                        s_cols[j] |= (1 << (14 + i))

            def ok_1swap(is_A0, d, b_bits):
                a1_s = (0, 0, 1)
                for omit in (0, 1, 2):
                    ka, kb = [k for k in (0, 1, 2) if k != omit]
                    c4 = [0, 0, 0, 0]
                    if is_A0:
                        c4[1] += d
                        c4[0] += (a0 - 1 - d)
                        c4[((a1_s[kb] ^ a1_s[ka]) << 1) | (0 ^ a1_s[ka])] += 5
                        c4[((L_S0[omit][kb] ^ L_S0[omit][ka]) << 1) | (L_S0_u[omit] ^ L_S0[omit][ka])] += 1
                    else:
                        c4[1] += a0
                        c4[((a1_s[kb] ^ a1_s[ka]) << 1) | (1 ^ a1_s[ka])] += d
                        c4[((a1_s[kb] ^ a1_s[ka]) << 1) | (0 ^ a1_s[ka])] += (4 - d)
                        c4[((L_S0[omit][kb] ^ L_S0[omit][ka]) << 1) | (L_S0_v[omit] ^ L_S0[omit][ka])] += 1
                    for idx in range(nb):
                        bs = b_codes_S0[idx]
                        c4[((bs[kb] ^ bs[ka]) << 1) | (b_bits[idx] ^ bs[ka])] += 1
                    c4.sort(reverse=True)
                    if a0 == 6:
                        if c4[0] <= 5 or (c4[0] == 6 and c4[1] <= 4):
                            return False
                    else:
                        if c4[0] <= 4 or (c4[0] == 5 and c4[1] <= 4):
                            return False
                return True

            ok_u = {d0: [b for b in all_b if ok_1swap(True, d0, b)] for d0 in d0_range}
            ok_v = {d1: [b for b in all_b if ok_1swap(False, d1, b)] for d1 in d1_range}

            uv_ok = {}
            vu_ok = {}
            a1_s = (0, 0, 1)
            for d0 in d0_range:
                for d1 in d1_range:
                    mat = [0] * len(ok_u[d0])
                    rmat = [0] * len(ok_v[d1])
                    for bi, bu in enumerate(ok_u[d0]):
                        for bj, bv in enumerate(ok_v[d1]):
                            bad = False
                            for sk in (0, 1, 2):
                                c4 = [0, 0, 0, 0]
                                c4[3] += d0
                                c4[1] += (a0 - 1 - d0)
                                s_a1 = a1_s[sk]
                                c4[((0 ^ s_a1) << 1) | (1 ^ s_a1)] += d1
                                c4[((0 ^ s_a1) << 1) | (0 ^ s_a1)] += (4 - d1)
                                for idx in range(nb):
                                    s_b = b_codes_S0[idx][sk]
                                    c4[((bu[idx] ^ s_b) << 1) | (bv[idx] ^ s_b)] += 1
                                for so in (0, 1, 2):
                                    if so == sk:
                                        continue
                                    s_o = L_S0[so][sk]
                                    c4[((L_S0_u[so] ^ s_o) << 1) | (L_S0_v[so] ^ s_o)] += 1
                                c4.sort(reverse=True)
                                if (a0 == 6 and (c4[0] <= 5 or (c4[0] == 6 and c4[1] <= 4))) or (
                                    a0 == 5 and (c4[0] <= 4 or (c4[0] == 5 and c4[1] <= 4))
                                ):
                                    bad = True
                                    break
                            if bad:
                                continue
                            for omit in (0, 1, 2):
                                ka, kb = [k for k in (0, 1, 2) if k != omit]
                                items = [
                                    (d0, 0, 0, 1, 1),
                                    (a0 - 1 - d0, 0, 0, 0, 1),
                                    (d1, a1_s[ka], a1_s[kb], 0, 1),
                                    (4 - d1, a1_s[ka], a1_s[kb], 0, 0),
                                    (1, L_S0[omit][ka], L_S0[omit][kb], L_S0_u[omit], L_S0_v[omit]),
                                ]
                                for idx in range(nb):
                                    bs = b_codes_S0[idx]
                                    items.append((1, bs[ka], bs[kb], bu[idx], bv[idx]))
                                for pi_q in range(4):
                                    r_i, a1_i, a2_i = [k for k in range(4) if k != pi_q]
                                    c8 = [0] * 8
                                    for w_it, b0, b1, b2, b3 in items:
                                        if w_it == 0:
                                            continue
                                        bt = (b0, b1, b2, b3)
                                        br = bt[r_i]
                                        c8[((bt[a1_i] ^ br) << 2) | ((bt[a2_i] ^ br) << 1) | (bt[pi_q] ^ br)] += w_it
                                    if h9_cond(c8):
                                        bad = True
                                        break
                                if bad:
                                    break
                            if not bad:
                                mat[bi] |= (1 << bj)
                                rmat[bj] |= (1 << bi)
                    uv_ok[(d0, d1)] = mat
                    vu_ok[(d1, d0)] = rmat

            for adj0 in A0_list:
                in0 = [a0 - 1 - adj0[u].bit_count() for u in range(a0)]
                ints0 = [u for u in range(a0) if 1 <= in0[u] <= a0 - 2]
                ext0 = [u for u in range(a0) if in0[u] == 0 or in0[u] == a0 - 1]
                d0_set = {in0[u] for u in ints0}
                for adj1 in A1_list:
                    in1 = [4 - adj1[v].bit_count() for v in range(5)]
                    ints1 = [v for v in range(5) if 1 <= in1[v] <= 3]
                    ext1 = [v for v in range(5) if in1[v] == 0 or in1[v] == 4]
                    d1_set = {in1[v] for v in ints1}

                    dom_u = {d0: (1 << len(ok_u[d0])) - 1 for d0 in d0_set}
                    dom_v = {d1: (1 << len(ok_v[d1])) - 1 for d1 in d1_set}
                    changed = True
                    dead = False
                    while changed:
                        changed = False
                        for d0 in d0_set:
                            m = dom_u[d0]
                            if m == 0:
                                dead = True
                                break
                            x = m
                            while x:
                                bit = x & -x
                                bi = bit.bit_length() - 1
                                x ^= bit
                                for d1 in d1_set:
                                    if (uv_ok[(d0, d1)][bi] & dom_v[d1]) == 0:
                                        dom_u[d0] ^= bit
                                        changed = True
                                        break
                        if dead:
                            break
                        for d1 in d1_set:
                            m = dom_v[d1]
                            if m == 0:
                                dead = True
                                break
                            x = m
                            while x:
                                bit = x & -x
                                bj = bit.bit_length() - 1
                                x ^= bit
                                for d0 in d0_set:
                                    if (vu_ok[(d1, d0)][bj] & dom_u[d0]) == 0:
                                        dom_v[d1] ^= bit
                                        changed = True
                                        break
                        if dead:
                            break
                    if dead:
                        continue

                    verts = [u for u in ints0] + [a0 + v for v in ints1]
                    nv = len(verts)
                    is_u_arr = [v < a0 for v in verts]
                    dv_arr = [in0[v] if v < a0 else in1[v - a0] for v in verts]
                    v_cols = []
                    init_doms = []
                    for v in verts:
                        if v < a0:
                            d0 = in0[v]
                            base = 7 << 14
                            for x in range(a0):
                                if x != v and ((adj0[x] >> v) & 1):
                                    base |= (1 << x)
                            cols_d = {}
                            m = dom_u[d0]
                            init_doms.append(m)
                            while m:
                                bit = m & -m
                                bi = bit.bit_length() - 1
                                m ^= bit
                                bb = ok_u[d0][bi]
                                col = base
                                for j in range(nb):
                                    if bb[j]:
                                        col |= (1 << (b_off + j))
                                cols_d[bi] = (col, bb)
                            v_cols.append(cols_d)
                        else:
                            v1 = v - a0
                            d1 = in1[v1]
                            base = ((1 << a0) - 1) | (3 << 14)
                            for x in range(5):
                                if x != v1 and ((adj1[x] >> v1) & 1):
                                    base |= (1 << (a0 + x))
                            cols_d = {}
                            m = dom_v[d1]
                            init_doms.append(m)
                            while m:
                                bit = m & -m
                                bj = bit.bit_length() - 1
                                m ^= bit
                                bb = ok_v[d1][bj]
                                col = base
                                for j in range(nb):
                                    if bb[j]:
                                        col |= (1 << (b_off + j))
                                cols_d[bj] = (col, bb)
                            v_cols.append(cols_d)

                    pair_ok = [[None] * nv for _ in range(nv)]
                    for k1 in range(nv):
                        for k2 in range(k1 + 1, nv):
                            v1, v2 = verts[k1], verts[k2]
                            if is_u_arr[k1] != is_u_arr[k2]:
                                d0, d1 = (dv_arr[k1], dv_arr[k2]) if is_u_arr[k1] else (dv_arr[k2], dv_arr[k1])
                                pair_ok[k1][k2] = uv_ok[(d0, d1)] if is_u_arr[k1] else vu_ok[(d1, d0)]
                                pair_ok[k2][k1] = vu_ok[(d1, d0)] if is_u_arr[k1] else uv_ok[(d0, d1)]
                            else:
                                n1 = len(ok_u[dv_arr[k1]] if is_u_arr[k1] else ok_v[dv_arr[k1]])
                                n2 = len(ok_u[dv_arr[k2]] if is_u_arr[k2] else ok_v[dv_arr[k2]])
                                m12 = [0] * n1
                                m21 = [0] * n2
                                for bi1, (c1, _) in v_cols[k1].items():
                                    for bi2, (c2, _) in v_cols[k2].items():
                                        bad = False
                                        for sa in range(3):
                                            if triple_lex_smaller(14 + sa, s_cols[sa], v1, c1, v2, c2):
                                                bad = True
                                                break
                                        if bad:
                                            continue
                                        for sa, sb in ((0, 1), (0, 2), (1, 2)):
                                            if quad_wins_h9_cols((14 + sa, 14 + sb, v1, v2),
                                                                 (s_cols[sa], s_cols[sb], c1, c2)):
                                                bad = True
                                                break
                                        if not bad:
                                            m12[bi1] |= (1 << bi2)
                                            m21[bi2] |= (1 << bi1)
                                pair_ok[k1][k2] = m12
                                pair_ok[k2][k1] = m21

                    doms = init_doms[:]
                    changed = True
                    dead = False
                    while changed:
                        changed = False
                        for k1 in range(nv):
                            m = doms[k1]
                            if m == 0:
                                dead = True
                                break
                            x = m
                            while x:
                                bit = x & -x
                                bi = bit.bit_length() - 1
                                x ^= bit
                                for k2 in range(nv):
                                    if k2 != k1 and (pair_ok[k1][k2][bi] & doms[k2]) == 0:
                                        doms[k1] ^= bit
                                        changed = True
                                        break
                            if doms[k1] == 0:
                                dead = True
                                break
                        if dead:
                            break
                    if dead:
                        continue

                    chosen = []
                    sols = []

                    def bt(unassigned, cur_doms, b_groups):
                        if not unassigned:
                            sols.append((tuple(chosen), b_groups))
                            return
                        best_k = min(unassigned, key=lambda k: cur_doms[k].bit_count())
                        rem = [k for k in unassigned if k != best_k]
                        v = verts[best_k]
                        m = cur_doms[best_k]
                        while m:
                            bit = m & -m
                            bi = bit.bit_length() - 1
                            m ^= bit
                            col, bb = v_cols[best_k][bi]
                            sym_ok = True
                            for g in b_groups:
                                for idx_g in range(len(g) - 1):
                                    if bb[g[idx_g]] > bb[g[idx_g + 1]]:
                                        sym_ok = False
                                        break
                                if not sym_ok:
                                    break
                            if not sym_ok:
                                continue
                            next_doms = cur_doms[:]
                            fc_ok = True
                            for k2 in rem:
                                nd = next_doms[k2] & pair_ok[best_k][k2][bi]
                                if nd == 0:
                                    fc_ok = False
                                    break
                                next_doms[k2] = nd
                            if not fc_ok:
                                continue
                            ok = True
                            nc = len(chosen)
                            for a_i in range(nc):
                                v1, c1 = chosen[a_i][1], chosen[a_i][2]
                                for b_i in range(a_i + 1, nc):
                                    v2, c2 = chosen[b_i][1], chosen[b_i][2]
                                    if triple_lex_smaller(v1, c1, v2, c2, v, col):
                                        ok = False
                                        break
                                    for sa in range(3):
                                        if quad_wins_h9_cols((14 + sa, v1, v2, v),
                                                             (s_cols[sa], c1, c2, col)):
                                            ok = False
                                            break
                                    if not ok:
                                        break
                                if not ok:
                                    break
                            if not ok:
                                continue
                            if nc >= 3:
                                for a_i in range(nc):
                                    v1, c1 = chosen[a_i][1], chosen[a_i][2]
                                    for b_i in range(a_i + 1, nc):
                                        v2, c2 = chosen[b_i][1], chosen[b_i][2]
                                        for c_i in range(b_i + 1, nc):
                                            v3, c3 = chosen[c_i][1], chosen[c_i][2]
                                            if quad_wins_h9_cols((v1, v2, v3, v), (c1, c2, c3, col)):
                                                ok = False
                                                break
                                        if not ok:
                                            break
                                    if not ok:
                                        break
                            if not ok:
                                continue
                            new_bg = []
                            for g in b_groups:
                                g0 = tuple(x for x in g if bb[x] == 0)
                                g1 = tuple(x for x in g if bb[x] == 1)
                                if len(g0) > 1:
                                    new_bg.append(g0)
                                if len(g1) > 1:
                                    new_bg.append(g1)
                            chosen.append((best_k, v, col))
                            bt(rem, next_doms, tuple(new_bg))
                            chosen.pop()

                    bt(list(range(nv)), doms, init_b_groups)
                    if not sols:
                        continue
                    ext_verts = [u for u in ext0] + [a0 + v for v in ext1]
                    corner_pairs = [(u, a0 + v) for u in ext0 for v in ext1]
                    b_pairs = [(b_off + i, b_off + j) for i in range(nb) for j in range(i + 1, nb)]

                    for ch, bg_int in sols:
                        known_base = [(14, s_cols[0]), (15, s_cols[1]), (16, s_cols[2])] + [
                            (v, col) for _, v, col in ch
                        ]
                        for cmask in range(1 << len(corner_pairs)):
                            ext_bases = []
                            for ev in ext_verts:
                                if ev < a0:
                                    bcol = 7 << 14
                                    for x in range(a0):
                                        if x != ev and ((adj0[x] >> ev) & 1):
                                            bcol |= (1 << x)
                                    for ci, (cu, cv) in enumerate(corner_pairs):
                                        if cu == ev and ((cmask >> ci) & 1):
                                            bcol |= (1 << cv)
                                    ext_bases.append(bcol)
                                else:
                                    v1 = ev - a0
                                    bcol = 3 << 14
                                    for u in ints0:
                                        bcol |= (1 << u)
                                    for x in range(5):
                                        if x != v1 and ((adj1[x] >> v1) & 1):
                                            bcol |= (1 << (a0 + x))
                                    for ci, (cu, cv) in enumerate(corner_pairs):
                                        if cv == ev and not ((cmask >> ci) & 1):
                                            bcol |= (1 << cu)
                                    ext_bases.append(bcol)
                            ext_sols = []
                            cur_known = list(known_base)

                            def bt_ext(ei, cur_bg):
                                if ei == len(ext_verts):
                                    ext_sols.append(list(cur_known))
                                    return
                                ev = ext_verts[ei]
                                bcol = ext_bases[ei]
                                for bb in all_b:
                                    sym_ok = True
                                    for g in cur_bg:
                                        for idx_g in range(len(g) - 1):
                                            if bb[g[idx_g]] > bb[g[idx_g + 1]]:
                                                sym_ok = False
                                                break
                                        if not sym_ok:
                                            break
                                    if not sym_ok:
                                        continue
                                    col = bcol
                                    for j in range(nb):
                                        if bb[j]:
                                            col |= (1 << (b_off + j))
                                    ok = True
                                    nk = len(cur_known)
                                    for a_i in range(nk):
                                        va, ca = cur_known[a_i]
                                        for b_i in range(a_i + 1, nk):
                                            vb, cb = cur_known[b_i]
                                            if triple_lex_smaller(va, ca, vb, cb, ev, col):
                                                ok = False
                                                break
                                        if not ok:
                                            break
                                    if not ok:
                                        continue
                                    for a_i in range(nk):
                                        va, ca = cur_known[a_i]
                                        for b_i in range(a_i + 1, nk):
                                            vb, cb = cur_known[b_i]
                                            for c_i in range(b_i + 1, nk):
                                                vc, cc = cur_known[c_i]
                                                if quad_wins_h9_cols((va, vb, vc, ev), (ca, cb, cc, col)):
                                                    ok = False
                                                    break
                                            if not ok:
                                                break
                                        if not ok:
                                            break
                                    if not ok:
                                        continue
                                    new_bg = []
                                    for g in cur_bg:
                                        g0 = tuple(x for x in g if bb[x] == 0)
                                        g1 = tuple(x for x in g if bb[x] == 1)
                                        if len(g0) > 1:
                                            new_bg.append(g0)
                                        if len(g1) > 1:
                                            new_bg.append(g1)
                                    cur_known.append((ev, col))
                                    bt_ext(ei + 1, tuple(new_bg))
                                    cur_known.pop()

                            bt_ext(0, bg_int)
                            for kn in ext_sols:
                                cols17 = [0] * 17
                                for v_id, col in kn:
                                    cols17[v_id] = col
                                for bi in range(nb):
                                    bv = b_off + bi
                                    bcol = 0
                                    for v_id, col in kn:
                                        if not ((col >> bv) & 1):
                                            bcol |= (1 << v_id)
                                    cols17[bv] = bcol
                                for bmask in range(1 << len(b_pairs)):
                                    cur_c = cols17[:]
                                    for pi_b, (u_b, v_b) in enumerate(b_pairs):
                                        if (bmask >> pi_b) & 1:
                                            cur_c[v_b] |= (1 << u_b)
                                        else:
                                            cur_c[u_b] |= (1 << v_b)
                                    if not full_h9_check_cols(cur_c):
                                        L_surv = cols_to_mat(cur_c)
                                        cls_name, S_w, perm_w = certify_switching_iso_to_canon(L_surv)
                                        part_surv += 1
                                        part_classes[cls_name] = part_classes.get(cls_name, 0) + 1
                                        all_class_counts[cls_name] = all_class_counts.get(cls_name, 0) + 1
        if a0 == 6:
            # Verify both (1, 5)/(5, 1) split subcases at |A_0| = 6 leave 0 interior survivors:
            # (i) extremal (1, 5)-split (|U_-| = 0, at least one v in ints1 flips 1 vertex of ext0)
            # (ii) interior (1, 5)-split (|U_-| = 1, unique u_* in ints0 loses to all of A1)
            t_ex = time.monotonic()
            surv_ext_split = [0]
            surv_int_split = [0]
            for s0_o in range(8):
                e01, e02, e12 = (s0_o >> 2) & 1, (s0_o >> 1) & 1, s0_o & 1
                L_S0 = [[0, e01, e02], [1 - e01, 0, e12], [1 - e02, 1 - e12, 0]]
                s_cols = [0, 0, 0]
                for x in range(6, 11):
                    s_cols[2] |= (1 << x)
                for idx in range(3):
                    for j in range(3):
                        if b_codes_S0[idx][j]:
                            s_cols[j] |= (1 << (b_off + idx))
                for i in range(3):
                    for j in range(3):
                        if L_S0[i][j]:
                            s_cols[j] |= (1 << (14 + i))

                for adj0 in iso6:
                    in0 = [5 - adj0[u].bit_count() for u in range(6)]
                    ints0 = [u for u in range(6) if 1 <= in0[u] <= 4]
                    ext0 = [u for u in range(6) if in0[u] in (0, 5)]
                    for adj1 in iso5:
                        in1 = [4 - adj1[v].bit_count() for v in range(5)]
                        ints1 = [v for v in range(5) if 1 <= in1[v] <= 3]
                        verts_x = ints0 + [6 + v for v in ints1]
                        nv_x = len(verts_x)
                        # (i) Extremal (1, 5)-split
                        if ext0:
                            vc_x = []
                            dead_x = False
                            for v in verts_x:
                                if v < 6:
                                    base = 7 << 14
                                    for x in range(6):
                                        if x != v and ((adj0[x] >> v) & 1):
                                            base |= (1 << x)
                                    lst = []
                                    for bb in all_b:
                                        col = base | (bb[0] << 11) | (bb[1] << 12) | (bb[2] << 13)
                                        if any(triple_lex_smaller(14 + sa, s_cols[sa], 14 + sb, s_cols[sb], v, col)
                                               for sa, sb in ((0, 1), (0, 2), (1, 2))):
                                            continue
                                        if quad_wins_h9_cols((14, 15, 16, v), (s_cols[0], s_cols[1], s_cols[2], col)):
                                            continue
                                        lst.append((False, col))
                                    if not lst:
                                        dead_x = True
                                        break
                                    vc_x.append(lst)
                                else:
                                    v1 = v - 6
                                    base_a1 = 3 << 14
                                    for x in range(5):
                                        if x != v1 and ((adj1[x] >> v1) & 1):
                                            base_a1 |= (1 << (6 + x))
                                    lst = []
                                    for fl, a0m in [(False, 63)] + [(True, 63 ^ (1 << e)) for e in ext0]:
                                        for bb in all_b:
                                            col = base_a1 | a0m | (bb[0] << 11) | (bb[1] << 12) | (bb[2] << 13)
                                            if any(triple_lex_smaller(14 + sa, s_cols[sa], 14 + sb, s_cols[sb], v, col)
                                                   for sa, sb in ((0, 1), (0, 2), (1, 2))):
                                                continue
                                            if quad_wins_h9_cols((14, 15, 16, v), (s_cols[0], s_cols[1], s_cols[2], col)):
                                                continue
                                            lst.append((fl, col))
                                    if not lst:
                                        dead_x = True
                                        break
                                    vc_x.append(lst)
                            if not dead_x and any(any(fl for fl, _ in lst) for lst in vc_x[len(ints0):]):
                                pok = [[None] * nv_x for _ in range(nv_x)]
                                for k1 in range(nv_x):
                                    for k2 in range(k1 + 1, nv_x):
                                        v1, v2 = verts_x[k1], verts_x[k2]
                                        m12 = [0] * len(vc_x[k1])
                                        m21 = [0] * len(vc_x[k2])
                                        for i1, (_, c1) in enumerate(vc_x[k1]):
                                            for i2, (_, c2) in enumerate(vc_x[k2]):
                                                bad = False
                                                for sa in range(3):
                                                    if triple_lex_smaller(14 + sa, s_cols[sa], v1, c1, v2, c2):
                                                        bad = True
                                                        break
                                                if bad:
                                                    continue
                                                for sa, sb in ((0, 1), (0, 2), (1, 2)):
                                                    if quad_wins_h9_cols((14 + sa, 14 + sb, v1, v2),
                                                                         (s_cols[sa], s_cols[sb], c1, c2)):
                                                        bad = True
                                                        break
                                                if not bad:
                                                    m12[i1] |= (1 << i2)
                                                    m21[i2] |= (1 << i1)
                                        pok[k1][k2] = m12
                                        pok[k2][k1] = m21
                                dms = [(1 << len(vc_x[k])) - 1 for k in range(nv_x)]
                                ch_x = True
                                dd_x = False
                                while ch_x:
                                    ch_x = False
                                    for k1 in range(nv_x):
                                        m = dms[k1]
                                        if m == 0:
                                            dd_x = True
                                            break
                                        x = m
                                        while x:
                                            bit = x & -x
                                            bi = bit.bit_length() - 1
                                            x ^= bit
                                            for k2 in range(nv_x):
                                                if k2 != k1 and (pok[k1][k2][bi] & dms[k2]) == 0:
                                                    dms[k1] ^= bit
                                                    ch_x = True
                                                    break
                                        if dms[k1] == 0:
                                            dd_x = True
                                            break
                                    if dd_x:
                                        break
                                if not dd_x:
                                    has_fl = False
                                    for k in range(len(ints0), nv_x):
                                        m = dms[k]
                                        while m:
                                            bit = m & -m
                                            bi = bit.bit_length() - 1
                                            m ^= bit
                                            if vc_x[k][bi][0]:
                                                has_fl = True
                                                break
                                    if has_fl:
                                        ch_l = []

                                        def bt_ex(unass, cdoms, any_fl):
                                            if not unass:
                                                if any_fl:
                                                    surv_ext_split[0] += 1
                                                return
                                            bk = min(unass, key=lambda k: cdoms[k].bit_count())
                                            rem = [k for k in unass if k != bk]
                                            v = verts_x[bk]
                                            m = cdoms[bk]
                                            while m:
                                                bit = m & -m
                                                bi = bit.bit_length() - 1
                                                m ^= bit
                                                fl, col = vc_x[bk][bi]
                                                nd = cdoms[:]
                                                fc = True
                                                for k2 in rem:
                                                    nd[k2] &= pok[bk][k2][bi]
                                                    if nd[k2] == 0:
                                                        fc = False
                                                        break
                                                if not fc:
                                                    continue
                                                ok = True
                                                nc = len(ch_l)
                                                for a_i in range(nc):
                                                    v1, c1 = ch_l[a_i]
                                                    for b_i in range(a_i + 1, nc):
                                                        v2, c2 = ch_l[b_i]
                                                        if triple_lex_smaller(v1, c1, v2, c2, v, col):
                                                            ok = False
                                                            break
                                                        for sa in range(3):
                                                            if quad_wins_h9_cols((14 + sa, v1, v2, v),
                                                                                 (s_cols[sa], c1, c2, col)):
                                                                ok = False
                                                                break
                                                        if not ok:
                                                            break
                                                    if not ok:
                                                        break
                                                if not ok:
                                                    continue
                                                if nc >= 3:
                                                    for a_i in range(nc):
                                                        v1, c1 = ch_l[a_i]
                                                        for b_i in range(a_i + 1, nc):
                                                            v2, c2 = ch_l[b_i]
                                                            for c_i in range(b_i + 1, nc):
                                                                v3, c3 = ch_l[c_i]
                                                                if quad_wins_h9_cols((v1, v2, v3, v), (c1, c2, c3, col)):
                                                                    ok = False
                                                                    break
                                                            if not ok:
                                                                break
                                                        if not ok:
                                                            break
                                                if not ok:
                                                    continue
                                                ch_l.append((v, col))
                                                bt_ex(rem, nd, any_fl or fl)
                                                ch_l.pop()

                                        bt_ex(list(range(nv_x)), dms, False)

                        # (ii) Interior (1, 5)-split (|U_-| = 1)
                        for u_star in ints0:
                            vc_f = []
                            dead_f = False
                            for v in verts_x:
                                if v < 6:
                                    base = (7 << 14) | ((31 << 6) if v == u_star else 0)
                                    for x in range(6):
                                        if x != v and ((adj0[x] >> v) & 1):
                                            base |= (1 << x)
                                    lst = []
                                    for bb in all_b:
                                        col = base | (bb[0] << 11) | (bb[1] << 12) | (bb[2] << 13)
                                        if any(triple_lex_smaller(14 + sa, s_cols[sa], 14 + sb, s_cols[sb], v, col)
                                               for sa, sb in ((0, 1), (0, 2), (1, 2))):
                                            continue
                                        if quad_wins_h9_cols((14, 15, 16, v), (s_cols[0], s_cols[1], s_cols[2], col)):
                                            continue
                                        lst.append(col)
                                    if not lst:
                                        dead_f = True
                                        break
                                    vc_f.append(lst)
                                else:
                                    v1 = v - 6
                                    base = (3 << 14) | (63 ^ (1 << u_star))
                                    for x in range(5):
                                        if x != v1 and ((adj1[x] >> v1) & 1):
                                            base |= (1 << (6 + x))
                                    lst = []
                                    for bb in all_b:
                                        col = base | (bb[0] << 11) | (bb[1] << 12) | (bb[2] << 13)
                                        if any(triple_lex_smaller(14 + sa, s_cols[sa], 14 + sb, s_cols[sb], v, col)
                                               for sa, sb in ((0, 1), (0, 2), (1, 2))):
                                            continue
                                        if quad_wins_h9_cols((14, 15, 16, v), (s_cols[0], s_cols[1], s_cols[2], col)):
                                            continue
                                        lst.append(col)
                                    if not lst:
                                        dead_f = True
                                        break
                                    vc_f.append(lst)
                            if dead_f:
                                continue
                            pok = [[None] * nv_x for _ in range(nv_x)]
                            for k1 in range(nv_x):
                                for k2 in range(k1 + 1, nv_x):
                                    v1, v2 = verts_x[k1], verts_x[k2]
                                    m12 = [0] * len(vc_f[k1])
                                    m21 = [0] * len(vc_f[k2])
                                    for i1, c1 in enumerate(vc_f[k1]):
                                        for i2, c2 in enumerate(vc_f[k2]):
                                            bad = False
                                            for sa in range(3):
                                                if triple_lex_smaller(14 + sa, s_cols[sa], v1, c1, v2, c2):
                                                    bad = True
                                                    break
                                            if bad:
                                                continue
                                            for sa, sb in ((0, 1), (0, 2), (1, 2)):
                                                if quad_wins_h9_cols((14 + sa, 14 + sb, v1, v2),
                                                                     (s_cols[sa], s_cols[sb], c1, c2)):
                                                    bad = True
                                                    break
                                            if not bad:
                                                m12[i1] |= (1 << i2)
                                                m21[i2] |= (1 << i1)
                                    pok[k1][k2] = m12
                                    pok[k2][k1] = m21
                            dms = [(1 << len(vc_f[k])) - 1 for k in range(nv_x)]
                            ch_f = True
                            dd_f = False
                            while ch_f:
                                ch_f = False
                                for k1 in range(nv_x):
                                    m = dms[k1]
                                    if m == 0:
                                        dd_f = True
                                        break
                                    x = m
                                    while x:
                                        bit = x & -x
                                        bi = bit.bit_length() - 1
                                        x ^= bit
                                        for k2 in range(nv_x):
                                            if k2 != k1 and (pok[k1][k2][bi] & dms[k2]) == 0:
                                                dms[k1] ^= bit
                                                ch_f = True
                                                break
                                    if dms[k1] == 0:
                                        dd_f = True
                                        break
                                if dd_f:
                                    break
                            if not dd_f:
                                ch_l = []

                                def bt_fl(unass, cdoms):
                                    if not unass:
                                        surv_int_split[0] += 1
                                        return
                                    bk = min(unass, key=lambda k: cdoms[k].bit_count())
                                    rem = [k for k in unass if k != bk]
                                    v = verts_x[bk]
                                    m = cdoms[bk]
                                    while m:
                                        bit = m & -m
                                        bi = bit.bit_length() - 1
                                        m ^= bit
                                        col = vc_f[bk][bi]
                                        nd = cdoms[:]
                                        fc = True
                                        for k2 in rem:
                                            nd[k2] &= pok[bk][k2][bi]
                                            if nd[k2] == 0:
                                                fc = False
                                                break
                                        if not fc:
                                            continue
                                        ok = True
                                        nc = len(ch_l)
                                        for a_i in range(nc):
                                            v1, c1 = ch_l[a_i]
                                            for b_i in range(a_i + 1, nc):
                                                v2, c2 = ch_l[b_i]
                                                if triple_lex_smaller(v1, c1, v2, c2, v, col):
                                                    ok = False
                                                    break
                                                for sa in range(3):
                                                    if quad_wins_h9_cols((14 + sa, v1, v2, v),
                                                                         (s_cols[sa], c1, c2, col)):
                                                        ok = False
                                                        break
                                                if not ok:
                                                    break
                                            if not ok:
                                                break
                                        if not ok:
                                            continue
                                        if nc >= 3:
                                            for a_i in range(nc):
                                                v1, c1 = ch_l[a_i]
                                                for b_i in range(a_i + 1, nc):
                                                    v2, c2 = ch_l[b_i]
                                                    for c_i in range(b_i + 1, nc):
                                                        v3, c3 = ch_l[c_i]
                                                        if quad_wins_h9_cols((v1, v2, v3, v), (c1, c2, c3, col)):
                                                            ok = False
                                                            break
                                                    if not ok:
                                                        break
                                                if not ok:
                                                    break
                                        if not ok:
                                            continue
                                        ch_l.append((v, col))
                                        bt_fl(rem, nd)
                                        ch_l.pop()

                                bt_fl(list(range(nv_x)), dms)
            check(surv_ext_split[0] == 0 and surv_int_split[0] == 0,
                  f"Case C {name_p} (1,5)/(5,1) splits had survivors: ext={surv_ext_split[0]}, int={surv_int_split[0]}")
            print(f"  [PASS] Case C {name_p} (1,5)/(5,1) splits: extremal=0, interior(|U_-|=1)=0 "
                  f"({time.monotonic()-t_ex:.2f}s)")

        print(f"  [PASS] Case C {name_p}: full_surv={part_surv}, explicit (S,pi) certified={part_classes} "
              f"({time.monotonic()-tp:.2f}s)")

    # Verify all 4 canonical classes are genuinely H_9-free, closed under L -> L^op, AND pairwise switching-inequivalent!
    canon_inv = []
    for name, _, L_c in CANON_MATS:
        cols_c = [sum((1 << u) for u in range(17) if L_c[u][w]) for w in range(17)]
        check(not full_h9_check_cols(cols_c), f"Canonical class {name} unexpectedly won H_9")
        op_cls, _, _ = certify_switching_iso_to_canon(reverse_tournament(L_c))
        tot4, vdeg4, _ = odd4_invariants(L_c)
        # Canonical switching invariant: (odd4_total, sorted_odd4_vdegs, sorted multiset of 16-vertex score seqs after switching each vertex to be a source!)
        src_scores = []
        for v_s in range(17):
            sw_s = [u for u in range(17) if L_c[u][v_s]]
            Ls = seidel_switch(L_c, sw_s)
            sc16 = tuple(sorted(sum(Ls[u][w] for w in range(17) if w != v_s) for u in range(17) if u != v_s))
            src_scores.append(sc16)
        src_scores.sort()
        canon_inv.append((tot4, tuple(vdeg4), tuple(src_scores)))
        print(f"  [PASS] Canonical {name}: confirmed H_9-free, odd4={tot4}; L^op explicitly certified ~ {op_cls}")
    check(len(set(canon_inv)) == 4, "Canonical classes are not pairwise switching-inequivalent!")
    print("  [PASS] Pairwise switching-inequivalence of E1, E2, E3, E4 verified (all 6 pairs distinct invariants!)")
    check(len(all_class_counts) == 4, f"Expected all 4 classes to appear, got {all_class_counts}")
    print(f"  [PASS] Section 2 total ({time.monotonic()-t0:.2f}s): exact 4 H_9-free switching classes certified!")


# ==============================================================================
# SECTION 3: Explicit F_32 Certificates N * N^{-1} = I_34 for All 4 Classes
# ==============================================================================
def run_section3():
    t0 = time.monotonic()
    print("=== SECTION 3: Explicit F_32 Certificates N * N^{-1} = I_34 for All 4 H_9-Free Classes ===")
    ws32 = list(range(17))
    expected_dets = [0x01, 0x1F, 0x05, 0x16]
    rng = random.Random(17333)
    ws_gf = rng.sample(range(1, 65536), 17)
    for (name, _, L_c), exp_d in zip(CANON_MATS, expected_dets):
        N32 = build_N17_f32(L_c, ws32)
        det32, inv32 = f32_det_and_inv(N32)
        check(det32 == exp_d and det32 != 0 and inv32 is not None,
              f"{name}: expected det 0x{exp_d:02x}, got 0x{det32:02x}")
        # Verify ALL 34*34 = 1,156 entries of N * N^{-1} = I_34
        for i in range(34):
            for j in range(34):
                s = 0
                for k in range(34):
                    if N32[i][k] and inv32[k][j]:
                        s ^= f32_mul(N32[i][k], inv32[k][j])
                check(s == (1 if i == j else 0), f"{name}: N*N^-1 != I at ({i},{j})")
        # Direct 48x48 B_{17,L}|_{P_{11,3}} check over F_{2^16}
        dB48 = gf_det(build_B17_113_gf(L_c, ws_gf))
        check(dB48 != 0, f"{name}: 48x48 B17 singular")
        print(f"  [PASS] {name:28s}: F_32 det(N_17)=0x{det32:02x}, all 1,156 entries of N*N^-1=I_34 PASS, "
              f"48x48 B_17 det=0x{dB48:04x}")

    # Sweep 25 random 17-tournaments: verify every one has an H_9-winning quadruple AND nonzero det(N_17)
    for trial in range(25):
        L_r = [[0] * 17 for _ in range(17)]
        for i in range(17):
            for j in range(i + 1, 17):
                if rng.randrange(2):
                    L_r[i][j] = 1
                else:
                    L_r[j][i] = 1
        cols_r = [sum((1 << u) for u in range(17) if L_r[u][w]) for w in range(17)]
        check(full_h9_check_cols(cols_r), f"Random 17-tournament {trial} failed H_9")
        check(gf_det(build_N17_gf(L_r, ws_gf)) != 0, f"Random 17-tournament {trial} singular N_17")
    print(f"  [PASS] 25/25 random 17-tournaments win H_9 and have det(N_17) != 0 ({time.monotonic()-t0:.2f}s)")


def main():
    t_all = time.monotonic()
    run_section0()
    run_section1()
    run_section2()
    run_section3()
    print(f"\nALL SECTIONS PASSED (0 errors, 0 SAT) in {time.monotonic()-t_all:.2f}s!")


if __name__ == "__main__":
    main()
