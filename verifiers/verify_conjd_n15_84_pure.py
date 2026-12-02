#!/usr/bin/env python3
"""
Independent stdlib-only verifier for paper/paper_conjd.tex (Section 5.4, Proposition 5.6):
  Conjecture D at N = 15, (e_1, e_2) = (8, 4) — Complete Closure of ALL of N = 15
  (Zero SAT, Zero New Combinatorics, Single Explicit F_16 Certificate for T_5[C_3^5]).

Pure stdlib Python; exact integer and finite-field mathematical arithmetic over F_{2^16}
and F_16 with strict precision-tracking Laurent series (time.monotonic() is used solely
for runtime logging; no assertions, no SAT solvers, no external packages).

Sections:
  Section 0: Direct 32x32 diagonal-reduction bridge B^{(3)}_{15, L}|_{P_{7, 3}} (symmetry,
             zero diagonal, exact entry-for-entry Seidel-switching invariance across all 15
             singleton switches and random subsets, exact arc-reversal invariance, direct
             45x45 B_{15, L}|_{P_{8, 4}} non-degeneracy check) and strict Laurent ZERO_O /
             unresolved-pivot regression tests.
  Section 1: Exact specialized Laurent checks of the eps^{-8} 1-coalescing identity
             (Proposition 5.6, Step 1) and the two-scale t^{66} factorization matching
             a_r^{-8} a_p^{-50} * (det H_7)^2 * det(B^{(3)}_{12, L|_R}|_{P_{5, 2}}) on
             3 seeded 15-tournaments, PLUS exact eps^{-10} Hermite-Lagrange specialization
             check across ALL 9 winning 4-atom partitions of 12 (Proposition 5.6, Step 1, HL).
  Section 2: Direct verification that T_5[C_3^5] has zero winning triples across all
             C(15, 3) = 455 triples, and random 15-tournament sweep checking winning triple
             existence and nonzero det(B^{(3)}_{15, L}|_{P_{7, 3}}).
  Section 3: Explicit F_16 = F_2[alpha]/(alpha^4 + alpha + 1) evaluation certificate for
             L_*^{(15)} = T_5[C_3^5] at w_u = u (u = 0..14): det = 0xf != 0, full 32x32
             inverse check B * B^{-1} = I_32 across all 1,024 entries, plus direct 45x45
             B_{15, L_*^{(15)}}|_{P_{8, 4}} non-degeneracy check over F_{2^16}.
"""
from itertools import combinations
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
        check(x not in seen and 1 <= x <= 65535, "GF_POLY not primitive")
        seen.add(x)
        GF_EXP[i] = GF_EXP[i + 65535] = x
        GF_LOG[x] = i
        x <<= 1
        if x & 0x10000:
            x ^= GF_POLY
    check(x == 1 and len(seen) == 65535, "GF_POLY failed full-period primitivity check")
    rng = random.Random(15084)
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


# ==============================================================================
# GF(16) = F_2[alpha]/(alpha^4 + alpha + 1) arithmetic with primitivity check
# ==============================================================================
F16_POLY = 0x13
F16_EXP = [0] * 30
F16_LOG = [0] * 16


def _f16_mul_bit(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        if a & 0x10:
            a ^= F16_POLY
        b >>= 1
    return r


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
    for a in range(16):
        for b in range(16):
            tab = 0 if (a == 0 or b == 0) else F16_EXP[F16_LOG[a] + F16_LOG[b]]
            check(tab == _f16_mul_bit(a, b), f"F16 table mismatch at ({a},{b})")


_init_f16()


def f16_mul(a, b):
    return 0 if (a == 0 or b == 0) else F16_EXP[F16_LOG[a] + F16_LOG[b]]


def f16_inv(a):
    check(a != 0, "f16_inv(0)")
    return F16_EXP[15 - F16_LOG[a]]


def f16_pows(a, max_k):
    out = [1]
    for _ in range(max_k):
        out.append(f16_mul(out[-1], a))
    return out


def f16_lag_w(ws):
    n = len(ws)
    out = []
    for i in range(n):
        p = 1
        for j in range(n):
            if i != j:
                p = f16_mul(p, ws[i] ^ ws[j])
        out.append(f16_inv(p))
    return out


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
# Tournament & Matrix builders for N = 15, (8, 4)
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


def build_T5_C3_5():
    L = [[0] * 15 for _ in range(15)]
    for u in range(15):
        for w in range(15):
            if u != w and (u // 3 < w // 3 or (u // 3 == w // 3 and (w - u) % 3 == 1)):
                L[u][w] = 1
    require_tournament(L, 15)
    return L


def build_B3_15_73_gf(L, ws):
    require_tournament(L, 15)
    lam = lag_w(ws)
    pows = [gf_pows(ws[u], 7) for u in range(15)]
    bas = [(a, b) for a in range(8) for b in range(4)]
    M = [[0] * 32 for _ in range(32)]
    for p in range(15):
        for q in range(15):
            if p != q and L[p][q]:
                wd = ws[p] ^ ws[q]
                w3 = gf_mul(gf_mul(wd, wd), wd)
                wt = gf_mul(gf_mul(lam[p], lam[q]), w3)
                for i, (ai, bi) in enumerate(bas):
                    wf = gf_mul(wt, gf_mul(pows[p][ai], pows[q][bi]))
                    for j, (aj, bj) in enumerate(bas):
                        M[i][j] ^= gf_mul(wf, gf_mul(pows[q][aj], pows[p][bj]))
    return M


def build_B3_15_73_f16(L, ws):
    require_tournament(L, 15)
    lam = f16_lag_w(ws)
    pows = [f16_pows(ws[u], 7) for u in range(15)]
    bas = [(a, b) for a in range(8) for b in range(4)]
    M = [[0] * 32 for _ in range(32)]
    for p in range(15):
        for q in range(15):
            if p != q and L[p][q]:
                wd = ws[p] ^ ws[q]
                w3 = f16_mul(f16_mul(wd, wd), wd)
                wt = f16_mul(f16_mul(lam[p], lam[q]), w3)
                for i, (ai, bi) in enumerate(bas):
                    wf = f16_mul(wt, f16_mul(pows[p][ai], pows[q][bi]))
                    for j, (aj, bj) in enumerate(bas):
                        M[i][j] ^= f16_mul(wf, f16_mul(pows[q][aj], pows[p][bj]))
    return M


def build_B15_84_gf(L, ws):
    require_tournament(L, 15)
    lam = lag_w(ws)
    pows = [gf_pows(ws[u], 8) for u in range(15)]
    bas = [(a, b) for a in range(9) for b in range(5)]
    M = [[0] * 45 for _ in range(45)]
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


def build_B3_15_73_l(L, ws, mt=30):
    require_tournament(L, 15)
    lam = lag_w_l(ws, mt)
    pows = [[l_const(1)] for _ in range(15)]
    for u in range(15):
        for _ in range(7):
            pows[u].append(l_mul(pows[u][-1], ws[u], mt))
    bas = [(a, b) for a in range(8) for b in range(4)]
    M = [[l_zero() for _ in range(32)] for _ in range(32)]
    for p in range(15):
        for q in range(15):
            if p != q and L[p][q]:
                wd = l_add(ws[p], ws[q])
                w3 = l_mul(l_mul(wd, wd, mt), wd, mt)
                wt = l_mul(l_mul(lam[p], lam[q], mt), w3, mt)
                for i, (ai, bi) in enumerate(bas):
                    wf = l_mul(wt, l_mul(pows[p][ai], pows[q][bi], mt), mt)
                    for j, (aj, bj) in enumerate(bas):
                        M[i][j] = l_add(M[i][j], l_mul(wf, l_mul(pows[q][aj], pows[p][bj], mt), mt))
    return M


def build_M1_15_gf(L, ws_rem, r_idx, a_v, r_v, rem_verts):
    lam = lag_w(ws_rem)
    pows = [gf_pows(ws_rem[u], 7) for u in range(14)]
    bas = [(a, b) for a in range(7) for b in range(4)]
    M = [[0] * 32 for _ in range(32)]
    for pi in range(14):
        for qi in range(14):
            if pi != qi and L[rem_verts[pi]][rem_verts[qi]]:
                wd = ws_rem[pi] ^ ws_rem[qi]
                w3 = gf_mul(gf_mul(wd, wd), wd)
                wt = gf_mul(gf_mul(lam[pi], lam[qi]), w3)
                for i, (ai, bi) in enumerate(bas):
                    wf = gf_mul(wt, gf_mul(pows[pi][ai], pows[qi][bi]))
                    for j, (aj, bj) in enumerate(bas):
                        M[i][j] ^= gf_mul(wf, gf_mul(pows[qi][aj], pows[pi][bj]))
    wr = ws_rem[r_idx]
    for ui in range(14):
        if ui == r_idx:
            continue
        u = rem_verts[ui]
        if L[u][a_v] ^ L[u][r_v]:
            wd = ws_rem[ui] ^ wr
            w3 = gf_mul(gf_mul(wd, wd), wd)
            l3 = gf_mul(lam[ui], w3)
            for i, (ai, bi) in enumerate(bas):
                fval = gf_mul(pows[ui][ai], pows[r_idx][bi])
                for m in range(4):
                    M[i][28 + m] ^= gf_mul(l3, gf_mul(pows[ui][m], fval))
    for i in range(28):
        for j in range(28, 32):
            M[j][i] = M[i][j]
    return M


def build_M1_15_l(L, ws_rem, r_idx, a_v, r_v, rem_verts, mt=45):
    lam = lag_w_l(ws_rem, mt)
    pows = [[l_const(1)] for _ in range(14)]
    for u in range(14):
        for _ in range(7):
            pows[u].append(l_mul(pows[u][-1], ws_rem[u], mt))
    bas = [(a, b) for a in range(7) for b in range(4)]
    M = [[l_zero() for _ in range(32)] for _ in range(32)]
    for pi in range(14):
        for qi in range(14):
            if pi != qi and L[rem_verts[pi]][rem_verts[qi]]:
                wd = l_add(ws_rem[pi], ws_rem[qi])
                w3 = l_mul(l_mul(wd, wd, mt), wd, mt)
                wt = l_mul(l_mul(lam[pi], lam[qi], mt), w3, mt)
                for i, (ai, bi) in enumerate(bas):
                    wf = l_mul(wt, l_mul(pows[pi][ai], pows[qi][bi], mt), mt)
                    for j, (aj, bj) in enumerate(bas):
                        M[i][j] = l_add(M[i][j], l_mul(wf, l_mul(pows[qi][aj], pows[pi][bj], mt), mt))
    wr = ws_rem[r_idx]
    for ui in range(14):
        if ui == r_idx:
            continue
        u = rem_verts[ui]
        if L[u][a_v] ^ L[u][r_v]:
            wd = l_add(ws_rem[ui], wr)
            w3 = l_mul(l_mul(wd, wd, mt), wd, mt)
            l3 = l_mul(lam[ui], w3, mt)
            for i, (ai, bi) in enumerate(bas):
                fval = l_mul(pows[ui][ai], pows[r_idx][bi], mt)
                for m in range(4):
                    M[i][28 + m] = l_add(M[i][28 + m], l_mul(l3, l_mul(pows[ui][m], fval, mt), mt))
    for i in range(28):
        for j in range(28, 32):
            M[j][i] = M[i][j]
    return M


def build_B3_12_52_gf(L, R_verts, ws_R):
    lam = lag_w(ws_R)
    pows = [gf_pows(ws_R[u], 6) for u in range(12)]
    bas = [(a, b) for a in range(6) for b in range(3)]
    M = [[0] * 18 for _ in range(18)]
    for pi in range(12):
        for qi in range(12):
            if pi != qi and L[R_verts[pi]][R_verts[qi]]:
                wd = ws_R[pi] ^ ws_R[qi]
                w3 = gf_mul(gf_mul(wd, wd), wd)
                wt = gf_mul(gf_mul(lam[pi], lam[qi]), w3)
                for i, (ai, bi) in enumerate(bas):
                    wf = gf_mul(wt, gf_mul(pows[pi][ai], pows[qi][bi]))
                    for j, (aj, bj) in enumerate(bas):
                        M[i][j] ^= gf_mul(wf, gf_mul(pows[qi][aj], pows[pi][bj]))
    return M


def build_H7_gf(L, R_verts, ws_R, r_v, a_v, p_v):
    lam = lag_w(ws_R)
    pows = [gf_pows(ws_R[u], 10) for u in range(12)]
    H = [[0] * 7 for _ in range(7)]
    for ui, u in enumerate(R_verts):
        t1 = L[u][a_v] ^ L[u][r_v]
        tp = L[u][p_v] ^ L[u][r_v]
        lu = lam[ui]
        for i in range(7):
            if t1:
                for m in range(4):
                    H[i][m] ^= gf_mul(lu, pows[ui][i + m])
            if tp:
                for j in range(3):
                    H[i][4 + j] ^= gf_mul(lu, pows[ui][i + j])
    return H


def triple_is_win15(L, a, b, c):
    cnt = [0, 0, 0, 0]
    for u in range(15):
        if u in (a, b, c):
            continue
        cnt[((L[u][a] ^ L[u][b]) << 1) | (L[u][a] ^ L[u][c])] += 1
    cnt.sort()
    return cnt[3] <= 5 and (cnt[0] + cnt[1]) >= 3


# ==============================================================================
# SECTION 0: Bridge, Seidel & Reversal Invariance, Laurent Regressions
# ==============================================================================
def run_section0():
    t0 = time.monotonic()
    print("=== SECTION 0: 32x32 Bridge B^{(3)}_{15, L}|_{P_{7, 3}}, Invariance & Laurent Regressions ===")
    check(l_mul(l_zero(5), l_var(2, 1)) == (7, 7, ()), "ZERO_O * nonzero failed")
    check(l_mul(l_zero(4), l_zero(6)) == (10, 10, ()), "ZERO_O * ZERO_O failed")
    raised = False
    try:
        l_det([[l_zero(2), l_const(1)], [l_var(3, 1), l_const(1)]])
    except RuntimeError:
        raised = True
    check(raised, "l_det did not reject unresolved ZERO_O pivot")
    for bad_e in (0, -1):
        rb = False
        try:
            gf_pow(0, bad_e)
        except RuntimeError:
            rb = True
        check(rb, f"gf_pow(0, {bad_e}) not rejected")

    rng = random.Random(15840)
    L = [[0] * 15 for _ in range(15)]
    for i in range(15):
        for j in range(i + 1, 15):
            if rng.randrange(2):
                L[i][j] = 1
            else:
                L[j][i] = 1
    ws = rng.sample(range(1, 65536), 15)
    B32 = build_B3_15_73_gf(L, ws)
    for i in range(32):
        check(B32[i][i] == 0, f"nonzero diagonal at {i}")
        for j in range(i + 1, 32):
            check(B32[i][j] == B32[j][i], f"not symmetric at ({i},{j})")
    d32 = gf_det(B32)
    d45 = gf_det(build_B15_84_gf(L, ws))
    check(d32 != 0 and d45 != 0, "singular on seeded random 15-tournament")
    for v in range(15):
        check(build_B3_15_73_gf(seidel_switch(L, [v]), ws) == B32, f"singleton switch {v} changed B32")
    for _ in range(5):
        sub = [v for v in range(15) if rng.randrange(2)]
        check(build_B3_15_73_gf(seidel_switch(L, sub), ws) == B32, "random Seidel switch changed B32")
    check(build_B3_15_73_gf(reverse_tournament(L), ws) == B32, "L^op changed B32")
    print(f"  [PASS] 32x32 symmetric/zero-diag (det=0x{d32:04x}), 45x45 B15 (det=0x{d45:04x}), "
          f"all 15 singleton + 5 random Seidel switches + L^op exact equality, Laurent regressions ({time.monotonic()-t0:.2f}s)")


# ==============================================================================
# SECTION 1: Exact Laurent Checks & All 9 Partitions HL (Proposition 5.6, Step 1)
# ==============================================================================
def run_section1():
    t0 = time.monotonic()
    print("=== SECTION 1: Exact Laurent Checks + All 9 Partitions HL (Proposition 5.6, Step 1) ===")
    checked = 0
    for seed in range(1, 20):
        rng = random.Random(1500 + seed)
        L = [[0] * 15 for _ in range(15)]
        for i in range(15):
            for j in range(i + 1, 15):
                if rng.randrange(2):
                    L[i][j] = 1
                else:
                    L[j][i] = 1
        rem_verts = list(range(14))
        R_verts = list(range(12))
        ws_rem = rng.sample(range(1, 65536), 14)
        ws_R = ws_rem[:12]
        alpha, ar, ap = 0x1234, 0x2345, 0x6789
        d_H7 = gf_det(build_H7_gf(L, R_verts, ws_R, 13, 14, 12))
        if d_H7 == 0:
            continue
        # Proposition 5.6, Step 1 (eps^-8 1-coalescing)
        ws15_l = [l_const(w) for w in ws_rem] + [l_add(l_const(ws_rem[13]), l_var(1, alpha))]
        d_B15_l = l_det(build_B3_15_73_l(L, ws15_l, mt=24), mt=24)
        d_M1 = gf_det(build_M1_15_gf(L, ws_rem, 13, 14, 13, rem_verts))
        lam_r = lag_w(ws_rem)[13]
        rhs1 = gf_mul(gf_mul(gf_pow(lam_r, 8), gf_inv(gf_pow(alpha, 8))), d_M1)
        check(d_B15_l[0] == -8 and d_B15_l[2][0] == rhs1, f"Prop 5.6 Step 1 (eps^-8) mismatch on seed {seed}")

        # Proposition 5.6, Step 1 (t^66 two-scale limit) at w_r = a_r t^{-2}, w_p = a_p t^{-1}
        ws_rem_l = [l_const(w) for w in ws_R] + [l_var(-1, ap), l_var(-2, ar)]
        d_M1_l = l_det(build_M1_15_l(L, ws_rem_l, 13, 14, 13, rem_verts, mt=45), mt=45)
        d_B12 = gf_det(build_B3_12_52_gf(L, R_verts, ws_R))
        rhs2 = gf_mul(gf_inv(gf_mul(gf_pow(ar, 8), gf_pow(ap, 50))), gf_mul(gf_mul(d_H7, d_H7), d_B12))
        check(d_M1_l[0] == 66 and d_M1_l[2][0] == rhs2, f"Prop 5.6 Step 1 (t^66) mismatch on seed {seed}")
        print(f"  [PASS] Seed {seed}: Prop 5.6, Step 1 eps^-8 (0x{d_B15_l[2][0]:04x}==0x{rhs1:04x}), "
              f"Prop 5.6, Step 1 t^66 (0x{d_M1_l[2][0]:04x}==0x{rhs2:04x})")
        checked += 1
        if checked == 3:
            break
    check(checked == 3, "Did not find 3 winning seeds")

    # Proposition 5.6, Step 1 (HL): Verify exact eps^-10 Hermite-Lagrange specialization across ALL 9 winning partitions!
    # Atoms coded (t1, tp) in {(0,0),(0,1),(1,0),(1,1)} so A_3 = (1,0) and A_2 = (0,0) are separated by T_1!
    win_parts = [
        (3, 3, 3, 3), (2, 3, 3, 4), (2, 2, 4, 4), (2, 2, 3, 5),
        (1, 3, 4, 4), (1, 3, 3, 5), (1, 2, 4, 5), (0, 4, 4, 4), (0, 3, 4, 5),
    ]
    atom_codes = [(0, 1), (1, 1), (0, 0), (1, 0)]  # A_0, A_1, A_2, A_3 -> T_1 separates A_3=(1,0) from A_2=(0,0)!
    rng = random.Random(15113)
    zs = rng.sample(range(1, 65536), 5)  # z0, z1, z2, z3, w_{u_*}
    ys = rng.sample(range(1, 65536), 12)
    for part in win_parts:
        # Build explicit 2 + 3 + 3 + 3 + 1 cluster packing from Proposition 5.6, Step 1!
        rem = list(part)
        B0 = [3, 2]  # one from A_3, one from A_2
        rem[3] -= 1
        rem[2] -= 1
        # Remove unused vertex u_* from a largest remaining atom
        u_atom = max(range(4), key=lambda k: rem[k])
        rem[u_atom] -= 1
        check(max(rem) <= 3 and sum(rem) == 9, f"packing precondition failed on {part}: {rem}")
        clusters = [B0]
        for _ in range(3):
            top3 = sorted(range(4), key=lambda k: -rem[k])[:3]
            check(all(rem[k] >= 1 for k in top3), f"greedy 3-cluster failed on {part}")
            clusters.append(top3)
            for k in top3:
                rem[k] -= 1
        check(sum(rem) == 0, "leftover vertices in packing")
        # Assign specialization w_u = z_k + eps*y_u for B_k (k=0..3) and w_{u_*} = z_4
        ws_hl = []
        pats_hl = []
        y_idx = 0
        for k, cl in enumerate(clusters):
            for a_id in cl:
                ws_hl.append(l_add(l_const(zs[k]), l_var(1, ys[y_idx])))
                pats_hl.append(atom_codes[a_id])
                y_idx += 1
        ws_hl.append(l_const(zs[4]))
        pats_hl.append(atom_codes[u_atom])
        lam_hl = lag_w_l(ws_hl, mt=20)
        pows_hl = [[l_const(1)] for _ in range(12)]
        for u in range(12):
            for _ in range(10):
                pows_hl[u].append(l_mul(pows_hl[u][-1], ws_hl[u], mt=20))
        H7_l = [[l_zero() for _ in range(7)] for _ in range(7)]
        for u in range(12):
            t1, tp = pats_hl[u]
            lu = lam_hl[u]
            for i in range(7):
                if t1:
                    for m in range(4):
                        H7_l[i][m] = l_add(H7_l[i][m], l_mul(lu, pows_hl[u][i + m], mt=20))
                if tp:
                    for j in range(3):
                        H7_l[i][4 + j] = l_add(H7_l[i][4 + j], l_mul(lu, pows_hl[u][i + j], mt=20))
        d_hl = l_det(H7_l, mt=20)
        check(d_hl[0] == -10 and bool(d_hl[2]), f"HL failed on {part}: val={d_hl[0]}")
    print(f"  [PASS] All 9 winning 4-atom partitions of 12 verified at exact eps^-10 HL pole ({time.monotonic()-t0:.2f}s)")


# ==============================================================================
# SECTION 2 & SECTION 3: T_5[C_3^5] Triple Check + Explicit F_16 Certificate + Sweep
# ==============================================================================
def run_section2_and_3():
    t0 = time.monotonic()
    print("=== SECTION 2 & 3: T_5[C_3^5] Triple Check, Explicit F_16 Certificate B*B^{-1}=I_32 & Sweep ===")
    L_star = build_T5_C3_5()
    win_cnt = sum(1 for a, b, c in combinations(range(15), 3) if triple_is_win15(L_star, a, b, c))
    check(win_cnt == 0, f"T_5[C_3^5] unexpectedly had {win_cnt} winning triples")

    # Explicit F_16 evaluation at w_u = u (u = 0..14)
    ws16 = list(range(15))
    B16 = build_B3_15_73_f16(L_star, ws16)
    det16, inv16 = f16_det_and_inv(B16)
    check(det16 == 0xF and inv16 is not None, f"Expected F_16 det 0xf, got 0x{det16:x}")
    # Verify ALL 32*32 = 1,024 entries of B * B^{-1} = I_32
    for i in range(32):
        for j in range(32):
            s = 0
            for k in range(32):
                if B16[i][k] and inv16[k][j]:
                    s ^= f16_mul(B16[i][k], inv16[k][j])
            check(s == (1 if i == j else 0), f"B * B^-1 != I_32 at ({i},{j})")

    # Direct 45x45 B_{15, L_*}|_{P_{8, 4}} check over F_{2^16}
    rng = random.Random(15843)
    ws_gf = rng.sample(range(1, 65536), 15)
    d45_star = gf_det(build_B15_84_gf(L_star, ws_gf))
    check(d45_star != 0, "45x45 B_{15, L_*}|_{P_{8, 4}} singular on T_5[C_3^5]")
    print(f"  [PASS] T_5[C_3^5]: 0/455 winning triples; F_16 det(B^(3)_15)=0x{det16:x}, "
          f"all 1,024 entries of B*B^-1=I_32 PASS; 45x45 B15 det=0x{d45_star:04x}")

    # Random 15-tournament sweep (25 trials)
    for trial in range(25):
        Lr = [[0] * 15 for _ in range(15)]
        for i in range(15):
            for j in range(i + 1, 15):
                if rng.randrange(2):
                    Lr[i][j] = 1
                else:
                    Lr[j][i] = 1
        check(any(triple_is_win15(Lr, a, b, c) for a, b, c in combinations(range(15), 3)),
              f"random 15-tournament {trial} had no winning triple")
        check(gf_det(build_B3_15_73_gf(Lr, ws_gf)) != 0, f"random 15-tournament {trial} singular B32")
    print(f"  [PASS] 25/25 random 15-tournaments have winning triples and det(B^(3)_15) != 0 ({time.monotonic()-t0:.2f}s)")


def main():
    t_all = time.monotonic()
    run_section0()
    run_section1()
    run_section2_and_3()
    print(f"\nALL SECTIONS PASSED (0 errors, 0 SAT) in {time.monotonic()-t_all:.2f}s!")


if __name__ == "__main__":
    main()
