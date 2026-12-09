r"""
Standalone Pure-Stdlib Verifier for Part I of
PROOF_CONJD_ALL_Q_M3_BLOWUPS_AND_L3_BARRIERS.md:
  Universal Arbitrary-Quotient 3-Module Blowup Theorem at e_2 = 3
  (Conjecture D for ALL Q[M_1, ..., M_{2m}], ALL m >= 2, ALL 2m-tournaments Q,
   ALL M_r in {C_3, T_3}, and ALL tournaments in their Seidel-switching classes),
  proved via Balanced g-Bipartition Parity + Direct Dual-Vandermonde T -> infinity
  Scalings + Multilinear Orientation-Sum Nonvanishing.

Exact sections verified:
  Section 1: Balanced g-Bipartition Parity Lemma (exhaustive on all 64 4-tournaments
             and seeded checks for 2m in {2, 6, 8, 10}).
  Section 2: Exact Laurent-series verification of Direct Dual-Vandermonde Scalings 1 & 2
             (zero positive T-powers, AA support strictly touching A_(0,0), BB support
             strictly touching B_(0,0), and det(M1) == det(M2) != 0 at m = 2, 3, 4).
  Section 3: Finite-field spot checks of all 153 upper-triangular entries and
             det == (1 + sig*tau)^2 of M_inf^{(s=1)} across 5 independent (wA, bB, sig, tau)
             tuples over GF(2^16), plus Kronecker factorization checks at s = 2, 3.
  Section 4: Seidel-switched blowup checks for T_K[C3^K], C_K[C3^K], R_K[mix C3/T3],
             C_K[T3^K]: exhaustive 2^{2s} orientation-sum Pf_lead == 1 + direct D^{(3)}
             checks at m = 2, 3 (N = 12, 18), and direct 54x54 det(D^{(3)}) != 0 witness
             certification at m = 4 (N = 24).
  (Does NOT run the separate scratch diagnostics for N = 12, N = 18 403-leaves, or Part II.)

Constraints enforced:
  - Pure Python 3 stdlib only (no third-party packages, no SAT solvers)
  - ZERO floats, ZERO '/' or '//' division operators, ZERO assert statements
  - Exact GF(2^16) arithmetic (primitive x^16 + x^12 + x^3 + x + 1) and exact
    half-integer-exponent Laurent polynomial arithmetic over GF(2^16)[T^{1/2}, T^{-1/2}].

Usage:
  OMP_NUM_THREADS=1 python3 -B -O -W error neon/harborth/verify_conjd_all_q_m3_blowups_pure.py
"""

import itertools
import random
import time


def fail(msg):
    raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def fmt_elapsed_ns(ns):
    ms, _ = divmod(ns, 1000000)
    sec, rem = divmod(ms, 1000)
    return f"{sec}.{rem:03d}s"


# ==============================================================================
# 0. EXACT FINITE FIELD GF(2^16)
# ==============================================================================

GF16_POLY = 0x1100B
GF16_ORD = 65535
GF16_EXP = [0] * (2 * GF16_ORD)
GF16_LOG = [0] * 65536


def _init_gf16():
    x = 1
    seen = set()
    for i in range(GF16_ORD):
        if x == 0 or x in seen:
            fail(f"GF(2^16) generator cycle broken at {i}")
        seen.add(x)
        GF16_EXP[i] = x
        GF16_EXP[i + GF16_ORD] = x
        GF16_LOG[x] = i
        x <<= 1
        if x & 0x10000:
            x ^= GF16_POLY
    if x != 1 or len(seen) != GF16_ORD:
        fail("GF(2^16) initialization failed")


_init_gf16()


def fmul(a, b):
    if a == 0 or b == 0:
        return 0
    return GF16_EXP[GF16_LOG[a] + GF16_LOG[b]]


def finv(a):
    if a == 0:
        fail("GF(2^16) inverse of zero")
    return GF16_EXP[GF16_ORD - GF16_LOG[a]]


def fpow(a, e):
    if e < 0:
        fail("Negative exponent in fpow")
    if e == 0:
        return 1
    if a == 0:
        return 0
    _, rem = divmod(GF16_LOG[a] * e, GF16_ORD)
    return GF16_EXP[rem]


def fsqrt(a):
    return fpow(a, 32768)


def fdet(mat):
    n = len(mat)
    A = [row[:] for row in mat]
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
        det = fmul(det, pv)
        inv = finv(pv)
        pc = A[c]
        for r in range(c + 1, n):
            v = A[r][c]
            if v:
                fac = fmul(v, inv)
                ar = A[r]
                for j in range(c, n):
                    if pc[j]:
                        ar[j] ^= fmul(fac, pc[j])
    return det


def fmat_mul(A, B):
    n = len(A)
    C = [[0] * n for _ in range(n)]
    for i in range(n):
        ai = A[i]
        ci = C[i]
        for k in range(n):
            aik = ai[k]
            if aik:
                bk = B[k]
                for j in range(n):
                    if bk[j]:
                        ci[j] ^= fmul(aik, bk[j])
    return C


def fmat_inv(A):
    n = len(A)
    M = [A[i][:] + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = -1
        for r in range(c, n):
            if M[r][c]:
                piv = r
                break
        if piv == -1:
            fail("Singular matrix in fmat_inv")
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
        inv = finv(M[c][c])
        mc = M[c]
        for j in range(c, 2 * n):
            if mc[j]:
                mc[j] = fmul(mc[j], inv)
        for r in range(n):
            if r != c and M[r][c]:
                fac = M[r][c]
                mr = M[r]
                for j in range(c, 2 * n):
                    if mc[j]:
                        mr[j] ^= fmul(fac, mc[j])
    return [row[n:] for row in M]


def fmat_tr(A):
    n = len(A)
    return [[A[j][i] for j in range(n)] for i in range(n)]


# ==============================================================================
# EXACT HALF-EXPONENT LAURENT POLYNOMIALS OVER GF(2^16)[T^{1/2}, T^{-1/2}]
# ==============================================================================


def lp_add(a, b):
    res = dict(a)
    for k, v in b.items():
        nv = res.get(k, 0) ^ v
        if nv:
            res[k] = nv
        elif k in res:
            del res[k]
    return res


def lp_mul(a, b):
    res = {}
    for k1, v1 in a.items():
        for k2, v2 in b.items():
            k = k1 + k2
            nv = res.get(k, 0) ^ fmul(v1, v2)
            if nv:
                res[k] = nv
            elif k in res:
                del res[k]
    return res


def lp_scale_T(a, shift_half):
    return {k + shift_half: v for k, v in a.items()}


def lp_max_exp(a):
    return max(a.keys()) if a else -1000000


# ==============================================================================
# TOURNAMENT & BLOWUP HELPERS
# ==============================================================================


def det_f2_bits(rows_bits, k):
    R = rows_bits[:]
    for c in range(k):
        piv = -1
        for i in range(c, k):
            if (R[i] >> c) & 1:
                piv = i
                break
        if piv == -1:
            return 0
        if piv != c:
            R[c], R[piv] = R[piv], R[c]
        rc = R[c]
        for i in range(c + 1, k):
            if (R[i] >> c) & 1:
                R[i] ^= rc
    return 1


def g_bipart_f2(Q, VA, VB):
    k = len(VA)
    M1 = [0] * k
    M2 = [0] * k
    for i, a in enumerate(VA):
        bits = 0
        qa = Q[a]
        for j, b in enumerate(VB):
            if qa[b]:
                bits |= 1 << j
        M1[i] = bits
    for i, b in enumerate(VB):
        bits = 0
        qb = Q[b]
        for j, a in enumerate(VA):
            if qb[a]:
                bits |= 1 << j
        M2[i] = bits
    return det_f2_bits(M1, k) ^ det_f2_bits(M2, k)


def make_Q_M3_blowup(Q, mod_kinds):
    K = len(Q)
    N = 3 * K
    L = [[0] * N for _ in range(N)]
    C3 = [[0, 1, 0], [0, 0, 1], [1, 0, 0]]
    T3 = [[0, 1, 1], [0, 0, 1], [0, 0, 0]]
    for bi in range(K):
        M = C3 if mod_kinds[bi] == "C3" else T3
        for x in range(3):
            for y in range(3):
                L[3 * bi + x][3 * bi + y] = M[x][y]
        for bj in range(K):
            if bi != bj:
                bit = Q[bi][bj]
                for x in range(3):
                    for y in range(3):
                        L[3 * bi + x][3 * bj + y] = bit
    return L


def seidel_switch(L, S_set):
    N = len(L)
    res = [[0] * N for _ in range(N)]
    for u in range(N):
        iu = 1 if u in S_set else 0
        for v in range(N):
            if u != v:
                iv = 1 if v in S_set else 0
                res[u][v] = L[u][v] ^ iu ^ iv
    return res


def build_D3_eval(Delta_AB, dA, dB, sig_v, tau_v, w6):
    s = len(sig_v)
    w_pows = [[1, w, fmul(w, w)] for w in w6]
    d3_mat = [[fpow(w6[i] ^ w6[j], 3) if i != j else 0 for j in range(6)] for i in range(6)]
    tot = 18 * s
    M = [[0] * tot for _ in range(tot)]

    def add_blk(k1, k2, mat_s):
        d3 = d3_mat[k1][k2]
        wp2 = w_pows[k2]
        wp1 = w_pows[k1]
        o1 = 3 * s * k1
        o2 = 3 * s * k2
        for t1 in range(s):
            for t2 in range(s):
                c = mat_s[t1][t2]
                if c:
                    b1 = o1 + 3 * t1
                    b2 = o2 + 3 * t2
                    for m1 in range(3):
                        tv = fmul(fmul(c, d3), wp2[m1])
                        for m2 in range(3):
                            val = fmul(tv, wp1[m2])
                            M[b1 + m1][b2 + m2] = val
                            M[b2 + m2][b1 + m1] = val

    for i in range(3):
        for j in range(3):
            add_blk(i, 3 + j, Delta_AB)
    for i in range(3):
        for j in range(i + 1, 3):
            mat = [row[:] for row in dA[(i, j)]]
            for t in range(s):
                mat[t][t] ^= sig_v[t]
            add_blk(i, j, mat)
    for i in range(3):
        for j in range(i + 1, 3):
            mat = [row[:] for row in dB[(i, j)]]
            for t in range(s):
                mat[t][t] ^= tau_v[t]
            add_blk(3 + i, 3 + j, mat)
    return M


def build_monomial_dual_vandermonde_D_tr(Delta_AB, dA_full, dB_full, wA, bB):
    """
    Build the exact Laurent matrix D_tr(T) in the DIRECT Dual-Vandermonde monomial basis
    (NO Lagrange basis needed!):
      - A indexed by (a, m1, t): pole transformed by R_i^{-T}, monomial Y^{m1} (m1 in 0..2),
        where R_i = [[w_0^2, w_1^2, w_2^2], [w_0, w_1, w_2], [1, 1, 1]].
      - B indexed by (b, j*, t): reversed monomial Y^{2-b} (b in 0..2), pole transformed by
        B_j = R_j^{-T} diag(b_j^{-3}), where R_j = [[1, 1, 1], [b_0, b_1, b_2], [b_0^2, b_1^2, b_2^2]].
    """
    s = len(Delta_AB)
    N9 = 9 * s
    N18 = 18 * s

    R_i = [[fmul(w, w) for w in wA], wA[:], [1, 1, 1]]
    R_i_invT = fmat_tr(fmat_inv(R_i))
    R_j = [[1, 1, 1], bB[:], [fmul(b, b) for b in bB]]
    R_j_invT = fmat_tr(fmat_inv(R_j))
    B_j_mat = [[fmul(R_j_invT[r][j], finv(fpow(bB[j], 3))) for j in range(3)] for r in range(3)]

    wA_p = [[1, w, fmul(w, w)] for w in wA]
    bB_p = [[1, b, fmul(b, b)] for b in bB]

    # Build raw monomial D_orig(T) indexed as:
    #   A: (i, m1, t) -> (3*i + m1)*s + t
    #   B: (b, j, t)  -> N9 + (3*b + j)*s + t  (where B monomial exponent is 2 - b)
    D_orig = [[{} for _ in range(N18)] for _ in range(N18)]

    # Cross block C: A(i, m1, t1) x B(b, j, t2):
    #   (wA[i] + T*bB[j])^3 * (T*bB[j])^{m1} * wA[i]^{2-b} * Delta_AB[t1][t2]
    for i in range(3):
        for j in range(3):
            p = {0: wA[i], 2: bB[j]}
            p3 = lp_mul(lp_mul(p, p), p)
            for m1 in range(3):
                # multiply by T^{m1} * bB[j]^{m1}
                bm1 = bB_p[j][m1]
                p3_m = {e + 2 * m1: fmul(v, bm1) for e, v in p3.items()}
                for b in range(3):
                    wb = wA_p[i][2 - b]
                    p_cell = {e: fmul(v, wb) for e, v in p3_m.items()}
                    for t1 in range(s):
                        for t2 in range(s):
                            if Delta_AB[t1][t2]:
                                r = (3 * i + m1) * s + t1
                                c = N9 + (3 * b + j) * s + t2
                                D_orig[r][c] = p_cell
                                D_orig[c][r] = p_cell

    # AA block: A(i1, m1, t1) x A(i2, m2, t2):
    #   (wA[i1] + wA[i2])^3 * wA[i2]^{m1} * wA[i1]^{m2} * dA_full[(i1, i2)][t1][t2]
    for i1 in range(3):
        for i2 in range(3):
            if i1 == i2:
                continue
            w3 = fpow(wA[i1] ^ wA[i2], 3)
            M12 = dA_full[(i1, i2)]
            for m1 in range(3):
                for m2 in range(3):
                    cf = fmul(w3, fmul(wA_p[i2][m1], wA_p[i1][m2]))
                    for t1 in range(s):
                        for t2 in range(s):
                            val = fmul(cf, M12[t1][t2])
                            if val:
                                D_orig[(3 * i1 + m1) * s + t1][(3 * i2 + m2) * s + t2] = {0: val}

    # BB block: B(b1, j1, t1) x B(b2, j2, t2):
    #   (T*bB[j1] + T*bB[j2])^3 * (T*bB[j2])^{2-b1} * (T*bB[j1])^{2-b2} * dB_full[(j1, j2)][t1][t2]
    for j1 in range(3):
        for j2 in range(3):
            if j1 == j2:
                continue
            b3 = fpow(bB[j1] ^ bB[j2], 3)
            M12 = dB_full[(j1, j2)]
            for b1 in range(3):
                for b2 in range(3):
                    exp_half = 2 * (7 - b1 - b2)
                    cf = fmul(b3, fmul(bB_p[j2][2 - b1], bB_p[j1][2 - b2]))
                    for t1 in range(s):
                        for t2 in range(s):
                            val = fmul(cf, M12[t1][t2])
                            if val:
                                D_orig[N9 + (3 * b1 + j1) * s + t1][N9 + (3 * b2 + j2) * s + t2] = {exp_half: val}

    # Apply block congruence P = diag(R_i^{-T} x I_3 x I_s, I_3 x B_j_mat x I_s)
    # Build 9x9 TA (acts on (i, m1) -> (a, m1)) and TB (acts on (b, j) -> (b, j*))
    TA = [[0] * 9 for _ in range(9)]
    TB = [[0] * 9 for _ in range(9)]
    for a in range(3):
        for i in range(3):
            for m1 in range(3):
                TA[3 * a + m1][3 * i + m1] = R_i_invT[a][i]
    for b in range(3):
        for jstar in range(3):
            for j in range(3):
                TB[3 * b + jstar][3 * b + j] = B_j_mat[jstar][j]

    tmp = [[{} for _ in range(N18)] for _ in range(N18)]
    for p1 in range(9):
        for p2 in range(9):
            ca = TA[p1][p2]
            cb = TB[p1][p2]
            if ca:
                for t in range(s):
                    r = p1 * s + t
                    k = p2 * s + t
                    for c in range(N18):
                        if D_orig[k][c]:
                            tmp[r][c] = lp_add(tmp[r][c], {e: fmul(v, ca) for e, v in D_orig[k][c].items()})
            if cb:
                for t in range(s):
                    r = N9 + p1 * s + t
                    k = N9 + p2 * s + t
                    for c in range(N18):
                        if D_orig[k][c]:
                            tmp[r][c] = lp_add(tmp[r][c], {e: fmul(v, cb) for e, v in D_orig[k][c].items()})

    D_tr = [[{} for _ in range(N18)] for _ in range(N18)]
    for p1 in range(9):
        for p2 in range(9):
            ca = TA[p1][p2]
            cb = TB[p1][p2]
            if ca:
                for t in range(s):
                    c = p1 * s + t
                    k = p2 * s + t
                    for r in range(N18):
                        if tmp[r][k]:
                            D_tr[r][c] = lp_add(D_tr[r][c], {e: fmul(v, ca) for e, v in tmp[r][k].items()})
            if cb:
                for t in range(s):
                    c = N9 + p1 * s + t
                    k = N9 + p2 * s + t
                    for r in range(N18):
                        if tmp[r][k]:
                            D_tr[r][c] = lp_add(D_tr[r][c], {e: fmul(v, cb) for e, v in tmp[r][k].items()})
    return D_tr


def apply_monomial_scaling(D_tr, s, alpha_fn):
    """
    Scale A(a, m1, t) by T^{alpha(a, m1) - m1} (half-exp = alpha_half - 2*m1)
    and B(b, j*, t) by T^{-3 - alpha(b, j*)} (half-exp = -6 - alpha_half).
    Total determinant scaling exponent = -72 * s!
    """
    N9 = 9 * s
    N18 = 18 * s
    sh = [0] * N18
    for a in range(3):
        for m1 in range(3):
            ah = alpha_fn(a, m1)
            for t in range(s):
                sh[(3 * a + m1) * s + t] = ah - 2 * m1
                sh[N9 + (3 * a + m1) * s + t] = -6 - ah
    if sum(sh) != -72 * s:
        fail(f"Expected total half-exponent sum {-72 * s}, got {sum(sh)}")

    max_e = -1000000
    M_inf = [[0] * N18 for _ in range(N18)]
    aa_nz_blocks = set()
    bb_nz_blocks = set()
    for r in range(N18):
        for c in range(N18):
            lp = lp_scale_T(D_tr[r][c], sh[r] + sh[c])
            me = lp_max_exp(lp)
            if me > max_e:
                max_e = me
            v0 = lp.get(0, 0)
            M_inf[r][c] = v0
            if v0:
                if r < N9 and c < N9:
                    b1, _ = divmod(r, s)
                    b2, _ = divmod(c, s)
                    aa_nz_blocks.add((b1, b2))
                elif r >= N9 and c >= N9:
                    b1, _ = divmod(r - N9, s)
                    b2, _ = divmod(c - N9, s)
                    bb_nz_blocks.add((b1, b2))
    return max_e, M_inf, aa_nz_blocks, bb_nz_blocks


# ==============================================================================
# SECTION 1: BALANCED g-BIPARTITION PARITY LEMMA
# ==============================================================================


def run_section_1():
    print("[Section 1] Balanced g-Bipartition Parity Lemma (sum g_Q(A,B) == 1 mod 2)...")
    rng = random.Random(20260101)
    for m, n_test in [(1, 1), (2, 64), (3, 60), (4, 25), (5, 8)]:
        K = 2 * m
        min_cnt = 1000000
        for idx in range(n_test):
            if m == 2:
                Q = [[0] * 4 for _ in range(4)]
                pairs = [(i, j) for i in range(4) for j in range(i + 1, 4)]
                for b, (i, j) in enumerate(pairs):
                    if (idx >> b) & 1:
                        Q[i][j] = 1
                    else:
                        Q[j][i] = 1
            else:
                Q = [[0] * K for _ in range(K)]
                for i in range(K):
                    for j in range(i + 1, K):
                        bit = 1 if idx == 0 else rng.randint(0, 1)
                        Q[i][j] = bit
                        Q[j][i] = 1 - bit
            cnt = 0
            for comb in itertools.combinations(range(K), m):
                if comb[0] != 0:
                    break
                vb = [v for v in range(K) if v not in comb]
                if g_bipart_f2(Q, comb, vb):
                    cnt += 1
            if (cnt & 1) != 1:
                fail(f"Parity failed at 2m={K}, idx={idx}: cnt={cnt}")
            if cnt < min_cnt:
                min_cnt = cnt
        print(f"  PASS 2m={K:2d} ({n_test:2d} tournaments): all odd, min_cnt={min_cnt}")


# ==============================================================================
# SECTION 2: DIRECT DUAL-VANDERMONDE SCALINGS 1 & 2 (NO LAGRANGE BASIS!)
# ==============================================================================


def run_section_2():
    print("\n[Section 2] Direct Dual-Vandermonde Scalings 1 & 2 (Zero Positive T Powers, Rank <= 2 Isolation)...")
    rng = random.Random(20260202)
    wA = [rng.randint(1, 65535) for _ in range(3)]
    bB = [rng.randint(1, 65535) for _ in range(3)]
    while len(set(wA)) < 3 or len(set(bB)) < 3:
        wA = [rng.randint(1, 65535) for _ in range(3)]
        bB = [rng.randint(1, 65535) for _ in range(3)]

    for m in (2, 3, 4):
        K = 2 * m
        s = m - 1
        Q = [[0] * K for _ in range(K)]
        for i in range(K):
            for j in range(i + 1, K):
                bit = rng.randint(0, 1)
                Q[i][j] = bit
                Q[j][i] = 1 - bit
        VA = VB = None
        for comb in itertools.combinations(range(K), m):
            if comb[0] != 0:
                break
            vb = [v for v in range(K) if v not in comb]
            if g_bipart_f2(Q, comb, vb):
                VA, VB = list(comb), vb
                break
        if VA is None:
            fail(f"No g=1 bipartition found at 2m={K}")

        mod_kinds = ["C3" if (i & 1) == 0 else "T3" for i in range(K)]
        L = make_Q_M3_blowup(Q, mod_kinds)
        Delta_AB = [
            [Q[VB[t2]][VA[t1]] ^ Q[VB[t2]][VA[0]] ^ Q[VB[0]][VA[t1]] ^ Q[VB[0]][VA[0]] for t2 in range(1, m)]
            for t1 in range(1, m)
        ]
        if fdet(Delta_AB) != 1:
            fail("Delta_AB not invertible")

        A_bl = [[3 * VA[t] + i for t in range(m)] for i in range(3)]
        B_bl = [[3 * VB[t] + j for t in range(m)] for j in range(3)]
        sig = [rng.randint(1, 65535) for _ in range(s)]
        tau = [rng.randint(1, 65535) for _ in range(s)]
        dA_full = {}
        dB_full = {}
        for i in range(3):
            for j in range(3):
                if i == j:
                    continue
                r1, D1 = A_bl[i][0], A_bl[i][1:]
                r2, D2 = A_bl[j][0], A_bl[j][1:]
                matA = [[L[D2[t2]][D1[t1]] ^ L[D2[t2]][r1] ^ L[r2][D1[t1]] ^ L[r2][r1] for t2 in range(s)] for t1 in range(s)]
                r1, D1 = B_bl[i][0], B_bl[i][1:]
                r2, D2 = B_bl[j][0], B_bl[j][1:]
                matB = [[L[D2[t2]][D1[t1]] ^ L[D2[t2]][r1] ^ L[r2][D1[t1]] ^ L[r2][r1] for t2 in range(s)] for t1 in range(s)]
                for t in range(s):
                    matA[t][t] ^= sig[t]
                    matB[t][t] ^= tau[t]
                dA_full[(i, j)] = matA
                dB_full[(i, j)] = matB

        D_tr = build_monomial_dual_vandermonde_D_tr(Delta_AB, dA_full, dB_full, wA, bB)

        # Scaling 1: alpha_half(0, m1) = +1, alpha_half(a>0, 0) = -1, alpha_half(a>0, m1>0) = 0
        me1, M1, aa1, _ = apply_monomial_scaling(D_tr, s, lambda a, m1: 1 if a == 0 else (-1 if m1 == 0 else 0))
        if me1 > 0:
            fail(f"Scaling 1 positive T power {me1} at m={m}")
        if not all(b1 == 0 or b2 == 0 for (b1, b2) in aa1):
            fail(f"Scaling 1 AA support leaked outside A_(0,0) at m={m}: {sorted(aa1)}")
        if (0, 0) in aa1:
            fail(f"Scaling 1 AA_(0,0)x(0,0) nonzero at m={m}")

        # Scaling 2: alpha_half(a, 0) = 0, alpha_half(0, m1>0) = +2, alpha_half(a>0, m1>0) = +1
        me2, M2, _, bb2 = apply_monomial_scaling(D_tr, s, lambda a, m1: 0 if m1 == 0 else (2 if a == 0 else 1))
        if me2 > 0:
            fail(f"Scaling 2 positive T power {me2} at m={m}")
        if not all(b1 == 0 or b2 == 0 for (b1, b2) in bb2):
            fail(f"Scaling 2 BB support leaked outside B_(0,0) at m={m}: {sorted(bb2)}")
        if (0, 0) in bb2:
            fail(f"Scaling 2 BB_(0,0)x(0,0) nonzero at m={m}")

        det1 = fdet(M1)
        det2 = fdet(M2)
        if det1 != det2 or det1 == 0:
            fail(f"det(M1)={hex(det1)} != det(M2)={hex(det2)} at m={m}")
        print(
            f"  PASS m={m} (s={s}, Q=rand_{K}, mixed C3/T3): max_exp=(0, 0), "
            f"AA_supp={sorted(aa1)}, BB_supp={sorted(bb2)}, det1==det2=={hex(det1)}"
        )


# ==============================================================================
# SECTION 3: EXACT s=1 18x18 -> 6x6 SYMBOLIC ENTRY & KRONECKER IDENTITY
# ==============================================================================


def run_section_3():
    print("\n[Section 3] Exact s=1 18x18 -> 6x6 Entries & Kronecker Top-Coefficient Identity...")
    rng = random.Random(20260303)
    for tr in range(5):
        wA = [rng.randint(1, 65535) for _ in range(3)]
        bB = [rng.randint(1, 65535) for _ in range(3)]
        while len(set(wA)) < 3 or len(set(bB)) < 3:
            wA = [rng.randint(1, 65535) for _ in range(3)]
            bB = [rng.randint(1, 65535) for _ in range(3)]
        sig_v = rng.randint(1, 65535)
        tau_v = rng.randint(1, 65535)
        dA_1 = {(i, j): [[sig_v]] for i in range(3) for j in range(3) if i != j}
        dB_1 = {(i, j): [[tau_v]] for i in range(3) for j in range(3) if i != j}
        D_tr = build_monomial_dual_vandermonde_D_tr([[1]], dA_1, dB_1, wA, bB)
        me1, M1, _, _ = apply_monomial_scaling(D_tr, 1, lambda a, m1: 1 if a == 0 else (-1 if m1 == 0 else 0))
        if me1 > 0:
            fail("s=1 max_exp > 0")
        e1A = wA[0] ^ wA[1] ^ wA[2]
        ib = [finv(x) for x in bB]
        e1Bi = ib[0] ^ ib[1] ^ ib[2]
        e2Bi = fmul(ib[0], ib[1]) ^ fmul(ib[0], ib[2]) ^ fmul(ib[1], ib[2])

        # Exact expected nonzero entries of M_inf^{(s=1)}(sig, tau)
        exp_AA = {(0, 1): sig_v, (0, 3): sig_v, (0, 6): fmul(e1A, sig_v)}
        exp_AB = {(k, k): 1 for k in range(9)}
        exp_AB[(1, 3)] = 1
        exp_AB[(0, 3)] = e1Bi
        exp_BB = {
            (0, 1): tau_v,
            (0, 3): tau_v,
            (0, 2): fmul(e1Bi, tau_v),
            (1, 2): fmul(e2Bi, tau_v),
            (1, 3): fmul(e1Bi, tau_v),
        }
        for r in range(9):
            for c in range(r + 1, 9):
                if M1[r][c] != exp_AA.get((r, c), 0):
                    fail(f"AA({r},{c}) mismatch: got {hex(M1[r][c])}, exp {hex(exp_AA.get((r, c), 0))}")
                if M1[9 + r][9 + c] != exp_BB.get((r, c), 0):
                    fail(f"BB({r},{c}) mismatch: got {hex(M1[9+r][9+c])}, exp {hex(exp_BB.get((r, c), 0))}")
            for c in range(9):
                if M1[r][9 + c] != exp_AB.get((r, c), 0):
                    fail(f"AB({r},{c}) mismatch: got {hex(M1[r][9+c])}, exp {hex(exp_AB.get((r, c), 0))}")

        d_got = fdet(M1)
        d_exp = fpow(1 ^ fmul(sig_v, tau_v), 2)
        if d_got != d_exp:
            fail(f"s=1 det mismatch: {hex(d_got)} != {hex(d_exp)}")
    print("  PASS 5/5 independent (wA, bB, sig, tau) tuples: ALL 153 upper-tri entries of M_inf^{(s=1)} match closed-form & det == (1 + sig*tau)^2!")

    # Kronecker verification at s = 2 and s = 3 (M_AA = M_BB = 0):
    wA = [rng.randint(1, 65535) for _ in range(3)]
    bB = [rng.randint(1, 65535) for _ in range(3)]
    for s, Delta in [
        (2, [[1, 1], [0, 1]]),
        (3, [[1, 1, 0], [0, 1, 1], [1, 1, 1]]),
    ]:
        sv = [rng.randint(1, 65535) for _ in range(s)]
        tv = [rng.randint(1, 65535) for _ in range(s)]
        Smat = [[sv[i] if i == j else 0 for j in range(s)] for i in range(s)]
        Tmat = [[tv[i] if i == j else 0 for j in range(s)] for i in range(s)]
        dA_d = {(i, j): Smat for i in range(3) for j in range(3) if i != j}
        dB_d = {(i, j): Tmat for i in range(3) for j in range(3) if i != j}
        D_tr = build_monomial_dual_vandermonde_D_tr(Delta, dA_d, dB_d, wA, bB)
        _, M_inf, _, _ = apply_monomial_scaling(D_tr, s, lambda a, m1: 1 if a == 0 else (-1 if m1 == 0 else 0))
        d_got = fdet(M_inf)
        Dinv = fmat_inv(Delta)
        DinvT = fmat_tr(Dinv)
        K_s = fmat_mul(fmat_mul(Smat, DinvT), fmat_mul(Tmat, Dinv))
        for i in range(s):
            K_s[i][i] ^= 1
        d_exp = fpow(fdet(K_s), 2)
        if d_got != d_exp:
            fail(f"Kronecker mismatch at s={s}: {hex(d_got)} != {hex(d_exp)}")
        print(f"  PASS Kronecker identity at s={s}: det(M_inf|_{{M_AA=M_BB=0}}) == det(I_s + S Delta^-T T Delta^-1)^2 == {hex(d_got)}")


# ==============================================================================
# SECTION 4: FULL ORIENTATION-SUM PARITY & DIRECT D^{(3)} NON-SINGULARITY
# ==============================================================================


def run_section_4():
    print("\n[Section 4] Orientation-Sum Parity (sum Pf_lead == 1) & Direct det(D^{(3)}) != 0 Across Diverse Q[M_1,...,M_{2m}]...")
    rng = random.Random(20260404)
    wA = [rng.randint(1, 65535) for _ in range(3)]
    bB = [rng.randint(1, 65535) for _ in range(3)]
    wB_gen = [rng.randint(1, 65535) for _ in range(3)]
    while len(set(wA + bB)) < 6 or len(set(wA + wB_gen)) < 6:
        wA = [rng.randint(1, 65535) for _ in range(3)]
        bB = [rng.randint(1, 65535) for _ in range(3)]
        wB_gen = [rng.randint(1, 65535) for _ in range(3)]

    cases = []
    for m in (2, 3, 4):
        K = 2 * m
        Tm = [[1 if j > i else 0 for j in range(K)] for i in range(K)]
        Cm = [[1 if (i != j and (((j - i) % K) < m or (((j - i) % K) == m and i < j))) else 0 for j in range(K)] for i in range(K)]
        Rm = [[0] * K for _ in range(K)]
        for i in range(K):
            for j in range(i + 1, K):
                b = rng.randint(0, 1)
                Rm[i][j] = b
                Rm[j][i] = 1 - b
        cases.append((f"T_{K}[C3^{K}]", m, Tm, ["C3"] * K))
        cases.append((f"C_{K}[C3^{K}]", m, Cm, ["C3"] * K))
        cases.append((f"R_{K}[mix C3/T3]", m, Rm, ["C3" if (i & 1) == 0 else "T3" for i in range(K)]))
        cases.append((f"C_{K}[T3^{K}]", m, Cm, ["T3"] * K))

    for name, m, Q, mod_kinds in cases:
        K = 2 * m
        s = m - 1
        VA = VB = None
        for comb in itertools.combinations(range(K), m):
            if comb[0] != 0:
                break
            vb = [v for v in range(K) if v not in comb]
            if g_bipart_f2(Q, comb, vb):
                VA, VB = list(comb), vb
                break
        if VA is None:
            fail(f"No g=1 bipartition on {name}")
        L = make_Q_M3_blowup(Q, mod_kinds)
        # Apply a random Seidel switching to verify full Seidel-class invariance too!
        S_sw = {v for v in range(3 * K) if rng.randint(0, 1)}
        L_sw = seidel_switch(L, S_sw)
        Delta_AB = [
            [Q[VB[t2]][VA[t1]] ^ Q[VB[t2]][VA[0]] ^ Q[VB[0]][VA[t1]] ^ Q[VB[0]][VA[0]] for t2 in range(1, m)]
            for t1 in range(1, m)
        ]
        A_bl = [[3 * VA[t] + i for t in range(m)] for i in range(3)]
        B_bl = [[3 * VB[t] + j for t in range(m)] for j in range(3)]
        dA_base = {}
        dB_base = {}
        for i in range(3):
            for j in range(3):
                if i == j:
                    continue
                r1, D1 = A_bl[i][0], A_bl[i][1:]
                r2, D2 = A_bl[j][0], A_bl[j][1:]
                dA_base[(i, j)] = [[L_sw[D2[t2]][D1[t1]] ^ L_sw[D2[t2]][r1] ^ L_sw[r2][D1[t1]] ^ L_sw[r2][r1] for t2 in range(s)] for t1 in range(s)]
                r1, D1 = B_bl[i][0], B_bl[i][1:]
                r2, D2 = B_bl[j][0], B_bl[j][1:]
                dB_base[(i, j)] = [[L_sw[D2[t2]][D1[t1]] ^ L_sw[D2[t2]][r1] ^ L_sw[r2][D1[t1]] ^ L_sw[r2][r1] for t2 in range(s)] for t1 in range(s)]

        # For m <= 3 (2^{2s} <= 16), sum Pf_lead over ALL 2^{2s} orientations and check == 1!
        # For m == 4 (64 orientations), find a winning orientation and verify direct det(D^{(3)}) != 0!
        if m <= 3:
            xor_pf = 0
            nz_d3 = 0
            for mask in range(1 << (2 * s)):
                sv = [(mask >> t) & 1 for t in range(s)]
                tv = [(mask >> (s + t)) & 1 for t in range(s)]
                dA_cur = {}
                dB_cur = {}
                for i in range(3):
                    for j in range(3):
                        if i == j:
                            continue
                        mA = [row[:] for row in dA_base[(i, j)]]
                        mB = [row[:] for row in dB_base[(i, j)]]
                        for t in range(s):
                            mA[t][t] ^= sv[t]
                            mB[t][t] ^= tv[t]
                        dA_cur[(i, j)] = mA
                        dB_cur[(i, j)] = mB
                D_tr = build_monomial_dual_vandermonde_D_tr(Delta_AB, dA_cur, dB_cur, wA, bB)
                _, M_inf, _, _ = apply_monomial_scaling(D_tr, s, lambda a, m1: 1 if a == 0 else (-1 if m1 == 0 else 0))
                xor_pf ^= fsqrt(fdet(M_inf))
                dA_up = {(i, j): dA_base[(i, j)] for i in range(3) for j in range(i + 1, 3)}
                dB_up = {(i, j): dB_base[(i, j)] for i in range(3) for j in range(i + 1, 3)}
                if fdet(build_D3_eval(Delta_AB, dA_up, dB_up, sv, tv, wA + wB_gen)) != 0:
                    nz_d3 += 1
            if xor_pf != 1 or nz_d3 == 0:
                fail(f"{name}: xor_pf={hex(xor_pf)} (expected 0x1), nz_d3={nz_d3}")
            print(f"  PASS {name:16s} (Seidel-switched, N={3*K:2d}): sum_{{2^{{2s}}}} Pf_lead == 0x1, direct det(D^(3))!=0 on {nz_d3}/{1<<(2*s)} orientations")
        else:
            dA_up = {(i, j): dA_base[(i, j)] for i in range(3) for j in range(i + 1, 3)}
            dB_up = {(i, j): dB_base[(i, j)] for i in range(3) for j in range(i + 1, 3)}
            found = -1
            for mask in range(1 << (2 * s)):
                sv = [(mask >> t) & 1 for t in range(s)]
                tv = [(mask >> (s + t)) & 1 for t in range(s)]
                if fdet(build_D3_eval(Delta_AB, dA_up, dB_up, sv, tv, wA + wB_gen)) != 0:
                    found = mask
                    break
            if found == -1:
                fail(f"{name}: no winning orientation found")
            print(f"  PASS {name:16s} (Seidel-switched, N={3*K:2d}): direct 54x54 det(D^(3)) != 0 certified (orientation mask={found})")


def main():
    t0 = time.monotonic_ns()
    run_section_1()
    run_section_2()
    run_section_3()
    run_section_4()
    print(f"\nALL SECTIONS PASSED in {fmt_elapsed_ns(time.monotonic_ns() - t0)}!")


if __name__ == "__main__":
    main()
