r"""
Standalone Pure-Stdlib Verifier for
PROOF_CONJD_ALL_E2_INFINITE_FAMILIES.md:
  1. Theorem 1 (Universal All-e_2 Complete & Almost-Complete Corner Theorem, ALL e_2 >= 1):
     - Section 1: Exact 4-band Toeplitz recurrence T_n (n = 1..20), exact det = 1 for
       n = 0, 1 mod 4 and exact corank = 1 with explicit periodic kernel (u, v) for
       n = 2, 3 mod 4.
     - Section 2: Exact roots-of-unity Fourier block-diagonalization in GF(2^12)
       (order 4095 = 3^2 * 5 * 7 * 13): verifies det(D^{(e_2)}(K_{e_2+3})) == 1 for
       e_2 in {1, 4, 5, 12, 13} and det(D^{(e_2)}(K_{e_2+3} - {p,q})) == 1 (plus exact
       gamma == 1 kernel pairing) for e_2 in {2, 3, 6, 7, 10, 11}, plus GF(2^16) generic
       checks across all e_2 = 1..10.
  2. Theorem 2 (Universal All-e_2 >= 1 Infinite-Family Conjecture D Theorem):
     - Section 3: Exact F_2[lam] identity det(lam * U_s + U_s^T) == (lam + 1)^s for
       s = 2^k - 1 (k = 1, 2, 3, 4; m = 2, 4, 8, 16) and exhaustive 4-tournament check
       (48/64 tournaments satisfy det(lam*A + A^T) == (lam + 1)^3).
     - Section 4: Direct explicit tournament construction L_{Q, M_0} (with Seidel switching!)
       and exact identity det(D^{(e_2)}(L)) == det(D^{(e_2)}(G_{e_2}))^{m - 1} != 0 across
       ALL e_2 = 1..8 (both e_2 = 0,1 mod 4 and e_2 = 2,3 mod 4, arbitrary random M_0,
       m = 2 and m = 4, N = 8..44), plus direct full-matrix B^{(3)}_{N, L}|_{P_{e_1-1, e_2-1}}
       non-singularity checks at (e_2, m) = (1, 2), (2, 2), (3, 2), (4, 2) (N = 8, 10, 12, 14).

Constraints enforced:
  - Pure Python 3 stdlib only (no third-party packages, no SAT solvers)
  - ZERO floats, ZERO '/' or '//' division operators, ZERO assert statements
  - Exact GF(2^16) and GF(2^12) arithmetic.

Usage:
  OMP_NUM_THREADS=1 python3 -B -O -W error neon/harborth/verify_conjd_all_e2_infinite_pure.py
"""

import random
import time


def fail(msg):
    raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def fmt_elapsed_ns(ns):
    ms, _ = divmod(ns, 1000000)
    sec, rem = divmod(ms, 1000)
    return f"{sec}.{rem:03d}s"


# ==============================================================================
# 0. EXACT FINITE FIELDS: GF(2^16) & GF(2^12)
# ==============================================================================


def _make_gf(bits, poly):
    ord_f = (1 << bits) - 1
    exp_t = [0] * (2 * ord_f)
    log_t = [0] * (1 << bits)
    x = 1
    seen = set()
    top = 1 << bits
    for i in range(ord_f):
        if x == 0 or x in seen:
            fail(f"GF(2^{bits}) generator broken at {i}")
        seen.add(x)
        exp_t[i] = x
        exp_t[i + ord_f] = x
        log_t[x] = i
        x <<= 1
        if x & top:
            x ^= poly
    if x != 1 or len(seen) != ord_f:
        fail(f"GF(2^{bits}) init failed")
    return ord_f, exp_t, log_t


ORD16, EXP16, LOG16 = _make_gf(16, 0x1100B)
ORD12, EXP12, LOG12 = _make_gf(12, 0x1053)


def mul16(a, b):
    return 0 if (a == 0 or b == 0) else EXP16[LOG16[a] + LOG16[b]]


def inv16(a):
    if a == 0:
        fail("GF(2^16) zero inverse")
    return EXP16[ORD16 - LOG16[a]]


def pow16(a, e):
    if e < 0:
        fail("Negative exponent in pow16")
    if e == 0:
        return 1
    if a == 0:
        return 0
    _, rem = divmod(LOG16[a] * e, ORD16)
    return EXP16[rem]


def det16(mat):
    n = len(mat)
    A = [r[:] for r in mat]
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
        det = mul16(det, pv)
        iv = inv16(pv)
        pc = A[c]
        for r in range(c + 1, n):
            v = A[r][c]
            if v:
                fac = mul16(v, iv)
                ar = A[r]
                for j in range(c, n):
                    if pc[j]:
                        ar[j] ^= mul16(fac, pc[j])
    return det


def mul12(a, b):
    return 0 if (a == 0 or b == 0) else EXP12[LOG12[a] + LOG12[b]]


def inv12(a):
    if a == 0:
        fail("GF(2^12) zero inverse")
    return EXP12[ORD12 - LOG12[a]]


def pow12(a, e):
    if e < 0:
        fail("Negative exponent in pow12")
    if e == 0:
        return 1
    if a == 0:
        return 0
    _, rem = divmod(LOG12[a] * e, ORD12)
    return EXP12[rem]


def det12(mat):
    n = len(mat)
    A = [r[:] for r in mat]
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
        det = mul12(det, pv)
        iv = inv12(pv)
        pc = A[c]
        for r in range(c + 1, n):
            v = A[r][c]
            if v:
                fac = mul12(v, iv)
                ar = A[r]
                for j in range(c, n):
                    if pc[j]:
                        ar[j] ^= mul12(fac, pc[j])
    return det


def rank_f2_bits(rows_bits, n):
    R = rows_bits[:]
    rk = 0
    for c in range(n):
        piv = -1
        for r in range(rk, n):
            if (R[r] >> c) & 1:
                piv = r
                break
        if piv == -1:
            continue
        if piv != rk:
            R[rk], R[piv] = R[piv], R[rk]
        rc = R[rk]
        for r in range(rk + 1, n):
            if (R[r] >> c) & 1:
                R[r] ^= rc
        rk += 1
    return rk


# ==============================================================================
# SECTION 1: EXACT 4-BAND TOEPLITZ T_n (n = 1..20)
# ==============================================================================


def run_section_1():
    print("[Section 1] Exact 4-Band Toeplitz T_n Determinant & Kernel (n = 1..20)...")
    for n in range(1, 21):
        rows = []
        for i in range(n):
            bits = 0
            for j in range(n):
                if (j - i) in (-2, -1, 0, 1):
                    bits |= 1 << j
            rows.append(bits)
        rk = rank_f2_bits(rows, n)
        _, mod4 = divmod(n, 4)
        exp_rk = n if mod4 in (0, 1) else n - 1
        if rk != exp_rk:
            fail(f"T_{n} rank={rk}, expected {exp_rk}")
        if mod4 in (2, 3):
            # Verify explicit periodic right-kernel vector v_m = 1[m % 4 in {0, 1}] and left-kernel u_m = v_{n-1-m}
            v = [1 if divmod(m, 4)[1] in (0, 1) else 0 for m in range(n)]
            u = [v[n - 1 - m] for m in range(n)]
            if sum(v) == 0 or sum(u) == 0:
                fail(f"Zero kernel vector at n={n}")
            for i in range(n):
                s_r = 0
                s_l = 0
                for j in range(n):
                    if (j - i) in (-2, -1, 0, 1):
                        s_r ^= v[j]
                    if (i - j) in (-2, -1, 0, 1):
                        s_l ^= u[j]
                if s_r != 0 or s_l != 0:
                    fail(f"Kernel verification failed at n={n}, i={i}")
    print("  PASS n = 1..20: rk(T_n) == n (n = 0,1 mod 4) and rk(T_n) == n-1 with exact periodic (u,v) (n = 2,3 mod 4).")


# ==============================================================================
# SECTION 2: EXACT ROOTS-OF-UNITY FOURIER EVALUATION OF D^{(e_2)}(G_{e_2})
# ==============================================================================


def build_D_graph_12(K, e2, wK, del_edge):
    w_pows = [[1] for _ in range(K)]
    for k in range(K):
        for _ in range(1, e2):
            w_pows[k].append(mul12(w_pows[k][-1], wK[k]))
    d3 = [[pow12(wK[i] ^ wK[j], 3) if i != j else 0 for j in range(K)] for i in range(K)]
    tot = K * e2
    M = [[0] * tot for _ in range(tot)]
    for i in range(K):
        for j in range(i + 1, K):
            if del_edge is not None and (i, j) == del_edge:
                continue
            c = d3[i][j]
            bi, bj = i * e2, j * e2
            wpi, wpj = w_pows[i], w_pows[j]
            for m1 in range(e2):
                t1 = mul12(c, wpj[m1])
                for m2 in range(e2):
                    val = mul12(t1, wpi[m2])
                    M[bi + m1][bj + m2] = val
                    M[bj + m2][bi + m1] = val
    return M


def build_D_graph_16(K, e2, wK, del_edge):
    w_pows = [[1] for _ in range(K)]
    for k in range(K):
        for _ in range(1, e2):
            w_pows[k].append(mul16(w_pows[k][-1], wK[k]))
    d3 = [[pow16(wK[i] ^ wK[j], 3) if i != j else 0 for j in range(K)] for i in range(K)]
    tot = K * e2
    M = [[0] * tot for _ in range(tot)]
    for i in range(K):
        for j in range(i + 1, K):
            if del_edge is not None and (i, j) == del_edge:
                continue
            c = d3[i][j]
            bi, bj = i * e2, j * e2
            wpi, wpj = w_pows[i], w_pows[j]
            for m1 in range(e2):
                t1 = mul16(c, wpj[m1])
                for m2 in range(e2):
                    val = mul16(t1, wpi[m2])
                    M[bi + m1][bj + m2] = val
                    M[bj + m2][bi + m1] = val
    return M


def run_section_2():
    print("\n[Section 2] Exact Roots-of-Unity Fourier Theorem 1 Checks in GF(2^12) & GF(2^16)...")
    # In GF(2^12), 4095 = 3^2 * 5 * 7 * 13, so odd ring sizes M in {3, 5, 7, 9, 13, 15} exist!
    # This tests ALL FOUR residue classes mod 4 across e_2 in {1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13}!
    test_cases = [
        (1, 3),
        (2, 5),
        (3, 5),
        (4, 7),
        (5, 7),
        (6, 9),
        (7, 9),
        (10, 13),
        (11, 13),
        (12, 15),
        (13, 15),
    ]
    for e2, M in test_cases:
        K = e2 + 3
        q_ord, rem = divmod(ORD12, M)
        if rem != 0:
            fail(f"M={M} does not divide 4095")
        zeta = EXP12[q_ord]
        if pow12(zeta, M) != 1 or zeta == 1:
            fail(f"Bad primitive {M}-th root of unity")
        is_odd = e2 & 1
        if is_odd:
            wK = [0] + [pow12(zeta, j) for j in range(M)]
            del_e = (1, 2)
        else:
            wK = [pow12(zeta, j) for j in range(M)]
            del_e = (0, 1)
        _, mod4 = divmod(e2, 4)
        if mod4 in (0, 1):
            d_val = det12(build_D_graph_12(K, e2, wK, None))
            if d_val != 1:
                fail(f"e_2={e2}: expected det(K_K)|_spec == 1, got {hex(d_val)}")
            tag = "K_K"
        else:
            d0 = det12(build_D_graph_12(K, e2, wK, None))
            if d0 != 0:
                fail(f"e_2={e2}: expected det(K_K)|_spec == 0, got {hex(d0)}")
            d_val = det12(build_D_graph_12(K, e2, wK, del_e))
            if d_val != 1:
                fail(f"e_2={e2}: expected det(K_K - e)|_spec == 1, got {hex(d_val)}")
            # Also verify exact kernel pairing gamma == 1!
            v = [1 if divmod(m, 4)[1] in (0, 1) else 0 for m in range(e2)]
            u = [v[e2 - 1 - m] for m in range(e2)]
            zinv = inv12(zeta)
            U_z = 0
            V_z = 0
            U_zi = 0
            V_zi = 0
            for m in range(e2):
                if u[m]:
                    U_z ^= pow12(zeta, m)
                    U_zi ^= pow12(zinv, m)
                if v[m]:
                    V_z ^= pow12(zeta, m)
                    V_zi ^= pow12(zinv, m)
            gamma = mul12(
                pow12(1 ^ zeta, 3),
                mul12(U_z, mul12(pow12(zinv, 2), V_zi)) ^ mul12(V_z, mul12(zinv, U_zi)),
            )
            if gamma != 1:
                fail(f"e_2={e2}: kernel pairing gamma={hex(gamma)} != 1")
            tag = "K_K - e (gamma==1)"
        print(f"  PASS e_2={e2:2d} (K={K:2d}, M={M:2d}, e2%4={mod4}): {tag:18s} => det|_spec == 0x1")

    # Generic GF(2^16) check for e_2 = 1..10
    rng = random.Random(20260801)
    for e2 in range(1, 11):
        K = e2 + 3
        wK = []
        while len(wK) < K:
            x = rng.randint(1, 65535)
            if x not in wK:
                wK.append(x)
        _, mod4 = divmod(e2, 4)
        del_e = (1, 2) if mod4 in (2, 3) else None
        d16 = det16(build_D_graph_16(K, e2, wK, del_e))
        if d16 == 0:
            fail(f"Generic GF(2^16) det vanished at e_2={e2}")
    print("  PASS generic GF(2^16) non-singularity of D^{(e_2)}(G_{e_2}) across ALL e_2 = 1..10!")


# ==============================================================================
# SECTION 3: EXACT PENCIL POLYNOMIAL det(lam * A + A^T) == (lam + 1)^s
# ==============================================================================


def det_pencil_f2(A, lam_gf16):
    s = len(A)
    M = [[0] * s for _ in range(s)]
    for i in range(s):
        for j in range(s):
            val = 0
            if A[i][j]:
                val ^= lam_gf16
            if A[j][i]:
                val ^= 1
            M[i][j] = val
    return det16(M)


def run_section_3():
    print("\n[Section 3] Exact Pencil Identity det(lam * U_s + U_s^T) == (lam + 1)^s for s = 2^k - 1...")
    for k in (1, 2, 3, 4):
        s = (1 << k) - 1
        Us = [[1 if j >= i else 0 for j in range(s)] for i in range(s)]
        # Verify at s + 2 distinct points in GF(2^16) -> uniquely determines degree-s polynomial!
        for pt_idx in range(s + 2):
            lv = EXP16[pt_idx + 1]
            got = det_pencil_f2(Us, lv)
            exp = pow16(lv ^ 1, s)
            if got != exp:
                fail(f"Pencil mismatch at k={k}, s={s}, lam={hex(lv)}")
        print(f"  PASS k={k} (m={1<<k:2d}, s={s:2d}): det(lam * U_s + U_s^T) == (lam + 1)^{s} identically over F_2[lam].")

    # Exhaustive check of all 64 labeled 4-tournaments: count how many satisfy det(lam * A + A^T) == (lam + 1)^3
    pairs = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    unip_cnt = 0
    for mask in range(64):
        Q = [[0] * 4 for _ in range(4)]
        for b, (i, j) in enumerate(pairs):
            if (mask >> b) & 1:
                Q[i][j] = 1
            else:
                Q[j][i] = 1
        A = [[1 if i == j else (Q[j + 1][i + 1] ^ Q[j + 1][0] ^ Q[0][i + 1]) for j in range(3)] for i in range(3)]
        ok = True
        for pt_idx in range(5):
            lv = EXP16[pt_idx + 1]
            if det_pencil_f2(A, lv) != pow16(lv ^ 1, 3):
                ok = False
                break
        if ok:
            unip_cnt += 1
    if unip_cnt != 48:
        fail(f"Expected 48/64 unipotent 4-tournaments, got {unip_cnt}")
    print(f"  PASS exhaustive 4-tournament check: {unip_cnt}/64 satisfy det(lam * A + A^T) == (lam + 1)^3.")


# ==============================================================================
# SECTION 4: DIRECT TOURNAMENT L_{Q, M_0} & B^{(3)}_{N, L} VERIFICATION
# ==============================================================================


def build_L_Q_M0(Q, M0, need_del):
    m = len(Q)
    K = len(M0)
    N = m * K
    L = [[0] * N for _ in range(N)]
    for t1 in range(m):
        for k1 in range(K):
            u = t1 * K + k1
            for t2 in range(m):
                for k2 in range(K):
                    v = t2 * K + k2
                    if u == v:
                        continue
                    if need_del and k1 == 1 and k2 == 2:
                        L[u][v] = 1
                    elif need_del and k1 == 2 and k2 == 1:
                        L[u][v] = 0
                    elif t1 == t2:
                        L[u][v] = M0[k1][k2]
                    else:
                        L[u][v] = Q[t1][t2]
    for u in range(N):
        for v in range(u + 1, N):
            if (L[u][v] ^ L[v][u]) != 1:
                fail("Constructed L is not a tournament")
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


def build_D_from_L_blocks(L, K, m, e2, wK):
    s = m - 1
    w_pows = [[1] for _ in range(K)]
    for k in range(K):
        for _ in range(1, e2):
            w_pows[k].append(mul16(w_pows[k][-1], wK[k]))
    d3 = [[pow16(wK[i] ^ wK[j], 3) if i != j else 0 for j in range(K)] for i in range(K)]
    tot = s * K * e2
    M = [[0] * tot for _ in range(tot)]
    for k1 in range(K):
        r1 = k1
        for k2 in range(k1 + 1, K):
            r2 = k2
            c = d3[k1][k2]
            wp1, wp2 = w_pows[k1], w_pows[k2]
            for t1 in range(s):
                a1 = (t1 + 1) * K + k1
                for t2 in range(s):
                    a2 = (t2 + 1) * K + k2
                    if L[a2][a1] ^ L[a2][r1] ^ L[r2][a1] ^ L[r2][r1]:
                        b1 = (k1 * s + t1) * e2
                        b2 = (k2 * s + t2) * e2
                        for m1 in range(e2):
                            tv = mul16(c, wp2[m1])
                            for m2 in range(e2):
                                val = mul16(tv, wp1[m2])
                                M[b1 + m1][b2 + m2] = val
                                M[b2 + m2][b1 + m1] = val
    return M


def build_B3_full(L, e1, e2, wN):
    """Build exact (e1 * e2) x (e1 * e2) matrix B^{(3)}_{N, L}|_{P_{e1-1, e2-1}} over GF(2^16)."""
    N = len(L)
    lam = [0] * N
    for p in range(N):
        prod = 1
        wp = wN[p]
        for r in range(N):
            if r != p:
                prod = mul16(prod, wp ^ wN[r])
        lam[p] = inv16(prod)
    max_p = e1 + e2
    wpows = [[1] for _ in range(N)]
    for p in range(N):
        for _ in range(1, max_p):
            wpows[p].append(mul16(wpows[p][-1], wN[p]))
    # Precompute C[p][q] = L[p][q] * lam[p] * lam[q] * (w_p + w_q)^3
    C = [[0] * N for _ in range(N)]
    for p in range(N):
        for q in range(N):
            if p != q and L[p][q]:
                C[p][q] = mul16(mul16(lam[p], lam[q]), pow16(wN[p] ^ wN[q], 3))
    dim = e1 * e2
    B = [[0] * dim for _ in range(dim)]
    # Basis (a, b) with 0 <= a < e1, 0 <= b < e2 -> index a * e2 + b
    # B((a,b), (c,d)) = sum_{p != q} C[p][q] * w_p^{a+d} * w_q^{b+c}
    # Precompute S[u][v] = sum_{p != q} C[p][q] * w_p^u * w_q^v for 0 <= u, v < e1 + e2 - 1
    S = [[0] * max_p for _ in range(max_p)]
    for p in range(N):
        cp = C[p]
        wpp = wpows[p]
        # Accumulate row p: tmp[v] = sum_q C[p][q] * w_q^v
        tmp = [0] * max_p
        for q in range(N):
            cpq = cp[q]
            if cpq:
                wpq = wpows[q]
                for v in range(max_p):
                    tmp[v] ^= mul16(cpq, wpq[v])
        for u in range(max_p):
            wpu = wpp[u]
            su = S[u]
            for v in range(max_p):
                if tmp[v]:
                    su[v] ^= mul16(wpu, tmp[v])
    for a in range(e1):
        for b in range(e2):
            r = a * e2 + b
            for c in range(e1):
                for d in range(e2):
                    B[r][c * e2 + d] = S[a + d][b + c]
    return B


def run_section_4():
    print("\n[Section 4] Direct Theorem 2 Verification: Seidel-Switched L_{Q, M_0} (e_2 = 1..8) & Full B^{(3)} Checks...")
    rng = random.Random(20260802)
    for e2 in range(1, 9):
        K = e2 + 3
        _, mod4 = divmod(e2, 4)
        need_del = mod4 in (2, 3)
        wK = []
        while len(wK) < K:
            x = rng.randint(1, 65535)
            if x not in wK:
                wK.append(x)
        d_base = det16(build_D_graph_16(K, e2, wK, (1, 2) if need_del else None))
        if d_base == 0:
            fail(f"d_base == 0 at e_2={e2}")

        # Arbitrary random K-tournament M_0 (with 1 -> 2 if need_del)
        M0 = [[0] * K for _ in range(K)]
        for i in range(K):
            for j in range(i + 1, K):
                b = rng.randint(0, 1)
                M0[i][j] = b
                M0[j][i] = 1 - b
        if need_del:
            M0[1][2] = 1
            M0[2][1] = 0

        for m in (2, 4):
            s = m - 1
            Q = [[1 if j > i else 0 for j in range(m)] for i in range(m)]
            L = build_L_Q_M0(Q, M0, need_del)
            # Apply random Seidel switching!
            S_sw = {v for v in range(m * K) if rng.randint(0, 1)}
            L_sw = seidel_switch(L, S_sw)
            d_got = det16(build_D_from_L_blocks(L_sw, K, m, e2, wK))
            d_exp = pow16(d_base, s)
            if d_got != d_exp or d_got == 0:
                fail(f"e_2={e2}, m={m}: det(D)={hex(d_got)} != d_base^{s}={hex(d_exp)}")
        print(f"  PASS e_2={e2} (K={K:2d}, del={str(need_del):5s}): Seidel-switched m=2 (N={2*K:2d}) & m=4 (N={4*K:2d}) match det(G_e2)^s exactly!")

    # Direct full B^{(3)}_{N, L} non-singularity check at m = 2 for e_2 = 1, 2, 3, 4 (N = 8, 10, 12, 14)!
    for e2 in (1, 2, 3, 4):
        K = e2 + 3
        N = 2 * K
        e1 = K
        _, mod4 = divmod(e2, 4)
        need_del = mod4 in (2, 3)
        M0 = [[0] * K for _ in range(K)]
        for i in range(K):
            for j in range(i + 1, K):
                b = rng.randint(0, 1)
                M0[i][j] = b
                M0[j][i] = 1 - b
        if need_del:
            M0[1][2] = 1
            M0[2][1] = 0
        Q = [[0, 1], [0, 0]]
        L = seidel_switch(build_L_Q_M0(Q, M0, need_del), {v for v in range(N) if rng.randint(0, 1)})
        wN = []
        while len(wN) < N:
            x = rng.randint(1, 65535)
            if x not in wN:
                wN.append(x)
        dB = det16(build_B3_full(L, e1, e2, wN))
        if dB == 0:
            fail(f"Full B^(3) vanished at e_2={e2}, N={N}")
        print(f"  PASS direct full B^(3)_{{{N}, L}}|_{{P_{{{e1-1},{e2-1}}}}} ({e1*e2}x{e1*e2}): det = {hex(dB)} != 0!")


def main():
    t0 = time.monotonic_ns()
    run_section_1()
    run_section_2()
    run_section_3()
    run_section_4()
    print(f"\nALL SECTIONS PASSED in {fmt_elapsed_ns(time.monotonic_ns() - t0)}!")


if __name__ == "__main__":
    main()
