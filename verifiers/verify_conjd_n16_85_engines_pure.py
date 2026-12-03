r"""
Standalone Pure-Math Zero-SAT Verifier for the Algebraic Reduction Engines of
Conjecture D at N = 16, (e_1, e_2) = (8, 5) (Proposition 5.15 of paper_conjd.tex)
=================================================================================

Supplies exact finite-field spot checks of the algebraic identities and direct
40x40 GF(32) B * B^{-1} = I_{40} certificates for the listed representatives
in Proposition 5.15 of paper/paper_conjd.tex using ONLY the Python standard library:
  - exact finite-field arithmetic over GF(2^16) (primitive x^16 + x^12 + x^3 + x + 1)
    and GF(32) (primitive x^5 + x^2 + 1),
  - strict precision-tracked Laurent series arithmetic with explicit exactness
    tag end = None (no finite sentinel threshold),
  - ZERO SAT solvers, ZERO assert statements, ZERO floating-point math,
    ZERO '/' or '//' division operators in executable code
    (integer time.monotonic_ns() is used solely for runtime logging).

Sections:
  0.0  Field primitivity (GF(2^16) and GF(32)), raw carryless multiplication
       cross-checks, 0**k rejection, and Laurent precision-tracking self-tests.
  0.1  Lemma 0.1 spot-checks: symmetry, zero diagonal, Seidel-switching invariance,
       and arc-reversal invariance entry-for-entry for BOTH the 40x40 diagonal-
       reduced matrix B^{(3)}_{16, L}|_{P_{7, 4}} and the 42x42 double-bordered
       matrix N^{(g_1, g_2)}_{16, L} (with weight-dependent g_1, g_2 in P_{8, 5}),
       plus direct rank-54 spot-checks of the full 54x54 form B_{16, L}|_{P_{8, 5}}.
  1.1  Engine 1, Lemma 1.1 (42x42 Zero-Corner 2-Target (1, 1) Coalescing):
       strict precision-tracked Laurent verification of the exact eps^{-24}
       coalescing limit N^{(g_1, g_2)}_{16, L} -> M^{(1, 1)}_{42, L} with
       g_1 = (X + w_{a_2}) Y^5, g_2 = (X + w_{a_1}) Y^5 (2 independent trials).
  1.2  Engine 1, Lemma 1.2 (42x42 Equal-Scale 2-Peel Factorization N = 16 -> 12):
       strict precision-tracked Laurent verification (in s with t = s^2) of every
       block valuation (neg_blocks = [], exact 0_{12x12} lower-right corner) AND
       exact bit-for-bit match of lim_{t->0} t^{32} det M^{(1, 1)}_{42, L} with
       (a_1 a_2)^{10} (a_1 + a_2)^{12} det(B^{(3)}_{12, L|_R}|_{P_{5, 2}})
       * (det H_6(T_1) det H_6(T_2))^2 (2 independent trials), plus exact
       Vandermonde-squared identity for det H_6(T_k) whenever |T_k| = 6.
  2.1  Engine 2, Lemma 2.1 (40x40 Zero-Corner 3-Target (1, 1, 1) Coalescing):
       strict precision-tracked Laurent verification of the exact eps^{-30}
       coalescing limit B^{(3)}_{16, L}|_{P_{7, 4}} -> M^{(1, 1, 1)}_{40, L}
       (2 independent trials).
  2.2  Engine 2, Lemma 2.2 (40x40 Equal-Scale 3-Peel Factorization N = 16 -> 10):
       strict precision-tracked Laurent verification (in s with t = s^2) of every
       block valuation (neg_blocks = [], exact 0_{15x15} lower-right corner) AND
       exact bit-for-bit match of lim_{t->0} t^{30} det M^{(1, 1, 1)}_{40, L} with
       Vand(a_1, a_2, a_3)^{10} det(B^{(3)}_{10, L|_R}|_{P_{4, 1}})
       * (det H_5(T_1) det H_5(T_2) det H_5(T_3))^2 (2 independent trials), plus
       exact Vandermonde-squared identity for det H_5(T_k) whenever |T_k| = 5.
  3.1  Lemma 3.1 (40x40 Exact 1-Source-Peel Limit N = 16 -> 15):
       strict precision-tracked Laurent verification of the exact s^{80} limit
       lim_{s->0} s^{-80} det B^{(3)}_{16, L}|_{P_{7, 4}} = a_r^{-80} det B^{(3)}_{15, L_r}|_{P_{7, 4}}
       (2 independent trials, plus explicit zero check of every (r, b) cross-sum).
  3.2  Direct 40x40 GF(32) B * B^{-1} = I_{40} certification (1,600 entries each)
       for 10 canonical structured / blowup 16-tournaments (including the
       Engine-1+2-free families T_6[C_3^5, 1], T_3[C_5, C_5, C_6], T_3[C_3, C_6, C_7],
       and T_3[QR_7, QR_7, T_2]), plus explicit Engine 1 / Engine 2 witness checks
       and non-vacuity checks.
"""

import time


def require(cond, msg):
    if not cond:
        raise RuntimeError("VERIFICATION FAILED: " + str(msg))


def fmt_ms(ns_start):
    ms = (time.monotonic_ns() - ns_start) * 1
    sec, rem = divmod(ms, 1000000000)
    milli, _ = divmod(rem, 1000000)
    return f"{sec}.{milli:03d}s"


# ==============================================================================
# Section 0.0: Exact GF(2^16) and GF(32) Arithmetic (Zero Floats, Zero Division)
# ==============================================================================

GF16_POLY = 0x1100B   # x^16 + x^12 + x^3 + x + 1 (primitive over GF(2))
GF16_ORD = 65535
GF16_EXP = [0] * (2 * GF16_ORD)
GF16_LOG = [0] * 65536


def _init_gf16():
    x = 1
    seen = set()
    for i in range(GF16_ORD):
        require(x not in seen, f"GF(2^16) generator repeated early at {i}")
        seen.add(x)
        GF16_EXP[i] = x
        GF16_EXP[i + GF16_ORD] = x
        GF16_LOG[x] = i
        x <<= 1
        if x & 0x10000:
            x ^= GF16_POLY
    require(x == 1 and len(seen) == GF16_ORD, "GF(2^16) polynomial not primitive")


_init_gf16()


def gf16_raw_mul(a, b):
    res = 0
    aa = a
    bb = b
    while bb:
        if bb & 1:
            res ^= aa
        aa <<= 1
        if aa & 0x10000:
            aa ^= GF16_POLY
        bb >>= 1
    return res


def gf16_mul(a, b):
    if a == 0 or b == 0:
        return 0
    return GF16_EXP[GF16_LOG[a] + GF16_LOG[b]]


def gf16_inv(a):
    require(a != 0, "GF(2^16) inverse of zero")
    return GF16_EXP[GF16_ORD - GF16_LOG[a]]


def gf16_pow(a, k):
    if k == 0:
        return 1
    if a == 0:
        require(k > 0, "GF(2^16) 0**k with k < 0")
        return 0
    if k < 0:
        a = gf16_inv(a)
        k = -k
    return GF16_EXP[(GF16_LOG[a] * k) % GF16_ORD]


GF32_POLY = 0x25   # x^5 + x^2 + 1 (primitive over GF(2))
GF32_ORD = 31
GF32_EXP = [0] * (2 * GF32_ORD)
GF32_LOG = [0] * 32


def _init_gf32():
    x = 1
    seen = set()
    for i in range(GF32_ORD):
        require(x not in seen, f"GF(32) generator repeated early at {i}")
        seen.add(x)
        GF32_EXP[i] = x
        GF32_EXP[i + GF32_ORD] = x
        GF32_LOG[x] = i
        x <<= 1
        if x & 0x20:
            x ^= GF32_POLY
    require(x == 1 and len(seen) == GF32_ORD, "GF(32) polynomial not primitive")


_init_gf32()


def gf32_raw_mul(a, b):
    res = 0
    aa = a
    bb = b
    while bb:
        if bb & 1:
            res ^= aa
        aa <<= 1
        if aa & 0x20:
            aa ^= GF32_POLY
        bb >>= 1
    return res


def gf32_mul(a, b):
    if a == 0 or b == 0:
        return 0
    return GF32_EXP[GF32_LOG[a] + GF32_LOG[b]]


def gf32_inv(a):
    require(a != 0, "GF(32) inverse of zero")
    return GF32_EXP[GF32_ORD - GF32_LOG[a]]


def gf32_pow(a, k):
    if k == 0:
        return 1
    if a == 0:
        require(k > 0, "GF(32) 0**k with k < 0")
        return 0
    if k < 0:
        a = gf32_inv(a)
        k = -k
    return GF32_EXP[(GF32_LOG[a] * k) % GF32_ORD]


# ==============================================================================
# Strict Precision-Tracked Laurent Series over GF(2^16)
# Representation: (val, coeffs, end)
#   - end is None: EXACT finite Laurent polynomial sum_{k} coeffs[k] t^(val+k)
#     (exact zero is (None, (), None)).
#   - end is int:  known modulo O(t^end); if coeffs is (), value is O(t^end).
# ==============================================================================

L_ZERO = (None, (), None)


def l_norm(val, coeffs, end):
    if end is not None:
        if val is None:
            return (None, (), end)
        max_len = end - val
        if max_len <= 0:
            return (None, (), end)
        if len(coeffs) > max_len:
            coeffs = coeffs[:max_len]
    else:
        if val is None:
            return L_ZERO
    i = 0
    n = len(coeffs)
    while i < n and coeffs[i] == 0:
        i += 1
    if i == n:
        return (None, (), end)
    j = n
    while j > i and coeffs[j - 1] == 0:
        j -= 1
    return (val + i, tuple(coeffs[i:j]), end)


def l_const(a):
    if a == 0:
        return L_ZERO
    return (0, (a,), None)


def l_var(k, a=1):
    if a == 0:
        return L_ZERO
    return (k, (a,), None)


def l_add(x, y):
    vx, cx, ex = x
    vy, cy, ey = y
    if ex is None:
        end = ey
    elif ey is None:
        end = ex
    else:
        end = ex if ex < ey else ey
    if vx is None and vy is None:
        return (None, (), end)
    if vx is None:
        return l_norm(vy, cy, end)
    if vy is None:
        return l_norm(vx, cx, end)
    v = vx if vx < vy else vy
    hi_x = vx + len(cx)
    hi_y = vy + len(cy)
    hi = hi_x if hi_x > hi_y else hi_y
    if end is not None and hi > end:
        hi = end
    if hi <= v:
        return (None, (), end)
    out = [0] * (hi - v)
    off_x = vx - v
    for i, a in enumerate(cx):
        idx = off_x + i
        if idx < len(out):
            out[idx] ^= a
    off_y = vy - v
    for i, a in enumerate(cy):
        idx = off_y + i
        if idx < len(out):
            out[idx] ^= a
    return l_norm(v, out, end)


def l_mul(x, y):
    vx, cx, ex = x
    vy, cy, ey = y
    # Compute new error bound end
    ends = []
    if ex is not None:
        if vy is not None:
            ends.append(ex + vy)
        elif ey is not None:
            ends.append(ex + ey)
    if ey is not None:
        if vx is not None:
            ends.append(vx + ey)
        elif ex is not None:
            ends.append(ex + ey)
    end = min(ends) if ends else None
    if vx is None or vy is None:
        return (None, (), end)
    v = vx + vy
    m = len(cx) + len(cy) - 1
    if end is not None and v + m > end:
        m = end - v
    if m <= 0:
        return (None, (), end)
    out = [0] * m
    nx = len(cx)
    ny = len(cy)
    lim_i = nx if nx < m else m
    for i in range(lim_i):
        a = cx[i]
        if a:
            lim_j = ny if ny < (m - i) else (m - i)
            for j in range(lim_j):
                b = cy[j]
                if b:
                    out[i + j] ^= gf16_mul(a, b)
    return l_norm(v, out, end)


def l_inv(x, prec):
    vx, cx, ex = x
    require(vx is not None, "Laurent inverse of zero or O(t^end) series")
    avail = prec if ex is None else (ex - vx)
    if prec < avail:
        avail = prec
    require(avail >= 1, "Laurent inverse insufficient precision")
    a0 = gf16_inv(cx[0])
    out = [a0] + [0] * (avail - 1)
    nc = len(cx)
    for k in range(1, avail):
        s = 0
        lim = nc if nc <= k else (k + 1)
        for j in range(1, lim):
            cj = cx[j]
            ok = out[k - j]
            if cj and ok:
                s ^= gf16_mul(cj, ok)
        out[k] = gf16_mul(s, a0)
    return l_norm(-vx, out, -vx + avail)


def l_shift(x, shift):
    vx, cx, ex = x
    nv = None if vx is None else vx + shift
    ne = None if ex is None else ex + shift
    return (nv, cx, ne)


def l_det(M, prec):
    n = len(M)
    A = [row[:] for row in M]
    d = l_const(1)
    for i in range(n):
        piv = -1
        best_v = None
        for r in range(i, n):
            vr = A[r][i][0]
            if vr is not None:
                if best_v is None or vr < best_v:
                    best_v = vr
                    piv = r
        require(piv != -1, f"Laurent det lost all known pivots at col {i}")
        # Verify no other row could beat best_v inside its O(t^end) error term
        for r in range(i, n):
            er = A[r][i][2]
            if A[r][i][0] is None and er is not None:
                require(er > best_v, f"Laurent det precision ambiguity at col {i}, row {r}: end={er} <= best_v={best_v}")
        if piv != i:
            A[i], A[piv] = A[piv], A[i]
        pv = A[i][i]
        d = l_mul(d, pv)
        ip = l_inv(pv, prec)
        ri = A[i]
        for r in range(i + 1, n):
            rr = A[r]
            if rr[i][0] is not None or rr[i][2] is not None:
                f = l_mul(rr[i], ip)
                rr[i] = L_ZERO
                for c in range(i + 1, n):
                    if ri[c][0] is not None or ri[c][2] is not None:
                        rr[c] = l_add(rr[c], l_mul(f, ri[c]))
    return d


def gf16_det(M):
    n = len(M)
    A = [row[:] for row in M]
    d = 1
    for i in range(n):
        piv = -1
        for r in range(i, n):
            if A[r][i]:
                piv = r
                break
        if piv == -1:
            return 0
        if piv != i:
            A[i], A[piv] = A[piv], A[i]
        pv = A[i][i]
        d = gf16_mul(d, pv)
        ip = gf16_inv(pv)
        ri = A[i]
        for r in range(i + 1, n):
            if A[r][i]:
                f = gf16_mul(A[r][i], ip)
                rr = A[r]
                for c in range(i, n):
                    if ri[c]:
                        rr[c] ^= gf16_mul(f, ri[c])
    return d


def gf32_inv_and_verify(B):
    n = len(B)
    A = [row[:] + [1 if i == j else 0 for j in range(n)] for i, row in enumerate(B)]
    for i in range(n):
        piv = -1
        for r in range(i, n):
            if A[r][i]:
                piv = r
                break
        require(piv != -1, f"GF(32) matrix singular at column {i}")
        if piv != i:
            A[i], A[piv] = A[piv], A[i]
        ip = gf32_inv(A[i][i])
        ri = A[i]
        for c in range(i, 2 * n):
            if ri[c]:
                ri[c] = gf32_mul(ri[c], ip)
        for r in range(n):
            if r != i and A[r][i]:
                f = A[r][i]
                rr = A[r]
                for c in range(i, 2 * n):
                    if ri[c]:
                        rr[c] ^= gf32_mul(f, ri[c])
    Binv = [row[n:] for row in A]
    # Full n^2 entry verification B * Binv == I_n
    for i in range(n):
        bi = B[i]
        for j in range(n):
            s = 0
            for k in range(n):
                if bi[k] and Binv[k][j]:
                    s ^= gf32_mul(bi[k], Binv[k][j])
            exp = 1 if i == j else 0
            require(s == exp, f"GF(32) B*Binv mismatch at ({i},{j}): got {s}, expected {exp}")
    return Binv


# ==============================================================================
# Tournament & Matrix Builders (GF(2^16) and GF(32))
# ==============================================================================

def require_tournament(L, N):
    require(len(L) == N, f"Tournament row count {len(L)} != {N}")
    for i in range(N):
        require(len(L[i]) == N, f"Tournament row {i} length != {N}")
        require(L[i][i] == 0, f"Tournament diagonal L[{i}][{i}] != 0")
        for j in range(i + 1, N):
            a, b = L[i][j], L[j][i]
            require(a in (0, 1) and b in (0, 1) and (a ^ b) == 1,
                    f"Invalid arc ({i},{j}): ({a},{b})")


def seidel_switch(L, S):
    N = len(L)
    in_s = [1 if i in S else 0 for i in range(N)]
    out = [[0] * N for _ in range(N)]
    for i in range(N):
        for j in range(N):
            if i != j:
                out[i][j] = L[i][j] ^ in_s[i] ^ in_s[j]
    return out


def reverse_tournament(L):
    N = len(L)
    return [[0 if i == j else (1 ^ L[i][j]) for j in range(N)] for i in range(N)]


def deterministic_tournament(N, seed):
    # Pure integer xorshift64 PRNG (zero floats)
    st = seed & 0xFFFFFFFFFFFFFFFF
    L = [[0] * N for _ in range(N)]
    for i in range(N):
        for j in range(i + 1, N):
            st ^= (st << 13) & 0xFFFFFFFFFFFFFFFF
            st ^= (st >> 7)
            st ^= (st << 17) & 0xFFFFFFFFFFFFFFFF
            b = st & 1
            L[i][j] = b
            L[j][i] = 1 ^ b
    return L


def deterministic_distinct_gf16(count, seed):
    st = seed & 0xFFFFFFFFFFFFFFFF
    out = []
    seen = set()
    while len(out) < count:
        st ^= (st << 13) & 0xFFFFFFFFFFFFFFFF
        st ^= (st >> 7)
        st ^= (st << 17) & 0xFFFFFFFFFFFFFFFF
        v = (st & 0xFFFF)
        if v != 0 and v not in seen:
            seen.add(v)
            out.append(v)
    return out


def compute_lam_gf16(w):
    N = len(w)
    lam = [0] * N
    for p in range(N):
        pr = 1
        for q in range(N):
            if q != p:
                pr = gf16_mul(pr, w[p] ^ w[q])
        lam[p] = gf16_inv(pr)
    return lam


def build_B1_gf16(L, w, e1, e2):
    N = len(w)
    lam = compute_lam_gf16(w)
    basis = [(i, j) for i in range(e1 + 1) for j in range(e2 + 1)]
    dim = len(basis)
    maxp = e1 + e2 + 2
    wp = [[1] * maxp for _ in range(N)]
    for p in range(N):
        for k in range(1, maxp):
            wp[p][k] = gf16_mul(wp[p][k - 1], w[p])
    pw = []
    for p in range(N):
        for q in range(N):
            if L[p][q]:
                wt = gf16_mul(gf16_mul(lam[p], lam[q]), w[p] ^ w[q])
                pw.append((p, q, wt))
    M = [[0] * dim for _ in range(dim)]
    for a, (i1, j1) in enumerate(basis):
        for b, (i2, j2) in enumerate(basis):
            s = 0
            for p, q, wt in pw:
                s ^= gf16_mul(wt, gf16_mul(wp[p][i1 + j2], wp[q][j1 + i2]))
            M[a][b] = s
    return M


def build_B3_gf16(L, w, d1, d2):
    N = len(w)
    lam = compute_lam_gf16(w)
    basis = [(i, j) for i in range(d1 + 1) for j in range(d2 + 1)]
    dim = len(basis)
    maxp = d1 + d2 + 4
    wp = [[1] * maxp for _ in range(N)]
    for p in range(N):
        for k in range(1, maxp):
            wp[p][k] = gf16_mul(wp[p][k - 1], w[p])
    pw = []
    for p in range(N):
        for q in range(N):
            if L[p][q]:
                wt = gf16_mul(gf16_mul(lam[p], lam[q]), gf16_pow(w[p] ^ w[q], 3))
                pw.append((p, q, wt))
    M = [[0] * dim for _ in range(dim)]
    for a, (i1, j1) in enumerate(basis):
        for b, (i2, j2) in enumerate(basis):
            s = 0
            for p, q, wt in pw:
                s ^= gf16_mul(wt, gf16_mul(wp[p][i1 + j2], wp[q][j1 + i2]))
            M[a][b] = s
    return M


def build_B3_gf32(L, w, d1, d2):
    N = len(w)
    lam = [0] * N
    for p in range(N):
        pr = 1
        for q in range(N):
            if q != p:
                pr = gf32_mul(pr, w[p] ^ w[q])
        lam[p] = gf32_inv(pr)
    basis = [(i, j) for i in range(d1 + 1) for j in range(d2 + 1)]
    dim = len(basis)
    maxp = d1 + d2 + 4
    wp = [[1] * maxp for _ in range(N)]
    for p in range(N):
        for k in range(1, maxp):
            wp[p][k] = gf32_mul(wp[p][k - 1], w[p])
    pw = []
    for p in range(N):
        for q in range(N):
            if L[p][q]:
                wt = gf32_mul(gf32_mul(lam[p], lam[q]), gf32_pow(w[p] ^ w[q], 3))
                pw.append((p, q, wt))
    M = [[0] * dim for _ in range(dim)]
    for a, (i1, j1) in enumerate(basis):
        for b in range(a + 1, dim):
            i2, j2 = basis[b]
            s = 0
            for p, q, wt in pw:
                s ^= gf32_mul(wt, gf32_mul(wp[p][i1 + j2], wp[q][j1 + i2]))
            M[a][b] = s
            M[b][a] = s
    return M


def build_N42_gf16(L, w, g1_eval, g2_eval):
    """Build 42x42 double-bordered N^{(g_1, g_2)}_{16, L} on P_{7,4} + K e_1 + K e_2."""
    N = len(w)
    lam = compute_lam_gf16(w)
    basis = [(i, j) for i in range(8) for j in range(5)]
    wp = [[1] * 14 for _ in range(N)]
    for p in range(N):
        for k in range(1, 14):
            wp[p][k] = gf16_mul(wp[p][k - 1], w[p])
    pw3 = []
    pw2 = []
    for p in range(N):
        for q in range(N):
            if L[p][q]:
                df = w[p] ^ w[q]
                d2 = gf16_mul(df, df)
                ll = gf16_mul(lam[p], lam[q])
                pw2.append((p, q, gf16_mul(ll, d2)))
                pw3.append((p, q, gf16_mul(ll, gf16_mul(d2, df))))
    M = [[0] * 42 for _ in range(42)]
    for a, (i1, j1) in enumerate(basis):
        for b, (i2, j2) in enumerate(basis):
            s = 0
            for p, q, wt in pw3:
                s ^= gf16_mul(wt, gf16_mul(wp[p][i1 + j2], wp[q][j1 + i2]))
            M[a][b] = s
        for ek, ge in enumerate((g1_eval, g2_eval)):
            s = 0
            for p, q, wt in pw2:
                s ^= gf16_mul(wt, gf16_mul(gf16_mul(wp[p][i1], wp[q][j1]), ge[q][p]))
            M[a][40 + ek] = s
            M[40 + ek][a] = s
    return M


def hankel_det_gf16(T, wR, lamR, size):
    H = [[0] * size for _ in range(size)]
    for i in range(size):
        for m in range(size):
            s = 0
            for u in T:
                s ^= gf16_mul(lamR[u], gf16_pow(wR[u], i + m))
            H[i][m] = s
    return gf16_det(H)


def vand_sq_hankel_formula_gf16(T, wR, lamR):
    """Closed-form det H_k(T) = (prod_{u in T} lam_u^{(R)}) * prod_{u<v in T} (w_u + w_v)^2."""
    p = 1
    for u in T:
        p = gf16_mul(p, lamR[u])
    n = len(T)
    for i in range(n):
        for j in range(i + 1, n):
            df = wR[T[i]] ^ wR[T[j]]
            p = gf16_mul(p, gf16_mul(df, df))
    return p


# ==============================================================================
# Section 0.0: Self-Tests
# ==============================================================================

def verify_section_0_0():
    t0 = time.monotonic_ns()
    print("=== [Section 0.0] Field Primitivity, Raw-Mul Cross-Checks, & Laurent Exactness ===")
    # Cross-check table mul against carryless raw mul
    pts16 = deterministic_distinct_gf16(40, 1001)
    for a in pts16[:12]:
        for b in pts16[12:24]:
            require(gf16_mul(a, b) == gf16_raw_mul(a, b), "GF(2^16) mul mismatch")
        require(gf16_mul(a, gf16_inv(a)) == 1, "GF(2^16) inverse failed")
    for a in range(1, 32):
        for b in range(1, 32):
            require(gf32_mul(a, b) == gf32_raw_mul(a, b), "GF(32) mul mismatch")
        require(gf32_mul(a, gf32_inv(a)) == 1, "GF(32) inverse failed")
    # Check 0**k rejection for k < 0
    for fn in (gf16_pow, gf32_pow):
        require(fn(0, 0) == 1 and fn(0, 3) == 0, "0**k positive/zero check failed")
        raised = False
        try:
            fn(0, -1)
        except RuntimeError:
            raised = True
        require(raised, "0**(-1) failed to raise")
    # Laurent arithmetic exactness test: (1 + a*t) * inv(1 + a*t, prec=12) == 1 + O(t^12)
    x = l_add(l_const(1), l_var(1, 1234))
    ix = l_inv(x, 12)
    pr = l_mul(x, ix)
    require(pr == (0, (1,), 12), f"Laurent inverse check failed: {pr}")
    # Check exact polynomial tag end=None preserved under add/mul
    p2 = l_mul(x, x)
    require(p2[2] is None and p2 == (0, (1, 0, gf16_mul(1234, 1234)), None), "Exact tag lost")
    print(f"  [PASS] GF(2^16) (ord 65,535), GF(32) (ord 31), 0**k rejection, & Laurent exactness [{fmt_ms(t0)}]")


# ==============================================================================
# Section 0.1: Lemma 0.1 — Symmetry, Zero Diagonal, Seidel & Reversal Invariance
# ==============================================================================

def verify_section_0_1():
    t0 = time.monotonic_ns()
    print("\n=== [Section 0.1] Lemma 0.1: 40x40 B^{(3)} & 42x42 N^{(g_1,g_2)} Invariance + 54x54 Bridge ===")
    L = deterministic_tournament(16, 202601)
    require_tournament(L, 16)
    w = deterministic_distinct_gf16(16, 202602)
    # Full 54x54 B_{16, L}|_{P_{8, 5}}
    B54 = build_B1_gf16(L, w, 8, 5)
    d54 = gf16_det(B54)
    require(d54 != 0, "Full 54x54 B_{16,L}|_{P_{8,5}} unexpectedly singular")
    # 40x40 B^{(3)}_{16, L}|_{P_{7, 4}}
    B40 = build_B3_gf16(L, w, 7, 4)
    for i in range(40):
        require(B40[i][i] == 0, f"B40 diagonal nonzero at {i}")
        for j in range(i + 1, 40):
            require(B40[i][j] == B40[j][i], f"B40 asymmetric at ({i},{j})")
    d40 = gf16_det(B40)
    require(d40 != 0, "40x40 B40 unexpectedly singular")
    # 42x42 N^{(g_1, g_2)}_{16, L} with weight-dependent g_1=(X+w_{15})Y^5, g_2=(X+w_{14})Y^5
    g1_ev = [[gf16_mul(w[x] ^ w[15], gf16_pow(w[y], 5)) for y in range(16)] for x in range(16)]
    g2_ev = [[gf16_mul(w[x] ^ w[14], gf16_pow(w[y], 5)) for y in range(16)] for x in range(16)]
    N42 = build_N42_gf16(L, w, g1_ev, g2_ev)
    for i in range(42):
        require(N42[i][i] == 0, f"N42 diagonal nonzero at {i}")
        for j in range(i + 1, 42):
            require(N42[i][j] == N42[j][i], f"N42 asymmetric at ({i},{j})")
    d42 = gf16_det(N42)
    require(d42 != 0, "42x42 N42 unexpectedly singular")
    # Seidel-switching & arc-reversal entry-for-entry invariance
    for S in ({0, 3, 7, 12, 15}, {1, 2, 4, 5, 8, 9, 13, 14}):
        Ls = seidel_switch(L, S)
        require_tournament(Ls, 16)
        require(build_B3_gf16(Ls, w, 7, 4) == B40, "B40 failed Seidel invariance")
        require(build_N42_gf16(Ls, w, g1_ev, g2_ev) == N42, "N42 failed Seidel invariance")
    Lop = reverse_tournament(L)
    require(build_B3_gf16(Lop, w, 7, 4) == B40, "B40 failed arc-reversal invariance")
    require(build_N42_gf16(Lop, w, g1_ev, g2_ev) == N42, "N42 failed arc-reversal invariance")
    print(f"  [PASS] 54x54 det={d54}, 40x40 det={d40}, 42x42 det={d42}; Seidel & reversal entry-for-entry identical [{fmt_ms(t0)}]")


# ==============================================================================
# Section 1.1 & 1.2: Engine 1 — Zero-Corner 2-Target (1, 1) on 42x42 N^{(g1,g2)}
# ==============================================================================

def build_M42_11_gf16(L, w14):
    """Build exact normalized 42x42 limit M^{(1,1)}_{42, L} on P_{5,4} + L_1(5) + L_2(5) + e_1 + e_2
    for S_1 = {12, 14}, S_2 = {13, 15}, R = 0..11, delta_{12} = 0."""
    lam14 = compute_lam_gf16(w14)
    basis = [(i, j) for i in range(6) for j in range(5)]  # 30
    wp = [[1] * 12 for _ in range(14)]
    for p in range(14):
        for k in range(1, 12):
            wp[p][k] = gf16_mul(wp[p][k - 1], w14[p])
    M = [[0] * 42 for _ in range(42)]
    B30 = build_B3_gf16([[L[i][j] for j in range(14)] for i in range(14)], w14, 5, 4)
    for a in range(30):
        for b in range(30):
            M[a][b] = B30[a][b]
    for kk, (rk, ak) in enumerate(((12, 14), (13, 15))):
        bu = [u for u in range(14) if u != rk and L[u][ak] != L[u][rk]]
        wt3 = [(u, gf16_mul(lam14[u], gf16_pow(w14[u] ^ w14[rk], 3))) for u in bu]
        wt2 = [(u, gf16_mul(lam14[u], gf16_pow(w14[u] ^ w14[rk], 2))) for u in bu]
        for a, (i1, j1) in enumerate(basis):
            for m in range(5):
                s = 0
                for u, wt in wt3:
                    s ^= gf16_mul(wt, gf16_mul(wp[u][i1 + m], wp[rk][j1]))
                col = 30 + 5 * kk + m
                M[a][col] = s
                M[col][a] = s
            s = 0
            for u, wt in wt2:
                s ^= gf16_mul(wt, gf16_mul(wp[u][i1 + 5], wp[rk][j1]))
            col = 40 + kk
            M[a][col] = s
            M[col][a] = s
    return M


def verify_engine1():
    t0 = time.monotonic_ns()
    print("\n=== [Sections 1.1 & 1.2] Engine 1: 42x42 Zero-Corner 2-Target (1, 1) (N = 16 -> 12) ===")
    prec = 10
    for trial in range(2):
        L = deterministic_tournament(16, 3001 + trial * 17)
        # Force |T_1| = |T_2| = 6 on R = 0..11 and delta_{12} = 0 for S_1={12,14}, S_2={13,15}
        S1_set = {0, 2, 4, 6, 8, 10} if trial == 0 else {1, 2, 5, 7, 9, 11}
        S2_set = {1, 2, 3, 7, 8, 11} if trial == 0 else {0, 3, 4, 6, 9, 10}
        for (rk, ak), Tset in (((12, 14), S1_set), ((13, 15), S2_set)):
            for u in range(12):
                L[u][ak] = L[u][rk] ^ (1 if u in Tset else 0)
                L[ak][u] = 1 ^ L[u][ak]
        L[14][15] = L[12][13] ^ L[12][15] ^ L[14][13]
        L[15][14] = 1 ^ L[14][15]
        require_tournament(L, 16)
        d12 = L[12][13] ^ L[12][15] ^ L[14][13] ^ L[14][15]
        require(d12 == 0, "delta_{12} != 0")

        # --- Section 1.1: Exact eps^{-24} coalescing limit ---
        w14 = deterministic_distinct_gf16(14, 4001 + trial * 29)
        al1, al2 = (111, 222) if trial == 0 else (531, 917)
        w16 = [l_const(x) for x in w14] + [
            l_add(l_const(w14[12]), l_var(1, al1)),
            l_add(l_const(w14[13]), l_var(1, al2)),
        ]
        lam16 = []
        for p in range(16):
            pr = l_const(1)
            for q in range(16):
                if q != p:
                    pr = l_mul(pr, l_add(w16[p], w16[q]))
            lam16.append(l_inv(pr, prec))
        wp16 = [[l_const(1)] * 10 for _ in range(16)]
        for p in range(16):
            for k in range(1, 10):
                wp16[p][k] = l_mul(wp16[p][k - 1], w16[p])
        qa1 = [l_add(w16[u], w16[14]) for u in range(16)]
        qa2 = [l_add(w16[u], w16[15]) for u in range(16)]
        qa12 = [l_mul(qa1[u], qa2[u]) for u in range(16)]
        fx = []
        fy = []
        for i in range(6):
            for j in range(5):
                fx.append([l_mul(qa12[u], wp16[u][i]) for u in range(16)])
                fy.append([wp16[u][j] for u in range(16)])
        for m in range(5):
            fx.append([l_mul(l_var(1, 1), qa2[u]) for u in range(16)])
            fy.append([wp16[u][m] for u in range(16)])
        for m in range(5):
            fx.append([l_mul(l_var(1, 1), qa1[u]) for u in range(16)])
            fy.append([wp16[u][m] for u in range(16)])
        # Borders eps*g_1, eps*g_2 with g_1(X,Y)=(X+w_15)Y^5, g_2(X,Y)=(X+w_14)Y^5
        gx = [
            [l_mul(l_var(1, 1), qa2[u]) for u in range(16)],
            [l_mul(l_var(1, 1), qa1[u]) for u in range(16)],
        ]
        gy = [[wp16[u][5] for u in range(16)], [wp16[u][5] for u in range(16)]]
        pw2 = []
        pw3 = []
        for p in range(16):
            for q in range(16):
                if L[p][q]:
                    df = l_add(w16[p], w16[q])
                    d2 = l_mul(df, df)
                    ll = l_mul(lam16[p], lam16[q])
                    pw2.append((p, q, l_mul(ll, d2)))
                    pw3.append((p, q, l_mul(ll, l_mul(d2, df))))
        M_eps = [[L_ZERO] * 42 for _ in range(42)]
        for a in range(42):
            for b in range(a + 1, 42):
                s = L_ZERO
                if a < 40 and b < 40:
                    fxa, fya, fxb, fyb = fx[a], fy[a], fx[b], fy[b]
                    for p, q, wt in pw3:
                        s = l_add(s, l_mul(wt, l_mul(l_mul(fxa[p], fya[q]), l_mul(fxb[q], fyb[p]))))
                elif a < 40 and b >= 40:
                    ek = b - 40
                    fxa, fya, gxb, gyb = fx[a], fy[a], gx[ek], gy[ek]
                    for p, q, wt in pw2:
                        s = l_add(s, l_mul(wt, l_mul(l_mul(fxa[p], fya[q]), l_mul(gxb[q], gyb[p]))))
                M_eps[a][b] = s
                M_eps[b][a] = s
        # Verify ALL border-border entries (a>=30, b>=30) are O(eps^1) and extract eps=0 matrix M_eps0
        M_eps0 = [[0] * 42 for _ in range(42)]
        for a in range(42):
            for b in range(a + 1, 42):
                va, ca, ea = M_eps[a][b]
                if va is not None:
                    require(va >= 0, f"Engine 1 trial {trial}: negative eps val {va} at ({a},{b})")
                    if a >= 30 and b >= 30:
                        require(va >= 1, f"Engine 1 trial {trial}: nonzero border corner at ({a},{b})")
                    if va == 0:
                        M_eps0[a][b] = ca[0]
                        M_eps0[b][a] = ca[0]
                elif ea is not None:
                    require(ea >= 1, f"Engine 1 trial {trial}: insufficient precision at ({a},{b})")
        # Compare det(M_eps0) / Delta_init^2 with closed-form prefactor * det(M^{(1,1)}_{42, L})!
        # Here M_eps already includes Delta_init = eps^{12} (w_{r1}+w_{r2})^5 on the basis!
        # In each of the 6 columns of (L_k, e_k), the factor (w_{r1}+w_{r2}) cancels the extra
        # denominator factor (w_{a_k}+w_{a_{3-k}}) in lam_{a_k}^{(16)} = lam_{r_k}^{(14)} / (eps al_k (w_{r1}+w_{r2})),
        # leaving simply (lam_{r1} lam_{r2} / (al1 al2))^{12} * det M^{(1,1)}_{42, L}!
        d_eps0 = gf16_det(M_eps0)
        M42 = build_M42_11_gf16(L, w14)
        d_M42 = gf16_det(M42)
        lam14 = compute_lam_gf16(w14)
        scalar = gf16_pow(gf16_mul(gf16_mul(lam14[12], lam14[13]), gf16_inv(gf16_mul(al1, al2))), 12)
        pred_eps0 = gf16_mul(scalar, d_M42)
        require(d_eps0 != 0 and d_eps0 == pred_eps0,
                f"Engine 1 Lemma 1.1 mismatch (trial {trial}): got {d_eps0}, expected {pred_eps0}")

        # --- Section 1.2: Exact t^{32} equal-scale peel (N = 16 -> 12) ---
        wR = deterministic_distinct_gf16(12, 5001 + trial * 31)
        a1, a2 = (777, 1337) if trial == 0 else (2029, 4999)
        w = [l_const(x) for x in wR] + [l_var(-2, a1), l_var(-2, a2)]  # t = s^2
        lam = []
        for p in range(14):
            pr = l_const(1)
            for q in range(14):
                if q != p:
                    pr = l_mul(pr, l_add(w[p], w[q]))
            lam.append(l_inv(pr, prec))
        wp = [[l_const(1)] * 12 for _ in range(14)]
        for p in range(14):
            for k in range(1, 12):
                wp[p][k] = l_mul(wp[p][k - 1], w[p])
        pw = []
        for p in range(14):
            for q in range(14):
                if L[p][q]:
                    df = l_add(w[p], w[q])
                    pw.append((p, q, l_mul(l_mul(lam[p], lam[q]), l_mul(l_mul(df, df), df))))
        basis = [(i, j) for i in range(6) for j in range(5)]
        # Diagonal congruence D(s): B012 -> -4, B3 -> -3, B4 -> -1, L1/L2 -> +11, e1/e2 -> +9
        # Sum of scales: 18*(-4) + 6*(-3) + 6*(-1) + 10*(+11) + 2*(+9) = -72 - 18 - 6 + 110 + 18 = +32?
        # Wait: check exact sum of scales -> det(D(s) M42 D(s)) = s^{2*sum(scales)} det M42 = t^{sum(scales)} det M42!
        scales = [(-4 if j <= 2 else (-3 if j == 3 else -1)) for (_, j) in basis] + [11] * 10 + [9, 9]
        sum_sc = sum(scales)
        require(sum_sc == 32, f"Engine 1 sum(scales)={sum_sc} != 32")
        M_s0 = [[0] * 42 for _ in range(42)]
        # Build scaled entries & check EVERY block valuation!
        for a in range(30):
            i1, j1 = basis[a]
            for b in range(a + 1, 30):
                i2, j2 = basis[b]
                s = L_ZERO
                for p, q, wt in pw:
                    s = l_add(s, l_mul(wt, l_mul(wp[p][i1 + j2], wp[q][j1 + i2])))
                sv = l_shift(s, scales[a] + scales[b])
                va, ca, ea = sv
                if va is not None:
                    require(va >= 0, f"Engine 1 Lemma 1.2 negative Bulk s-val {va} at ({a},{b})")
                    if j1 >= 3 or j2 >= 3:
                        require(va >= 1, f"Engine 1 Lemma 1.2 non-vanishing B3/B4 block at ({a},{b})")
                    if va == 0:
                        M_s0[a][b] = ca[0]
                        M_s0[b][a] = ca[0]
                elif ea is not None:
                    require(ea >= 1, f"Engine 1 Lemma 1.2 precision loss at ({a},{b})")
        for kk, (rk, ak) in enumerate(((12, 14), (13, 15))):
            bu = [u for u in range(14) if u != rk and L[u][ak] != L[u][rk]]
            bu3 = [(u, l_mul(lam[u], l_mul(l_mul(l_add(w[u], w[rk]), l_add(w[u], w[rk])), l_add(w[u], w[rk])))) for u in bu]
            bu2 = [(u, l_mul(lam[u], l_mul(l_add(w[u], w[rk]), l_add(w[u], w[rk])))) for u in bu]
            for a, (i1, j1) in enumerate(basis):
                for m in range(5):
                    col = 30 + 5 * kk + m
                    s = L_ZERO
                    for u, wt in bu3:
                        s = l_add(s, l_mul(wt, l_mul(wp[u][i1 + m], wp[rk][j1])))
                    sv = l_shift(s, scales[a] + scales[col])
                    va, ca, ea = sv
                    if va is not None:
                        require(va >= 0, f"Engine 1 Lemma 1.2 neg L-val {va} at ({a},{col})")
                        if j1 <= 2:
                            require(va >= 1, f"Engine 1 Lemma 1.2 non-vanishing B012 x L at ({a},{col})")
                        if va == 0:
                            M_s0[a][col] = ca[0]
                            M_s0[col][a] = ca[0]
                    elif ea is not None:
                        require(ea >= 1, f"Engine 1 Lemma 1.2 precision loss at ({a},{col})")
                col = 40 + kk
                s = L_ZERO
                for u, wt in bu2:
                    s = l_add(s, l_mul(wt, l_mul(wp[u][i1 + 5], wp[rk][j1])))
                sv = l_shift(s, scales[a] + scales[col])
                va, ca, ea = sv
                if va is not None:
                    require(va >= 0, f"Engine 1 Lemma 1.2 neg e-val {va} at ({a},{col})")
                    if j1 <= 2:
                        require(va >= 1, f"Engine 1 Lemma 1.2 non-vanishing B012 x e at ({a},{col})")
                    if va == 0:
                        M_s0[a][col] = ca[0]
                        M_s0[col][a] = ca[0]
                elif ea is not None:
                    require(ea >= 1, f"Engine 1 Lemma 1.2 precision loss at ({a},{col})")
        d_s0 = gf16_det(M_s0)
        LR = [[L[i][j] for j in range(12)] for i in range(12)]
        d_B12 = gf16_det(build_B3_gf16(LR, wR, 5, 2))
        lamR = compute_lam_gf16(wR)
        T1 = [u for u in range(12) if L[u][14] != L[u][12]]
        T2 = [u for u in range(12) if L[u][15] != L[u][13]]
        require(len(T1) == 6 and len(T2) == 6, "Engine 1 |T_k| != 6")
        h1 = hankel_det_gf16(T1, wR, lamR, 6)
        h2 = hankel_det_gf16(T2, wR, lamR, 6)
        require(h1 == vand_sq_hankel_formula_gf16(T1, wR, lamR) and h1 != 0, "H_6(T_1) Vandermonde-sq mismatch")
        require(h2 == vand_sq_hankel_formula_gf16(T2, wR, lamR) and h2 != 0, "H_6(T_2) Vandermonde-sq mismatch")
        pred_s0 = gf16_mul(
            gf16_mul(gf16_pow(gf16_mul(a1, a2), 10), gf16_pow(a1 ^ a2, 12)),
            gf16_mul(d_B12, gf16_pow(gf16_mul(h1, h2), 2)),
        )
        require(d_s0 != 0 and d_s0 == pred_s0,
                f"Engine 1 Lemma 1.2 mismatch (trial {trial}): got {d_s0}, expected {pred_s0}")
        print(f"  [PASS] Trial {trial}: Lemma 1.1 eps^-24 match ({d_eps0}) & Lemma 1.2 t^32 match ({d_s0}, B12={d_B12}, H6=({h1},{h2}))")
    print(f"  [PASS] Engine 1 (Lemmas 1.1-1.2, 42x42 Zero-Corner 2-Target (1,1) N=16->12) CERTIFIED [{fmt_ms(t0)}]")


# ==============================================================================
# Section 2.1 & 2.2: Engine 2 — Zero-Corner 3-Target (1, 1, 1) on 40x40 B^{(3)}
# ==============================================================================

def build_M40_111_gf16(L, w13):
    """Build exact normalized 40x40 limit M^{(1,1,1)}_{40, L} on P_{4,4} + L_1(5) + L_2(5) + L_3(5)
    for S_1={10,13}, S_2={11,14}, S_3={12,15}, R=0..9, delta_{12}=delta_{13}=delta_{23}=0."""
    lam13 = compute_lam_gf16(w13)
    basis = [(i, j) for i in range(5) for j in range(5)]  # 25
    wp = [[1] * 12 for _ in range(13)]
    for p in range(13):
        for k in range(1, 12):
            wp[p][k] = gf16_mul(wp[p][k - 1], w13[p])
    M = [[0] * 40 for _ in range(40)]
    B25 = build_B3_gf16([[L[i][j] for j in range(13)] for i in range(13)], w13, 4, 4)
    for a in range(25):
        for b in range(25):
            M[a][b] = B25[a][b]
    for kk, (rk, ak) in enumerate(((10, 13), (11, 14), (12, 15))):
        bu = [u for u in range(13) if u != rk and L[u][ak] != L[u][rk]]
        wt3 = [(u, gf16_mul(lam13[u], gf16_pow(w13[u] ^ w13[rk], 3))) for u in bu]
        for a, (i1, j1) in enumerate(basis):
            for m in range(5):
                s = 0
                for u, wt in wt3:
                    s ^= gf16_mul(wt, gf16_mul(wp[u][i1 + m], wp[rk][j1]))
                col = 25 + 5 * kk + m
                M[a][col] = s
                M[col][a] = s
    return M


def verify_engine2():
    t0 = time.monotonic_ns()
    print("\n=== [Sections 2.1 & 2.2] Engine 2: 40x40 Zero-Corner 3-Target (1, 1, 1) (N = 16 -> 10) ===")
    prec = 10
    for trial in range(2):
        L = deterministic_tournament(16, 6001 + trial * 19)
        sets = (
            ({0, 1, 2, 3, 4}, {0, 2, 4, 6, 8}, {1, 3, 5, 7, 9})
            if trial == 0 else
            ({0, 3, 5, 7, 8}, {1, 2, 4, 6, 9}, {0, 1, 5, 6, 8})
        )
        for (rk, ak), Tset in zip(((10, 13), (11, 14), (12, 15)), sets):
            for u in range(10):
                L[u][ak] = L[u][rk] ^ (1 if u in Tset else 0)
                L[ak][u] = 1 ^ L[u][ak]
        for (r1, a1, r2, a2) in ((10, 13, 11, 14), (10, 13, 12, 15), (11, 14, 12, 15)):
            L[a1][a2] = L[r1][r2] ^ L[r1][a2] ^ L[a1][r2]
            L[a2][a1] = 1 ^ L[a1][a2]
        require_tournament(L, 16)

        # --- Section 2.1: Exact eps^{-30} coalescing limit ---
        w13 = deterministic_distinct_gf16(13, 7001 + trial * 37)
        al = (111, 222, 333) if trial == 0 else (409, 823, 1291)
        w16 = [l_const(x) for x in w13] + [
            l_add(l_const(w13[10 + k]), l_var(1, al[k])) for k in range(3)
        ]
        lam16 = []
        for p in range(16):
            pr = l_const(1)
            for q in range(16):
                if q != p:
                    pr = l_mul(pr, l_add(w16[p], w16[q]))
            lam16.append(l_inv(pr, prec))
        wp16 = [[l_const(1)] * 10 for _ in range(16)]
        for p in range(16):
            for k in range(1, 10):
                wp16[p][k] = l_mul(wp16[p][k - 1], w16[p])
        qa = [[l_add(w16[u], w16[13 + k]) for u in range(16)] for k in range(3)]
        qa_all = [l_mul(l_mul(qa[0][u], qa[1][u]), qa[2][u]) for u in range(16)]
        qa_ex = [
            [l_mul(qa[1][u], qa[2][u]) for u in range(16)],
            [l_mul(qa[0][u], qa[2][u]) for u in range(16)],
            [l_mul(qa[0][u], qa[1][u]) for u in range(16)],
        ]
        fx = []
        fy = []
        for i in range(5):
            for j in range(5):
                fx.append([l_mul(qa_all[u], wp16[u][i]) for u in range(16)])
                fy.append([wp16[u][j] for u in range(16)])
        for k in range(3):
            for m in range(5):
                fx.append([l_mul(l_var(1, 1), qa_ex[k][u]) for u in range(16)])
                fy.append([wp16[u][m] for u in range(16)])
        pw3 = []
        for p in range(16):
            for q in range(16):
                if L[p][q]:
                    df = l_add(w16[p], w16[q])
                    pw3.append((p, q, l_mul(l_mul(lam16[p], lam16[q]), l_mul(l_mul(df, df), df))))
        M_eps0 = [[0] * 40 for _ in range(40)]
        for a in range(40):
            fxa, fya = fx[a], fy[a]
            for b in range(a + 1, 40):
                fxb, fyb = fx[b], fy[b]
                s = L_ZERO
                for p, q, wt in pw3:
                    s = l_add(s, l_mul(wt, l_mul(l_mul(fxa[p], fya[q]), l_mul(fxb[q], fyb[p]))))
                va, ca, ea = s
                if va is not None:
                    require(va >= 0, f"Engine 2 trial {trial}: neg eps val {va} at ({a},{b})")
                    if a >= 25 and b >= 25:
                        require(va >= 1, f"Engine 2 trial {trial}: nonzero border corner at ({a},{b})")
                    if va == 0:
                        M_eps0[a][b] = ca[0]
                        M_eps0[b][a] = ca[0]
                elif ea is not None:
                    require(ea >= 1, f"Engine 2 trial {trial}: precision loss at ({a},{b})")
        d_eps0 = gf16_det(M_eps0)
        M40 = build_M40_111_gf16(L, w13)
        d_M40 = gf16_det(M40)
        lam13 = compute_lam_gf16(w13)
        # In each of the 5 columns of L_k, prod_{l!=k}(w_{r_k}+w_{r_l}) cancels identically against
        # the extra denominator factors in lam_{a_k}^{(16)} = lam_{r_k}^{(13)} / (eps al_k prod_{l!=k}(w_{r_k}+w_{r_l})),
        # leaving simply (lam_{r1} lam_{r2} lam_{r3} / (al1 al2 al3))^{10} * det M^{(1,1,1)}_{40, L}!
        lam_al = gf16_mul(
            gf16_mul(gf16_mul(lam13[10], lam13[11]), lam13[12]),
            gf16_inv(gf16_mul(gf16_mul(al[0], al[1]), al[2])),
        )
        pred_eps0 = gf16_mul(gf16_pow(lam_al, 10), d_M40)
        require(d_eps0 != 0 and d_eps0 == pred_eps0,
                f"Engine 2 Lemma 2.1 mismatch (trial {trial}): got {d_eps0}, expected {pred_eps0}")

        # --- Section 2.2: Exact t^{30} equal-scale 3-peel (N = 16 -> 10) ---
        wR = deterministic_distinct_gf16(10, 8001 + trial * 41)
        a_r = (777, 1337, 2999) if trial == 0 else (1501, 3217, 6101)
        w = [l_const(x) for x in wR] + [l_var(-2, a_r[0]), l_var(-2, a_r[1]), l_var(-2, a_r[2])]
        lam = []
        for p in range(13):
            pr = l_const(1)
            for q in range(13):
                if q != p:
                    pr = l_mul(pr, l_add(w[p], w[q]))
            lam.append(l_inv(pr, prec))
        wp = [[l_const(1)] * 12 for _ in range(13)]
        for p in range(13):
            for k in range(1, 12):
                wp[p][k] = l_mul(wp[p][k - 1], w[p])
        pw = []
        for p in range(13):
            for q in range(13):
                if L[p][q]:
                    df = l_add(w[p], w[q])
                    pw.append((p, q, l_mul(l_mul(lam[p], lam[q]), l_mul(l_mul(df, df), df))))
        basis = [(i, j) for i in range(5) for j in range(5)]
        scales = [(-6 if j <= 1 else (2 * j - 9)) for (_, j) in basis] + [9] * 15
        require(sum(scales) == 30, f"Engine 2 sum(scales)={sum(scales)} != 30")
        M_s0 = [[0] * 40 for _ in range(40)]
        for a in range(25):
            i1, j1 = basis[a]
            for b in range(a + 1, 25):
                i2, j2 = basis[b]
                s = L_ZERO
                for p, q, wt in pw:
                    s = l_add(s, l_mul(wt, l_mul(wp[p][i1 + j2], wp[q][j1 + i2])))
                sv = l_shift(s, scales[a] + scales[b])
                va, ca, ea = sv
                if va is not None:
                    require(va >= 0, f"Engine 2 Lemma 2.2 neg Bulk s-val {va} at ({a},{b})")
                    if j1 >= 2 or j2 >= 2:
                        require(va >= 1, f"Engine 2 Lemma 2.2 non-vanishing B2..4 at ({a},{b})")
                    if va == 0:
                        M_s0[a][b] = ca[0]
                        M_s0[b][a] = ca[0]
                elif ea is not None:
                    require(ea >= 1, f"Engine 2 Lemma 2.2 precision loss at ({a},{b})")
        for kk, (rk, ak) in enumerate(((10, 13), (11, 14), (12, 15))):
            bu = [u for u in range(13) if u != rk and L[u][ak] != L[u][rk]]
            bu3 = [(u, l_mul(lam[u], l_mul(l_mul(l_add(w[u], w[rk]), l_add(w[u], w[rk])), l_add(w[u], w[rk])))) for u in bu]
            for a, (i1, j1) in enumerate(basis):
                for m in range(5):
                    col = 25 + 5 * kk + m
                    s = L_ZERO
                    for u, wt in bu3:
                        s = l_add(s, l_mul(wt, l_mul(wp[u][i1 + m], wp[rk][j1])))
                    sv = l_shift(s, scales[a] + scales[col])
                    va, ca, ea = sv
                    if va is not None:
                        require(va >= 0, f"Engine 2 Lemma 2.2 neg L-val {va} at ({a},{col})")
                        if j1 <= 1:
                            require(va >= 1, f"Engine 2 Lemma 2.2 non-vanishing B01 x L at ({a},{col})")
                        if va == 0:
                            M_s0[a][col] = ca[0]
                            M_s0[col][a] = ca[0]
                    elif ea is not None:
                        require(ea >= 1, f"Engine 2 Lemma 2.2 precision loss at ({a},{col})")
        d_s0 = gf16_det(M_s0)
        LR = [[L[i][j] for j in range(10)] for i in range(10)]
        d_B10 = gf16_det(build_B3_gf16(LR, wR, 4, 1))
        lamR = compute_lam_gf16(wR)
        h_list = []
        for rk, ak in ((10, 13), (11, 14), (12, 15)):
            Tk = [u for u in range(10) if L[u][ak] != L[u][rk]]
            require(len(Tk) == 5, "Engine 2 |T_k| != 5")
            hk = hankel_det_gf16(Tk, wR, lamR, 5)
            require(hk == vand_sq_hankel_formula_gf16(Tk, wR, lamR) and hk != 0, "H_5(T_k) Vandermonde-sq mismatch")
            h_list.append(hk)
        vand_a = gf16_mul(gf16_mul(a_r[0] ^ a_r[1], a_r[0] ^ a_r[2]), a_r[1] ^ a_r[2])
        pred_s0 = gf16_mul(
            gf16_pow(vand_a, 10),
            gf16_mul(d_B10, gf16_pow(gf16_mul(gf16_mul(h_list[0], h_list[1]), h_list[2]), 2)),
        )
        require(d_s0 != 0 and d_s0 == pred_s0,
                f"Engine 2 Lemma 2.2 mismatch (trial {trial}): got {d_s0}, expected {pred_s0}")
        print(f"  [PASS] Trial {trial}: Lemma 2.1 eps^-30 match ({d_eps0}) & Lemma 2.2 t^30 match ({d_s0}, B10={d_B10}, H5={tuple(h_list)})")
    print(f"  [PASS] Engine 2 (Lemmas 2.1-2.2, 40x40 Zero-Corner 3-Target (1,1,1) N=16->10) CERTIFIED [{fmt_ms(t0)}]")


# ==============================================================================
# Section 3.1: Lemma 3.1 — Exact 1-Source-Peel Limit (N = 16 -> 15) on 40x40 B^{(3)}
# ==============================================================================

def verify_section_3_1():
    t0 = time.monotonic_ns()
    print("\n=== [Section 3.1] Lemma 3.1: Exact 1-Source-Peel Limit s^{80} on 40x40 B^{(3)}_{16, L}|_{P_{7,4}} ===")
    prec = 8
    basis = [(i, j) for i in range(8) for j in range(5)]
    for trial in range(2):
        L = deterministic_tournament(16, 9001 + trial * 23)
        # Switch vertex 15 to be a source (15 -> b for all b < 15)
        S_sw = {u for u in range(15) if L[15][u] == 0}
        Ls = seidel_switch(L, S_sw)
        require_tournament(Ls, 16)
        for u in range(15):
            require(Ls[15][u] == 1 and Ls[u][15] == 0, "Source switch failed")
        w15 = deterministic_distinct_gf16(15, 9501 + trial * 43)
        ar = 777 if trial == 0 else 2311
        # Check exact vanishing of every (r, b) cross-sum in GF(2^16)
        lam15 = compute_lam_gf16(w15)
        for i1, j1 in basis:
            for i2, j2 in basis:
                # sum_{b in B} lam_b^{(B)} (w_r^2 + w_b^2) w_b^{j1+i2} must be identically 0 for all w_r!
                s0 = 0
                s2 = 0
                for b in range(15):
                    s0 ^= gf16_mul(lam15[b], gf16_pow(w15[b], j1 + i2))
                    s2 ^= gf16_mul(lam15[b], gf16_pow(w15[b], j1 + i2 + 2))
                require(s0 == 0 and s2 == 0, f"Cross-sum nonzero at ({i1},{j1}),({i2},{j2})")
        # Direct Laurent verification: w_15 = ar * s^{-1}, check B^{(3)}_{16, Ls} = ar^{-2} s^2 B^{(3)}_{15, L_r} + O(s^3)
        w = [l_const(x) for x in w15] + [l_var(-1, ar)]
        lam = []
        for p in range(16):
            pr = l_const(1)
            for q in range(16):
                if q != p:
                    pr = l_mul(pr, l_add(w[p], w[q]))
            lam.append(l_inv(pr, prec))
        wp = [[l_const(1)] * 14 for _ in range(16)]
        for p in range(16):
            for k in range(1, 14):
                wp[p][k] = l_mul(wp[p][k - 1], w[p])
        pw = []
        for p in range(16):
            for q in range(16):
                if Ls[p][q]:
                    df = l_add(w[p], w[q])
                    pw.append((p, q, l_mul(l_mul(lam[p], lam[q]), l_mul(l_mul(df, df), df))))
        L15 = [[Ls[i][j] for j in range(15)] for i in range(15)]
        B15 = build_B3_gf16(L15, w15, 7, 4)
        inv_ar2 = gf16_inv(gf16_mul(ar, ar))
        M_lead = [[0] * 40 for _ in range(40)]
        for a, (i1, j1) in enumerate(basis):
            for b in range(a + 1, 40):
                i2, j2 = basis[b]
                s = L_ZERO
                for p, q, wt in pw:
                    s = l_add(s, l_mul(wt, l_mul(wp[p][i1 + j2], wp[q][j1 + i2])))
                va, ca, ea = s
                exp_entry = gf16_mul(inv_ar2, B15[a][b])
                if exp_entry == 0:
                    require(ea is None or ea >= 3, f"Insufficient precision for zero s^2 check at ({a},{b}): end={ea}")
                    require(va is None or va >= 3, f"Unexpected s^2 term at ({a},{b})")
                else:
                    require(va == 2 and ca[0] == exp_entry,
                            f"1-source-peel entry mismatch at ({a},{b}): got {(va, ca[:1])}, exp {exp_entry}")
                M_lead[a][b] = exp_entry
                M_lead[b][a] = exp_entry
        d_lead = gf16_det(M_lead)
        d_B15 = gf16_det(B15)
        pred = gf16_mul(gf16_pow(gf16_inv(ar), 80), d_B15)
        require(d_lead != 0 and d_lead == pred, f"1-source-peel det mismatch: {d_lead} != {pred}")
        print(f"  [PASS] Trial {trial}: ALL 1,600 (r,b) cross-sums = 0 & entry-for-entry s^2 match (det={d_lead})")
    print(f"  [PASS] Lemma 3.1 (40x40 1-Source-Peel N=16->15) CERTIFIED [{fmt_ms(t0)}]")


# ==============================================================================
# Section 3.2: Direct 40x40 GF(32) Certificates & Engine Witness Checks on
#              Canonical Blowup / Extremal 16-Tournaments
# ==============================================================================

def make_blowup(sizes, qr7_blocks=False):
    N = sum(sizes)
    require(N == 16, "Blowup size != 16")
    L = [[0] * 16 for _ in range(16)]
    offs = []
    cur = 0
    for s in sizes:
        offs.append((cur, s))
        cur += s
    qr7 = {1, 2, 4}
    for bi, (o1, s1) in enumerate(offs):
        for i in range(s1):
            for j in range(i + 1, s1):
                if qr7_blocks and s1 == 7:
                    b = 1 if ((j - i) % 7) in qr7 else 0
                else:
                    # explicit cyclic convention (without using '//'): i->j (i<j) iff 2*(j-i) <= s1 - 1
                    # (regular for odd s1, near-regular for even s1, isomorphic to T_2 for s1 = 2)
                    b = 1 if (2 * (j - i) <= s1 - 1) else 0
                L[o1 + i][o1 + j] = b
                L[o1 + j][o1 + i] = 1 ^ b
        for bj in range(bi + 1, len(offs)):
            o2, s2 = offs[bj]
            for i in range(s1):
                for j in range(s2):
                    L[o1 + i][o2 + j] = 1
                    L[o2 + j][o1 + i] = 0
    require_tournament(L, 16)
    return L


def find_engine1_witness(L):
    adj = [sum((1 << j) for j in range(16) if L[i][j]) for i in range(16)]
    pairs = []
    for u in range(16):
        for v in range(u + 1, 16):
            dm = (adj[u] ^ adj[v]) & ~((1 << u) | (1 << v))
            w = dm.bit_count()
            if 6 <= w <= 8:
                pairs.append((u, v, dm, (1 << u) | (1 << v)))
    for i in range(len(pairs)):
        u1, v1, dm1, m1 = pairs[i]
        for j in range(i + 1, len(pairs)):
            u2, v2, dm2, m2 = pairs[j]
            if m1 & m2:
                continue
            d12 = ((dm1 >> u2) ^ (dm1 >> v2)) & 1
            if d12 != 0:
                continue
            rmask = 0xFFFF ^ (m1 | m2)
            if (dm1 & rmask).bit_count() == 6 and (dm2 & rmask).bit_count() == 6:
                return ((u1, v1), (u2, v2))
    return None


def find_engine2_witness(L):
    adj = [sum((1 << j) for j in range(16) if L[i][j]) for i in range(16)]
    pairs = []
    for u in range(16):
        for v in range(u + 1, 16):
            dm = (adj[u] ^ adj[v]) & ~((1 << u) | (1 << v))
            w = dm.bit_count()
            if 5 <= w <= 9:
                pairs.append((u, v, dm, (1 << u) | (1 << v)))
    np = len(pairs)
    for i in range(np):
        u1, v1, dm1, m1 = pairs[i]
        for j in range(i + 1, np):
            u2, v2, dm2, m2 = pairs[j]
            if m1 & m2:
                continue
            if (((dm1 >> u2) ^ (dm1 >> v2)) & 1) != 0:
                continue
            m12 = m1 | m2
            for k in range(j + 1, np):
                u3, v3, dm3, m3 = pairs[k]
                if m12 & m3:
                    continue
                if (((dm1 >> u3) ^ (dm1 >> v3)) & 1) != 0:
                    continue
                if (((dm2 >> u3) ^ (dm2 >> v3)) & 1) != 0:
                    continue
                rmask = 0xFFFF ^ (m12 | m3)
                if ((dm1 & rmask).bit_count() == 5
                        and (dm2 & rmask).bit_count() == 5
                        and (dm3 & rmask).bit_count() == 5):
                    return ((u1, v1), (u2, v2), (u3, v3))
    return None


def verify_section_3_2():
    t0 = time.monotonic_ns()
    print("\n=== [Section 3.2] Direct 40x40 GF(32) B*B^{-1}=I_{40} Certificates & Engine Witnesses ===")
    families = [
        ("Transitive T_16",   [1] * 16,            False, True,  True),
        ("T_5[C_3^4, C_4]",   [3, 3, 3, 3, 4],     False, True,  False),
        ("T_4[C_4^4]",        [4, 4, 4, 4],        False, True,  True),
        ("T_2[C_7, C_9]",     [7, 9],              False, False, True),
        ("T_2[C_8, C_8]",     [8, 8],              False, True,  True),
        ("C_16",              [16],                False, True,  True),
        ("T_6[C_3^5, 1]",     [3, 3, 3, 3, 3, 1],  False, False, False),
        ("T_3[C_5,C_5,C_6]",  [5, 5, 6],           False, False, False),
        ("T_3[C_3,C_6,C_7]",  [3, 6, 7],           False, False, False),
        ("T_3[QR_7,QR_7,T2]", [7, 7, 2],           True,  False, False),
    ]
    w32_base = list(range(16))  # canonical distinct 16 points 0..15 in GF(32)
    for idx, (name, sizes, use_qr7, exp_e1, exp_e2) in enumerate(families):
        L = make_blowup(sizes, qr7_blocks=use_qr7)
        w1 = find_engine1_witness(L)
        w2 = find_engine2_witness(L)
        require((w1 is not None) == exp_e1, f"{name}: Engine 1 witness mismatch (got {w1 is not None}, exp {exp_e1})")
        require((w2 is not None) == exp_e2, f"{name}: Engine 2 witness mismatch (got {w2 is not None}, exp {exp_e2})")
        # Enforce direct 40x40 GF(32) inversion certification at the advertised canonical points w_u = u (0..15)
        B40 = build_B3_gf32(L, w32_base, 7, 4)
        gf32_inv_and_verify(B40)
        print(f"  [PASS] {name:18s}: E1={str(w1 is not None):5s} E2={str(w2 is not None):5s} | 40x40 GF(32) B*B^-1=I_40 CERTIFIED at w_u=u (0..15)")
    # Also verify non-vacuity on 50 deterministic pseudorandom 16-tournaments: require BOTH E1 and E2 on all 50
    e1_hits = 0
    e2_hits = 0
    both_or = 0
    for s in range(50):
        Lr = deterministic_tournament(16, 123456 + s * 97)
        h1 = find_engine1_witness(Lr) is not None
        h2 = find_engine2_witness(Lr) is not None
        if h1:
            e1_hits += 1
        if h2:
            e2_hits += 1
        if h1 or h2:
            both_or += 1
    require(e1_hits == 50 and e2_hits == 50,
            f"Pseudorandom 16-tournament Engine coverage E1={e1_hits}/50, E2={e2_hits}/50 (expected 50/50 each)")
    print(f"  [PASS] 50/50 pseudorandom 16-tournaments satisfy BOTH engines (E1={e1_hits}/50, E2={e2_hits}/50, E1|E2={both_or}/50) [{fmt_ms(t0)}]")


def main():
    t_all = time.monotonic_ns()
    verify_section_0_0()
    verify_section_0_1()
    verify_engine1()
    verify_engine2()
    verify_section_3_1()
    verify_section_3_2()
    print("\n" + "=" * 92)
    print(f"ALL CHECKS PASSED: Conjecture D N = 16, (8, 5) Algebraic Reduction Engines & Certificates [{fmt_ms(t_all)}]")
    print("  Spot-checked: Lemma 0.1 (40x40 & 42x42 symmetry/invariance + 54x54 fixture),")
    print("                Engine 1 (Lemmas 1.1-1.2: 42x42 Zero-Corner 2-Target (1,1) N=16->12, |T1|=|T2|=6),")
    print("                Engine 2 (Lemmas 2.1-2.2: 40x40 Zero-Corner 3-Target (1,1,1) N=16->10, |T1|=|T2|=|T3|=5),")
    print("                Lemma 3.1 (40x40 Exact 1-Source-Peel N=16->15);")
    print("  Certified:    10/10 canonical blowup 40x40 GF(32) B*B^{-1}=I_{40} at w_u=u (0 floats, 0 asserts, 0 div).")
    print("=" * 92)


if __name__ == "__main__":
    main()
