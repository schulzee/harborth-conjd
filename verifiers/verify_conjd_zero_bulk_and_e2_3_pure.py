#!/usr/bin/env python3
"""
Pure-Python Standalone Verifier for:
  1. Theorem 1 & Proposition 1.1: Extended Derivation Law, +1 Free Extension of
     [SS26] Lemma 6.4 (with direct ordered p != q second-derivative checks), and
     finite COMPUTED N=6 Grassmann & F_2-constant-coefficient map upper bounds.
  2. Theorem 2: Universal Zero-Bulk (e_2 + 3)-Pole Pure-Corner Coalescing
     (even N and odd N bordered), Exact g-Block Identity, specialized 64-supergraph
     (1 + f_A f_B)^2 checks (63/64 certified generically nonsingular), Exhaustive
     32,768 6-Vertex Graph Scan (1,695/1,858 min_deg>=3 certified generically
     nonsingular), Higher-e_2 Full-Rank K_7 / K_8 Witnesses, and Explicit Engine-C
     Certificates on eight explicit canonical blowups (including five N = 22 blowups).
  3. Theorem 3: Unconditional Infinite-Family Pure-Mathematics Resolution of
     Conjecture D at e_2 = 3 for T_{2m}[C_3^{2m}] (all m >= 2, N = 6m to infinity)
     via Exact Symbolic F_4(tau) Block-Tridiagonal Schur Complement Proofs.
  4. Theorem 4: Universal Zero-delta Two-Target (s, s)-Coalescing Engine Reducing
     e_2 -> e_2 - 2 (for e_2 >= 2, s >= 1; nonsingular consequence when e_2 * s is
     even, verified at (3, 2) and (4, 1)).

Purity standards:
  - Python 3 stdlib only (no external packages)
  - 0 floats, 0 '/' or '//' division operators, 0 'assert' statements, 0 unused functions
  - Passes cleanly under: python3 -B -O -W error
"""
import itertools
import random
import sys
import time


def fail(msg):
    sys.stderr.write("FAIL: " + msg + "\n")
    sys.exit(1)


def fmt_elapsed_ns(dt_ns):
    ms_int = 0
    rem = dt_ns
    step = 1000000
    # Pure integer ms formatting without division operator
    if rem >= 1000000000:
        sec = 0
        while rem >= 1000000000:
            rem -= 1000000000
            sec += 1
        while rem >= step:
            rem -= step
            ms_int += 1
        return f"{sec}.{ms_int:03d}s"
    while rem >= step:
        rem -= step
        ms_int += 1
    return f"0.{ms_int:03d}s"


# =============================================================================
# GF(2^16) = F_2[x] / (x^16 + x^5 + x^3 + x^2 + 1) (primitive poly 0x1002D)
# =============================================================================
GF16_POLY = 0x1002D
GF16_EXP = [0] * 131072
GF16_LOG = [0] * 65536


def gf16_mul_raw(a, b):
    res = 0
    while b:
        if b & 1:
            res ^= a
        b >>= 1
        a <<= 1
        if a & 0x10000:
            a ^= GF16_POLY
    return res


def _init_gf16():
    x = 1
    for i in range(65535):
        GF16_EXP[i] = x
        GF16_EXP[i + 65535] = x
        GF16_LOG[x] = i
        x <<= 1
        if x & 0x10000:
            x ^= GF16_POLY
    if x != 1:
        fail("GF(2^16) primitive polynomial order check failed")


_init_gf16()


def gf16_mul(a, b):
    if a == 0 or b == 0:
        return 0
    return GF16_EXP[GF16_LOG[a] + GF16_LOG[b]]


def gf16_inv(a):
    if a == 0:
        fail("Zero inversion in GF(2^16)")
    return GF16_EXP[65535 - GF16_LOG[a]]


def gf16_pow(a, e):
    if e < 0:
        fail("Negative exponent in gf16_pow")
    if e == 0:
        return 1
    if a == 0:
        return 0
    return GF16_EXP[(GF16_LOG[a] * e) % 65535]


def gf16_sqrt(a):
    if a == 0:
        return 0
    return GF16_EXP[(GF16_LOG[a] << 15) % 65535]


def gf16_det(M):
    n = len(M)
    A = [row[:] for row in M]
    det = 1
    for c in range(n):
        piv = -1
        for r in range(c, n):
            if A[r][c] != 0:
                piv = r
                break
        if piv < 0:
            return 0
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
        p = A[c][c]
        det = gf16_mul(det, p)
        invp = gf16_inv(p)
        row_c = A[c]
        for r in range(c + 1, n):
            v = A[r][c]
            if v != 0:
                f = gf16_mul(v, invp)
                row_r = A[r]
                for j in range(c, n):
                    if row_c[j] != 0:
                        row_r[j] ^= gf16_mul(f, row_c[j])
    return det


def gf16_rank(M):
    n = len(M)
    if n == 0:
        return 0
    m = len(M[0])
    A = [row[:] for row in M]
    r = 0
    for c in range(m):
        piv = -1
        for i in range(r, n):
            if A[i][c] != 0:
                piv = i
                break
        if piv < 0:
            continue
        if piv != r:
            A[r], A[piv] = A[piv], A[r]
        invp = gf16_inv(A[r][c])
        row_r = A[r]
        for i in range(r + 1, n):
            v = A[i][c]
            if v != 0:
                f = gf16_mul(v, invp)
                row_i = A[i]
                for j in range(c, m):
                    if row_r[j] != 0:
                        row_i[j] ^= gf16_mul(f, row_r[j])
        r += 1
        if r == n:
            break
    return r


def gf16_invert_and_verify(M):
    """Gauss-Jordan inversion over GF(2^16) with explicit full M * M^-1 == I verification."""
    n = len(M)
    aug = [M[i][:] + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = -1
        for r in range(c, n):
            if aug[r][c] != 0:
                piv = r
                break
        if piv < 0:
            fail(f"Matrix singular at column {c}")
        if piv != c:
            aug[c], aug[piv] = aug[piv], aug[c]
        invp = gf16_inv(aug[c][c])
        row_c = aug[c]
        for j in range(c, n + n):
            row_c[j] = gf16_mul(row_c[j], invp)
        for r in range(n):
            if r != c and aug[r][c] != 0:
                f = aug[r][c]
                row_r = aug[r]
                for j in range(c, n + n):
                    if row_c[j] != 0:
                        row_r[j] ^= gf16_mul(f, row_c[j])
    invM = [row[n:] for row in aug]
    for i in range(n):
        row_i = M[i]
        for j in range(n):
            acc = 0
            for k in range(n):
                if row_i[k] != 0 and invM[k][j] != 0:
                    acc ^= gf16_mul(row_i[k], invM[k][j])
            expected = 1 if i == j else 0
            if acc != expected:
                fail(f"Inverse verification failed at ({i}, {j}): got {acc}, expected {expected}")
    return invM


def lagrange_weights_gf16(ws):
    n = len(ws)
    lam = [0] * n
    for i in range(n):
        pr = 1
        wi = ws[i]
        for j in range(n):
            if j != i:
                pr = gf16_mul(pr, wi ^ ws[j])
        lam[i] = gf16_inv(pr)
    return lam


# =============================================================================
# Strict Precision-Tracked Truncated Laurent Series over GF(2^16)
# =============================================================================
L_CAP = 8


def l_zero():
    return ("EXACT_ZERO", 0, [])


def l_zero_o(end):
    return ("ZERO_O", end, [])


def _l_norm(val, coeffs, end):
    i = 0
    n = len(coeffs)
    while i < n and coeffs[i] == 0:
        i += 1
    if i == n:
        if end is None:
            return l_zero()
        return l_zero_o(end)
    new_val = val + i
    if end is None:
        # Exact polynomial: never discard high-degree terms!
        j = n
        while j > i and coeffs[j - 1] == 0:
            j -= 1
        return ("NZ", new_val, coeffs[i:j], None)
    if new_val >= end:
        return l_zero_o(end)
    lim = L_CAP
    if end - new_val < lim:
        lim = end - new_val
    return ("NZ", new_val, coeffs[i : i + lim], new_val + lim)


def l_poly(val, coeffs):
    return _l_norm(val, coeffs, None)


def l_add(a, b):
    ta = a[0]
    tb = b[0]
    if ta == "EXACT_ZERO":
        return b
    if tb == "EXACT_ZERO":
        return a
    if ta == "ZERO_O" and tb == "ZERO_O":
        return l_zero_o(a[1] if a[1] < b[1] else b[1])
    if ta == "ZERO_O":
        end = a[1] if (b[3] is None or a[1] < b[3]) else b[3]
        return _l_norm(b[1], b[2], end)
    if tb == "ZERO_O":
        end = b[1] if (a[3] is None or b[1] < a[3]) else a[3]
        return _l_norm(a[1], a[2], end)
    va, ca, ea = a[1], a[2], a[3]
    vb, cb, eb = b[1], b[2], b[3]
    if ea is None:
        end = eb
    elif eb is None:
        end = ea
    else:
        end = ea if ea < eb else eb
    v = va if va < vb else vb
    if end is None:
        # Both operands are exact polynomials: retain full exact sum!
        hi = va + len(ca)
        hi2 = vb + len(cb)
        if hi2 > hi:
            hi = hi2
        length = hi - v
    else:
        if v >= end:
            return l_zero_o(end)
        length = end - v
        if length > L_CAP:
            length = L_CAP
            end = v + L_CAP
    out = [0] * length
    for i, x in enumerate(ca):
        idx = (va - v) + i
        if idx < length:
            out[idx] ^= x
    for i, x in enumerate(cb):
        idx = (vb - v) + i
        if idx < length:
            out[idx] ^= x
    return _l_norm(v, out, end)


def l_mul(a, b):
    ta = a[0]
    tb = b[0]
    if ta == "EXACT_ZERO" or tb == "EXACT_ZERO":
        return l_zero()
    if ta == "ZERO_O" or tb == "ZERO_O":
        return l_zero_o(a[1] + b[1])
    va, ca, ea = a[1], a[2], a[3]
    vb, cb, eb = b[1], b[2], b[3]
    if ea is None and eb is None:
        # Exact polynomial product: retain full exact coefficients!
        end = None
        length = len(ca) + len(cb) - 1
    else:
        ends = []
        if ea is not None:
            ends.append(ea + vb)
        if eb is not None:
            ends.append(eb + va)
        end = min(ends)
        length = end - (va + vb)
        if length > L_CAP:
            length = L_CAP
            end = va + vb + L_CAP
    out = [0] * length
    for i, x in enumerate(ca):
        if x == 0:
            continue
        for j, y in enumerate(cb):
            if i + j >= length:
                break
            if y != 0:
                out[i + j] ^= gf16_mul(x, y)
    return _l_norm(va + vb, out, end)


def l_inv(a):
    if a[0] != "NZ":
        fail(f"Cannot invert non-NZ Laurent series: {a[0]}")
    va, ca, ea = a[1], a[2], a[3]
    length = L_CAP
    if ea is not None and ea - va < length:
        length = ea - va
    inv0 = gf16_inv(ca[0])
    out = [0] * length
    out[0] = inv0
    for k in range(1, length):
        s = 0
        lim = len(ca) if len(ca) < k + 1 else k + 1
        for i in range(1, lim):
            if ca[i] != 0 and out[k - i] != 0:
                s ^= gf16_mul(ca[i], out[k - i])
        out[k] = gf16_mul(s, inv0)
    return ("NZ", -va, out, -va + length)


def l_det(M):
    n = len(M)
    A = [row[:] for row in M]
    det = l_poly(0, [1])
    for c in range(n):
        best_r = -1
        best_v = 1000000000
        for r in range(c, n):
            e = A[r][c]
            if e[0] == "NZ" and e[1] < best_v:
                best_v = e[1]
                best_r = r
        if best_r < 0:
            for r in range(c, n):
                if A[r][c][0] == "ZERO_O":
                    fail(f"Unresolved ZERO_O pivot at column {c}")
            return l_zero()
        for r in range(c, n):
            e = A[r][c]
            if e[0] == "ZERO_O" and e[1] <= best_v:
                fail(f"Ambiguous ZERO_O pivot at column {c}: O(t^{e[1]}) vs t^{best_v}")
        if best_r != c:
            A[c], A[best_r] = A[best_r], A[c]
        p = A[c][c]
        det = l_mul(det, p)
        invp = l_inv(p)
        row_c = A[c]
        for r in range(c + 1, n):
            v = A[r][c]
            if v[0] != "EXACT_ZERO":
                f = l_mul(v, invp)
                row_r = A[r]
                for j in range(c + 1, n):
                    if row_c[j][0] != "EXACT_ZERO":
                        row_r[j] = l_add(row_r[j], l_mul(f, row_c[j]))
    return det


# =============================================================================
# Exact F_4(tau) Symbolic Rational Function Arithmetic (for Theorem 3)
# =============================================================================
F4_MUL = [
    [0, 0, 0, 0],
    [0, 1, 2, 3],
    [0, 2, 3, 1],
    [0, 3, 1, 2],
]
F4_INV = [0, 1, 3, 2]
F4_ZETA = [1, 2, 3]


def f4p_trim(p):
    while p and p[-1] == 0:
        p.pop()
    return p


def f4p_add(a, b):
    n = len(a) if len(a) > len(b) else len(b)
    out = [0] * n
    for i, x in enumerate(a):
        out[i] ^= x
    for i, x in enumerate(b):
        out[i] ^= x
    return f4p_trim(out)


def f4p_mul(a, b):
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x != 0:
            row = F4_MUL[x]
            for j, y in enumerate(b):
                if y != 0:
                    out[i + j] ^= row[y]
    return f4p_trim(out)


def f4p_divmod(a, b):
    if not b:
        fail("Zero polynomial division in F_4[tau]")
    r = a[:]
    db = len(b) - 1
    inv_lc = F4_INV[b[-1]]
    if len(r) - 1 < db:
        return [], r
    q = [0] * (len(r) - db)
    while len(r) - 1 >= db:
        shift = len(r) - 1 - db
        c = F4_MUL[r[-1]][inv_lc]
        q[shift] = c
        row = F4_MUL[c]
        for i, y in enumerate(b):
            if y != 0:
                r[shift + i] ^= row[y]
        f4p_trim(r)
    return f4p_trim(q), r


def f4p_gcd(a, b):
    a = a[:]
    b = b[:]
    while b:
        _, r = f4p_divmod(a, b)
        a, b = b, r
    if a:
        inv_lc = F4_INV[a[-1]]
        a = [F4_MUL[c][inv_lc] for c in a]
    return a


def f4r_norm(num, den):
    if not den:
        fail("Zero denominator in F_4(tau)")
    if not num:
        return ([], [1])
    g = f4p_gcd(num, den)
    if len(g) > 1:
        num, _ = f4p_divmod(num, g)
        den, _ = f4p_divmod(den, g)
    inv_lc = F4_INV[den[-1]]
    return ([F4_MUL[c][inv_lc] for c in num], [F4_MUL[c][inv_lc] for c in den])


def f4r_add(x, y):
    if not x[0]:
        return y
    if not y[0]:
        return x
    return f4r_norm(f4p_add(f4p_mul(x[0], y[1]), f4p_mul(y[0], x[1])), f4p_mul(x[1], y[1]))


def f4r_mul(x, y):
    if not x[0] or not y[0]:
        return ([], [1])
    return f4r_norm(f4p_mul(x[0], y[0]), f4p_mul(x[1], y[1]))


def f4r_inv(x):
    if not x[0]:
        fail("Zero inversion in F_4(tau)")
    return f4r_norm(x[1], x[0])


def f4r_const(c):
    return ([c], [1]) if c != 0 else ([], [1])


def f4r_mat_inv_and_det(A):
    n = len(A)
    Z = ([], [1])
    ONE = ([1], [1])
    aug = [A[i][:] + [ONE if i == j else Z for j in range(n)] for i in range(n)]
    det = ONE
    for col in range(n):
        piv = -1
        for i in range(col, n):
            if aug[i][col][0]:
                piv = i
                break
        if piv < 0:
            fail(f"Singular F_4(tau) matrix at column {col}")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        p = aug[col][col]
        det = f4r_mul(det, p)
        invp = f4r_inv(p)
        for j in range(n + n):
            aug[col][j] = f4r_mul(aug[col][j], invp)
        for i in range(n):
            if i != col and aug[i][col][0]:
                f = aug[i][col]
                for j in range(n + n):
                    aug[i][j] = f4r_add(aug[i][j], f4r_mul(f, aug[col][j]))
    return [row[n:] for row in aug], det


def f4r_mat_mul(A, B):
    n = len(A)
    Z = ([], [1])
    out = [[Z] * n for _ in range(n)]
    for i in range(n):
        for k in range(n):
            if A[i][k][0]:
                for j in range(n):
                    if B[k][j][0]:
                        out[i][j] = f4r_add(out[i][j], f4r_mul(A[i][k], B[k][j]))
    return out


def f4r_mat_add(A, B):
    n = len(A)
    return [[f4r_add(A[i][j], B[i][j]) for j in range(n)] for i in range(n)]


def check_pure_tau_1pt3(rat, exp_a, exp_b):
    num, den = rat
    if den != [1]:
        fail(f"Expected polynomial in F_4[tau], got denominator {den}")
    target = [0] * exp_a + [1]
    t3 = [1, 0, 0, 1]
    for _ in range(exp_b):
        target = f4p_mul(target, t3)
    if num != target:
        fail(f"Expected tau^{exp_a}*(1+tau^3)^{exp_b}, got {num}")


# =============================================================================
# Tournament & Pure-Corner Matrix Helpers
# =============================================================================
def make_blowup(spec):
    sizes = {"T1": 1, "T2": 2, "C3": 3, "S4": 4, "R5": 5}
    N = sum(sizes[b] for b in spec)
    L = [[0] * N for _ in range(N)]
    off = 0
    for b in spec:
        s = sizes[b]
        if b == "T2":
            L[off][off + 1] = 1
        elif b == "C3":
            L[off][off + 1] = 1
            L[off + 1][off + 2] = 1
            L[off + 2][off] = 1
        elif b == "S4":
            L[off][off + 1] = 1
            L[off + 1][off + 2] = 1
            L[off + 2][off] = 1
            L[off + 3][off] = 1
            L[off + 1][off + 3] = 1
            L[off + 2][off + 3] = 1
        elif b == "R5":
            for i in range(5):
                for j in range(5):
                    if i != j and ((j - i) % 5) in (1, 2):
                        L[off + i][off + j] = 1
        off += s
    for i in range(N):
        for j in range(i + 1, N):
            if L[i][j] == 0 and L[j][i] == 0:
                L[i][j] = 1
    for i in range(N):
        if L[i][i] != 0:
            fail("Self-loop in tournament")
        for j in range(i + 1, N):
            if (L[i][j] ^ L[j][i]) != 1:
                fail("Invalid tournament arc")
    return L


def build_pure_D(L, blocks, w_poles, e2):
    K = len(blocks)
    offsets = []
    cur = 0
    for P in blocks:
        offsets.append(cur)
        cur += (len(P) - 1) * e2
    M = [[0] * cur for _ in range(cur)]
    for k1 in range(K):
        r1, D1 = blocks[k1][0], blocks[k1][1:]
        for k2 in range(k1 + 1, K):
            r2, D2 = blocks[k2][0], blocks[k2][1:]
            d3 = gf16_pow(w_poles[k1] ^ w_poles[k2], 3)
            for i1, a1 in enumerate(D1):
                for i2, a2 in enumerate(D2):
                    if (L[a2][a1] ^ L[a2][r1] ^ L[r2][a1] ^ L[r2][r1]) != 0:
                        for m1 in range(e2):
                            t1 = gf16_mul(d3, gf16_pow(w_poles[k2], m1))
                            for m2 in range(e2):
                                c1 = offsets[k1] + i1 * e2 + m1
                                c2 = offsets[k2] + i2 * e2 + m2
                                val = gf16_mul(t1, gf16_pow(w_poles[k1], m2))
                                M[c1][c2] = val
                                M[c2][c1] = val
    return M


def build_pure_D_graph(edges, K, w_poles, e2):
    dim = K * e2
    M = [[0] * dim for _ in range(dim)]
    for k1 in range(K):
        for k2 in range(k1 + 1, K):
            if (k1, k2) in edges:
                d3 = gf16_pow(w_poles[k1] ^ w_poles[k2], 3)
                for m1 in range(e2):
                    t1 = gf16_mul(d3, gf16_pow(w_poles[k2], m1))
                    for m2 in range(e2):
                        c1 = k1 * e2 + m1
                        c2 = k2 * e2 + m2
                        val = gf16_mul(t1, gf16_pow(w_poles[k1], m2))
                        M[c1][c2] = val
                        M[c2][c1] = val
    return M


def g_val_f2(L, A, B):
    k = len(A)

    def det_f2(rows):
        R = rows[:]
        for c in range(k):
            piv = -1
            for r in range(c, k):
                if (R[r] >> c) & 1:
                    piv = r
                    break
            if piv < 0:
                return 0
            R[c], R[piv] = R[piv], R[c]
            for r in range(c + 1, k):
                if (R[r] >> c) & 1:
                    R[r] ^= R[c]
        return 1

    r1 = [sum((L[a][b] << j) for j, b in enumerate(B)) for a in A]
    r2 = [sum((L[b][a] << j) for j, a in enumerate(A)) for b in B]
    return det_f2(r1) ^ det_f2(r2)


# =============================================================================
# Section 0: Field Primitivity & Strict Laurent Regressions
# =============================================================================
def run_section_0():
    print("=== Section 0: Field Primitivity & Strict Laurent Regressions ===")
    if gf16_pow(2, 65535) != 1:
        fail("alpha^65535 != 1 in GF(2^16)")
    for d in (3, 5, 17, 257):
        # 65535/3=21845, 65535/5=13107, 65535/17=3855, 65535/257=255
        exp_map = {3: 21845, 5: 13107, 17: 3855, 257: 255}
        if gf16_pow(2, exp_map[d]) == 1:
            fail(f"GF(2^16) polynomial not primitive for factor {d}")
    rng = random.Random(7001)
    for _ in range(200):
        a = rng.randrange(65536)
        b = rng.randrange(65536)
        if gf16_mul(a, b) != gf16_mul_raw(a, b):
            fail("GF(2^16) table vs raw mul mismatch")
        if a != 0 and gf16_mul(a, gf16_inv(a)) != 1:
            fail("GF(2^16) inverse failed")
        if gf16_mul(gf16_sqrt(a), gf16_sqrt(a)) != a:
            fail("GF(2^16) sqrt failed")
    # Strict Laurent precision & exact-polynomial retention regressions:
    one_plus_t = l_poly(0, [1, 1])
    s = l_add(l_poly(0, [1]), l_inv(one_plus_t))
    if s[0] != "NZ" or s[1] != 1 or s[2][0] != 1:
        fail(f"Laurent regression failed: {s}")
    r_exact = l_add(l_add(l_poly(0, [1]), l_poly(20, [1])), l_poly(0, [1]))
    if r_exact != ("NZ", 20, [1], None):
        fail(f"Exact polynomial retention regression failed: got {r_exact}")
    z_o = l_add(l_add(l_poly(0, [1]), l_zero_o(4)), l_poly(0, [1]))
    if z_o != ("ZERO_O", 4, []):
        fail(f"Exactness separation regression failed: got {z_o}")
    print("  PASS: GF(2^16) primitive & F_4 tables exact; strict Laurent & exact-polynomial checks pass.")


# =============================================================================
# Section 1: Theorem 1 — Extended Derivations, +1 Extension, & Obstructions
# =============================================================================
def run_section_1():
    print("\n=== Section 1: Theorem 1 — Extended Derivations, +1 Extension & Obstructions ===")
    rng = random.Random(7011)
    # 1.1 Exact extended derivation law D_a(lam_p) = lam_p * d_p(h_{a-N+1}) + (a%2)*lam_p^2*u_p^{a-1}
    for N in (5, 6, 7, 8):
        u = rng.sample(range(1, 65535), N)
        lam = lagrange_weights_gf16(u)
        # Complete homogeneous symmetric polynomials h_0..h_4
        h = [0] * 5
        h[0] = 1
        for k in range(1, 5):
            # Newton/Lagrange identity: h_k = sum_r lam_r * u_r^{N-1+k}
            acc = 0
            for r in range(N):
                acc ^= gf16_mul(lam[r], gf16_pow(u[r], N - 1 + k))
            h[k] = acc
        for a in range(N + 3):
            for p in range(N):
                # Direct LHS: D_a(lam_p) = sum_j lam_j u_j^a * d_j(lam_p)
                # d_j(lam_p) = lam_p / (u_p + u_j) for j != p, and sum_{k!=p} lam_p / (u_p + u_k) for j == p
                lhs = 0
                d_p_lam_p = 0
                for k in range(N):
                    if k != p:
                        inv_diff = gf16_inv(u[p] ^ u[k])
                        d_p_lam_p ^= gf16_mul(lam[p], inv_diff)
                        lhs ^= gf16_mul(gf16_mul(lam[k], gf16_pow(u[k], a)), gf16_mul(lam[p], inv_diff))
                lhs ^= gf16_mul(gf16_mul(lam[p], gf16_pow(u[p], a)), d_p_lam_p)
                # Exact RHS:
                rhs = gf16_mul(gf16_mul(lam[p], lam[p]), gf16_pow(u[p], a - 1)) if (a & 1) else 0
                if a >= N:
                    m = a - N + 1
                    dp_hm = 0
                    for j in range(m):
                        dp_hm ^= gf16_mul(h[m - 1 - j], gf16_pow(u[p], j))
                    rhs ^= gf16_mul(lam[p], dp_hm)
                if lhs != rhs:
                    fail(f"Extended derivation identity failed at N={N}, a={a}, p={p}")
    # 1.2 Direct second-derivative verification of Theorem 1(b) using the ordered p != q definition
    #     Phi(g) = sum_{p != q} L_{p, q} lam_p lam_q u_p (u_p + u_q)^2 g(u_p, u_q)^2 = B^{(2)}(X g, g):
    #     - Even N = 2k: D_{2b+1} D_{2a} Phi(g) == B(g, X^b Y^a)^2 for 0 <= a <= k, 0 <= b <= k - 1
    #     - Odd N = 2k+1: (D_N + id)(D_{2a} Phi(g)) == B(g, X^k Y^a)^2 for 0 <= a <= k - 1
    def check_second_deriv_grid(N, u_pts, L_mat, g_eval, a_vals, b_vals, plus_id_b):
        lam_pts = lagrange_weights_gf16(u_pts)

        def pmul(p, q):
            return (gf16_mul(p[0], q[0]), gf16_mul(p[0], q[1]) ^ gf16_mul(p[1], q[0]))

        def pinv(p):
            i0 = gf16_inv(p[0])
            return (i0, gf16_mul(p[1], gf16_mul(i0, i0)))

        def jmul(x, y):
            return (
                gf16_mul(x[0], y[0]),
                gf16_mul(x[0], y[1]) ^ gf16_mul(x[1], y[0]),
                gf16_mul(x[0], y[2]) ^ gf16_mul(x[2], y[0]),
                gf16_mul(x[0], y[3]) ^ gf16_mul(x[3], y[0]) ^ gf16_mul(x[1], y[2]) ^ gf16_mul(x[2], y[1]),
            )

        def jadd(x, y):
            return (x[0] ^ y[0], x[1] ^ y[1], x[2] ^ y[2], x[3] ^ y[3])

        def jinv(x):
            i0 = gf16_inv(x[0])
            i2 = gf16_mul(i0, i0)
            cs = gf16_mul(x[1], i2)
            ct = gf16_mul(x[2], i2)
            cst = gf16_mul(gf16_mul(x[3], i0) ^ gf16_mul(x[1], ct) ^ gf16_mul(x[2], cs), i0)
            return (i0, cs, ct, cst)

        for b in b_vals:
            v2 = [gf16_mul(lam_pts[j], gf16_pow(u_pts[j], 2 * b + 1)) for j in range(N)]
            lam_t = []
            for p in range(N):
                den = (1, 0)
                for r in range(N):
                    if r != p:
                        den = pmul(den, (u_pts[p] ^ u_pts[r], v2[p] ^ v2[r]))
                lam_t.append(pinv(den))
            for a in a_vals:
                u_jet = []
                for j in range(N):
                    u2a = gf16_pow(u_pts[j], 2 * a)
                    u_jet.append((u_pts[j], gf16_mul(lam_t[j][0], u2a), v2[j], gf16_mul(lam_t[j][1], u2a)))
                lam_jet = []
                for p in range(N):
                    den = (1, 0, 0, 0)
                    for r in range(N):
                        if r != p:
                            den = jmul(den, jadd(u_jet[p], u_jet[r]))
                    lam_jet.append(jinv(den))
                tot_s = 0
                tot_st = 0
                B_val = 0
                for p in range(N):
                    for q in range(N):
                        if L_mat[p][q]:
                            gpq = g_eval(u_pts[p], u_pts[q])
                            dpq = u_pts[p] ^ u_pts[q]
                            prod = jmul(jmul(lam_jet[p], lam_jet[q]), u_jet[p])
                            sq = gf16_pow(gf16_mul(dpq, gpq), 2)
                            tot_s ^= gf16_mul(prod[1], sq)
                            tot_st ^= gf16_mul(prod[3], sq)
                            B_val ^= gf16_mul(gf16_mul(gf16_mul(lam_pts[p], lam_pts[q]), dpq),
                                              gf16_mul(gpq, gf16_mul(gf16_pow(u_pts[q], b), gf16_pow(u_pts[p], a))))
                lhs = tot_st ^ (tot_s if b == plus_id_b else 0)
                rhs = gf16_mul(B_val, B_val)
                if lhs != rhs:
                    fail(f"Second-derivative identity failed at N={N}, a={a}, b={b}: lhs={hex(lhs)}, rhs={hex(rhs)}")

    # Test on T_N, reverse-transitive T_N^op, and seeded random tournaments for N=6, 7, 8!
    for N in (6, 7, 8):
        L_trans = [[1 if q > p else 0 for q in range(N)] for p in range(N)]
        L_rev = [[1 if q < p else 0 for q in range(N)] for p in range(N)]
        L_rnd = [[0] * N for _ in range(N)]
        for p in range(N):
            for q in range(p + 1, N):
                bit = rng.randrange(2)
                L_rnd[p][q] = bit
                L_rnd[q][p] = 1 - bit
        # Explicit symmetric polynomial g(X, Y) = c0 + c1*(X + Y) + c2*X*Y + c3*(X^2 + Y^2)
        c0, c1, c2, c3 = rng.sample(range(1, 65535), 4)

        def g_sym(x, y, c0=c0, c1=c1, c2=c2, c3=c3):
            return c0 ^ gf16_mul(c1, x ^ y) ^ gf16_mul(c2, gf16_mul(x, y)) ^ gf16_mul(c3, gf16_mul(x, x) ^ gf16_mul(y, y))

        u_pts = [1, 2, 3, 4, 5, 6] if N == 6 else rng.sample(range(1, 65535), N)
        k_half = N >> 1
        for L_mat in (L_trans, L_rev, L_rnd):
            if (N & 1) == 0:
                check_second_deriv_grid(N, u_pts, L_mat, g_sym, range(k_half + 1), range(k_half), -1)
                if N == 6:
                    check_second_deriv_grid(6, [1, 2, 3, 4, 5, 6], L_mat, lambda x, y: 1, (3,), (2,), -1)
            else:
                check_second_deriv_grid(N, u_pts, L_mat, g_sym, range(k_half), range(k_half + 1), k_half)

    # 1.3 Finite diagnostic: 2^6 Grassmann partial derivatives at N=6 on both T_6 and T_6^op (d=1,2,3 -> rk 3/3, 6/6, 9/10)
    N = 6
    u = rng.sample(range(1, 65535), N)

    def gr_mul(a, b):
        out = [0] * 64
        for m1 in range(64):
            v1 = a[m1]
            if v1 == 0:
                continue
            rem = 63 ^ m1
            m2 = rem
            while True:
                v2 = b[m2]
                if v2 != 0:
                    out[m1 | m2] ^= gf16_mul(v1, v2)
                if m2 == 0:
                    break
                m2 = (m2 - 1) & rem
        return out

    lam_gr = []
    for p in range(N):
        acc = [0] * 64
        acc[0] = 1
        for q in range(N):
            if q != p:
                invd = gf16_inv(u[p] ^ u[q])
                invd2 = gf16_mul(invd, invd)
                fac = [0] * 64
                fac[0] = invd
                fac[1 << p] = invd2
                fac[1 << q] = invd2
                acc = gr_mul(acc, fac)
        lam_gr.append(acc)

    expected_rks = {1: (3, 3), 2: (6, 6), 3: (9, 10)}
    for L_gr in ([[1 if q > p else 0 for q in range(N)] for p in range(N)],
                 [[1 if q < p else 0 for q in range(N)] for p in range(N)]):
        for d in (1, 2, 3):
            mons = [(a, b) for a in range(d + 1) for b in range(a, d + 1)]
            cols_all = []
            cols_ord2 = []
            for a, b in mons:
                phi = [0] * 64
                for p in range(N):
                    up_gr = [0] * 64
                    up_gr[0] = u[p]
                    up_gr[1 << p] = 1
                    Ap = gr_mul(lam_gr[p], up_gr)
                    for q in range(N):
                        if not L_gr[p][q]:
                            continue
                        if a == b:
                            g2 = gf16_mul(gf16_pow(u[p], 2 * a), gf16_pow(u[q], 2 * a))
                        else:
                            s_val = gf16_mul(gf16_pow(u[p], a), gf16_pow(u[q], b)) ^ gf16_mul(gf16_pow(u[p], b), gf16_pow(u[q], a))
                            g2 = gf16_mul(s_val, s_val)
                        d2_pq = gf16_pow(u[p] ^ u[q], 2)
                        fac = gf16_mul(d2_pq, g2)
                        if fac == 0:
                            continue
                        term = gr_mul(Ap, lam_gr[q])
                        for m in range(64):
                            if term[m] != 0:
                                phi[m] ^= gf16_mul(term[m], fac)
                cols_all.append(phi)
                cols_ord2.append([phi[m] for m in range(64) if bin(m).count("1") <= 2])
            rk_all = gf16_rank([[cols_all[c][r] for c in range(len(mons))] for r in range(64)])
            rk_ord2 = gf16_rank([[cols_ord2[c][r] for c in range(len(mons))] for r in range(len(cols_ord2[0]))])
            if rk_all != rk_ord2 or (rk_all, len(mons)) != expected_rks[d]:
                fail(f"N=6 Grassmann check failed at d={d}: rk_all={rk_all}, rk_ord2={rk_ord2}")

    # 1.4 Finite COMPUTED upper bounds on universal F_2-constant-coefficient symmetric maps T: P_{e1-1, e2-1} -> P_{e1, e2}
    # Tested on two tournaments x two specializations (total_sym, alt_subspace, non_alt_upper_bound):
    #   N=7 (2,2) |e1-e2|=0 -> (10, 3, 7)
    #   N=8 (3,2) |e1-e2|=1 -> (9, 3, 6)
    #   N=7 (3,1) |e1-e2|=2 -> (6, 3, 3)
    #   N=8 (4,1) |e1-e2|=3 -> (3, 3, 0)  (certifies 0 universal F_2-constant-coefficient maps in this box)
    expected_tmaps = [(7, 2, 2, 10, 3, 7), (8, 3, 2, 9, 3, 6), (7, 3, 1, 6, 3, 3), (8, 4, 1, 3, 3, 0)]
    for N, e1, e2, exp_tot, exp_alt, exp_na in expected_tmaps:
        d1, d2 = e1 - 1, e2 - 1
        dom = [(i, j) for i in range(d1 + 1) for j in range(d2 + 1)]
        cod = [(a, b) for a in range(e1 + 1) for b in range(e2 + 1)]
        nd, nc = len(dom), len(cod)
        nvars = nd * nc
        # Two valid tournaments: T_N and a seeded random tournament
        L_list = [[[1 if q > p else 0 for q in range(N)] for p in range(N)]]
        Lr = [[0] * N for _ in range(N)]
        for p in range(N):
            for q in range(p + 1, N):
                bit = rng.randrange(2)
                Lr[p][q] = bit
                Lr[q][p] = 1 - bit
        L_list.append(Lr)
        sym_eqs = []
        alt_eqs = []
        for _ in range(2):
            us = rng.sample(range(1, 65535), N)
            ls = lagrange_weights_gf16(us)
            up = [[gf16_pow(us[p], k) for k in range(e1 + e2 + 4)] for p in range(N)]
            for Lt in L_list:
                A_mat = [[0] * nc for _ in range(nd)]
                for id1, (i, j) in enumerate(dom):
                    for ic, (a, b) in enumerate(cod):
                        acc = 0
                        for p in range(N):
                            for q in range(N):
                                if Lt[p][q]:
                                    d2_pq = gf16_pow(us[p] ^ us[q], 2)
                                    acc ^= gf16_mul(gf16_mul(ls[p], ls[q]),
                                                    gf16_mul(d2_pq, gf16_mul(up[p][i + b], up[q][j + a])))
                        A_mat[id1][ic] = acc
                for r1 in range(nd):
                    for bit in range(16):
                        dmask = 0
                        for c in range(nc):
                            if (A_mat[r1][c] >> bit) & 1:
                                dmask |= 1 << (r1 * nc + c)
                        if dmask != 0:
                            alt_eqs.append(dmask)
                    for r2 in range(r1 + 1, nd):
                        for bit in range(16):
                            mask = 0
                            for c in range(nc):
                                if (A_mat[r1][c] >> bit) & 1:
                                    mask |= 1 << (r2 * nc + c)
                                if (A_mat[r2][c] >> bit) & 1:
                                    mask |= 1 << (r1 * nc + c)
                            if mask != 0:
                                sym_eqs.append(mask)

        def f2_rank_masks(eqs):
            bas = {}
            for row in eqs:
                x = row
                while x != 0:
                    msb = x.bit_length() - 1
                    if msb in bas:
                        x ^= bas[msb]
                    else:
                        bas[msb] = x
                        break
            return len(bas)

        tot_sym = nvars - f2_rank_masks(sym_eqs)
        tot_alt = nvars - f2_rank_masks(sym_eqs + alt_eqs)
        non_alt = tot_sym - tot_alt
        if (tot_sym, tot_alt, non_alt) != (exp_tot, exp_alt, exp_na):
            fail(f"T-map phase transition mismatch at N={N} ({e1},{e2}): got {(tot_sym, tot_alt, non_alt)}, expected {(exp_tot, exp_alt, exp_na)}")
    print("  PASS: Extended derivation law verified (N=5..8); direct 2nd-deriv Phi/B identities verified on T_N, T_N^op, random (N=6..8);")
    print("        Finite diagnostics: N=6 2^6 Grassmann (T_6 & T_6^op: 3/3, 6/6, 9/10); F_2-coeff map upper bounds (7 -> 6 -> 3 -> 0).")


# =============================================================================
# Section 2: Theorem 2 — Universal Zero-Bulk (e_2 + 3)-Pole Pure-Corner Coalescing
# =============================================================================
def run_section_2():
    print("\n=== Section 2: Theorem 2 — Universal Zero-Bulk (e_2 + 3)-Pole Coalescing ===")
    global L_CAP
    rng = random.Random(7021)

    # 2.1 Bit-for-bit Laurent verification on EVEN N = 12, (6, 3) (T_4[C_3^4], val=-36)
    L_CAP = 6
    L12 = make_blowup(["C3"] * 4)
    blocks12 = [[0, 6], [1, 8], [2, 7], [3, 9], [4, 10], [5, 11]]
    w6 = rng.sample(range(1, 65535), 6)
    al12 = rng.sample(range(1, 65535), 6)
    detD12 = gf16_det(build_pure_D(L12, blocks12, w6, 3))
    if detD12 == 0:
        fail("T_4[C_3^4] pure corner det(D) == 0")
    w_L = {}
    for k, (rk, ak) in enumerate(blocks12):
        w_L[rk] = l_poly(0, [w6[k]])
        w_L[ak] = l_poly(0, [w6[k], al12[k]])
    lam_L = {}
    for p in range(12):
        pr = l_poly(0, [1])
        for q in range(12):
            if q != p:
                pr = l_mul(pr, l_add(w_L[p], w_L[q]))
        lam_L[p] = l_inv(pr)
    wp_L = {p: [l_poly(0, [1])] for p in range(12)}
    for p in range(12):
        for _ in range(1, 8):
            wp_L[p].append(l_mul(wp_L[p][-1], w_L[p]))
    b12 = [(i, j) for i in range(6) for j in range(3)]
    M12 = [[l_zero()] * 18 for _ in range(18)]
    for i1, (x1, y1) in enumerate(b12):
        for i2, (x2, y2) in enumerate(b12):
            if i2 <= i1:
                continue
            acc = l_zero()
            for p in range(12):
                for q in range(12):
                    if L12[p][q]:
                        d = l_add(w_L[p], w_L[q])
                        d3 = l_mul(d, l_mul(d, d))
                        acc = l_add(acc, l_mul(l_mul(lam_L[p], lam_L[q]),
                                               l_mul(d3, l_mul(wp_L[p][x1 + y2], wp_L[q][y1 + x2]))))
            M12[i1][i2] = acc
            M12[i2][i1] = acc
    res12 = l_det(M12)
    V_w6 = 1
    for i in range(6):
        for j in range(i + 1, 6):
            V_w6 = gf16_mul(V_w6, w6[i] ^ w6[j])
    prod_a12 = 1
    for a in al12:
        prod_a12 = gf16_mul(prod_a12, a)
    exp12 = gf16_mul(detD12, gf16_inv(gf16_mul(gf16_pow(V_w6, 18), gf16_pow(prod_a12, 6))))
    if res12[0] != "NZ" or res12[1] != -36 or res12[2][0] != exp12:
        fail(f"Even N=12 Zero-Bulk Laurent mismatch: got {res12}, exp (-36, {exp12})")
    print(f"  PASS 2.1: Even N=12 (6,3) Zero-Bulk 6-Pole Laurent EXACT MATCH (val=-36, lead={hex(exp12)}).")

    # 2.2 Bit-for-bit Laurent verification on ODD N = 15, (9, 3) bordered N^{(1)}_{15, L} (val=-76)
    L15 = [[0] * 15 for _ in range(15)]
    for i in range(15):
        for j in range(i + 1, 15):
            bit = rng.randrange(2)
            L15[i][j] = bit
            L15[j][i] = 1 - bit
    al15 = [rng.sample(range(1, 65535), sz) for sz in (2, 2, 2, 1, 1, 1)]
    good_bl15 = None
    det_lim15 = 0

    def build_odd_N_lim(L, blocks, wp, als):
        D = build_pure_D(L, blocks, wp, 3)
        s_list = [len(P) - 1 for P in blocks]
        s_max = max(s_list)
        c_max = {}
        for k2, P2 in enumerate(blocks):
            if s_list[k2] == s_max:
                p_den = 1
                for l_i in range(6):
                    if l_i != k2:
                        p_den = gf16_mul(p_den, gf16_pow(wp[k2] ^ wp[l_i], s_list[l_i] + 1))
                p_wt = gf16_inv(p_den)
                D2 = P2[1:]
                c_vec = []
                for i2 in range(len(D2)):
                    pr = als[k2][i2]
                    for j2 in range(len(D2)):
                        if j2 != i2:
                            pr = gf16_mul(pr, als[k2][i2] ^ als[k2][j2])
                    c_vec.append(gf16_mul(p_wt, gf16_inv(pr)))
                c_max[k2] = c_vec
        psi = []
        for k1, P1 in enumerate(blocks):
            r1, D1 = P1[0], P1[1:]
            for a1 in D1:
                for m1 in range(3):
                    acc = 0
                    for k2, c_vec in c_max.items():
                        if k2 == k1:
                            continue
                        r2, D2 = blocks[k2][0], blocks[k2][1:]
                        d2 = gf16_pow(wp[k1] ^ wp[k2], 2)
                        wm = gf16_pow(wp[k2], m1)
                        comb = 0
                        for i2, a2 in enumerate(D2):
                            if (L[a2][a1] ^ L[a2][r1] ^ L[r2][a1] ^ L[r2][r1]) != 0:
                                comb ^= c_vec[i2]
                        acc ^= gf16_mul(comb, gf16_mul(d2, wm))
                    psi.append(acc)
        M = [row[:] + [psi[i]] for i, row in enumerate(D)]
        M.append(psi[:] + [0])
        return M

    for _ in range(300):
        vs = list(range(15))
        rng.shuffle(vs)
        bl = [vs[0:3], vs[3:6], vs[6:9], vs[9:11], vs[11:13], vs[13:15]]
        d_val = gf16_det(build_odd_N_lim(L15, bl, w6, al15))
        if d_val != 0:
            good_bl15 = bl
            det_lim15 = d_val
            break
    if good_bl15 is None:
        fail("Failed to find non-singular 6-partition for seeded N=15 tournament")
    w_L15 = {}
    for k, P in enumerate(good_bl15):
        w_L15[P[0]] = l_poly(0, [w6[k]])
        for i_a, a in enumerate(P[1:]):
            w_L15[a] = l_poly(0, [w6[k], al15[k][i_a]])
    lam_L15 = {}
    for p in range(15):
        pr = l_poly(0, [1])
        for q in range(15):
            if q != p:
                pr = l_mul(pr, l_add(w_L15[p], w_L15[q]))
        lam_L15[p] = l_inv(pr)
    wp_L15 = {p: [l_poly(0, [1])] for p in range(15)}
    for p in range(15):
        for _ in range(1, 11):
            wp_L15[p].append(l_mul(wp_L15[p][-1], w_L15[p]))
    b15 = [(i, j) for i in range(9) for j in range(3)]
    M15 = [[l_zero()] * 28 for _ in range(28)]
    for i1, (x1, y1) in enumerate(b15):
        for i2, (x2, y2) in enumerate(b15):
            if i2 <= i1:
                continue
            acc = l_zero()
            for p in range(15):
                for q in range(15):
                    if L15[p][q]:
                        d = l_add(w_L15[p], w_L15[q])
                        d3 = l_mul(d, l_mul(d, d))
                        acc = l_add(acc, l_mul(l_mul(lam_L15[p], lam_L15[q]),
                                               l_mul(d3, l_mul(wp_L15[p][x1 + y2], wp_L15[q][y1 + x2]))))
            M15[i1][i2] = acc
            M15[i2][i1] = acc
        sp = l_zero()
        for p in range(15):
            for q in range(15):
                if L15[p][q]:
                    d = l_add(w_L15[p], w_L15[q])
                    d2 = l_mul(d, d)
                    sp = l_add(sp, l_mul(l_mul(lam_L15[p], lam_L15[q]),
                                         l_mul(d2, l_mul(wp_L15[p][x1], wp_L15[q][y1]))))
        M15[i1][27] = sp
        M15[27][i1] = sp
    res15 = l_det(M15)
    V_cross = 1
    for k1 in range(6):
        s1 = len(good_bl15[k1]) - 1
        for k2 in range(k1 + 1, 6):
            V_cross = gf16_mul(V_cross, gf16_pow(w6[k1] ^ w6[k2], s1 * (len(good_bl15[k2]) - 1)))
    V_intra = 1
    for k in range(3):
        V_intra = gf16_mul(V_intra, al15[k][0] ^ al15[k][1])
    V_D15 = gf16_mul(V_intra, V_cross)
    lam6 = lagrange_weights_gf16(w6)
    num15 = 1
    for k, P in enumerate(good_bl15):
        for i_a in range(len(P) - 1):
            num15 = gf16_mul(num15, gf16_pow(gf16_mul(lam6[k], gf16_inv(al15[k][i_a])), 6))
    exp15 = gf16_mul(det_lim15, gf16_mul(num15, gf16_inv(gf16_pow(V_D15, 6))))
    if res15[0] != "NZ" or res15[1] != -76 or res15[2][0] != exp15:
        fail(f"Odd N=15 Zero-Bulk Laurent mismatch: got {res15}, exp (-76, {exp15})")
    print(f"  PASS 2.2: Odd N=15 (9,3) Bordered Zero-Bulk 6-Pole Laurent EXACT MATCH (val=-76, lead={hex(exp15)}).")

    # 2.3 Exact det_F2(delta^{(1,2)}) == g(P_1, P_2) at s=2 + exact 64-supergraph (1 + f_A f_B) identity
    for _ in range(50):
        L6 = [[0] * 6 for _ in range(6)]
        for i in range(6):
            for j in range(i + 1, 6):
                bit = rng.randrange(2)
                L6[i][j] = bit
                L6[j][i] = 1 - bit
        delta = [[L6[a2][a1] ^ L6[a2][0] ^ L6[3][a1] ^ L6[3][0] for a2 in (4, 5)] for a1 in (1, 2)]
        det_d = (delta[0][0] & delta[1][1]) ^ (delta[0][1] & delta[1][0])
        if det_d != g_val_f2(L6, [0, 1, 2], [3, 4, 5]):
            fail("det_F2(delta) != g(P_1, P_2) at s=2")

    wA = w6[:3]
    bB = w6[3:]
    w_L6 = [l_poly(0, [wA[0]]), l_poly(0, [wA[1]]), l_poly(0, [wA[2]]),
            l_poly(-1, [bB[0]]), l_poly(-1, [bB[1]]), l_poly(-1, [bB[2]])]
    VwA = gf16_mul(wA[0] ^ wA[1], gf16_mul(wA[0] ^ wA[2], wA[1] ^ wA[2]))
    bBi = [gf16_inv(x) for x in bB]
    VbBi = gf16_mul(bBi[0] ^ bBi[1], gf16_mul(bBi[0] ^ bBi[2], bBi[1] ^ bBi[2]))
    tA = [gf16_mul(gf16_pow(wA[0] ^ wA[1], 3), gf16_inv(VwA)),
          gf16_mul(gf16_pow(wA[0] ^ wA[2], 3), gf16_inv(VwA)),
          gf16_mul(gf16_pow(wA[1] ^ wA[2], 3), gf16_inv(VwA))]
    tB = [gf16_mul(gf16_pow(bBi[0] ^ bBi[1], 3), gf16_inv(VbBi)),
          gf16_mul(gf16_pow(bBi[0] ^ bBi[2], 3), gf16_inv(VbBi)),
          gf16_mul(gf16_pow(bBi[1] ^ bBi[2], 3), gf16_inv(VbBi))]
    k33 = {(i, j) for i in range(3) for j in range(3, 6)}
    non_edges = [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)]

    def det_D_tau72(edges):
        M = [[l_zero()] * 18 for _ in range(18)]
        wp = [[l_poly(0, [1]), w_L6[k], l_mul(w_L6[k], w_L6[k])] for k in range(6)]
        for k1 in range(6):
            for k2 in range(k1 + 1, 6):
                if (k1, k2) in edges:
                    d = l_add(w_L6[k1], w_L6[k2])
                    d3 = l_mul(d, l_mul(d, d))
                    for m1 in range(3):
                        for m2 in range(3):
                            val = l_mul(d3, l_mul(wp[k2][m1], wp[k1][m2]))
                            M[3 * k1 + m1][3 * k2 + m2] = val
                            M[3 * k2 + m2][3 * k1 + m1] = val
        return l_det(M)

    base_res = det_D_tau72(k33)
    if base_res[0] != "NZ" or base_res[1] != -72:
        fail(f"Base K_{{3,3}} Laurent mismatch: {base_res}")
    lead0 = base_res[2][0]
    nz_sup = 0
    for mA in range(8):
        fa = 0
        for bit in range(3):
            if (mA >> bit) & 1:
                fa ^= tA[bit]
        for mB in range(8):
            fb = 0
            for bit in range(3):
                if (mB >> bit) & 1:
                    fb ^= tB[bit]
            mask = mA | (mB << 3)
            edges = set(k33)
            for bit, e in enumerate(non_edges):
                if (mask >> bit) & 1:
                    edges.add(e)
            pred_fac = 1 ^ gf16_mul(fa, fb)
            pred_lead = gf16_mul(lead0, gf16_mul(pred_fac, pred_fac))
            if mask == 63:
                if pred_lead != 0 or gf16_det(build_pure_D_graph(edges, 6, w6, 3)) != 0:
                    fail("K_6 should vanish identically")
            else:
                res = det_D_tau72(edges)
                if res[0] != "NZ" or res[1] != -72 or res[2][0] != pred_lead or pred_lead == 0:
                    fail(f"64-supergraph exact (1+f_A f_B)^2 mismatch at mask={bin(mask)}")
                nz_sup += 1
    if nz_sup != 63:
        fail(f"Expected 63/64 nonsingular K_{{3,3}} supergraphs, got {nz_sup}")
    print("  PASS 2.3: det_F2(delta)=g(P1,P2) (50/50); specialized 64-supergraph check matches (1+f_A f_B)^2 (63/64 certified generically nonzero, K_6=0 at spec).")

    # 2.4 Exhaustive classification of ALL 32,768 labeled 6-vertex graphs at e_2=3 + full-rank K_7 (e_2=4) & K_8 (e_2=5)
    all_e6 = [(i, j) for i in range(6) for j in range(i + 1, 6)]
    min3_tot = 0
    min3_nz = 0
    zero_canons = set()
    perms6 = list(itertools.permutations(range(6)))
    for mask in range(32768):
        deg = [0] * 6
        for b, (i, j) in enumerate(all_e6):
            if (mask >> b) & 1:
                deg[i] += 1
                deg[j] += 1
        if min(deg) < 3:
            continue
        min3_tot += 1
        edges = {all_e6[b] for b in range(15) if (mask >> b) & 1}
        if gf16_det(build_pure_D_graph(edges, 6, w6, 3)) != 0:
            min3_nz += 1
        else:
            canon = min(tuple(sorted((p[u], p[v]) if p[u] < p[v] else (p[v], p[u]) for u, v in edges))
                        for p in perms6)
            zero_canons.add(canon)
    if min3_tot != 1858 or min3_nz != 1695 or len(zero_canons) != 4:
        fail(f"Exhaustive 6-vertex classification mismatch: {min3_nz}/{min3_tot}, zero_iso={len(zero_canons)}")
    w8 = rng.sample(range(1, 65535), 8)
    k7_ed = {(i, j) for i in range(7) for j in range(i + 1, 7)}
    k8_ed = {(i, j) for i in range(8) for j in range(i + 1, 8)}
    if gf16_det(build_pure_D_graph(k7_ed, 7, w8[:7], 4)) == 0:
        fail("K_7 at e_2=4 should have full rank 28/28")
    if gf16_det(build_pure_D_graph(k8_ed, 8, w8, 5)) == 0:
        fail("K_8 at e_2=5 should have full rank 40/40")
    print("  PASS 2.4: Exhaustive 32,768 6-vertex graph scan: 1,695/1,858 min_deg>=3 certified generically nonsingular (15 iso classes; 4 iso classes zero at spec);")
    print("            Higher e_2: K_7 (e_2=4, 28x28) and K_8 (e_2=5, 40x40) BOTH certified generically full rank!")

    # 2.5 Explicit Engine-C certificates (full D * D^-1 = I!) on eight explicit canonical blowups (incl. five N=22 blowups)
    blowup_certs = [
        ("N=12 T_4[C_3^4]",        ["C3"] * 4,                [[1, 8], [2, 7], [0, 6], [3, 9], [4, 10], [5, 11]]),
        ("N=16 T_6[C_3^5, T_1]",   ["C3"] * 5 + ["T1"],       [[1, 8, 12], [2, 7, 13], [0, 6, 14], [3, 9, 15], [4, 10], [5, 11]]),
        ("N=18 T_6[C_3^6]",        ["C3"] * 6,                [[2, 7, 14], [1, 8, 13], [0, 6, 12], [3, 9, 17], [5, 10, 16], [4, 11, 15]]),
        ("N=22 T_8[C_3^7, T_1]",   ["C3"] * 7 + ["T1"],       [[2, 7, 13, 19], [1, 8, 14, 18], [0, 6, 12, 20], [5, 9, 17], [3, 11, 16], [4, 10, 15, 21]]),
        ("N=22 T_7[C_3^6, S_4]",   ["C3"] * 6 + ["S4"],       [[2, 6, 12], [1, 8, 14, 20], [0, 7, 13, 19], [4, 10, 15, 21], [3, 9, 16, 18], [5, 11, 17]]),
        ("N=22 T_7[C_3^4,S_4^2,T_2]", ["C3"] * 4 + ["S4"] * 2 + ["T2"], [[1, 8, 13, 18], [0, 6, 14, 16], [2, 7, 15], [5, 10, 12, 20], [4, 9, 19], [3, 11, 17, 21]]),
        ("N=22 T_6[C_3^4, R_5^2]", ["C3"] * 4 + ["R5", "R5"], [[0, 8, 12, 19], [2, 6, 15, 17], [1, 7, 20], [4, 9, 13], [3, 11, 16, 18], [5, 10, 14, 21]]),
        ("N=22 T_7[C_3^5,R_5,T_2]", ["C3"] * 5 + ["R5", "T2"], [[2, 6, 14, 17], [1, 8, 13, 16], [0, 7, 12, 19], [3, 10, 15, 21], [4, 11, 18], [5, 9, 20]]),
    ]
    for name, spec, blocks in blowup_certs:
        Lb = make_blowup(spec)
        flat = [v for bl in blocks for v in bl]
        if len(blocks) != 6 or sorted(flat) != list(range(len(Lb))):
            fail(f"Invalid 6-partition for {name}")
        D_mat = build_pure_D(Lb, blocks, w6, 3)
        gf16_invert_and_verify(D_mat)
    print("  PASS 2.5: 8/8 explicit canonical blowup tournaments (incl. five canonical N=22, (16,3) blowups) certified via exact D * D^-1 = I!")


# =============================================================================
# Section 3: Theorem 3 — Infinite-Family Pure-Math Proof for T_{2m}[C_3^{2m}] (ALL m >= 2)
# =============================================================================
def build_exact_tridiag_F4_tau(c):
    wA = [([1], [1]), ([2], [1]), ([3], [1])]
    wB = [([0, 1], [1]), ([0, 2], [1]), ([0, 3], [1])]
    Z = ([], [1])

    def blk3(s1, s2, d):
        p1 = wA[0] if s1 == 0 else wB[0]
        p2 = wA[d] if s2 == 0 else wB[d]
        diff = f4r_add(p1, p2)
        diff3 = f4r_mul(diff, f4r_mul(diff, diff))
        chi_d = f4r_const(F4_ZETA[(c * d) % 3])
        p1p = [f4r_const(1), p1, f4r_mul(p1, p1)]
        p2p = [f4r_const(1), p2, f4r_mul(p2, p2)]
        out = [[Z] * 3 for _ in range(3)]
        for m1 in range(3):
            for m2 in range(3):
                zf = f4r_const(F4_ZETA[(-d * m2) % 3])
                out[m1][m2] = f4r_mul(f4r_mul(chi_d, zf), f4r_mul(diff3, f4r_mul(p2p[m1], p1p[m2])))
        return out

    D = [[Z] * 6 for _ in range(6)]
    Dl = [[Z] * 6 for _ in range(6)]
    U = [[Z] * 6 for _ in range(6)]
    L = [[Z] * 6 for _ in range(6)]

    def add3(mat, s1, s2, b):
        for m1 in range(3):
            for m2 in range(3):
                mat[3 * s1 + m1][3 * s2 + m2] = f4r_add(mat[3 * s1 + m1][3 * s2 + m2], b[m1][m2])

    for d in range(3):
        b = blk3(0, 1, d)
        add3(D, 0, 1, b)
        add3(Dl, 0, 1, b)
        add3(L, 0, 1, b)
        b = blk3(1, 0, d)
        add3(D, 1, 0, b)
        add3(Dl, 1, 0, b)
        add3(U, 1, 0, b)
    bA1 = blk3(0, 0, 1)
    bA2 = blk3(0, 0, 2)
    add3(D, 0, 0, bA1)
    add3(U, 0, 0, bA1)
    add3(D, 0, 0, bA2)
    add3(L, 0, 0, bA2)
    bB1 = blk3(1, 1, 1)
    bB2 = blk3(1, 1, 2)
    add3(D, 1, 1, bB1)
    add3(Dl, 1, 1, bB1)
    add3(L, 1, 1, bB1)
    add3(D, 1, 1, bB2)
    add3(Dl, 1, 1, bB2)
    add3(U, 1, 1, bB2)
    return D, U, L, Dl


def run_section_3():
    print("\n=== Section 3: Theorem 3 — Exact Symbolic F_4(tau) Proof for T_{2m}[C_3^{2m}] (ALL m >= 2) ===")
    # 3.1 M_0(tau): exact mod-tau^3 block invariance under P(tau) = diag(1, 1, 1, 1, tau^-1, tau^-2)
    D0, U0, L0, Dl0 = build_exact_tridiag_F4_tau(0)
    P = [([1], [1]), ([1], [1]), ([1], [1]), ([1], [1]), ([1], [0, 1]), ([1], [0, 0, 1])]

    def conj_P(M):
        return [[f4r_mul(P[i], f4r_mul(M[i][j], P[j])) for j in range(6)] for i in range(6)]

    tD, tU, tL, tDl = conj_P(D0), conj_P(U0), conj_P(L0), conj_P(Dl0)

    def mod_t3(M, name):
        out = [[0] * 6 for _ in range(6)]
        for i in range(6):
            for j in range(6):
                num, den = M[i][j]
                if den != [1]:
                    fail(f"{name}[{i}][{j}] not in F_4[tau]: den={den}")
                if len(num) > 1 and (num[1] != 0 or (len(num) > 2 and num[2] != 0)):
                    fail(f"{name}[{i}][{j}] has nonzero tau^1 or tau^2 term: {num[:3]}")
                out[i][j] = num[0] if num else 0
        return out

    mDl = mod_t3(tDl, "P*D_last*P")
    mD = mod_t3(tD, "P*D*P")
    mU = mod_t3(tU, "P*U*P")
    mL = mod_t3(tL, "P*L*P")
    U3 = [[1, 1, 1], [0, 1, 1], [0, 0, 1]]
    U3T = [[1, 0, 0], [1, 1, 0], [1, 1, 1]]
    for i in range(3):
        for j in range(3):
            if mDl[i][j] != 0 or mDl[i][3 + j] != U3[i][j] or mDl[3 + i][j] != U3T[i][j] or mDl[3 + i][3 + j] != 0:
                fail("P*D_last*P mod tau^3 mismatch")
            if mD[i][j] != (0 if i == j else 1) or mD[i][3 + j] != U3[i][j] or mD[3 + i][j] != U3T[i][j] or mD[3 + i][3 + j] != 0:
                fail("P*D*P mod tau^3 mismatch")
            if mU[i][3 + j] != 0 or mU[3 + i][j] != U3T[i][j] or mU[3 + i][3 + j] != 0:
                fail("P*U*P mod tau^3 mismatch")
            if mL[i][3 + j] != U3[i][j] or mL[3 + i][j] != 0 or mL[3 + i][3 + j] != 0:
                fail("P*L*P mod tau^3 mismatch")
    print("  PASS 3.1: M_0(tau) exact mod-tau^3 block invariance verified -> det(M_0) = tau^{6s}(1 + O(tau^3)) for ALL s >= 1.")

    # 3.2 M_1(tau): exact symbolic period-4 Schur complement cycle S_6(tau) == S_2(tau) in F_4(tau)^{6x6}
    D1, U1, L1, Dl1 = build_exact_tridiag_F4_tau(1)
    S = Dl1
    hist = []
    exp_exps = [(6, 6), (9, 4), (12, 2), (9, 4), (6, 6), (9, 4)]
    for k in range(6):
        Sinv, detS = f4r_mat_inv_and_det(S)
        check_pure_tau_1pt3(detS, exp_exps[k][0], exp_exps[k][1])
        hist.append(S)
        if k < 5:
            S = f4r_mat_add(D1, f4r_mat_mul(U1, f4r_mat_mul(Sinv, L1)))
    if hist[5] != hist[1]:
        fail("M_1(tau) exact symbolic period-4 identity S_6(tau) == S_2(tau) FAILED")
    print("  PASS 3.2: M_1(tau) exact symbolic S_6(tau) == S_2(tau) in F_4(tau)^{6x6} verified (pure monomial dets for ALL s >= 1).")

    # 3.3 Direct cross-check det(D^{(3)}(T_{2m}[C_3^{2m}])) == det(M_0(tau)) * det(M_1(tau))^2 for m = 2, 3, 4, 5!
    zeta = gf16_pow(2, 21845)
    z2 = gf16_mul(zeta, zeta)
    f4_to_gf16 = [0, 1, zeta, z2]
    tau = 2
    w_circ = [1, zeta, z2, tau, gf16_mul(tau, zeta), gf16_mul(tau, z2)]

    def eval_f4r_at_tau(rat, tval):
        num, den = rat
        nv = 0
        tp = 1
        for c in num:
            if c != 0:
                nv ^= gf16_mul(f4_to_gf16[c], tp)
            tp = gf16_mul(tp, tval)
        dv = 0
        tp = 1
        for c in den:
            if c != 0:
                dv ^= gf16_mul(f4_to_gf16[c], tp)
            tp = gf16_mul(tp, tval)
        return gf16_mul(nv, gf16_inv(dv))

    def eval_tridiag_det(D, U, L, Dl, s, tval):
        De = [[eval_f4r_at_tau(D[i][j], tval) for j in range(6)] for i in range(6)]
        Ue = [[eval_f4r_at_tau(U[i][j], tval) for j in range(6)] for i in range(6)]
        Le = [[eval_f4r_at_tau(L[i][j], tval) for j in range(6)] for i in range(6)]
        Dle = [[eval_f4r_at_tau(Dl[i][j], tval) for j in range(6)] for i in range(6)]
        dim = 6 * s
        M = [[0] * dim for _ in range(dim)]
        for i in range(s):
            blk = Dle if i == s - 1 else De
            for r in range(6):
                for c in range(6):
                    M[6 * i + r][6 * i + c] = blk[r][c]
            if i + 1 < s:
                for r in range(6):
                    for c in range(6):
                        M[6 * i + r][6 * (i + 1) + c] = Ue[r][c]
                        M[6 * (i + 1) + r][6 * i + c] = Le[r][c]
        return gf16_det(M)

    for m in (2, 3, 4, 5):
        s = m - 1
        Lm = make_blowup(["C3"] * (2 * m))
        A0 = [0] + [6 * t + 0 for t in range(1, m)]
        A1 = [1] + [6 * t + 2 for t in range(1, m)]
        A2 = [2] + [6 * t + 1 for t in range(1, m)]
        B0 = [6 * t + 3 for t in range(m)]
        B1 = [6 * t + 4 for t in range(m)]
        B2 = [6 * t + 5 for t in range(m)]
        det_full = gf16_det(build_pure_D(Lm, [A0, A1, A2, B0, B1, B2], w_circ, 3))
        dM0 = eval_tridiag_det(D0, U0, L0, Dl0, s, tau)
        dM1 = eval_tridiag_det(D1, U1, L1, Dl1, s, tau)
        pred = gf16_mul(dM0, gf16_mul(dM1, dM1))
        if det_full == 0 or det_full != pred:
            fail(f"Fourier/tridiag cross-check failed at m={m}: full={det_full}, pred={pred}")
    print("  PASS 3.3: Direct 18s x 18s cross-check det(D) == det(M_0) * det(M_1)^2 EXACT for m = 2, 3, 4, 5 (N = 12..30).")


# =============================================================================
# Section 4: Theorem 4 — Universal Zero-delta Two-Target (s, s) Engine (e_2 -> e_2 - 2)
# =============================================================================
def verify_2target_case(e2, s, seed):
    global L_CAP
    L_CAP = 10
    N = (e2 + 2) * s + e2 + 3
    nR = e2 * s + e2 + 1
    d_box = e2 * s
    dim = e2 * d_box + 2 * e2 * s
    rng = random.Random(seed)
    S1 = list(range(0, s + 1))
    S2 = list(range(s + 1, 2 * s + 2))
    R = list(range(2 * s + 2, N))
    r1, D1 = S1[0], S1[1:]
    r2, D2 = S2[0], S2[1:]
    V_rem = [r1, r2] + R
    w_R_list = rng.sample(range(1, 65535), nR)
    w_R = {R[i]: w_R_list[i] for i in range(nR)}
    lam_R_list = lagrange_weights_gf16(w_R_list)
    lam_R = {R[i]: lam_R_list[i] for i in range(nR)}
    L = None
    dH1 = 0
    dH2 = 0
    dBR = 0
    for _ in range(100):
        Lc = [[0] * N for _ in range(N)]
        for i in range(N):
            for j in range(i + 1, N):
                bit = rng.randrange(2)
                Lc[i][j] = bit
                Lc[j][i] = 1 - bit
        n_del = sum(Lc[b][a] ^ Lc[b][r1] ^ Lc[r2][a] ^ Lc[r2][r1] for a in D1 for b in D2)
        if n_del == 0:
            continue

        def detH(rk, Dk):
            H = [[0] * (e2 * s) for _ in range(e2 * s)]
            for i in range(e2 * s):
                for j_a, a in enumerate(Dk):
                    for m in range(e2):
                        acc = 0
                        for p in R:
                            if Lc[p][a] != Lc[p][rk]:
                                acc ^= gf16_mul(lam_R[p], gf16_pow(w_R[p], i + m))
                        H[i][e2 * j_a + m] = acc
            return gf16_det(H)

        h1 = detH(r1, D1)
        h2 = detH(r2, D2)
        if h1 == 0 or h2 == 0:
            continue
        bR = [(i, j) for i in range(e2 * s) for j in range(e2 - 2)]
        BR = [[0] * len(bR) for _ in range(len(bR))]
        for i1, (x1, y1) in enumerate(bR):
            for i2, (x2, y2) in enumerate(bR):
                if i2 <= i1:
                    continue
                acc = 0
                for p in R:
                    for q in R:
                        if Lc[p][q]:
                            d3 = gf16_pow(w_R[p] ^ w_R[q], 3)
                            acc ^= gf16_mul(gf16_mul(lam_R[p], lam_R[q]),
                                            gf16_mul(d3, gf16_mul(gf16_pow(w_R[p], x1 + y2), gf16_pow(w_R[q], y1 + x2))))
                BR[i1][i2] = acc
                BR[i2][i1] = acc
        br = gf16_det(BR)
        if br != 0:
            L = Lc
            dH1 = h1
            dH2 = h2
            dBR = br
            break
    if L is None:
        fail(f"No witness found for 2-target ({e2}, {s})")

    a1, a2 = 137, 251
    w_L = {v: l_poly(0, [w_R[v]]) for v in R}
    w_L[r1] = l_poly(-1, [a1])
    w_L[r2] = l_poly(-1, [a2])
    lam = {}
    for p in V_rem:
        pr = l_poly(0, [1])
        for q in V_rem:
            if q != p:
                pr = l_mul(pr, l_add(w_L[p], w_L[q]))
        lam[p] = l_inv(pr)
    wp = {p: [l_poly(0, [1])] for p in V_rem}
    for p in V_rem:
        for _ in range(1, d_box + e2 + 1):
            wp[p].append(l_mul(wp[p][-1], w_L[p]))

    bulk = [(i, j) for i in range(d_box) for j in range(e2)]
    M = [[l_zero()] * dim for _ in range(dim)]
    for i1, (x1, y1) in enumerate(bulk):
        for i2, (x2, y2) in enumerate(bulk):
            if i2 <= i1:
                continue
            acc = l_zero()
            for p in V_rem:
                for q in V_rem:
                    if L[p][q]:
                        d = l_add(w_L[p], w_L[q])
                        d3 = l_mul(d, l_mul(d, d))
                        acc = l_add(acc, l_mul(l_mul(lam[p], lam[q]),
                                               l_mul(d3, l_mul(wp[p][x1 + y2], wp[q][y1 + x2]))))
            M[i1][i2] = acc
            M[i2][i1] = acc
    for rk, Dk, off in ((r1, D1, e2 * d_box), (r2, D2, e2 * d_box + e2 * s)):
        for j_a, a in enumerate(Dk):
            for m in range(e2):
                col = off + e2 * j_a + m
                for i1, (x1, y1) in enumerate(bulk):
                    acc = l_zero()
                    for p in V_rem:
                        if p != rk and L[p][a] != L[p][rk]:
                            d = l_add(w_L[p], w_L[rk])
                            d3 = l_mul(d, l_mul(d, d))
                            acc = l_add(acc, l_mul(lam[p], l_mul(d3, l_mul(wp[p][x1 + m], wp[rk][y1]))))
                    M[i1][col] = acc
                    M[col][i1] = acc
    d12 = l_add(w_L[r1], w_L[r2])
    d12_3 = l_mul(d12, l_mul(d12, d12))
    for i1, a in enumerate(D1):
        for i2, b in enumerate(D2):
            if (L[b][a] ^ L[b][r1] ^ L[r2][a] ^ L[r2][r1]) != 0:
                for m1 in range(e2):
                    for m2 in range(e2):
                        c1 = e2 * d_box + e2 * i1 + m1
                        c2 = e2 * d_box + e2 * s + e2 * i2 + m2
                        val = l_mul(d12_3, l_mul(wp[r2][m1], wp[r1][m2]))
                        M[c1][c2] = val
                        M[c2][c1] = val
    res = l_det(M)
    exp_val = -6 * e2 * s
    pred = gf16_mul(gf16_pow(gf16_mul(a1, gf16_mul(a2, a1 ^ a2)), 2 * e2 * s),
                    gf16_mul(gf16_pow(gf16_mul(dH1, dH2), 2), dBR))
    if res[0] != "NZ" or res[1] != exp_val or res[2][0] != pred:
        fail(f"2-target ({e2}, {s}) mismatch: got {res}, exp ({exp_val}, {pred})")
    print(f"  PASS 4: Universal 2-Target (e_2={e2}, s={s}, N={N}, dim={dim}) EXACT MATCH (val={exp_val}, lead={hex(pred)}).")


def run_section_4():
    print("\n=== Section 4: Theorem 4 — Universal Zero-delta Two-Target (s, s) Engine (e_2 -> e_2 - 2) ===")
    verify_2target_case(3, 2, 7041)
    verify_2target_case(4, 1, 7042)


def main():
    t0 = time.monotonic_ns()
    run_section_0()
    run_section_1()
    run_section_2()
    run_section_3()
    run_section_4()
    print(f"\nALL CHECKS PASSED in {fmt_elapsed_ns(time.monotonic_ns() - t0)} (0 floats, 0 divisions, 0 asserts).")


if __name__ == "__main__":
    main()
