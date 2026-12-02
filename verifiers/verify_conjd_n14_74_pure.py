"""
Standalone Zero-SAT Verification Script for Conjecture D at N = 14, (7, 4)
========================================================================
Pure standard-library Python (zero SAT solvers; all mathematical arithmetic is
exact integer / GF(2^16); time.time() is used solely for timing logs).

Verifies:
  Section 0: GF(2^16) primitivity & strict precision-tracked Laurent arithmetic
             (including explicit precision-loss / unresolved-pivot regression tests).
  Section 1: Exact algebraic Engine 3 (2-Target (1, 1) + 1-Peel) on B^{(3)}_{14, L}|_{P_{6,3}} (28x28):
             - Exact entry-for-entry Seidel-switching invariance across all 14 vertices.
             - Exact eps^{-16} simultaneous 2-target (1, 1) coalescing from 28x28 B^{(3)}_{14, L}
               to M^{(1, 1)}_{14, L} for both delta_12 = 0 and delta_12 = 1.
             - Exact t^{16} three-scale limit at (w_{r1}, w_{r2}, w_p) = (a1 t^{-2}, a2 t^{-2}, ap t^{-1})
               equaling (a1 a2 ap)^{-16} * det(B^{(3)}_{9, L|_R}|_{P_{3,1}}) * (det H_10)^2
               for all 8 combinations of (delta_12, flip_R, flip_pS).
             - Exact reduction det H_10 <-> det H~_10 <-> 2x2 determinant Delta(S_{1,5}, X_1; S_{2,5}, X_2)
               and combinatorial IFF criterion across 500 random trials (0 FP, 0 FN).
  Section 2: Complete Zero-SAT proof of Lemma 5.5 (every 14-tournament has an Engine-3 winner):
             - Exhaustive check of all C(16, 9) = 11,440 subsets of size 9 in F_2^4 (0 failures).
             - Exact physical symmetry group G = F_2^3 rtimes S_4 (|G| = 192) generated directly
               from F-vertex permutations, reference changes, and Seidel switches, with explicit
               Engine-3 invariance regression check and Burnside orbit-sum check (= 121 orbits:
               k=8 [3], k=7 [11], k=6 [39], k=5 [68]) over all C(17, 7) = 19,448 weak compositions.
             - Exact zero-survivor elimination of k_4^* = 8 (3 orbits), k_4^* = 7 (11 orbits),
               k_4^* = 6 (39 orbits), k_4^* = 5 (68 orbits), and k_4^* <= 4 (T_5[C_3^4, T_2] certified
               with 540 Engine-3 winners + both 3-atom Phi_3 >= 9 partitions (4,4,3,0) and (5,3,3,0) -> 0).
  Section 3: Direct 28x28 B * B^{-1} = I_{28} non-degeneracy certificates on canonical 14-tournaments.
"""

import itertools
import random
import time

# =============================================================================
# Section 0: Exact GF(2^16) Arithmetic & Strict Precision-Tracked Laurent Series
# =============================================================================

GF_DEG = 16
GF_SIZE = 1 << GF_DEG
GF_POLY = 0x1100B  # x^16 + x^12 + x^3 + x + 1


def fail(msg):
    raise RuntimeError("VERIFICATION FAILED: " + msg)


def gf_mul_bit(a, b):
    res = 0
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        if a & GF_SIZE:
            a ^= GF_POLY
        b >>= 1
    return res


def _build_gf_tables():
    exp_tbl = [0] * (2 * (GF_SIZE - 1))
    log_tbl = [0] * GF_SIZE
    x = 1
    for i in range(GF_SIZE - 1):
        exp_tbl[i] = x
        exp_tbl[i + (GF_SIZE - 1)] = x
        log_tbl[x] = i
        x <<= 1
        if x & GF_SIZE:
            x ^= GF_POLY
    if x != 1:
        fail("Generator x failed to return to 1 at step 65535")
    return exp_tbl, log_tbl


GF_EXP, GF_LOG = _build_gf_tables()


def gf_mul(a, b):
    if a == 0 or b == 0:
        return 0
    return GF_EXP[GF_LOG[a] + GF_LOG[b]]


def gf_pow(a, e):
    if e <= 0 and a == 0:
        raise ZeroDivisionError("0**k with k <= 0 is undefined in GF(2^16)")
    if a == 0:
        return 0
    return GF_EXP[(GF_LOG[a] * e) % (GF_SIZE - 1)]


def gf_inv(a):
    if a == 0:
        raise ZeroDivisionError("Division by zero in GF(2^16)")
    return GF_EXP[(GF_SIZE - 1) - GF_LOG[a]]


def verify_gf_primitive():
    # Check x = 2 has exact multiplicative order 65535 = 3 * 5 * 17 * 257 using bit-by-bit multiplication,
    # and cross-check the GF_EXP/GF_LOG lookup table against bit-by-bit multiplication on 2,000 pairs.
    order = GF_SIZE - 1
    seen = set()
    x = 1
    for i in range(order):
        if x in seen:
            fail(f"GF_POLY not primitive: cycle closed early at {i}")
        seen.add(x)
        if GF_EXP[i] != x or GF_LOG[x] != i:
            fail(f"GF table mismatch at exponent {i}")
        x = gf_mul_bit(x, 2)
    if x != 1:
        fail("x^65535 != 1 under bit-by-bit multiplication")
    for p in (3, 5, 17, 257):
        if GF_EXP[order // p] == 1:
            fail(f"x^(65535/{p}) == 1; GF_POLY is not primitive")
    rng_t = random.Random(1616)
    for _ in range(2000):
        a = rng_t.randrange(GF_SIZE)
        b = rng_t.randrange(GF_SIZE)
        if gf_mul(a, b) != gf_mul_bit(a, b):
            fail(f"gf_mul mismatch vs gf_mul_bit at ({a:#x}, {b:#x})")


def gf_det(mat):
    n = len(mat)
    A = [row[:] for row in mat]
    det = 1
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if A[r][col]:
                piv = r
                break
        if piv == -1:
            return 0
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        det = gf_mul(det, pv)
        inv_pv = gf_inv(pv)
        row_c = A[col]
        for r in range(col + 1, n):
            f = A[r][col]
            if f:
                mul = gf_mul(f, inv_pv)
                row_r = A[r]
                for c in range(col, n):
                    row_r[c] ^= gf_mul(mul, row_c[c])
    return det


def gf_invert_and_check(mat):
    n = len(mat)
    A = [mat[r][:] + [1 if r == c else 0 for c in range(n)] for r in range(n)]
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if A[r][col]:
                piv = r
                break
        if piv == -1:
            fail("Matrix is singular in gf_invert_and_check")
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
        inv_pv = gf_inv(A[col][col])
        row_c = A[col]
        for c in range(col, 2 * n):
            row_c[c] = gf_mul(row_c[c], inv_pv)
        for r in range(n):
            if r != col and A[r][col]:
                f = A[r][col]
                row_r = A[r]
                for c in range(col, 2 * n):
                    row_r[c] ^= gf_mul(f, row_c[c])
    inv_m = [row[n:] for row in A]
    for i in range(n):
        for j in range(n):
            s = 0
            for k in range(n):
                s ^= gf_mul(mat[i][k], inv_m[k][j])
            if s != (1 if i == j else 0):
                fail(f"Inverse check failed at ({i}, {j})")
    return inv_m


# Strict precision-tracked Laurent series over GF(2^16):
# Represented as a 3-tuple (val, abs_prec, coeffs):
#   - Nonzero series: coeffs is a non-empty list with coeffs[0] != 0,
#     representing sum_{k=0}^{len(coeffs)-1} coeffs[k] t^{val + k} + O(t^{abs_prec}),
#     where abs_prec = val + len(coeffs) (or abs_prec = None for exact finite polynomial).
#   - Zero series (ZERO_O): coeffs == [], representing 0 + O(t^{abs_prec})
#     (with abs_prec = None for exact 0, and val = abs_prec for convenience).
# All operations propagate exact precision loss and raise on unresolved pivots!

def l_zero(abs_prec=None):
    return (abs_prec, abs_prec, [])


def l_const(c, abs_prec=None):
    if c == 0:
        return l_zero(abs_prec)
    if abs_prec is not None:
        if abs_prec <= 0:
            return l_zero(abs_prec)
        return (0, abs_prec, [c] + [0] * (abs_prec - 1))
    return (0, None, [c])


def l_var(exp, c=1, abs_prec=None):
    if c == 0:
        return l_zero(abs_prec)
    if abs_prec is not None:
        if abs_prec <= exp:
            return l_zero(abs_prec)
        return (exp, abs_prec, [c] + [0] * (abs_prec - exp - 1))
    return (exp, None, [c])


def _l_norm(val, abs_prec, coeffs):
    if abs_prec is not None:
        keep = abs_prec - val
        if keep <= 0:
            return (abs_prec, abs_prec, [])
        if len(coeffs) > keep:
            coeffs = coeffs[:keep]
        elif len(coeffs) < keep:
            coeffs = coeffs + [0] * (keep - len(coeffs))
    # Strip leading zeros
    lead = 0
    n = len(coeffs)
    while lead < n and coeffs[lead] == 0:
        lead += 1
    if lead == n:
        return (abs_prec, abs_prec, [])
    if lead > 0:
        val += lead
        coeffs = coeffs[lead:]
    if abs_prec is None:
        while len(coeffs) > 1 and coeffs[-1] == 0:
            coeffs.pop()
    return (val, abs_prec, coeffs)


def l_add(x, y):
    vx, px, cx = x
    vy, py, cy = y
    if px is None:
        p = py
    elif py is None:
        p = px
    else:
        p = px if px < py else py

    if not cx and not cy:
        return (p, p, [])
    if not cx:
        return _l_norm(vy, p, cy[:])
    if not cy:
        return _l_norm(vx, p, cx[:])

    v = vx if vx < vy else vy
    if p is not None:
        length = p - v
        if length <= 0:
            return (p, p, [])
    else:
        end_x = vx + len(cx)
        end_y = vy + len(cy)
        length = (end_x if end_x > end_y else end_y) - v
    out = [0] * length
    ox = vx - v
    lim_x = min(len(cx), length - ox)
    for i in range(lim_x):
        out[ox + i] ^= cx[i]
    oy = vy - v
    lim_y = min(len(cy), length - oy)
    for i in range(lim_y):
        out[oy + i] ^= cy[i]
    return _l_norm(v, p, out)


def l_mul(x, y, max_rel=None):
    vx, px, cx = x
    vy, py, cy = y
    # Compute exact absolute precision of x * y:
    # If x = A + O(t^{px}) and y = B + O(t^{py}), then
    #   x * y = A * B + O(t^{min(px + ord(y), py + ord(x))}).
    # When cx == [] (x = O(t^{px})):
    #   - if px is None (exact 0): result is exact 0.
    #   - if cy == []: if py is None -> exact 0; else O(t^{px + py}).
    #   - if cy != []: result is O(t^{px + vy}).
    if not cx:
        if px is None:
            return (None, None, [])
        if not cy:
            if py is None:
                return (None, None, [])
            p = px + py
            return (p, p, [])
        p = px + vy
        return (p, p, [])
    if not cy:
        if py is None:
            return (None, None, [])
        p = py + vx
        return (p, p, [])

    v = vx + vy
    cand = []
    if px is not None:
        cand.append(px + vy)
    if py is not None:
        cand.append(py + vx)
    if max_rel is not None:
        cand.append(v + max_rel)
    p = min(cand) if cand else None

    if p is not None:
        length = p - v
        if length <= 0:
            return (p, p, [])
    else:
        length = len(cx) + len(cy) - 1

    out = [0] * length
    lx = min(len(cx), length)
    ly = len(cy)
    for i in range(lx):
        ai = cx[i]
        if ai:
            lim = min(ly, length - i)
            for j in range(lim):
                bj = cy[j]
                if bj:
                    out[i + j] ^= gf_mul(ai, bj)
    return _l_norm(v, p, out)


def l_inv(x, rel_prec):
    vx, px, cx = x
    if not cx:
        raise ZeroDivisionError("Cannot invert zero or precision-exhausted Laurent series")
    if px is not None:
        avail = px - vx
        use = avail if avail < rel_prec else rel_prec
    else:
        use = rel_prec
    if use <= 0:
        raise RuntimeError("Insufficient precision to invert Laurent series")
    inv0 = gf_inv(cx[0])
    out = [0] * use
    out[0] = inv0
    lx = len(cx)
    for k in range(1, use):
        s = 0
        lim = k + 1 if k + 1 < lx else lx
        for i in range(1, lim):
            ci = cx[i]
            if ci:
                s ^= gf_mul(ci, out[k - i])
        out[k] = gf_mul(s, inv0)
    return _l_norm(-vx, -vx + use, out)


def l_det(mat, rel_prec):
    """Exact Gaussian elimination over precision-tracked Laurent series.
    NEVER skips ZERO_O entries (propagates precision loss strictly) and raises
    RuntimeError if any pivot column is unresolved (contains ZERO_O below min nonzero val
    or all entries are ZERO_O with finite precision).
    """
    n = len(mat)
    A = [row[:] for row in mat]
    det = l_const(1)
    for col in range(n):
        # Find pivot with minimum valuation among nonzero entries, and track minimum
        # abs_prec among all ZERO_O(p) entries in this column!
        piv = -1
        min_v = None
        min_zero_p = None
        for r in range(col, n):
            vr, pr, cr = A[r][col]
            if cr:
                if min_v is None or vr < min_v:
                    min_v = vr
                    piv = r
            else:
                if pr is not None:
                    if min_zero_p is None or pr < min_zero_p:
                        min_zero_p = pr
        if piv == -1:
            if min_zero_p is not None:
                raise RuntimeError(
                    f"Unresolved pivot at col {col}: all entries are ZERO_O (min prec {min_zero_p})"
                )
            return l_zero(None)
        if min_zero_p is not None and min_zero_p <= min_v:
            raise RuntimeError(
                f"Unresolved pivot at col {col}: ZERO_O(t^{min_zero_p}) masks nonzero pivot val {min_v}"
            )
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        det = l_mul(det, pv, rel_prec)
        inv_pv = l_inv(pv, rel_prec)
        row_c = A[col]
        for r in range(col + 1, n):
            entry = A[r][col]
            # Exact zero (None abs_prec, empty coeffs) can be skipped safely;
            # ZERO_O(p) with finite p MUST propagate precision loss into row_r!
            if not entry[2] and entry[1] is None:
                continue
            mul = l_mul(entry, inv_pv, rel_prec)
            row_r = A[r]
            for c in range(col + 1, n):
                rc = row_c[c]
                if not rc[2] and rc[1] is None:
                    continue
                row_r[c] = l_add(row_r[c], l_mul(mul, rc, rel_prec))
            row_r[col] = l_zero(None)
    if not det[2] and det[1] is not None:
        raise RuntimeError(f"Determinant precision exhausted: ZERO_O(t^{det[1]})")
    return det


def run_laurent_regression_tests():
    # 1. Precision truncation in l_mul: (1 + O(t^3)) * (1 + t + O(t^5)) -> rel_prec = 3
    x = _l_norm(0, 3, [1, 0, 0])
    y = _l_norm(0, 5, [1, 1, 0, 0, 0])
    z = l_mul(x, y)
    if z[0] != 0 or z[1] != 3 or z[2] != [1, 1, 0]:
        fail(f"l_mul precision regression failed: got {z}")
    # 2. Exact cancellation in l_add reduces to ZERO_O(3)
    d = l_add(x, _l_norm(0, 4, [1, 0, 0, 0]))
    if d[2] != [] or d[1] != 3:
        fail(f"l_add ZERO_O regression failed: got {d}")
    # 3. ZERO_O multiplication: O(t^3) * (t^2 + O(t^5)) -> O(t^5)
    w = l_mul(d, _l_norm(2, 5, [1, 0, 0]))
    if w[2] != [] or w[1] != 5:
        fail(f"l_mul ZERO_O regression failed: got {w}")
    # 4. l_det must raise RuntimeError when ZERO_O(t^2) masks a pivot of val 3!
    bad_mat = [
        [l_zero(2), l_const(1)],
        [l_var(3, 1), l_const(1)],
    ]
    raised = False
    try:
        l_det(bad_mat, 10)
    except RuntimeError:
        raised = True
    if not raised:
        fail("l_det failed to reject ZERO_O(t^2) masking val=3 pivot!")
    # 5. l_det must propagate ZERO_O(t^4) in elimination so final det loses precision
    #    Matrix: [[1, 1], [O(t^4), t^5]] -> Schur complement is t^5 + O(t^4) = O(t^4) -> must raise!
    bad_mat2 = [
        [l_const(1), l_const(1)],
        [l_zero(4), l_var(5, 1)],
    ]
    raised2 = False
    try:
        l_det(bad_mat2, 10)
    except RuntimeError:
        raised2 = True
    if not raised2:
        fail("l_det failed to propagate ZERO_O(t^4) during elimination!")
    # 6. gf_pow must reject 0**0 and 0**(-1)
    for bad_e in (0, -1):
        z_raised = False
        try:
            gf_pow(0, bad_e)
        except ZeroDivisionError:
            z_raised = True
        if not z_raised:
            fail(f"gf_pow(0, {bad_e}) did not raise ZeroDivisionError")


def require_tournament(L):
    n = len(L)
    for i in range(n):
        if len(L[i]) != n or L[i][i] != 0:
            fail(f"Invalid tournament diagonal/shape at row {i}")
        for j in range(i + 1, n):
            a, b = L[i][j], L[j][i]
            if a not in (0, 1) or b not in (0, 1) or (a ^ b) != 1:
                fail(f"Invalid tournament edge at ({i}, {j}): ({a}, {b})")


def lagrange_weights(ws):
    n = len(ws)
    lams = []
    for i in range(n):
        prod = 1
        wi = ws[i]
        for j in range(n):
            if j != i:
                d = wi ^ ws[j]
                if d == 0:
                    fail("Duplicate weights in lagrange_weights")
                prod = gf_mul(prod, d)
        lams.append(gf_inv(prod))
    return lams


def build_B_form(L, ws, d1, d2, power=3):
    require_tournament(L)
    n = len(L)
    lams = lagrange_weights(ws)
    max_p = d1 + d2 + 1
    pows = [[1] * max_p for _ in range(n)]
    for i in range(n):
        for k in range(1, max_p):
            pows[i][k] = gf_mul(pows[i][k - 1], ws[i])
    box = [(i, j) for i in range(d1 + 1) for j in range(d2 + 1)]
    dim = len(box)
    M = [[0] * dim for _ in range(dim)]
    for p in range(n):
        for q in range(n):
            if p != q and L[p][q]:
                wd = ws[p] ^ ws[q]
                wp = gf_pow(wd, power)
                wt = gf_mul(gf_mul(lams[p], lams[q]), wp)
                pp = pows[p]
                pq = pows[q]
                for idx1, (i1, j1) in enumerate(box):
                    wf = gf_mul(wt, gf_mul(pp[i1], pq[j1]))
                    row1 = M[idx1]
                    for idx2, (i2, j2) in enumerate(box):
                        row1[idx2] ^= gf_mul(wf, gf_mul(pq[i2], pp[j2]))
    return M


def seidel_switch(L, verts):
    n = len(L)
    S = set(verts)
    out = [row[:] for row in L]
    for i in range(n):
        for j in range(n):
            if i != j and ((i in S) ^ (j in S)):
                out[i][j] ^= 1
    require_tournament(out)
    return out


def make_random_tournament(n, rng):
    L = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if rng.randint(0, 1):
                L[i][j] = 1
            else:
                L[j][i] = 1
    require_tournament(L)
    return L


# =============================================================================
# Section 1: Exact Algebraic Certification of Engine 3 (2-Target (1, 1) + 1-Peel)
# =============================================================================

def build_M11_GF(L, ws):
    """Exact 28x28 matrix M^{(1, 1)}_{14, L} evaluated over GF(2^16) for S1={0,1}, S2={2,3}, p=4, R=5..13."""
    require_tournament(L)
    R = list(range(5, 14))
    Vrem = [0, 2, 4] + R
    w_rem = [ws[u] for u in Vrem]
    lams_list = lagrange_weights(w_rem)
    lam = {Vrem[k]: lams_list[k] for k in range(12)}
    pows = {}
    for q in Vrem:
        pq = [1] * 10
        for k in range(1, 10):
            pq[k] = gf_mul(pq[k - 1], ws[q])
        pows[q] = pq
    bulk = [(i, j) for i in range(5) for j in range(4)]  # 20
    M = [[0] * 28 for _ in range(28)]
    for q1 in Vrem:
        for q2 in Vrem:
            if q1 != q2 and L[q1][q2]:
                wd = ws[q1] ^ ws[q2]
                w3 = gf_mul(gf_mul(wd, wd), wd)
                wt = gf_mul(gf_mul(lam[q1], lam[q2]), w3)
                for idx1, (i1, j1) in enumerate(bulk):
                    wf = gf_mul(wt, gf_mul(pows[q1][i1], pows[q2][j1]))
                    for idx2, (i2, j2) in enumerate(bulk):
                        M[idx1][idx2] ^= gf_mul(wf, gf_mul(pows[q2][i2], pows[q1][j2]))
    for b_idx, (rk, ak) in enumerate([(0, 1), (2, 3)]):
        for idx1, (ai, bi) in enumerate(bulk):
            wrb = pows[rk][bi]
            for m in range(4):
                col = 20 + 4 * b_idx + m
                s = 0
                for q in Vrem:
                    if q != rk and L[q][ak] != L[q][rk]:
                        wd = ws[q] ^ ws[rk]
                        w3 = gf_mul(gf_mul(wd, wd), wd)
                        s ^= gf_mul(gf_mul(lam[q], w3), pows[q][ai + m])
                val = gf_mul(s, wrb)
                M[idx1][col] ^= val
                M[col][idx1] ^= val
    if L[0][2] ^ L[0][3] ^ L[1][2] ^ L[1][3]:
        wd = ws[0] ^ ws[2]
        w3 = gf_mul(gf_mul(wd, wd), wd)
        for m1 in range(4):
            for m2 in range(4):
                val = gf_mul(w3, gf_mul(pows[2][m1], pows[0][m2]))
                M[20 + m1][24 + m2] ^= val
                M[24 + m2][20 + m1] ^= val
    return M


def det_H10(T1, T2, Tr1, Tr2, Tp, ws9, a1, a2, ap):
    lams = lagrange_weights(ws9)
    pows = [[1] * 10 for _ in range(9)]
    for i in range(9):
        for k in range(1, 10):
            pows[i][k] = gf_mul(pows[i][k - 1], ws9[i])
    H = [[0] * 10 for _ in range(10)]
    inv_a1 = gf_inv(a1)
    inv_a2 = gf_inv(a2)
    inv_ap = gf_inv(ap)
    inv_s12 = gf_inv(a1 ^ a2)
    c_p = gf_mul(gf_mul(inv_a1, inv_a1), gf_mul(gf_mul(inv_a2, inv_a2), inv_ap))
    for rj, j in enumerate((2, 3)):
        a1_jm4 = gf_mul(inv_a1, inv_a1) if j == 2 else inv_a1
        a2_jm4 = gf_mul(inv_a2, inv_a2) if j == 2 else inv_a2
        c_r1 = gf_mul(a1_jm4, gf_mul(inv_s12, gf_mul(inv_a2, inv_ap)))
        c_r2 = gf_mul(a2_jm4, gf_mul(inv_s12, gf_mul(inv_a1, inv_ap)))
        a1_jp2 = gf_pow(a1, j + 2)
        a2_jp2 = gf_pow(a2, j + 2)
        c_L1 = gf_mul(a1_jp2, gf_mul(inv_a2, inv_ap))
        c_L2 = gf_mul(a2_jp2, gf_mul(inv_a1, inv_ap))
        for i in range(5):
            row = 5 * rj + i
            for k in range(2):
                s = 0
                for q in range(9):
                    wqk = gf_mul(lams[q], pows[q][i + k])
                    if j == 2 and Tp[q]:
                        s ^= gf_mul(c_p, wqk)
                    if Tr1[q]:
                        s ^= gf_mul(c_r1, wqk)
                    if Tr2[q]:
                        s ^= gf_mul(c_r2, wqk)
                H[row][k] = s
            for m in range(4):
                s1 = 0
                s2 = 0
                for q in range(9):
                    wqm = gf_mul(lams[q], pows[q][i + m])
                    if T1[q]:
                        s1 ^= wqm
                    if T2[q]:
                        s2 ^= wqm
                H[row][2 + m] = gf_mul(c_L1, s1)
                H[row][6 + m] = gf_mul(c_L2, s2)
    return gf_det(H)


def det_H10_tilde(T1, T2, Tp_xor_Tr1, Tp_xor_Tr2, ws9):
    lams = lagrange_weights(ws9)
    pows = [[1] * 10 for _ in range(9)]
    for i in range(9):
        for k in range(1, 10):
            pows[i][k] = gf_mul(pows[i][k - 1], ws9[i])
    H = [[0] * 10 for _ in range(10)]
    for i in range(5):
        for k in range(2):
            s1 = 0
            s2 = 0
            for q in range(9):
                wqk = gf_mul(lams[q], pows[q][i + k])
                if Tp_xor_Tr1[q]:
                    s1 ^= wqk
                if Tp_xor_Tr2[q]:
                    s2 ^= wqk
            H[i][k] = s1
            H[5 + i][k] = s2
        for m in range(4):
            s1 = 0
            s2 = 0
            for q in range(9):
                wqm = gf_mul(lams[q], pows[q][i + m])
                if T1[q]:
                    s1 ^= wqm
                if T2[q]:
                    s2 ^= wqm
            H[i][2 + m] = s1
            H[5 + i][6 + m] = s2
    return gf_det(H)


def delta_2x2(T1, T2, Tp_xor_Tr1, Tp_xor_Tr2, ws9):
    c1 = sum(T1)
    c2 = sum(T2)
    if c1 not in (4, 5) or c2 not in (4, 5):
        return 0
    S1_5 = [i for i in range(9) if (T1[i] == 0 if c1 == 4 else T1[i] == 1)]
    S2_5 = [i for i in range(9) if (T2[i] == 0 if c2 == 4 else T2[i] == 1)]
    l1 = lagrange_weights([ws9[i] for i in S1_5])
    l2 = lagrange_weights([ws9[i] for i in S2_5])
    u10 = u11 = u20 = u21 = 0
    for idx, q in enumerate(S1_5):
        if Tp_xor_Tr1[q]:
            u10 ^= l1[idx]
            u11 ^= gf_mul(l1[idx], ws9[q])
    for idx, q in enumerate(S2_5):
        if Tp_xor_Tr2[q]:
            u20 ^= l2[idx]
            u21 ^= gf_mul(l2[idx], ws9[q])
    return gf_mul(u10, u21) ^ gf_mul(u11, u20)


def comb_eng3_criterion(T1, T2, Tp_xor_Tr1, Tp_xor_Tr2):
    c1 = sum(T1)
    c2 = sum(T2)
    if c1 not in (4, 5) or c2 not in (4, 5):
        return False
    S1_5 = frozenset(i for i in range(9) if (T1[i] == 0 if c1 == 4 else T1[i] == 1))
    S2_5 = frozenset(i for i in range(9) if (T2[i] == 0 if c2 == 4 else T2[i] == 1))
    X1 = frozenset(i for i in S1_5 if Tp_xor_Tr1[i])
    X2 = frozenset(i for i in S2_5 if Tp_xor_Tr2[i])
    if len(X1) in (0, 5) or len(X2) in (0, 5):
        return False
    q1 = X1 if len(X1) <= 2 else (S1_5 - X1)
    q2 = X2 if len(X2) <= 2 else (S2_5 - X2)
    if len(q1) == 1 and len(q2) == 1 and q1 == q2:
        return False
    if S1_5 == S2_5 and q1 == q2:
        return False
    return True


def verify_section_1():
    print("\n=== Section 1: Algebraic Certification of Engine 3 (2-Target (1, 1) + 1-Peel) ===", flush=True)
    rng = random.Random(2026)
    ws = random.Random(1474).sample(range(1, GF_SIZE), 14)
    R = list(range(5, 14))
    Vrem = [0, 2, 4] + R
    ws9 = [ws[u] for u in R]
    a1, a2, ap = 0x11, 0x1D, 0x23

    # Find a random 14-tournament with det H_10 != 0
    while True:
        L0 = make_random_tournament(14, rng)
        T1 = [L0[u][1] ^ L0[u][0] for u in R]
        T2 = [L0[u][3] ^ L0[u][2] for u in R]
        Tr1 = [L0[u][0] for u in R]
        Tr2 = [L0[u][2] for u in R]
        Tp = [L0[u][4] for u in R]
        dh10 = det_H10(T1, T2, Tr1, Tr2, Tp, ws9, a1, a2, ap)
        if dh10 != 0:
            break

    # 1.1 Exact Seidel-switching invariance of B^{(3)}_{14, L}|_{P_{6,3}} across all 14 singletons!
    B0 = build_B_form(L0, ws, 6, 3, power=3)
    for v in range(14):
        Lv = seidel_switch(L0, [v])
        Bv = build_B_form(Lv, ws, 6, 3, power=3)
        if Bv != B0:
            fail(f"Seidel-switching invariance failed at singleton vertex {v}")
    print("  [1.1 PASS] Exact entry-for-entry Seidel-switching invariance of 28x28 B^{(3)}_{14, L}|_{P_{6,3}} across all 14 vertices.")

    # 1.2 Exact eps^{-16} simultaneous 2-target (1, 1) coalescing from full 28x28 B^{(3)}_{14, L} -> M^{(1, 1)}_{14, L}!
    # Test BOTH delta_12 = 0 and delta_12 = 1!
    alpha1, alpha2 = 0x07, 0x0B
    box63 = [(i, j) for i in range(7) for j in range(4)]  # 28
    rel_p = 10
    for d12 in (0, 1):
        L = [row[:] for row in L0]
        cur_d12 = L[0][2] ^ L[0][3] ^ L[1][2] ^ L[1][3]
        if cur_d12 != d12:
            L[0][2] ^= 1
            L[2][0] ^= 1
        require_tournament(L)
        # Specialize w_1 = w_0 + alpha1*eps, w_3 = w_2 + alpha2*eps
        w_eps = [l_const(ws[u]) for u in range(14)]
        w_eps[1] = l_add(l_const(ws[0]), l_var(1, alpha1))
        w_eps[3] = l_add(l_const(ws[2]), l_var(1, alpha2))
        lam_eps = []
        for i in range(14):
            prod = l_const(1)
            for j in range(14):
                if j != i:
                    prod = l_mul(prod, l_add(w_eps[i], w_eps[j]), rel_p)
            lam_eps.append(l_inv(prod, rel_p))
        pows_eps = []
        for i in range(14):
            pi = [l_const(1)]
            for _ in range(1, 10):
                pi.append(l_mul(pi[-1], w_eps[i], rel_p))
            pows_eps.append(pi)
        # Build full 28x28 B^{(3)}_{14, L}|_{P_{6,3}} directly!
        B_eps = [[l_zero(None) for _ in range(28)] for _ in range(28)]
        for p in range(14):
            for q in range(14):
                if p != q and L[p][q]:
                    wd = l_add(w_eps[p], w_eps[q])
                    w3 = l_mul(wd, l_mul(wd, wd, rel_p), rel_p)
                    wt = l_mul(l_mul(lam_eps[p], lam_eps[q], rel_p), w3, rel_p)
                    for idx1, (i1, j1) in enumerate(box63):
                        wf = l_mul(wt, l_mul(pows_eps[p][i1], pows_eps[q][j1], rel_p), rel_p)
                        for idx2, (i2, j2) in enumerate(box63):
                            B_eps[idx1][idx2] = l_add(
                                B_eps[idx1][idx2],
                                l_mul(wf, l_mul(pows_eps[q][i2], pows_eps[p][j2], rel_p), rel_p),
                            )
        dB_eps = l_det(B_eps, rel_p)
        # Predicted leading term: (lam_{r1}^{Vrem} * lam_{r2}^{Vrem})^8 / (alpha1^8 alpha2^8 (w_0+w_2)^8) * det M^{(1,1)} * eps^{-16}
        lams_rem = lagrange_weights([ws[u] for u in Vrem])
        lam_r1, lam_r2 = lams_rem[0], lams_rem[1]
        num = gf_pow(gf_mul(lam_r1, lam_r2), 8)
        den = gf_pow(gf_mul(gf_mul(alpha1, alpha2), ws[0] ^ ws[2]), 8)
        dM11 = gf_det(build_M11_GF(L, ws))
        pred_eps = gf_mul(gf_mul(num, gf_inv(den)), dM11)
        if dB_eps[0] != -16 or dB_eps[2][0] != pred_eps or pred_eps == 0:
            fail(f"eps^-16 coalescing mismatch at d12={d12}: got val={dB_eps[0]} c0={dB_eps[2][0]:#x}, pred={pred_eps:#x}")
    print("  [1.2 PASS] Exact eps^{-16} simultaneous 2-target (1, 1) coalescing from 28x28 B^{(3)}_{14, L} -> M^{(1, 1)}_{14, L} (both d12=0 and d12=1).")

    # 1.3 Exact t^{16} three-scale limit of M^{(1, 1)}_{14, L} across ALL 8 combinations of (d12, flip_R, flip_pS)!
    bulk_14 = [(i, j) for i in range(5) for j in range(4)]
    mt = 40
    f_B9_16 = gf_pow(gf_inv(gf_mul(gf_mul(a1, a2), ap)), 16)
    pred_rat = gf_mul(f_B9_16, gf_mul(dh10, dh10))
    for d12 in (0, 1):
        for flip_R in (False, True):
            for flip_pS in (False, True):
                L = [row[:] for row in L0]
                if flip_R:
                    L[5][6] ^= 1
                    L[6][5] ^= 1
                if flip_pS:
                    for k in (0, 1, 2, 3):
                        L[4][k] ^= 1
                        L[k][4] ^= 1
                cur_d12 = L[0][2] ^ L[0][3] ^ L[1][2] ^ L[1][3]
                if cur_d12 != d12:
                    L[0][2] ^= 1
                    L[2][0] ^= 1
                require_tournament(L)
                w2 = {u: l_const(ws[u]) for u in R}
                w2[0] = l_var(-2, a1)
                w2[2] = l_var(-2, a2)
                w2[4] = l_var(-1, ap)
                lam2 = {}
                for q in Vrem:
                    prod = l_const(1)
                    for u in Vrem:
                        if u != q:
                            prod = l_mul(prod, l_add(w2[q], w2[u]), mt)
                    lam2[q] = l_inv(prod, mt)
                pows2 = {q: [l_const(1)] for q in Vrem}
                for q in Vrem:
                    for _ in range(1, 10):
                        pows2[q].append(l_mul(pows2[q][-1], w2[q], mt))
                M = [[l_zero(None) for _ in range(28)] for _ in range(28)]
                for q1 in Vrem:
                    for q2 in Vrem:
                        if q1 != q2 and L[q1][q2]:
                            wd = l_add(w2[q1], w2[q2])
                            w3 = l_mul(wd, l_mul(wd, wd, mt), mt)
                            wt = l_mul(l_mul(lam2[q1], lam2[q2], mt), w3, mt)
                            for i, (i1, j1) in enumerate(bulk_14):
                                wf = l_mul(wt, l_mul(pows2[q1][i1], pows2[q2][j1], mt), mt)
                                for j, (i2, j2) in enumerate(bulk_14):
                                    M[i][j] = l_add(M[i][j], l_mul(wf, l_mul(pows2[q2][i2], pows2[q1][j2], mt), mt))
                for b_idx, (rk, ak) in enumerate([(0, 1), (2, 3)]):
                    for i, (ai, bi) in enumerate(bulk_14):
                        wrb = pows2[rk][bi]
                        for m in range(4):
                            col = 20 + 4 * b_idx + m
                            s = l_zero(None)
                            for q in Vrem:
                                if q != rk and L[q][ak] != L[q][rk]:
                                    wd = l_add(w2[q], w2[rk])
                                    w3 = l_mul(wd, l_mul(wd, wd, mt), mt)
                                    s = l_add(s, l_mul(l_mul(lam2[q], w3, mt), pows2[q][ai + m], mt))
                            val = l_mul(s, wrb, mt)
                            M[i][col] = l_add(M[i][col], val)
                            M[col][i] = l_add(M[col][i], val)
                if L[0][2] ^ L[0][3] ^ L[1][2] ^ L[1][3]:
                    wd = l_add(w2[0], w2[2])
                    w3 = l_mul(wd, l_mul(wd, wd, mt), mt)
                    for m1 in range(4):
                        for m2 in range(4):
                            val = l_mul(w3, l_mul(pows2[2][m1], pows2[0][m2], mt), mt)
                            M[20 + m1][24 + m2] = l_add(M[20 + m1][24 + m2], val)
                            M[24 + m2][20 + m1] = l_add(M[24 + m2][20 + m1], val)
                d_res = l_det(M, mt)
                L9 = [[L[u][w] for w in R] for u in R]
                dB9 = gf_det(build_B_form(L9, ws9, 3, 1, power=3))
                if dB9 == 0:
                    fail("Unexpected dB9 == 0")
                rat = gf_mul(d_res[2][0], gf_inv(dB9))
                if d_res[0] != 16 or rat != pred_rat:
                    fail(
                        f"t^16 factorization mismatch at (d12={d12}, fR={flip_R}, fpS={flip_pS}): "
                        f"val={d_res[0]} rat={rat:#x} pred={pred_rat:#x}"
                    )
    print(f"  [1.3 PASS] Exact t^16 factorization (ratio {pred_rat:#06x}) across all 8 combinations of (d12, flip_R, flip_pS).")

    # 1.4 Exact reduction det H_10 <-> det H~_10 <-> Delta_2x2 <-> combinatorial criterion across 500 random trials!
    rng_c = random.Random(777)
    wins = 0
    for _ in range(500):
        t1 = [rng_c.randint(0, 1) for _ in range(9)]
        t2 = [rng_c.randint(0, 1) for _ in range(9)]
        tr1 = [rng_c.randint(0, 1) for _ in range(9)]
        tr2 = [rng_c.randint(0, 1) for _ in range(9)]
        tp = [rng_c.randint(0, 1) for _ in range(9)]
        x1 = [tp[i] ^ tr1[i] for i in range(9)]
        x2 = [tp[i] ^ tr2[i] for i in range(9)]
        d10 = det_H10(t1, t2, tr1, tr2, tp, ws9, a1, a2, ap)
        dt10 = det_H10_tilde(t1, t2, x1, x2, ws9)
        d2 = delta_2x2(t1, t2, x1, x2, ws9)
        ok = comb_eng3_criterion(t1, t2, x1, x2)
        if (d10 != 0) != (dt10 != 0) or (dt10 != 0) != (d2 != 0) or (d2 != 0) != ok:
            fail(f"Criterion mismatch: d10={d10}, dt10={dt10}, d2={d2}, ok={ok}")
        if ok:
            wins += 1
    print(f"  [1.4 PASS] Exact equivalence (det H_10 != 0) <=> (det H~_10 != 0) <=> (Delta != 0) <=> 4-line criterion on 500 trials (wins={wins}, 0 FP, 0 FN).")


# =============================================================================
# Section 2: Complete Zero-SAT Proof of Lemma 5.5 (All 2^91 14-Tournaments)
# =============================================================================

PARTITIONS_15 = []
for _p in range(5):
    _rem = [i for i in range(5) if i != _p]
    for (_a, _b), (_c, _d) in (
        ((_rem[0], _rem[1]), (_rem[2], _rem[3])),
        ((_rem[0], _rem[2]), (_rem[1], _rem[3])),
        ((_rem[0], _rem[3]), (_rem[1], _rem[2])),
    ):
        PARTITIONS_15.append((_a, _b, _c, _d, _p))

ALL9 = (1 << 9) - 1
ALL10 = (1 << 10) - 1
ALL11 = (1 << 11) - 1
ALL14 = (1 << 14) - 1


def Q_wins_eng3(codes):
    """Return True iff at least one of the 15 partitions (S1, S2; p) of Q satisfies
    the exact Engine-3 combinatorial criterion on the 9 exterior 4-bit codes in F_2^4.
    """
    vecs = [0, 0, 0, 0, 0]
    for q, code in enumerate(codes):
        if code & 1:
            vecs[0] |= 1 << q
        if code & 2:
            vecs[1] |= 1 << q
        if code & 4:
            vecs[2] |= 1 << q
        if code & 8:
            vecs[3] |= 1 << q
    for a, b, c, d, p in PARTITIONS_15:
        t1 = vecs[a] ^ vecs[b]
        c1 = t1.bit_count()
        if c1 not in (4, 5):
            continue
        t2 = vecs[c] ^ vecs[d]
        c2 = t2.bit_count()
        if c2 not in (4, 5):
            continue
        s1_5 = (ALL9 ^ t1) if c1 == 4 else t1
        s2_5 = (ALL9 ^ t2) if c2 == 4 else t2
        x1 = (vecs[p] ^ vecs[a]) & s1_5
        if x1 == 0 or x1 == s1_5:
            continue
        x2 = (vecs[p] ^ vecs[c]) & s2_5
        if x2 == 0 or x2 == s2_5:
            continue
        q1 = x1 if x1.bit_count() <= 2 else (s1_5 ^ x1)
        q2 = x2 if x2.bit_count() <= 2 else (s2_5 ^ x2)
        if q1.bit_count() == 1 and q2.bit_count() == 1 and q1 == q2:
            continue
        if s1_5 == s2_5 and q1 == q2:
            continue
        return True
    return False


def build_F_sym_group():
    """Construct the exact physical symmetry group G = F_2^3 rtimes S_4 (|G| = 192)
    on exterior 3-bit patterns of F = {f0, f1, f2, f3} in two independent ways:
      (1) explicit formula x'_j = b_{sigma(j)} ^ b_{sigma(0)} ^ t_j (sigma in S_4, t in F_2^3),
          where b = (0, x_1, x_2, x_3);
      (2) closure under composition of the physical elementary generators:
          adjacent swaps (f0,f1), (f1,f2), (f2,f3) and singleton Seidel switches of f0, f1, f2, f3.
    Verify exact equality of both sets, |G| = 192, and exact Engine-3 invariance under every generator.
    """
    # (1) Explicit formula
    explicit = []
    for perm in itertools.permutations(range(4)):
        for t in range(8):
            img = []
            for x in range(8):
                b = (0, x & 1, (x >> 1) & 1, (x >> 2) & 1)
                ref = b[perm[0]]
                y0 = (b[perm[1]] ^ ref) ^ (t & 1)
                y1 = (b[perm[2]] ^ ref) ^ ((t >> 1) & 1)
                y2 = (b[perm[3]] ^ ref) ^ ((t >> 2) & 1)
                img.append(y0 | (y1 << 1) | (y2 << 2))
            explicit.append(tuple(img))
    if len(explicit) != 192 or len(set(explicit)) != 192:
        fail(f"Physical F-symmetry group size error: {len(explicit)}, unique={len(set(explicit))}")

    # (2) Closure from elementary physical generators
    gens = []
    # Adjacent vertex swaps in F = {f0, f1, f2, f3}:
    for perm in ((1, 0, 2, 3), (0, 2, 1, 3), (0, 1, 3, 2)):
        img = []
        for x in range(8):
            b = (0, x & 1, (x >> 1) & 1, (x >> 2) & 1)
            ref = b[perm[0]]
            img.append((b[perm[1]] ^ ref) | ((b[perm[2]] ^ ref) << 1) | ((b[perm[3]] ^ ref) << 2))
        gens.append(tuple(img))
    # Singleton Seidel switches of f0 (adds 7), f1 (adds 1), f2 (adds 2), f3 (adds 4):
    for t in (7, 1, 2, 4):
        gens.append(tuple(x ^ t for x in range(8)))

    closure = {tuple(range(8))}
    frontier = [tuple(range(8))]
    while frontier:
        cur = frontier.pop()
        for g in gens:
            nxt = tuple(g[cur[i]] for i in range(8))
            if nxt not in closure:
                closure.add(nxt)
                frontier.append(nxt)
    if closure != set(explicit):
        fail("Elementary physical generator closure does not match explicit F_2^3 rtimes S_4 group")

    # (3) Predicate-invariance regression check: every generator must preserve Q_wins_eng3 on F U {p}!
    # Under a transformation g in G acting on bits 0..2 of a 4-bit code c = (x_1, x_2, x_3, b_p),
    # if g changes the reference vertex from f0 to f_{sigma(0)}, then b_p shifts by b_{sigma(0)}!
    # Wait: for the 7 elementary generators:
    #   - swaps (f1,f2), (f2,f3) and switches of f1, f2, f3 keep f0 fixed -> bit 3 unchanged!
    #   - switch of f0 flips bit 3 for all q in R (i.e. c -> (c ^ 7) ^ 8 = c ^ 15)!
    #   - swap (f0, f1) changes reference f0 -> f1, so bit 3 shifts by bit 0 (b_p' = b_p ^ x_1)!
    gen_ext4 = []
    # Swap (f0, f1): b = (0, x1, x2, x3, bp) -> ref = x1 -> (x1, x2^x1, x3^x1, bp^x1)
    gen_ext4.append(tuple(
        ((x & 1) | (((((x >> 1) & 1) ^ (x & 1)) << 1)) | (((((x >> 2) & 1) ^ (x & 1)) << 2)) | (((((x >> 3) & 1) ^ (x & 1)) << 3)))
        for x in range(16)
    ))
    # Swaps (f1, f2), (f2, f3) keeping f0 fixed (bit 3 fixed)
    for g3 in gens[1:3]:
        gen_ext4.append(tuple(g3[x & 7] | (x & 8) for x in range(16)))
    # Switch f0 (flips all 4 bits relative to f0)
    gen_ext4.append(tuple(x ^ 15 for x in range(16)))
    # Switches f1, f2, f3 (keep bit 3 fixed)
    for t in (1, 2, 4):
        gen_ext4.append(tuple(x ^ t for x in range(16)))

    rng_inv = random.Random(202614)
    for _ in range(500):
        codes = [rng_inv.randrange(16) for _ in range(9)]
        w0 = Q_wins_eng3(codes)
        for g4 in gen_ext4:
            if Q_wins_eng3([g4[c] for c in codes]) != w0:
                fail("Engine-3 predicate failed physical generator invariance check")
    return explicit


def enumerate_F_orbits_by_k(G):
    """Exhaustively enumerate ALL weak compositions of 10 into 8 nonnegative parts
    (C(17, 7) = 19,448), partition those with k in {5, 6, 7, 8} into exact G-orbits,
    and cross-check the orbit count via Burnside's lemma.
    """
    orbits_by_k = {5: {}, 6: {}, 7: {}, 8: {}}
    comps_ge5 = []
    total_weak = 0
    for bars in itertools.combinations(range(17), 7):
        total_weak += 1
        prev = -1
        vec = []
        for b in bars:
            vec.append(b - prev - 1)
            prev = b
        vec.append(16 - prev)
        tvec = tuple(vec)
        k = sum(1 for x in tvec if x > 0)
        if k >= 5:
            comps_ge5.append(tvec)
            canon = min(tuple(tvec[p[i]] for i in range(8)) for p in G)
            orbits_by_k[k][canon] = orbits_by_k[k].get(canon, 0) + 1
    if total_weak != 19448:
        fail(f"Expected 19,448 weak compositions of 10 into 8 parts, got {total_weak}")
    # Burnside lemma check on comps_ge5: (1/|G|) * sum_{g in G} |Fix(g)| == total orbits!
    fix_sum = 0
    for g in G:
        for v in comps_ge5:
            ok = True
            for i in range(8):
                if v[g[i]] != v[i]:
                    ok = False
                    break
            if ok:
                fix_sum += 1
    if fix_sum % len(G) != 0:
        fail(f"Burnside sum {fix_sum} not divisible by |G|={len(G)}")
    burnside_orbits = fix_sum // len(G)
    total_orbits = sum(len(d) for d in orbits_by_k.values())
    if burnside_orbits != total_orbits:
        fail(f"Burnside orbit count {burnside_orbits} != enumerated orbits {total_orbits}")
    return orbits_by_k, burnside_orbits


_q8_cache = {}


def all8_win(codes8_sorted, fd_b3):
    key = (codes8_sorted, fd_b3)
    res = _q8_cache.get(key)
    if res is not None:
        return res
    c8 = list(codes8_sorted)
    for unk in range(8):
        if not Q_wins_eng3(c8 + [fd_b3 | unk]):
            _q8_cache[key] = False
            return False
    _q8_cache[key] = True
    return True


def check_full14_has_zero_eng3(adj14_noF):
    """Given all edges of a 14-tournament except the 6 edges inside F={0,1,2,3},
    return True iff SOME of the 64 internal tournaments on F has ZERO Engine-3 winners.
    """
    f_edges = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))
    for fmask in range(64):
        adj = adj14_noF[:]
        for idx, (a, b) in enumerate(f_edges):
            if (fmask >> idx) & 1:
                adj[a] |= 1 << b
            else:
                adj[b] |= 1 << a
        won = False
        for q0 in range(10):
            a0 = adj[q0]
            for q1 in range(q0 + 1, 11):
                d1 = a0 ^ adj[q1]
                for q2 in range(q1 + 1, 12):
                    d2 = a0 ^ adj[q2]
                    for q3 in range(q2 + 1, 13):
                        d3 = a0 ^ adj[q3]
                        for q4 in range(q3 + 1, 14):
                            d4 = a0 ^ adj[q4]
                            rm = ALL14 ^ ((1 << q0) | (1 << q1) | (1 << q2) | (1 << q3) | (1 << q4))
                            codes = []
                            x = rm
                            while x:
                                b = x & -x
                                x ^= b
                                codes.append(
                                    (1 if (d1 & b) else 0)
                                    | (2 if (d2 & b) else 0)
                                    | (4 if (d3 & b) else 0)
                                    | (8 if (d4 & b) else 0)
                                )
                            if Q_wins_eng3(codes):
                                won = True
                                break
                        if won:
                            break
                    if won:
                        break
                if won:
                    break
            if won:
                break
        if not won:
            return True
    return False


def solve_lex_orbit(atoms, kmax):
    """Prove 0 survivors for a lexicographically extremal 4-subset F maximizing k(F)=kmax
    and minimizing a_max(F) among all 4-subsets with k(F)=kmax, under Engine 3 == 0.
    Uses:
      - Redei's theorem (independent Hamiltonian path inside each atom of size >= 2),
      - Q = F U {p} Engine-3 failure + 1-swap lexicographic extremality (k_9 <= kmax, and
        if k_9 == kmax then max_bin + 1 >= a_max),
      - 2-swap lexicographic extremality (k_8 <= kmax, and if k_8 == kmax then max_bin + 2 >= a_max),
      - AC-3 arc consistency,
      - Lazy 2-swap Q' = (F \\ {f_d}) U {p1, p2} Engine-3 check across all 8 internal-F extensions,
      - Depth-3 3-swap k({f_a, p1, p2, p3}) <= kmax on 7 remaining W-vertices,
      - Depth-4 exact lexicographic extremality on F' = {p1, p2, p3, p4} across all 10 exterior vertices,
      - Depth-5 Engine-3 check on Q' = {p1, p2, p3, p4, p5} across all 9 exterior vertices,
      - Exhaustive 64-way internal-F Engine-3 verification at every surviving leaf.
    """
    by_atom = {}
    for q, a in enumerate(atoms):
        by_atom.setdefault(a, []).append(q)
    amax = max(len(vs) for vs in by_atom.values())
    forced_edges = []
    for vs in by_atom.values():
        for i in range(len(vs) - 1):
            forced_edges.append((vs[i], vs[i + 1]))

    fvecs = [0, 0, 0, 0]
    for q in range(10):
        for j in range(3):
            if (atoms[q] >> j) & 1:
                fvecs[j + 1] |= 1 << q
    f_pairs = [(fvecs[a], fvecs[a] ^ fvecs[b]) for a in range(4) for b in range(a + 1, 4)]
    f_triples = ((0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 3, 1), (1, 2, 3, 0))

    fails = []
    for p in range(10):
        rest = [q for q in range(10) if q != p]
        base9 = [atoms[q] for q in rest]
        must1 = 0
        must0 = 0
        for u, v in forced_edges:
            if u == p:
                must1 |= 1 << v
            elif v == p:
                must0 |= 1 << u
        fl = []
        for vp in range(512):
            m = 0
            for i, q in enumerate(rest):
                if (vp >> i) & 1:
                    m |= 1 << q
            if (m & must1) != must1 or (m & must0) != 0:
                continue
            codes = [base9[i] | (((vp >> i) & 1) << 3) for i in range(9)]
            if Q_wins_eng3(codes):
                continue
            too_good = False
            for mode in range(4):
                cnts = [0] * 8
                for c in codes:
                    b0, b1, b2, b3 = c & 1, (c >> 1) & 1, (c >> 2) & 1, (c >> 3) & 1
                    if mode == 0:
                        c3 = b1 | (b2 << 1) | (b3 << 2)
                    elif mode == 1:
                        c3 = b0 | (b2 << 1) | (b3 << 2)
                    elif mode == 2:
                        c3 = b0 | (b1 << 1) | (b3 << 2)
                    else:
                        c3 = (b0 ^ b1) | ((b0 ^ b2) << 1) | ((b0 ^ b3) << 2)
                    cnts[c3] += 1
                k9 = sum(1 for x in cnts if x > 0)
                if k9 > kmax or (k9 == kmax and max(cnts) + 1 < amax):
                    too_good = True
                    break
            if not too_good:
                fl.append(m)
        fails.append(fl)

    compat = [[[0] * 10 for _ in range(len(fails[p]))] for p in range(10)]
    for p1 in range(10):
        for p2 in range(p1 + 1, 10):
            rem8 = ALL10 ^ (1 << p1) ^ (1 << p2)
            fp1 = fails[p1]
            fp2 = fails[p2]
            for i1, m1 in enumerate(fp1):
                b12 = (m1 >> p2) & 1
                d1s = [(fa ^ m1) & rem8 for fa, _ in f_pairs]
                mask2 = 0
                for i2, m2 in enumerate(fp2):
                    if ((m2 >> p1) & 1) == b12:
                        continue
                    ok = True
                    for k_idx, (fa, d_ab) in enumerate(f_pairs):
                        b0 = d_ab & rem8
                        n0 = rem8 ^ b0
                        b1 = d1s[k_idx]
                        n1 = rem8 ^ b1
                        b2 = (fa ^ m2) & rem8
                        n2 = rem8 ^ b2
                        c00 = n0 & n1
                        c01 = n0 & b1
                        c10 = b0 & n1
                        c11 = b0 & b1
                        bins = (
                            c00 & n2,
                            c00 & b2,
                            c01 & n2,
                            c01 & b2,
                            c10 & n2,
                            c10 & b2,
                            c11 & n2,
                            c11 & b2,
                        )
                        k8 = sum(1 for bn in bins if bn)
                        if k8 > kmax:
                            ok = False
                            break
                        if k8 == kmax and max(bn.bit_count() for bn in bins) + 2 < amax:
                            ok = False
                            break
                    if ok:
                        mask2 |= 1 << i2
                        compat[p2][i2][p1] |= 1 << i1
                compat[p1][i1][p2] = mask2

    dom = [(1 << len(fails[p])) - 1 for p in range(10)]
    changed = True
    while changed:
        changed = False
        for p1 in range(10):
            d1 = dom[p1]
            if d1 == 0:
                return 0, 0, 0
            x = d1
            while x:
                bit = x & -x
                i1 = bit.bit_length() - 1
                x ^= bit
                for p2 in range(10):
                    if p2 != p1 and (compat[p1][i1][p2] & dom[p2]) == 0:
                        dom[p1] ^= bit
                        changed = True
                        break

    pair_q_cache = {}

    def pair_q_ok(p1, i1, p2, i2):
        if p1 > p2:
            p1, i1, p2, i2 = p2, i2, p1, i1
        key = (p1, i1, p2, i2)
        res = pair_q_cache.get(key)
        if res is not None:
            return res
        m1 = fails[p1][i1]
        m2 = fails[p2][i2]
        l_p1 = (~m1) & ALL10
        l_p2 = (~m2) & ALL10
        d_p2 = l_p2 ^ l_p1
        rem8_list = [q for q in range(10) if q != p1 and q != p2]
        for a, b, c, d in f_triples:
            d_a = fvecs[a] ^ l_p1
            d_b = fvecs[b] ^ l_p1
            d_c = fvecs[c] ^ l_p1
            codes8 = tuple(
                sorted(
                    (
                        ((d_a >> q) & 1)
                        | (((d_b >> q) & 1) << 1)
                        | (((d_c >> q) & 1) << 2)
                        | (((d_p2 >> q) & 1) << 3)
                    )
                    for q in rem8_list
                )
            )
            fd_b3 = (((fvecs[d] >> p2) ^ (fvecs[d] >> p1)) & 1) << 3
            if all8_win(codes8, fd_b3):
                pair_q_cache[key] = False
                return False
        pair_q_cache[key] = True
        return True

    p_to_F = [atoms[p] << 1 for p in range(10)]
    chosen_list = []
    nodes = 0
    leaves = 0
    sols = 0

    def check_new_tuples(p_new, i_new, l_new, depth):
        for pa, ia, _ in chosen_list:
            if not pair_q_ok(pa, ia, p_new, i_new):
                return False
        n_prev = len(chosen_list)
        if depth >= 3:
            m_new_W = (l_new >> 4) & ALL10
            for i in range(n_prev):
                pa, _, la = chosen_list[i]
                ma_W = (la >> 4) & ALL10
                for j in range(i + 1, n_prev):
                    pb, _, lb = chosen_list[j]
                    mb_W = (lb >> 4) & ALL10
                    rem7 = ALL10 ^ (1 << pa) ^ (1 << pb) ^ (1 << p_new)
                    for fa in fvecs:
                        b0 = (fa ^ ma_W) & rem7
                        n0 = rem7 ^ b0
                        b1 = (fa ^ mb_W) & rem7
                        n1 = rem7 ^ b1
                        b2 = (fa ^ m_new_W) & rem7
                        n2 = rem7 ^ b2
                        c00 = n0 & n1
                        c01 = n0 & b1
                        c10 = b0 & n1
                        c11 = b0 & b1
                        cnt = (
                            bool(c00 & n2)
                            + bool(c00 & b2)
                            + bool(c01 & n2)
                            + bool(c01 & b2)
                            + bool(c10 & n2)
                            + bool(c10 & b2)
                            + bool(c11 & n2)
                            + bool(c11 & b2)
                        )
                        if cnt > kmax:
                            return False
        if depth >= 4:
            for i in range(n_prev):
                pa, _, la = chosen_list[i]
                for j in range(i + 1, n_prev):
                    pb, _, lb = chosen_list[j]
                    for k in range(j + 1, n_prev):
                        pc, _, lc = chosen_list[k]
                        rm10 = ALL14 ^ (1 << (pa + 4)) ^ (1 << (pb + 4)) ^ (1 << (pc + 4)) ^ (1 << (p_new + 4))
                        d1 = (la ^ lb) & rm10
                        d2 = (la ^ lc) & rm10
                        d3 = (la ^ l_new) & rm10
                        n1 = rm10 ^ d1
                        n2 = rm10 ^ d2
                        n3 = rm10 ^ d3
                        c00 = n1 & n2
                        c01 = n1 & d2
                        c10 = d1 & n2
                        c11 = d1 & d2
                        bins = (
                            c00 & n3,
                            c00 & d3,
                            c01 & n3,
                            c01 & d3,
                            c10 & n3,
                            c10 & d3,
                            c11 & n3,
                            c11 & d3,
                        )
                        k10 = sum(1 for bn in bins if bn)
                        if k10 > kmax:
                            return False
                        if k10 == kmax and max(bn.bit_count() for bn in bins) < amax:
                            return False
        if depth >= 5:
            for i in range(n_prev):
                pa, _, la = chosen_list[i]
                for j in range(i + 1, n_prev):
                    pb, _, lb = chosen_list[j]
                    d1 = la ^ lb
                    for k in range(j + 1, n_prev):
                        pc, _, lc = chosen_list[k]
                        d2 = la ^ lc
                        for r in range(k + 1, n_prev):
                            pd, _, ld = chosen_list[r]
                            d3 = la ^ ld
                            d4 = la ^ l_new
                            rm9 = (
                                ALL14
                                ^ (1 << (pa + 4))
                                ^ (1 << (pb + 4))
                                ^ (1 << (pc + 4))
                                ^ (1 << (pd + 4))
                                ^ (1 << (p_new + 4))
                            )
                            codes = []
                            x = rm9
                            while x:
                                b = x & -x
                                x ^= b
                                codes.append(
                                    (1 if (d1 & b) else 0)
                                    | (2 if (d2 & b) else 0)
                                    | (4 if (d3 & b) else 0)
                                    | (8 if (d4 & b) else 0)
                                )
                            if Q_wins_eng3(codes):
                                return False
        return True

    def bt(rem_mask, dom_list, depth):
        nonlocal nodes, leaves, sols
        if rem_mask == 0:
            leaves += 1
            adj14 = [0] * 14
            for p, idx, _ in chosen_list:
                adj14[4 + p] = fails[p][idx] << 4
                adj14[0] |= 1 << (4 + p)
                for j in range(3):
                    if (atoms[p] >> j) & 1:
                        adj14[4 + p] |= 1 << (j + 1)
                    else:
                        adj14[j + 1] |= 1 << (4 + p)
            if check_full14_has_zero_eng3(adj14):
                sols += 1
            return
        best_p = -1
        best_cnt = 1000000
        x = rem_mask
        while x:
            b = x & -x
            p = b.bit_length() - 1
            x ^= b
            c = dom_list[p].bit_count()
            if c == 0:
                return
            if c < best_cnt:
                best_cnt = c
                best_p = p
                if c == 1:
                    break
        nxt_rem = rem_mask ^ (1 << best_p)
        dp = dom_list[best_p]
        fp = fails[best_p]
        cp = compat[best_p]
        f_to_p = (~p_to_F[best_p]) & 15
        while dp:
            bit = dp & -dp
            idx = bit.bit_length() - 1
            dp ^= bit
            nodes += 1
            mp = fp[idx]
            l_p = f_to_p | (((~mp) & ALL10 & ~(1 << best_p)) << 4)
            if not check_new_tuples(best_p, idx, l_p, depth + 1):
                continue
            new_dom = dom_list[:]
            ok = True
            y = nxt_rem
            while y:
                yb = y & -y
                v = yb.bit_length() - 1
                y ^= yb
                nd = new_dom[v] & cp[idx][v]
                if nd == 0:
                    ok = False
                    break
                new_dom[v] = nd
            if ok:
                chosen_list.append((best_p, idx, l_p))
                bt(nxt_rem, new_dom, depth + 1)
                chosen_list.pop()

    bt(ALL10, dom, 0)
    return nodes, leaves, sols


def solve_k4_le4_3atom(part3):
    """Under k_4^*(L) <= 4 (hence k_3^*(L) <= 3), prove 0 survivors for a 3-subset S0
    with 3 nonempty atoms of sizes part3 = (a0, a1, a2) summing to 11.
    """
    atoms11 = [0] * part3[0] + [1] * part3[1] + [2] * part3[2]
    svecs = [0, 0, 0]
    for q in range(11):
        if atoms11[q] & 1:
            svecs[1] |= 1 << q
        if atoms11[q] & 2:
            svecs[2] |= 1 << q
    forced_edges = []
    off = 0
    for sz in part3:
        for i in range(sz - 1):
            forced_edges.append((off + i, off + i + 1))
        off += sz

    fails11 = []
    for p in range(11):
        rest = [q for q in range(11) if q != p]
        base10 = [atoms11[q] for q in rest]
        must1 = 0
        must0 = 0
        for u, v in forced_edges:
            if u == p:
                must1 |= 1 << v
            elif v == p:
                must0 |= 1 << u
        fl = []
        for vp in range(1024):
            m = 0
            for i, q in enumerate(rest):
                if (vp >> i) & 1:
                    m |= 1 << q
            if (m & must1) != must1 or (m & must0) != 0:
                continue
            seen4 = 0
            for i, q in enumerate(rest):
                seen4 |= 1 << (base10[i] | (((vp >> i) & 1) << 2))
            if seen4.bit_count() > 4:
                continue
            ok3 = True
            for mode in range(3):
                s3 = 0
                for i, q in enumerate(rest):
                    b0 = base10[i] & 1
                    b1 = (base10[i] >> 1) & 1
                    b2 = (vp >> i) & 1
                    if mode == 0:
                        c2 = b1 | (b2 << 1)
                    elif mode == 1:
                        c2 = b0 | (b2 << 1)
                    else:
                        c2 = (b0 ^ b1) | ((b0 ^ b2) << 1)
                    s3 |= 1 << c2
                if s3.bit_count() > 3:
                    ok3 = False
                    break
            if ok3:
                fl.append(m)
        fails11.append(fl)

    compat11 = [[[0] * 11 for _ in range(len(fails11[p]))] for p in range(11)]
    for p1 in range(11):
        for p2 in range(p1 + 1, 11):
            rem9 = ALL11 ^ (1 << p1) ^ (1 << p2)
            rem9_list = [q for q in range(11) if q != p1 and q != p2]
            fp1 = fails11[p1]
            fp2 = fails11[p2]
            for i1, m1 in enumerate(fp1):
                b12 = (m1 >> p2) & 1
                mask2 = 0
                for i2, m2 in enumerate(fp2):
                    if ((m2 >> p1) & 1) == b12:
                        continue
                    ok = True
                    for sa in svecs:
                        d1 = (sa ^ m1) & rem9
                        n1 = rem9 ^ d1
                        d2 = (sa ^ m2) & rem9
                        n2 = rem9 ^ d2
                        if (bool(n1 & n2) + bool(n1 & d2) + bool(d1 & n2) + bool(d1 & d2)) > 3:
                            ok = False
                            break
                    if not ok:
                        continue
                    codes9 = [atoms11[q] | (((m1 >> q) & 1) << 2) | (((m2 >> q) & 1) << 3) for q in rem9_list]
                    if Q_wins_eng3(codes9):
                        continue
                    mask2 |= 1 << i2
                    compat11[p2][i2][p1] |= 1 << i1
                compat11[p1][i1][p2] = mask2

    dom11 = [(1 << len(fails11[p])) - 1 for p in range(11)]
    changed = True
    while changed:
        changed = False
        for p1 in range(11):
            d1 = dom11[p1]
            if d1 == 0:
                return 0, 0, 0
            x = d1
            while x:
                bit = x & -x
                i1 = bit.bit_length() - 1
                x ^= bit
                for p2 in range(11):
                    if p2 != p1 and (compat11[p1][i1][p2] & dom11[p2]) == 0:
                        dom11[p1] ^= bit
                        changed = True
                        break

    chosen11 = [0] * 11
    nodes = 0
    leaves = 0
    sols = 0

    def bt(rem_mask, dom_list):
        nonlocal nodes, leaves, sols
        if rem_mask == 0:
            leaves += 1
            adj = [0] * 14
            for q in range(11):
                adj[3 + q] = chosen11[q] << 3
                adj[0] |= 1 << (3 + q)
                for j in range(2):
                    if (atoms11[q] >> j) & 1:
                        adj[3 + q] |= 1 << (j + 1)
                    else:
                        adj[j + 1] |= 1 << (3 + q)
            # Check Q subset U = {3..13} (uses ZERO internal edges of S0!)
            for q0 in range(3, 10):
                a0 = adj[q0]
                for q1 in range(q0 + 1, 11):
                    d1 = a0 ^ adj[q1]
                    for q2 in range(q1 + 1, 12):
                        d2 = a0 ^ adj[q2]
                        for q3 in range(q2 + 1, 13):
                            d3 = a0 ^ adj[q3]
                            for q4 in range(q3 + 1, 14):
                                d4 = a0 ^ adj[q4]
                                rm = ALL14 ^ ((1 << q0) | (1 << q1) | (1 << q2) | (1 << q3) | (1 << q4))
                                codes = []
                                x = rm
                                while x:
                                    b = x & -x
                                    x ^= b
                                    codes.append(
                                        (1 if (d1 & b) else 0)
                                        | (2 if (d2 & b) else 0)
                                        | (4 if (d3 & b) else 0)
                                        | (8 if (d4 & b) else 0)
                                    )
                                if Q_wins_eng3(codes):
                                    return
            sols += 1
            return
        best_p = -1
        best_cnt = 1000000
        x = rem_mask
        while x:
            b = x & -x
            p = b.bit_length() - 1
            x ^= b
            c = dom_list[p].bit_count()
            if c == 0:
                return
            if c < best_cnt:
                best_cnt = c
                best_p = p
        nxt_rem = rem_mask ^ (1 << best_p)
        dp = dom_list[best_p]
        cp = compat11[best_p]
        while dp:
            bit = dp & -dp
            idx = bit.bit_length() - 1
            dp ^= bit
            nodes += 1
            new_dom = dom_list[:]
            ok = True
            y = nxt_rem
            while y:
                yb = y & -y
                v = yb.bit_length() - 1
                y ^= yb
                nd = new_dom[v] & cp[idx][v]
                if nd == 0:
                    ok = False
                    break
                new_dom[v] = nd
            if ok:
                chosen11[best_p] = fails11[best_p][idx]
                bt(nxt_rem, new_dom)

    bt(ALL11, dom11)
    return nodes, leaves, sols


def make_blowup(blocks):
    n = sum(len(b) for b in blocks)
    L = [[0] * n for _ in range(n)]
    off = 0
    offs = []
    for b in blocks:
        k = len(b)
        for i in range(k):
            for j in range(k):
                L[off + i][off + j] = b[i][j]
        offs.append((off, k))
        off += k
    for bi in range(len(blocks)):
        o1, k1 = offs[bi]
        for bj in range(bi + 1, len(blocks)):
            o2, k2 = offs[bj]
            for i in range(k1):
                for j in range(k2):
                    L[o1 + i][o2 + j] = 1
    require_tournament(L)
    return L


def count_eng3_all_14(L):
    require_tournament(L)
    adj = [sum((1 << w) for w in range(14) if L[u][w]) for u in range(14)]
    wins = 0
    first_witness = None
    for q0 in range(10):
        a0 = adj[q0]
        for q1 in range(q0 + 1, 11):
            d1 = a0 ^ adj[q1]
            for q2 in range(q1 + 1, 12):
                d2 = a0 ^ adj[q2]
                for q3 in range(q2 + 1, 13):
                    d3 = a0 ^ adj[q3]
                    for q4 in range(q3 + 1, 14):
                        d4 = a0 ^ adj[q4]
                        rm = ALL14 ^ ((1 << q0) | (1 << q1) | (1 << q2) | (1 << q3) | (1 << q4))
                        R_list = []
                        codes = []
                        x = rm
                        while x:
                            b = x & -x
                            R_list.append(b.bit_length() - 1)
                            x ^= b
                            codes.append(
                                (1 if (d1 & b) else 0)
                                | (2 if (d2 & b) else 0)
                                | (4 if (d3 & b) else 0)
                                | (8 if (d4 & b) else 0)
                            )
                        # Count individual winning partitions (S1, S2; p) of Q={q0..q4}
                        Q_verts = (q1, q2, q3, q4, q0)
                        vecs = [0, 0, 0, 0, 0]
                        for idx, code in enumerate(codes):
                            for bit_i in range(4):
                                if (code >> bit_i) & 1:
                                    vecs[bit_i] |= 1 << idx
                        for a, b, c, d, p in PARTITIONS_15:
                            t1 = vecs[a] ^ vecs[b]
                            c1 = t1.bit_count()
                            if c1 not in (4, 5):
                                continue
                            t2 = vecs[c] ^ vecs[d]
                            c2 = t2.bit_count()
                            if c2 not in (4, 5):
                                continue
                            s1_5 = (ALL9 ^ t1) if c1 == 4 else t1
                            s2_5 = (ALL9 ^ t2) if c2 == 4 else t2
                            x1 = (vecs[p] ^ vecs[a]) & s1_5
                            if x1 == 0 or x1 == s1_5:
                                continue
                            x2 = (vecs[p] ^ vecs[c]) & s2_5
                            if x2 == 0 or x2 == s2_5:
                                continue
                            qq1 = x1 if x1.bit_count() <= 2 else (s1_5 ^ x1)
                            qq2 = x2 if x2.bit_count() <= 2 else (s2_5 ^ x2)
                            if qq1.bit_count() == 1 and qq2.bit_count() == 1 and qq1 == qq2:
                                continue
                            if s1_5 == s2_5 and qq1 == qq2:
                                continue
                            wins += 1
                            if first_witness is None:
                                first_witness = ((Q_verts[a], Q_verts[b]), (Q_verts[c], Q_verts[d]), Q_verts[p])
    return wins, first_witness


def verify_section_2():
    print("\n=== Section 2: Complete Zero-SAT Proof of Lemma 5.5 (All 2^91 14-Tournaments) ===", flush=True)

    # 2.0 Exhaustive k(Q) = 9 check (all C(16, 9) = 11,440 subsets of F_2^4)
    t0 = time.time()
    k9_fails = 0
    for sub in itertools.combinations(range(16), 9):
        if not Q_wins_eng3(sub):
            k9_fails += 1
    if k9_fails != 0:
        fail(f"Found {k9_fails} failing k=9 subsets in F_2^4")
    print(f"  [2.0 PASS] Exhaustive k(Q) = 9 check: 0 / 11,440 subsets of F_2^4 fail Engine 3 ({time.time() - t0:.2f}s).")

    # 2.1 Exact physical F-symmetry group G = F_2^3 rtimes S_4 (|G| = 192) orbit decomposition of ALL weak compositions!
    t0 = time.time()
    G = build_F_sym_group()
    orbits_by_k, burnside_orbits = enumerate_F_orbits_by_k(G)
    expected_counts = {8: 3, 7: 11, 6: 39, 5: 68}
    for k, exp in expected_counts.items():
        got = len(orbits_by_k[k])
        if got != exp:
            fail(f"Expected {exp} G-orbits for k={k}, got {got}")
    tot_comp_ge5 = sum(sum(d.values()) for d in orbits_by_k.values())
    print(
        f"  [2.1 PASS] Exact physical symmetry group G = F_2^3 rtimes S_4 (|G|=192, Engine-3 invariance + Burnside={burnside_orbits}): "
        f"k=8 (3), k=7 (11), k=6 (39), k=5 (68) = 121 orbits covering {tot_comp_ge5} compositions ({time.time() - t0:.2f}s).",
        flush=True,
    )

    # 2.2 - 2.5 Eliminate ALL 121 orbits across k_4^* in {8, 7, 6, 5}!
    for k in (8, 7, 6, 5):
        tk = time.time()
        k_nodes = 0
        k_leaves = 0
        orbits_sorted = sorted(orbits_by_k[k].keys(), key=lambda v: tuple(sorted(v, reverse=True)))
        for canon in orbits_sorted:
            atoms = []
            for code, cnt in enumerate(canon):
                atoms.extend([code] * cnt)
            nodes, leaves, sols = solve_lex_orbit(atoms, kmax=k)
            if sols != 0:
                fail(f"k={k} orbit {canon} had {sols} surviving solutions!")
            k_nodes += nodes
            k_leaves += leaves
        print(
            f"  [2.{10 - k} PASS] k_4^* = {k} ({len(orbits_sorted):2d} G-orbits): "
            f"nodes={k_nodes:7d}, leaves={k_leaves:4d}, FULL-14 sols=0 ({time.time() - tk:.2f}s).",
            flush=True,
        )

    # 2.6 Close k_4^* <= 4 (hence k_3^* <= 3):
    # By the N = 14 Unique-Exception Lemma (paper/paper_conjd.tex, Section 4.3), either L ~ T_5[C_3^4, T_2] OR L has a triple S0
    # with Phi_3 >= 9 and c_0 = 0, i.e. sorted atom sizes (4, 4, 3, 0) or (5, 3, 3, 0).
    t0 = time.time()
    C3 = [[0, 1, 0], [0, 0, 1], [1, 0, 0]]
    T2 = [[0, 1], [0, 0]]
    L_exc = make_blowup([C3, C3, C3, C3, T2])
    w_exc, wit_exc = count_eng3_all_14(L_exc)
    if w_exc == 0:
        fail("T_5[C_3^4, T_2] had 0 Engine-3 winners")
    # Explicitly verify wit_exc via direct det_H10 != 0!
    (u1, v1), (u2, v2), p = wit_exc
    R_exc = [x for x in range(14) if x not in (u1, v1, u2, v2, p)]
    ws9 = random.Random(1474).sample(range(1, GF_SIZE), 9)
    dh_exc = det_H10(
        [L_exc[x][v1] ^ L_exc[x][u1] for x in R_exc],
        [L_exc[x][v2] ^ L_exc[x][u2] for x in R_exc],
        [L_exc[x][u1] for x in R_exc],
        [L_exc[x][u2] for x in R_exc],
        [L_exc[x][p] for x in R_exc],
        ws9,
        0x11,
        0x1D,
        0x23,
    )
    if dh_exc == 0:
        fail("Explicit Engine-3 witness on T_5[C_3^4, T_2] had det_H10 == 0")

    n443, l443, s443 = solve_k4_le4_3atom((4, 4, 3))
    n533, l533, s533 = solve_k4_le4_3atom((5, 3, 3))
    if s443 != 0 or s533 != 0:
        fail(f"k_4^* <= 4 failed: s443={s443}, s533={s533}")
    print(
        f"  [2.6 PASS] k_4^* <= 4 (k_3^* <= 3): T_5[C_3^4, T_2] has {w_exc} Engine-3 winners "
        f"(witness {wit_exc}, det H_10={dh_exc:#06x}); (4,4,3,0) [nodes={n443}, leaves={l443}, sols=0] "
        f"and (5,3,3,0) [nodes={n533}, leaves={l533}, sols=0] ({time.time() - t0:.2f}s)."
    )


# =============================================================================
# Section 3: Direct 28x28 B * B^{-1} = I_{28} Certificates on Canonical 14-Tournaments
# =============================================================================

def verify_section_3():
    print("\n=== Section 3: Direct 28x28 Non-Degeneracy Certificates (B * B^{-1} = I_{28}) ===", flush=True)
    ws = random.Random(1474).sample(range(1, GF_SIZE), 14)
    C3 = [[0, 1, 0], [0, 0, 1], [1, 0, 0]]
    T2 = [[0, 1], [0, 0]]
    T1 = [[0]]
    T14 = [[1 if i < j else 0 for j in range(14)] for i in range(14)]
    cases = [
        ("T_14 (transitive)", T14),
        ("T_5[C_3^4, T_2]", make_blowup([C3, C3, C3, C3, T2])),
        ("T_6[C_3, T_2, C_3, T_2, C_3, T_1]", make_blowup([C3, T2, C3, T2, C3, T1])),
        ("Random 14 (seed=42)", make_random_tournament(14, random.Random(42))),
    ]
    for name, L in cases:
        B = build_B_form(L, ws, 6, 3, power=3)
        d = gf_det(B)
        if d == 0:
            fail(f"det B^(3)_{{14, L}}|_{{P_{{6,3}}}} == 0 on {name}")
        gf_invert_and_check(B)
        w_cnt, _ = count_eng3_all_14(L)
        print(f"  [3 PASS] {name:34s}: det={d:#06x}, B*B^-1=I_28 verified, Engine-3 wins={w_cnt}")


def main():
    t_start = time.time()
    print("=== Section 0: GF(2^16) Primitivity & Precision-Tracked Laurent Regression Tests ===")
    verify_gf_primitive()
    run_laurent_regression_tests()
    print("  [0 PASS] GF_POLY=0x1100B primitivity verified; all 6 precision-tracking & ZERO_O regression tests passed.")
    verify_section_1()
    verify_section_2()
    verify_section_3()
    print(f"\nALL SECTIONS PASSED (0 errors, 0 SAT) in {time.time() - t_start:.2f}s!")


if __name__ == "__main__":
    main()
