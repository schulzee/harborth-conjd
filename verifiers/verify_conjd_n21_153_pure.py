#!/usr/bin/env python3
"""
Standalone Pure-Stdlib Verifier for Conjecture D at N = 21, (15, 3)
(CLOSES ALL e_2 = 3 AND ALL e_2 = 4 LOCAL-DETECTOR BOXES FOR EVERY N <= 21 WITH ZERO GAPS,
 AND NEWLY CLOSES l in {13, 14, 15} AT N = 21; Zero SAT, Dual-Engine Bordered Architecture:
   * Engine A: 46x46 single-bordered N^{(1)}_{21,L} on P_{14,2} + K e_1, exact eps^{-42}
     3-Coalesce + telescoping two-scale t^{-28} 1-Peel N = 21 -> 16 onto Theorem 1.1
     N = 16, (11, 2), zero-slack Edmonds M_{aff(F_2^4)}^{v 2} v M_{aff(F_2^3)} v M_{T_1}
     criterion across all 30 = 5 x 6 S_5-roles;
   * Engine B: 48x48 triple-bordered N^{(g_1,g_2,g_3)}_{21,L} on P_{14,2} + K^3 with
     g_k(X, Y) = prod_{l != k}(X + w_{a_l}) Y^3, exact eps^{-42} 3-Coalesce + zero-peel
     t^{+42} N = 21 -> 17 onto Theorem 1.1 N = 17, (12, 2), pure G_{192}-invariant
     Edmonds M_{aff(F_2^3)}^{v 4} criterion (566/862 capped orbits);
   * Zero-vertex-deletion case split against Prop. 5.13 N = 21, (14, 4):
       - Case 1 (H_{12}^{(17)}-free): operationally standalone reconstruction of all
         4,857 Case-1 search records (786 Case-1a + 4,071 Case-1b);
       - Case 2 (NOT H_{12}^{(17)}-free, dual-engine-free): exhaustive search over all
         200 ranked G_{192}-orbits of 17 (crit_543_17 minus crit_444_17) -> 2,411 Case-2
         search records;
       - Overinclusive cover total: 7,268/7,268 search records, EVERY SINGLE ONE directly
         certified via explicit 46x46 GF(32) N^{(1)} * (N^{(1)})^{-1} = I_{46} inversion).

Self-contained verification script (pure Python stdlib, literal zero floats,
zero division operators, zero assert statements, zero SAT solvers).
Must pass bare:  python3 -B -O -W error verifiers/verify_conjd_n21_153_pure.py
"""

import itertools
import multiprocessing
import os
import random
import sys
import time

def fail(msg):
    raise RuntimeError(msg)


def fmt_elapsed_ns(ns):
    cs, _ = divmod(ns, 10000000)
    secs, rem = divmod(cs, 100)
    return f"{secs}.{rem:02d}s"


def sample_range_int(rng, lo, hi, k):
    """Pure-integer uniform distinct range sampler (zero floats)."""
    n = hi - lo
    if k < 0 or k > n:
        fail(f"Invalid sample_range_int({lo}, {hi}, {k})")
    if n <= 3 * k:
        pool = list(range(lo, hi))
        out = []
        for i in range(k):
            j = rng.randrange(i, n)
            pool[i], pool[j] = pool[j], pool[i]
            out.append(pool[i])
        return out
    seen = set()
    out = []
    while len(out) < k:
        v = lo + rng.randrange(n)
        if v not in seen:
            seen.add(v)
            out.append(v)
    return out


# =============================================================================
# Section 0: Exact GF(2^16), GF(32), and Exactness-Tagged Laurent Arithmetic
# =============================================================================
GF16_POLY = 0x1100B
GF16_EXP = [0] * 131072
GF16_LOG = [0] * 65536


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
        fail("GF16_POLY did not return to 1 at 2^16 - 1")


_init_gf16()


def gf16_mul_raw(a, b):
    res = 0
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        if a & 0x10000:
            a ^= GF16_POLY
        b >>= 1
    return res


def gf16_mul(a, b):
    if a == 0 or b == 0:
        return 0
    return GF16_EXP[GF16_LOG[a] + GF16_LOG[b]]


def gf16_inv(a):
    if a == 0:
        fail("GF(2^16) division by zero")
    return GF16_EXP[65535 - GF16_LOG[a]]


def gf16_pow(a, e):
    if a == 0:
        if e <= 0:
            fail(f"GF(2^16) invalid power 0**{e}")
        return 0
    if e == 0:
        return 1
    return GF16_EXP[(GF16_LOG[a] * (e % 65535)) % 65535]


def gf16_det(mat):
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
        det = gf16_mul(det, pv)
        inv_pv = gf16_inv(pv)
        row_c = A[col]
        for r in range(col + 1, n):
            v = A[r][col]
            if v:
                f = gf16_mul(v, inv_pv)
                row_r = A[r]
                for j in range(col + 1, n):
                    if row_c[j]:
                        row_r[j] ^= gf16_mul(f, row_c[j])
    return det


def lagrange_weights_gf16(ws):
    n = len(ws)
    out = []
    for i in range(n):
        wi = ws[i]
        p = 1
        for j in range(n):
            if i != j:
                p = gf16_mul(p, wi ^ ws[j])
        out.append(gf16_inv(p))
    return out


GF32_POLY = 0x25
GF32_EXP = [0] * 64
GF32_LOG = [0] * 32
MUL32 = [[0] * 32 for _ in range(32)]


def _init_gf32():
    x = 1
    for i in range(31):
        GF32_EXP[i] = x
        GF32_EXP[i + 31] = x
        GF32_LOG[x] = i
        x <<= 1
        if x & 32:
            x ^= GF32_POLY
    if x != 1:
        fail("GF32_POLY did not return to 1 at 31")
    for a in range(32):
        for b in range(32):
            MUL32[a][b] = 0 if (a == 0 or b == 0) else GF32_EXP[GF32_LOG[a] + GF32_LOG[b]]


_init_gf32()


def gf32_mul_raw(a, b):
    res = 0
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        if a & 32:
            a ^= GF32_POLY
        b >>= 1
    return res


def gf32_inv(a):
    if a == 0:
        fail("GF(32) division by zero")
    return GF32_EXP[31 - GF32_LOG[a]]


def gf32_pow(a, e):
    if a == 0:
        if e <= 0:
            fail(f"GF(32) invalid power 0**{e}")
        return 0
    if e == 0:
        return 1
    return GF32_EXP[(GF32_LOG[a] * (e % 31)) % 31]


# --- Exactness-tagged Laurent series over GF(2^16) ---
# Representation:
#   None           -> exact 0
#   ("ZERO_O", p)  -> truncated zero O(t^p)
#   (v, cs, end)   -> sum_{i=0}^{len(cs)-1} cs[i] t^{v+i} + O(t^end)  (end=None means exact polynomial)
def l_const(c, v=0):
    if c == 0:
        return None
    return (v, [c], None)


def l_zero_o(p):
    return ("ZERO_O", p)


def _l_norm(v, cs, end):
    i = 0
    n = len(cs)
    while i < n and cs[i] == 0:
        i += 1
    if i == n:
        return None if end is None else ("ZERO_O", end)
    if i > 0:
        v += i
        cs = cs[i:]
    if end is not None:
        if v >= end:
            return ("ZERO_O", end)
        if v + len(cs) > end:
            cs = cs[: end - v]
    while cs and cs[-1] == 0:
        cs.pop()
    if not cs:
        return None if end is None else ("ZERO_O", end)
    return (v, cs, end)


def _l_trunc(x, end):
    if end is None or x is None:
        return x
    if x[0] == "ZERO_O":
        return ("ZERO_O", x[1] if x[1] <= end else end)
    v, cs, xe = x
    ne = end if xe is None else (xe if xe < end else end)
    if v >= ne:
        return ("ZERO_O", ne)
    if v + len(cs) > ne:
        return _l_norm(v, cs[: ne - v], ne)
    return (v, cs, ne)


def l_add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    if a[0] == "ZERO_O":
        if b[0] == "ZERO_O":
            return ("ZERO_O", a[1] if a[1] < b[1] else b[1])
        return _l_trunc(b, a[1])
    if b[0] == "ZERO_O":
        return _l_trunc(a, b[1])
    v1, c1, e1 = a
    v2, c2, e2 = b
    if e1 is None:
        end = e2
    elif e2 is None:
        end = e1
    else:
        end = e1 if e1 < e2 else e2
    v = v1 if v1 < v2 else v2
    hi1 = v1 + len(c1)
    hi2 = v2 + len(c2)
    hi = hi1 if hi1 > hi2 else hi2
    if end is not None and hi > end:
        hi = end
    if v >= hi:
        return ("ZERO_O", end) if end is not None else None
    out = [0] * (hi - v)
    off1 = v1 - v
    lim1 = len(c1)
    if off1 + lim1 > len(out):
        lim1 = len(out) - off1
    for i in range(lim1):
        out[off1 + i] ^= c1[i]
    off2 = v2 - v
    lim2 = len(c2)
    if off2 + lim2 > len(out):
        lim2 = len(out) - off2
    for i in range(lim2):
        out[off2 + i] ^= c2[i]
    return _l_norm(v, out, end)


def l_mul(a, b, rel_prec=None):
    if a is None or b is None:
        return None
    if a[0] == "ZERO_O":
        if b[0] == "ZERO_O":
            return ("ZERO_O", a[1] + b[1])
        return ("ZERO_O", a[1] + b[0])
    if b[0] == "ZERO_O":
        return ("ZERO_O", a[0] + b[1])
    v1, c1, e1 = a
    v2, c2, e2 = b
    v = v1 + v2
    end = None
    if e1 is not None:
        end = e1 + v2
    if e2 is not None:
        cand = e2 + v1
        if end is None or cand < end:
            end = cand
    if rel_prec is not None:
        cand = v + rel_prec
        if end is None or cand < end:
            end = cand
    n1 = len(c1)
    n2 = len(c2)
    out_len = n1 + n2 - 1
    if end is not None:
        cap = end - v
        if cap <= 0:
            return ("ZERO_O", end)
        if out_len > cap:
            out_len = cap
    out = [0] * out_len
    for i in range(n1):
        ci = c1[i]
        if not ci:
            continue
        lim = n2
        if i + lim > out_len:
            lim = out_len - i
        for j in range(lim):
            cj = c2[j]
            if cj:
                out[i + j] ^= gf16_mul(ci, cj)
    return _l_norm(v, out, end)


def l_inv(a, rel_prec=16):
    if a is None:
        fail("Laurent inversion of exact zero")
    if a[0] == "ZERO_O":
        fail(f"Laurent inversion of truncated zero O(t^{a[1]})")
    v, cs, end = a
    p = rel_prec
    if end is not None:
        avail = end - v
        if avail < p:
            p = avail
    if p <= 0:
        fail("Laurent inversion with non-positive available precision")
    inv0 = gf16_inv(cs[0])
    res = [inv0]
    lc = len(cs)
    for k in range(1, p):
        s = 0
        lim = k + 1 if k + 1 < lc else lc
        for j in range(1, lim):
            cj = cs[j]
            rk = res[k - j]
            if cj and rk:
                s ^= gf16_mul(cj, rk)
        res.append(gf16_mul(s, inv0))
    return _l_norm(-v, res, -v + p)


def l_det(mat, rel_prec=16):
    n = len(mat)
    A = [row[:] for row in mat]
    det = l_const(1, 0)
    for col in range(n):
        piv = -1
        best_v = None
        for r in range(col, n):
            e = A[r][col]
            if e is not None and e[0] != "ZERO_O":
                if best_v is None or e[0] < best_v:
                    best_v = e[0]
                    piv = r
        if piv == -1:
            for r in range(col, n):
                e = A[r][col]
                if e is not None and e[0] == "ZERO_O":
                    fail(f"Ambiguous all-zero column {col} with truncated zero O(t^{e[1]})")
            return None
        for r in range(col, n):
            e = A[r][col]
            if e is not None and e[0] == "ZERO_O" and e[1] <= best_v:
                fail(f"Ambiguous pivot at col {col}: truncated zero O(t^{e[1]}) <= best_v {best_v}")
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        det = l_mul(det, pv, rel_prec=rel_prec)
        inv_pv = l_inv(pv, rel_prec=rel_prec)
        row_c = A[col]
        for r in range(col + 1, n):
            e = A[r][col]
            if e is None:
                continue
            if e[0] == "ZERO_O":
                # Conservative: keep truncated zero contribution across row!
                f = l_mul(e, inv_pv, rel_prec=rel_prec)
            else:
                f = l_mul(e, inv_pv, rel_prec=rel_prec)
            row_r = A[r]
            for j in range(col + 1, n):
                rcj = row_c[j]
                if rcj is not None:
                    row_r[j] = l_add(row_r[j], l_mul(f, rcj, rel_prec=rel_prec))
    return det


def run_section_0():
    print("=== Section 0: Exact Finite-Field & Laurent Arithmetic Sanity ===")
    # GF(2^16) primitivity: 65535 = 3 * 5 * 17 * 257; check proper maximal divisors 21845, 13107, 3855, 255
    if gf16_pow(2, 65535) != 1:
        fail("GF16 generator order check failed")
    for d in (21845, 13107, 3855, 255):
        if gf16_pow(2, d) == 1:
            fail(f"GF16 generator has proper divisor order {d}")
    rng = random.Random(2014300)
    for _ in range(500):
        a = rng.randrange(65536)
        b = rng.randrange(65536)
        if gf16_mul(a, b) != gf16_mul_raw(a, b):
            fail(f"GF16 mul mismatch on ({a}, {b})")
    for bad_e in (0, -1, -7):
        threw = False
        try:
            gf16_pow(0, bad_e)
        except RuntimeError:
            threw = True
        if not threw:
            fail(f"gf16_pow(0, {bad_e}) did not raise")

    # GF(32) primitivity & exhaustive 1,024-pair MUL32 verification
    if gf32_pow(2, 31) != 1:
        fail("GF32 generator order check failed")
    for a in range(32):
        for b in range(32):
            if MUL32[a][b] != gf32_mul_raw(a, b):
                fail(f"GF32 MUL32 mismatch on ({a}, {b})")
    for bad_e in (0, -1, -5):
        threw = False
        try:
            gf32_pow(0, bad_e)
        except RuntimeError:
            threw = True
        if not threw:
            fail(f"gf32_pow(0, {bad_e}) did not raise")

    # Large-P regression (10^9, 10^12) confirming end=None exact polynomial tracking
    for big_p in (10**9, 10**12):
        a = l_const(3, big_p)
        b = l_const(5, -big_p)
        prod = l_mul(a, b)
        if prod != (0, [gf16_mul(3, 5)], None):
            fail(f"Large-P Laurent regression failed at {big_p}: {prod}")

    # Truncated-zero & ambiguous-pivot rejections
    if l_mul(l_zero_o(7), l_const(3, 2)) != ("ZERO_O", 9):
        fail("ZERO_O mul failed")
    threw = False
    try:
        l_inv(l_zero_o(5))
    except RuntimeError:
        threw = True
    if not threw:
        fail("l_inv(ZERO_O) did not fail")
    threw = False
    try:
        l_det([[l_zero_o(2), l_const(1, 0)], [l_const(1, 2), l_const(1, 0)]])
    except RuntimeError:
        threw = True
    if not threw:
        fail("l_det ambiguous pivot did not fail")
    print("  0.0 PASS: GF(2^16) & GF(32) primitivity, 1,024-pair MUL32, 0**k rejection, & exactness-tagged Laurent checks PASS!", flush=True)


# =============================================================================
# Shared Cubic Bulk Helper & Inherited Lower-N Edmonds Criteria
# =============================================================================
def build_B3_gf16(n, d1, d2, L, ws):
    lam = lagrange_weights_gf16(ws)
    deg_max = d1 + d2 + 2
    pw = [[1] * deg_max for _ in range(n)]
    for p in range(n):
        wp = ws[p]
        for k in range(1, deg_max):
            pw[p][k] = gf16_mul(pw[p][k - 1], wp)
    T = [[0] * deg_max for _ in range(n)]
    for p in range(n):
        for q in range(n):
            if L[p][q]:
                d = ws[p] ^ ws[q]
                wt = gf16_mul(gf16_mul(lam[p], lam[q]), gf16_pow(d, 3))
                for k in range(deg_max):
                    T[p][k] ^= gf16_mul(wt, pw[q][k])
    G = [[0] * deg_max for _ in range(deg_max)]
    for a in range(deg_max):
        for b in range(deg_max):
            s = 0
            for p in range(n):
                s ^= gf16_mul(pw[p][a], T[p][b])
            G[a][b] = s
    pairs = [(i, j) for i in range(d1 + 1) for j in range(d2 + 1)]
    return [[G[i1 + j2][i2 + j1] for i2, j2 in pairs] for i1, j1 in pairs]


def is_aff_base_4(quad):
    a, b, c, d = quad
    return len({a, b, c, d}) == 4 and (a ^ b ^ c ^ d) != 0


AFF_QUADS_F2_3 = tuple(q for q in itertools.combinations(range(8), 4) if is_aff_base_4(q))
if len(AFF_QUADS_F2_3) != 56:
    fail("Expected 56 affine bases in F_2^3")


def crit_443_16(c0, c1, c2, c3, c4, c5, c6, c7):
    """Exact G_{192}-invariant N=20,(13,4) criterion: at least one of the 4 choices of p in Q
    (vertical directions d in {4, 1, 2, 7}) satisfies the fixed-p M_{aff(F_2^3)}^{v 3} v M_{aff(F_2^2)} condition."""
    if c0 > 5 or c1 > 5 or c2 > 5 or c3 > 5 or c4 > 5 or c5 > 5 or c6 > 5 or c7 > 5:
        return False
    m1 = c0
    m2 = 0
    for v in (c1, c2, c3, c4, c5, c6, c7):
        if v > m1:
            m2 = m1
            m1 = v
        elif v > m2:
            m2 = v
    if m1 + m2 > 9:
        return False
    w1 = c1 + c3 + c5 + c7
    if w1 < 3 or w1 > 13:
        return False
    w2 = c2 + c3 + c6 + c7
    if w2 < 3 or w2 > 13:
        return False
    w3 = c1 + c2 + c5 + c6
    if w3 < 3 or w3 > 13:
        return False
    w4 = c4 + c5 + c6 + c7
    if w4 < 3 or w4 > 13:
        return False
    w5 = c1 + c3 + c4 + c6
    if w5 < 3 or w5 > 13:
        return False
    w6 = c2 + c3 + c4 + c5
    if w6 < 3 or w6 > 13:
        return False
    w7 = c1 + c2 + c4 + c7
    if w7 < 3 or w7 > 13:
        return False
    if (
        4 <= w1 <= 12 and 4 <= w2 <= 12 and 4 <= w3 <= 12
        and c0 + c4 <= 8 and c1 + c5 <= 8 and c2 + c6 <= 8 and c3 + c7 <= 8
    ):
        return True
    if (
        4 <= w2 <= 12 and 4 <= w4 <= 12 and 4 <= w6 <= 12
        and c0 + c1 <= 8 and c2 + c3 <= 8 and c4 + c5 <= 8 and c6 + c7 <= 8
    ):
        return True
    if (
        4 <= w1 <= 12 and 4 <= w4 <= 12 and 4 <= w5 <= 12
        and c0 + c2 <= 8 and c1 + c3 <= 8 and c4 + c6 <= 8 and c5 + c7 <= 8
    ):
        return True
    if (
        4 <= w3 <= 12 and 4 <= w5 <= 12 and 4 <= w6 <= 12
        and c0 + c7 <= 8 and c1 + c6 <= 8 and c2 + c5 <= 8 and c3 + c4 <= 8
    ):
        return True
    return False


def _par3(x):
    return ((x >> 0) ^ (x >> 1) ^ (x >> 2)) & 1


CASES_543 = []
for _d in (4, 1, 2, 7):
    _v_planes = [_a for _a in range(1, 8) if _par3(_a & _d) == 0]
    _v_pairs = tuple((_x, _x ^ _d) for _x in range(8) if _x < (_x ^ _d))
    for _a in _v_planes:
        _other = tuple(_ap for _ap in _v_planes if _ap != _a)
        _kdirs = [_u for _u in range(1, 8) if _u != _d and _par3(_a & _u) == 0]
        _p9 = tuple((_x, _x ^ _u) for _u in _kdirs for _x in range(8) if _x < (_x ^ _u))
        CASES_543.append((_d, _a, _other, _v_pairs, _p9))
CASES_543 = tuple(CASES_543)


def crit_543_17(c0, c1, c2, c3, c4, c5, c6, c7):
    """Exact G_{192}-invariant 12-case N=21,(14,4) criterion: some ordering of Q = {r, p, a_1, a_2}
    satisfies the zero-slack M_{aff(F_2^3)}^{v 3} v M_{aff(F_2^2)} v M_{T_1} condition."""
    if c0 > 5 or c1 > 5 or c2 > 5 or c3 > 5 or c4 > 5 or c5 > 5 or c6 > 5 or c7 > 5:
        return False
    w1 = c1 + c3 + c5 + c7
    if w1 < 3 or w1 > 14:
        return False
    w2 = c2 + c3 + c6 + c7
    if w2 < 3 or w2 > 14:
        return False
    w3 = c1 + c2 + c5 + c6
    if w3 < 3 or w3 > 14:
        return False
    w4 = c4 + c5 + c6 + c7
    if w4 < 3 or w4 > 14:
        return False
    w5 = c1 + c3 + c4 + c6
    if w5 < 3 or w5 > 14:
        return False
    w6 = c2 + c3 + c4 + c5
    if w6 < 3 or w6 > 14:
        return False
    w7 = c1 + c2 + c4 + c7
    if w7 < 3 or w7 > 14:
        return False
    c = (c0, c1, c2, c3, c4, c5, c6, c7)
    w = (0, w1, w2, w3, w4, w5, w6, w7)
    for _d, a, (op1, op2), v_pairs, p9 in CASES_543:
        wa = w[a]
        if wa < 5 or wa > 12:
            continue
        if w[op1] < 4 or w[op1] > 13 or w[op2] < 4 or w[op2] > 13:
            continue
        ok = True
        for i, j in v_pairs:
            if c[i] + c[j] > 8:
                ok = False
                break
        if not ok:
            continue
        for i, j in p9:
            if c[i] + c[j] > 9:
                ok = False
                break
        if ok:
            return True
    return False


def require_tournament_rows(rows, n):
    if len(rows) != n:
        fail(f"Expected {n} rows, got {len(rows)}")
    full = (1 << n) - 1
    for i in range(n):
        ri = rows[i]
        if ri < 0 or ri > full:
            fail(f"Row {i} out of range for n={n}")
        if (ri >> i) & 1:
            fail(f"Self-loop at vertex {i}")
        for j in range(i + 1, n):
            if ((ri >> j) & 1) == ((rows[j] >> i) & 1):
                fail(f"Non-tournament pair ({i}, {j}) for n={n}")


def make_blowup(blocks):
    n = sum(len(b) for b in blocks)
    rows = [0] * n
    off = 0
    for b in blocks:
        m = len(b)
        after_mask = ((1 << n) - 1) ^ ((1 << (off + m)) - 1)
        for i in range(m):
            rows[off + i] = (b[i] << off) | after_mask
        off += m
    require_tournament_rows(rows, n)
    return rows


# Build G_{192} = F_2^3 rtimes S_4 acting on 0..7
G192 = []
for _perm in itertools.permutations(range(4)):
    for _mask in range(8):
        _pm = [0] * 8
        for _x in range(8):
            _bits = [0, _x & 1, (_x >> 1) & 1, (_x >> 2) & 1]
            _nb = [_bits[_perm[_j]] for _j in range(4)]
            if _nb[0]:
                _nb = [1 - _b for _b in _nb]
            _pm[_x] = (_nb[1] | (_nb[2] << 1) | (_nb[3] << 2)) ^ _mask
        G192.append(tuple(_pm))
if len(set(G192)) != 192:
    fail("G192 group construction error")


def canon_192_max(c):
    return max(tuple(c[g[x]] for x in range(8)) for g in G192)


def canon_192_min(c):
    return min(tuple(c[g[x]] for x in range(8)) for g in G192)


def gen_comps(total, k):
    if k == 1:
        yield (total,)
        return
    for v in range(total + 1):
        for rest in gen_comps(total - v, k - 1):
            yield (v,) + rest


# Exact H_9^(14) and H_10^(15) Edmonds criteria (from Prop. 4.7 N=18,(12,3) & Prop. 4.8 N=19,(13,3))
def h9_14_edmonds(c0, c1, c2, c3, c4, c5, c6, c7):
    if c0 > 5 or c1 > 5 or c2 > 5 or c3 > 5 or c4 > 5 or c5 > 5 or c6 > 5 or c7 > 5:
        return False
    m1 = 0
    m2 = 0
    for v in (c0, c1, c2, c3, c4, c5, c6, c7):
        if v >= m1:
            m2 = m1
            m1 = v
        elif v > m2:
            m2 = v
    if m1 + m2 > 8:
        return False
    for h in (
        c0 + c2 + c4 + c6,
        c0 + c1 + c4 + c5,
        c0 + c1 + c2 + c3,
        c0 + c3 + c4 + c7,
        c0 + c2 + c5 + c7,
        c0 + c1 + c6 + c7,
        c0 + c3 + c5 + c6,
    ):
        if h < 3 or h > 11:
            return False
    return True


def h10_15_edmonds(c0, c1, c2, c3, c4, c5, c6, c7):
    if c0 > 5 or c1 > 5 or c2 > 5 or c3 > 5 or c4 > 5 or c5 > 5 or c6 > 5 or c7 > 5:
        return False
    m1 = 0
    m2 = 0
    for v in (c0, c1, c2, c3, c4, c5, c6, c7):
        if v >= m1:
            m2 = m1
            m1 = v
        elif v > m2:
            m2 = v
    if m1 + m2 > 9:
        return False
    for h in (
        c0 + c2 + c4 + c6,
        c0 + c1 + c4 + c5,
        c0 + c1 + c2 + c3,
        c0 + c3 + c4 + c7,
        c0 + c2 + c5 + c7,
        c0 + c1 + c6 + c7,
        c0 + c3 + c5 + c6,
    ):
        if h < 3 or h > 12:
            return False
    return True


def is_H9_free_18(rows18):
    FULL18 = (1 << 18) - 1
    for a in range(15):
        ra = rows18[a]
        for b in range(a + 1, 16):
            dab = ra ^ rows18[b]
            for c in range(b + 1, 17):
                dac = ra ^ rows18[c]
                for d in range(c + 1, 18):
                    dad = ra ^ rows18[d]
                    m14 = FULL18 ^ ((1 << a) | (1 << b) | (1 << c) | (1 << d))
                    b0 = m14 & ~dab
                    b1 = m14 & dab
                    b00 = b0 & ~dac
                    b01 = b1 & ~dac
                    b10 = b0 & dac
                    b11 = b1 & dac
                    if h9_14_edmonds(
                        (b00 & ~dad).bit_count(), (b01 & ~dad).bit_count(),
                        (b10 & ~dad).bit_count(), (b11 & ~dad).bit_count(),
                        (b00 & dad).bit_count(), (b01 & dad).bit_count(),
                        (b10 & dad).bit_count(), (b11 & dad).bit_count(),
                    ):
                        return False
    return True


def is_H10_free_19(rows19):
    FULL19 = (1 << 19) - 1
    for a in range(16):
        ra = rows19[a]
        for b in range(a + 1, 17):
            dab = ra ^ rows19[b]
            for c in range(b + 1, 18):
                dac = ra ^ rows19[c]
                for d in range(c + 1, 19):
                    dad = ra ^ rows19[d]
                    m15 = FULL19 ^ ((1 << a) | (1 << b) | (1 << c) | (1 << d))
                    b0 = m15 & ~dab
                    b1 = m15 & dab
                    b00 = b0 & ~dac
                    b01 = b1 & ~dac
                    b10 = b0 & dac
                    b11 = b1 & dac
                    if h10_15_edmonds(
                        (b00 & ~dad).bit_count(), (b01 & ~dad).bit_count(),
                        (b10 & ~dad).bit_count(), (b11 & ~dad).bit_count(),
                        (b00 & dad).bit_count(), (b01 & dad).bit_count(),
                        (b10 & dad).bit_count(), (b11 & dad).bit_count(),
                    ):
                        return False
    return True


ALL20 = (1 << 20) - 1


# =============================================================================
Q32_ADJ = []
for _t in range(32):
    _adj = [[0] * 4 for _ in range(4)]
    _adj[0][1] = 1
    _adj[1][0] = 0
    _pairs5 = ((0, 2), (0, 3), (1, 2), (1, 3), (2, 3))
    for _bi, (_i, _j) in enumerate(_pairs5):
        _b = (_t >> _bi) & 1
        _adj[_i][_j] = _b
        _adj[_j][_i] = 1 - _b
    Q32_ADJ.append(_adj)

SWAP1_TMASKS = {}
for _qd in range(4):
    _qa, _qb, _qc = [i for i in range(4) if i != _qd]
    for _lp in (0, 1):
        _tm = [0] * 8
        for _t, _adj in enumerate(Q32_ADJ):
            _c = (
                (_adj[_qd][_qa] ^ _adj[_qd][_qb])
                | ((_adj[_qd][_qa] ^ _adj[_qd][_qc]) << 1)
                | ((_adj[_qd][_qa] ^ _lp) << 2)
            )
            _tm[_c] |= 1 << _t
        SWAP1_TMASKS[(_qd, _lp)] = tuple(_tm)

SWAP2_PAIRS = []
for _qa in range(4):
    for _qb in range(_qa + 1, 4):
        _qc, _qd = [i for i in range(4) if i != _qa and i != _qb]
        _tab = []
        for _m4 in range(16):
            _lcu = (_m4 >> 0) & 1
            _lcv = (_m4 >> 1) & 1
            _ldu = (_m4 >> 2) & 1
            _ldv = (_m4 >> 3) & 1
            _by_pair = {}
            for _t, _adj in enumerate(Q32_ADJ):
                _cc = (
                    (_adj[_qc][_qa] ^ _adj[_qc][_qb])
                    | ((_adj[_qc][_qa] ^ _lcu) << 1)
                    | ((_adj[_qc][_qa] ^ _lcv) << 2)
                )
                _cd = (
                    (_adj[_qd][_qa] ^ _adj[_qd][_qb])
                    | ((_adj[_qd][_qa] ^ _ldu) << 1)
                    | ((_adj[_qd][_qa] ^ _ldv) << 2)
                )
                _by_pair[(_cc, _cd)] = _by_pair.get((_cc, _cd), 0) | (1 << _t)
            _tab.append(tuple(_by_pair.items()))
        SWAP2_PAIRS.append((_qa, _qb, _qc, _qd, tuple(_tab)))

SWAP3_QA = []
for _qa in range(4):
    _qb, _qc, _qd = [i for i in range(4) if i != _qa]
    _by_bits = {}
    for _t, _adj in enumerate(Q32_ADJ):
        _key = (_adj[_qb][_qa], _adj[_qc][_qa], _adj[_qd][_qa])
        _by_bits[_key] = _by_bits.get(_key, 0) | (1 << _t)
    _b8 = tuple((k[0], k[1], k[2], km) for k, km in _by_bits.items())
    SWAP3_QA.append((_qa, _qb, _qc, _qd, _b8))


# =============================================================================
# Inherited Classification Helpers: Q-Stabilizer Normalization & Lower-N Iso
# =============================================================================

def q_canon_set(c16):
    """Return canonical internal Q-tournament representatives (with 0 -> 1) modulo
    Stab_{G_{192}}(c16) x Z_2 (arc reversal + post-reversal switch of U).
    """
    pairs6 = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))
    stab_actions = []
    for perm in itertools.permutations(range(4)):
        for swQ in range(8):
            s_bits = (0, swQ & 1, (swQ >> 1) & 1, (swQ >> 2) & 1)
            nc = [0] * 8
            for x in range(8):
                cx = c16[x]
                if cx == 0:
                    continue
                Lqx = (1, 1 ^ (x & 1), 1 ^ ((x >> 1) & 1), 1 ^ ((x >> 2) & 1))
                b0 = Lqx[perm[0]] ^ s_bits[0]
                nx = (
                    (b0 ^ Lqx[perm[1]] ^ s_bits[1])
                    | ((b0 ^ Lqx[perm[2]] ^ s_bits[2]) << 1)
                    | ((b0 ^ Lqx[perm[3]] ^ s_bits[3]) << 2)
                )
                nc[nx] += cx
            if tuple(nc) == c16:
                stab_actions.append((perm, s_bits))
    seen = set()
    reps = []
    for qbits in range(64):
        if qbits in seen:
            continue
        orb = set()
        qmat = [[0] * 4 for _ in range(4)]
        for b, (i, j) in enumerate(pairs6):
            v = (qbits >> b) & 1
            qmat[i][j] = v
            qmat[j][i] = 1 - v
        for perm, s_bits in stab_actions:
            for rev in (0, 1):
                nb = 0
                for b, (i, j) in enumerate(pairs6):
                    val = qmat[perm[i]][perm[j]] ^ s_bits[i] ^ s_bits[j] ^ rev
                    if val:
                        nb |= 1 << b
                orb.add(nb)
        seen.update(orb)
        rep = min(b for b in orb if b & 1)
        rmat = [[0] * 4 for _ in range(4)]
        for b, (i, j) in enumerate(pairs6):
            v = (rep >> b) & 1
            rmat[i][j] = v
            rmat[j][i] = 1 - v
        reps.append((rep, rmat))
    return reps


def switch_rows_n(rows, sw, n):
    full = (1 << n) - 1
    out = []
    for i in range(n):
        if (sw >> i) & 1:
            out.append((rows[i] ^ sw ^ full) & ~(1 << i))
        else:
            out.append((rows[i] ^ sw) & ~(1 << i))
    return out


def rooted_17(rows18, r):
    sw = 0
    for v in range(18):
        if v != r and not ((rows18[r] >> v) & 1):
            sw |= 1 << v
    verts = [v for v in range(18) if v != r]
    r17 = [0] * 17
    for i, u in enumerate(verts):
        su = (sw >> u) & 1
        ru = rows18[u]
        m = 0
        for j, v in enumerate(verts):
            if i != j and (((ru >> v) & 1) ^ su ^ ((sw >> v) & 1)):
                m |= 1 << j
        r17[i] = m
    return r17, sw, verts


def find_t17_iso(A, B):
    scA = [r.bit_count() for r in A]
    scB = [r.bit_count() for r in B]
    if sorted(scA) != sorted(scB):
        return None
    colA = scA[:]
    colB = scB[:]
    for _ in range(3):
        nA = [(colA[u], tuple(sorted(colA[v] for v in range(17) if (A[u] >> v) & 1))) for u in range(17)]
        nB = [(colB[u], tuple(sorted(colB[v] for v in range(17) if (B[u] >> v) & 1))) for u in range(17)]
        if sorted(nA) != sorted(nB):
            return None
        uniq = {k: i for i, k in enumerate(sorted(set(nA)))}
        colA = [uniq[x] for x in nA]
        colB = [uniq[x] for x in nB]
    cands = [[j for j in range(17) if colB[j] == colA[i]] for i in range(17)]
    order = sorted(range(17), key=lambda i: len(cands[i]))
    perm = [-1] * 17
    used = 0

    def dfs(idx):
        nonlocal used
        if idx == 17:
            return True
        u = order[idx]
        Au = A[u]
        for v in cands[u]:
            if (used >> v) & 1:
                continue
            Bv = B[v]
            ok = True
            for k in range(idx):
                u2 = order[k]
                v2 = perm[u2]
                if ((Au >> u2) & 1) != ((Bv >> v2) & 1):
                    ok = False
                    break
            if not ok:
                continue
            perm[u] = v
            used |= 1 << v
            if dfs(idx + 1):
                return True
            used ^= 1 << v
            perm[u] = -1
        return False

    return perm[:] if dfs(0) else None


def find_switching_rev_iso_18(T1, T2):
    FULL18 = (1 << 18) - 1
    for rev in (0, 1):
        T1e = T1 if rev == 0 else [FULL18 ^ (1 << u) ^ T1[u] for u in range(18)]
        A17, swA, vA = rooted_17(T1e, 0)
        scA = sorted(r.bit_count() for r in A17)
        for r2 in range(18):
            B17, swB, vB = rooted_17(T2, r2)
            if sorted(r.bit_count() for r in B17) != scA:
                continue
            p17 = find_t17_iso(A17, B17)
            if p17 is not None:
                perm = [0] * 18
                perm[0] = r2
                for i in range(17):
                    perm[vA[i]] = vB[p17[i]]
                sw = 0
                for u in range(18):
                    if ((swA >> u) & 1) ^ ((swB >> perm[u]) & 1):
                        sw |= 1 << u
                if len(set(perm)) != 18:
                    fail("Non-bijective perm in 18-vertex witness")
                for u in range(18):
                    su = (sw >> u) & 1
                    pu = perm[u]
                    for v in range(u + 1, 18):
                        lhs = ((T1[u] >> v) & 1) ^ rev ^ su ^ ((sw >> v) & 1)
                        rhs = (T2[pu] >> perm[v]) & 1
                        if lhs != rhs:
                            fail(f"153-arc witness mismatch at ({u}, {v})")
                return sw, perm, rev
    return None


def odd4_sig_18(rows18):
    deg = [0] * 18
    for a in range(18):
        ra = rows18[a]
        for b in range(a + 1, 18):
            rb = rows18[b]
            ab = (ra >> b) & 1
            for c in range(b + 1, 18):
                rc = rows18[c]
                ac = (ra >> c) & 1
                bc = (rb >> c) & 1
                for d in range(c + 1, 18):
                    ad = (ra >> d) & 1
                    bd = (rb >> d) & 1
                    cd = (rc >> d) & 1
                    s0 = ab + ac + ad
                    s1 = (1 - ab) + bc + bd
                    s2 = (1 - ac) + (1 - bc) + cd
                    s3 = (1 - ad) + (1 - bd) + (1 - cd)
                    if s0 * s0 + s1 * s1 + s2 * s2 + s3 * s3 == 12:
                        deg[a] += 1
                        deg[b] += 1
                        deg[c] += 1
                        deg[d] += 1
    return tuple(sorted(deg))


def h9_cond_13(c0, c1, c2, c3, c4, c5, c6, c7):
    if c0 > 4 or c1 > 4 or c2 > 4 or c3 > 4 or c4 > 4 or c5 > 4 or c6 > 4 or c7 > 4:
        return False
    s0 = c0 + c1
    s1 = c2 + c3
    s2 = c4 + c5
    s3 = c6 + c7
    if s0 > 6 or s1 > 6 or s2 > 6 or s3 > 6:
        return False
    if s0 + s1 > 10 or s0 + s2 > 10 or s0 + s3 > 10 or s1 + s2 > 10 or s1 + s3 > 10 or s2 + s3 > 10:
        return False
    for h in (c0 + c2 + c4 + c6, c0 + c3 + c4 + c7, c0 + c2 + c5 + c7, c0 + c3 + c5 + c6):
        if h < 2 or h > 11:
            return False
    return True


# Fork-shared globals for parallelized N=18 Case-2 reconstruction, N=19 Case-1, N=20 Case-1, N=20 Case-2
_N18_C2_ORBS = []
_N18_RMAP14 = {}
_N19_CANON18 = []
_N20_CANON19 = []
_N20_ORBITS = []
_N20_RANKMAP = {}


def _worker_n18_c2(my_idx):
    comp = _N18_C2_ORBS[my_idx]
    rmap14 = _N18_RMAP14
    FULL14 = (1 << 14) - 1
    FULL18 = (1 << 18) - 1
    FULL32 = (1 << 32) - 1
    atoms = []
    code_of = []
    cur = 0
    for code in range(8):
        if comp[code] > 0:
            atoms.append(list(range(cur, cur + comp[code])))
            code_of.extend([code] * comp[code])
            cur += comp[code]
    rf = [FULL14, 0, 0, 0]
    for q in range(14):
        c = code_of[q]
        if not ((c >> 0) & 1):
            rf[1] |= 1 << q
        if not ((c >> 1) & 1):
            rf[2] |= 1 << q
        if not ((c >> 2) & 1):
            rf[3] |= 1 << q

    def kills14(c0, c1, c2, c3, c4, c5, c6, c7):
        if h9_14_edmonds(c0, c1, c2, c3, c4, c5, c6, c7):
            return True
        r = rmap14.get((c0, c1, c2, c3, c4, c5, c6, c7))
        return r is not None and r < my_idx

    p_specs = []
    for p in range(14):
        ap = next(A for A in atoms if p in A)
        idx_p = ap.index(p)
        req1 = (1 << ap[idx_p + 1]) if idx_p + 1 < len(ap) else 0
        req0 = (1 << ap[idx_p - 1]) if idx_p - 1 >= 0 else 0
        free_q = [q for q in range(14) if q != p and not (((req1 | req0) >> q) & 1)]
        p_specs.append((len(free_q), p, req1, free_q))
    p_specs.sort()
    doms = [None] * 14
    for nf, p, req1, free_q in p_specs:
        m13 = FULL14 ^ (1 << p)
        sw1 = []
        for qd in range(4):
            qa, qb, qc = [i for i in range(4) if i != qd]
            dab = rf[qa] ^ rf[qb]
            dac = rf[qa] ^ rf[qc]
            b0 = m13 & ~dab
            b1 = m13 & dab
            sw1.append((rf[qa] & m13, b0 & ~dac, b1 & ~dac, b0 & dac, b1 & dac, SWAP1_TMASKS[(qd, (rf[qd] >> p) & 1)]))
        valid = []
        for sub in range(1 << nf):
            m = req1
            for j in range(nf):
                if (sub >> j) & 1:
                    m |= 1 << free_q[j]
            ok32 = FULL32
            for ra_m, b00, b01, b10, b11, tmasks in sw1:
                dp = m ^ ra_m
                c0 = (b00 & ~dp).bit_count()
                c4 = (b00 & dp).bit_count()
                c1 = (b01 & ~dp).bit_count()
                c5 = (b01 & dp).bit_count()
                c2 = (b10 & ~dp).bit_count()
                c6 = (b10 & dp).bit_count()
                c3 = (b11 & ~dp).bit_count()
                c7 = (b11 & dp).bit_count()
                if max(c0, c1, c2, c3, c4, c5, c6, c7) > 5:
                    continue
                cnt13 = [c0, c1, c2, c3, c4, c5, c6, c7]
                for code in range(8):
                    km = tmasks[code]
                    if (ok32 & km) == 0:
                        continue
                    cnt13[code] += 1
                    if kills14(*cnt13):
                        ok32 &= ~km
                        if ok32 == 0:
                            break
                    cnt13[code] -= 1
                if ok32 == 0:
                    break
            if ok32 != 0:
                valid.append((m, ok32))
        if not valid:
            return []
        doms[p] = valid

    def pair_ok32_14(u, mu, vp, mvp, ok_cur):
        m12 = FULL14 ^ ((1 << u) | (1 << vp))
        for qa, qb, qc, qd, tab in SWAP2_PAIRS:
            dab = rf[qa] ^ rf[qb]
            dau = rf[qa] ^ mu
            dav = rf[qa] ^ mvp
            b0 = m12 & ~dab
            b1 = m12 & dab
            b00 = b0 & ~dau
            b01 = b1 & ~dau
            b10 = b0 & dau
            b11 = b1 & dau
            c0 = (b00 & ~dav).bit_count()
            c4 = (b00 & dav).bit_count()
            c1 = (b01 & ~dav).bit_count()
            c5 = (b01 & dav).bit_count()
            c2 = (b10 & ~dav).bit_count()
            c6 = (b10 & dav).bit_count()
            c3 = (b11 & ~dav).bit_count()
            c7 = (b11 & dav).bit_count()
            if max(c0, c1, c2, c3, c4, c5, c6, c7) > 5:
                continue
            cnt12 = [c0, c1, c2, c3, c4, c5, c6, c7]
            mask4 = (
                ((rf[qc] >> u) & 1)
                | (((rf[qc] >> vp) & 1) << 1)
                | (((rf[qd] >> u) & 1) << 2)
                | (((rf[qd] >> vp) & 1) << 3)
            )
            for (cc, cd), km in tab[mask4]:
                if (ok_cur & km) == 0:
                    continue
                cnt12[cc] += 1
                cnt12[cd] += 1
                if kills14(*cnt12):
                    ok_cur &= ~km
                    if ok_cur == 0:
                        return 0
                cnt12[cc] -= 1
                cnt12[cd] -= 1
        return ok_cur

    for rd in range(2):
        nD = [len(d) for d in doms]
        alive = [(1 << nD[u]) - 1 for u in range(14)]
        compat = [[None] * 14 for _ in range(14)]
        has_compat = [[False] * 14 for _ in range(14)]
        for u in range(14):
            for v in range(u + 1, 14):
                if nD[u] * nD[v] > 15000:
                    continue
                has_compat[u][v] = has_compat[v][u] = True
                cu = [0] * nD[u]
                cv = [0] * nD[v]
                du = doms[u]
                dv = doms[v]
                for ui in range(nD[u]):
                    mu, oku = du[ui]
                    bit_uv = (mu >> v) & 1
                    mask_u = 0
                    for vi in range(nD[v]):
                        mv, okv = dv[vi]
                        if ((mv >> u) & 1) == bit_uv:
                            continue
                        ok_uv = oku & okv
                        if ok_uv == 0:
                            continue
                        if pair_ok32_14(u, mu, v, mv, ok_uv) != 0:
                            mask_u |= 1 << vi
                            cv[vi] |= 1 << ui
                    cu[ui] = mask_u
                compat[u][v] = cu
                compat[v][u] = cv
        changed = True
        while changed:
            changed = False
            for u in range(14):
                for v in range(14):
                    if not has_compat[u][v]:
                        continue
                    al_v = alive[v]
                    cu = compat[u][v]
                    new_al = alive[u]
                    x = new_al
                    while x:
                        b = x & -x
                        ui = b.bit_length() - 1
                        x ^= b
                        if (cu[ui] & al_v) == 0:
                            new_al ^= b
                    if new_al != alive[u]:
                        alive[u] = new_al
                        changed = True
                        if new_al == 0:
                            return []
        if rd == 0:
            doms = [[doms[u][ui] for ui in range(nD[u]) if (alive[u] >> ui) & 1] for u in range(14)]

    split = [[[0, 0] for _ in range(14)] for _ in range(14)]
    for v in range(14):
        x = alive[v]
        while x:
            b = x & -x
            vi = b.bit_length() - 1
            x ^= b
            mv = doms[v][vi][0]
            for u in range(14):
                if u != v:
                    split[v][u][(mv >> u) & 1] |= b
    v_to_q = [
        ((1 - ((rf[0] >> v) & 1)) << 14)
        | ((1 - ((rf[1] >> v) & 1)) << 15)
        | ((1 - ((rf[2] >> v) & 1)) << 16)
        | ((1 - ((rf[3] >> v) & 1)) << 17)
        for v in range(14)
    ]
    assigned = [-1] * 14
    out_leaves = []

    def bt14(al, ok_cur, depth):
        if depth == 14:
            for t in range(32):
                if not ((ok_cur >> t) & 1):
                    continue
                adj = Q32_ADJ[t]
                r18 = [doms[u][assigned[u]][0] | v_to_q[u] for u in range(14)]
                for qi in range(4):
                    m = rf[qi]
                    for qj in range(4):
                        if qi != qj and adj[qi][qj]:
                            m |= 1 << (14 + qj)
                    r18.append(m)
                if is_H9_free_18(r18):
                    out_leaves.append(r18)
            return
        best_u = -1
        best_c = 10**9
        for u in range(14):
            if assigned[u] == -1:
                c = al[u].bit_count()
                if c == 0:
                    return
                if c < best_c:
                    best_c = c
                    best_u = u
        x = al[best_u]
        prev = [u for u in range(14) if assigned[u] != -1]
        pm = [doms[v][assigned[v]][0] for v in prev]
        np = len(prev)
        while x:
            b = x & -x
            ui = b.bit_length() - 1
            x ^= b
            mu, oku = doms[best_u][ui]
            ok_nxt = ok_cur & oku
            if ok_nxt == 0:
                continue
            for i in range(np):
                ok_nxt = pair_ok32_14(best_u, mu, prev[i], pm[i], ok_nxt)
                if ok_nxt == 0:
                    break
            if ok_nxt == 0:
                continue
            if np >= 2:
                for i in range(np):
                    va = prev[i]
                    ma = pm[i]
                    for j in range(i + 1, np):
                        vb = prev[j]
                        mb = pm[j]
                        m11 = FULL14 ^ ((1 << va) | (1 << vb) | (1 << best_u))
                        for qa, qb, qc, qd, b8 in SWAP3_QA:
                            rqa = rf[qa]
                            d1 = rqa ^ ma
                            d2 = rqa ^ mb
                            d3 = rqa ^ mu
                            b0 = m11 & ~d1
                            b1 = m11 & d1
                            b00 = b0 & ~d2
                            b01 = b1 & ~d2
                            b10 = b0 & d2
                            b11 = b1 & d2
                            c0 = (b00 & ~d3).bit_count()
                            c4 = (b00 & d3).bit_count()
                            c1 = (b01 & ~d3).bit_count()
                            c5 = (b01 & d3).bit_count()
                            c2 = (b10 & ~d3).bit_count()
                            c6 = (b10 & d3).bit_count()
                            c3 = (b11 & ~d3).bit_count()
                            c7 = (b11 & d3).bit_count()
                            if max(c0, c1, c2, c3, c4, c5, c6, c7) > 5:
                                continue
                            cnt11 = [c0, c1, c2, c3, c4, c5, c6, c7]
                            eb = ((rf[qb] >> va) & 1) | (((rf[qb] >> vb) & 1) << 1) | (((rf[qb] >> best_u) & 1) << 2)
                            ec = ((rf[qc] >> va) & 1) | (((rf[qc] >> vb) & 1) << 1) | (((rf[qc] >> best_u) & 1) << 2)
                            ed = ((rf[qd] >> va) & 1) | (((rf[qd] >> vb) & 1) << 1) | (((rf[qd] >> best_u) & 1) << 2)
                            for ba, bb, bc, km in b8:
                                if (ok_nxt & km) == 0:
                                    continue
                                cb = eb ^ (7 if ba else 0)
                                cc = ec ^ (7 if bb else 0)
                                cd = ed ^ (7 if bc else 0)
                                cnt11[cb] += 1
                                cnt11[cc] += 1
                                cnt11[cd] += 1
                                if kills14(*cnt11):
                                    ok_nxt &= ~km
                                    if ok_nxt == 0:
                                        break
                                cnt11[cb] -= 1
                                cnt11[cc] -= 1
                                cnt11[cd] -= 1
                            if ok_nxt == 0:
                                break
                        if ok_nxt == 0:
                            break
                    if ok_nxt == 0:
                        break
            if ok_nxt == 0:
                continue
            if np >= 3:
                ru18 = mu | v_to_q[best_u]
                p18 = [(prev[i], pm[i] | v_to_q[prev[i]]) for i in range(np)]
                bad4 = False
                for i in range(np):
                    va, ra = p18[i]
                    dau = ra ^ ru18
                    for j in range(i + 1, np):
                        vb, rb = p18[j]
                        dab = ra ^ rb
                        for k in range(j + 1, np):
                            vc, rc = p18[k]
                            dac = ra ^ rc
                            m14 = FULL18 ^ ((1 << va) | (1 << vb) | (1 << vc) | (1 << best_u))
                            b0 = m14 & ~dab
                            b1 = m14 & dab
                            b00 = b0 & ~dac
                            b01 = b1 & ~dac
                            b10 = b0 & dac
                            b11 = b1 & dac
                            if kills14(
                                (b00 & ~dau).bit_count(), (b01 & ~dau).bit_count(),
                                (b10 & ~dau).bit_count(), (b11 & ~dau).bit_count(),
                                (b00 & dau).bit_count(), (b01 & dau).bit_count(),
                                (b10 & dau).bit_count(), (b11 & dau).bit_count(),
                            ):
                                bad4 = True
                                break
                        if bad4:
                            break
                    if bad4:
                        break
                if bad4:
                    continue
            nxt = al[:]
            nxt[best_u] = b
            dead = False
            for v in range(14):
                if assigned[v] == -1 and v != best_u:
                    nm = (
                        (nxt[v] & compat[best_u][v][ui])
                        if has_compat[best_u][v]
                        else (nxt[v] & split[v][best_u][1 - ((mu >> v) & 1)])
                    )
                    if nm == 0:
                        dead = True
                        break
                    nxt[v] = nm
            if not dead:
                assigned[best_u] = ui
                bt14(nxt, ok_nxt, depth + 1)
                assigned[best_u] = -1

    bt14(alive, FULL32, 0)
    return out_leaves


def _worker_n19_c1(rep_idx):
    rows18 = _N19_CANON18[rep_idx]
    FULL18 = (1 << 18) - 1
    FAST_TRI_18 = (
        (0, 1, 2), (0, 3, 6), (0, 4, 9), (1, 5, 10), (2, 7, 12), (3, 8, 13),
        (4, 11, 14), (5, 12, 15), (6, 13, 16), (7, 14, 17), (8, 15, 17), (9, 16, 17),
    )
    hot4 = []
    for a in range(18):
        ra = rows18[a]
        for b in range(a + 1, 18):
            rb = rows18[b]
            dab = ra ^ rb
            for c in range(b + 1, 18):
                rc = rows18[c]
                dac = ra ^ rc
                for d in range(c + 1, 18):
                    rd = rows18[d]
                    dad = ra ^ rd
                    m14 = FULL18 ^ ((1 << a) | (1 << b) | (1 << c) | (1 << d))
                    b0 = m14 & ~dab
                    b1 = m14 & dab
                    b00 = b0 & ~dac
                    b01 = b1 & ~dac
                    b10 = b0 & dac
                    b11 = b1 & dac
                    cnt = [
                        (b00 & ~dad).bit_count(), (b01 & ~dad).bit_count(),
                        (b10 & ~dad).bit_count(), (b11 & ~dad).bit_count(),
                        (b00 & dad).bit_count(), (b01 & dad).bit_count(),
                        (b10 & dad).bit_count(), (b11 & dad).bit_count(),
                    ]
                    if max(cnt) > 5:
                        continue
                    wcm = 0
                    for code in range(8):
                        cnt[code] += 1
                        if h10_15_edmonds(*cnt):
                            wcm |= 1 << code
                        cnt[code] -= 1
                    if wcm:
                        hot4.append((a, b, c, d, wcm))
    fast3 = []
    for a, b, c in FAST_TRI_18:
        ra = rows18[a]
        dab = ra ^ rows18[b]
        dac = ra ^ rows18[c]
        m15 = FULL18 ^ ((1 << a) | (1 << b) | (1 << c))
        b0 = m15 & ~dab
        b1 = m15 & dab
        fast3.append((ra & m15, b0 & ~dac, b1 & ~dac, b0 & dac, b1 & dac))
    out = []
    for m_hi in range(1 << 17):
        m = m_hi << 1
        dead = False
        for a, b, c, d, wcm in hot4:
            ma = (m >> a) & 1
            code = (ma ^ ((m >> b) & 1)) | ((ma ^ ((m >> c) & 1)) << 1) | ((ma ^ ((m >> d) & 1)) << 2)
            if (wcm >> code) & 1:
                dead = True
                break
        if dead:
            continue
        for ram, b00, b01, b10, b11 in fast3:
            dam = ram ^ m
            if h10_15_edmonds(
                (b00 & ~dam).bit_count(), (b01 & ~dam).bit_count(),
                (b10 & ~dam).bit_count(), (b11 & ~dam).bit_count(),
                (b00 & dam).bit_count(), (b01 & dam).bit_count(),
                (b10 & dam).bit_count(), (b11 & dam).bit_count(),
            ):
                dead = True
                break
        if dead:
            continue
        r19 = [rows18[u] | ((((m >> u) & 1) ^ 1) << 18) for u in range(18)] + [m]
        if is_H10_free_19(r19):
            out.append(r19)
    return out


# 19-vertex switching + relabeling + reversal isomorphism verifier (explicit 171-arc check!)
def norm_from_root_19(rows, root, rev):
    FULL19 = (1 << 19) - 1
    r = [(FULL19 ^ rows[i] ^ (1 << i)) for i in range(19)] if rev else rows[:]
    sw = FULL19 ^ r[root] ^ (1 << root)
    return switch_rows_n(r, sw, 19), sw


def switching_sig_19(rows):
    sigs = []
    for root in range(19):
        for rev in (0, 1):
            nr, _ = norm_from_root_19(rows, root, rev)
            sigs.append(tuple(sorted(nr[i].bit_count() for i in range(19) if i != root)))
    return tuple(sorted(sigs))


def find_switching_rev_iso_19(rA, rB):
    """Find and EXPLICITLY VERIFY on all 171 unordered pairs an exact witness (rev, sw, perm)
    mapping 19-tournament rA to rB.
    """
    nB, swB = norm_from_root_19(rB, 0, 0)
    dB = [nB[i].bit_count() for i in range(19)]
    invB = {}
    for i in range(1, 19):
        od = tuple(sorted(dB[j] for j in range(1, 19) if (nB[i] >> j) & 1))
        id_ = tuple(sorted(dB[j] for j in range(1, 19) if (nB[j] >> i) & 1))
        invB[i] = (dB[i], od, id_)
    by_invB = {}
    for i in range(1, 19):
        by_invB.setdefault(invB[i], []).append(i)
    sigB = tuple(sorted(invB.values()))
    for root in range(19):
        for rev in (0, 1):
            nA, swA = norm_from_root_19(rA, root, rev)
            dA = [nA[i].bit_count() for i in range(19)]
            invA = {}
            for i in range(19):
                if i == root:
                    continue
                od = tuple(sorted(dA[j] for j in range(19) if j != root and (nA[i] >> j) & 1))
                id_ = tuple(sorted(dA[j] for j in range(19) if j != root and (nA[j] >> i) & 1))
                invA[i] = (dA[i], od, id_)
            if tuple(sorted(invA.values())) != sigB:
                continue
            vertsA = [i for i in range(19) if i != root]
            vertsA.sort(key=lambda u: len(by_invB[invA[u]]))
            cand = [by_invB[invA[u]] for u in vertsA]
            perm = [-1] * 19
            perm[root] = 0
            usedB = 1

            def bt(idx):
                nonlocal usedB
                if idx == 18:
                    return True
                u = vertsA[idx]
                nAu = nA[u]
                for v in cand[idx]:
                    if (usedB >> v) & 1:
                        continue
                    nBv = nB[v]
                    ok = True
                    for k in range(idx):
                        u2 = vertsA[k]
                        v2 = perm[u2]
                        if ((nAu >> u2) & 1) != ((nBv >> v2) & 1):
                            ok = False
                            break
                    if ok:
                        perm[u] = v
                        usedB |= 1 << v
                        if bt(idx + 1):
                            return True
                        usedB ^= 1 << v
                        perm[u] = -1
                return False

            if bt(0):
                if len(set(perm)) != 19:
                    fail("Non-bijective perm in 19-vertex witness")
                sw = 0
                for u in range(19):
                    if ((swA >> u) & 1) ^ ((swB >> perm[u]) & 1):
                        sw |= 1 << u
                for u in range(19):
                    su = (sw >> u) & 1
                    pu = perm[u]
                    for v in range(u + 1, 19):
                        lhs = ((rA[u] >> v) & 1) ^ rev ^ su ^ ((sw >> v) & 1)
                        rhs = (rB[pu] >> perm[v]) & 1
                        if lhs != rhs:
                            fail(f"171-arc witness mismatch at ({u}, {v})")
                return sw, perm, rev
    return None


def run_parallel_or_seq(func, items, n_workers, chunksize=1):
    if n_workers > 1 and "fork" in multiprocessing.get_all_start_methods():
        ctx = multiprocessing.get_context("fork")
        with ctx.Pool(n_workers) as pool:
            return pool.map(func, items, chunksize=chunksize)
    return [func(x) for x in items]




# =============================================================================
# Inherited N = 20 / N = 21 (14, 4) H_{12}^{(17)}-Free Reconstruction Helpers
# =============================================================================
def is_H11_134_free_20(rows20):
    for a in range(20):
        ma = rows20[a]
        for b in range(a + 1, 20):
            mb = rows20[b]
            x0_ab = ma ^ mb
            for c in range(b + 1, 20):
                mc = rows20[c]
                x1_ac = ma ^ mc
                x01 = x0_ab ^ x1_ac
                for d in range(c + 1, 20):
                    md = rows20[d]
                    mR = ALL20 ^ ((1 << a) | (1 << b) | (1 << c) | (1 << d))
                    x0 = x0_ab & mR
                    w1 = x0.bit_count()
                    if w1 < 3 or w1 > 13:
                        continue
                    x1 = x1_ac & mR
                    w2 = x1.bit_count()
                    if w2 < 3 or w2 > 13:
                        continue
                    c3 = x01 & mR
                    w3 = c3.bit_count()
                    if w3 < 3 or w3 > 13:
                        continue
                    x2 = (ma ^ md) & mR
                    w4 = x2.bit_count()
                    if w4 < 3 or w4 > 13:
                        continue
                    w5 = (x0 ^ x2).bit_count()
                    if w5 < 3 or w5 > 13:
                        continue
                    w6 = (x1 ^ x2).bit_count()
                    if w6 < 3 or w6 > 13:
                        continue
                    w7 = (c3 ^ x2).bit_count()
                    if w7 < 3 or w7 > 13:
                        continue
                    nx0 = mR ^ x0
                    nx1 = mR ^ x1
                    nx2 = mR ^ x2
                    a00 = nx0 & nx1
                    a01 = x0 & nx1
                    a10 = nx0 & x1
                    a11 = x0 & x1
                    if crit_443_16(
                        (a00 & nx2).bit_count(), (a01 & nx2).bit_count(),
                        (a10 & nx2).bit_count(), (a11 & nx2).bit_count(),
                        (a00 & x2).bit_count(), (a01 & x2).bit_count(),
                        (a10 & x2).bit_count(), (a11 & x2).bit_count(),
                    ):
                        return False
    return True



def build_case2_orbits_n20_134():
    """Enumerate all 238 ranked Case-2 G_{192}-orbits of 16 (c^{(15)} + e_x failing crit_443_16)
    and their 33,516 lookup tuples."""
    win_15 = set()

    def gen_c8(idx, rem, cur):
        if idx == 7:
            cur.append(rem)
            if h10_15_edmonds(*cur):
                win_15.add(canon_192_max(cur))
            cur.pop()
            return
        lim = 5 if rem > 5 else rem
        for v in range(lim + 1):
            cur.append(v)
            gen_c8(idx + 1, rem - v, cur)
            cur.pop()

    gen_c8(0, 15, [])
    if len(win_15) != 467:
        fail(f"Expected 467 winning G_192-orbits of 15, got {len(win_15)}")

    all_c16 = set()
    for c in win_15:
        for x in range(8):
            c2 = list(c)
            c2[x] += 1
            all_c16.add(canon_192_max(c2))
    if len(all_c16) != 829:
        fail(f"Expected 829 total c^(15)+e_x orbits, got {len(all_c16)}")

    # Verify G_192-invariance of crit_443_16 across all 829 orbits
    for orb in all_c16:
        v0 = crit_443_16(*orb)
        for g in G192:
            if crit_443_16(*(orb[g[x]] for x in range(8))) != v0:
                fail(f"crit_443_16 not G_192-invariant on {orb}")

    surv = [c for c in all_c16 if not crit_443_16(*c)]
    orbits = sorted(surv, key=lambda c: (-sum(1 for v in c if v > 0), max(c), sum(v * v for v in c), c))
    rank_map = {}
    for idx, can in enumerate(orbits):
        for g in G192:
            rank_map[tuple(can[g[x]] for x in range(8))] = idx
    if len(orbits) != 238 or len(rank_map) != 33516:
        fail(f"Expected 238 Case-2 orbits (33,516 lookup tuples), got {len(orbits)} ({len(rank_map)})")
    return orbits, rank_map


FAST_TRI_19 = (
    (0, 1, 2), (0, 3, 6), (0, 4, 9), (1, 5, 10), (2, 7, 12), (3, 8, 13),
    (4, 11, 14), (5, 12, 15), (6, 13, 16), (7, 14, 17), (8, 15, 18), (0, 6, 12),
)





ALL21 = (1 << 21) - 1
_N21_CANON20 = []
_N21_ORBITS = []
_N21_RANKMAP = {}


def is_H12_144_free_21(rows21):
    for a in range(21):
        ma = rows21[a]
        for b in range(a + 1, 21):
            mb = rows21[b]
            x0_ab = ma ^ mb
            for c in range(b + 1, 21):
                mc = rows21[c]
                x1_ac = ma ^ mc
                x01 = x0_ab ^ x1_ac
                for d in range(c + 1, 21):
                    md = rows21[d]
                    mR = ALL21 ^ ((1 << a) | (1 << b) | (1 << c) | (1 << d))
                    x0 = x0_ab & mR
                    w1 = x0.bit_count()
                    if w1 < 3 or w1 > 14:
                        continue
                    x1 = x1_ac & mR
                    w2 = x1.bit_count()
                    if w2 < 3 or w2 > 14:
                        continue
                    c3 = x01 & mR
                    w3 = c3.bit_count()
                    if w3 < 3 or w3 > 14:
                        continue
                    x2 = (ma ^ md) & mR
                    w4 = x2.bit_count()
                    if w4 < 3 or w4 > 14:
                        continue
                    w5 = (x0 ^ x2).bit_count()
                    if w5 < 3 or w5 > 14:
                        continue
                    w6 = (x1 ^ x2).bit_count()
                    if w6 < 3 or w6 > 14:
                        continue
                    w7 = (c3 ^ x2).bit_count()
                    if w7 < 3 or w7 > 14:
                        continue
                    nx0 = mR ^ x0
                    nx1 = mR ^ x1
                    nx2 = mR ^ x2
                    a00 = nx0 & nx1
                    a01 = x0 & nx1
                    a10 = nx0 & x1
                    a11 = x0 & x1
                    if crit_543_17(
                        (a00 & nx2).bit_count(), (a01 & nx2).bit_count(),
                        (a10 & nx2).bit_count(), (a11 & nx2).bit_count(),
                        (a00 & x2).bit_count(), (a01 & x2).bit_count(),
                        (a10 & x2).bit_count(), (a11 & x2).bit_count(),
                    ):
                        return False
    return True



def build_case2_orbits_n21_144():
    """Enumerate all 278 ranked Case-2 G_{192}-orbits of 17 (c^{(16)} + e_x failing crit_543_17)
    and their 41,328 lookup tuples."""
    win_16 = set()
    cur = [0] * 8

    def gen_c16(idx, rem):
        if idx == 7:
            cur[7] = rem
            if crit_443_16(*cur):
                win_16.add(canon_192_max(cur))
            return
        lim = 5 if rem > 5 else rem
        for v in range(lim + 1):
            cur[idx] = v
            gen_c16(idx + 1, rem - v)

    gen_c16(0, 16)
    if len(win_16) != 591:
        fail(f"Expected 591 winning G_192-orbits of 16, got {len(win_16)}")

    all_c17 = set()
    for c in win_16:
        for x in range(8):
            c2 = list(c)
            c2[x] += 1
            all_c17.add(canon_192_max(c2))
    if len(all_c17) != 1044:
        fail(f"Expected 1,044 total c^(16)+e_x orbits, got {len(all_c17)}")

    for orb in all_c17:
        v0 = crit_543_17(*orb)
        for g in G192:
            if crit_543_17(*(orb[g[x]] for x in range(8))) != v0:
                fail(f"crit_543_17 not G_192-invariant on {orb}")

    surv = [c for c in all_c17 if not crit_543_17(*c)]
    for c in surv:
        if max(c) != 6:
            fail(f"Unexpected Case-2 orbit with max != 6: {c}")
    orbits = sorted(surv, key=lambda c: (-sum(1 for v in c if v > 0), max(c), sum(v * v for v in c), c))
    rank_map = {}
    for idx, can in enumerate(orbits):
        for g in G192:
            rank_map[tuple(can[g[x]] for x in range(8))] = idx
    if len(orbits) != 278 or len(rank_map) != 41328:
        fail(f"Expected 278 Case-2 orbits (41,328 tuples), got {len(orbits)} ({len(rank_map)})")
    return orbits, rank_map



def norm_from_root_20(rows, root, rev):
    r = [(ALL20 ^ rows[i] ^ (1 << i)) for i in range(20)] if rev else rows[:]
    sw = ALL20 ^ r[root] ^ (1 << root)
    return switch_rows_n(r, sw, 20), sw


def switching_sig_20(rows):
    sigs = []
    for root in range(20):
        for rev in (0, 1):
            nr, _ = norm_from_root_20(rows, root, rev)
            sigs.append(tuple(sorted(nr[i].bit_count() for i in range(20) if i != root)))
    return tuple(sorted(sigs))


def find_switching_rev_iso_20(rA, rB):
    """Find and EXPLICITLY VERIFY on all 190 unordered pairs an exact witness (sw, perm, rev)
    mapping 20-tournament rA to rB."""
    nB, swB = norm_from_root_20(rB, 0, 0)
    dB = [nB[i].bit_count() for i in range(20)]
    invB = {}
    for i in range(1, 20):
        od = tuple(sorted(dB[j] for j in range(1, 20) if (nB[i] >> j) & 1))
        id_ = tuple(sorted(dB[j] for j in range(1, 20) if (nB[j] >> i) & 1))
        invB[i] = (dB[i], od, id_)
    by_invB = {}
    for i in range(1, 20):
        by_invB.setdefault(invB[i], []).append(i)
    sigB = tuple(sorted(invB.values()))
    for root in range(20):
        for rev in (0, 1):
            nA, swA = norm_from_root_20(rA, root, rev)
            dA = [nA[i].bit_count() for i in range(20)]
            invA = {}
            for i in range(20):
                if i == root:
                    continue
                od = tuple(sorted(dA[j] for j in range(20) if j != root and (nA[i] >> j) & 1))
                id_ = tuple(sorted(dA[j] for j in range(20) if j != root and (nA[j] >> i) & 1))
                invA[i] = (dA[i], od, id_)
            if tuple(sorted(invA.values())) != sigB:
                continue
            vertsA = [i for i in range(20) if i != root]
            vertsA.sort(key=lambda u: len(by_invB[invA[u]]))
            cand = [by_invB[invA[u]] for u in vertsA]
            perm = [-1] * 20
            perm[root] = 0
            usedB = 1

            def bt(idx):
                nonlocal usedB
                if idx == 19:
                    return True
                u = vertsA[idx]
                nAu = nA[u]
                for v in cand[idx]:
                    if (usedB >> v) & 1:
                        continue
                    nBv = nB[v]
                    ok = True
                    for k in range(idx):
                        u2 = vertsA[k]
                        v2 = perm[u2]
                        if ((nAu >> u2) & 1) != ((nBv >> v2) & 1):
                            ok = False
                            break
                    if ok:
                        perm[u] = v
                        usedB |= 1 << v
                        if bt(idx + 1):
                            return True
                        usedB ^= 1 << v
                        perm[u] = -1
                return False

            if bt(0):
                if len(set(perm)) != 20:
                    fail("Non-bijective perm in 20-vertex witness")
                sw = 0
                for u in range(20):
                    if ((swA >> u) & 1) ^ ((swB >> perm[u]) & 1):
                        sw |= 1 << u
                for u in range(20):
                    su = (sw >> u) & 1
                    pu = perm[u]
                    for v in range(u + 1, 20):
                        lhs = ((rA[u] >> v) & 1) ^ rev ^ su ^ ((sw >> v) & 1)
                        rhs = (rB[pu] >> perm[v]) & 1
                        if lhs != rhs:
                            fail(f"190-arc witness mismatch at ({u}, {v})")
                return sw, perm, rev
    return None


def _worker_n20_134_c1_collect(rep_idx):
    rows19 = _N20_CANON19[rep_idx]
    FULL19 = (1 << 19) - 1
    hot4 = []
    for a in range(19):
        ra = rows19[a]
        for b in range(a + 1, 19):
            rb = rows19[b]
            dab = ra ^ rb
            for c in range(b + 1, 19):
                rc = rows19[c]
                dac = ra ^ rc
                for d in range(c + 1, 19):
                    rd = rows19[d]
                    dad = ra ^ rd
                    m15 = FULL19 ^ ((1 << a) | (1 << b) | (1 << c) | (1 << d))
                    b0 = m15 & ~dab
                    b1 = m15 & dab
                    b00 = b0 & ~dac
                    b01 = b1 & ~dac
                    b10 = b0 & dac
                    b11 = b1 & dac
                    cnt = [
                        (b00 & ~dad).bit_count(), (b01 & ~dad).bit_count(),
                        (b10 & ~dad).bit_count(), (b11 & ~dad).bit_count(),
                        (b00 & dad).bit_count(), (b01 & dad).bit_count(),
                        (b10 & dad).bit_count(), (b11 & dad).bit_count(),
                    ]
                    if max(cnt) > 5:
                        continue
                    wcm = 0
                    for code in range(8):
                        cnt[code] += 1
                        if crit_443_16(*cnt):
                            wcm |= 1 << code
                        cnt[code] -= 1
                    if wcm:
                        hot4.append((a, b, c, d, wcm))
    fast3 = []
    for a, b, c in FAST_TRI_19:
        ra = rows19[a]
        dab = ra ^ rows19[b]
        dac = ra ^ rows19[c]
        m16 = FULL19 ^ ((1 << a) | (1 << b) | (1 << c))
        b0 = m16 & ~dab
        b1 = m16 & dab
        fast3.append((ra & m16, b0 & ~dac, b1 & ~dac, b0 & dac, b1 & dac))
    out = []
    for m_hi in range(1 << 18):
        m = m_hi << 1
        dead = False
        for a, b, c, d, wcm in hot4:
            ma = (m >> a) & 1
            code = (ma ^ ((m >> b) & 1)) | ((ma ^ ((m >> c) & 1)) << 1) | ((ma ^ ((m >> d) & 1)) << 2)
            if (wcm >> code) & 1:
                dead = True
                break
        if dead:
            continue
        for ram, b00, b01, b10, b11 in fast3:
            dam = ram ^ m
            if crit_443_16(
                (b00 & ~dam).bit_count(), (b01 & ~dam).bit_count(),
                (b10 & ~dam).bit_count(), (b11 & ~dam).bit_count(),
                (b00 & dam).bit_count(), (b01 & dam).bit_count(),
                (b10 & dam).bit_count(), (b11 & dam).bit_count(),
            ):
                dead = True
                break
        if dead:
            continue
        r20 = [rows19[u] | ((((m >> u) & 1) ^ 1) << 19) for u in range(19)] + [m]
        if is_H11_134_free_20(r20):
            out.append(r20)
    return out


def _worker_n20_134_c2_collect(orb_idx):
    c16 = _N20_ORBITS[orb_idx]
    rank_map = _N20_RANKMAP
    q_reps = q_canon_set(c16)
    atom_of = []
    atoms = [[] for _ in range(8)]
    for a in range(8):
        for _ in range(c16[a]):
            u = len(atom_of)
            atom_of.append(a)
            atoms[a].append(u)
    u_atom_opts = []
    for u in range(16):
        a = atom_of[u]
        ap = atoms[a]
        idx_u = ap.index(u)
        req1 = (1 << ap[idx_u + 1]) if idx_u + 1 < len(ap) else 0
        req0 = (1 << ap[idx_u - 1]) if idx_u - 1 >= 0 else 0
        opts_u = []
        for i in range(8):
            ai = atoms[i]
            if i != a:
                ci = len(ai)
                by_b = [[] for _ in range(ci + 1)]
                for sub in range(1 << ci):
                    m = 0
                    for j in range(ci):
                        if (sub >> j) & 1:
                            m |= 1 << ai[j]
                    by_b[sub.bit_count()].append(m)
                opts_u.append(by_b)
            else:
                ci = len(ai) - 1
                free_v = [v for v in ai if v != u and not (((req1 | req0) >> v) & 1)]
                nf = len(free_v)
                base_cnt = 1 if req1 else 0
                by_b = [[] for _ in range(ci + 1)]
                for sub in range(1 << nf):
                    m = req1
                    for j in range(nf):
                        if (sub >> j) & 1:
                            m |= 1 << free_v[j]
                    by_b[base_cnt + sub.bit_count()].append(m)
                opts_u.append(by_b)
        u_atom_opts.append(opts_u)
    q_rows_U = [0, 0, 0, 0]
    u_to_Q_bits = [0] * 16
    for u in range(16):
        a = atom_of[u]
        Lqu = (1, 1 ^ (a & 1), 1 ^ ((a >> 1) & 1), 1 ^ ((a >> 2) & 1))
        ub = 0
        for q in range(4):
            if Lqu[q]:
                q_rows_U[q] |= 1 << u
            else:
                ub |= 1 << (16 + q)
        u_to_Q_bits[u] = ub
    all_bs_by_atom = {}
    for a in range(8):
        if c16[a] == 0:
            continue
        c15 = list(c16)
        c15[a] -= 1
        all_bs_by_atom[a] = list(itertools.product(*(range(c15[i] + 1) for i in range(8))))

    out = []
    for _qrep, qmat in q_reps:
        surv_b = {}
        dead = False
        for a in range(8):
            if c16[a] == 0:
                continue
            c15 = list(c16)
            c15[a] -= 1
            Lqu = (1, 1 ^ (a & 1), 1 ^ ((a >> 1) & 1), 1 ^ ((a >> 2) & 1))
            maps_q = []
            for q_out in range(4):
                rp, o1, o2 = [q for q in range(4) if q != q_out]
                lr = qmat[rp][q_out]
                qp = (lr ^ qmat[o1][q_out]) | ((lr ^ qmat[o2][q_out]) << 1) | ((lr ^ (1 ^ Lqu[q_out])) << 2)
                m0 = [0] * 8
                m1 = [0] * 8
                for i in range(8):
                    Lqi = (1, 1 ^ (i & 1), 1 ^ ((i >> 1) & 1), 1 ^ ((i >> 2) & 1))
                    lri = Lqi[rp]
                    cb = (lri ^ Lqi[o1]) | ((lri ^ Lqi[o2]) << 1)
                    m0[i] = cb | ((lri ^ 0) << 2)
                    m1[i] = cb | ((lri ^ 1) << 2)
                maps_q.append((qp, m0, m1))
            ok_bs = []
            for bs in all_bs_by_atom[a]:
                bad = False
                for qp, m0, m1 in maps_q:
                    nc = [0] * 8
                    nc[qp] += 1
                    for i in range(8):
                        ci = c15[i]
                        if ci == 0:
                            continue
                        bi = bs[i]
                        if ci - bi:
                            nc[m0[i]] += ci - bi
                        if bi:
                            nc[m1[i]] += bi
                    if crit_443_16(*nc):
                        bad = True
                        break
                    rk = rank_map.get(tuple(nc))
                    if rk is not None and rk < orb_idx:
                        bad = True
                        break
                if not bad:
                    ok_bs.append(bs)
            if not ok_bs:
                dead = True
                break
            surv_b[a] = ok_bs
        if dead:
            continue
        doms = []
        for u in range(16):
            a = atom_of[u]
            atom_opts = u_atom_opts[u]
            qb = u_to_Q_bits[u]
            dom = []
            for bs in surv_b[a]:
                lists = [atom_opts[i][bs[i]] for i in range(8)]
                if any(not lst for lst in lists):
                    continue
                for tup in itertools.product(*lists):
                    m = qb
                    for x in tup:
                        m |= x
                    dom.append(m)
            if not dom:
                dead = True
                break
            doms.append(dom)
        if dead:
            continue
        q_rows20 = []
        for q in range(4):
            m = q_rows_U[q]
            for q2 in range(4):
                if qmat[q][q2]:
                    m |= 1 << (16 + q2)
            q_rows20.append(m)
        q2_pre = []
        for q1 in range(4):
            for q2 in range(q1 + 1, 4):
                base = ALL20 ^ ((1 << (16 + q1)) | (1 << (16 + q2)))
                r0 = q_rows20[q1]
                d1 = r0 ^ q_rows20[q2]
                q2_pre.append((r0, base & ~d1, base & d1))

        def pair_ok(u, ru, v, rv):
            if ((ru >> v) & 1) == ((rv >> u) & 1):
                return False
            keep = ALL20 ^ ((1 << u) | (1 << v))
            for r0, a0, a1 in q2_pre:
                d2 = r0 ^ ru
                d3 = r0 ^ rv
                b00 = (a0 & ~d2) & keep
                b10 = (a1 & ~d2) & keep
                b01 = (a0 & d2) & keep
                b11 = (a1 & d2) & keep
                c0 = (b00 & ~d3).bit_count()
                c1 = (b10 & ~d3).bit_count()
                c2 = (b01 & ~d3).bit_count()
                c3 = (b11 & ~d3).bit_count()
                c4 = (b00 & d3).bit_count()
                c5 = (b10 & d3).bit_count()
                c6 = (b01 & d3).bit_count()
                c7 = (b11 & d3).bit_count()
                if crit_443_16(c0, c1, c2, c3, c4, c5, c6, c7):
                    return False
                if orb_idx > 0:
                    rk = rank_map.get((c0, c1, c2, c3, c4, c5, c6, c7))
                    if rk is not None and rk < orb_idx:
                        return False
            return True

        for _rd in range(2):
            changed = False
            for u in range(16):
                du = doms[u]
                for v in range(u + 1, 16):
                    dv = doms[v]
                    if len(du) * len(dv) > 25000:
                        continue
                    ndu = []
                    sup_v = [False] * len(dv)
                    for ru in du:
                        b_uv = (ru >> v) & 1
                        found = False
                        for iv, rv in enumerate(dv):
                            if ((rv >> u) & 1) == b_uv:
                                continue
                            if pair_ok(u, ru, v, rv):
                                found = True
                                sup_v[iv] = True
                                break
                        if found:
                            ndu.append(ru)
                    if not ndu:
                        dead = True
                        break
                    ndv = []
                    for iv, rv in enumerate(dv):
                        if sup_v[iv]:
                            ndv.append(rv)
                            continue
                        b_vu = (rv >> u) & 1
                        for ru in ndu:
                            if ((ru >> v) & 1) == b_vu:
                                continue
                            if pair_ok(u, ru, v, rv):
                                ndv.append(rv)
                                break
                    if not ndv:
                        dead = True
                        break
                    if len(ndu) < len(du):
                        doms[u] = ndu
                        du = ndu
                        changed = True
                    if len(ndv) < len(dv):
                        doms[v] = ndv
                        changed = True
                if dead:
                    break
            if dead or not changed:
                break
        if dead:
            continue

        assigned = [None] * 16
        assigned_list = []

        def triple_ok(u, ru, v, rv, w, rw):
            keep = ALL20 ^ ((1 << u) | (1 << v) | (1 << w))
            d2 = ru ^ rv
            d3 = ru ^ rw
            for q1 in range(4):
                exc = keep ^ (1 << (16 + q1))
                d1 = ru ^ q_rows20[q1]
                a0 = exc & ~d1
                a1 = exc & d1
                b00 = a0 & ~d2
                b01 = a0 & d2
                b10 = a1 & ~d2
                b11 = a1 & d2
                c0 = (b00 & ~d3).bit_count()
                c1 = (b10 & ~d3).bit_count()
                c2 = (b01 & ~d3).bit_count()
                c3 = (b11 & ~d3).bit_count()
                c4 = (b00 & d3).bit_count()
                c5 = (b10 & d3).bit_count()
                c6 = (b01 & d3).bit_count()
                c7 = (b11 & d3).bit_count()
                if crit_443_16(c0, c1, c2, c3, c4, c5, c6, c7):
                    return False
                if orb_idx > 0:
                    rk = rank_map.get((c0, c1, c2, c3, c4, c5, c6, c7))
                    if rk is not None and rk < orb_idx:
                        return False
            return True

        def mrv(cur_doms, depth):
            if depth == 16:
                rows20 = assigned + q_rows20
                if is_H11_134_free_20(rows20):
                    out.append(rows20)
                return
            best_u = -1
            best_len = 10**9
            for u in range(16):
                if assigned[u] is None:
                    l = len(cur_doms[u])
                    if l == 0:
                        return
                    if l < best_len:
                        best_len = l
                        best_u = u
            for ru in cur_doms[best_u]:
                ok3 = True
                n_as = len(assigned_list)
                for i1 in range(n_as):
                    v1, r1 = assigned_list[i1]
                    for i2 in range(i1 + 1, n_as):
                        v2, r2 = assigned_list[i2]
                        if not triple_ok(best_u, ru, v1, r1, v2, r2):
                            ok3 = False
                            break
                    if not ok3:
                        break
                if not ok3:
                    continue
                nxt_doms = cur_doms[:]
                dead_b = False
                for v in range(16):
                    if assigned[v] is None and v != best_u:
                        b_uv = (ru >> v) & 1
                        nv = [rv for rv in cur_doms[v] if (((rv >> best_u) & 1) != b_uv) and pair_ok(best_u, ru, v, rv)]
                        if not nv:
                            dead_b = True
                            break
                        nxt_doms[v] = nv
                if not dead_b:
                    assigned[best_u] = ru
                    assigned_list.append((best_u, ru))
                    mrv(nxt_doms, depth + 1)
                    assigned_list.pop()
                    assigned[best_u] = None

        mrv(doms, 0)
    return out


FAST_TRI_20 = (
    (0, 1, 2), (0, 3, 6), (0, 4, 9), (1, 5, 10), (2, 7, 12), (3, 8, 13),
    (4, 11, 14), (5, 12, 15), (6, 13, 16), (7, 14, 17), (8, 15, 18), (9, 16, 19),
)


def _worker_n21_144_c1(rep_idx):
    rows20 = _N21_CANON20[rep_idx]
    hot4 = []
    for a in range(20):
        ra = rows20[a]
        for b in range(a + 1, 20):
            rb = rows20[b]
            dab = ra ^ rb
            for c in range(b + 1, 20):
                rc = rows20[c]
                dac = ra ^ rc
                for d in range(c + 1, 20):
                    rd = rows20[d]
                    dad = ra ^ rd
                    m16 = ALL20 ^ ((1 << a) | (1 << b) | (1 << c) | (1 << d))
                    b0 = m16 & ~dab
                    b1 = m16 & dab
                    b00 = b0 & ~dac
                    b01 = b1 & ~dac
                    b10 = b0 & dac
                    b11 = b1 & dac
                    cnt = [
                        (b00 & ~dad).bit_count(), (b01 & ~dad).bit_count(),
                        (b10 & ~dad).bit_count(), (b11 & ~dad).bit_count(),
                        (b00 & dad).bit_count(), (b01 & dad).bit_count(),
                        (b10 & dad).bit_count(), (b11 & dad).bit_count(),
                    ]
                    if max(cnt) > 5:
                        continue
                    wcm = 0
                    for code in range(8):
                        cnt[code] += 1
                        if crit_543_17(*cnt):
                            wcm |= 1 << code
                        cnt[code] -= 1
                    if wcm:
                        hot4.append((wcm.bit_count(), a, b, c, d, wcm))
    hot4.sort(reverse=True)
    hot4_s = [(a, b, c, d, wcm) for _bc, a, b, c, d, wcm in hot4]
    fast3 = []
    for a, b, c in FAST_TRI_20:
        ra = rows20[a]
        dab = ra ^ rows20[b]
        dac = ra ^ rows20[c]
        m17 = ALL20 ^ ((1 << a) | (1 << b) | (1 << c))
        b0 = m17 & ~dab
        b1 = m17 & dab
        fast3.append((ra & m17, b0 & ~dac, b1 & ~dac, b0 & dac, b1 & dac))
    hist = {}
    n_leaves = 0
    for m_hi in range(1 << 19):
        m = m_hi << 1
        dead = False
        for a, b, c, d, wcm in hot4_s:
            ma = (m >> a) & 1
            code = (ma ^ ((m >> b) & 1)) | ((ma ^ ((m >> c) & 1)) << 1) | ((ma ^ ((m >> d) & 1)) << 2)
            if (wcm >> code) & 1:
                dead = True
                break
        if dead:
            continue
        for ram, b00, b01, b10, b11 in fast3:
            dam = ram ^ m
            if crit_543_17(
                (b00 & ~dam).bit_count(), (b01 & ~dam).bit_count(),
                (b10 & ~dam).bit_count(), (b11 & ~dam).bit_count(),
                (b00 & dam).bit_count(), (b01 & dam).bit_count(),
                (b10 & dam).bit_count(), (b11 & dam).bit_count(),
            ):
                dead = True
                break
        if dead:
            continue
        r21 = [rows20[u] | ((((m >> u) & 1) ^ 1) << 20) for u in range(20)] + [m]
        if is_H12_144_free_21(r21):
            ps_idx = certify_leaf_46_gf32_strict(r21)
            hist[ps_idx] = hist.get(ps_idx, 0) + 1
            n_leaves += 1
    return rep_idx, n_leaves, hist


def _run_n21_144_case1_46(n_workers):
    print("  3.1a: Reconstructing 403 N=18 -> 166 N=19 -> 651 N=20 -> 67 Classes -> 786 Case-1a records (46x46 GF(32))...", flush=True)
    t0 = time.monotonic_ns()

    # 3.1a-i: Reconstruct all 403 H_9^(14)-free 18-tournaments -> 61 canonical 18-classes
    C3 = [0b010, 0b100, 0b001]
    S4 = [0b0110, 0b1100, 0b1000, 0b0001]
    T1 = [0]
    CANON_17 = (
        make_blowup([C3, C3, C3, S4, S4]),
        make_blowup([C3, C3, C3, C3, S4, T1]),
        make_blowup([C3, C3, C3, C3, T1, S4]),
        make_blowup([C3, C3, C3, C3, C3, T1, T1]),
    )
    FULL17 = (1 << 17) - 1
    FAST_TRI_17 = (
        (0, 1, 2), (0, 3, 6), (0, 4, 9), (1, 5, 10), (2, 7, 12), (3, 8, 13),
        (4, 11, 14), (5, 12, 15), (6, 13, 16), (0, 6, 12), (1, 8, 15), (2, 9, 16),
    )
    leaves18_c1 = []
    for rows17 in CANON_17:
        hot4 = []
        for a in range(17):
            ra = rows17[a]
            for b in range(a + 1, 17):
                rb = rows17[b]
                dab = ra ^ rb
                for c in range(b + 1, 17):
                    rc = rows17[c]
                    dac = ra ^ rc
                    for d in range(c + 1, 17):
                        rd = rows17[d]
                        dad = ra ^ rd
                        m13 = FULL17 ^ ((1 << a) | (1 << b) | (1 << c) | (1 << d))
                        b0 = m13 & ~dab
                        b1 = m13 & dab
                        b00 = b0 & ~dac
                        b01 = b1 & ~dac
                        b10 = b0 & dac
                        b11 = b1 & dac
                        cnt = [
                            (b00 & ~dad).bit_count(), (b01 & ~dad).bit_count(),
                            (b10 & ~dad).bit_count(), (b11 & ~dad).bit_count(),
                            (b00 & dad).bit_count(), (b01 & dad).bit_count(),
                            (b10 & dad).bit_count(), (b11 & dad).bit_count(),
                        ]
                        if max(cnt) > 5:
                            continue
                        wcm = 0
                        for code in range(8):
                            cnt[code] += 1
                            if h9_14_edmonds(*cnt):
                                wcm |= 1 << code
                            cnt[code] -= 1
                        if wcm:
                            hot4.append((a, b, c, d, wcm))
        fast3 = []
        for a, b, c in FAST_TRI_17:
            ra = rows17[a]
            dab = ra ^ rows17[b]
            dac = ra ^ rows17[c]
            m14 = FULL17 ^ ((1 << a) | (1 << b) | (1 << c))
            b0 = m14 & ~dab
            b1 = m14 & dab
            fast3.append((ra & m14, b0 & ~dac, b1 & ~dac, b0 & dac, b1 & dac))
        for m_hi in range(1 << 16):
            m = m_hi << 1
            dead = False
            for a, b, c, d, wcm in hot4:
                ma = (m >> a) & 1
                code = (ma ^ ((m >> b) & 1)) | ((ma ^ ((m >> c) & 1)) << 1) | ((ma ^ ((m >> d) & 1)) << 2)
                if (wcm >> code) & 1:
                    dead = True
                    break
            if dead:
                continue
            for ram, b00, b01, b10, b11 in fast3:
                dam = ram ^ m
                if h9_14_edmonds(
                    (b00 & ~dam).bit_count(), (b01 & ~dam).bit_count(),
                    (b10 & ~dam).bit_count(), (b11 & ~dam).bit_count(),
                    (b00 & dam).bit_count(), (b01 & dam).bit_count(),
                    (b10 & dam).bit_count(), (b11 & dam).bit_count(),
                ):
                    dead = True
                    break
            if dead:
                continue
            r18 = [rows17[u] | ((((m >> u) & 1) ^ 1) << 17) for u in range(17)] + [m]
            if is_H9_free_18(r18):
                leaves18_c1.append(r18)
    if len(leaves18_c1) != 222:
        fail(f"Expected 222 N=18 Case-1 leaves, got {len(leaves18_c1)}")

    seen14 = set()
    c2_orbs_14 = []
    for comp in gen_comps(14, 8):
        canon = canon_192_min(comp)
        if canon in seen14:
            continue
        seen14.add(canon)
        if h9_14_edmonds(*canon) or max(canon) > 5:
            continue
        ok_p = False
        for g in G192:
            cg = [canon[g[i]] for i in range(8)]
            for x in range(8):
                if cg[x] > 0:
                    cg[x] -= 1
                    if h9_cond_13(*cg):
                        ok_p = True
                        break
                    cg[x] += 1
            if ok_p:
                break
        if ok_p:
            c2_orbs_14.append(canon)
    c2_orbs_14.sort(key=lambda c: (max(c), -sum(1 for x in c if x > 0), tuple(sorted(c, reverse=True)), c))
    rmap14 = {}
    for idx, canon in enumerate(c2_orbs_14):
        for g in G192:
            rmap14[tuple(canon[g[i]] for i in range(8))] = idx
    if len(c2_orbs_14) != 145 or len(rmap14) != 18004:
        fail(f"Expected 145 N=18 Case-2 orbits (18,004 lookup tuples), got {len(c2_orbs_14)} ({len(rmap14)})")
    _N18_C2_ORBS[:] = c2_orbs_14
    _N18_RMAP14.clear()
    _N18_RMAP14.update(rmap14)
    c2_lists_18 = run_parallel_or_seq(_worker_n18_c2, list(range(145)), n_workers, chunksize=2)
    leaves18_c2 = [r for lst in c2_lists_18 for r in lst]
    if len(leaves18_c2) != 181:
        fail(f"Expected 181 N=18 Case-2 leaves, got {len(leaves18_c2)}")

    buckets18 = {}
    canon18 = []
    w18 = 0
    for r18 in leaves18_c1 + leaves18_c2:
        require_tournament_rows(r18, 18)
        sig = odd4_sig_18(r18)
        matched = False
        for rep_idx in buckets18.get(sig, ()):
            if find_switching_rev_iso_18(r18, canon18[rep_idx]) is not None:
                matched = True
                break
        if not matched:
            if find_switching_rev_iso_18(r18, r18) is None:
                fail("Identity 153-arc witness failed on new 18-rep")
            rep_idx = len(canon18)
            canon18.append(r18)
            buckets18.setdefault(sig, []).append(rep_idx)
        w18 += 1
    if w18 != 403 or len(canon18) != 61:
        fail(f"Expected 403/403 18-witnesses -> 61 classes, got {w18} -> {len(canon18)}")
    print(f"  3.1a-i PASS: 403/403 H_9^(14)-free 18-tournaments (153-arc witnesses) -> 61 classes ({fmt_elapsed_ns(time.monotonic_ns() - t0)})!", flush=True)

    # 3.1a-ii: Reconstruct all 166 H_10^(15)-free 19-tournaments -> 9 canonical 19-classes (166/166 171-arc witnesses!)
    t1 = time.monotonic_ns()
    _N19_CANON18[:] = canon18
    n19_lists = run_parallel_or_seq(_worker_n19_c1, list(range(61)), n_workers, chunksize=1)
    leaves19 = [r for lst in n19_lists for r in lst]
    if len(leaves19) != 166:
        fail(f"Expected 166 H_10^(15)-free 19-tournaments, got {len(leaves19)}")
    canon19 = []
    sigs19 = []
    w19 = 0
    for r19 in leaves19:
        require_tournament_rows(r19, 19)
        sig = switching_sig_19(r19)
        matched = False
        for rep, rsig in zip(canon19, sigs19):
            if sig == rsig and find_switching_rev_iso_19(r19, rep) is not None:
                matched = True
                break
        if not matched:
            if find_switching_rev_iso_19(r19, r19) is None:
                fail("Identity 171-arc witness failed on new 19-rep")
            canon19.append(r19)
            sigs19.append(sig)
        w19 += 1
    if w19 != 166 or len(canon19) != 9:
        fail(f"Expected 166/166 19-witnesses -> 9 classes, got {w19} -> {len(canon19)}")
    print(f"  3.1a-ii PASS: 166/166 H_10^(15)-free 19-tournaments (171-arc witnesses) -> 9 canonical classes ({fmt_elapsed_ns(time.monotonic_ns() - t1)})!", flush=True)

    # 3.1a-iii: Reconstruct all 651 H_{11}^{(16)}-free 20-tournaments -> 651/651 explicit 190-arc witnesses -> 67 canonical 20-classes
    t2 = time.monotonic_ns()
    _N20_CANON19[:] = canon19
    res20_c1 = run_parallel_or_seq(_worker_n20_134_c1_collect, list(range(9)), n_workers, chunksize=1)
    leaves20_c1 = [r for sub in res20_c1 for r in sub]
    if len(leaves20_c1) != 70:
        fail(f"Expected 70 N=20 Case-1 leaves, got {len(leaves20_c1)}")
    orbits20, rank_map20 = build_case2_orbits_n20_134()
    _N20_ORBITS[:] = orbits20
    _N20_RANKMAP.clear()
    _N20_RANKMAP.update(rank_map20)
    res20_c2 = run_parallel_or_seq(
        _worker_n20_134_c2_collect, list(range(len(orbits20) - 1, -1, -1)), n_workers, chunksize=1
    )
    leaves20_c2 = [r for sub in res20_c2 for r in sub]
    if len(leaves20_c2) != 581:
        fail(f"Expected 581 N=20 Case-2 leaves, got {len(leaves20_c2)}")

    canon20 = []
    sigs20 = []
    w20 = 0
    for r20 in leaves20_c1 + leaves20_c2:
        require_tournament_rows(r20, 20)
        sig = switching_sig_20(r20)
        matched = False
        for rep, rsig in zip(canon20, sigs20):
            if sig == rsig and find_switching_rev_iso_20(r20, rep) is not None:
                matched = True
                break
        if not matched:
            if find_switching_rev_iso_20(r20, r20) is None:
                fail("Identity 190-arc witness failed on new 20-rep")
            canon20.append(r20)
            sigs20.append(sig)
        w20 += 1
    if w20 != 651 or len(canon20) != 67:
        fail(f"Expected 651/651 20-witnesses -> 67 classes, got {w20} -> {len(canon20)}")
    print(
        f"  3.1a-iii PASS: 651/651 H_{{11}}^{{(16)}}-free 20-tournaments (70 C1 + 581 C2, 190-arc witnesses) -> "
        f"67 canonical 20-classes ({fmt_elapsed_ns(time.monotonic_ns() - t2)})!",
        flush=True,
    )

    # 3.1a-iv: Soundness cross-check of Case-1 hot4 + fast3 prefilter on 500 random 1-extensions
    rng = random.Random(2114421)
    rep_chk = canon20[0]
    hot4_chk = []
    for a in range(20):
        ra = rep_chk[a]
        for b in range(a + 1, 20):
            rb = rep_chk[b]
            dab = ra ^ rb
            for c in range(b + 1, 20):
                rc = rep_chk[c]
                dac = ra ^ rc
                for d in range(c + 1, 20):
                    rd = rep_chk[d]
                    dad = ra ^ rd
                    m16 = ALL20 ^ ((1 << a) | (1 << b) | (1 << c) | (1 << d))
                    b0 = m16 & ~dab
                    b1 = m16 & dab
                    b00 = b0 & ~dac
                    b01 = b1 & ~dac
                    b10 = b0 & dac
                    b11 = b1 & dac
                    cnt = [
                        (b00 & ~dad).bit_count(), (b01 & ~dad).bit_count(),
                        (b10 & ~dad).bit_count(), (b11 & ~dad).bit_count(),
                        (b00 & dad).bit_count(), (b01 & dad).bit_count(),
                        (b10 & dad).bit_count(), (b11 & dad).bit_count(),
                    ]
                    if max(cnt) > 5:
                        continue
                    wcm = 0
                    for code in range(8):
                        cnt[code] += 1
                        if crit_543_17(*cnt):
                            wcm |= 1 << code
                        cnt[code] -= 1
                    if wcm:
                        hot4_chk.append((a, b, c, d, wcm))
    fast3_chk = []
    for a, b, c in FAST_TRI_20:
        ra = rep_chk[a]
        dab = ra ^ rep_chk[b]
        dac = ra ^ rep_chk[c]
        m17 = ALL20 ^ ((1 << a) | (1 << b) | (1 << c))
        b0 = m17 & ~dab
        b1 = m17 & dab
        fast3_chk.append((ra & m17, b0 & ~dac, b1 & ~dac, b0 & dac, b1 & dac))
    for _ in range(500):
        m = rng.randrange(1 << 19) << 1
        rej = False
        for a, b, c, d, wcm in hot4_chk:
            ma = (m >> a) & 1
            code = (ma ^ ((m >> b) & 1)) | ((ma ^ ((m >> c) & 1)) << 1) | ((ma ^ ((m >> d) & 1)) << 2)
            if (wcm >> code) & 1:
                rej = True
                break
        if not rej:
            for ram, b00, b01, b10, b11 in fast3_chk:
                dam = ram ^ m
                if crit_543_17(
                    (b00 & ~dam).bit_count(), (b01 & ~dam).bit_count(),
                    (b10 & ~dam).bit_count(), (b11 & ~dam).bit_count(),
                    (b00 & dam).bit_count(), (b01 & dam).bit_count(),
                    (b10 & dam).bit_count(), (b11 & dam).bit_count(),
                ):
                    rej = True
                    break
        if rej:
            r21 = [rep_chk[u] | ((((m >> u) & 1) ^ 1) << 20) for u in range(20)] + [m]
            if is_H12_144_free_21(r21):
                fail("Case-1 hot4+fast3 prefilter falsely rejected an H_{12}^{(17)}-free 1-extension!")

    # 2.1e: Exhaustive scan of all 67 * 2^19 = 35,127,296 1-extensions + direct 46x46 GF(32) certification
    t3 = time.monotonic_ns()
    _N21_CANON20[:] = canon20
    res_c1 = run_parallel_or_seq(_worker_n21_144_c1, list(range(67)), n_workers, chunksize=1)
    tot_c1 = 0
    hist_c1 = {}
    for _ridx, nl, h in sorted(res_c1):
        tot_c1 += nl
        for k, v in h.items():
            hist_c1[k] = hist_c1.get(k, 0) + v
    if tot_c1 != 786:
        fail(f"Expected 786 Case-1 leaves, got {tot_c1}")
    print(
        f"  3.1a-iv PASS: Scanned all 67 * 2^19 = 35,127,296 extensions -> 786/786 Case-1a records "
        f"DIRECTLY 46x46 GF(32)-CERTIFIED (pts={dict(sorted(hist_c1.items()))}, "
        f"{fmt_elapsed_ns(time.monotonic_ns() - t3)})!",
        flush=True,
    )
    return tot_c1, hist_c1


# =============================================================================
# Section 3.1b Helper: Inherited 278 Ranked Case-2 Orbits of N = 21, (14, 4) ->
#                      Uncapped AC-3 + MRV Backtracking -> Direct 46x46 GF(32) Certification
# =============================================================================
def _worker_n21_144_c2(orb_idx):
    c17 = _N21_ORBITS[orb_idx]
    rank_map = _N21_RANKMAP
    q_reps = q_canon_set(c17)
    atom_of = []
    atoms = [[] for _ in range(8)]
    for a in range(8):
        for _ in range(c17[a]):
            u = len(atom_of)
            atom_of.append(a)
            atoms[a].append(u)

    u_atom_opts = []
    for u in range(17):
        a = atom_of[u]
        ap = atoms[a]
        idx_u = ap.index(u)
        req1 = (1 << ap[idx_u + 1]) if idx_u + 1 < len(ap) else 0
        req0 = (1 << ap[idx_u - 1]) if idx_u - 1 >= 0 else 0
        opts_u = []
        for i in range(8):
            ai = atoms[i]
            if i != a:
                ci = len(ai)
                by_b = [[] for _ in range(ci + 1)]
                for sub in range(1 << ci):
                    m = 0
                    for j in range(ci):
                        if (sub >> j) & 1:
                            m |= 1 << ai[j]
                    by_b[sub.bit_count()].append(m)
                opts_u.append(by_b)
            else:
                ci = len(ai) - 1
                free_v = [v for v in ai if v != u and not (((req1 | req0) >> v) & 1)]
                nf = len(free_v)
                base_cnt = 1 if req1 else 0
                by_b = [[] for _ in range(ci + 1)]
                for sub in range(1 << nf):
                    m = req1
                    for j in range(nf):
                        if (sub >> j) & 1:
                            m |= 1 << free_v[j]
                    by_b[base_cnt + sub.bit_count()].append(m)
                opts_u.append(by_b)
        u_atom_opts.append(opts_u)

    q_rows_U = [0, 0, 0, 0]
    u_to_Q_bits = [0] * 17
    for u in range(17):
        a = atom_of[u]
        Lqu = (1, 1 ^ (a & 1), 1 ^ ((a >> 1) & 1), 1 ^ ((a >> 2) & 1))
        ub = 0
        for q in range(4):
            if Lqu[q]:
                q_rows_U[q] |= 1 << u
            else:
                ub |= 1 << (17 + q)
        u_to_Q_bits[u] = ub

    all_bs_by_atom = {}
    for a in range(8):
        if c17[a] == 0:
            continue
        c16 = list(c17)
        c16[a] -= 1
        all_bs_by_atom[a] = list(itertools.product(*(range(c16[i] + 1) for i in range(8))))

    total_nodes = 0
    total_leaves = 0
    hist = {}

    for _qrep, qmat in q_reps:
        surv_b = {}
        dead = False
        for a in range(8):
            if c17[a] == 0:
                continue
            c16 = list(c17)
            c16[a] -= 1
            Lqu = (1, 1 ^ (a & 1), 1 ^ ((a >> 1) & 1), 1 ^ ((a >> 2) & 1))
            maps_q = []
            for q_out in range(4):
                rp, o1, o2 = [q for q in range(4) if q != q_out]
                lr = qmat[rp][q_out]
                qp = (lr ^ qmat[o1][q_out]) | ((lr ^ qmat[o2][q_out]) << 1) | ((lr ^ (1 ^ Lqu[q_out])) << 2)
                m0 = [0] * 8
                m1 = [0] * 8
                for i in range(8):
                    Lqi = (1, 1 ^ (i & 1), 1 ^ ((i >> 1) & 1), 1 ^ ((i >> 2) & 1))
                    lri = Lqi[rp]
                    cb = (lri ^ Lqi[o1]) | ((lri ^ Lqi[o2]) << 1)
                    m0[i] = cb | ((lri ^ 0) << 2)
                    m1[i] = cb | ((lri ^ 1) << 2)
                maps_q.append((qp, m0, m1))
            ok_bs = []
            for bs in all_bs_by_atom[a]:
                bad = False
                for qp, m0, m1 in maps_q:
                    nc = [0] * 8
                    nc[qp] += 1
                    for i in range(8):
                        ci = c16[i]
                        if ci == 0:
                            continue
                        bi = bs[i]
                        if ci - bi:
                            nc[m0[i]] += ci - bi
                        if bi:
                            nc[m1[i]] += bi
                    if crit_543_17(*nc):
                        bad = True
                        break
                    rk = rank_map.get(tuple(nc))
                    if rk is not None and rk < orb_idx:
                        bad = True
                        break
                if not bad:
                    ok_bs.append(bs)
            if not ok_bs:
                dead = True
                break
            surv_b[a] = ok_bs
        if dead:
            continue

        doms = []
        for u in range(17):
            a = atom_of[u]
            atom_opts = u_atom_opts[u]
            qb = u_to_Q_bits[u]
            dom = []
            for bs in surv_b[a]:
                lists = [atom_opts[i][bs[i]] for i in range(8)]
                if any(not lst for lst in lists):
                    continue
                for tup in itertools.product(*lists):
                    m = qb
                    for x in tup:
                        m |= x
                    dom.append(m)
            if not dom:
                dead = True
                break
            doms.append(dom)
        if dead:
            continue

        q_rows21 = []
        for q in range(4):
            m = q_rows_U[q]
            for q2 in range(4):
                if qmat[q][q2]:
                    m |= 1 << (17 + q2)
            q_rows21.append(m)

        q2_pre = []
        for q1 in range(4):
            for q2 in range(q1 + 1, 4):
                base = ALL21 ^ ((1 << (17 + q1)) | (1 << (17 + q2)))
                r0 = q_rows21[q1]
                d1 = r0 ^ q_rows21[q2]
                q2_pre.append((r0, base & ~d1, base & d1))

        def pair_ok(u, ru, v, rv):
            if ((ru >> v) & 1) == ((rv >> u) & 1):
                return False
            keep = ALL21 ^ ((1 << u) | (1 << v))
            for r0, a0, a1 in q2_pre:
                d2 = r0 ^ ru
                d3 = r0 ^ rv
                b00 = (a0 & ~d2) & keep
                b10 = (a1 & ~d2) & keep
                b01 = (a0 & d2) & keep
                b11 = (a1 & d2) & keep
                c0 = (b00 & ~d3).bit_count()
                c1 = (b10 & ~d3).bit_count()
                c2 = (b01 & ~d3).bit_count()
                c3 = (b11 & ~d3).bit_count()
                c4 = (b00 & d3).bit_count()
                c5 = (b10 & d3).bit_count()
                c6 = (b01 & d3).bit_count()
                c7 = (b11 & d3).bit_count()
                if crit_543_17(c0, c1, c2, c3, c4, c5, c6, c7):
                    return False
                if orb_idx > 0:
                    rk = rank_map.get((c0, c1, c2, c3, c4, c5, c6, c7))
                    if rk is not None and rk < orb_idx:
                        return False
            return True

        for _rd in range(2):
            changed = False
            for u in range(17):
                du = doms[u]
                for v in range(u + 1, 17):
                    dv = doms[v]
                    if len(du) * len(dv) > 25000:
                        continue
                    ndu = []
                    sup_v = [False] * len(dv)
                    for ru in du:
                        b_uv = (ru >> v) & 1
                        found = False
                        for iv, rv in enumerate(dv):
                            if ((rv >> u) & 1) == b_uv:
                                continue
                            if pair_ok(u, ru, v, rv):
                                found = True
                                sup_v[iv] = True
                                break
                        if found:
                            ndu.append(ru)
                    if not ndu:
                        dead = True
                        break
                    ndv = []
                    for iv, rv in enumerate(dv):
                        if sup_v[iv]:
                            ndv.append(rv)
                            continue
                        b_vu = (rv >> u) & 1
                        for ru in ndu:
                            if ((ru >> v) & 1) == b_vu:
                                continue
                            if pair_ok(u, ru, v, rv):
                                ndv.append(rv)
                                break
                    if not ndv:
                        dead = True
                        break
                    if len(ndu) < len(du):
                        doms[u] = ndu
                        du = ndu
                        changed = True
                    if len(ndv) < len(dv):
                        doms[v] = ndv
                        changed = True
                if dead:
                    break
            if dead or not changed:
                break
        if dead:
            continue

        assigned = [None] * 17
        assigned_list = []

        def triple_ok(u, ru, v, rv, w, rw):
            keep = ALL21 ^ ((1 << u) | (1 << v) | (1 << w))
            d2 = ru ^ rv
            d3 = ru ^ rw
            for q1 in range(4):
                exc = keep ^ (1 << (17 + q1))
                d1 = ru ^ q_rows21[q1]
                a0 = exc & ~d1
                a1 = exc & d1
                b00 = a0 & ~d2
                b01 = a0 & d2
                b10 = a1 & ~d2
                b11 = a1 & d2
                c0 = (b00 & ~d3).bit_count()
                c1 = (b10 & ~d3).bit_count()
                c2 = (b01 & ~d3).bit_count()
                c3 = (b11 & ~d3).bit_count()
                c4 = (b00 & d3).bit_count()
                c5 = (b10 & d3).bit_count()
                c6 = (b01 & d3).bit_count()
                c7 = (b11 & d3).bit_count()
                if crit_543_17(c0, c1, c2, c3, c4, c5, c6, c7):
                    return False
                if orb_idx > 0:
                    rk = rank_map.get((c0, c1, c2, c3, c4, c5, c6, c7))
                    if rk is not None and rk < orb_idx:
                        return False
            return True

        def mrv(cur_doms, depth):
            nonlocal total_nodes, total_leaves
            if depth == 17:
                rows21 = assigned + q_rows21
                if is_H12_144_free_21(rows21):
                    ps_idx = certify_leaf_46_gf32_strict(rows21)
                    hist[ps_idx] = hist.get(ps_idx, 0) + 1
                    total_leaves += 1
                return
            best_u = -1
            best_len = 10**9
            for u in range(17):
                if assigned[u] is None:
                    l = len(cur_doms[u])
                    if l == 0:
                        return
                    if l < best_len:
                        best_len = l
                        best_u = u
            total_nodes += 1
            for ru in cur_doms[best_u]:
                ok3 = True
                n_as = len(assigned_list)
                for i1 in range(n_as):
                    v1, r1 = assigned_list[i1]
                    for i2 in range(i1 + 1, n_as):
                        v2, r2 = assigned_list[i2]
                        if not triple_ok(best_u, ru, v1, r1, v2, r2):
                            ok3 = False
                            break
                    if not ok3:
                        break
                if not ok3:
                    continue
                nxt_doms = cur_doms[:]
                dead_b = False
                for v in range(17):
                    if assigned[v] is None and v != best_u:
                        b_uv = (ru >> v) & 1
                        nv = [rv for rv in cur_doms[v] if (((rv >> best_u) & 1) != b_uv) and pair_ok(best_u, ru, v, rv)]
                        if not nv:
                            dead_b = True
                            break
                        nxt_doms[v] = nv
                if not dead_b:
                    assigned[best_u] = ru
                    assigned_list.append((best_u, ru))
                    mrv(nxt_doms, depth + 1)
                    assigned_list.pop()
                    assigned[best_u] = None

        mrv(doms, 0)

    return orb_idx, total_nodes, total_leaves, hist



# =============================================================================
# Section 0.1: Dual Bridge Invariance (46x46 N^{(1)} & 48x48 N^{(g_1,g_2,g_3)})
# =============================================================================
def _vand_gf16(arr):
    p = 1
    n = len(arr)
    for i in range(n):
        ai = arr[i]
        for j in range(i + 1, n):
            p = gf16_mul(p, ai ^ arr[j])
    return p


def build_N46_21_gf16(L, ws):
    """Build 46x46 single-bordered N^{(1)}_{21, L} on P_{14, 2} + K e_1 (g_1 = 1) over GF(2^16)."""
    lam = lagrange_weights_gf16(ws)
    wp = [[1] for _ in range(21)]
    for u in range(21):
        for _ in range(16):
            wp[u].append(gf16_mul(wp[u][-1], ws[u]))
    pairs = [(i, j) for i in range(15) for j in range(3)]  # 45
    M = [[0] * 46 for _ in range(46)]
    for u in range(21):
        for v in range(21):
            if L[u][v] == 0:
                continue
            d = ws[u] ^ ws[v]
            d2 = gf16_mul(d, d)
            d3 = gf16_mul(d2, d)
            ll = gf16_mul(lam[u], lam[v])
            wt2 = gf16_mul(ll, d2)
            wt3 = gf16_mul(ll, d3)
            for ri, (i1, j1) in enumerate(pairs):
                f_uv = gf16_mul(wp[u][i1], wp[v][j1])
                v3 = gf16_mul(wt3, f_uv)
                Mr = M[ri]
                for ci, (i2, j2) in enumerate(pairs):
                    Mr[ci] ^= gf16_mul(v3, gf16_mul(wp[v][i2], wp[u][j2]))
                v2 = gf16_mul(wt2, f_uv)
                Mr[45] ^= v2
                M[45][ri] ^= v2
    return M


def build_N48_21_gf16(L, ws):
    """Build 48x48 triple-bordered N^{(g_1, g_2, g_3)}_{21, L} on P_{14, 2} + K^3 over GF(2^16),
    with g_k(X, Y) = prod_{l != k}(X + w_{a_l}) * Y^3 for a_1=18, a_2=19, a_3=20."""
    lam = lagrange_weights_gf16(ws)
    wp = [[1] for _ in range(21)]
    for u in range(21):
        for _ in range(16):
            wp[u].append(gf16_mul(wp[u][-1], ws[u]))
    pairs = [(i, j) for i in range(15) for j in range(3)]  # 45
    a1, a2, a3 = 18, 19, 20
    M = [[0] * 48 for _ in range(48)]
    for u in range(21):
        for v in range(21):
            if L[u][v] == 0:
                continue
            d = ws[u] ^ ws[v]
            d2 = gf16_mul(d, d)
            d3 = gf16_mul(d2, d)
            ll = gf16_mul(lam[u], lam[v])
            wt2 = gf16_mul(ll, d2)
            wt3 = gf16_mul(ll, d3)
            wu3 = wp[u][3]
            g_vals = (
                gf16_mul(gf16_mul(ws[v] ^ ws[a2], ws[v] ^ ws[a3]), wu3),
                gf16_mul(gf16_mul(ws[v] ^ ws[a1], ws[v] ^ ws[a3]), wu3),
                gf16_mul(gf16_mul(ws[v] ^ ws[a1], ws[v] ^ ws[a2]), wu3),
            )
            wt2_g = (gf16_mul(wt2, g_vals[0]), gf16_mul(wt2, g_vals[1]), gf16_mul(wt2, g_vals[2]))
            for ri, (i1, j1) in enumerate(pairs):
                f_uv = gf16_mul(wp[u][i1], wp[v][j1])
                v3 = gf16_mul(wt3, f_uv)
                Mr = M[ri]
                for ci, (i2, j2) in enumerate(pairs):
                    Mr[ci] ^= gf16_mul(v3, gf16_mul(wp[v][i2], wp[u][j2]))
                for k in range(3):
                    vk = gf16_mul(wt2_g[k], f_uv)
                    Mr[45 + k] ^= vk
                    M[45 + k][ri] ^= vk
    return M


def run_section_0_bridge():
    """Verify Lemma 0.1: BOTH 46x46 N^{(1)}_{21, L} AND 48x48 N^{(g_1, g_2, g_3)}_{21, L}
    are alternating (zero diagonal, symmetric), nonsingular, and entry-for-entry Seidel-switching
    & global arc-reversal invariant."""
    rng = random.Random(2115301)
    ws = sample_range_int(rng, 1, 65536, 21)
    for trial in range(3):
        L = [[0] * 21 for _ in range(21)]
        for i in range(21):
            for j in range(i + 1, 21):
                if rng.randrange(2):
                    L[i][j] = 1
                else:
                    L[j][i] = 1
        sw = rng.randrange(1, 1 << 21)
        L_sw = [[0] * 21 for _ in range(21)]
        for i in range(21):
            si = (sw >> i) & 1
            for j in range(21):
                if i != j:
                    L_sw[i][j] = L[i][j] ^ si ^ ((sw >> j) & 1)
        L_rev = [[(1 ^ L[i][j]) if i != j else 0 for j in range(21)] for i in range(21)]

        N46 = build_N46_21_gf16(L, ws)
        for r in range(46):
            if N46[r][r] != 0:
                fail(f"Nonzero diagonal at {r} in N46")
            for c in range(r + 1, 46):
                if N46[r][c] != N46[c][r]:
                    fail(f"Asymmetry at ({r},{c}) in N46")
        if gf16_det(N46) == 0:
            fail(f"Unexpected singular N46 on trial {trial}")
        if build_N46_21_gf16(L_sw, ws) != N46 or build_N46_21_gf16(L_rev, ws) != N46:
            fail(f"N46 invariance failed on trial {trial}")

        N48 = build_N48_21_gf16(L, ws)
        for r in range(48):
            if N48[r][r] != 0:
                fail(f"Nonzero diagonal at {r} in N48")
            for c in range(r + 1, 48):
                if N48[r][c] != N48[c][r]:
                    fail(f"Asymmetry at ({r},{c}) in N48")
        if gf16_det(N48) == 0:
            fail(f"Unexpected singular N48 on trial {trial}")
        if build_N48_21_gf16(L_sw, ws) != N48 or build_N48_21_gf16(L_rev, ws) != N48:
            fail(f"N48 invariance failed on trial {trial}")
    print(
        "  0.1 PASS: Both 46x46 N^{(1)}_{21,L} & 48x48 N^{(g_1,g_2,g_3)}_{21,L} alternating, "
        "nonsingular, Seidel-switching & arc-reversal invariant (3/3 trials)!",
        flush=True,
    )


# =============================================================================
# Section 1: Engine A — 46x46 Two-Scale 3-Coalesce + 1-Peel (N = 21 -> 16)
# =============================================================================
FLATS2_V_C0 = []
FLATS2_V_NC0 = []
FLATS2_NV_C0 = []
FLATS2_NV_NC0 = []
_seen_f2 = set()
for _x0 in range(16):
    for _d1 in range(1, 16):
        for _d2 in range(_d1 + 1, 16):
            if (_d1 ^ _d2) == 0:
                continue
            _F = tuple(sorted((_x0, _x0 ^ _d1, _x0 ^ _d2, _x0 ^ _d1 ^ _d2)))
            if _F in _seen_f2:
                continue
            _seen_f2.add(_F)
            _dirs = {_F[0] ^ _F[1], _F[0] ^ _F[2], _F[0] ^ _F[3]}
            _has_e4 = 8 in _dirs
            _const_b0 = len({_x & 1 for _x in _F}) == 1
            if _has_e4 and _const_b0:
                FLATS2_V_C0.append(_F)
            elif _has_e4:
                FLATS2_V_NC0.append(_F)
            elif _const_b0:
                FLATS2_NV_C0.append(_F)
            else:
                FLATS2_NV_NC0.append(_F)
FLATS2_V_C0 = tuple(FLATS2_V_C0)
FLATS2_V_NC0 = tuple(FLATS2_V_NC0)
FLATS2_NV_C0 = tuple(FLATS2_NV_C0)
FLATS2_NV_NC0 = tuple(FLATS2_NV_NC0)
HPLANES_16 = tuple(tuple(x for x in range(16) if (x & a).bit_count() & 1) for a in range(1, 16))
B0_EVEN_16 = tuple(x for x in range(16) if (x & 1) == 0)
B0_ODD_16 = tuple(x for x in range(16) if (x & 1) == 1)

P5_INFO = []
for _p_idx in range(5):
    _Q4 = [i for i in range(5) if i != _p_idx]
    _r_p, _a1_p, _a2_p, _a3_p = _Q4
    _mp = [0] * 16
    for _x in range(16):
        _vals = (0, _x & 1, (_x >> 1) & 1, (_x >> 2) & 1, (_x >> 3) & 1)
        _vr = _vals[_r_p]
        _nx = (
            (_vals[_a1_p] ^ _vr)
            | ((_vals[_a2_p] ^ _vr) << 1)
            | ((_vals[_a3_p] ^ _vr) << 2)
            | ((_vals[_p_idx] ^ _vr) << 3)
        )
        _mp[_nx] = _x
    P5_INFO.append(tuple(_mp))
P5_INFO = tuple(P5_INFO)

Q6_MAPS = []
for _i1 in range(4):
    for _i2 in range(_i1 + 1, 4):
        _rem = [q for q in range(4) if q != _i1 and q != _i2]
        _mp = [0] * 16
        for _x in range(16):
            _vals = (0, _x & 1, (_x >> 1) & 1, (_x >> 2) & 1)
            _vr = _vals[_i1]
            _nx = (
                (_vals[_i2] ^ _vr)
                | ((_vals[_rem[0]] ^ _vr) << 1)
                | ((_vals[_rem[1]] ^ _vr) << 2)
                | (_x & 8)
            )
            _mp[_nx] = _x
        Q6_MAPS.append(tuple(_mp))
Q6_MAPS = tuple(Q6_MAPS)


def crit_4332_16_fixed(c):
    """Exact zero-slack Edmonds M_{aff(F_2^4)}^{v 2} v M_{aff(F_2^3)} v M_{T_1} criterion on 16 vertices."""
    for x in c:
        if x > 4:
            return False
    for x in range(8):
        if c[x] + c[x ^ 8] > 6:
            return False
    for idxs in (B0_EVEN_16, B0_ODD_16):
        for i in range(8):
            ci = c[idxs[i]]
            for j in range(i + 1, 8):
                if ci + c[idxs[j]] > 7:
                    return False
    for F in FLATS2_V_C0:
        if c[F[0]] + c[F[1]] + c[F[2]] + c[F[3]] > 9:
            return False
    for F in FLATS2_V_NC0:
        if c[F[0]] + c[F[1]] + c[F[2]] + c[F[3]] > 10:
            return False
    for F in FLATS2_NV_C0:
        if c[F[0]] + c[F[1]] + c[F[2]] + c[F[3]] > 10:
            return False
    for F in FLATS2_NV_NC0:
        if c[F[0]] + c[F[1]] + c[F[2]] + c[F[3]] > 11:
            return False
    for a in range(1, 16):
        w = 0
        for x in HPLANES_16[a - 1]:
            w += c[x]
        if a == 1:
            if w < 4 or w > 12:
                return False
        elif a < 8:
            if w < 3 or w > 13:
                return False
        else:
            if w < 2 or w > 14:
                return False
    return True


def wins_any_30_fast(c):
    """Exact S_5-invariant Engine A criterion: at least one of the 30 = 5 x 6 roles (p, {r, a_1})
    satisfies crit_4332_16_fixed."""
    for x in c:
        if x > 4:
            return False
    for a in range(1, 16):
        w = 0
        for x in HPLANES_16[a - 1]:
            w += c[x]
        if w < 2 or w > 14:
            return False
    for mp5 in P5_INFO:
        c5 = [c[mp5[i]] for i in range(16)]
        ok_p = True
        for x in range(8):
            if c5[x] + c5[x ^ 8] > 6:
                ok_p = False
                break
        if not ok_p:
            continue
        qws = [0] * 8
        for a in range(1, 8):
            w = 0
            for x in HPLANES_16[a - 1]:
                w += c5[x]
            if w < 3 or w > 13:
                ok_p = False
                break
            qws[a] = w
        if not ok_p:
            continue
        for a_pair, qmp in zip((1, 2, 4, 3, 5, 6), Q6_MAPS):
            if qws[a_pair] < 4 or qws[a_pair] > 12:
                continue
            if crit_4332_16_fixed([c5[qmp[i]] for i in range(16)]):
                return True
    return False


def build_M46_engineA_gf16(L, ws18, al1, al2, al3):
    """46x46 coalesced limit matrix M^{(A)}_{46, L} on P_{11, 2} [36] + L_1..L_3 [9] + mu [1],
    for r=16, p=17, a_1=18, a_2=19, a_3=20, V_rem = 0..17."""
    r, a1, a2, a3 = 16, 18, 19, 20
    c1 = gf16_inv(gf16_mul(al1, gf16_mul(al1 ^ al2, al1 ^ al3)))
    c2 = gf16_inv(gf16_mul(al2, gf16_mul(al2 ^ al1, al2 ^ al3)))
    c3 = gf16_inv(gf16_mul(al3, gf16_mul(al3 ^ al1, al3 ^ al2)))
    if (c1 ^ c2 ^ c3) != gf16_inv(gf16_mul(al1, gf16_mul(al2, al3))):
        fail("Partial-fraction identity c1+c2+c3 = (al1*al2*al3)^{-1} failed")
    cs = (c1, c2, c3)
    lam18 = lagrange_weights_gf16(ws18)
    wp18 = [[1] for _ in range(18)]
    for u in range(18):
        for _ in range(15):
            wp18[u].append(gf16_mul(wp18[u][-1], ws18[u]))
    B36 = build_B3_gf16(18, 11, 2, L, ws18)
    MA = [row + [0] * 10 for row in B36] + [[0] * 46 for _ in range(10)]
    for k, ak in enumerate((a1, a2, a3)):
        Tk = [u for u in range(18) if u != r and L[u][ak] != L[u][r]]
        for u in Tk:
            d = ws18[u] ^ ws18[r]
            d2 = gf16_mul(d, d)
            d3 = gf16_mul(d2, d)
            b3 = gf16_mul(lam18[u], d3)
            b2 = gf16_mul(cs[k], gf16_mul(lam18[u], d2))
            for i1 in range(12):
                for j1 in range(3):
                    r1 = i1 * 3 + j1
                    fu = gf16_mul(wp18[u][i1], wp18[r][j1])
                    for m in range(3):
                        val = gf16_mul(b3, gf16_mul(wp18[u][m], fu))
                        MA[r1][36 + 3 * k + m] ^= val
                        MA[36 + 3 * k + m][r1] ^= val
                    vmu = gf16_mul(b2, fu)
                    MA[r1][45] ^= vmu
                    MA[45][r1] ^= vmu
    return MA


def check_engineA_lemma_1_1_and_1_2(L, ws16, wr0, wp0, al1, al2, al3, ar, ap, rp=8):
    r, p, a1, a2, a3 = 16, 17, 18, 19, 20
    ws18 = ws16 + [wr0, wp0]
    lam18 = lagrange_weights_gf16(ws18)
    MA = build_M46_engineA_gf16(L, ws18, al1, al2, al3)
    dMA = gf16_det(MA)
    if dMA == 0:
        fail("Engine A test matrix M^{(A)}_{46,L} is unexpectedly singular")

    # Lemma 1.1: Strict precision-tracked Laurent check of 3-Coalesce (eps^{-42})
    we = [l_const(ws18[u], 0) for u in range(18)] + [
        l_add(l_const(ws18[r], 0), l_const(al1, 1)),
        l_add(l_const(ws18[r], 0), l_const(al2, 1)),
        l_add(l_const(ws18[r], 0), l_const(al3, 1)),
    ]
    lame = []
    for u in range(21):
        prod = l_const(1, 0)
        for v in range(21):
            if v != u:
                prod = l_mul(prod, l_add(we[u], we[v]), rp)
        lame.append(l_inv(prod, rp))
    wpe = [[l_const(1, 0)] for _ in range(21)]
    for u in range(21):
        for _ in range(15):
            wpe[u].append(l_mul(wpe[u][-1], we[u], rp))
    Qe = [
        l_mul(l_add(we[u], we[a1]), l_mul(l_add(we[u], we[a2]), l_add(we[u], we[a3]), rp), rp)
        for u in range(21)
    ]
    Fe = []
    for i in range(12):
        for j in range(3):
            mat = [[None] * 21 for _ in range(21)]
            for u in range(21):
                if Qe[u] is None:
                    continue
                xu = l_mul(Qe[u], wpe[u][i], rp)
                for v in range(21):
                    mat[u][v] = l_mul(xu, wpe[v][j], rp)
            Fe.append(mat)
    for o1, o2 in ((a2, a3), (a1, a3), (a1, a2)):
        for m in range(3):
            mat = [[None] * 21 for _ in range(21)]
            for u in range(21):
                xu = l_mul(l_const(1, 1), l_mul(l_add(we[u], we[o1]), l_add(we[u], we[o2]), rp), rp)
                if xu is None:
                    continue
                for v in range(21):
                    mat[u][v] = l_mul(xu, wpe[v][m], rp)
            Fe.append(mat)

    Ne = [[None] * 46 for _ in range(46)]
    for u in range(21):
        for v in range(21):
            if L[u][v] == 0:
                continue
            d = l_add(we[u], we[v])
            d2 = l_mul(d, d, rp)
            d3 = l_mul(d2, d, rp)
            ll = l_mul(lame[u], lame[v], rp)
            b3 = l_mul(ll, d3, rp)
            b2 = l_mul(l_const(1, 3), l_mul(ll, d2, rp), rp)
            for a in range(45):
                fa = Fe[a][u][v]
                if fa is None:
                    continue
                ba = l_mul(b3, fa, rp)
                for b in range(a + 1, 45):
                    fb = Fe[b][v][u]
                    if fb is not None:
                        Ne[a][b] = l_add(Ne[a][b], l_mul(ba, fb, rp))
                Ne[a][45] = l_add(Ne[a][45], l_mul(b2, fa, rp))
    for i in range(46):
        for j in range(i + 1, 46):
            if Ne[i][j] is not None:
                Ne[j][i] = Ne[i][j]
    min_v1 = 999
    N0 = [[0] * 46 for _ in range(46)]
    for i in range(46):
        for j in range(46):
            x = Ne[i][j]
            if x is None:
                continue
            if x[0] == "ZERO_O":
                if x[1] <= 0:
                    fail(f"Engine A Lemma 1.1 precision loss at ({i},{j}): {x}")
                continue
            if x[0] < min_v1:
                min_v1 = x[0]
            if x[0] == 0:
                N0[i][j] = x[1][0]
    if min_v1 != 0:
        fail(f"Engine A Lemma 1.1 unexpected min valuation {min_v1}")
    dN0 = gf16_det(N0)
    pred1 = gf16_mul(
        gf16_mul(gf16_pow(lam18[r], 20), gf16_inv(gf16_pow(gf16_mul(al1, gf16_mul(al2, al3)), 6))),
        dMA,
    )
    if dN0 == 0 or dN0 != pred1:
        fail(f"Engine A Lemma 1.1 mismatch: dN0={dN0} vs pred={pred1}")

    # Lemma 1.2: Strict precision-tracked Laurent check of two-scale 1-Peel (w_r = ar t^{-2}, w_p = ap t^{-1})
    c1 = gf16_inv(gf16_mul(al1, gf16_mul(al1 ^ al2, al1 ^ al3)))
    c2 = gf16_inv(gf16_mul(al2, gf16_mul(al2 ^ al1, al2 ^ al3)))
    c3 = gf16_inv(gf16_mul(al3, gf16_mul(al3 ^ al1, al3 ^ al2)))
    cs = (c1, c2, c3)
    wt = [l_const(ws16[u], 0) for u in range(16)] + [l_const(ar, -2), l_const(ap, -1)]
    lamt = []
    for u in range(18):
        prod = l_const(1, 0)
        for v in range(18):
            if v != u:
                prod = l_mul(prod, l_add(wt[u], wt[v]), rp)
        lamt.append(l_inv(prod, rp))
    wpt = [[l_const(1, 0)] for _ in range(18)]
    for u in range(18):
        for _ in range(15):
            wpt[u].append(l_mul(wpt[u][-1], wt[u], rp))
    Ft = []
    for i in range(11):
        for j in range(2):
            mat = [[None] * 18 for _ in range(18)]
            for u in range(18):
                xu = l_mul(l_add(wt[u], wt[p]), wpt[u][i], rp)
                if xu is None:
                    continue
                for v in range(18):
                    yv = l_mul(l_add(wt[v], wt[r]), wpt[v][j], rp)
                    if yv is not None:
                        mat[u][v] = l_mul(xu, yv, rp)
            Ft.append(mat)
    for i in range(12):
        mat = [[None] * 18 for _ in range(18)]
        for u in range(18):
            for v in range(18):
                mat[u][v] = l_mul(wpt[u][i], wpt[v][2], rp)
        Ft.append(mat)
    for j in range(2):
        mat = [[None] * 18 for _ in range(18)]
        for u in range(18):
            for v in range(18):
                yv = l_mul(l_add(wt[v], wt[r]), wpt[v][j], rp)
                if yv is not None:
                    mat[u][v] = l_mul(wpt[u][11], yv, rp)
        Ft.append(mat)

    scales = [0] * 22 + [-2] * 12 + [-1] * 2 + [9] * 9 + [1] * 1
    Mt = [[None] * 46 for _ in range(46)]
    for u in range(18):
        for v in range(18):
            if L[u][v] == 0:
                continue
            d = l_add(wt[u], wt[v])
            b3 = l_mul(l_mul(lamt[u], lamt[v], rp), l_mul(d, l_mul(d, d, rp), rp), rp)
            for a in range(36):
                fa = Ft[a][u][v]
                if fa is None:
                    continue
                ba = l_mul(b3, fa, rp)
                for b in range(a + 1, 36):
                    fb = Ft[b][v][u]
                    if fb is not None:
                        Mt[a][b] = l_add(Mt[a][b], l_mul(ba, fb, rp))
    for a in range(36):
        for b in range(a + 1, 36):
            Mt[b][a] = Mt[a][b]

    wr_inv = l_inv(wt[r], rp)
    wr_inv2 = l_mul(wr_inv, wr_inv, rp)
    wr_inv3 = l_mul(wr_inv2, wr_inv, rp)
    wr_invs = (wr_inv, wr_inv2, wr_inv3)
    for k, ak in enumerate((a1, a2, a3)):
        Tk = [u for u in range(18) if u != r and L[u][ak] != L[u][r]]
        ck_l = l_const(cs[k], 0)
        for u in Tk:
            d = l_add(wt[u], wt[r])
            d2 = l_mul(d, d, rp)
            d3 = l_mul(d2, d, rp)
            b3 = l_mul(lamt[u], d3, rp)
            bm_tele = l_mul(ck_l, l_mul(lamt[u], l_mul(d2, l_mul(wr_inv3, wpt[u][3], rp), rp), rp), rp)
            # Independently verify telescoping identity: d^2 + d^3*(wr^-1 + wr^-2 wu + wr^-3 wu^2) == d^2 * wr^-3 * wu^3
            poly_s = l_add(wr_invs[0], l_add(l_mul(wr_invs[1], wpt[u][1], rp), l_mul(wr_invs[2], wpt[u][2], rp)))
            bm_raw = l_mul(ck_l, l_mul(lamt[u], l_add(d2, l_mul(d3, poly_s, rp)), rp), rp)
            diff_bm = l_add(bm_tele, bm_raw)
            if diff_bm is not None:
                if diff_bm[0] != "ZERO_O" or diff_bm[1] <= 4:
                    fail(f"Telescoping identity failed for u={u}: {diff_bm}")
            for a in range(36):
                fa = Ft[a][u][r]
                if fa is None:
                    continue
                for m in range(3):
                    val = l_mul(b3, l_mul(wpt[u][m], fa, rp), rp)
                    Mt[a][36 + 3 * k + m] = l_add(Mt[a][36 + 3 * k + m], val)
                    Mt[36 + 3 * k + m][a] = Mt[a][36 + 3 * k + m]
                vmu = l_mul(bm_tele, fa, rp)
                Mt[a][45] = l_add(Mt[a][45], vmu)
                Mt[45][a] = Mt[a][45]

    min_v2 = 999
    M0 = [[0] * 46 for _ in range(46)]
    for i in range(46):
        for j in range(46):
            x = Mt[i][j]
            if x is None:
                continue
            sc = scales[i] + scales[j]
            if x[0] == "ZERO_O":
                if x[1] + sc <= 0:
                    fail(f"Engine A Lemma 1.2 precision loss at ({i},{j}): {x}, sc={sc}")
                continue
            v = x[0] + sc
            if v < min_v2:
                min_v2 = v
            if v == 0:
                M0[i][j] = x[1][0]
    if min_v2 != 0:
        fail(f"Engine A Lemma 1.2 unexpected min valuation {min_v2}")
    dM0 = gf16_det(M0)

    dB22 = gf16_det(build_B3_gf16(16, 10, 1, L, ws16))
    lam16 = lagrange_weights_gf16(ws16)
    wp16 = [[1] for _ in range(16)]
    for u in range(16):
        for _ in range(16):
            wp16[u].append(gf16_mul(wp16[u][-1], ws16[u]))
    T1 = [u for u in range(16) if L[u][a1] != L[u][r]]
    T2 = [u for u in range(16) if L[u][a2] != L[u][r]]
    T3 = [u for u in range(16) if L[u][a3] != L[u][r]]
    Tp = [u for u in range(16) if L[u][p] != L[u][r]]
    H12 = [[0] * 12 for _ in range(12)]
    for i in range(12):
        for k, Tk in enumerate((T1, T2, T3)):
            for m in range(3):
                s = 0
                for u in Tk:
                    s ^= gf16_mul(lam16[u], wp16[u][i + m])
                H12[i][3 * k + m] = s
        for m in range(2):
            sp = 0
            for u in Tp:
                sp ^= gf16_mul(lam16[u], wp16[u][i + m])
            H12[i][9 + m] = sp
        smu = 0
        for k, Tk in enumerate((T1, T2, T3)):
            s = 0
            for u in Tk:
                s ^= gf16_mul(lam16[u], wp16[u][i + 3])
            smu ^= gf16_mul(cs[k], s)
        H12[i][11] = smu
    dH12 = gf16_det(H12)
    pred2 = gf16_mul(
        gf16_mul(dB22, gf16_mul(dH12, dH12)),
        gf16_mul(gf16_pow(ar, 68), gf16_inv(gf16_pow(ap, 24))),
    )
    if dM0 == 0 or dM0 != pred2:
        fail(f"Engine A Lemma 1.2 mismatch: dM0={dM0} vs pred={pred2}")
    return dN0, dM0


def is_aff_base_5_f2_4(quin):
    p0 = quin[0]
    basis = []
    for p in quin[1:]:
        v = p ^ p0
        for b in basis:
            if (v ^ b) < v:
                v ^= b
        if v == 0:
            return False
        basis.append(v)
        basis.sort(reverse=True)
    return True


def _aff_rank_pts(pts):
    if not pts:
        return 0
    p0 = pts[0]
    basis = []
    for p in pts[1:]:
        v = p ^ p0
        for b in basis:
            if (v ^ b) < v:
                v ^= b
        if v:
            basis.append(v)
            basis.sort(reverse=True)
    return len(basis) + 1


def run_section_1():
    print("\n=== Section 1: Engine A (46x46 Two-Scale 3-Coalesce + 1-Peel N=21->16 & Zero-Slack H_12^{(4,3,3,2)}) ===")
    t0 = time.monotonic_ns()
    rng = random.Random(2115310)

    # 1.1: Lemmas 1.1 & 1.2 on 2 random 21-tournaments with winning Engine A fixed-order H_12
    vals_11 = []
    vals_12 = []
    for _trial in range(2):
        while True:
            L = [[0] * 21 for _ in range(21)]
            for i in range(21):
                for j in range(i + 1, 21):
                    if rng.randrange(2):
                        L[i][j] = 1
                    else:
                        L[j][i] = 1
            cnt = [0] * 16
            for u in range(16):
                code = (
                    (L[u][18] ^ L[u][16])
                    | ((L[u][19] ^ L[u][16]) << 1)
                    | ((L[u][20] ^ L[u][16]) << 2)
                    | ((L[u][17] ^ L[u][16]) << 3)
                )
                cnt[code] += 1
            if crit_4332_16_fixed(cnt):
                break
        ws18 = sample_range_int(rng, 1, 65536, 18)
        al1, al2, al3 = sample_range_int(rng, 1, 65536, 3)
        ar, ap = sample_range_int(rng, 1, 65536, 2)
        v11, v12 = check_engineA_lemma_1_1_and_1_2(L, ws18[:16], ws18[16], ws18[17], al1, al2, al3, ar, ap, rp=8)
        vals_11.append(hex(v11))
        vals_12.append(hex(v12))
    print(
        f"  1.1 PASS: Exact eps^{{-42}} 3-Coalesce ({vals_11}) & two-scale t^{{-28}} 1-Peel ({vals_12}) "
        f"onto B^{{(3)}}_{{16}}|_{{P_{{10,1}}}} verified bit-for-bit on 2/2 trials!",
        flush=True,
    )

    # 1.2a: Exhaustive check of ALL 4,368 5-subsets of F_2^4 (2,688 bases + 1,680 dependent)
    #       and ALL 70 4-subsets of F_2^3 (56 bases + 14 planes)
    y5 = sample_range_int(rng, 1, 65536, 5)
    lam5 = lagrange_weights_gf16(y5)
    v5_inv = gf16_inv(_vand_gf16(y5))
    n_b5 = 0
    n_d5 = 0
    for quin in itertools.combinations(range(16), 5):
        Ck = [[0] * 4 for _ in range(4)]
        for r in range(4):
            for c in range(4):
                s = 0
                for j, pt in enumerate(quin):
                    if (pt >> c) & 1:
                        s ^= gf16_mul(lam5[j], gf16_pow(y5[j], r))
                Ck[r][c] = s
        dc = gf16_det(Ck)
        if is_aff_base_5_f2_4(quin):
            if dc != v5_inv:
                fail(f"det C^(5) mismatch on affine base {quin}")
            n_b5 += 1
        else:
            if dc != 0:
                fail(f"det C^(5) nonzero on dependent 5-subset {quin}")
            n_d5 += 1
    if n_b5 != 2688 or n_d5 != 1680:
        fail(f"Unexpected F_2^4 5-subset counts: {n_b5}, {n_d5}")

    y4 = sample_range_int(rng, 1, 65536, 4)
    lam4 = lagrange_weights_gf16(y4)
    v4_inv = gf16_inv(_vand_gf16(y4))
    n_b4 = 0
    n_p4 = 0
    for quad in itertools.combinations(range(8), 4):
        Ck = [[0] * 3 for _ in range(3)]
        for r in range(3):
            for c in range(3):
                s = 0
                for j, pt in enumerate(quad):
                    if (pt >> c) & 1:
                        s ^= gf16_mul(lam4[j], gf16_pow(y4[j], r))
                Ck[r][c] = s
        dc = gf16_det(Ck)
        if is_aff_base_4(quad):
            if dc != v4_inv:
                fail(f"det C^(4) mismatch on affine base {quad}")
            n_b4 += 1
        else:
            if dc != 0:
                fail(f"det C^(4) nonzero on plane {quad}")
            n_p4 += 1
    if n_b4 != 56 or n_p4 != 14:
        fail(f"Unexpected F_2^3 4-subset counts: {n_b4}, {n_p4}")

    # 1.2b: Exhaustive check of ALL 65,535 nonempty subsets S of F_2^4 -> exact 306 maximal flats of rho(S)
    rho_tab = [0] * 65536
    for m in range(1, 65536):
        pts = [x for x in range(16) if (m >> x) & 1]
        r4 = _aff_rank_pts(pts)
        r3 = _aff_rank_pts(list({x & 7 for x in pts}))
        r1 = len({x & 1 for x in pts})
        rho_tab[m] = 2 * r4 + r3 + r1
    if rho_tab[65535] != 16:
        fail(f"Unexpected total Edmonds rank {rho_tab[65535]}")
    max_flats = []
    for m in range(1, 65535):
        rm = rho_tab[m]
        is_max = True
        for x in range(16):
            if not ((m >> x) & 1) and rho_tab[m | (1 << x)] == rm:
                is_max = False
                break
        if is_max:
            pts = tuple(x for x in range(16) if (m >> x) & 1)
            max_flats.append((pts, rm))
    if len(max_flats) != 306:
        fail(f"Expected 306 maximal flats of rho on F_2^4, got {len(max_flats)}")
    # Verify exact classification of all 306 maximal flats against crit_4332_16_fixed
    flat_set = {
        (tuple(sorted(pts)), rm) for pts, rm in max_flats
    }
    expected_flats = set()
    for x in range(16):
        expected_flats.add(((x,), 4))
    for x in range(8):
        expected_flats.add(((x, x ^ 8), 6))
    for idxs in (B0_EVEN_16, B0_ODD_16):
        for i in range(8):
            for j in range(i + 1, 8):
                a, b = idxs[i], idxs[j]
                if (a ^ b) != 8:
                    expected_flats.add(((a, b), 7))
    for a in B0_EVEN_16:
        for b in B0_ODD_16:
            expected_flats.add((tuple(sorted((a, b))), 8))
    for F in FLATS2_V_C0:
        expected_flats.add((F, 9))
    for F in FLATS2_V_NC0:
        expected_flats.add((F, 10))
    for F in FLATS2_NV_C0:
        expected_flats.add((F, 10))
    for F in FLATS2_NV_NC0:
        expected_flats.add((F, 11))
    for a in range(1, 16):
        hp1 = HPLANES_16[a - 1]
        hp0 = tuple(x for x in range(16) if x not in hp1)
        bound = 12 if a == 1 else (13 if a < 8 else 14)
        expected_flats.add((hp1, bound))
        expected_flats.add((hp0, bound))
    if flat_set != expected_flats:
        fail("Exact 306-maximal-flat equivalence mismatch!")

    # 1.2c: Cross-check crit_4332_16_fixed vs GF(2^16) det(H_12^{(1)}) on 500 random 16-atom vectors
    ws16 = sample_range_int(rng, 1, 65536, 16)
    lam16 = lagrange_weights_gf16(ws16)
    wp16 = [[1] for _ in range(16)]
    for u in range(16):
        for _ in range(16):
            wp16[u].append(gf16_mul(wp16[u][-1], ws16[u]))
    n_win_500 = 0
    for trial in range(500):
        k_supp = (4, 5, 6, 7, 8, 10, 12, 16)[trial % 8]
        supp = sample_range_int(rng, 0, 16, k_supp)
        cnt = [0] * 16
        for _ in range(16):
            cnt[supp[rng.randrange(k_supp)]] += 1
        pred = crit_4332_16_fixed(cnt)
        bits = []
        for x in range(16):
            bits.extend([x] * cnt[x])
        T1 = [u for u in range(16) if bits[u] & 1]
        T2 = [u for u in range(16) if bits[u] & 2]
        T3 = [u for u in range(16) if bits[u] & 4]
        Tp = [u for u in range(16) if bits[u] & 8]
        H = [[0] * 12 for _ in range(12)]
        for i in range(12):
            for m in range(4):
                s = 0
                for u in T1:
                    s ^= gf16_mul(lam16[u], wp16[u][i + m])
                H[i][m] = s
            for k, Tk in enumerate((T2, T3)):
                for m in range(3):
                    s = 0
                    for u in Tk:
                        s ^= gf16_mul(lam16[u], wp16[u][i + m])
                    H[i][4 + 3 * k + m] = s
            for m in range(2):
                s = 0
                for u in Tp:
                    s ^= gf16_mul(lam16[u], wp16[u][i + m])
                H[i][10 + m] = s
        act = gf16_det(H) != 0
        if act != pred:
            fail(f"crit_4332_16_fixed mismatch on trial {trial}: cnt={cnt}, pred={pred}, act={act}")
        if pred:
            n_win_500 += 1

    # 1.2d: 12 exact ONE-STEP eps^{-26} Hermite-Lagrange Laurent checks on distinct explicit zero-slack packings
    aff5_pool = [q for q in itertools.combinations(range(16), 5) if is_aff_base_5_f2_4(q)]
    for _hl in range(12):
        B1 = aff5_pool[rng.randrange(len(aff5_pool))]
        B2 = aff5_pool[rng.randrange(len(aff5_pool))]
        q4 = AFF_QUADS_F2_3[rng.randrange(56)]
        B3 = tuple(x | ((rng.randrange(2)) << 3) for x in q4)
        U2 = (B0_EVEN_16[rng.randrange(8)], B0_ODD_16[rng.randrange(8)])
        bits = list(B1) + list(B2) + list(B3) + list(U2)
        pts5 = sample_range_int(rng, 1, 65536, 5)
        zs, wv = pts5[:3], pts5[3:]
        ys = [sample_range_int(rng, 1, 65536, sz) for sz in (5, 5, 4)]
        rp_hl = 8
        w = []
        for k in range(3):
            for y in ys[k]:
                w.append(l_add(l_const(zs[k], 0), l_const(y, 1)))
        for wvi in wv:
            w.append(l_const(wvi, 0))
        lam = []
        for u in range(16):
            pr = l_const(1, 0)
            for v in range(16):
                if v != u:
                    pr = l_mul(pr, l_add(w[u], w[v]), rp_hl)
            lam.append(l_inv(pr, rp_hl))
        wp = [[l_const(1, 0)] for _ in range(16)]
        for u in range(16):
            for _ in range(15):
                wp[u].append(l_mul(wp[u][-1], w[u], rp_hl))
        T1 = [u for u in range(16) if bits[u] & 1]
        T2 = [u for u in range(16) if bits[u] & 2]
        T3 = [u for u in range(16) if bits[u] & 4]
        Tp = [u for u in range(16) if bits[u] & 8]
        H = [[None] * 12 for _ in range(12)]
        for i in range(12):
            for m in range(4):
                s = None
                for u in T1:
                    s = l_add(s, l_mul(lam[u], wp[u][i + m], rp_hl))
                H[i][m] = s
            for k, Tk in enumerate((T2, T3)):
                for m in range(3):
                    s = None
                    for u in Tk:
                        s = l_add(s, l_mul(lam[u], wp[u][i + m], rp_hl))
                    H[i][4 + 3 * k + m] = s
            for m in range(2):
                s = None
                for u in Tp:
                    s = l_add(s, l_mul(lam[u], wp[u][i + m], rp_hl))
                H[i][10 + m] = s
        dH = l_det(H, rp_hl)
        z12 = zs[0] ^ zs[1]
        z13 = zs[0] ^ zs[2]
        z23 = zs[1] ^ zs[2]
        Vz = gf16_mul(z12, gf16_mul(z13, z23))
        num = gf16_mul(z12, gf16_pow(Vz, 3))
        den = gf16_mul(gf16_pow(z12, 16), gf16_mul(gf16_pow(z13, 12), gf16_pow(z23, 12)))
        pred = gf16_mul(num, gf16_inv(den))
        for k, deg_q in ((0, 4), (1, 4), (2, 3)):
            Dk = 1
            for l_i in range(3):
                if l_i != k:
                    Dk = gf16_mul(Dk, zs[k] ^ zs[l_i])
            Ek = gf16_mul(zs[k] ^ wv[0], zs[k] ^ wv[1])
            qk = gf16_inv(gf16_mul(Dk, Ek))
            pred = gf16_mul(pred, gf16_mul(gf16_pow(qk, deg_q), gf16_inv(_vand_gf16(ys[k]))))
        pred = gf16_mul(pred, gf16_inv(wv[0] ^ wv[1]))
        if dH is None or dH[0] != -26 or dH[1][0] != pred:
            fail(f"Engine A one-step eps^-26 HL mismatch: {dH} vs {pred}")

    # 1.2e: Cross-check wins_any_30_fast vs FULL 120-element S_5 brute force on 200 random 16-atom vectors
    S5_MAPS = []
    for perm in itertools.permutations(range(5)):
        mp = [0] * 16
        for x in range(16):
            vals = (0, x & 1, (x >> 1) & 1, (x >> 2) & 1, (x >> 3) & 1)
            vr = vals[perm[0]]
            nx = (
                (vals[perm[1]] ^ vr)
                | ((vals[perm[2]] ^ vr) << 1)
                | ((vals[perm[3]] ^ vr) << 2)
                | ((vals[perm[4]] ^ vr) << 3)
            )
            mp[nx] = x
        S5_MAPS.append(tuple(mp))
    for _t in range(200):
        k_supp = (4, 5, 6, 8, 12, 16)[_t % 6]
        supp = sample_range_int(rng, 0, 16, k_supp)
        cnt = [0] * 16
        for _ in range(16):
            cnt[supp[rng.randrange(k_supp)]] += 1
        fast = wins_any_30_fast(cnt)
        ref = any(crit_4332_16_fixed([cnt[mp[i]] for i in range(16)]) for mp in S5_MAPS)
        if fast != ref:
            fail(f"wins_any_30_fast vs 120-perm S_5 mismatch on {cnt}: {fast} vs {ref}")

    print(
        f"  1.2 PASS: 4,368 F_2^4 5-subsets (2,688 bases) & 70 F_2^3 4-subsets (56 bases) exact, "
        f"all 65,535 subsets -> 306 maximal flats exact, 500/500 GF(2^16) checks ({n_win_500} WIN, 0 mismatches), "
        f"12/12 one-step eps^{{-26}} HL checks, 200/200 S_5 120-perm checks ({fmt_elapsed_ns(time.monotonic_ns() - t0)})!",
        flush=True,
    )


# =============================================================================
# Section 2: Engine B — 48x48 Zero-Peel 3-Coalesce (N = 21 -> 17) & H_12^{(4,4,4)}
# =============================================================================
def crit_444_17(c0, c1, c2, c3, c4, c5, c6, c7):
    """Exact pure G_{192}-invariant Edmonds M_{aff(F_2^3)}^{v 4} criterion on 17 vertices (+1 slack)."""
    if c0 > 5 or c1 > 5 or c2 > 5 or c3 > 5 or c4 > 5 or c5 > 5 or c6 > 5 or c7 > 5:
        return False
    m1 = 0
    m2 = 0
    for v in (c0, c1, c2, c3, c4, c5, c6, c7):
        if v >= m1:
            m2 = m1
            m1 = v
        elif v > m2:
            m2 = v
    if m1 + m2 > 9:
        return False
    for h in (
        c1 + c3 + c5 + c7,
        c2 + c3 + c6 + c7,
        c1 + c2 + c5 + c6,
        c4 + c5 + c6 + c7,
        c1 + c3 + c4 + c6,
        c2 + c3 + c4 + c5,
        c1 + c2 + c4 + c7,
    ):
        if h < 4 or h > 13:
            return False
    return True


def build_M48_engineB_gf16(L, ws18):
    """48x48 zero-corner coalesced limit matrix M^{(B)}_{48, L} on P_{11, 2} [36] + L_1..L_3 [9] + e_1..e_3 [3],
    for r=17, a_1=18, a_2=19, a_3=20, R = 0..16, V_rem = 0..17."""
    r, a1, a2, a3 = 17, 18, 19, 20
    lam18 = lagrange_weights_gf16(ws18)
    wp18 = [[1] for _ in range(18)]
    for u in range(18):
        for _ in range(16):
            wp18[u].append(gf16_mul(wp18[u][-1], ws18[u]))
    B36 = build_B3_gf16(18, 11, 2, L, ws18)
    MB = [row + [0] * 12 for row in B36] + [[0] * 48 for _ in range(12)]
    for k, ak in enumerate((a1, a2, a3)):
        Tk = [u for u in range(17) if L[u][ak] != L[u][r]]
        for u in Tk:
            d = ws18[u] ^ ws18[r]
            d2 = gf16_mul(d, d)
            d3 = gf16_mul(d2, d)
            b3 = gf16_mul(lam18[u], d3)
            b2 = gf16_mul(lam18[u], d2)
            for i1 in range(12):
                for j1 in range(3):
                    r1 = i1 * 3 + j1
                    fu = gf16_mul(wp18[u][i1], wp18[r][j1])
                    for m in range(3):
                        val = gf16_mul(b3, gf16_mul(wp18[u][m], fu))
                        MB[r1][36 + 3 * k + m] ^= val
                        MB[36 + 3 * k + m][r1] ^= val
                    ve = gf16_mul(b2, gf16_mul(wp18[u][3], fu))
                    MB[r1][45 + k] ^= ve
                    MB[45 + k][r1] ^= ve
    return MB


def check_engineB_lemma_2_1_and_2_2(L, ws17, wr0, al1, al2, al3, ar, rp=6):
    r, a1, a2, a3 = 17, 18, 19, 20
    ws18 = ws17 + [wr0]
    lam18 = lagrange_weights_gf16(ws18)
    dMB = gf16_det(build_M48_engineB_gf16(L, ws18))
    if dMB == 0:
        fail("Engine B test matrix M^{(B)}_{48,L} is unexpectedly singular")

    # Lemma 2.1: Strict precision-tracked Laurent check of 3-Coalesce (eps^{-42}) on 48x48 N^{(g_1,g_2,g_3)}_{21, L}
    we = [l_const(ws18[u], 0) for u in range(18)] + [
        l_add(l_const(ws18[r], 0), l_const(al1, 1)),
        l_add(l_const(ws18[r], 0), l_const(al2, 1)),
        l_add(l_const(ws18[r], 0), l_const(al3, 1)),
    ]
    lame = []
    for u in range(21):
        prod = l_const(1, 0)
        for v in range(21):
            if v != u:
                prod = l_mul(prod, l_add(we[u], we[v]), rp)
        lame.append(l_inv(prod, rp))
    wpe = [[l_const(1, 0)] for _ in range(21)]
    for u in range(21):
        for _ in range(15):
            wpe[u].append(l_mul(wpe[u][-1], we[u], rp))
    Qe = [
        l_mul(l_add(we[u], we[a1]), l_mul(l_add(we[u], we[a2]), l_add(we[u], we[a3]), rp), rp)
        for u in range(21)
    ]
    Fe = []
    for i in range(12):
        for j in range(3):
            mat = [[None] * 21 for _ in range(21)]
            for u in range(21):
                if Qe[u] is None:
                    continue
                xu = l_mul(Qe[u], wpe[u][i], rp)
                for v in range(21):
                    mat[u][v] = l_mul(xu, wpe[v][j], rp)
            Fe.append(mat)
    for o1, o2 in ((a2, a3), (a1, a3), (a1, a2)):
        for m in range(3):
            mat = [[None] * 21 for _ in range(21)]
            for u in range(21):
                xu = l_mul(l_const(1, 1), l_mul(l_add(we[u], we[o1]), l_add(we[u], we[o2]), rp), rp)
                if xu is None:
                    continue
                for v in range(21):
                    mat[u][v] = l_mul(xu, wpe[v][m], rp)
            Fe.append(mat)

    NeB = [[None] * 48 for _ in range(48)]
    for u in range(21):
        for v in range(21):
            if L[u][v] == 0:
                continue
            d = l_add(we[u], we[v])
            d2 = l_mul(d, d, rp)
            d3 = l_mul(d2, d, rp)
            ll = l_mul(lame[u], lame[v], rp)
            b2 = l_mul(ll, d2, rp)
            b3 = l_mul(ll, d3, rp)
            wu3 = wpe[u][3]
            fe_k = []
            for o1, o2 in ((a2, a3), (a1, a3), (a1, a2)):
                gv = l_mul(l_const(1, 1), l_mul(l_add(we[v], we[o1]), l_add(we[v], we[o2]), rp), rp)
                fe_k.append(None if gv is None else l_mul(b2, l_mul(gv, wu3, rp), rp))
            for a in range(45):
                fa = Fe[a][u][v]
                if fa is None:
                    continue
                ba = l_mul(b3, fa, rp)
                for b in range(a + 1, 45):
                    fb = Fe[b][v][u]
                    if fb is not None:
                        NeB[a][b] = l_add(NeB[a][b], l_mul(ba, fb, rp))
                for k in range(3):
                    if fe_k[k] is not None:
                        NeB[a][45 + k] = l_add(NeB[a][45 + k], l_mul(fe_k[k], fa, rp))
    for i in range(48):
        for j in range(i + 1, 48):
            if NeB[i][j] is not None:
                NeB[j][i] = NeB[i][j]
    min_v1 = 999
    N0B = [[0] * 48 for _ in range(48)]
    for i in range(48):
        for j in range(48):
            x = NeB[i][j]
            if x is None:
                continue
            if x[0] == "ZERO_O":
                if x[1] <= 0:
                    fail(f"Engine B Lemma 2.1 precision loss at ({i},{j}): {x}")
                continue
            if x[0] < min_v1:
                min_v1 = x[0]
            if x[0] == 0:
                N0B[i][j] = x[1][0]
    if min_v1 != 0:
        fail(f"Engine B Lemma 2.1 unexpected min valuation {min_v1}")
    for i in range(36, 48):
        for j in range(36, 48):
            if N0B[i][j] != 0:
                fail(f"Engine B Lemma 2.1 nonzero 12x12 corner at ({i},{j})")
    dN0B = gf16_det(N0B)
    pred1 = gf16_mul(
        gf16_mul(gf16_pow(lam18[r], 24), gf16_inv(gf16_pow(gf16_mul(al1, gf16_mul(al2, al3)), 8))),
        dMB,
    )
    if dN0B == 0 or dN0B != pred1:
        fail(f"Engine B Lemma 2.1 mismatch: dN0B={dN0B} vs pred={pred1}")

    # Lemma 2.2: Strict precision-tracked Laurent check of zero-peel (w_r = ar s^{-2}, t = s^2 -> t^{+42})
    ws = [l_const(ws17[u], 0) for u in range(17)] + [l_const(ar, -2)]
    lams = []
    for u in range(18):
        prod = l_const(1, 0)
        for v in range(18):
            if v != u:
                prod = l_mul(prod, l_add(ws[u], ws[v]), rp)
        lams.append(l_inv(prod, rp))
    wps = [[l_const(1, 0)] for _ in range(18)]
    for u in range(18):
        for _ in range(15):
            wps[u].append(l_mul(wps[u][-1], ws[u], rp))
    Fs = []
    for i in range(12):
        for j in range(2):
            mat = [[None] * 18 for _ in range(18)]
            for u in range(18):
                for v in range(18):
                    yv = l_mul(l_add(ws[v], ws[r]), wps[v][j], rp)
                    if yv is not None:
                        mat[u][v] = l_mul(wps[u][i], yv, rp)
            Fs.append(mat)
    for i in range(12):
        mat = [[None] * 18 for _ in range(18)]
        for u in range(18):
            for v in range(18):
                mat[u][v] = l_mul(wps[u][i], wps[v][2], rp)
        Fs.append(mat)

    scales = [0] * 24 + [-1] * 12 + [9] * 9 + [7] * 3
    Ms = [[None] * 48 for _ in range(48)]
    for u in range(18):
        for v in range(18):
            if L[u][v] == 0:
                continue
            d = l_add(ws[u], ws[v])
            b3 = l_mul(l_mul(lams[u], lams[v], rp), l_mul(d, l_mul(d, d, rp), rp), rp)
            for a in range(36):
                fa = Fs[a][u][v]
                if fa is None:
                    continue
                ba = l_mul(b3, fa, rp)
                for b in range(a + 1, 36):
                    fb = Fs[b][v][u]
                    if fb is not None:
                        Ms[a][b] = l_add(Ms[a][b], l_mul(ba, fb, rp))
    for a in range(36):
        for b in range(a + 1, 36):
            Ms[b][a] = Ms[a][b]
    for k, ak in enumerate((a1, a2, a3)):
        Tk = [u for u in range(17) if L[u][ak] != L[u][r]]
        for u in Tk:
            d = l_add(ws[u], ws[r])
            d2 = l_mul(d, d, rp)
            d3 = l_mul(d2, d, rp)
            b3 = l_mul(lams[u], d3, rp)
            b2 = l_mul(lams[u], d2, rp)
            for a in range(36):
                fa = Fs[a][u][r]
                if fa is None:
                    continue
                for m in range(3):
                    val = l_mul(b3, l_mul(wps[u][m], fa, rp), rp)
                    Ms[a][36 + 3 * k + m] = l_add(Ms[a][36 + 3 * k + m], val)
                    Ms[36 + 3 * k + m][a] = Ms[a][36 + 3 * k + m]
                ve = l_mul(b2, l_mul(wps[u][3], fa, rp), rp)
                Ms[a][45 + k] = l_add(Ms[a][45 + k], ve)
                Ms[45 + k][a] = Ms[a][45 + k]

    min_v2 = 999
    M0 = [[0] * 48 for _ in range(48)]
    for i in range(48):
        for j in range(48):
            x = Ms[i][j]
            if x is None:
                continue
            sc = scales[i] + scales[j]
            if x[0] == "ZERO_O":
                if x[1] + sc <= 0:
                    fail(f"Engine B Lemma 2.2 precision loss at ({i},{j}): {x}, sc={sc}")
                continue
            v = x[0] + sc
            if v < min_v2:
                min_v2 = v
            if v == 0:
                M0[i][j] = x[1][0]
    if min_v2 != 0:
        fail(f"Engine B Lemma 2.2 unexpected min valuation {min_v2}")
    dM0 = gf16_det(M0)

    dB24 = gf16_det(build_B3_gf16(17, 11, 1, L, ws17))
    lam17 = lagrange_weights_gf16(ws17)
    wp17 = [[1] for _ in range(17)]
    for u in range(17):
        for _ in range(16):
            wp17[u].append(gf16_mul(wp17[u][-1], ws17[u]))
    T1 = [u for u in range(17) if L[u][a1] != L[u][r]]
    T2 = [u for u in range(17) if L[u][a2] != L[u][r]]
    T3 = [u for u in range(17) if L[u][a3] != L[u][r]]
    H12 = [[0] * 12 for _ in range(12)]
    for i in range(12):
        for k, Tk in enumerate((T1, T2, T3)):
            for m in range(4):
                s = 0
                for u in Tk:
                    s ^= gf16_mul(lam17[u], wp17[u][i + m])
                H12[i][4 * k + m] = s
    dH12 = gf16_det(H12)
    pred2 = gf16_mul(gf16_mul(dB24, gf16_mul(dH12, dH12)), gf16_pow(ar, 90))
    if dM0 == 0 or dM0 != pred2:
        fail(f"Engine B Lemma 2.2 mismatch: dM0={dM0} vs pred={pred2}")
    return dN0B, dM0


def find_packing_444_17(c):
    """Find an explicit 4-affine-base packing B_1 + B_2 + B_3 + B_4 + {u_*} = R in F_2^3."""
    rem = list(c)
    chosen = []

    def dfs(k, start_q):
        if k == 4:
            u_star = [x for x in range(8) if rem[x] == 1]
            if len(u_star) == 1:
                return chosen[:], u_star[0]
            return None
        if max(rem) > (4 - k) + 1:
            return None
        for qi in range(start_q, 56):
            q = AFF_QUADS_F2_3[qi]
            if rem[q[0]] and rem[q[1]] and rem[q[2]] and rem[q[3]]:
                rem[q[0]] -= 1
                rem[q[1]] -= 1
                rem[q[2]] -= 1
                rem[q[3]] -= 1
                chosen.append(q)
                res = dfs(k + 1, qi)
                if res is not None:
                    return res
                chosen.pop()
                rem[q[0]] += 1
                rem[q[1]] += 1
                rem[q[2]] += 1
                rem[q[3]] += 1
        return None

    return dfs(0, 0)


def run_section_2():
    print("\n=== Section 2: Engine B (48x48 Zero-Peel 3-Coalesce N=21->17 & G_{192}-Invariant H_12^{(4,4,4)}) ===")
    t0 = time.monotonic_ns()
    rng = random.Random(2115320)

    # 2.1: Lemmas 2.1 & 2.2 on 2 random 21-tournaments with winning Engine B 8-atom vector on R=0..16
    vals_21 = []
    vals_22 = []
    for _trial in range(2):
        L = [[0] * 21 for _ in range(21)]
        for i in range(21):
            for j in range(i + 1, 21):
                if rng.randrange(2):
                    L[i][j] = 1
                else:
                    L[j][i] = 1
        for u in range(17):
            L[u][17] = 1
            L[17][u] = 0
            code = u & 7
            L[u][18] = 1 ^ (code & 1)
            L[18][u] = code & 1
            L[u][19] = 1 ^ ((code >> 1) & 1)
            L[19][u] = (code >> 1) & 1
            L[u][20] = 1 ^ ((code >> 2) & 1)
            L[20][u] = (code >> 2) & 1
        ws18 = sample_range_int(rng, 1, 65536, 18)
        al1, al2, al3 = sample_range_int(rng, 1, 65536, 3)
        ar = sample_range_int(rng, 1, 65536, 1)[0]
        v21, v22 = check_engineB_lemma_2_1_and_2_2(L, ws18[:17], ws18[17], al1, al2, al3, ar, rp=6)
        vals_21.append(hex(v21))
        vals_22.append(hex(v22))
    print(
        f"  2.1 PASS: Exact eps^{{-42}} 3-Coalesce ({vals_21}) & zero-peel t^{{+42}} ({vals_22}) "
        f"onto B^{{(3)}}_{{17}}|_{{P_{{11,1}}}} verified bit-for-bit on 2/2 trials!",
        flush=True,
    )

    # 2.2a: Exhaustive check of ALL 255 nonempty subsets of F_2^3 vs rho_B(S) = 4*r_aff(S) + 1
    orbs17_all = set()

    def gen17(idx, rem, cur):
        if idx == 7:
            if rem <= 5:
                cur.append(rem)
                orbs17_all.add(canon_192_max(cur))
                cur.pop()
            return
        lim = 5 if rem > 5 else rem
        for v in range(lim + 1):
            cur.append(v)
            gen17(idx + 1, rem - v, cur)
            cur.pop()

    gen17(0, 17, [])
    if len(orbs17_all) != 862:
        fail(f"Expected 862 G_192-orbits of 17 with max<=5, got {len(orbs17_all)}")
    rhoB = [0] * 256
    for m in range(1, 256):
        pts = [x for x in range(8) if (m >> x) & 1]
        rhoB[m] = 4 * _aff_rank_pts(pts) + 1
    for c in orbs17_all:
        ok_255 = True
        for m in range(1, 255):
            s = 0
            for x in range(8):
                if (m >> x) & 1:
                    s += c[x]
            if s > rhoB[m]:
                ok_255 = False
                break
        if ok_255 != crit_444_17(*c):
            fail(f"255-subset Edmonds check mismatch on {c}")

    # 2.2b: Exhaustive GF(2^16) det(H_12^{(4,4,4)}) & explicit packing on ALL 862/862 capped G_{192}-orbits
    ws17 = sample_range_int(rng, 1, 65536, 17)
    lam17 = lagrange_weights_gf16(ws17)
    wp17 = [[1] for _ in range(17)]
    for u in range(17):
        for _ in range(16):
            wp17[u].append(gf16_mul(wp17[u][-1], ws17[u]))
    wins_444 = []
    packings_444 = {}
    for c in sorted(orbs17_all):
        pred = crit_444_17(*c)
        bits = []
        for x in range(8):
            bits.extend([x] * c[x])
        T1 = [u for u in range(17) if bits[u] & 1]
        T2 = [u for u in range(17) if bits[u] & 2]
        T3 = [u for u in range(17) if bits[u] & 4]
        H = [[0] * 12 for _ in range(12)]
        for i in range(12):
            for k, Tk in enumerate((T1, T2, T3)):
                for m in range(4):
                    s = 0
                    for u in Tk:
                        s ^= gf16_mul(lam17[u], wp17[u][i + m])
                    H[i][4 * k + m] = s
        act = gf16_det(H) != 0
        if act != pred:
            fail(f"Exhaustive H_12^(4,4,4) mismatch on {c}: pred={pred}, act={act}")
        if pred:
            pk = find_packing_444_17(c)
            if pk is None:
                fail(f"No 4-affine-base packing found for winning orbit {c}")
            wins_444.append(c)
            packings_444[c] = pk
    if len(wins_444) != 566:
        fail(f"Expected 566 winning orbits for H_12^(4,4,4), got {len(wins_444)}")

    # 2.2c: 12 exact ONE-STEP eps^{-24} Hermite-Lagrange Laurent checks across distinct winning packings
    for idx in sample_range_int(rng, 0, len(wins_444), 12):
        c = wins_444[idx]
        quads, u_star = packings_444[c]
        bits = [pt for q in quads for pt in q] + [u_star]
        zs_all = sample_range_int(rng, 1, 65536, 5)
        zs, wstar = zs_all[:4], zs_all[4]
        ys = [sample_range_int(rng, 1, 65536, 4) for _ in range(4)]
        rp_hl = 8
        w = []
        for k in range(4):
            for j in range(4):
                w.append(l_add(l_const(zs[k], 0), l_const(ys[k][j], 1)))
        w.append(l_const(wstar, 0))
        lam = []
        for u in range(17):
            pr = l_const(1, 0)
            for v in range(17):
                if v != u:
                    pr = l_mul(pr, l_add(w[u], w[v]), rp_hl)
            lam.append(l_inv(pr, rp_hl))
        wp = [[l_const(1, 0)] for _ in range(17)]
        for u in range(17):
            for _ in range(15):
                wp[u].append(l_mul(wp[u][-1], w[u], rp_hl))
        T1 = [u for u in range(17) if bits[u] & 1]
        T2 = [u for u in range(17) if bits[u] & 2]
        T3 = [u for u in range(17) if bits[u] & 4]
        H = [[None] * 12 for _ in range(12)]
        for i in range(12):
            for k, Tk in enumerate((T1, T2, T3)):
                for m in range(4):
                    s = None
                    for u in Tk:
                        s = l_add(s, l_mul(lam[u], wp[u][i + m], rp_hl))
                    H[i][4 * k + m] = s
        dH = l_det(H, rp_hl)
        pred_hl = gf16_inv(gf16_pow(_vand_gf16(zs), 6))
        for k in range(4):
            Dk = 1
            for l_i in range(4):
                if l_i != k:
                    Dk = gf16_mul(Dk, zs[k] ^ zs[l_i])
            qk = gf16_inv(gf16_mul(Dk, zs[k] ^ wstar))
            pred_hl = gf16_mul(pred_hl, gf16_mul(gf16_pow(qk, 3), gf16_inv(_vand_gf16(ys[k]))))
        if dH is None or dH[0] != -24 or dH[1][0] != pred_hl:
            fail(f"Engine B eps^-24 HL mismatch on {c}: {dH} vs {pred_hl}")

    print(
        f"  2.2 PASS: All 255 subsets exact, all 862/862 G_{{192}}-orbits of 17 (566 WIN / 296 FAIL, 0 mismatches), "
        f"566/566 explicit 4-base packings, 12/12 exact eps^{{-24}} HL checks ({fmt_elapsed_ns(time.monotonic_ns() - t0)})!",
        flush=True,
    )


# =============================================================================
# Section 3: Direct 46x46 GF(32) Certifier, Section 3.0, Case 1 & Case 2
# =============================================================================
def _build_gf32_point_sets_21_n46():
    rng = random.Random(2115332)
    out = []
    for _ in range(12):
        ws = sample_range_int(rng, 0, 32, 21)
        lam = []
        for i in range(21):
            p = 1
            wi = ws[i]
            for j in range(21):
                if i != j:
                    p = MUL32[p][wi ^ ws[j]]
            lam.append(gf32_inv(p))
        wp = [[1] for _ in range(21)]
        for u in range(21):
            for _ in range(16):
                wp[u].append(MUL32[wp[u][-1]][ws[u]])
        wt2 = [[0] * 21 for _ in range(21)]
        wt3 = [[0] * 21 for _ in range(21)]
        for u in range(21):
            for v in range(21):
                if u != v:
                    d = ws[u] ^ ws[v]
                    d2 = MUL32[d][d]
                    ll = MUL32[lam[u]][lam[v]]
                    wt2[u][v] = MUL32[ll][d2]
                    wt3[u][v] = MUL32[wt2[u][v]][d]
        out.append((ws, lam, wp, wt3, wt2))
    return tuple(out)


GF32_PT_SETS_21_46 = _build_gf32_point_sets_21_n46()
PAIRS_45 = tuple((i, j) for i in range(15) for j in range(3))


def certify_leaf_46_gf32_strict(rows21):
    """Validate rows21 as a 21-tournament and directly certify det(N^{(1)}_{21, L}) != 0
    over GF(32) via explicit 46x46 Gauss-Jordan inversion and full 2,116-entry N * N^{-1} = I_{46} check."""
    require_tournament_rows(rows21, 21)
    for pidx, (_ws, _lam, wp, wt3, wt2) in enumerate(GF32_PT_SETS_21_46):
        S3 = [[0] * 17 for _ in range(17)]
        S2 = [[0] * 3 for _ in range(15)]
        for u in range(21):
            ru = rows21[u]
            wpu = wp[u]
            w3u = wt3[u]
            w2u = wt2[u]
            for v in range(21):
                if (ru >> v) & 1:
                    wpv = wp[v]
                    w3 = w3u[v]
                    w2 = w2u[v]
                    for p in range(17):
                        c3 = MUL32[w3][wpu[p]]
                        Sp = S3[p]
                        for q in range(17):
                            Sp[q] ^= MUL32[c3][wpv[q]]
                    for i in range(15):
                        c2 = MUL32[w2][wpu[i]]
                        B2 = S2[i]
                        B2[0] ^= c2
                        B2[1] ^= MUL32[c2][wpv[1]]
                        B2[2] ^= MUL32[c2][wpv[2]]
        M = [[0] * 46 for _ in range(46)]
        for r1, (i1, j1) in enumerate(PAIRS_45):
            Mr = M[r1]
            for c1, (i2, j2) in enumerate(PAIRS_45):
                Mr[c1] = S3[i1 + j2][j1 + i2]
            b = S2[i1][j1]
            Mr[45] = b
            M[45][r1] = b
        A = [row[:] for row in M]
        Inv = [[1 if r == c else 0 for c in range(46)] for r in range(46)]
        ok = True
        for col in range(46):
            piv = -1
            for r in range(col, 46):
                if A[r][col] != 0:
                    piv = r
                    break
            if piv == -1:
                ok = False
                break
            if piv != col:
                A[col], A[piv] = A[piv], A[col]
                Inv[col], Inv[piv] = Inv[piv], Inv[col]
            inv_pv = gf32_inv(A[col][col])
            ac = A[col]
            ic = Inv[col]
            if inv_pv != 1:
                for c in range(col, 46):
                    ac[c] = MUL32[ac[c]][inv_pv]
                for c in range(46):
                    ic[c] = MUL32[ic[c]][inv_pv]
            for r in range(46):
                if r != col and A[r][col] != 0:
                    fac = A[r][col]
                    ar = A[r]
                    ir = Inv[r]
                    for c in range(col, 46):
                        if ac[c] != 0:
                            ar[c] ^= MUL32[fac][ac[c]]
                    for c in range(46):
                        if ic[c] != 0:
                            ir[c] ^= MUL32[fac][ic[c]]
        if ok:
            for r in range(46):
                Mr = M[r]
                for c in range(46):
                    s = 0
                    for k in range(46):
                        s ^= MUL32[Mr[k]][Inv[k][c]]
                    if s != (1 if r == c else 0):
                        fail(f"46x46 GF(32) inverse verification failed at ({r}, {c})")
            return pidx
    fail("Leaf failed 46x46 GF(32) certification across all 12 point sets!")


def is_H12_444_free_21(rows21):
    for a in range(18):
        ma = rows21[a]
        for b in range(a + 1, 19):
            x0_ab = ma ^ rows21[b]
            for c in range(b + 1, 20):
                x1_ac = ma ^ rows21[c]
                x01 = x0_ab ^ x1_ac
                for d in range(c + 1, 21):
                    mR = ALL21 ^ ((1 << a) | (1 << b) | (1 << c) | (1 << d))
                    x0 = x0_ab & mR
                    w1 = x0.bit_count()
                    if w1 < 4 or w1 > 13:
                        continue
                    x1 = x1_ac & mR
                    w2 = x1.bit_count()
                    if w2 < 4 or w2 > 13:
                        continue
                    c3 = x01 & mR
                    w3 = c3.bit_count()
                    if w3 < 4 or w3 > 13:
                        continue
                    x2 = (ma ^ rows21[d]) & mR
                    w4 = x2.bit_count()
                    if w4 < 4 or w4 > 13:
                        continue
                    w5 = (x0 ^ x2).bit_count()
                    if w5 < 4 or w5 > 13:
                        continue
                    w6 = (x1 ^ x2).bit_count()
                    if w6 < 4 or w6 > 13:
                        continue
                    w7 = (c3 ^ x2).bit_count()
                    if w7 < 4 or w7 > 13:
                        continue
                    nx0 = mR ^ x0
                    nx1 = mR ^ x1
                    nx2 = mR ^ x2
                    a00 = nx0 & nx1
                    a01 = x0 & nx1
                    a10 = nx0 & x1
                    a11 = x0 & x1
                    if crit_444_17(
                        (a00 & nx2).bit_count(), (a01 & nx2).bit_count(),
                        (a10 & nx2).bit_count(), (a11 & nx2).bit_count(),
                        (a00 & x2).bit_count(), (a01 & x2).bit_count(),
                        (a10 & x2).bit_count(), (a11 & x2).bit_count(),
                    ):
                        return False
    return True


def is_engineA_free_21(rows21):
    for a in range(17):
        ra = rows21[a]
        for b in range(a + 1, 18):
            d1 = ra ^ rows21[b]
            for c in range(b + 1, 19):
                d2 = ra ^ rows21[c]
                for d in range(c + 1, 20):
                    d3 = ra ^ rows21[d]
                    for e in range(d + 1, 21):
                        d4 = ra ^ rows21[e]
                        m = ALL21 ^ ((1 << a) | (1 << b) | (1 << c) | (1 << d) | (1 << e))
                        a0 = m & ~d1
                        a1 = m & d1
                        b00 = a0 & ~d2
                        b01 = a1 & ~d2
                        b10 = a0 & d2
                        b11 = a1 & d2
                        c16 = [
                            (b00 & ~d3 & ~d4).bit_count(), (b01 & ~d3 & ~d4).bit_count(),
                            (b10 & ~d3 & ~d4).bit_count(), (b11 & ~d3 & ~d4).bit_count(),
                            (b00 & d3 & ~d4).bit_count(), (b01 & d3 & ~d4).bit_count(),
                            (b10 & d3 & ~d4).bit_count(), (b11 & d3 & ~d4).bit_count(),
                            (b00 & ~d3 & d4).bit_count(), (b01 & ~d3 & d4).bit_count(),
                            (b10 & ~d3 & d4).bit_count(), (b11 & ~d3 & d4).bit_count(),
                            (b00 & d3 & d4).bit_count(), (b01 & d3 & d4).bit_count(),
                            (b10 & d3 & d4).bit_count(), (b11 & d3 & d4).bit_count(),
                        ]
                        if wins_any_30_fast(c16):
                            return False
    return True


def build_case2_orbits_n21_153():
    """Enumerate all 200 ranked Case-2 G_{192}-orbits of 17 (crit_543_17 minus crit_444_17)
    and verify G_{192}-invariance of both criteria across all 862 capped orbits."""
    all_capped = set()
    orbs_set = set()

    def gen17(idx, rem, cur):
        if idx == 7:
            if rem <= 5:
                cur.append(rem)
                can = canon_192_max(cur)
                all_capped.add(can)
                if crit_543_17(*cur) and not crit_444_17(*cur):
                    orbs_set.add(can)
                cur.pop()
            return
        lim = 5 if rem > 5 else rem
        for v in range(lim + 1):
            cur.append(v)
            gen17(idx + 1, rem - v, cur)
            cur.pop()

    gen17(0, 17, [])
    if len(all_capped) != 862:
        fail(f"Expected 862 capped orbits, got {len(all_capped)}")
    for can in all_capped:
        v543 = crit_543_17(*can)
        v444 = crit_444_17(*can)
        for g in G192:
            tup = tuple(can[g[x]] for x in range(8))
            if crit_543_17(*tup) != v543 or crit_444_17(*tup) != v444:
                fail(f"G_192 invariance failed on {can}")
    orbits = sorted(orbs_set, key=lambda c: (-sum(1 for v in c if v > 0), max(c), sum(v * v for v in c), c))
    if len(orbits) != 200:
        fail(f"Expected 200 Case-2 orbits for N=21 (15,3), got {len(orbits)}")
    rank_map = {}
    for idx, can in enumerate(orbits):
        for g in G192:
            rank_map[tuple(can[g[x]] for x in range(8))] = idx
    if len(rank_map) != 28112:
        fail(f"Expected 28,112 rank_map tuples, got {len(rank_map)}")
    return orbits, rank_map


def _brute_4subset_counts_21(rows21, q4):
    a, b, c, d = q4
    ra, rb, rc, rd = rows21[a], rows21[b], rows21[c], rows21[d]
    cnt = [0] * 8
    qset = {a, b, c, d}
    for w in range(21):
        if w in qset:
            continue
        ba = (ra >> w) & 1
        code = (ba ^ ((rb >> w) & 1)) | ((ba ^ ((rc >> w) & 1)) << 1) | ((ba ^ ((rd >> w) & 1)) << 2)
        cnt[code] += 1
    return tuple(cnt)


def _brute_5subset_counts_21(rows21, q5):
    a, b, c, d, e = q5
    ra, rb, rc, rd, re = rows21[a], rows21[b], rows21[c], rows21[d], rows21[e]
    cnt = [0] * 16
    qset = {a, b, c, d, e}
    for w in range(21):
        if w in qset:
            continue
        ba = (ra >> w) & 1
        code = (
            (ba ^ ((rb >> w) & 1))
            | ((ba ^ ((rc >> w) & 1)) << 1)
            | ((ba ^ ((rd >> w) & 1)) << 2)
            | ((ba ^ ((re >> w) & 1)) << 3)
        )
        cnt[code] += 1
    return cnt


def run_section_3_0():
    print("\n=== Section 3.0: Case-2 Orbits, Q-Stabilizer & Dual-Engine 4/5-Subset Swap Cross-Checks, Non-Vacuity ===")
    t0 = time.monotonic_ns()
    orbits153, rank_map153 = build_case2_orbits_n21_153()
    rng = random.Random(2115330)

    # 1. Adversarial normalization test of q_canon_set(c17) on 500 random 21-tournaments
    for _ in range(500):
        rows = [0] * 21
        for i in range(21):
            for j in range(i + 1, 21):
                if rng.randrange(2):
                    rows[i] |= 1 << j
                else:
                    rows[j] |= 1 << i
        c_raw = _brute_4subset_counts_21(rows, (17, 18, 19, 20))
        c_can = canon_192_max(c_raw)
        qreps = {rep for rep, _ in q_canon_set(c_can)}
        found = False
        for perm in itertools.permutations((17, 18, 19, 20)):
            for rev in (0, 1):
                for mask in range(8):
                    qrows = [rows[perm[k]] for k in range(4)]
                    if rev:
                        qrows = [(ALL21 ^ (1 << perm[k])) ^ qrows[k] for k in range(4)]
                    # Switch U so row 0 beats all of U (mask encodes switching of perm[1..3])
                    swQ = (0, mask & 1, (mask >> 1) & 1, (mask >> 2) & 1)
                    cnt = [0] * 8
                    for u in range(17):
                        b0 = ((qrows[0] >> u) & 1) ^ swQ[0]
                        code = (
                            (b0 ^ ((qrows[1] >> u) & 1) ^ swQ[1])
                            | ((b0 ^ ((qrows[2] >> u) & 1) ^ swQ[2]) << 1)
                            | ((b0 ^ ((qrows[3] >> u) & 1) ^ swQ[3]) << 2)
                        )
                        cnt[code] += 1
                    if tuple(cnt) != c_can:
                        continue
                    qmat = [[0] * 4 for _ in range(4)]
                    for i in range(4):
                        for j in range(4):
                            if i != j:
                                qmat[i][j] = ((qrows[i] >> perm[j]) & 1) ^ swQ[i] ^ swQ[j]
                    if qmat[0][1] == 0:
                        continue
                    rep = 0
                    for b_i, (qi, qj) in enumerate(((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))):
                        if qmat[qi][qj]:
                            rep |= 1 << b_i
                    if rep in qreps:
                        found = True
                        break
                if found:
                    break
            if found:
                break
        if not found:
            fail("Adversarial q_canon_set normalization failed!")

    # 2. 500 random trials cross-checking BOTH 4-subset AND 5-subset 1/2/3-swap bitmask counts vs brute force
    for _ in range(500):
        rows = [0] * 21
        for i in range(21):
            for j in range(i + 1, 21):
                if rng.randrange(2):
                    rows[i] |= 1 << j
                else:
                    rows[j] |= 1 << i
        # Normalize row 17 to beat all of 0..16 by switching U
        sw = 0
        for u in range(17):
            if not ((rows[17] >> u) & 1):
                sw |= 1 << u
        rows = switch_rows_n(rows, sw, 21)
        atom_of = []
        c17 = [0] * 8
        for u in range(17):
            a = (
                (1 ^ ((rows[18] >> u) & 1))
                | ((1 ^ ((rows[19] >> u) & 1)) << 1)
                | ((1 ^ ((rows[20] >> u) & 1)) << 2)
            )
            atom_of.append(a)
            c17[a] += 1
        qmat = [[(rows[17 + i] >> (17 + j)) & 1 for j in range(4)] for i in range(4)]
        q_rows21 = [rows[17 + q] for q in range(4)]

        # 1-swap: 4-subsets (Q\{q_out}) U {u} AND 5-subset Q U {u}
        u = rng.randrange(17)
        a = atom_of[u]
        c16 = list(c17)
        c16[a] -= 1
        bs = [0] * 8
        for w in range(17):
            if w != u and ((rows[u] >> w) & 1):
                bs[atom_of[w]] += 1
        cfull_1 = [c16[i] - bs[i] for i in range(8)] + bs
        brute_5_1 = _brute_5subset_counts_21(rows, (17, 18, 19, 20, u))
        if wins_any_30_fast(cfull_1) != wins_any_30_fast(brute_5_1):
            fail("1-swap 5-subset Engine A mismatch!")
        # Exact vertex-by-vertex check of cfull_1 against brute_5_1 (up to bit-3 flip for L_{u,w} vs L_{17,w}^L_{u,w})
        # Since L_{17,w} = 1 for all w in U\{u}, code bit 3 is 1 ^ L_{u,w} -> bs gives bit-3=0 vs bit-3=1:
        # Check exact multiset equivalence under bit-3 flip:
        brute_5_1_flip = brute_5_1[8:] + brute_5_1[:8]
        if cfull_1 != brute_5_1_flip:
            fail(f"1-swap 5-subset count vector mismatch: {cfull_1} vs {brute_5_1_flip}")

        Lqu = (1, 1 ^ (a & 1), 1 ^ ((a >> 1) & 1), 1 ^ ((a >> 2) & 1))
        for q_out in range(4):
            rp, o1, o2 = [q for q in range(4) if q != q_out]
            lr = qmat[rp][q_out]
            qp = (lr ^ qmat[o1][q_out]) | ((lr ^ qmat[o2][q_out]) << 1) | ((lr ^ (1 ^ Lqu[q_out])) << 2)
            nc = [0] * 8
            nc[qp] += 1
            for i in range(8):
                Lqi = (1, 1 ^ (i & 1), 1 ^ ((i >> 1) & 1), 1 ^ ((i >> 2) & 1))
                lri = Lqi[rp]
                cb = (lri ^ Lqi[o1]) | ((lri ^ Lqi[o2]) << 1)
                nc[cb | ((lri ^ 0) << 2)] += c16[i] - bs[i]
                nc[cb | ((lri ^ 1) << 2)] += bs[i]
            brute_4_1 = _brute_4subset_counts_21(rows, (17 + rp, 17 + o1, 17 + o2, u))
            if tuple(nc) != brute_4_1:
                fail(f"1-swap 4-subset exact count mismatch: {tuple(nc)} vs {brute_4_1}")

        # 2-swap: 4-subsets {q1, q2, u, v} AND 5-subsets (Q\{q_out}) U {u, v}
        u, v = sample_range_int(rng, 0, 17, 2)
        ru, rv = rows[u], rows[v]
        keep = ALL21 ^ ((1 << u) | (1 << v))
        for q1 in range(4):
            for q2 in range(q1 + 1, 4):
                base = ALL21 ^ ((1 << (17 + q1)) | (1 << (17 + q2)))
                r0 = q_rows21[q1]
                d1 = r0 ^ q_rows21[q2]
                a0 = base & ~d1
                a1 = base & d1
                d2 = r0 ^ ru
                d3 = r0 ^ rv
                b00 = (a0 & ~d2) & keep
                b10 = (a1 & ~d2) & keep
                b01 = (a0 & d2) & keep
                b11 = (a1 & d2) & keep
                got4 = (
                    (b00 & ~d3).bit_count(), (b10 & ~d3).bit_count(),
                    (b01 & ~d3).bit_count(), (b11 & ~d3).bit_count(),
                    (b00 & d3).bit_count(), (b10 & d3).bit_count(),
                    (b01 & d3).bit_count(), (b11 & d3).bit_count(),
                )
                brute4 = _brute_4subset_counts_21(rows, (17 + q1, 17 + q2, u, v))
                if got4 != brute4:
                    fail(f"2-swap 4-subset mismatch: {got4} vs {brute4}")
        for q_out in range(4):
            rp, o1, o2 = [q for q in range(4) if q != q_out]
            base = ALL21 ^ ((1 << (17 + rp)) | (1 << (17 + o1)) | (1 << (17 + o2)))
            r0 = q_rows21[rp]
            d1 = r0 ^ q_rows21[o1]
            d2 = r0 ^ q_rows21[o2]
            b0 = base & ~d1
            b1 = base & d1
            k00 = (b0 & ~d2) & keep
            k01 = (b1 & ~d2) & keep
            k10 = (b0 & d2) & keep
            k11 = (b1 & d2) & keep
            du = r0 ^ ru
            dv = r0 ^ rv
            got5 = [
                (k00 & ~du & ~dv).bit_count(), (k01 & ~du & ~dv).bit_count(),
                (k10 & ~du & ~dv).bit_count(), (k11 & ~du & ~dv).bit_count(),
                (k00 & du & ~dv).bit_count(), (k01 & du & ~dv).bit_count(),
                (k10 & du & ~dv).bit_count(), (k11 & du & ~dv).bit_count(),
                (k00 & ~du & dv).bit_count(), (k01 & ~du & dv).bit_count(),
                (k10 & ~du & dv).bit_count(), (k11 & ~du & dv).bit_count(),
                (k00 & du & dv).bit_count(), (k01 & du & dv).bit_count(),
                (k10 & du & dv).bit_count(), (k11 & du & dv).bit_count(),
            ]
            brute5 = _brute_5subset_counts_21(rows, (17 + rp, 17 + o1, 17 + o2, u, v))
            if got5 != brute5:
                fail(f"2-swap 5-subset mismatch: {got5} vs {brute5}")

        # 3-swap: 4-subsets {v1, v2, u, q} AND 5-subsets {v1, v2, u, q1, q2}
        u, v1, v2 = sample_range_int(rng, 0, 17, 3)
        ru, r1, r2 = rows[u], rows[v1], rows[v2]
        d12 = r1 ^ r2
        d1u = r1 ^ ru
        keep3 = ALL21 ^ ((1 << u) | (1 << v1) | (1 << v2))
        b0 = keep3 & ~d12
        b1 = keep3 & d12
        b00 = b0 & ~d1u
        b01 = b1 & ~d1u
        b10 = b0 & d1u
        b11 = b1 & d1u
        for q in range(4):
            d1q = r1 ^ q_rows21[q]
            kq = ALL21 ^ (1 << (17 + q))
            got4 = (
                (b00 & ~d1q & kq).bit_count(), (b01 & ~d1q & kq).bit_count(),
                (b10 & ~d1q & kq).bit_count(), (b11 & ~d1q & kq).bit_count(),
                (b00 & d1q & kq).bit_count(), (b01 & d1q & kq).bit_count(),
                (b10 & d1q & kq).bit_count(), (b11 & d1q & kq).bit_count(),
            )
            brute4 = _brute_4subset_counts_21(rows, (v1, v2, u, 17 + q))
            if got4 != brute4:
                fail(f"3-swap 4-subset mismatch: {got4} vs {brute4}")
        for q1 in range(4):
            for q2 in range(q1 + 1, 4):
                k5 = keep3 ^ ((1 << (17 + q1)) | (1 << (17 + q2)))
                dq1 = r1 ^ q_rows21[q1]
                dq2 = r1 ^ q_rows21[q2]
                m00 = b00 & k5
                m01 = b01 & k5
                m10 = b10 & k5
                m11 = b11 & k5
                got5 = [
                    (m00 & ~dq1 & ~dq2).bit_count(), (m01 & ~dq1 & ~dq2).bit_count(),
                    (m10 & ~dq1 & ~dq2).bit_count(), (m11 & ~dq1 & ~dq2).bit_count(),
                    (m00 & dq1 & ~dq2).bit_count(), (m01 & dq1 & ~dq2).bit_count(),
                    (m10 & dq1 & ~dq2).bit_count(), (m11 & dq1 & ~dq2).bit_count(),
                    (m00 & ~dq1 & dq2).bit_count(), (m01 & ~dq1 & dq2).bit_count(),
                    (m10 & ~dq1 & dq2).bit_count(), (m11 & ~dq1 & dq2).bit_count(),
                    (m00 & dq1 & dq2).bit_count(), (m01 & dq1 & dq2).bit_count(),
                    (m10 & dq1 & dq2).bit_count(), (m11 & dq1 & dq2).bit_count(),
                ]
                brute5 = _brute_5subset_counts_21(rows, (v1, v2, u, 17 + q1, 17 + q2))
                if got5 != brute5:
                    fail(f"3-swap 5-subset mismatch: {got5} vs {brute5}")

    # 3. Non-vacuity checks: Case-1 T_7[C_3^7], true Case-2 T_6[C_3^4, S_4, R_5], & Engine-A-killed T_6[S_4^5, T_1]
    C3 = [0b010, 0b100, 0b001]
    S4 = [0b0110, 0b1100, 0b1000, 0b0001]
    T1 = [0]
    R5 = [0b00110, 0b01100, 0b11000, 0b10001, 0b00011]
    w_c1 = make_blowup([C3] * 7)
    if not (is_H12_144_free_21(w_c1) and is_H12_444_free_21(w_c1) and is_engineA_free_21(w_c1)):
        fail("Non-vacuity Case-1 witness T_7[C_3^7] failed dual-engine / H12_144 freeness")
    p_c1 = certify_leaf_46_gf32_strict(w_c1)
    w_c2 = make_blowup([C3, C3, C3, C3, S4, R5])
    if is_H12_144_free_21(w_c2) or not is_H12_444_free_21(w_c2) or not is_engineA_free_21(w_c2):
        fail("Non-vacuity Case-2 witness T_6[C_3^4, S_4, R_5] failed expected classification")
    p_c2 = certify_leaf_46_gf32_strict(w_c2)
    w_engA = make_blowup([S4, S4, S4, S4, S4, T1])
    if is_H12_144_free_21(w_engA) or not is_H12_444_free_21(w_engA) or is_engineA_free_21(w_engA):
        fail("Engine-A non-redundancy witness T_6[S_4^5, T_1] failed expected classification")

    print(
        f"  3.0 PASS: 200 ranked Case-2 orbits (28,112 lookup tuples, G_{{192}}-invariance verified across all 862 orbits), "
        f"500/500 q_canon_set & 500/500 1/2/3-swap 4- & 5-subset exact vertex-by-vertex checks, "
        f"non-vacuity T_7[C_3^7] (Case 1, pt#{p_c1}) & T_6[C_3^4,S_4,R_5] (Case 2, pt#{p_c2}) & "
        f"Engine-A non-redundancy T_6[S_4^5,T_1] ({fmt_elapsed_ns(time.monotonic_ns() - t0)})!",
        flush=True,
    )
    return orbits153, rank_map153


def run_section_3_1(n_workers):
    print("\n=== Section 3.1: Case 1 (Operationally Standalone Reconstruction of All 4,857 H_{12}^{(17)}-Free Records -> 46x46 GF(32)) ===")
    t0 = time.monotonic_ns()
    c1a_leaves, hist_c1a = _run_n21_144_case1_46(n_workers)
    orbits144, rank_map144 = build_case2_orbits_n21_144()
    _N21_ORBITS[:] = orbits144
    _N21_RANKMAP.clear()
    _N21_RANKMAP.update(rank_map144)
    dispatch_144 = list(range(len(orbits144) - 1, -1, -1))
    res144 = run_parallel_or_seq(_worker_n21_144_c2, dispatch_144, n_workers, chunksize=1)
    c1b_nodes = 0
    c1b_leaves = 0
    c1b_zero = 0
    hist_c1b = {}
    for _orb_idx, nodes, leaves, h in res144:
        c1b_nodes += nodes
        c1b_leaves += leaves
        if nodes == 0:
            c1b_zero += 1
        for k, v in h.items():
            hist_c1b[k] = hist_c1b.get(k, 0) + v
    if c1a_leaves != 786 or c1b_zero != 176 or c1b_nodes != 460110 or c1b_leaves != 4071:
        fail(
            f"Case-1 reconstruction guard mismatch: c1a={c1a_leaves}, c1b_zero={c1b_zero}, "
            f"c1b_nodes={c1b_nodes}, c1b_leaves={c1b_leaves}"
        )
    tot_c1 = c1a_leaves + c1b_leaves
    hist_c1 = dict(hist_c1a)
    for k, v in hist_c1b.items():
        hist_c1[k] = hist_c1.get(k, 0) + v
    print(
        f"  3.1 PASS: All 4,857/4,857 Case-1 H_{{12}}^{{(17)}}-free records (786 Case-1a + 4,071 Case-1b) "
        f"reconstructed & DIRECTLY 46x46 GF(32)-CERTIFIED (pts={dict(sorted(hist_c1.items()))}, "
        f"{fmt_elapsed_ns(time.monotonic_ns() - t0)})!",
        flush=True,
    )
    return tot_c1, hist_c1


_N21_153_ORBITS = []
_N21_153_RANKMAP = {}


def _worker_n21_153_c2(orb_idx):
    c17 = _N21_153_ORBITS[orb_idx]
    rank_map = _N21_153_RANKMAP
    q_reps = q_canon_set(c17)
    atom_of = []
    atoms = [[] for _ in range(8)]
    for a in range(8):
        for _ in range(c17[a]):
            u = len(atom_of)
            atom_of.append(a)
            atoms[a].append(u)

    base_ok_bs = {}
    for a in range(8):
        if c17[a] == 0:
            continue
        c16 = list(c17)
        c16[a] -= 1
        ok = []
        for bs in itertools.product(*(range(c16[i] + 1) for i in range(8))):
            cfull = [c16[i] - bs[i] for i in range(8)] + list(bs)
            if not wins_any_30_fast(cfull):
                ok.append(bs)
        if not ok:
            return orb_idx, 0, 0, {}
        base_ok_bs[a] = ok

    u_atom_opts = []
    for u in range(17):
        a = atom_of[u]
        ap = atoms[a]
        idx_u = ap.index(u)
        req1 = (1 << ap[idx_u + 1]) if idx_u + 1 < len(ap) else 0
        req0 = (1 << ap[idx_u - 1]) if idx_u - 1 >= 0 else 0
        opts_u = []
        for i in range(8):
            ai = atoms[i]
            if i != a:
                ci = len(ai)
                by_b = [[] for _ in range(ci + 1)]
                for sub in range(1 << ci):
                    m = 0
                    for j in range(ci):
                        if (sub >> j) & 1:
                            m |= 1 << ai[j]
                    by_b[sub.bit_count()].append(m)
                opts_u.append(by_b)
            else:
                ci = len(ai) - 1
                free_v = [v for v in ai if v != u and not (((req1 | req0) >> v) & 1)]
                nf = len(free_v)
                base_cnt = 1 if req1 else 0
                by_b = [[] for _ in range(ci + 1)]
                for sub in range(1 << nf):
                    m = req1
                    for j in range(nf):
                        if (sub >> j) & 1:
                            m |= 1 << free_v[j]
                    by_b[base_cnt + sub.bit_count()].append(m)
                opts_u.append(by_b)
        u_atom_opts.append(opts_u)

    q_rows_U = [0, 0, 0, 0]
    u_to_Q_bits = [0] * 17
    for u in range(17):
        a = atom_of[u]
        Lqu = (1, 1 ^ (a & 1), 1 ^ ((a >> 1) & 1), 1 ^ ((a >> 2) & 1))
        ub = 0
        for q in range(4):
            if Lqu[q]:
                q_rows_U[q] |= 1 << u
            else:
                ub |= 1 << (17 + q)
        u_to_Q_bits[u] = ub

    total_nodes = 0
    total_leaves = 0
    hist = {}

    for _qrep, qmat in q_reps:
        surv_b = {}
        dead = False
        for a in range(8):
            if c17[a] == 0:
                continue
            c16 = list(c17)
            c16[a] -= 1
            Lqu = (1, 1 ^ (a & 1), 1 ^ ((a >> 1) & 1), 1 ^ ((a >> 2) & 1))
            maps_q = []
            for q_out in range(4):
                rp, o1, o2 = [q for q in range(4) if q != q_out]
                lr = qmat[rp][q_out]
                qp = (lr ^ qmat[o1][q_out]) | ((lr ^ qmat[o2][q_out]) << 1) | ((lr ^ (1 ^ Lqu[q_out])) << 2)
                m0 = [0] * 8
                m1 = [0] * 8
                for i in range(8):
                    Lqi = (1, 1 ^ (i & 1), 1 ^ ((i >> 1) & 1), 1 ^ ((i >> 2) & 1))
                    lri = Lqi[rp]
                    cb = (lri ^ Lqi[o1]) | ((lri ^ Lqi[o2]) << 1)
                    m0[i] = cb | ((lri ^ 0) << 2)
                    m1[i] = cb | ((lri ^ 1) << 2)
                maps_q.append((qp, m0, m1))
            ok_bs = []
            for bs in base_ok_bs[a]:
                bad = False
                for qp, m0, m1 in maps_q:
                    nc = [0] * 8
                    nc[qp] += 1
                    for i in range(8):
                        ci = c16[i]
                        if ci == 0:
                            continue
                        bi = bs[i]
                        if ci - bi:
                            nc[m0[i]] += ci - bi
                        if bi:
                            nc[m1[i]] += bi
                    if crit_444_17(*nc):
                        bad = True
                        break
                    rk = rank_map.get(tuple(nc))
                    if rk is not None and rk < orb_idx:
                        bad = True
                        break
                if not bad:
                    ok_bs.append(bs)
            if not ok_bs:
                dead = True
                break
            surv_b[a] = ok_bs
        if dead:
            continue

        doms = []
        for u in range(17):
            a = atom_of[u]
            atom_opts = u_atom_opts[u]
            qb = u_to_Q_bits[u]
            dom = []
            for bs in surv_b[a]:
                lists = [atom_opts[i][bs[i]] for i in range(8)]
                if any(not lst for lst in lists):
                    continue
                for tup in itertools.product(*lists):
                    m = qb
                    for x in tup:
                        m |= x
                    dom.append(m)
            if not dom:
                dead = True
                break
            doms.append(dom)
        if dead:
            continue

        q_rows21 = []
        for q in range(4):
            m = q_rows_U[q]
            for q2 in range(4):
                if qmat[q][q2]:
                    m |= 1 << (17 + q2)
            q_rows21.append(m)

        q2_pre = []
        for q1 in range(4):
            for q2 in range(q1 + 1, 4):
                base = ALL21 ^ ((1 << (17 + q1)) | (1 << (17 + q2)))
                r0 = q_rows21[q1]
                d1 = r0 ^ q_rows21[q2]
                q2_pre.append((q1, q2, r0, base & ~d1, base & d1))

        q3_pre = []
        for q_out in range(4):
            rp, o1, o2 = [q for q in range(4) if q != q_out]
            base = ALL21 ^ ((1 << (17 + rp)) | (1 << (17 + o1)) | (1 << (17 + o2)))
            r0 = q_rows21[rp]
            d1 = r0 ^ q_rows21[o1]
            d2 = r0 ^ q_rows21[o2]
            b0 = base & ~d1
            b1 = base & d1
            q3_pre.append((r0, b0 & ~d2, b1 & ~d2, b0 & d2, b1 & d2))

        def pair_ok(u, ru, v, rv):
            if ((ru >> v) & 1) == ((rv >> u) & 1):
                return False
            keep = ALL21 ^ ((1 << u) | (1 << v))
            for _q1, _q2, r0, a0, a1 in q2_pre:
                d2 = r0 ^ ru
                d3 = r0 ^ rv
                b00 = (a0 & ~d2) & keep
                b10 = (a1 & ~d2) & keep
                b01 = (a0 & d2) & keep
                b11 = (a1 & d2) & keep
                c0 = (b00 & ~d3).bit_count()
                c1 = (b10 & ~d3).bit_count()
                c2 = (b01 & ~d3).bit_count()
                c3 = (b11 & ~d3).bit_count()
                c4 = (b00 & d3).bit_count()
                c5 = (b10 & d3).bit_count()
                c6 = (b01 & d3).bit_count()
                c7 = (b11 & d3).bit_count()
                if crit_444_17(c0, c1, c2, c3, c4, c5, c6, c7):
                    return False
                if orb_idx > 0:
                    rk = rank_map.get((c0, c1, c2, c3, c4, c5, c6, c7))
                    if rk is not None and rk < orb_idx:
                        return False
            for r0, s00, s01, s10, s11 in q3_pre:
                du = r0 ^ ru
                dv = r0 ^ rv
                k00 = s00 & keep
                k01 = s01 & keep
                k10 = s10 & keep
                k11 = s11 & keep
                if wins_any_30_fast([
                    (k00 & ~du & ~dv).bit_count(), (k01 & ~du & ~dv).bit_count(),
                    (k10 & ~du & ~dv).bit_count(), (k11 & ~du & ~dv).bit_count(),
                    (k00 & du & ~dv).bit_count(), (k01 & du & ~dv).bit_count(),
                    (k10 & du & ~dv).bit_count(), (k11 & du & ~dv).bit_count(),
                    (k00 & ~du & dv).bit_count(), (k01 & ~du & dv).bit_count(),
                    (k10 & ~du & dv).bit_count(), (k11 & ~du & dv).bit_count(),
                    (k00 & du & dv).bit_count(), (k01 & du & dv).bit_count(),
                    (k10 & du & dv).bit_count(), (k11 & du & dv).bit_count(),
                ]):
                    return False
            return True

        for _rd in range(2):
            changed = False
            for u in range(17):
                du = doms[u]
                for v in range(u + 1, 17):
                    dv = doms[v]
                    if len(du) * len(dv) > 25000:
                        continue
                    ndu = []
                    sup_v = [False] * len(dv)
                    for ru in du:
                        b_uv = (ru >> v) & 1
                        found = False
                        for iv, rv in enumerate(dv):
                            if ((rv >> u) & 1) == b_uv:
                                continue
                            if pair_ok(u, ru, v, rv):
                                found = True
                                sup_v[iv] = True
                                break
                        if found:
                            ndu.append(ru)
                    if not ndu:
                        dead = True
                        break
                    if len(ndu) < len(du):
                        doms[u] = du = ndu
                        changed = True
                    ndv = []
                    for iv, rv in enumerate(dv):
                        if sup_v[iv]:
                            ndv.append(rv)
                            continue
                        b_vu = (rv >> u) & 1
                        for ru in du:
                            if ((ru >> v) & 1) == b_vu:
                                continue
                            if pair_ok(u, ru, v, rv):
                                ndv.append(rv)
                                break
                    if not ndv:
                        dead = True
                        break
                    if len(ndv) < len(dv):
                        doms[v] = dv = ndv
                        changed = True
                if dead:
                    break
            if dead or not changed:
                break
        if dead:
            continue

        assigned = [None] * 17
        assigned_list = []

        def bt(cur_doms, depth):
            nonlocal total_nodes, total_leaves
            total_nodes += 1
            if depth == 17:
                r21 = assigned + q_rows21
                if is_H12_444_free_21(r21):
                    ps_idx = certify_leaf_46_gf32_strict(r21)
                    hist[ps_idx] = hist.get(ps_idx, 0) + 1
                    total_leaves += 1
                return
            best_u = -1
            best_len = 10**9
            for u in range(17):
                if assigned[u] is None:
                    lu = len(cur_doms[u])
                    if lu == 0:
                        return
                    if lu < best_len:
                        best_len = lu
                        best_u = u
            u = best_u
            for ru in cur_doms[u]:
                ok3 = True
                n_as = len(assigned_list)
                if n_as >= 2:
                    for i1 in range(n_as):
                        v1, r1 = assigned_list[i1]
                        d1u = r1 ^ ru
                        for i2 in range(i1 + 1, n_as):
                            v2, r2 = assigned_list[i2]
                            d12 = r1 ^ r2
                            keep3 = ALL21 ^ ((1 << u) | (1 << v1) | (1 << v2))
                            b0 = keep3 & ~d12
                            b1 = keep3 & d12
                            b00 = b0 & ~d1u
                            b01 = b1 & ~d1u
                            b10 = b0 & d1u
                            b11 = b1 & d1u
                            for q in range(4):
                                rq = q_rows21[q]
                                d1q = r1 ^ rq
                                kq = ALL21 ^ (1 << (17 + q))
                                c0 = (b00 & ~d1q & kq).bit_count()
                                c1 = (b01 & ~d1q & kq).bit_count()
                                c2 = (b10 & ~d1q & kq).bit_count()
                                c3 = (b11 & ~d1q & kq).bit_count()
                                c4 = (b00 & d1q & kq).bit_count()
                                c5 = (b01 & d1q & kq).bit_count()
                                c6 = (b10 & d1q & kq).bit_count()
                                c7 = (b11 & d1q & kq).bit_count()
                                if crit_444_17(c0, c1, c2, c3, c4, c5, c6, c7):
                                    ok3 = False
                                    break
                                if orb_idx > 0:
                                    rk = rank_map.get((c0, c1, c2, c3, c4, c5, c6, c7))
                                    if rk is not None and rk < orb_idx:
                                        ok3 = False
                                        break
                            if not ok3:
                                break
                            for q1, q2, _r0, _a0, _a1 in q2_pre:
                                k5 = keep3 ^ ((1 << (17 + q1)) | (1 << (17 + q2)))
                                dq1 = r1 ^ q_rows21[q1]
                                dq2 = r1 ^ q_rows21[q2]
                                m00 = b00 & k5
                                m01 = b01 & k5
                                m10 = b10 & k5
                                m11 = b11 & k5
                                if wins_any_30_fast([
                                    (m00 & ~dq1 & ~dq2).bit_count(), (m01 & ~dq1 & ~dq2).bit_count(),
                                    (m10 & ~dq1 & ~dq2).bit_count(), (m11 & ~dq1 & ~dq2).bit_count(),
                                    (m00 & dq1 & ~dq2).bit_count(), (m01 & dq1 & ~dq2).bit_count(),
                                    (m10 & dq1 & ~dq2).bit_count(), (m11 & dq1 & ~dq2).bit_count(),
                                    (m00 & ~dq1 & dq2).bit_count(), (m01 & ~dq1 & dq2).bit_count(),
                                    (m10 & ~dq1 & dq2).bit_count(), (m11 & ~dq1 & dq2).bit_count(),
                                    (m00 & dq1 & dq2).bit_count(), (m01 & dq1 & dq2).bit_count(),
                                    (m10 & dq1 & dq2).bit_count(), (m11 & dq1 & dq2).bit_count(),
                                ]):
                                    ok3 = False
                                    break
                            if not ok3:
                                break
                        if not ok3:
                            break
                if not ok3:
                    continue
                nxt_doms = cur_doms[:]
                nxt_doms[u] = [ru]
                wiped = False
                for v in range(17):
                    if assigned[v] is None and v != u:
                        buv = (ru >> v) & 1
                        ndv = [rv for rv in cur_doms[v] if ((rv >> u) & 1) != buv and pair_ok(u, ru, v, rv)]
                        if not ndv:
                            wiped = True
                            break
                        nxt_doms[v] = ndv
                if not wiped:
                    assigned[u] = ru
                    assigned_list.append((u, ru))
                    bt(nxt_doms, depth + 1)
                    assigned_list.pop()
                    assigned[u] = None

        bt(doms, 0)
    return orb_idx, total_nodes, total_leaves, hist


def run_section_3_2(orbits153, rank_map153, n_workers):
    print("\n=== Section 3.2: Case 2 (All 200 Ranked Case-2 G_{192}-Orbits of 17 -> 2,411 Certified Records) ===")
    t0 = time.monotonic_ns()
    _N21_153_ORBITS[:] = orbits153
    _N21_153_RANKMAP.clear()
    _N21_153_RANKMAP.update(rank_map153)
    dispatch_order = list(range(len(orbits153) - 1, -1, -1))
    res = run_parallel_or_seq(_worker_n21_153_c2, dispatch_order, n_workers, chunksize=1)
    tot_nodes = 0
    tot_leaves = 0
    zero_orbs = 0
    hist_c2 = {}
    for _orb_idx, nodes, leaves, h in res:
        tot_nodes += nodes
        tot_leaves += leaves
        if nodes == 0:
            zero_orbs += 1
        for k, v in h.items():
            hist_c2[k] = hist_c2.get(k, 0) + v
    if zero_orbs != 52 or tot_nodes != 1180493 or tot_leaves != 2411:
        fail(
            f"Case-2 runtime guard mismatch: zero_orbs={zero_orbs} (exp 52), "
            f"tot_nodes={tot_nodes} (exp 1180493), tot_leaves={tot_leaves} (exp 2411)"
        )
    print(
        f"  3.2 PASS: All 200 Case-2 orbits exhausted (52 dead at 0 nodes, 148 active, "
        f"1,180,493 MRV nodes) -> 2,411/2,411 Case-2 search records DIRECTLY 46x46 GF(32)-CERTIFIED "
        f"(pts={dict(sorted(hist_c2.items()))}, {fmt_elapsed_ns(time.monotonic_ns() - t0)})!",
        flush=True,
    )
    return tot_leaves, hist_c2


def main():
    t_all = time.monotonic_ns()
    cpu_cnt = os.cpu_count()
    n_workers = 1 if (cpu_cnt is None or cpu_cnt < 2) else (10 if cpu_cnt >= 10 else cpu_cnt)
    run_section_0()
    run_section_0_bridge()
    run_section_1()
    run_section_2()
    orbits153, rank_map153 = run_section_3_0()
    c1_leaves, hist_c1 = run_section_3_1(n_workers)
    c2_leaves, hist_c2 = run_section_3_2(orbits153, rank_map153, n_workers)
    tot = c1_leaves + c2_leaves
    if c1_leaves != 4857 or c2_leaves != 2411 or tot != 7268:
        fail(f"Final count guard mismatch: c1={c1_leaves}, c2={c2_leaves}, tot={tot}")
    print(
        f"\nALL CHECKS PASSED: Conjecture D at N = 21, (15, 3) PROVED & CERTIFIED "
        f"(Case 1: 4,857/4,857 {dict(sorted(hist_c1.items()))}; "
        f"Case 2: 2,411/2,411 {dict(sorted(hist_c2.items()))}; "
        f"Overinclusive cover total: 7,268/7,268 search records directly 46x46 GF(32)-certified, "
        f"elapsed {fmt_elapsed_ns(time.monotonic_ns() - t_all)})!",
        flush=True,
    )


if __name__ == "__main__":
    main()
