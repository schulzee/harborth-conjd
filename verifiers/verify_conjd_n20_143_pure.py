#!/usr/bin/env python3
"""
Standalone Pure-Stdlib Verifier for Conjecture D at N = 20, (14, 3) (Zero SAT).

Verifies every computational component of N = 20, (14, 3) (paper/paper_conjd.tex,
Proposition 4.9):
  - Section 0: Exact GF(2^16) (0x1100b) & GF(32) (0x25) primitivity, raw-mul &
    MUL32 table cross-checks, 0**k (k <= 0) rejection, strict exactness-tagged
    Laurent series regressions (large-P, truncated-zero, ambiguous-pivot rejection).
  - Section 1:
      * Prop. 4.9, Step 1 (coalesce): Finite strict Laurent spot-checks of the eps^{-36} 3-coalescing
        limit of unbordered 42x42 B^{(3)}_{20, L}|_{P_{13, 2}} onto M^{(3)}_{20, L}
        across two independent coalescence parameter triples.
      * Prop. 4.9, Step 1 (peel): Finite strict Laurent spot-checks of the t^{14} a_r^{24} a_p^{-62}
        two-scale 1-peel limit of M^{(3)}_{20, L} onto B^{(3)}_{15, L|_R}|_{P_{9, 1}}
        (Thm. 3.6) across two independent trials.
      * Prop. 4.9, Step 2: Exhaustive check of ALL C(16, 5) = 4,368 5-subsets of F_2^4
        (2,688 affine bases == V_5^{-1}, 1,680 dependent == 0) and ALL C(8, 4) = 70
        4-subsets of F_2^3 (56 affine bases == V_4^{-1}, 14 dependent == 0);
        1,000 random GF(2^16) spot-checks of the Edmonds M_{aff(F_2^4)}^{v 2} v M_{aff(F_2^3)}
        criterion (0 FP, 0 FN); and 15 diverse exact eps^{-26} Hermite-Lagrange
        Laurent checks on B_1(5) + B_2(5) + B_3(4) + {u_*}(1).
  - Section 2.0:
      * Cross-check of fast single-pass fails_all_5_H11_fast against P_MAPS reference
        across 1,000 random 16-atom count vectors.
      * Independent adversarial normalization test of q_canon_set(c16) (including
        post-reversal switch of U) across 500 random 20-tournaments.
      * 500 trials of 2-swap counts and 2/3-vertex H_{11} predicate cross-checks
        on random normalized 20-tournaments.
      * Non-vacuity checks on T_4[R_5^4] (Case 2, 0/20 H_{10}^{(15)}-free 19-deletions)
        and T_7[C_3^6, T_2] (Case 1), both directly 42x42 GF(32)-certified.
  - Section 2.1 (Case 1):
      * Self-contained re-enumeration of all 403 H_9^{(14)}-free 18-tournaments
        (Prop. 4.7, N=18,(12,3)) -> 403/403 explicit 153-arc witnesses -> 61 canonical
        18-classes -> all 166 H_{10}^{(15)}-free 19-tournaments (Prop. 4.8, N=19,(13,3))
        -> 166/166 explicit 171-arc witnesses (including identity checks on all 9
        representatives) -> 9 canonical 19-classes.
      * Soundness cross-check of Case-1 fast4 prefilter on 500 random 1-extensions,
        followed by exhaustive scan of all 9 * 2^18 = 2,359,296 1-extensions ->
        3,621 Case-1 H_{11}^{(15)}-free 20-tournaments -> EVERY SINGLE ONE
        (3,621/3,621) validated and directly certified via 42x42 GF(32) B*B^{-1} = I_42.
  - Section 2.2 (Case 2):
      * Exact enumeration of all 829 ranked 4-set Case-2 G_{192}-orbits of 16
        (111,371 lookup tuples) -> exhaustive uncapped AC-3 + MRV backtracking
        across all 829 orbits (526 zero-node orbits, 148,333 MRV nodes, 17,223
        surviving leaves) -> EVERY SINGLE ONE (17,223/17,223) validated and
        directly certified via 42x42 GF(32) B*B^{-1} = I_42.

Pure stdlib Python only; zero asserts, zero float math, zero division operators.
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
    cs = ns // 10000000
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


def gf32_mul(a, b):
    return MUL32[a][b]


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
# Section 1: Exact Algebra Spot-Checks (Prop. 4.9, Steps 1 and 2)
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


DP_LIST = (8, 4, 2, 1, 15)
FLATS2_H11 = []
for _x in range(16):
    for _y in range(_x + 1, 16):
        for _z in range(_y + 1, 16):
            _w = _x ^ _y ^ _z
            if _w > _z:
                _dirs = (_x ^ _y, _x ^ _z, _y ^ _z)
                _pm = 0
                for _pi, _dp in enumerate(DP_LIST):
                    if _dp in _dirs:
                        _pm |= 1 << _pi
                FLATS2_H11.append((_x, _y, _z, _w, _pm))

HYP_H11_INFO = []
for _a in range(1, 16):
    _pts = tuple(_x for _x in range(16) if ((_x & _a).bit_count() & 1) == 0)
    _qpm = 0
    for _pi, _dp in enumerate(DP_LIST):
        if ((_a & _dp).bit_count() & 1) == 0:
            _qpm |= 1 << _pi
    HYP_H11_INFO.append((_pts, _qpm))

PAIR_D_H11 = [tuple((_x, _x ^ _dp) for _x in range(16) if _x < (_x ^ _dp)) for _dp in DP_LIST]


def edmonds_H11_fixed_p(c):
    """Exact Edmonds M_{aff(F_2^4)}^{v 2} v M_{aff(F_2^3)} criterion for fixed p = bit 3 (dir 8)."""
    if max(c) > 4:
        return False
    for x in range(8):
        if c[x] + c[x ^ 8] > 6:
            return False
    m1 = 0
    m2 = 0
    for v in c:
        if v >= m1:
            m2 = m1
            m1 = v
        elif v > m2:
            m2 = v
    if m1 + m2 > 7:
        return False
    for a in range(1, 16):
        s = 0
        for x in range(16):
            if ((x & a).bit_count() & 1) == 0:
                s += c[x]
        lo, hi = (3, 12) if a < 8 else (2, 13)
        if s < lo or s > hi:
            return False
    for x, y, z, w, pmask in FLATS2_H11:
        s = c[x] + c[y] + c[z] + c[w]
        lim = 9 if (pmask & 1) else 10
        if s > lim:
            return False
    return True


def fails_all_5_H11_fast(c):
    """Returns True iff ALL 5 choices of p in S_5 fail edmonds_H11 (single-pass bitmask)."""
    m1 = 0
    m2 = 0
    for v in c:
        if v >= m1:
            m2 = m1
            m1 = v
        elif v > m2:
            m2 = v
    if m1 > 4 or m1 + m2 > 7:
        return True
    alive = 31
    for pts, q_pmask in HYP_H11_INFO:
        s = c[pts[0]] + c[pts[1]] + c[pts[2]] + c[pts[3]] + c[pts[4]] + c[pts[5]] + c[pts[6]] + c[pts[7]]
        if s < 2 or s > 13:
            return True
        if s == 2 or s == 13:
            alive &= ~q_pmask
            if alive == 0:
                return True
    if m1 + m2 == 7:
        for pi in range(5):
            if (alive >> pi) & 1:
                for x, y in PAIR_D_H11[pi]:
                    if c[x] + c[y] > 6:
                        alive &= ~(1 << pi)
                        break
        if alive == 0:
            return True
    for x, y, z, w, pmask in FLATS2_H11:
        s = c[x] + c[y] + c[z] + c[w]
        if s > 10:
            return True
        if s == 10:
            alive &= ~pmask
            if alive == 0:
                return True
    return False


def is_affine_base_f2_4(pts):
    basis = []
    p0 = pts[0]
    for i in range(1, 5):
        v = pts[i] ^ p0
        for b in basis:
            if (v ^ b) < v:
                v ^= b
        if v == 0:
            return False
        basis.append(v)
    return True


def is_affine_base_f2_3(pts):
    basis = []
    p0 = pts[0]
    for i in range(1, 4):
        v = pts[i] ^ p0
        for b in basis:
            if (v ^ b) < v:
                v ^= b
        if v == 0:
            return False
        basis.append(v)
    return True


def vand_gf16(arr):
    p = 1
    n = len(arr)
    for i in range(n):
        for j in range(i + 1, n):
            p = gf16_mul(p, arr[i] ^ arr[j])
    return p


def run_section_1():
    print("\n=== Section 1: Exact Algebra Spot-Checks (Prop. 4.9, Steps 1 and 2) ===")
    t0 = time.monotonic_ns()
    rng = random.Random(2014301)

    # --- 1.1: Two independent coalescence parameter triples for Prop. 4.9, Step 1 (eps^{-36}) ---
    L20 = [[0] * 20 for _ in range(20)]
    for i in range(20):
        for j in range(i + 1, 20):
            b = rng.randrange(2)
            L20[i][j] = b
            L20[j][i] = 1 - b
    Vrem = [0] + list(range(4, 20))
    LV = [[L20[u][v] for v in Vrem] for u in Vrem]
    pairs33 = [(i, j) for i in range(11) for j in range(3)]
    l11_coeffs = []
    for a1, a2, a3 in ((13, 29, 47), (101, 211, 307)):
        wV = sample_range_int(rng, 100, 60000, 17)
        rp = 16
        B33 = build_B3_gf16(17, 10, 2, LV, wV)
        lamV = lagrange_weights_gf16(wV)
        M42 = [[0] * 42 for _ in range(42)]
        for r in range(33):
            for c in range(33):
                M42[r][c] = B33[r][c]
        for k_idx, av in enumerate((1, 2, 3)):
            col0 = 33 + 3 * k_idx
            for ui in range(1, 17):
                u = Vrem[ui]
                if L20[u][av] == L20[u][0]:
                    continue
                d = wV[ui] ^ wV[0]
                wt = gf16_mul(lamV[ui], gf16_pow(d, 3))
                for ri, (i1, j1) in enumerate(pairs33):
                    b3 = gf16_mul(wt, gf16_pow(wV[0], j1))
                    for m in range(3):
                        val = gf16_mul(b3, gf16_pow(wV[ui], i1 + m))
                        M42[ri][col0 + m] ^= val
                        M42[col0 + m][ri] ^= val
        dM42 = gf16_det(M42)
        if dM42 == 0:
            fail("Unexpected singular M42 in Prop. 4.9 Step 1 (coalesce) spot-check")
        w = [
            l_const(wV[0], 0),
            l_add(l_const(wV[0], 0), l_const(a1, 1)),
            l_add(l_const(wV[0], 0), l_const(a2, 1)),
            l_add(l_const(wV[0], 0), l_const(a3, 1)),
        ] + [l_const(wV[i], 0) for i in range(1, 17)]
        lam = []
        for i in range(20):
            p = l_const(1, 0)
            for j in range(20):
                if i != j:
                    p = l_mul(p, l_add(w[i], w[j]), rel_prec=rp)
            lam.append(l_inv(p, rel_prec=rp))
        pw = [[l_const(1, 0)] for _ in range(20)]
        for i in range(20):
            for _ in range(13):
                pw[i].append(l_mul(pw[i][-1], w[i], rel_prec=rp))
        q_vals = [
            l_mul(l_mul(l_add(w[p], w[1]), l_add(w[p], w[2]), rel_prec=rp), l_add(w[p], w[3]), rel_prec=rp)
            for p in range(20)
        ]
        BX = [[l_mul(q_vals[p], pw[p][i], rel_prec=rp) for p in range(20)] for i in range(11)]
        for k in (1, 2, 3):
            o1, o2 = [x for x in (1, 2, 3) if x != k]
            BX.append([l_mul(l_const(1, 1), l_mul(l_add(w[p], w[o1]), l_add(w[p], w[o2]), rel_prec=rp), rel_prec=rp) for p in range(20)])
        K3 = [[None] * 20 for _ in range(20)]
        for p in range(20):
            for q in range(20):
                if L20[p][q]:
                    d = l_add(w[p], w[q])
                    K3[p][q] = l_mul(l_mul(lam[p], lam[q], rel_prec=rp), l_mul(l_mul(d, d, rel_prec=rp), d, rel_prec=rp), rel_prec=rp)
        S = [[[None] * 3 for _ in range(14)] for _ in range(20)]
        for p in range(20):
            for q in range(20):
                k3 = K3[p][q]
                if k3 is None:
                    continue
                for b in range(14):
                    bxq = BX[b][q]
                    if bxq is None:
                        continue
                    base = l_mul(k3, bxq, rel_prec=rp)
                    for j1 in range(3):
                        S[p][b][j1] = l_add(S[p][b][j1], l_mul(base, pw[q][j1], rel_prec=rp))
        G = [[None] * 42 for _ in range(42)]
        for a in range(14):
            for j1 in range(3):
                r = a * 3 + j1
                for b in range(14):
                    for j2 in range(3):
                        c = b * 3 + j2
                        s = None
                        for p in range(20):
                            sp = S[p][b][j1]
                            if sp is None or BX[a][p] is None:
                                continue
                            s = l_add(s, l_mul(l_mul(BX[a][p], pw[p][j2], rel_prec=rp), sp, rel_prec=rp))
                        G[r][c] = s
        dG = l_det(G, rel_prec=rp)
        predG = gf16_mul(gf16_mul(gf16_pow(lamV[0], 18), gf16_inv(gf16_pow(gf16_mul(gf16_mul(a1, a2), a3), 6))), dM42)
        if dG is None or dG[0] != 0 or dG[1][0] != predG:
            fail(f"Prop. 4.9 Step 1 (coalesce) mismatch: actual={dG}, pred={hex(predG)}")
        V3 = gf16_mul(gf16_mul(a1 ^ a2, a1 ^ a3), a2 ^ a3)
        raw_c = gf16_mul(predG, gf16_inv(gf16_pow(V3, 6)))
        l11_coeffs.append(hex(raw_c))
    print(f"  1.1 PASS: Prop. 4.9 Step 1 (eps^-36 3-coalesce) EXACT on 2 parameter triples (raw coeffs {l11_coeffs})!", flush=True)

    # --- 1.2: Two independent trials for Prop. 4.9, Step 1 (t^{14} a_r^{24} a_p^{-62} two-scale 1-peel) ---
    LR = [[L20[5 + i][5 + j] for j in range(15)] for i in range(15)]
    l12_coeffs = []
    for ar, ap in ((19, 37), (83, 151)):
        wR = sample_range_int(rng, 100, 60000, 15)
        rp = 36
        ws = [l_const(ar, -2), l_const(ap, -1)] + [l_const(x, 0) for x in wR]
        lam = []
        for i in range(17):
            p = l_const(1, 0)
            for j in range(17):
                if i != j:
                    p = l_mul(p, l_add(ws[i], ws[j]), rel_prec=rp)
            lam.append(l_inv(p, rel_prec=rp))
        wp = [[l_const(1, 0)] for _ in range(17)]
        for u in range(17):
            for _ in range(16):
                wp[u].append(l_mul(wp[u][-1], ws[u], rel_prec=rp))
        M = [[None] * 42 for _ in range(42)]
        for ui in range(17):
            u = Vrem[ui]
            for vi in range(17):
                v = Vrem[vi]
                if L20[u][v] == 0:
                    continue
                d = l_add(ws[ui], ws[vi])
                d3 = l_mul(l_mul(d, d, rel_prec=rp), d, rel_prec=rp)
                wt = l_mul(l_mul(lam[ui], lam[vi], rel_prec=rp), d3, rel_prec=rp)
                for ri, (i1, j1) in enumerate(pairs33):
                    v1 = l_mul(wt, l_mul(wp[ui][i1], wp[vi][j1], rel_prec=rp), rel_prec=rp)
                    for ci, (i2, j2) in enumerate(pairs33):
                        M[ri][ci] = l_add(M[ri][ci], l_mul(v1, l_mul(wp[vi][i2], wp[ui][j2], rel_prec=rp), rel_prec=rp))
        for k_idx, av in enumerate((1, 2, 3)):
            col0 = 33 + 3 * k_idx
            for ui in range(1, 17):
                u = Vrem[ui]
                if L20[u][av] == L20[u][0]:
                    continue
                d = l_add(ws[ui], ws[0])
                d3 = l_mul(l_mul(d, d, rel_prec=rp), d, rel_prec=rp)
                wt = l_mul(lam[ui], d3, rel_prec=rp)
                for ri, (i1, j1) in enumerate(pairs33):
                    b3 = l_mul(wt, wp[0][j1], rel_prec=rp)
                    for m in range(3):
                        val = l_mul(b3, wp[ui][i1 + m], rel_prec=rp)
                        M[ri][col0 + m] = l_add(M[ri][col0 + m], val)
                        M[col0 + m][ri] = l_add(M[col0 + m][ri], val)
        d42 = l_det(M, rel_prec=rp)
        d15 = gf16_det(build_B3_gf16(15, 9, 1, LR, wR))
        lamR = lagrange_weights_gf16(wR)
        H11 = [[0] * 11 for _ in range(11)]
        for qi in range(15):
            q = 5 + qi
            w_q = wR[qi]
            pows = [lamR[qi]]
            for _ in range(14):
                pows.append(gf16_mul(pows[-1], w_q))
            for k in range(3):
                if L20[q][1 + k] != L20[q][0]:
                    for r in range(11):
                        for m in range(3):
                            H11[r][3 * k + m] ^= pows[r + m]
            if L20[q][4] != L20[q][0]:
                for r in range(11):
                    for m in range(2):
                        H11[r][9 + m] ^= pows[r + m]
        dH11 = gf16_det(H11)
        if d15 == 0 or dH11 == 0:
            fail("Unexpected zero factor in Prop. 4.9 Step 1 (peel) spot-check")
        pred = gf16_mul(gf16_mul(gf16_mul(gf16_pow(ar, 24), gf16_inv(gf16_pow(ap, 62))), gf16_mul(dH11, dH11)), d15)
        if d42 is None or d42[0] != 14 or d42[1][0] != pred:
            fail(f"Prop. 4.9 Step 1 (peel) mismatch: actual={d42}, pred=t^14*{hex(pred)}")
        l12_coeffs.append(hex(pred))
    print(f"  1.2 PASS: Prop. 4.9 Step 1 (t^14 a_r^24 a_p^-62 two-scale 1-peel) EXACT on 2 trials (coeffs {l12_coeffs})!", flush=True)

    # --- 1.3a: Exhaustive check of ALL 4,368 5-subsets of F_2^4 and ALL 70 4-subsets of F_2^3 ---
    y5 = sample_range_int(rng, 10, 60000, 5)
    lam5 = lagrange_weights_gf16(y5)
    inv_V5 = gf16_inv(vand_gf16(y5))
    pw5 = [[lam5[q]] for q in range(5)]
    for q in range(5):
        for _ in range(4):
            pw5[q].append(gf16_mul(pw5[q][-1], y5[q]))
    n_b5 = 0
    n_d5 = 0
    for pts in itertools.combinations(range(16), 5):
        C = [[0] * 4 for _ in range(4)]
        for q, p in enumerate(pts):
            for b in range(4):
                if (p >> b) & 1:
                    for a in range(4):
                        C[a][b] ^= pw5[q][a]
        d = gf16_det(C)
        if is_affine_base_f2_4(pts):
            n_b5 += 1
            if d != inv_V5:
                fail(f"F_2^4 affine base det mismatch on {pts}")
        else:
            n_d5 += 1
            if d != 0:
                fail(f"F_2^4 dependent 5-set nonzero det on {pts}")
    if n_b5 != 2688 or n_d5 != 1680:
        fail(f"Unexpected F_2^4 counts: {n_b5}, {n_d5}")

    y4 = sample_range_int(rng, 10, 60000, 4)
    lam4 = lagrange_weights_gf16(y4)
    inv_V4 = gf16_inv(vand_gf16(y4))
    pw4 = [[lam4[q]] for q in range(4)]
    for q in range(4):
        for _ in range(3):
            pw4[q].append(gf16_mul(pw4[q][-1], y4[q]))
    n_b4 = 0
    n_d4 = 0
    for pts in itertools.combinations(range(8), 4):
        C = [[0] * 3 for _ in range(3)]
        for q, p in enumerate(pts):
            for b in range(3):
                if (p >> b) & 1:
                    for a in range(3):
                        C[a][b] ^= pw4[q][a]
        d = gf16_det(C)
        if is_affine_base_f2_3(pts):
            n_b4 += 1
            if d != inv_V4:
                fail(f"F_2^3 affine base det mismatch on {pts}")
        else:
            n_d4 += 1
            if d != 0:
                fail(f"F_2^3 dependent 4-set nonzero det on {pts}")
    if n_b4 != 56 or n_d4 != 14:
        fail(f"Unexpected F_2^3 counts: {n_b4}, {n_d4}")

    # --- 1.3b: 1,000 GF(2^16) spot-checks of Edmonds H_11 criterion (0 FP, 0 FN) ---
    ws15 = sample_range_int(rng, 100, 60000, 15)
    lam15 = lagrange_weights_gf16(ws15)
    pows15 = [[lam15[u]] for u in range(15)]
    for u in range(15):
        for _ in range(14):
            pows15[u].append(gf16_mul(pows15[u][-1], ws15[u]))
    wins_1k = 0
    for _ in range(1000):
        k = (4, 5, 6, 8, 12, 16)[rng.randrange(6)]
        atoms = sample_range_int(rng, 0, 16, k)
        codes = [atoms[rng.randrange(k)] for _ in range(15)]
        cnt = [0] * 16
        for c in codes:
            cnt[c] += 1
        H = [[0] * 11 for _ in range(11)]
        for u, c in enumerate(codes):
            p = pows15[u]
            if c & 1:
                for r in range(11):
                    H[r][0] ^= p[r]
                    H[r][1] ^= p[r + 1]
                    H[r][2] ^= p[r + 2]
            if c & 2:
                for r in range(11):
                    H[r][3] ^= p[r]
                    H[r][4] ^= p[r + 1]
                    H[r][5] ^= p[r + 2]
            if c & 4:
                for r in range(11):
                    H[r][6] ^= p[r]
                    H[r][7] ^= p[r + 1]
                    H[r][8] ^= p[r + 2]
            if c & 8:
                for r in range(11):
                    H[r][9] ^= p[r]
                    H[r][10] ^= p[r + 1]
        d = gf16_det(H) != 0
        e = edmonds_H11_fixed_p(cnt)
        if d != e:
            fail(f"Edmonds H_11 mismatch: det={d}, edmonds={e}, cnt={cnt}")
        if d:
            wins_1k += 1

    # --- 1.3c: 15 diverse exact eps^{-26} Hermite-Lagrange Laurent checks on B1(5)+B2(5)+B3(4)+{u_*}(1) ---
    bases5 = [pts for pts in itertools.combinations(range(16), 5) if is_affine_base_f2_4(pts)]
    bases4 = [pts for pts in itertools.combinations(range(8), 4) if is_affine_base_f2_3(pts)]
    z1, z2, z3, wu = sample_range_int(rng, 100, 20000, 4)
    y_all = sample_range_int(rng, 20001, 55000, 14)
    yB1, yB2, yB3 = y_all[0:5], y_all[5:10], y_all[10:14]
    d12 = z1 ^ z2
    d13 = z1 ^ z3
    d23 = z2 ^ z3
    V3 = gf16_mul(gf16_mul(d12, d13), d23)
    q1 = gf16_inv(gf16_mul(gf16_mul(d12, d13), z1 ^ wu))
    q2 = gf16_inv(gf16_mul(gf16_mul(d12, d23), z2 ^ wu))
    q3 = gf16_inv(gf16_mul(gf16_mul(d13, d23), z3 ^ wu))
    det_R = gf16_mul(gf16_pow(d12, 16), gf16_mul(gf16_pow(d13, 12), gf16_pow(d23, 12)))
    num_HL = gf16_mul(gf16_mul(gf16_pow(q1, 4), gf16_mul(gf16_pow(q2, 4), gf16_pow(q3, 3))), gf16_mul(d12, gf16_pow(V3, 3)))
    den_HL = gf16_mul(det_R, gf16_mul(vand_gf16(yB1), gf16_mul(vand_gf16(yB2), vand_gf16(yB3))))
    pred_HL = gf16_mul(num_HL, gf16_inv(den_HL))

    w_HL = (
        [l_add(l_const(z1, 0), l_const(yB1[k], 1)) for k in range(5)]
        + [l_add(l_const(z2, 0), l_const(yB2[k], 1)) for k in range(5)]
        + [l_add(l_const(z3, 0), l_const(yB3[k], 1)) for k in range(4)]
        + [l_const(wu, 0)]
    )
    lam_HL = []
    for i in range(15):
        p = l_const(1, 0)
        for j in range(15):
            if i != j:
                p = l_mul(p, l_add(w_HL[i], w_HL[j]), rel_prec=18)
        lam_HL.append(l_inv(p, rel_prec=18))
    pw_HL = [[lam_HL[i]] for i in range(15)]
    for i in range(15):
        for _ in range(13):
            pw_HL[i].append(l_mul(pw_HL[i][-1], w_HL[i], rel_prec=18))

    for trial in range(15):
        b1 = list(bases5[(trial * 179) % len(bases5)])
        b2 = list(bases5[(trial * 313 + 7) % len(bases5)])
        b3_lo = bases4[(trial * 11 + 3) % len(bases4)]
        b3 = [b3_lo[k] | (8 if ((trial + k) & 1) else 0) for k in range(4)]
        u_pt = (trial * 5 + 3) & 15
        codes15 = b1 + b2 + b3 + [u_pt]
        H11_L = [[None] * 11 for _ in range(11)]
        for u, c in enumerate(codes15):
            for b in range(3):
                if (c >> b) & 1:
                    for r in range(11):
                        for m in range(3):
                            H11_L[r][3 * b + m] = l_add(H11_L[r][3 * b + m], pw_HL[u][r + m])
            if (c >> 3) & 1:
                for r in range(11):
                    for m in range(2):
                        H11_L[r][9 + m] = l_add(H11_L[r][9 + m], pw_HL[u][r + m])
        dH = l_det(H11_L, rel_prec=18)
        if dH is None or dH[0] != -26 or dH[1][0] != pred_HL:
            fail(f"Prop. 4.9 Step 2 Hermite-Lagrange mismatch at trial {trial}: actual={dH}, pred=eps^-26*{hex(pred_HL)}")
    print(
        f"  1.3 PASS: ALL 4,368 F_2^4 5-sets (2,688==V_5^-1, 1,680==0) & 70 F_2^3 4-sets (56==V_4^-1, 14==0); "
        f"1,000/1,000 Edmonds spot-checks ({wins_1k} wins, 0 mismatches); 15/15 eps^-26 Laurent checks == {hex(pred_HL)} ({fmt_elapsed_ns(time.monotonic_ns() - t0)})!",
        flush=True,
    )


# =============================================================================
# Core Tournament Utilities, Group G_{192}, and Direct 42x42 GF(32) Certifier
# =============================================================================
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


# Exact H_9^(14) and H_10^(15) Edmonds criteria (from Prop. 4.7, N=18,(12,3) & Prop. 4.8, N=19,(13,3))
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


def check_s5_fails_H11(r0, r1, r2, r3, r4, v0, v1, v2, v3, v4):
    rmask = ALL20 ^ ((1 << v0) | (1 << v1) | (1 << v2) | (1 << v3) | (1 << v4))
    d1 = r0 ^ r1
    d2 = r0 ^ r2
    d3 = r0 ^ r3
    dp = r0 ^ r4
    a0 = rmask & ~d1
    a1 = rmask & d1
    b00 = a0 & ~d2
    b01 = a0 & d2
    b10 = a1 & ~d2
    b11 = a1 & d2
    c = [0] * 16
    for idx, bm in enumerate((b00, b10, b01, b11)):
        m0 = bm & ~d3
        m1 = bm & d3
        c[idx] = (m0 & ~dp).bit_count()
        c[idx | 8] = (m0 & dp).bit_count()
        c[idx | 4] = (m1 & ~dp).bit_count()
        c[idx | 12] = (m1 & dp).bit_count()
    return fails_all_5_H11_fast(c)


def is_H11_free_20(rows20):
    for a in range(16):
        ra = rows20[a]
        for b in range(a + 1, 17):
            rb = rows20[b]
            for c in range(b + 1, 18):
                rc = rows20[c]
                for d in range(c + 1, 19):
                    rd = rows20[d]
                    for e in range(d + 1, 20):
                        if not check_s5_fails_H11(ra, rb, rc, rd, rows20[e], a, b, c, d, e):
                            return False
    return True


# --- Direct 42x42 GF(32) B^{(3)}_{20, L}|_{P_{13, 2}} Certification ---
POINT_SETS_20 = (
    tuple(range(20)),
    tuple(range(1, 21)),
    tuple(range(12, 32)),
    (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29),
    (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 1, 3, 5, 7),
)
PRE_GF32_20 = []
for _ws in POINT_SETS_20:
    _lam = []
    for _i in range(20):
        _p = 1
        for _j in range(20):
            if _i != _j:
                _p = MUL32[_p][_ws[_i] ^ _ws[_j]]
        _lam.append(gf32_inv(_p))
    _pw16 = [[1] * 16 for _ in range(20)]
    for _p in range(20):
        _wp = _ws[_p]
        for _d in range(1, 16):
            _pw16[_p][_d] = MUL32[_pw16[_p][_d - 1]][_wp]
    _k3 = [[0] * 20 for _ in range(20)]
    for _i in range(20):
        for _j in range(20):
            if _i != _j:
                _d = _ws[_i] ^ _ws[_j]
                _d3 = MUL32[MUL32[_d][_d]][_d]
                _k3[_i][_j] = MUL32[MUL32[_lam[_i]][_lam[_j]]][_d3]
    PRE_GF32_20.append((_pw16, _k3))

PAIRS42 = tuple((i, j) for i in range(14) for j in range(3))


def certify_leaf_42_gf32_strict(rows20):
    """Validate tournament rows20 and directly certify B^{(3)}_{20, L}|_{P_{13, 2}} non-singular
    over GF(32) via 42x42 Gauss-Jordan inversion and full 1,764-entry check M * M^{-1} == I_42.
    """
    require_tournament_rows(rows20, 20)
    mul = MUL32
    for ps_idx, (pw16, k3) in enumerate(PRE_GF32_20):
        T = [[0] * 16 for _ in range(20)]
        for p in range(20):
            rp = rows20[p]
            k3p = k3[p]
            Tp = T[p]
            for q in range(20):
                if (rp >> q) & 1:
                    mw = mul[k3p[q]]
                    pq = pw16[q]
                    for d in range(16):
                        Tp[d] ^= mw[pq[d]]
        G = [[0] * 16 for _ in range(16)]
        for a in range(16):
            for b in range(16):
                s = 0
                for p in range(20):
                    s ^= mul[pw16[p][a]][T[p][b]]
                G[a][b] = s
        M = [[G[i1 + j2][i2 + j1] for i2, j2 in PAIRS42] for i1, j1 in PAIRS42]
        # Verify alternating symmetry on every evaluation!
        for i in range(42):
            if M[i][i] != 0:
                fail("Non-zero diagonal in alternating 42x42 matrix")
            for j in range(i + 1, 42):
                if M[i][j] != M[j][i]:
                    fail("Asymmetry in 42x42 matrix")
        aug = [M[i][:] + [1 if j == i else 0 for j in range(42)] for i in range(42)]
        ok = True
        for col in range(42):
            piv = -1
            for r in range(col, 42):
                if aug[r][col]:
                    piv = r
                    break
            if piv == -1:
                ok = False
                break
            if piv != col:
                aug[col], aug[piv] = aug[piv], aug[col]
            minv = mul[gf32_inv(aug[col][col])]
            row_c = aug[col]
            for j in range(col, 84):
                v = row_c[j]
                if v:
                    row_c[j] = minv[v]
            for r in range(42):
                if r != col:
                    f = aug[r][col]
                    if f:
                        mf = mul[f]
                        row_r = aug[r]
                        for j in range(col, 84):
                            v = row_c[j]
                            if v:
                                row_r[j] ^= mf[v]
        if not ok:
            continue
        invM = [row[42:] for row in aug]
        for i in range(42):
            Mi = M[i]
            for j in range(42):
                s = 0
                for k in range(42):
                    mk = Mi[k]
                    if mk:
                        ik = invM[k][j]
                        if ik:
                            s ^= mul[mk][ik]
                if s != (1 if i == j else 0):
                    fail(f"42x42 inverse product verification failed at ({i}, {j})")
        return ps_idx
    fail("All GF(32) point sets failed to certify 20-tournament leaf!")


# =============================================================================
# Section 2B: Precomputed Q32 / SWAP1 / SWAP2 / SWAP3 Tables (for N=18 re-enum)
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
# Section 2.0: Case-2 Orbit Table, Q-Stabilizer Normalization & Cross-Checks
# =============================================================================
def build_case2_orbits_20():
    """Enumerate all 829 ranked 4-set Case-2 G_{192}-orbits of 16 and their 111,371 lookup tuples."""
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

    c2_set = set()
    for c in win_15:
        for x in range(8):
            c2 = list(c)
            c2[x] += 1
            c2_set.add(canon_192_max(c2))
    orbits = sorted(c2_set, key=lambda c: (-sum(1 for v in c if v > 0), max(c), sum(v * v for v in c), c))
    rank_map = {}
    for idx, can in enumerate(orbits):
        for g in G192:
            rank_map[tuple(can[g[x]] for x in range(8))] = idx
    if len(orbits) != 829 or len(rank_map) != 111371:
        fail(f"Expected 829 Case-2 orbits (111,371 lookup tuples), got {len(orbits)} ({len(rank_map)})")
    return orbits, rank_map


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


def run_section_2_0():
    print("\n=== Section 2.0: Case-2 Orbits, Q-Stabilizer & Brute-Force Cross-Checks, Non-Vacuity ===")
    t0 = time.monotonic_ns()
    orbits20, rank_map20 = build_case2_orbits_20()
    rng = random.Random(2014320)

    # 1. Cross-check fails_all_5_H11_fast against explicit P_MAPS reference on 1,000 random vectors
    P_MAPS = (
        tuple(range(16)),
        tuple((x & 3) | ((x >> 1) & 4) | ((x & 4) << 1) for x in range(16)),
        tuple((x & 5) | ((x >> 2) & 2) | ((x & 2) << 2) for x in range(16)),
        tuple((x & 6) | ((x >> 3) & 1) | ((x & 1) << 3) for x in range(16)),
        tuple((x ^ 7) if (x & 8) else x for x in range(16)),
    )
    for _ in range(1000):
        k = (5, 6, 8, 12, 16)[rng.randrange(5)]
        atoms = sample_range_int(rng, 0, 16, k)
        cnt = [0] * 16
        for _ in range(15):
            cnt[atoms[rng.randrange(k)]] += 1
        ref_fail = True
        for pm in P_MAPS:
            if edmonds_H11_fixed_p([cnt[pm[x]] for x in range(16)]):
                ref_fail = False
                break
        if fails_all_5_H11_fast(cnt) != ref_fail:
            fail(f"fails_all_5_H11_fast mismatch on {cnt}")

    # 2. Adversarial normalization test of q_canon_set(c16) on 500 random 20-tournaments:
    #    Explicitly construct a switching + relabeling + reversal (with post-reversal U-switch!)
    #    putting Q = {16,17,18,19} into canonical c16 and Q-rep in q_canon_set(c16)!
    pairs6 = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))
    qcanon_cache = {}
    FULL16 = (1 << 16) - 1
    for _ in range(500):
        rows = [0] * 20
        for i in range(20):
            for j in range(i + 1, 20):
                if rng.randrange(2):
                    rows[i] |= 1 << j
                else:
                    rows[j] |= 1 << i
        # Compute raw 8-atom counts of Q = {16,17,18,19} on U = {0..15}
        r0 = rows[16]
        d1 = r0 ^ rows[17]
        d2 = r0 ^ rows[18]
        d3 = r0 ^ rows[19]
        raw_c = [0] * 8
        for u in range(16):
            code = (((d1 >> u) & 1) | (((d2 >> u) & 1) << 1) | (((d3 >> u) & 1) << 2))
            raw_c[code] += 1
        c16 = canon_192_max(raw_c)
        if c16 not in qcanon_cache:
            qcanon_cache[c16] = set(rep for rep, _ in q_canon_set(c16))
        valid_qbits = qcanon_cache[c16]
        # Find an explicit (perm4, swQ, rev) + post-switch U that realizes c16 AND lands in valid_qbits!
        found_norm = False
        for rev in (0, 1):
            r_rev = [(ALL20 ^ (1 << u) ^ rows[u]) for u in range(20)] if rev else rows[:]
            for perm in itertools.permutations(range(4)):
                for swQ in range(8):
                    # Relabel Q = {16..19} by perm, switch swQ on Q, then switch every u in U with u -> 16!
                    q_new = [16 + perm[i] for i in range(4)]
                    s_bits = (0, swQ & 1, (swQ >> 1) & 1, (swQ >> 2) & 1)
                    # Check atom counts on U after (rev, perm, swQ)
                    nc = [0] * 8
                    for u in range(16):
                        b0 = ((r_rev[q_new[0]] >> u) & 1) ^ s_bits[0]
                        b1 = ((r_rev[q_new[1]] >> u) & 1) ^ s_bits[1]
                        b2 = ((r_rev[q_new[2]] >> u) & 1) ^ s_bits[2]
                        b3 = ((r_rev[q_new[3]] >> u) & 1) ^ s_bits[3]
                        code = (b0 ^ b1) | ((b0 ^ b2) << 1) | ((b0 ^ b3) << 2)
                        nc[code] += 1
                    if tuple(nc) != c16:
                        continue
                    # Compute resulting Q-tournament qbits!
                    qb = 0
                    for bi, (i, j) in enumerate(pairs6):
                        val = ((r_rev[q_new[i]] >> q_new[j]) & 1) ^ s_bits[i] ^ s_bits[j]
                        if val:
                            qb |= 1 << bi
                    if qb in valid_qbits:
                        # Explicitly construct the full 20-vertex transformed tournament and verify 16 -> U and atom counts!
                        # Step A: permute Q (fixing U)
                        p20 = list(range(16)) + q_new
                        t20 = [0] * 20
                        for i in range(20):
                            m = 0
                            ri = r_rev[p20[i]]
                            for j in range(20):
                                if (ri >> p20[j]) & 1:
                                    m |= 1 << j
                            t20[i] = m
                        # Step B: Seidel-switch swQ on Q and switch every u in U with u -> 16!
                        sw20 = (swQ << 17)
                        for u in range(16):
                            if not ((t20[16] >> u) & 1):
                                sw20 |= 1 << u
                        t20 = switch_rows_n(t20, sw20, 20)
                        require_tournament_rows(t20, 20)
                        if (t20[16] & FULL16) != FULL16:
                            fail("q_canon_set normalizer failed to achieve 16 -> U")
                        qb_chk = 0
                        for bi, (i, j) in enumerate(pairs6):
                            if (t20[16 + i] >> (16 + j)) & 1:
                                qb_chk |= 1 << bi
                        if qb_chk != qb:
                            fail("q_canon_set normalizer Q-bits mismatch")
                        found_norm = True
                        break
                if found_norm:
                    break
            if found_norm:
                break
        if not found_norm:
            fail("Adversarial q_canon_set normalization failed on random 20-tournament")

    # 3. 500 trials of 2-swap counts and 2/3-vertex H_11 predicate cross-checks on random normalized 20-tournaments
    for _ in range(500):
        rows = [0] * 20
        for i in range(20):
            for j in range(i + 1, 20):
                if rng.randrange(2):
                    rows[i] |= 1 << j
                else:
                    rows[j] |= 1 << i
        # Switch u in U so 16 -> U
        sw = 0
        for u in range(16):
            if not ((rows[16] >> u) & 1):
                sw |= 1 << u
        rows = switch_rows_n(rows, sw, 20)
        q_rows20 = rows[16:20]
        # Build precomputed q3_pre and q2_pre exactly as in Case 2
        q3_pre = []
        for q_out in range(4):
            rp, o1, o2 = [q for q in range(4) if q != q_out]
            base = ALL20 ^ ((1 << (16 + rp)) | (1 << (16 + o1)) | (1 << (16 + o2)))
            r0 = q_rows20[rp]
            d1 = r0 ^ q_rows20[o1]
            d2 = r0 ^ q_rows20[o2]
            a0 = base & ~d1
            a1 = base & d1
            q3_pre.append((q_out, r0, a0 & ~d2, a1 & ~d2, a0 & d2, a1 & d2))
        q2_pre = []
        for q1 in range(4):
            for q2 in range(q1 + 1, 4):
                base = ALL20 ^ ((1 << (16 + q1)) | (1 << (16 + q2)))
                r0 = q_rows20[q1]
                d1 = r0 ^ q_rows20[q2]
                q2_pre.append((q1, q2, r0, base & ~d1, base & d1))

        # Check 2-vertex (u, v) against brute force:
        u, v, w = sample_range_int(rng, 0, 16, 3)
        ru, rv, rw = rows[u], rows[v], rows[w]
        keep2 = ALL20 ^ ((1 << u) | (1 << v))
        for q_out, r0, b00, b10, b01, b11 in q3_pre:
            rp, o1, o2 = [q for q in range(4) if q != q_out]
            d3 = r0 ^ ru
            dp = r0 ^ rv
            c = [0] * 16
            for idx, bm in enumerate((b00 & keep2, b10 & keep2, b01 & keep2, b11 & keep2)):
                m0 = bm & ~d3
                m1 = bm & d3
                c[idx] = (m0 & ~dp).bit_count()
                c[idx | 8] = (m0 & dp).bit_count()
                c[idx | 4] = (m1 & ~dp).bit_count()
                c[idx | 12] = (m1 & dp).bit_count()
            brute = check_s5_fails_H11(rows[16 + rp], rows[16 + o1], rows[16 + o2], ru, rv, 16 + rp, 16 + o1, 16 + o2, u, v)
            if fails_all_5_H11_fast(c) != brute:
                fail("2-vertex H_11 precomputed mask mismatch")
        for q1, q2, r0, a0, a1 in q2_pre:
            d2 = r0 ^ ru
            d3 = r0 ^ rv
            b00 = (a0 & ~d2) & keep2
            b10 = (a1 & ~d2) & keep2
            b01 = (a0 & d2) & keep2
            b11 = (a1 & d2) & keep2
            t_fast = (
                (b00 & ~d3).bit_count(), (b10 & ~d3).bit_count(),
                (b01 & ~d3).bit_count(), (b11 & ~d3).bit_count(),
                (b00 & d3).bit_count(), (b10 & d3).bit_count(),
                (b01 & d3).bit_count(), (b11 & d3).bit_count(),
            )
            # Brute count for 4-set (16+q1, 16+q2, u, v)
            bc = [0] * 8
            for z in range(20):
                if z in (16 + q1, 16 + q2, u, v):
                    continue
                lr = (rows[16 + q1] >> z) & 1
                code = (lr ^ ((rows[16 + q2] >> z) & 1)) | ((lr ^ ((ru >> z) & 1)) << 1) | ((lr ^ ((rv >> z) & 1)) << 2)
                bc[code] += 1
            if t_fast != tuple(bc):
                fail("2-swap rank count mismatch")
        # Check 3-vertex (u, v, w) against brute force:
        keep3 = ALL20 ^ ((1 << u) | (1 << v) | (1 << w))
        for q1, q2, r0, a0, a1 in q2_pre:
            d2 = r0 ^ ru
            d3 = r0 ^ rv
            dp = r0 ^ rw
            b00 = (a0 & ~d2) & keep3
            b10 = (a1 & ~d2) & keep3
            b01 = (a0 & d2) & keep3
            b11 = (a1 & d2) & keep3
            c = [0] * 16
            for idx, bm in enumerate((b00, b10, b01, b11)):
                m0 = bm & ~d3
                m1 = bm & d3
                c[idx] = (m0 & ~dp).bit_count()
                c[idx | 8] = (m0 & dp).bit_count()
                c[idx | 4] = (m1 & ~dp).bit_count()
                c[idx | 12] = (m1 & dp).bit_count()
            brute = check_s5_fails_H11(rows[16 + q1], rows[16 + q2], ru, rv, rw, 16 + q1, 16 + q2, u, v, w)
            if fails_all_5_H11_fast(c) != brute:
                fail("3-vertex H_11 precomputed mask mismatch")

    # 4. Non-vacuity witnesses: T_4[R_5^4] (genuine Case 2!) and T_7[C_3^6, T_2] (genuine Case 1!)
    R5 = [0b00110, 0b01100, 0b11000, 0b10001, 0b00011]
    C3 = [0b010, 0b100, 0b001]
    T2 = [0b10, 0b00]
    nv_c2 = make_blowup([R5, R5, R5, R5])
    nv_c1 = make_blowup([C3, C3, C3, C3, C3, C3, T2])
    if not is_H11_free_20(nv_c2) or not is_H11_free_20(nv_c1):
        fail("Non-vacuity witnesses are not H_11^(15)-free")
    nv_c1_19 = [row & ((1 << 19) - 1) for row in nv_c1[:19]]
    if not is_H10_free_19(nv_c1_19):
        fail("Case-1 non-vacuity witness has no claimed H_10^(15)-free deletion")
    # Confirm T_4[R_5^4] has 0/20 H_10^(15)-free 19-deletions (true Case 2!)
    for del_v in range(20):
        verts = [x for x in range(20) if x != del_v]
        r19 = [0] * 19
        for i, vi in enumerate(verts):
            m = 0
            rvi = nv_c2[vi]
            for j, vj in enumerate(verts):
                if (rvi >> vj) & 1:
                    m |= 1 << j
            r19[i] = m
        if is_H10_free_19(r19):
            fail("T_4[R_5^4] unexpectedly had an H_10^(15)-free 19-deletion")
    ci_c2 = certify_leaf_42_gf32_strict(nv_c2)
    ci_c1 = certify_leaf_42_gf32_strict(nv_c1)
    print(
        f"  2.0 PASS: 829 Case-2 orbits (111,371 lookup tuples); 1,000/1,000 fails_all_5_H11 checks; "
        f"500/500 adversarial q_canon_set normalizations; 500 trials of 2-swap counts and 2/3-vertex H_11 predicate cross-checks; "
        f"T_4[R_5^4] (Case 2, pt #{ci_c2}) & T_7[C_3^6,T_2] (Case 1, pt #{ci_c1}) CERTIFIED ({fmt_elapsed_ns(time.monotonic_ns() - t0)})!",
        flush=True,
    )
    return orbits20, rank_map20


# =============================================================================
# Section 2.1: Case 1 — Reconstruct 403 N=18 -> 61 Classes -> 166 N=19 ->
#              9 Verified Canonical Classes (166/166 171-Arc Witnesses) ->
#              3,621 Directly GF(32)-Certified Case-1 Leaves
# =============================================================================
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
    FULL19 = (1 << 19) - 1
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


FAST_Q4_19 = (
    (0, 1, 2, 3), (0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15),
    (4, 9, 14, 18), (0, 5, 10, 15), (1, 6, 11, 16), (2, 7, 12, 17), (3, 8, 13, 18),
    (0, 2, 5, 9), (1, 3, 6, 10), (4, 7, 11, 16), (5, 8, 12, 17), (6, 9, 13, 18),
    (0, 6, 12, 18), (1, 4, 10, 17), (2, 5, 11, 18), (3, 6, 14, 17), (0, 7, 13, 16),
    (1, 7, 12, 15), (2, 8, 14, 16), (3, 9, 15, 18), (4, 10, 13, 17), (5, 11, 14, 16),
    (0, 3, 8, 14), (1, 2, 9, 16), (4, 5, 12, 18), (6, 7, 15, 17), (8, 10, 15, 18),
)


def _worker_n20_c1(rep_idx):
    rows19 = _N20_CANON19[rep_idx]
    FULL19 = (1 << 19) - 1
    fast4 = []
    for a, b, c, d in FAST_Q4_19:
        ra = rows19[a]
        d1 = ra ^ rows19[b]
        d2 = ra ^ rows19[c]
        d3 = ra ^ rows19[d]
        m15 = FULL19 ^ ((1 << a) | (1 << b) | (1 << c) | (1 << d))
        a0 = m15 & ~d1
        a1 = m15 & d1
        b00 = a0 & ~d2
        b10 = a1 & ~d2
        b01 = a0 & d2
        b11 = a1 & d2
        fast4.append((ra & m15, (b00 & ~d3, b10 & ~d3, b01 & ~d3, b11 & ~d3, b00 & d3, b10 & d3, b01 & d3, b11 & d3)))
    hist = {}
    n_leaves = 0
    for m_hi in range(1 << 18):
        m = m_hi << 1
        dead = False
        for ram, es in fast4:
            dp = ram ^ m
            cnt = (
                (es[0] & ~dp).bit_count(), (es[1] & ~dp).bit_count(),
                (es[2] & ~dp).bit_count(), (es[3] & ~dp).bit_count(),
                (es[4] & ~dp).bit_count(), (es[5] & ~dp).bit_count(),
                (es[6] & ~dp).bit_count(), (es[7] & ~dp).bit_count(),
                (es[0] & dp).bit_count(), (es[1] & dp).bit_count(),
                (es[2] & dp).bit_count(), (es[3] & dp).bit_count(),
                (es[4] & dp).bit_count(), (es[5] & dp).bit_count(),
                (es[6] & dp).bit_count(), (es[7] & dp).bit_count(),
            )
            if not fails_all_5_H11_fast(cnt):
                dead = True
                break
        if dead:
            continue
        r20 = [rows19[u] | ((((m >> u) & 1) ^ 1) << 19) for u in range(19)] + [m]
        if is_H11_free_20(r20):
            ps_idx = certify_leaf_42_gf32_strict(r20)
            hist[ps_idx] = hist.get(ps_idx, 0) + 1
            n_leaves += 1
    return rep_idx, n_leaves, hist


def run_parallel_or_seq(func, items, n_workers, chunksize=1):
    if n_workers > 1 and "fork" in multiprocessing.get_all_start_methods():
        ctx = multiprocessing.get_context("fork")
        with ctx.Pool(n_workers) as pool:
            return pool.map(func, items, chunksize=chunksize)
    return [func(x) for x in items]


def run_section_2_1(n_workers):
    print("\n=== Section 2.1: Case 1 (Reconstruct 403 N=18 -> 166 N=19 -> 9 Classes -> 3,621 Certified Leaves) ===")
    t0 = time.monotonic_ns()

    # 2.1a: Reconstruct all 403 H_9^(14)-free 18-tournaments -> 61 canonical 18-classes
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
    print(f"  2.1a PASS: 403/403 H_9^(14)-free 18-tournaments (153-arc witnesses) -> 61 classes ({fmt_elapsed_ns(time.monotonic_ns() - t0)})!", flush=True)

    # 2.1b: Reconstruct all 166 H_10^(15)-free 19-tournaments -> 9 canonical 19-classes (166/166 171-arc witnesses!)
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
    print(f"  2.1b PASS: 166/166 H_10^(15)-free 19-tournaments (171-arc witnesses) -> 9 canonical classes ({fmt_elapsed_ns(time.monotonic_ns() - t1)})!", flush=True)

    # 2.1c: Soundness cross-check of Case-1 fast4 prefilter on 500 random 1-extensions
    rng = random.Random(2014321)
    rep_chk = canon19[0]
    FULL19 = (1 << 19) - 1
    f4_chk = []
    for a, b, c, d in FAST_Q4_19:
        ra = rep_chk[a]
        d1 = ra ^ rep_chk[b]
        d2 = ra ^ rep_chk[c]
        d3 = ra ^ rep_chk[d]
        m15 = FULL19 ^ ((1 << a) | (1 << b) | (1 << c) | (1 << d))
        a0 = m15 & ~d1
        a1 = m15 & d1
        b00 = a0 & ~d2
        b10 = a1 & ~d2
        b01 = a0 & d2
        b11 = a1 & d2
        f4_chk.append((ra & m15, (b00 & ~d3, b10 & ~d3, b01 & ~d3, b11 & ~d3, b00 & d3, b10 & d3, b01 & d3, b11 & d3)))
    for _ in range(500):
        m = rng.randrange(1 << 18) << 1
        rej = False
        for ram, es in f4_chk:
            dp = ram ^ m
            cnt = (
                (es[0] & ~dp).bit_count(), (es[1] & ~dp).bit_count(),
                (es[2] & ~dp).bit_count(), (es[3] & ~dp).bit_count(),
                (es[4] & ~dp).bit_count(), (es[5] & ~dp).bit_count(),
                (es[6] & ~dp).bit_count(), (es[7] & ~dp).bit_count(),
                (es[0] & dp).bit_count(), (es[1] & dp).bit_count(),
                (es[2] & dp).bit_count(), (es[3] & dp).bit_count(),
                (es[4] & dp).bit_count(), (es[5] & dp).bit_count(),
                (es[6] & dp).bit_count(), (es[7] & dp).bit_count(),
            )
            if not fails_all_5_H11_fast(cnt):
                rej = True
                break
        if rej:
            r20 = [rep_chk[u] | ((((m >> u) & 1) ^ 1) << 19) for u in range(19)] + [m]
            if is_H11_free_20(r20):
                fail("Case-1 fast4 prefilter falsely rejected an H_11^(15)-free 1-extension!")

    # 2.1d: Exhaustive scan of all 9 * 2^18 = 2,359,296 1-extensions + direct GF(32) certification
    t2 = time.monotonic_ns()
    _N20_CANON19[:] = canon19
    res_c1 = run_parallel_or_seq(_worker_n20_c1, list(range(9)), n_workers, chunksize=1)
    tot_c1 = 0
    hist_c1 = {}
    per_rep = []
    for rep_idx, nl, h in sorted(res_c1):
        tot_c1 += nl
        per_rep.append(nl)
        for k, v in h.items():
            hist_c1[k] = hist_c1.get(k, 0) + v
    if tot_c1 != 3621:
        fail(f"Expected 3,621 Case-1 leaves, got {tot_c1} (per_rep={per_rep})")
    print(
        f"  2.1c PASS: Scanned all 9 * 2^18 = 2,359,296 extensions -> 3,621/3,621 Case-1 leaves "
        f"DIRECTLY 42x42 GF(32)-CERTIFIED (per_rep={per_rep}, pts={dict(sorted(hist_c1.items()))}, {fmt_elapsed_ns(time.monotonic_ns() - t2)})!",
        flush=True,
    )
    return tot_c1, hist_c1


# =============================================================================
# Section 2.2: Case 2 — All 829 Ranked 4-Set Case-2 G_{192}-Orbits of 16 ->
#              Uncapped AC-3 + MRV Backtracking -> Direct GF(32) Certification
# =============================================================================
def _worker_n20_c2(orb_idx):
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
    good_b_by_atom = {}
    for a in range(8):
        if c16[a] == 0:
            continue
        c15 = list(c16)
        c15[a] -= 1
        good = set()

        def dfs(idx, cur, bs):
            if idx == 8:
                if fails_all_5_H11_fast(cur):
                    good.add(tuple(bs))
                return
            ci = c15[idx]
            for b in range(ci + 1):
                cur[idx] = ci - b
                cur[idx + 8] = b
                bs.append(b)
                dfs(idx + 1, cur, bs)
                bs.pop()

        dfs(0, [0] * 16, [])
        good_b_by_atom[a] = good

    all16 = (1 << 16) - 1
    q_rows_U = [all16, 0, 0, 0]
    for u in range(16):
        a = atom_of[u]
        if not (a & 1):
            q_rows_U[1] |= 1 << u
        if not ((a >> 1) & 1):
            q_rows_U[2] |= 1 << u
        if not ((a >> 2) & 1):
            q_rows_U[3] |= 1 << u
    u_to_Q_bits = []
    for u in range(16):
        bits = 0
        for q in range(4):
            if not ((q_rows_U[q] >> u) & 1):
                bits |= 1 << (16 + q)
        u_to_Q_bits.append(bits)

    # Precompute atom_opts once per vertex u (independent of qmat!)
    u_atom_opts = []
    for u in range(16):
        a = atom_of[u]
        pos = atoms[a].index(u)
        req1 = 0
        req0 = 1 << u
        if pos > 0:
            req0 |= 1 << atoms[a][pos - 1]
        if pos + 1 < len(atoms[a]):
            req1 |= 1 << atoms[a][pos + 1]
        atom_opts = []
        for i in range(8):
            vs = [v for v in atoms[i] if v != u]
            by_cnt = [[] for _ in range(len(vs) + 1)]
            free_vs = [v for v in vs if not (((req0 | req1) >> v) & 1)]
            base_m = sum(1 << v for v in vs if (req1 >> v) & 1)
            base_c = base_m.bit_count()
            for sub in range(1 << len(free_vs)):
                m = base_m
                for idx_f, fv in enumerate(free_vs):
                    if (sub >> idx_f) & 1:
                        m |= 1 << fv
                by_cnt[base_c + sub.bit_count()].append(m)
            atom_opts.append(by_cnt)
        u_atom_opts.append(atom_opts)

    total_nodes = 0
    total_leaves = 0
    hist = {}
    for _, qmat in q_reps:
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
            ok_bs = set()
            for bs in good_b_by_atom[a]:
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
                    rk = rank_map.get(tuple(nc))
                    if rk is not None and rk < orb_idx:
                        bad = True
                        break
                if not bad:
                    ok_bs.add(bs)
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

        q3_pre = []
        for q_out in range(4):
            rp, o1, o2 = [q for q in range(4) if q != q_out]
            base = ALL20 ^ ((1 << (16 + rp)) | (1 << (16 + o1)) | (1 << (16 + o2)))
            r0 = q_rows20[rp]
            d1 = r0 ^ q_rows20[o1]
            d2 = r0 ^ q_rows20[o2]
            a0 = base & ~d1
            a1 = base & d1
            q3_pre.append((r0, a0 & ~d2, a1 & ~d2, a0 & d2, a1 & d2))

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
            if orb_idx > 0:
                for r0, a0, a1 in q2_pre:
                    d2 = r0 ^ ru
                    d3 = r0 ^ rv
                    b00 = (a0 & ~d2) & keep
                    b10 = (a1 & ~d2) & keep
                    b01 = (a0 & d2) & keep
                    b11 = (a1 & d2) & keep
                    t = (
                        (b00 & ~d3).bit_count(), (b10 & ~d3).bit_count(),
                        (b01 & ~d3).bit_count(), (b11 & ~d3).bit_count(),
                        (b00 & d3).bit_count(), (b10 & d3).bit_count(),
                        (b01 & d3).bit_count(), (b11 & d3).bit_count(),
                    )
                    rk = rank_map.get(t)
                    if rk is not None and rk < orb_idx:
                        return False
            for r0, b00, b10, b01, b11 in q3_pre:
                d3 = r0 ^ ru
                dp = r0 ^ rv
                c = [0] * 16
                for idx, bm in enumerate((b00 & keep, b10 & keep, b01 & keep, b11 & keep)):
                    m0 = bm & ~d3
                    m1 = bm & d3
                    c[idx] = (m0 & ~dp).bit_count()
                    c[idx | 8] = (m0 & dp).bit_count()
                    c[idx | 4] = (m1 & ~dp).bit_count()
                    c[idx | 12] = (m1 & dp).bit_count()
                if not fails_all_5_H11_fast(c):
                    return False
            return True

        # 2-round early-exit pairwise AC-3 on pairs with product <= 25,000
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
            if orb_idx > 0:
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
                    t = (
                        (b00 & ~d3).bit_count(), (b10 & ~d3).bit_count(),
                        (b01 & ~d3).bit_count(), (b11 & ~d3).bit_count(),
                        (b00 & d3).bit_count(), (b10 & d3).bit_count(),
                        (b01 & d3).bit_count(), (b11 & d3).bit_count(),
                    )
                    rk = rank_map.get(t)
                    if rk is not None and rk < orb_idx:
                        return False
            for r0, a0, a1 in q2_pre:
                d2 = r0 ^ ru
                d3 = r0 ^ rv
                dp = r0 ^ rw
                b00 = (a0 & ~d2) & keep
                b10 = (a1 & ~d2) & keep
                b01 = (a0 & d2) & keep
                b11 = (a1 & d2) & keep
                c = [0] * 16
                for idx, bm in enumerate((b00, b10, b01, b11)):
                    m0 = bm & ~d3
                    m1 = bm & d3
                    c[idx] = (m0 & ~dp).bit_count()
                    c[idx | 8] = (m0 & dp).bit_count()
                    c[idx | 4] = (m1 & ~dp).bit_count()
                    c[idx | 12] = (m1 & dp).bit_count()
                if not fails_all_5_H11_fast(c):
                    return False
            return True

        def mrv(cur_doms, depth):
            nonlocal total_nodes, total_leaves
            if depth == 16:
                rows20 = assigned + q_rows20
                ps_idx = certify_leaf_42_gf32_strict(rows20)
                hist[ps_idx] = hist.get(ps_idx, 0) + 1
                total_leaves += 1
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
                assigned[best_u] = ru
                assigned_list.append((best_u, ru))
                nxt = [None] * 16
                ok = True
                for v in range(16):
                    if assigned[v] is not None:
                        continue
                    nd = [rv for rv in cur_doms[v] if pair_ok(best_u, ru, v, rv)]
                    if not nd:
                        ok = False
                        break
                    nxt[v] = nd
                if ok:
                    mrv(nxt, depth + 1)
                assigned_list.pop()
                assigned[best_u] = None

        mrv(doms, 0)
    return orb_idx, total_nodes, total_leaves, hist


def run_section_2_2(orbits20, rank_map20, n_workers):
    print(f"\n=== Section 2.2: Case 2 (All 829 Ranked Case-2 Orbits -> Direct 42x42 GF(32) Certification, workers={n_workers}) ===")
    t0 = time.monotonic_ns()
    _N20_ORBITS[:] = orbits20
    _N20_RANKMAP.clear()
    _N20_RANKMAP.update(rank_map20)

    if n_workers > 1 and "fork" in multiprocessing.get_all_start_methods():
        ctx = multiprocessing.get_context("fork")
        results = []
        done = 0
        with ctx.Pool(n_workers) as pool:
            for item in pool.imap_unordered(_worker_n20_c2, range(829), chunksize=4):
                results.append(item)
                done += 1
                if done % 200 == 0 or done == 829:
                    print(
                        f"  Case-2 progress: {done}/829 orbits done ({fmt_elapsed_ns(time.monotonic_ns() - t0)})",
                        flush=True,
                    )
    else:
        results = []
        for idx in range(829):
            results.append(_worker_n20_c2(idx))
            if (idx + 1) % 200 == 0 or (idx + 1) == 829:
                print(
                    f"  Case-2 progress: {idx + 1}/829 orbits done ({fmt_elapsed_ns(time.monotonic_ns() - t0)})",
                    flush=True,
                )

    results.sort()
    zero_orbs = 0
    tot_nodes = 0
    tot_leaves = 0
    hist_c2 = {}
    for _, nodes, nl, h in results:
        if nodes == 0:
            zero_orbs += 1
        tot_nodes += nodes
        tot_leaves += nl
        for k, v in h.items():
            hist_c2[k] = hist_c2.get(k, 0) + v

    if zero_orbs != 526 or tot_nodes != 148333 or tot_leaves != 17223:
        fail(
            f"Case-2 count guard mismatch: zero_orbs={zero_orbs} (exp 526), "
            f"nodes={tot_nodes} (exp 148333), leaves={tot_leaves} (exp 17223)"
        )
    print(
        f"  2.2 PASS: All 829 Case-2 orbits exhausted ({zero_orbs}/829 zero-node orbits, "
        f"{tot_nodes} MRV nodes) -> {tot_leaves}/{tot_leaves} Case-2 leaves DIRECTLY 42x42 GF(32)-CERTIFIED "
        f"(pts={dict(sorted(hist_c2.items()))}, {fmt_elapsed_ns(time.monotonic_ns() - t0)})!",
        flush=True,
    )
    return tot_leaves, hist_c2


def main():
    t_all = time.monotonic_ns()
    cpu_cnt = os.cpu_count()
    n_workers = 1 if (cpu_cnt is None or cpu_cnt < 2) else (6 if cpu_cnt >= 6 else cpu_cnt)
    run_section_0()
    run_section_1()
    orbits20, rank_map20 = run_section_2_0()
    c1_leaves, hist_c1 = run_section_2_1(n_workers)
    c2_leaves, hist_c2 = run_section_2_2(orbits20, rank_map20, n_workers)
    tot = c1_leaves + c2_leaves
    if c1_leaves != 3621 or c2_leaves != 17223 or tot != 20844:
        fail(f"Final count guard mismatch: c1={c1_leaves}, c2={c2_leaves}, tot={tot}")
    print(
        f"\nALL CHECKS PASSED: Conjecture D at N = 20, (14, 3) PROVED & CERTIFIED "
        f"(Case 1: 3,621/3,621 {dict(sorted(hist_c1.items()))}; "
        f"Case 2: 17,223/17,223 {dict(sorted(hist_c2.items()))}; "
        f"Total: 20,844/20,844 leaves directly 42x42 GF(32)-certified, "
        f"elapsed {fmt_elapsed_ns(time.monotonic_ns() - t_all)})!",
        flush=True,
    )


if __name__ == "__main__":
    main()
