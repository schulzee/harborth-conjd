#!/usr/bin/env python3
"""
Standalone Pure-Stdlib Verifier for Conjecture D at N = 21, (14, 4)
(First-Ever Non-Trivial e_2 >= 3 Theorem at N = 21; Zero SAT, Weight-Dependent
 Double-Bordered 58x58 Single-Scale 2-Coalesce + 1-Peel N = 21 -> 17 onto
 Prop. 4.6 (N = 17, (11, 3)), Zero-Slack Edmonds M_{aff(F_2^3)}^{v 3} v M_{aff(F_2^2)} v M_{T_1}
 Criterion, Exhaustive Zero-SAT Reconstruction N = 17 -> 18 -> 19 -> 20 -> 21,
 and Direct Every-Leaf 56x56 GF(32) B * B^{-1} = I_56 Certification).

Self-contained verification script (pure Python stdlib, literal zero floats,
zero division operators, zero assert statements, zero SAT solvers).
Must pass bare:  python3 -B -O -W error verifiers/verify_conjd_n21_144_pure.py

Structure:
  - Section 0: Exact GF(2^16) & GF(32) primitivity, 1,024-pair MUL32 check,
      0**k (k <= 0) rejection, exactness-tagged strict Laurent series regression
      (including large-P 10^9/10^12 checks), and bridge/invariance (Lemma 2.2 / Thm. 2.3) checks on
      BOTH the unbordered 56x56 B^{(3)}_{21,L}|_{P_{13,3}} AND the weight-dependent
      double-bordered 58x58 N^{(g_1, g_2)}_{21,L} (alternating, exact Seidel-switching
      and global arc-reversal invariance).
  - Section 1: Exact algebra spot-checks corroborating Prop. 5.13, Steps 1 and 2:
      * Prop. 5.13 Step 1 (coalesce): exact eps^{-28} 2-coalescing N = 21 -> 19 of 58x58 N^{(g_1,g_2)}_{21,L}
        in transformed basis (2 distinct (alpha_1, alpha_2) pairs on 2 random 21-tournaments).
      * Prop. 5.13 Step 1 (peel): exact single-scale t^{-176} peel (w_r = a_r t^{-2}, w_p = a_p t^{-2})
        N = 19 -> 17 onto Prop. 4.6 (N = 17, (11, 3)) (34x34 N^{(1)}_{17, L|_R}) in transformed
        basis (2 distinct (a_r, a_p) pairs on 2 random 21-tournaments).
      * Prop. 5.13 Step 2: exhaustive check of all 70 4-subsets of F_2^3 (56 affine bases + 14 planes)
        and all 4 3-subsets of F_2^2; exhaustive GF(2^16) check of all 2,432 G_{192}-orbits of
        17 with at most one coordinate above 5 (containing all 862 capped orbits with max <= 5:
        766 winning, 96 capped losing, plus 1,570 uncapped losing, 0 mismatches); explicit
        zero-slack B_1 + B_2 + B_3 + B_4 + U_2 packings on all 1,510/1,510 winning B_{aff}-orbits
        of 17; 12 exact eps^{18} Hermite-Lagrange Laurent checks + 6 exact delta^3 M_{U_5} checks.
  - Section 2.0: Case-2 orbit setup & independent cross-checks:
      * Enumerate all 278 ranked Case-2 G_{192}-orbits of 17 (41,328 lookup tuples, all 278
        having max == 6) and verify G_{192}-invariance of crit_543_17 across all 1,044 orbits
        of c^{(16)} + e_x.
      * Cross-check fast 12-case crit_543_17 against explicit 24-map S_4 reference on 1,000
        random 8-atom vectors of sum 17.
      * Adversarial normalization test of q_canon_set(c17) on 500 random 21-tournaments
        (including explicit post-reversal U-switch verification).
      * 500 random trials cross-checking 2-swap and 3-swap counts against brute force.
      * Non-vacuity checks on T_7[C_3^7] (Case 1, 21/21 H_{11}^{(16)}-free 20-deletions)
        and T_3[QR_7^3] (Case 2, 0/21 H_{11}^{(16)}-free 20-deletions), both directly
        56x56 GF(32)-certified.
  - Section 2.1 (Case 1):
      * Operationally standalone reconstruction (no external data dependency) from the 4
        classified N = 17 seeds (completeness uses the cited N = 17, N = 18, and N = 19 Case-2
        classifications): 403/403 H_9^{(14)}-free 18-tournaments (153-arc witnesses) ->
        61 canonical 18-classes -> 166/166 H_{10}^{(15)}-free 19-tournaments (171-arc witnesses)
        -> 9 canonical 19-classes -> 70 Case-1 + 581 Case-2 = 651/651 H_{11}^{(16)}-free
        20-tournaments (explicit 190-arc witnesses, including identity checks on all 67 reps)
        -> 67 canonical 20-classes.
      * Soundness cross-check of Case-1 hot4 + fast3 prefilter on 500 random 1-extensions.
      * Exhaustively scan all 67 * 2^19 = 35,127,296 1-extensions -> 786/786 surviving Case-1
        leaves validated and directly certified via 56x56 GF(32) B * B^{-1} = I_56.
  - Section 2.2 (Case 2):
      * Exhaustively search all 278 ranked Case-2 G_{192}-orbits of 17 (q_canon_set + surv_b +
        2-round early-exit pairwise AC-3 + uncapped MRV with 2/3-swap pruning + full
        H_{12}^{(17)}-freeness check) -> 176/278 dead at 0 nodes, 102 active, 460,110 total MRV
        nodes -> 4,071/4,071 surviving Case-2 leaves validated and directly certified via 56x56
        GF(32) B * B^{-1} = I_56.
  - Final runtime guards: 786 Case-1 + 4,071 Case-2 = 4,857/4,857 directly certified leaves.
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
# Section 1: Exact Algebra Spot-Checks (Prop. 5.13, Steps 1 and 2)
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





def hankel_rect_gf16(ws, lam, subset, n_rows, n_cols):
    M = [[0] * n_cols for _ in range(n_rows)]
    deg = n_rows + n_cols - 1
    for q in subset:
        w = ws[q]
        v = lam[q]
        pows = [v]
        for _ in range(deg - 1):
            pows.append(gf16_mul(pows[-1], w))
        for r in range(n_rows):
            Mr = M[r]
            for c in range(n_cols):
                Mr[c] ^= pows[r + c]
    return M



def is_aff_base_4(quad):
    a, b, c, d = quad
    return len({a, b, c, d}) == 4 and (a ^ b ^ c ^ d) != 0


AFF_QUADS_F2_3 = tuple(q for q in itertools.combinations(range(8), 4) if is_aff_base_4(q))
if len(AFF_QUADS_F2_3) != 56:
    fail("Expected 56 affine bases in F_2^3")


def crit_443_fixed_p(c0, c1, c2, c3, c4, c5, c6, c7):
    """Exact Edmonds M_{aff(F_2^3)}^{v 3} v M_{aff(F_2^2)} criterion for fixed p (bit 2)."""
    if c0 > 5 or c1 > 5 or c2 > 5 or c3 > 5 or c4 > 5 or c5 > 5 or c6 > 5 or c7 > 5:
        return False
    if c0 + c4 > 8 or c1 + c5 > 8 or c2 + c6 > 8 or c3 + c7 > 8:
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
    if w1 < 4 or w1 > 12:
        return False
    w2 = c2 + c3 + c6 + c7
    if w2 < 4 or w2 > 12:
        return False
    w3 = c1 + c2 + c5 + c6
    if w3 < 4 or w3 > 12:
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
    return True


def crit_443_16(c0, c1, c2, c3, c4, c5, c6, c7):
    """Exact G_{192}-invariant criterion: at least one of the 4 choices of p in Q
    (vertical directions d in {4, 1, 2, 7}) satisfies crit_443_fixed_p."""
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



def _poly_mul_gf16(p, q):
    res = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                if b:
                    res[i + j] ^= gf16_mul(a, b)
    return res


def _poly_pow_gf16(p, e):
    res = [1]
    for _ in range(e):
        res = _poly_mul_gf16(res, p)
    return res





def build_N58_21_gf16(L, ws):
    """Build 58x58 weight-dependent double-bordered N^{(g_1, g_2)}_{21, L} over GF(2^16)
    with g_1(X, Y) = (X + w_{19})(X + w_{20})(X + w_{18})(Y + w_{17}), g_2(X, Y) = 1."""
    n = 21
    lam = lagrange_weights_gf16(ws)
    wp = [[1] for _ in range(n)]
    for u in range(n):
        for _ in range(18):
            wp[u].append(gf16_mul(wp[u][-1], ws[u]))
    pairs = [(i, j) for i in range(14) for j in range(4)]  # 56
    M = [[0] * 58 for _ in range(58)]
    for p in range(n):
        pr = ws[p] ^ ws[17]
        for q in range(n):
            if L[p][q] == 0:
                continue
            d = ws[p] ^ ws[q]
            d2 = gf16_mul(d, d)
            d3 = gf16_mul(d2, d)
            ll = gf16_mul(lam[p], lam[q])
            wt2 = gf16_mul(ll, d2)
            wt3 = gf16_mul(ll, d3)
            g1_qp = gf16_mul(
                gf16_mul(gf16_mul(ws[q] ^ ws[19], ws[q] ^ ws[20]), ws[q] ^ ws[18]),
                pr,
            )
            wt2_g1 = gf16_mul(wt2, g1_qp)
            for ri, (i1, j1) in enumerate(pairs):
                f_pq = gf16_mul(wp[p][i1], wp[q][j1])
                v1 = gf16_mul(wt3, f_pq)
                Mr = M[ri]
                for ci, (i2, j2) in enumerate(pairs):
                    Mr[ci] ^= gf16_mul(v1, gf16_mul(wp[q][i2], wp[p][j2]))
                v21 = gf16_mul(wt2_g1, f_pq)
                Mr[56] ^= v21
                M[56][ri] ^= v21
                v22 = gf16_mul(wt2, f_pq)
                Mr[57] ^= v22
                M[57][ri] ^= v22
    return M


def build_N34_17_gf16(L17, w17):
    """Build 34x34 single-bordered N^{(1)}_{17, L17} on P_{10, 2} + K over GF(2^16)."""
    lam = lagrange_weights_gf16(w17)
    wp = [[1] for _ in range(17)]
    for u in range(17):
        for _ in range(15):
            wp[u].append(gf16_mul(wp[u][-1], w17[u]))
    pairs = [(i, j) for i in range(11) for j in range(3)]  # 33
    M = [[0] * 34 for _ in range(34)]
    for p in range(17):
        for q in range(17):
            if L17[p][q] == 0:
                continue
            d = w17[p] ^ w17[q]
            d2 = gf16_mul(d, d)
            d3 = gf16_mul(d2, d)
            ll = gf16_mul(lam[p], lam[q])
            wt2 = gf16_mul(ll, d2)
            wt3 = gf16_mul(ll, d3)
            for ri, (i1, j1) in enumerate(pairs):
                f_pq = gf16_mul(wp[p][i1], wp[q][j1])
                v1 = gf16_mul(wt3, f_pq)
                Mr = M[ri]
                for ci, (i2, j2) in enumerate(pairs):
                    Mr[ci] ^= gf16_mul(v1, gf16_mul(wp[q][i2], wp[p][j2]))
                v2 = gf16_mul(wt2, f_pq)
                Mr[33] ^= v2
                M[33][ri] ^= v2
    return M


def run_section_0_bridge():
    """Verify bridge/invariance (Lemma 2.2 / Thm. 2.3): BOTH 56x56 B^{(3)}_{21,L}|_{P_{13,3}} AND 58x58 N^{(g_1,g_2)}_{21,L}
    are alternating (symmetric, zero diagonal) and entry-for-entry Seidel-switching & arc-reversal invariant."""
    rng = random.Random(2114401)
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

        B56 = build_B3_gf16(21, 13, 3, L, ws)
        for r in range(56):
            if B56[r][r] != 0:
                fail(f"Nonzero diagonal at {r} in B56")
            for c in range(r + 1, 56):
                if B56[r][c] != B56[c][r]:
                    fail(f"Asymmetry at ({r},{c}) in B56")
        if gf16_det(B56) == 0:
            fail(f"Unexpected singular B56 on trial {trial}")
        if build_B3_gf16(21, 13, 3, L_sw, ws) != B56 or build_B3_gf16(21, 13, 3, L_rev, ws) != B56:
            fail(f"B56 invariance failed on trial {trial}")

        N58 = build_N58_21_gf16(L, ws)
        for r in range(58):
            if N58[r][r] != 0:
                fail(f"Nonzero diagonal at {r} in N58")
            for c in range(r + 1, 58):
                if N58[r][c] != N58[c][r]:
                    fail(f"Asymmetry at ({r},{c}) in N58")
        if gf16_det(N58) == 0:
            fail(f"Unexpected singular N58 on trial {trial}")
        if build_N58_21_gf16(L_sw, ws) != N58 or build_N58_21_gf16(L_rev, ws) != N58:
            fail(f"N58 invariance failed on trial {trial}")
    print("  0.1 PASS: Both 56x56 B^{(3)}_{21,L}|_{P_{13,3}} & 58x58 N^{(g_1,g_2)}_{21,L} alternating, Seidel-switching & arc-reversal invariant (3/3 trials)!", flush=True)




# =============================================================================
# Section 1: Exact Algebra Verification (Prop. 5.13, Steps 1 and 2 for N = 21, (14, 4))
# =============================================================================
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


def crit_543_fixed(c0, c1, c2, c3, c4, c5, c6, c7):
    """Exact Borel-invariant zero-slack Edmonds M_{aff(F_2^3)}^{v 3} v M_{aff(F_2^2)} v M_{T_1} criterion."""
    if c0 > 5 or c1 > 5 or c2 > 5 or c3 > 5 or c4 > 5 or c5 > 5 or c6 > 5 or c7 > 5:
        return False
    if c0 + c4 > 8 or c1 + c5 > 8 or c2 + c6 > 8 or c3 + c7 > 8:
        return False
    if c0 + c2 > 9 or c1 + c3 > 9 or c4 + c6 > 9 or c5 + c7 > 9:
        return False
    if c0 + c6 > 9 or c1 + c7 > 9 or c2 + c4 > 9 or c3 + c5 > 9:
        return False
    w1 = c1 + c3 + c5 + c7
    if w1 < 5 or w1 > 12:
        return False
    w2 = c2 + c3 + c6 + c7
    if w2 < 4 or w2 > 13:
        return False
    w3 = c1 + c2 + c5 + c6
    if w3 < 4 or w3 > 13:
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
    return True


def crit_543_17(c0, c1, c2, c3, c4, c5, c6, c7):
    """Exact G_{192}-invariant 12-case check: some ordering of Q = {r, p, a_1, a_2} satisfies crit_543_fixed."""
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


def build_M2_58_gf16(L, wVrem, a1, a2):
    """Exact 58x58 post-2-coalescing matrix M^{(2)}_{58, L} on P_{11, 3} + K^8 + K e_1 + K mu."""
    lam = lagrange_weights_gf16(wVrem)
    wr = wVrem[17]
    wp_val = wVrem[18]
    wp = [[1] for _ in range(19)]
    for u in range(19):
        for _ in range(16):
            wp[u].append(gf16_mul(wp[u][-1], wVrem[u]))
    pairs = [(i, j) for i in range(12) for j in range(4)]  # 48
    M = [[0] * 58 for _ in range(58)]
    for u in range(19):
        ur = wVrem[u] ^ wr
        for v in range(19):
            if L[u][v] == 0:
                continue
            d = wVrem[u] ^ wVrem[v]
            d2 = gf16_mul(d, d)
            d3 = gf16_mul(d2, d)
            ll = gf16_mul(lam[u], lam[v])
            wt2 = gf16_mul(ll, d2)
            wt3 = gf16_mul(ll, d3)
            wt2_g1 = gf16_mul(wt2, gf16_mul(wVrem[v] ^ wp_val, ur))
            for ri, (i1, j1) in enumerate(pairs):
                f_uv = gf16_mul(wp[u][i1], wp[v][j1])
                c3 = gf16_mul(wt3, f_uv)
                Mr = M[ri]
                for ci, (i2, j2) in enumerate(pairs):
                    Mr[ci] ^= gf16_mul(c3, gf16_mul(wp[v][i2], wp[u][j2]))
                v1 = gf16_mul(wt2_g1, f_uv)
                Mr[56] ^= v1
                M[56][ri] ^= v1
    c1 = gf16_inv(gf16_mul(a1, a1 ^ a2))
    c2 = gf16_inv(gf16_mul(a2, a1 ^ a2))
    for k, (ak, ck) in enumerate(((19, c1), (20, c2))):
        Tk = [u for u in range(19) if u != 17 and L[u][ak] != L[u][17]]
        for u in Tk:
            d = wVrem[u] ^ wr
            d2 = gf16_mul(d, d)
            d3 = gf16_mul(d2, d)
            base3 = gf16_mul(lam[u], d3)
            base2 = gf16_mul(ck, gf16_mul(lam[u], d2))
            for ri, (i1, j1) in enumerate(pairs):
                f_ur = gf16_mul(wp[u][i1], wp[17][j1])
                vmu = gf16_mul(base2, f_ur)
                M[ri][57] ^= vmu
                M[57][ri] ^= vmu
                for m in range(4):
                    col = 48 + 4 * k + m
                    vl = gf16_mul(gf16_mul(base3, wp[u][m]), f_ur)
                    M[ri][col] ^= vl
                    M[col][ri] ^= vl
    return M


def check_lemma_1_1_n21_trial(L, wVrem, a1, a2, rp=8):
    """Verify Prop. 5.13 Step 1 (2-coalesce) in transformed basis (Delta_init = eps^14 (a1+a2)^4):
    det(N_tilde) -> lam_r^{18} / (a1^8 a2^8) * det(M^{(2)}_{58, L}) at eps^0."""
    lam_Vrem = lagrange_weights_gf16(wVrem)
    det_M2 = gf16_det(build_M2_58_gf16(L, wVrem, a1, a2))
    if det_M2 == 0:
        fail("Prop. 5.13 Step 1 (2-coalesce) test had det(M^{(2)}_{58,L}) == 0")
    pred = gf16_mul(
        gf16_mul(gf16_pow(lam_Vrem[17], 18), gf16_inv(gf16_mul(gf16_pow(a1, 8), gf16_pow(a2, 8)))),
        det_M2,
    )
    wr = wVrem[17]
    ws = [l_const(wVrem[u], 0) for u in range(19)] + [(0, [wr, a1], None), (0, [wr, a2], None)]
    lam = []
    for i in range(21):
        prod = l_const(1, 0)
        for j in range(21):
            if i != j:
                prod = l_mul(prod, l_add(ws[i], ws[j]), rel_prec=rp)
        lam.append(l_inv(prod, rel_prec=rp))
    wp = [[l_const(1, 0)] for _ in range(21)]
    for u in range(21):
        for _ in range(12):
            wp[u].append(l_mul(wp[u][-1], ws[u], rel_prec=rp))
    x19 = [l_add(ws[u], ws[19]) for u in range(21)]
    x20 = [l_add(ws[u], ws[20]) for u in range(21)]
    xp = [l_add(ws[u], ws[18]) for u in range(21)]
    yr = [l_add(ws[u], ws[17]) for u in range(21)]
    q_u = [l_mul(x19[u], x20[u], rel_prec=rp) for u in range(21)]
    g1_v = [l_mul(q_u[v], xp[v], rel_prec=rp) for v in range(21)]
    eps1 = l_const(1, 1)
    eps2 = l_const(1, 2)
    fx, fy = [], []
    for i in range(12):
        for j in range(4):
            fx.append([l_mul(q_u[u], wp[u][i], rel_prec=rp) for u in range(21)])
            fy.append([wp[v][j] for v in range(21)])
    for m in range(4):
        fx.append([l_mul(eps1, x20[u], rel_prec=rp) for u in range(21)])
        fy.append([wp[v][m] for v in range(21)])
    for m in range(4):
        fx.append([l_mul(eps1, x19[u], rel_prec=rp) for u in range(21)])
        fy.append([wp[v][m] for v in range(21)])
    N = [[None] * 58 for _ in range(58)]
    for u in range(21):
        for v in range(21):
            if L[u][v] == 0:
                continue
            d = l_add(ws[u], ws[v])
            d2 = l_mul(d, d, rel_prec=rp)
            d3 = l_mul(d2, d, rel_prec=rp)
            ll = l_mul(lam[u], lam[v], rel_prec=rp)
            wt2 = l_mul(ll, d2, rel_prec=rp)
            wt3 = l_mul(ll, d3, rel_prec=rp)
            g1_vu = l_mul(g1_v[v], yr[u], rel_prec=rp)
            wt2_g1 = l_mul(wt2, g1_vu, rel_prec=rp) if g1_vu is not None else None
            wt2_e2 = l_mul(wt2, eps2, rel_prec=rp)
            nz_a = []
            for a in range(56):
                fa = l_mul(fx[a][u], fy[a][v], rel_prec=rp)
                if fa is not None:
                    nz_a.append((a, fa))
            nz_b = []
            for b in range(56):
                fb = l_mul(fx[b][v], fy[b][u], rel_prec=rp)
                if fb is not None:
                    nz_b.append((b, fb))
            for a, fa in nz_a:
                c3 = l_mul(wt3, fa, rel_prec=rp)
                Na = N[a]
                for b, fb in nz_b:
                    Na[b] = l_add(Na[b], l_mul(c3, fb, rel_prec=rp))
                if wt2_g1 is not None:
                    v1 = l_mul(wt2_g1, fa, rel_prec=rp)
                    Na[56] = l_add(Na[56], v1)
                    N[56][a] = l_add(N[56][a], v1)
                v2 = l_mul(wt2_e2, fa, rel_prec=rp)
                Na[57] = l_add(Na[57], v2)
                N[57][a] = l_add(N[57][a], v2)
    d_tr = l_det(N, rel_prec=rp)
    if d_tr is None or d_tr[0] != 0 or d_tr[1][0] != pred:
        fail(f"Prop. 5.13 Step 1 (2-coalesce) mismatch: got {d_tr}, expected (0, {pred})")
    return pred


def check_lemma_1_2_n21_trial(L, wR, ar, ap, a1, a2, rp=10):
    """Verify Prop. 5.13 Step 1 (1-peel) in transformed basis with w_r = a_r t^{-2}, w_p = a_p t^{-2},
    telescoped mu_tilde, and D_t = diag(I_33, I_1, t^{-3} I_12, t^{-1} I_3, t^{11} I_8, t^1 I_1):
    det(D_t M_tilde D_t) -> a_r^{80} a_p^{-24} (a_p + a_r)^{-6} (det H_12)^2 det(N^{(1)}_{17, L|_R}) at t^0."""
    lamR = lagrange_weights_gf16(wR)
    T1 = [u for u in range(17) if L[u][19] != L[u][17]]
    T2 = [u for u in range(17) if L[u][20] != L[u][17]]
    Tp = [u for u in range(17) if L[u][18] != L[u][17]]
    B1 = hankel_rect_gf16(wR, lamR, T1, 12, 5)
    B2 = hankel_rect_gf16(wR, lamR, T2, 12, 5)
    Bp = hankel_rect_gf16(wR, lamR, Tp, 12, 3)
    c1 = gf16_inv(gf16_mul(a1, a1 ^ a2))
    c2 = gf16_inv(gf16_mul(a2, a1 ^ a2))
    H12 = [B1[r][:4] + B2[r][:4] + Bp[r] + [gf16_mul(c1, B1[r][4]) ^ gf16_mul(c2, B2[r][4])] for r in range(12)]
    det_H12 = gf16_det(H12)
    det_N17 = gf16_det(build_N34_17_gf16([row[:17] for row in L[:17]], wR))
    if det_H12 == 0 or det_N17 == 0:
        fail(f"Prop. 5.13 Step 1 (1-peel) test had zero factor: det_H12={det_H12}, det_N17={det_N17}")
    sc = gf16_mul(gf16_mul(gf16_pow(ar, 80), gf16_inv(gf16_pow(ap, 24))), gf16_inv(gf16_pow(ap ^ ar, 6)))
    pred = gf16_mul(gf16_mul(sc, gf16_mul(det_H12, det_H12)), det_N17)

    ws = [l_const(wR[u], 0) for u in range(17)] + [l_const(ar, -2), l_const(ap, -2)]
    lam = []
    for i in range(19):
        prod = l_const(1, 0)
        for j in range(19):
            if i != j:
                prod = l_mul(prod, l_add(ws[i], ws[j]), rel_prec=rp)
        lam.append(l_inv(prod, rel_prec=rp))
    wp = [[l_const(1, 0)] for _ in range(19)]
    for u in range(19):
        for _ in range(12):
            wp[u].append(l_mul(wp[u][-1], ws[u], rel_prec=rp))
    xp = [l_add(ws[u], ws[18]) for u in range(19)]
    yr = [l_add(ws[u], ws[17]) for u in range(19)]
    fx, fy = [], []
    # W_B [0..32] (scale 1), W_r [33..44] (scale t^{-3}), W_p [45..47] (scale t^{-1})
    for i in range(11):
        for j in range(3):
            fx.append([l_mul(xp[u], wp[u][i], rel_prec=rp) for u in range(19)])
            fy.append([l_mul(yr[v], wp[v][j], rel_prec=rp) for v in range(19)])
    tm3 = l_const(1, -3)
    for i in range(12):
        fx.append([l_mul(tm3, wp[u][i], rel_prec=rp) for u in range(19)])
        fy.append([wp[v][3] for v in range(19)])
    tm1 = l_const(1, -1)
    for j in range(3):
        fx.append([l_mul(tm1, wp[u][11], rel_prec=rp) for u in range(19)])
        fy.append([l_mul(yr[v], wp[v][j], rel_prec=rp) for v in range(19)])
    M = [[None] * 58 for _ in range(58)]
    for u in range(19):
        for v in range(19):
            if L[u][v] == 0:
                continue
            d = l_add(ws[u], ws[v])
            d2 = l_mul(d, d, rel_prec=rp)
            d3 = l_mul(d2, d, rel_prec=rp)
            ll = l_mul(lam[u], lam[v], rel_prec=rp)
            wt3 = l_mul(ll, d3, rel_prec=rp)
            wt2 = l_mul(ll, d2, rel_prec=rp)
            g1_vu = l_mul(xp[v], yr[u], rel_prec=rp)
            wt2_g1 = l_mul(wt2, g1_vu, rel_prec=rp) if g1_vu is not None else None
            nz_a = []
            for a in range(48):
                fa = l_mul(fx[a][u], fy[a][v], rel_prec=rp)
                if fa is not None:
                    nz_a.append((a, fa))
            nz_b = []
            for b in range(48):
                fb = l_mul(fx[b][v], fy[b][u], rel_prec=rp)
                if fb is not None:
                    nz_b.append((b, fb))
            for a, fa in nz_a:
                c3 = l_mul(wt3, fa, rel_prec=rp)
                Ma = M[a]
                for b, fb in nz_b:
                    Ma[b] = l_add(Ma[b], l_mul(c3, fb, rel_prec=rp))
                if wt2_g1 is not None:
                    v1 = l_mul(wt2_g1, fa, rel_prec=rp)
                    Ma[56] = l_add(Ma[56], v1)
                    M[56][a] = l_add(M[56][a], v1)
    tp11 = l_const(1, 11)
    tp1 = l_const(1, 1)
    cs = (l_const(c1, 0), l_const(c2, 0))
    wr_inv = l_inv(ws[17], rel_prec=rp)
    wr_m3 = l_mul(l_mul(wr_inv, wr_inv, rel_prec=rp), wr_inv, rel_prec=rp)
    wr_m4 = l_mul(wr_m3, wr_inv, rel_prec=rp)
    for k, ak in enumerate((19, 20)):
        Tk = [u for u in range(19) if u != 17 and L[u][ak] != L[u][17]]
        ck = cs[k]
        for u in Tk:
            d = l_add(ws[u], ws[17])
            d3 = l_mul(l_mul(d, d, rel_prec=rp), d, rel_prec=rp)
            base3 = l_mul(l_mul(lam[u], d3, rel_prec=rp), tp11, rel_prec=rp)
            tele = l_mul(d, l_add(l_mul(wr_m3, wp[u][4], rel_prec=rp), l_mul(wr_m4, wp[u][5], rel_prec=rp)), rel_prec=rp)
            base2 = l_mul(tp1, l_mul(ck, l_mul(lam[u], tele, rel_prec=rp), rel_prec=rp), rel_prec=rp)
            for a in range(33, 45):
                fa = l_mul(fx[a][u], fy[a][17], rel_prec=rp)
                if fa is not None:
                    vmu = l_mul(base2, fa, rel_prec=rp)
                    M[a][57] = l_add(M[a][57], vmu)
                    M[57][a] = l_add(M[57][a], vmu)
                    for m in range(4):
                        col = 48 + 4 * k + m
                        vl = l_mul(l_mul(base3, wp[u][m], rel_prec=rp), fa, rel_prec=rp)
                        M[a][col] = l_add(M[a][col], vl)
                        M[col][a] = l_add(M[col][a], vl)
    d_lim = l_det(M, rel_prec=rp)
    if d_lim is None or d_lim[0] != 0 or d_lim[1][0] != pred:
        fail(f"Prop. 5.13 Step 1 (1-peel) mismatch: got {d_lim}, expected (0, {pred})")
    return pred


def can_split_u5(u5):
    for i in range(5):
        for j in range(i + 1, 5):
            if ((u5[i] ^ u5[j]) & 1) == 1:
                b4 = [u5[k] for k in range(5) if k != i and k != j]
                if len({x & 3 for x in b4}) == 3:
                    return b4, [u5[i], u5[j]]
    return None


def find_packing_17(c):
    rem = list(c)
    chosen = []

    def dfs(k, start_q):
        if k == 3:
            u5 = []
            for x in range(8):
                for _ in range(rem[x]):
                    u5.append(x)
            sp = can_split_u5(u5)
            if sp is not None:
                return chosen[:], sp[0], sp[1]
            return None
        max_allow = (3 - k) + 2
        if max(rem) > max_allow:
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


def run_section_1():
    print("\n=== Section 1: Exact Algebra Verification (Prop. 5.13, Steps 1 and 2 for N = 21, (14, 4)) ===")
    t0 = time.monotonic_ns()
    rng = random.Random(2114410)

    # 1.1 & 1.2: Two random 21-tournaments with guaranteed winning fixed-order H_12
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
            cnt = [0] * 8
            for u in range(17):
                b0 = L[u][19] ^ L[u][17]
                b1 = L[u][20] ^ L[u][17]
                b2 = L[u][18] ^ L[u][17]
                cnt[b0 | (b1 << 1) | (b2 << 2)] += 1
            if crit_543_fixed(*cnt):
                break
        wVrem = sample_range_int(rng, 1, 65536, 19)
        a1, a2 = sample_range_int(rng, 1, 65536, 2)
        vals_11.append(hex(check_lemma_1_1_n21_trial(L, wVrem, a1, a2, rp=8)))
        ar, ap = sample_range_int(rng, 1, 65536, 2)
        vals_12.append(hex(check_lemma_1_2_n21_trial(L, wVrem[:17], ar, ap, a1, a2, rp=10)))
    print(f"  1.1 PASS: Exact eps^{{-28}} 2-coalescing of 58x58 N^{{(g_1,g_2)}}_{{21,L}} verified bit-for-bit on 2/2 trials ({vals_11})!", flush=True)
    print(f"  1.2 PASS: Exact single-scale t^{{-176}} peel onto 34x34 N^{{(1)}}_{{17,L|_R}} verified bit-for-bit on 2/2 trials ({vals_12})!", flush=True)

    # 1.3a: Exhaustive check of all 70 4-subsets of F_2^3 and all 4 3-subsets of F_2^2
    y4 = sample_range_int(rng, 1, 65536, 4)
    lam4 = lagrange_weights_gf16(y4)
    v4_inv = 1
    for i in range(4):
        for j in range(i + 1, 4):
            v4_inv = gf16_mul(v4_inv, y4[i] ^ y4[j])
    v4_inv = gf16_inv(v4_inv)
    n_bases = 0
    n_planes = 0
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
                fail(f"det C_k mismatch on affine base {quad}")
            n_bases += 1
        else:
            if dc != 0:
                fail(f"det C_k nonzero on affine plane {quad}")
            n_planes += 1
    if n_bases != 56 or n_planes != 14:
        fail("Unexpected 4-subset split in F_2^3")

    y3 = sample_range_int(rng, 1, 65536, 3)
    lam3 = lagrange_weights_gf16(y3)
    v3_inv = gf16_inv(gf16_mul(gf16_mul(y3[0] ^ y3[1], y3[0] ^ y3[2]), y3[1] ^ y3[2]))
    for tri in itertools.combinations(range(4), 3):
        C2 = [[0] * 2 for _ in range(2)]
        for r in range(2):
            for c in range(2):
                s = 0
                for j, pt in enumerate(tri):
                    if (pt >> c) & 1:
                        s ^= gf16_mul(lam3[j], gf16_pow(y3[j], r))
                C2[r][c] = s
        if gf16_det(C2) != v3_inv:
            fail(f"det C^(2) mismatch on F_2^2 triple {tri}")

    # 1.3b: Exhaustive check of all 2,432 G_192-orbits of 17 (at most one coordinate > 5;
    #       contains all 862 capped orbits with max <= 5: 766 winning, 96 capped losing, plus
    #       1,570 uncapped losing) over GF(2^16)
    s4_maps = []
    for perm in itertools.permutations(range(4)):
        pm = [0] * 8
        for x in range(8):
            L4 = (1, 1 ^ (x & 1), 1 ^ ((x >> 1) & 1), 1 ^ ((x >> 2) & 1))
            b0 = L4[perm[0]]
            nx = (b0 ^ L4[perm[1]]) | ((b0 ^ L4[perm[2]]) << 1) | ((b0 ^ L4[perm[3]]) << 2)
            pm[nx] = x
        s4_maps.append(tuple(pm))
    w17 = sample_range_int(rng, 1, 65536, 17)
    lam17 = lagrange_weights_gf16(w17)
    seen17 = set()
    orbs17 = []
    cur = [0] * 8

    def rec17(idx, rem):
        if idx == 7:
            cur[7] = rem
            can = canon_192_max(cur)
            if can not in seen17:
                seen17.add(can)
                orbs17.append(can)
            return
        lim = 5 if rem > 5 else rem
        for v in range(lim + 1):
            cur[idx] = v
            rec17(idx + 1, rem - v)

    rec17(0, 17)
    if len(orbs17) != 2432:
        fail(f"Expected 2,432 G_192-orbits of 17 (at most one coord > 5), got {len(orbs17)}")

    n_win17 = 0
    for orb in orbs17:
        pred = crit_543_17(*orb)
        actual = False
        for pm in s4_maps:
            cp = [orb[pm[x]] for x in range(8)]
            T1, T2, Tp = [], [], []
            u = 0
            for atom in range(8):
                for _ in range(cp[atom]):
                    if atom & 1:
                        T1.append(u)
                    if atom & 2:
                        T2.append(u)
                    if atom & 4:
                        Tp.append(u)
                    u += 1
            B1 = hankel_rect_gf16(w17, lam17, T1, 12, 5)
            B2 = hankel_rect_gf16(w17, lam17, T2, 12, 4)
            Bp = hankel_rect_gf16(w17, lam17, Tp, 12, 3)
            if gf16_det([B1[r] + B2[r] + Bp[r] for r in range(12)]) != 0:
                actual = True
                break
        if actual != pred:
            fail(f"N=21,(14,4) H_12 criterion mismatch on orbit {orb}: pred={pred} != actual={actual}")
        if actual:
            n_win17 += 1
    if n_win17 != 766:
        fail(f"Expected 766 winning G_192-orbits of 17, got {n_win17}")

    # 1.3c: Explicit zero-slack B_1+B_2+B_3+B_4+U_2 packings on ALL 1,510 winning B_aff-orbits of 17
    borel = [(1, r1, r2) for r1 in (2, 3) for r2 in (4, 5, 6, 7)]
    b_perms = []
    for A in borel:
        for b in range(8):
            pm = []
            for v in range(8):
                out = 0
                for m in range(3):
                    if _par3(A[m] & v):
                        out |= 1 << m
                pm.append(out ^ b)
            b_perms.append(tuple(pm))
    seen_b = set()
    win_b = []

    def rec_b(idx, rem, cap):
        if idx == 7:
            if rem <= cap:
                cur[7] = rem
                best = tuple(cur)
                for pm in b_perms:
                    v0 = cur[pm[0]]
                    if v0 < best[0]:
                        continue
                    t = (v0, cur[pm[1]], cur[pm[2]], cur[pm[3]], cur[pm[4]], cur[pm[5]], cur[pm[6]], cur[pm[7]])
                    if t > best:
                        best = t
                if best not in seen_b:
                    seen_b.add(best)
                    if crit_543_fixed(*best):
                        win_b.append(best)
            return
        hi = rem if rem < cap else cap
        for v in range(hi, -1, -1):
            cur[idx] = v
            rec_b(idx + 1, rem - v, cap)

    for c0 in range(3, 6):
        cur[0] = c0
        rec_b(1, 17 - c0, c0)
    if len(win_b) != 1510:
        fail(f"Expected 1,510 winning B_aff-orbits of 17, got {len(win_b)}")

    packed_samples = []
    for idx_b, orb in enumerate(win_b):
        pack = find_packing_17(orb)
        if pack is None:
            fail(f"Zero-slack packing failed on winning B_aff-orbit {orb}")
        if len(packed_samples) < 12 and (idx_b % 125 == 0):
            packed_samples.append((orb, pack))

    # 1.3d: Exact eps^18 Hermite-Lagrange Laurent checks on 12 diverse winning B_aff-orbits
    rp_hl = 10
    for orb, (Bs, b4, u2) in packed_samples:
        u5 = b4 + u2
        codes = list(Bs[0]) + list(Bs[1]) + list(Bs[2]) + u5
        pts = sample_range_int(rng, 1, 65536, 8)
        zs = pts[:3]
        wu5 = pts[3:8]
        ys = [sample_range_int(rng, 1, 65536, 4) for _ in range(3)]
        ws_l = []
        for k in range(3):
            for j in range(4):
                ws_l.append((0, [zs[k], ys[k][j]], None))
        for j in range(5):
            ws_l.append(l_const(wu5[j], 0))
        lam_l = []
        for i in range(17):
            prod = l_const(1, 0)
            for j in range(17):
                if i != j:
                    prod = l_mul(prod, l_add(ws_l[i], ws_l[j]), rel_prec=rp_hl)
            lam_l.append(l_inv(prod, rel_prec=rp_hl))
        wp_l = [[l_const(1, 0)] for _ in range(17)]
        for u in range(17):
            for _ in range(16):
                wp_l[u].append(l_mul(wp_l[u][-1], ws_l[u], rel_prec=rp_hl))
        T1 = [u for u in range(17) if (codes[u] >> 0) & 1]
        T2 = [u for u in range(17) if (codes[u] >> 1) & 1]
        Tp = [u for u in range(17) if (codes[u] >> 2) & 1]
        H_l = [[None] * 12 for _ in range(12)]
        for col_off, Tm, nc in ((0, T1, 5), (5, T2, 4), (9, Tp, 3)):
            for u in Tm:
                lu = lam_l[u]
                wpu = wp_l[u]
                for r in range(12):
                    for c in range(nc):
                        H_l[r][col_off + c] = l_add(H_l[r][col_off + c], l_mul(lu, wpu[r + c], rel_prec=rp_hl))
        row_polys = []
        row_scales = []
        for k in range(3):
            base = [1]
            for l in range(3):
                if l != k:
                    base = _poly_mul_gf16(base, _poly_pow_gf16([zs[l], 1], 3))
            for alpha in range(3):
                row_polys.append(_poly_mul_gf16(base, _poly_pow_gf16([zs[k], 1], alpha)))
                row_scales.append(3 - alpha)
        Q_poly = [1]
        for k in range(3):
            Q_poly = _poly_mul_gf16(Q_poly, [zs[k], 1])
        Q3 = _poly_pow_gf16(Q_poly, 3)
        row_polys.append(Q3)
        row_scales.append(0)
        row_polys.append([0] + Q3)
        row_scales.append(0)
        row_polys.append([0, 0] + Q3)
        row_scales.append(0)
        H_tr = [[None] * 12 for _ in range(12)]
        for ri in range(12):
            p = row_polys[ri]
            sc = l_const(1, row_scales[ri])
            for ci in range(12):
                acc = None
                for deg_i, coef in enumerate(p):
                    if coef and H_l[deg_i][ci] is not None:
                        acc = l_add(acc, l_mul(l_const(coef, 0), H_l[deg_i][ci], rel_prec=rp_hl))
                H_tr[ri][ci] = l_mul(sc, acc, rel_prec=rp_hl)
        d_tr = l_det(H_tr, rel_prec=rp_hl)

        V3 = gf16_mul(gf16_mul(zs[0] ^ zs[1], zs[0] ^ zs[2]), zs[1] ^ zs[2])
        pred = gf16_pow(V3, 3)
        for k in range(3):
            Dk = 1
            for l in range(3):
                if l != k:
                    Dk = gf16_mul(Dk, zs[k] ^ zs[l])
            Ek = 1
            for w in wu5:
                Ek = gf16_mul(Ek, zs[k] ^ w)
            qk = gf16_inv(gf16_mul(Dk, Ek))
            v4y = 1
            for i in range(4):
                for j in range(i + 1, 4):
                    v4y = gf16_mul(v4y, ys[k][i] ^ ys[k][j])
            pred = gf16_mul(pred, gf16_mul(gf16_pow(qk, 3), gf16_inv(v4y)))
        lam_u5 = lagrange_weights_gf16(wu5)
        u5_T1 = [j for j in range(5) if u5[j] & 1]
        u5_T2 = [j for j in range(5) if u5[j] & 2]
        MU5_B1 = hankel_rect_gf16(wu5, lam_u5, u5_T1, 3, 2)
        MU5_B2 = hankel_rect_gf16(wu5, lam_u5, u5_T2, 3, 1)
        det_MU5 = gf16_det([MU5_B1[r] + MU5_B2[r] for r in range(3)])
        if det_MU5 == 0:
            fail(f"det M_{{U_5}} == 0 on orb {orb}")
        pred = gf16_mul(pred, det_MU5)
        if d_tr is None or d_tr[0] != 0 or d_tr[1][0] != pred:
            fail(f"Prop. 5.13 Step 2 eps^18 mismatch on orb {orb}: got {d_tr}, expected (0, {pred})")

    # 1.3e: Exact delta^3 det M_{U_5} = q_4^2 V_3(u)^{-1} (w_{v1}+w_{v2})^{-1} checks on 6 diverse (B_4, U_2) configs
    for b4_c, u2_c in (
        ((0, 1, 2), (0, 1)), ((0, 1, 2), (0, 3)), ((1, 2, 3), (0, 1)),
        ((0, 1, 3), (2, 3)), ((0, 2, 3), (1, 2)), ((1, 2, 3), (2, 3)),
    ):
        z4, v1, v2 = sample_range_int(rng, 1, 65536, 3)
        u3 = sample_range_int(rng, 1, 65536, 3)
        ws5 = [(0, [z4, u3[j]], None) for j in range(3)] + [l_const(v1, 0), l_const(v2, 0)]
        lam5 = []
        for i in range(5):
            prod = l_const(1, 0)
            for j in range(5):
                if i != j:
                    prod = l_mul(prod, l_add(ws5[i], ws5[j]), rel_prec=rp_hl)
            lam5.append(l_inv(prod, rel_prec=rp_hl))
        codes5 = list(b4_c) + list(u2_c)
        wp5 = [[l_const(1, 0)] for _ in range(5)]
        for i in range(5):
            for _ in range(4):
                wp5[i].append(l_mul(wp5[i][-1], ws5[i], rel_prec=rp_hl))
        M5 = [[None] * 3 for _ in range(3)]
        for r in range(3):
            for u in range(5):
                if codes5[u] & 1:
                    M5[r][0] = l_add(M5[r][0], l_mul(lam5[u], wp5[u][r], rel_prec=rp_hl))
                    M5[r][1] = l_add(M5[r][1], l_mul(lam5[u], wp5[u][r + 1], rel_prec=rp_hl))
                if codes5[u] & 2:
                    M5[r][2] = l_add(M5[r][2], l_mul(lam5[u], wp5[u][r], rel_prec=rp_hl))
        dM5 = l_det(M5, rel_prec=rp_hl)
        q4 = gf16_inv(gf16_mul(z4 ^ v1, z4 ^ v2))
        v3u = gf16_mul(gf16_mul(u3[0] ^ u3[1], u3[0] ^ u3[2]), u3[1] ^ u3[2])
        pred5 = gf16_mul(gf16_mul(gf16_pow(q4, 2), gf16_inv(v3u)), gf16_inv(v1 ^ v2))
        if dM5 is None or dM5[0] != -3 or dM5[1][0] != pred5:
            fail(f"Prop. 5.13 Step 2 delta^3 M_{{U_5}} mismatch on {b4_c}+{u2_c}: got {dM5}, expected (-3, {pred5})")

    print(
        f"  1.3 PASS: 70/70 F_2^3 quads, 4/4 F_2^2 triples, 2,432/2,432 G_{{192}}-orbits (at most one coord > 5; 862 capped, 766 winning, 0 mismatches), "
        f"1,510/1,510 zero-slack B_{{aff}} packings, 12/12 eps^{{18}} & 6/6 delta^3 Laurent checks PASS "
        f"({fmt_elapsed_ns(time.monotonic_ns() - t0)})!",
        flush=True,
    )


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
# Section 2.0: Case-2 Orbit Table, Q-Stabilizer Normalization & Cross-Checks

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


def run_parallel_or_seq(func, items, n_workers, chunksize=1):
    if n_workers > 1 and "fork" in multiprocessing.get_all_start_methods():
        ctx = multiprocessing.get_context("fork")
        with ctx.Pool(n_workers) as pool:
            return pool.map(func, items, chunksize=chunksize)
    return [func(x) for x in items]




# =============================================================================
# Section 2: Exhaustive Zero-SAT Classification & Direct 52x52 GF(32) Certification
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


def _build_gf32_point_sets_21():
    rng = random.Random(2114432)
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
            for _ in range(17):
                wp[u].append(MUL32[wp[u][-1]][ws[u]])
        wt3 = [[0] * 21 for _ in range(21)]
        for u in range(21):
            for v in range(21):
                if u != v:
                    d = ws[u] ^ ws[v]
                    d3 = MUL32[MUL32[d][d]][d]
                    wt3[u][v] = MUL32[MUL32[lam[u]][lam[v]]][d3]
        out.append((ws, lam, wp, wt3))
    return tuple(out)


GF32_PT_SETS_21 = _build_gf32_point_sets_21()
PAIRS_56 = tuple((i, j) for i in range(14) for j in range(4))


def certify_leaf_56_gf32_strict(rows21):
    """Validate rows21 as a 21-tournament and directly certify det(B^{(3)}_{21,L}|_{P_{13,3}}) != 0
    over GF(32) via explicit 56x56 Gauss-Jordan inversion and full 3,136-entry B * B^{-1} = I_56 check."""
    require_tournament_rows(rows21, 21)
    for pidx, (_ws, _lam, wp, wt3) in enumerate(GF32_PT_SETS_21):
        S = [[0] * 17 for _ in range(17)]
        for u in range(21):
            ru = rows21[u]
            wpu = wp[u]
            wt3u = wt3[u]
            for v in range(21):
                if (ru >> v) & 1:
                    wt = wt3u[v]
                    wpv = wp[v]
                    for p in range(17):
                        c = MUL32[wt][wpu[p]]
                        Sp = S[p]
                        for q in range(17):
                            Sp[q] ^= MUL32[c][wpv[q]]
        M = [[S[i1 + j2][j1 + i2] for (i2, j2) in PAIRS_56] for (i1, j1) in PAIRS_56]
        A = [row[:] for row in M]
        Inv = [[1 if r == c else 0 for c in range(56)] for r in range(56)]
        ok = True
        for col in range(56):
            piv = -1
            for r in range(col, 56):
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
                for c in range(col, 56):
                    ac[c] = MUL32[ac[c]][inv_pv]
                for c in range(56):
                    ic[c] = MUL32[ic[c]][inv_pv]
            for r in range(56):
                if r != col and A[r][col] != 0:
                    fac = A[r][col]
                    ar = A[r]
                    ir = Inv[r]
                    for c in range(col, 56):
                        if ac[c] != 0:
                            ar[c] ^= MUL32[fac][ac[c]]
                    for c in range(56):
                        if ic[c] != 0:
                            ir[c] ^= MUL32[fac][ic[c]]
        if ok:
            for r in range(56):
                Mr = M[r]
                for c in range(56):
                    s = 0
                    for k in range(56):
                        s ^= MUL32[Mr[k]][Inv[k][c]]
                    if s != (1 if r == c else 0):
                        fail(f"56x56 GF(32) inverse verification failed at ({r}, {c})")
            return pidx
    fail("Leaf failed 56x56 GF(32) certification across all 12 point sets!")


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


def run_section_2_0():
    print("\n=== Section 2.0: Case-2 Orbits, Q-Stabilizer & Brute-Force Cross-Checks, Non-Vacuity ===")
    t0 = time.monotonic_ns()
    orbits21, rank_map21 = build_case2_orbits_n21_144()
    rng = random.Random(2114420)

    # 1. Cross-check 12-case crit_543_17 against explicit 24-map S_4 reference on 1,000 random vectors of sum 17
    s4_maps = []
    for perm in itertools.permutations(range(4)):
        pm = [0] * 8
        for x in range(8):
            L4 = (1, 1 ^ (x & 1), 1 ^ ((x >> 1) & 1), 1 ^ ((x >> 2) & 1))
            b0 = L4[perm[0]]
            nx = (b0 ^ L4[perm[1]]) | ((b0 ^ L4[perm[2]]) << 1) | ((b0 ^ L4[perm[3]]) << 2)
            pm[nx] = x
        s4_maps.append(tuple(pm))
    for _ in range(1000):
        k = (4, 5, 6, 7, 8)[rng.randrange(5)]
        atoms = sample_range_int(rng, 0, 8, k)
        cnt = [0] * 8
        for _ in range(17):
            cnt[atoms[rng.randrange(k)]] += 1
        ref_win = any(crit_543_fixed(*(cnt[pm[x]] for x in range(8))) for pm in s4_maps)
        if crit_543_17(*cnt) != ref_win:
            fail(f"crit_543_17 mismatch against 24-map S_4 reference on {cnt}")

    # 2. Adversarial q_canon_set normalization test on 500 random 21-tournaments (with post-reversal U-switch!)
    pairs6 = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))
    qcanon_cache = {}
    FULL17 = (1 << 17) - 1
    for _ in range(500):
        rows = [0] * 21
        for i in range(21):
            for j in range(i + 1, 21):
                if rng.randrange(2):
                    rows[i] |= 1 << j
                else:
                    rows[j] |= 1 << i
        r0 = rows[17]
        d1 = r0 ^ rows[18]
        d2 = r0 ^ rows[19]
        d3 = r0 ^ rows[20]
        raw_c = [0] * 8
        for u in range(17):
            code = ((d1 >> u) & 1) | (((d2 >> u) & 1) << 1) | (((d3 >> u) & 1) << 2)
            raw_c[code] += 1
        c17 = canon_192_max(raw_c)
        if c17 not in qcanon_cache:
            qcanon_cache[c17] = {rep for rep, _ in q_canon_set(c17)}
        valid_qbits = qcanon_cache[c17]
        found_norm = False
        for rev in (0, 1):
            r_rev = [(ALL21 ^ (1 << u) ^ rows[u]) for u in range(21)] if rev else rows[:]
            for perm in itertools.permutations(range(4)):
                for swQ in range(8):
                    q_new = [17 + perm[i] for i in range(4)]
                    s_bits = (0, swQ & 1, (swQ >> 1) & 1, (swQ >> 2) & 1)
                    nc = [0] * 8
                    for u in range(17):
                        b0 = ((r_rev[q_new[0]] >> u) & 1) ^ s_bits[0]
                        b1 = ((r_rev[q_new[1]] >> u) & 1) ^ s_bits[1]
                        b2 = ((r_rev[q_new[2]] >> u) & 1) ^ s_bits[2]
                        b3 = ((r_rev[q_new[3]] >> u) & 1) ^ s_bits[3]
                        code = (b0 ^ b1) | ((b0 ^ b2) << 1) | ((b0 ^ b3) << 2)
                        nc[code] += 1
                    if tuple(nc) != c17:
                        continue
                    qb = 0
                    for bi, (i, j) in enumerate(pairs6):
                        val = ((r_rev[q_new[i]] >> q_new[j]) & 1) ^ s_bits[i] ^ s_bits[j]
                        if val:
                            qb |= 1 << bi
                    if qb in valid_qbits:
                        p21 = list(range(17)) + q_new
                        t21 = [0] * 21
                        for i in range(21):
                            m = 0
                            ri = r_rev[p21[i]]
                            for j in range(21):
                                if (ri >> p21[j]) & 1:
                                    m |= 1 << j
                            t21[i] = m
                        sw21 = swQ << 18
                        for u in range(17):
                            if not ((t21[17] >> u) & 1):
                                sw21 |= 1 << u
                        t21 = switch_rows_n(t21, sw21, 21)
                        require_tournament_rows(t21, 21)
                        if (t21[17] & FULL17) != FULL17:
                            fail("q_canon_set normalizer failed to achieve 17 -> U")
                        qb_chk = 0
                        for bi, (i, j) in enumerate(pairs6):
                            if (t21[17 + i] >> (17 + j)) & 1:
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
            fail("Adversarial q_canon_set normalization failed on random 21-tournament")

    # 3. 500 trials cross-checking 2-swap and 3-swap counts on random normalized 21-tournaments
    for _ in range(500):
        rows = [0] * 21
        for i in range(21):
            for j in range(i + 1, 21):
                if rng.randrange(2):
                    rows[i] |= 1 << j
                else:
                    rows[j] |= 1 << i
        sw = 0
        for u in range(17):
            if not ((rows[17] >> u) & 1):
                sw |= 1 << u
        rows = switch_rows_n(rows, sw, 21)
        q_rows21 = rows[17:21]
        q2_pre = []
        for q1 in range(4):
            for q2 in range(q1 + 1, 4):
                base = ALL21 ^ ((1 << (17 + q1)) | (1 << (17 + q2)))
                r0 = q_rows21[q1]
                d1 = r0 ^ q_rows21[q2]
                q2_pre.append((q1, q2, r0, base & ~d1, base & d1))
        u, v, w = sample_range_int(rng, 0, 17, 3)
        ru, rv, rw = rows[u], rows[v], rows[w]
        keep2 = ALL21 ^ ((1 << u) | (1 << v))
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
            bc = [0] * 8
            for z in range(21):
                if z in (17 + q1, 17 + q2, u, v):
                    continue
                lr = (rows[17 + q1] >> z) & 1
                code = (lr ^ ((rows[17 + q2] >> z) & 1)) | ((lr ^ ((ru >> z) & 1)) << 1) | ((lr ^ ((rv >> z) & 1)) << 2)
                bc[code] += 1
            if t_fast != tuple(bc):
                fail("2-swap count mismatch against brute force")
        keep3 = ALL21 ^ ((1 << u) | (1 << v) | (1 << w))
        d2 = ru ^ rv
        d3 = ru ^ rw
        for q1 in range(4):
            exc = keep3 ^ (1 << (17 + q1))
            d1 = ru ^ q_rows21[q1]
            a0 = exc & ~d1
            a1 = exc & d1
            b00 = a0 & ~d2
            b01 = a0 & d2
            b10 = a1 & ~d2
            b11 = a1 & d2
            t_fast = (
                (b00 & ~d3).bit_count(), (b10 & ~d3).bit_count(),
                (b01 & ~d3).bit_count(), (b11 & ~d3).bit_count(),
                (b00 & d3).bit_count(), (b10 & d3).bit_count(),
                (b01 & d3).bit_count(), (b11 & d3).bit_count(),
            )
            bc = [0] * 8
            for z in range(21):
                if z in (17 + q1, u, v, w):
                    continue
                lr = (ru >> z) & 1
                code = (lr ^ ((rows[17 + q1] >> z) & 1)) | ((lr ^ ((rv >> z) & 1)) << 1) | ((lr ^ ((rw >> z) & 1)) << 2)
                bc[code] += 1
            if t_fast != tuple(bc):
                fail("3-swap count mismatch against brute force")

    # 4. Non-vacuity witnesses: T_7[C_3^7] (Case 1) and T_3[QR_7^3] (Case 2)
    C3 = [0b010, 0b100, 0b001]
    QR7 = [sum(1 << ((i + d) % 7) for d in (1, 2, 4)) for i in range(7)]
    wit_c1 = make_blowup([C3, C3, C3, C3, C3, C3, C3])
    wit_c2 = make_blowup([QR7, QR7, QR7])
    if not is_H12_144_free_21(wit_c1) or not is_H12_144_free_21(wit_c2):
        fail("Non-vacuity witnesses failed H_{12}^{(17)}-freeness!")

    def del_v21(r21, v):
        out = []
        for u in range(21):
            if u == v:
                continue
            r = r21[u]
            out.append((r & ((1 << v) - 1)) | ((r >> (v + 1)) << v))
        return out

    c1_dels = sum(1 for v in range(21) if is_H11_134_free_20(del_v21(wit_c1, v)))
    c2_dels = sum(1 for v in range(21) if is_H11_134_free_20(del_v21(wit_c2, v)))
    if c1_dels != 21 or c2_dels != 0:
        fail(f"Non-vacuity 20-deletion counts mismatch: c1={c1_dels}, c2={c2_dels}")
    p_c1 = certify_leaf_56_gf32_strict(wit_c1)
    p_c2 = certify_leaf_56_gf32_strict(wit_c2)
    print(
        f"  2.0 PASS: 278 Case-2 orbits (41,328 tuples, all max==6), 1,000 crit_543_17 checks, "
        f"500 adversarial q_canon_set checks, 500 2/3-swap checks, & non-vacuity witnesses "
        f"T_7[C_3^7] (Case 1, pt #{p_c1}) / T_3[QR_7^3] (Case 2, pt #{p_c2}) PASS "
        f"({fmt_elapsed_ns(time.monotonic_ns() - t0)})!",
        flush=True,
    )
    return orbits21, rank_map21


# 20-vertex switching + relabeling + reversal isomorphism witness verifier (explicit 190-arc check!)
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
            ps_idx = certify_leaf_56_gf32_strict(r21)
            hist[ps_idx] = hist.get(ps_idx, 0) + 1
            n_leaves += 1
    return rep_idx, n_leaves, hist


def run_section_2_1(n_workers):
    print("\n=== Section 2.1: Case 1 (Reconstruct 403 N=18 -> 166 N=19 -> 651 N=20 -> 67 Classes -> 786 Certified Leaves) ===")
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



    # 2.1c: Reconstruct all 651 H_{11}^{(16)}-free 20-tournaments -> 651/651 explicit 190-arc witnesses -> 67 canonical 20-classes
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
        f"  2.1c PASS: 651/651 H_{{11}}^{{(16)}}-free 20-tournaments (70 C1 + 581 C2, 190-arc witnesses) -> "
        f"67 canonical 20-classes ({fmt_elapsed_ns(time.monotonic_ns() - t2)})!",
        flush=True,
    )

    # 2.1d: Soundness cross-check of Case-1 hot4 + fast3 prefilter on 500 random 1-extensions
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

    # 2.1e: Exhaustive scan of all 67 * 2^19 = 35,127,296 1-extensions + direct 56x56 GF(32) certification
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
        f"  2.1d PASS: Scanned all 67 * 2^19 = 35,127,296 extensions -> 786/786 Case-1 leaves "
        f"DIRECTLY 56x56 GF(32)-CERTIFIED (pts={dict(sorted(hist_c1.items()))}, "
        f"{fmt_elapsed_ns(time.monotonic_ns() - t3)})!",
        flush=True,
    )
    return tot_c1, hist_c1


# =============================================================================
# Section 2.2: Case 2 — All 278 Ranked Case-2 G_{192}-Orbits of 17 ->
#              Uncapped AC-3 + MRV Backtracking -> Direct 56x56 GF(32) Certification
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
                    ps_idx = certify_leaf_56_gf32_strict(rows21)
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


def run_section_2_2(orbits21, rank_map21, n_workers):
    print("\n=== Section 2.2: Case 2 (All 278 Ranked Case-2 G_{192}-Orbits of 17 -> 4,071 Certified Leaves) ===")
    t0 = time.monotonic_ns()
    _N21_ORBITS[:] = orbits21
    _N21_RANKMAP.clear()
    _N21_RANKMAP.update(rank_map21)
    dispatch_order = list(range(len(orbits21) - 1, -1, -1))
    res = run_parallel_or_seq(_worker_n21_144_c2, dispatch_order, n_workers, chunksize=1)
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
    if zero_orbs != 176 or tot_nodes != 460110 or tot_leaves != 4071:
        fail(
            f"Case-2 runtime guard mismatch: zero_orbs={zero_orbs} (exp 176), "
            f"tot_nodes={tot_nodes} (exp 460110), tot_leaves={tot_leaves} (exp 4071)"
        )
    print(
        f"  2.2 PASS: All 278 Case-2 orbits exhausted (176 dead at 0 nodes, 102 active, "
        f"460,110 MRV nodes) -> 4,071/4,071 Case-2 leaves DIRECTLY 56x56 GF(32)-CERTIFIED "
        f"(pts={dict(sorted(hist_c2.items()))}, {fmt_elapsed_ns(time.monotonic_ns() - t0)})!",
        flush=True,
    )
    return tot_leaves, hist_c2


def main():
    t_all = time.monotonic_ns()
    cpu_cnt = os.cpu_count()
    n_workers = 1 if (cpu_cnt is None or cpu_cnt < 2) else (6 if cpu_cnt >= 6 else cpu_cnt)
    run_section_0()
    run_section_0_bridge()
    run_section_1()
    orbits21, rank_map21 = run_section_2_0()
    c1_leaves, hist_c1 = run_section_2_1(n_workers)
    c2_leaves, hist_c2 = run_section_2_2(orbits21, rank_map21, n_workers)
    tot = c1_leaves + c2_leaves
    if c1_leaves != 786 or c2_leaves != 4071 or tot != 4857:
        fail(f"Final count guard mismatch: c1={c1_leaves}, c2={c2_leaves}, tot={tot}")
    print(
        f"\nALL CHECKS PASSED: Conjecture D at N = 21, (14, 4) PROVED & CERTIFIED "
        f"(Case 1: 786/786 {dict(sorted(hist_c1.items()))}; "
        f"Case 2: 4,071/4,071 {dict(sorted(hist_c2.items()))}; "
        f"Total: 4,857/4,857 leaves directly 56x56 GF(32)-certified, "
        f"elapsed {fmt_elapsed_ns(time.monotonic_ns() - t_all)})!",
        flush=True,
    )


if __name__ == "__main__":
    main()

