r"""
Standalone Pure-Math Zero-SAT Verifier for Conjecture D at N = 19, (e_1, e_2) = (12, 4)
======================================================================================

Verifies every computational component of Proposition 5.14 of paper/paper_conjd.tex
using ONLY the Python standard library, exact finite-field arithmetic over GF(2^16)
and GF(32), strict precision-tracked Laurent series arithmetic (with explicit exactness
tag end=None, no finite sentinel threshold), zero SAT solvers, zero assert statements,
zero floating-point math (integer time.monotonic_ns() with divmod used solely for
runtime logging), and zero division operators in executable code.

Sections:
  0.0  Field primitivity, 1,024-pair MUL32, 0**k rejection, and exactness-tagged
       Laurent series regression tests.
  0.1  Triple bridge (48x48 B^{(3)}_{19,L}|_{P_{11,3}}, 50x50 Engine-A N^{(g_1,g_2)}_{19,L},
       50x50 Engine-B N^{(h_1,h_2)}_{19,L}) & full 65x65 B_{19,L}|_{P_{12,4}} checks,
       entry-for-entry Seidel-switching and arc-reversal invariance on all three matrices,
       and fast GF(32) builder cross-check.
  1.1  Engine A: Strict precision-tracked Laurent spot-checks of Lemma 1.1 (exact
       eps^{-24} 2-Coalesce onto 50x50 M^{(A)}_{50,L}) and Lemma 1.2 (exact single-scale
       t^{-124} 1-Peel onto Theorem 1.1 28x28 N^{(1)}_{15,L|_R} * (det H_{11}^{(4,4,3)})^2)
       across two independent 19-tournaments.
  1.2  Engine A Lemma 1.3: Exhaustive checks of all 70 4-subsets of F_2^3 and 4 3-subsets
       of F_2^2; exhaustive GF(2^16) verification of all 315 P_aff-orbits of 15 with
       max <= 4 (234 WIN / 81 FAIL, 0 mismatches); explicit zero-slack (B1,B2,B3,B4)
       packings on all 234/234 winning orbits; exact eps^{-18} Hermite-Lagrange Laurent
       formula verified on 12 winning orbits.
  2.1  Engine B: Strict precision-tracked Laurent spot-checks of Lemma 2.1 (exact
       eps^{-28} 2-Coalesce onto zero-corner 50x50 M^{(B)}_{50,L}) and Lemma 2.2 (exact
       zero-peel s^{72} / t^{36} factorization onto Theorem 1.1 30x30 B^{(3)}_{16,L|_R}|_{P_{9,2}}
       * (det H_{10}^{(5,5)})^2) across two independent 19-tournaments.
  2.2  Engine B Lemma 2.3: Exhaustive GF(2^16) verification of all 64 4-part partitions
       of 16 (10 WIN / 54 FAIL, 0 mismatches, S_4-invariant across all 3 bipartition
       pairs) and exact eps^{-15} 5-rainbow-triple Hermite-Lagrange Laurent formula
       verified on all 10/10 winning partitions.
  3.0  Case-2 orbit table (467 h10_15 orbits -> 189 failing crit_443_15 -> 118 dead-at-Q
       under Engine B + 71 live orbits, 27,384 rank_map tuples), 1,000 crit_443_15
       cross-checks, 500 adversarial q_canon_set normalization tests, 500 brute-force
       1/2/3-swap dual-engine cross-checks, and Case-1 + Case-2 non-vacuity witnesses.
  3.1  Case 1 (Zero-vertex-deletion abstract split; standalone reconstruction):
       Reconstructs all 403 H_9^(14)-free 18-tournaments (403/403 153-arc witnesses ->
       61 classes) and scans all 61 * 2^17 = 7,995,392 1-extension masks to recover all
       166 H_{10}^{(15)}-free 19-tournament records (166/166 171-arc witnesses -> 9
       classes; 7 dual-engine-free + 159 Engine-B-positive), directly certifying EVERY
       SINGLE ONE (166/166) via 48x48 GF(32) B * B^{-1} = I_{48}.
  3.2  Case 2: Exhaustive 2-round AC-3 + uncapped MRV backtracking over all 71 live
       orbits (32 dead at 0 nodes, 39 active, 42,043 MRV nodes) -> 1,794 dual-engine-free
       Case-2 19-tournament search records, EVERY SINGLE ONE (1,794/1,794) directly
       certified via 48x48 GF(32) B * B^{-1} = I_{48} (overinclusive cover of 1,960/1,960
       directly certified search records; 1,801 dual-engine-free!).

Usage:
  python3 -B -O -W error verifiers/verify_conjd_n19_124_pure.py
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


ALL19 = (1 << 19) - 1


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

def q_canon_set(c_vec):
    """Return canonical internal Q-tournament representatives (with 0 -> 1) modulo
    Stab_{G_{192}}(c_vec) x Z_2 (arc reversal + post-reversal switch of U).
    """
    pairs6 = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))
    stab_actions = []
    for perm in itertools.permutations(range(4)):
        for swQ in range(8):
            s_bits = (0, swQ & 1, (swQ >> 1) & 1, (swQ >> 2) & 1)
            nc = [0] * 8
            for x in range(8):
                cx = c_vec[x]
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
            if tuple(nc) == c_vec:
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


# Fork-shared globals for parallelized N=18 Case-2 reconstruction, N=19 Case-1, and N=19 Case-2
_N18_C2_ORBS = []
_N18_RMAP14 = {}
_N19_CANON18 = []
_N19_ORBITS = []
_N19_RANKMAP = {}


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
# Section 0.1: Triple Bridge (48x48 B^{(3)}, 50x50 Engine A, 50x50 Engine B)
# =============================================================================
def build_B3_gf16(n, d1, d2, L, ws):
    lam = lagrange_weights_gf16(ws)
    wp = [[1] for _ in range(n)]
    for u in range(n):
        for _ in range(d1 + d2 + 1):
            wp[u].append(gf16_mul(wp[u][-1], ws[u]))
    S = [[0] * (d1 + d2 + 1) for _ in range(d1 + d2 + 1)]
    for u in range(n):
        wpu = wp[u]
        lu = lam[u]
        for v in range(n):
            if L[u][v]:
                d = ws[u] ^ ws[v]
                wt = gf16_mul(gf16_mul(lu, lam[v]), gf16_mul(d, gf16_mul(d, d)))
                wpv = wp[v]
                for p in range(d1 + d2 + 1):
                    c = gf16_mul(wt, wpu[p])
                    Sp = S[p]
                    for q in range(d1 + d2 + 1):
                        Sp[q] ^= gf16_mul(c, wpv[q])
    pairs = [(i, j) for i in range(d1 + 1) for j in range(d2 + 1)]
    return [[S[i1 + j2][j1 + i2] for (i2, j2) in pairs] for (i1, j1) in pairs]


def build_N50_engineA_gf16(L, ws, r, p, a1, a2):
    """50x50 Engine-A matrix on P_{11,3} + K e_1 + K e_2 with
    g_1(X,Y) = (X+w_{a1})(X+w_{a2})(X+w_p)(Y+w_r), g_2(X,Y) = (X+w_{a1})(X+w_{a2}) X^{10} Y^4."""
    B48 = build_B3_gf16(19, 11, 3, L, ws)
    M = [row + [0, 0] for row in B48] + [[0] * 50, [0] * 50]
    lam = lagrange_weights_gf16(ws)
    wp = [[1] for _ in range(19)]
    for u in range(19):
        for _ in range(16):
            wp[u].append(gf16_mul(wp[u][-1], ws[u]))
    Qa = [gf16_mul(ws[u] ^ ws[a1], ws[u] ^ ws[a2]) for u in range(19)]
    for u in range(19):
        lu = lam[u]
        for v in range(19):
            if not L[u][v]:
                continue
            d = ws[u] ^ ws[v]
            b2 = gf16_mul(gf16_mul(lu, lam[v]), gf16_mul(d, d))
            # g_1(w_v, w_u) = Qa[v] * (w_v + w_p) * (w_u + w_r)
            g1vu = gf16_mul(Qa[v], gf16_mul(ws[v] ^ ws[p], ws[u] ^ ws[r]))
            f1 = gf16_mul(b2, g1vu)
            # g_2(w_v, w_u) = Qa[v] * w_v^{10} * w_u^4
            g2vu = gf16_mul(Qa[v], gf16_mul(wp[v][10], wp[u][4]))
            f2 = gf16_mul(b2, g2vu)
            for i1 in range(12):
                for j1 in range(4):
                    idx = i1 * 4 + j1
                    mon = gf16_mul(wp[u][i1], wp[v][j1])
                    if f1:
                        M[idx][48] ^= gf16_mul(f1, mon)
                    if f2:
                        M[idx][49] ^= gf16_mul(f2, mon)
    for idx in range(48):
        M[48][idx] = M[idx][48]
        M[49][idx] = M[idx][49]
    return M


def build_N50_engineB_gf16(L, ws, a1, a2):
    """50x50 Engine-B matrix on P_{11,3} + K e_1 + K e_2 with
    h_1(X,Y) = (X+w_{a2}) Y^4, h_2(X,Y) = (X+w_{a1}) Y^4."""
    B48 = build_B3_gf16(19, 11, 3, L, ws)
    M = [row + [0, 0] for row in B48] + [[0] * 50, [0] * 50]
    lam = lagrange_weights_gf16(ws)
    wp = [[1] for _ in range(19)]
    for u in range(19):
        for _ in range(16):
            wp[u].append(gf16_mul(wp[u][-1], ws[u]))
    for u in range(19):
        lu = lam[u]
        wu4 = wp[u][4]
        for v in range(19):
            if not L[u][v]:
                continue
            d = ws[u] ^ ws[v]
            b2 = gf16_mul(gf16_mul(lu, lam[v]), gf16_mul(d, d))
            f1 = gf16_mul(b2, gf16_mul(ws[v] ^ ws[a2], wu4))
            f2 = gf16_mul(b2, gf16_mul(ws[v] ^ ws[a1], wu4))
            for i1 in range(12):
                for j1 in range(4):
                    idx = i1 * 4 + j1
                    mon = gf16_mul(wp[u][i1], wp[v][j1])
                    if f1:
                        M[idx][48] ^= gf16_mul(f1, mon)
                    if f2:
                        M[idx][49] ^= gf16_mul(f2, mon)
    for idx in range(48):
        M[48][idx] = M[idx][48]
        M[49][idx] = M[idx][49]
    return M


def build_full_B65_gf16(L, ws):
    """Full 65x65 local detector matrix B_{19,L}|_{P_{12,4}} over GF(2^16)."""
    lam = lagrange_weights_gf16(ws)
    wp = [[1] for _ in range(19)]
    for u in range(19):
        for _ in range(17):
            wp[u].append(gf16_mul(wp[u][-1], ws[u]))
    S = [[0] * 17 for _ in range(17)]
    for u in range(19):
        wpu = wp[u]
        lu = lam[u]
        for v in range(19):
            if L[u][v]:
                wt = gf16_mul(gf16_mul(lu, lam[v]), ws[u] ^ ws[v])
                wpv = wp[v]
                for p in range(17):
                    c = gf16_mul(wt, wpu[p])
                    Sp = S[p]
                    for q in range(17):
                        Sp[q] ^= gf16_mul(c, wpv[q])
    pairs = [(i, j) for i in range(13) for j in range(5)]
    return [[S[i1 + j2][j1 + i2] for (i2, j2) in pairs] for (i1, j1) in pairs]


def run_section_0_bridge():
    print("\n=== Section 0.1: Triple Bridge (48x48 / 50x50 A / 50x50 B) & Invariance ===")
    t0 = time.monotonic_ns()
    rng = random.Random(1912401)
    for trial in range(3):
        L = [[0] * 19 for _ in range(19)]
        for u in range(19):
            for v in range(u + 1, 19):
                b = rng.randrange(2)
                L[u][v] = b
                L[v][u] = 1 - b
        ws = sample_range_int(rng, 1, 65536, 19)
        B48 = build_B3_gf16(19, 11, 3, L, ws)
        NA = build_N50_engineA_gf16(L, ws, 15, 16, 17, 18)
        NB = build_N50_engineB_gf16(L, ws, 17, 18)
        B65 = build_full_B65_gf16(L, ws)
        # Check symmetry and zero diagonal on all three alternating matrices
        for name, mat in (("B48", B48), ("NA50", NA), ("NB50", NB)):
            sz = len(mat)
            for i in range(sz):
                if mat[i][i] != 0:
                    fail(f"{name} nonzero diagonal at {i}")
                for j in range(i + 1, sz):
                    if mat[i][j] != mat[j][i]:
                        fail(f"{name} asymmetric at ({i},{j})")
        # Non-singularity check on all four matrices
        if gf16_det(B48) == 0 or gf16_det(NA) == 0 or gf16_det(NB) == 0 or gf16_det(B65) == 0:
            fail(f"Singular bridge matrix on random trial {trial}")
        # Entry-for-entry Seidel-switching invariance on all three matrices
        Aset = {u for u in range(19) if rng.randrange(2)}
        Ls = [[0] * 19 for _ in range(19)]
        Lop = [[0] * 19 for _ in range(19)]
        for u in range(19):
            for v in range(19):
                if u != v:
                    Ls[u][v] = L[u][v] ^ (1 if u in Aset else 0) ^ (1 if v in Aset else 0)
                    Lop[u][v] = 1 - L[u][v]
        if build_B3_gf16(19, 11, 3, Ls, ws) != B48 or build_B3_gf16(19, 11, 3, Lop, ws) != B48:
            fail(f"B48 failed Seidel/reversal invariance on trial {trial}")
        if build_N50_engineA_gf16(Ls, ws, 15, 16, 17, 18) != NA or build_N50_engineA_gf16(Lop, ws, 15, 16, 17, 18) != NA:
            fail(f"Engine-A NA50 failed Seidel/reversal invariance on trial {trial}")
        if build_N50_engineB_gf16(Ls, ws, 17, 18) != NB or build_N50_engineB_gf16(Lop, ws, 17, 18) != NB:
            fail(f"Engine-B NB50 failed Seidel/reversal invariance on trial {trial}")

    # Fast GF(32) builder cross-check against direct double sum on 1 random 19-tournament
    ws32, lam32, wp32, wt3_32 = GF32_PT_SETS_19[0]
    L0 = [[0] * 19 for _ in range(19)]
    rows0 = [0] * 19
    for u in range(19):
        for v in range(u + 1, 19):
            b = rng.randrange(2)
            L0[u][v] = b
            L0[v][u] = 1 - b
            if b:
                rows0[u] |= 1 << v
            else:
                rows0[v] |= 1 << u
    S = [[0] * 15 for _ in range(15)]
    for u in range(19):
        ru = rows0[u]
        wpu = wp32[u]
        wt3u = wt3_32[u]
        for v in range(19):
            if (ru >> v) & 1:
                wt = wt3u[v]
                wpv = wp32[v]
                for p in range(15):
                    c = MUL32[wt][wpu[p]]
                    for q in range(15):
                        S[p][q] ^= MUL32[c][wpv[q]]
    M_fast = [[S[i1 + j2][j1 + i2] for (i2, j2) in PAIRS_48] for (i1, j1) in PAIRS_48]
    for r_i, (i1, j1) in enumerate(PAIRS_48):
        for c_i, (i2, j2) in enumerate(PAIRS_48):
            acc = 0
            for u in range(19):
                for v in range(19):
                    if L0[u][v]:
                        d = ws32[u] ^ ws32[v]
                        d3 = MUL32[MUL32[d][d]][d]
                        t = MUL32[MUL32[lam32[u]][lam32[v]]][d3]
                        t = MUL32[t][MUL32[wp32[u][i1]][wp32[v][j1]]]
                        t = MUL32[t][MUL32[wp32[v][i2]][wp32[u][j2]]]
                        acc ^= t
            if acc != M_fast[r_i][c_i]:
                fail(f"GF(32) 48x48 builder mismatch at ({r_i}, {c_i})")
    print(f"  0.1 PASS: 3 trials of 48x48/50x50-A/50x50-B/65x65 bridge + exact Seidel/reversal invariance + GF(32) builder check ({fmt_elapsed_ns(time.monotonic_ns() - t0)})!", flush=True)


# =============================================================================
# Section 1: Engine A — 50x50 2-Coalesce + 1-Peel (N = 19 -> 15) & Edmonds crit_443_15
# =============================================================================
def build_N28_15_gf16(L, ws15):
    """28x28 bordered matrix N^{(1)}_{15, L|_R} on P_{8,2} + K e_1 over GF(2^16)."""
    B27 = build_B3_gf16(15, 8, 2, L, ws15)
    N28 = [row + [0] for row in B27] + [[0] * 28]
    lam15 = lagrange_weights_gf16(ws15)
    wp15 = [[1] for _ in range(15)]
    for u in range(15):
        for _ in range(10):
            wp15[u].append(gf16_mul(wp15[u][-1], ws15[u]))
    for u in range(15):
        for v in range(15):
            if L[u][v]:
                d = ws15[u] ^ ws15[v]
                b2 = gf16_mul(gf16_mul(lam15[u], lam15[v]), gf16_mul(d, d))
                for i1 in range(9):
                    for j1 in range(3):
                        N28[i1 * 3 + j1][27] ^= gf16_mul(b2, gf16_mul(wp15[u][i1], wp15[v][j1]))
    for i in range(27):
        N28[27][i] = N28[i][27]
    return N28


def build_M50_engineA_gf16(L, ws17):
    """50x50 coalesced limit matrix M^{(A)}_{50, L} on P_{9,3} [40] + L1 [4] + L2 [4] + e1 [1] + e2 [1],
    for Q = (r=15, p=16, a1=17, a2=18), V_rem = 0..16."""
    r, p, a1, a2 = 15, 16, 17, 18
    lam17 = lagrange_weights_gf16(ws17)
    wp17 = [[1] for _ in range(17)]
    for u in range(17):
        for _ in range(15):
            wp17[u].append(gf16_mul(wp17[u][-1], ws17[u]))
    B40 = build_B3_gf16(17, 9, 3, L, ws17)
    M = [row + [0] * 10 for row in B40] + [[0] * 50 for _ in range(10)]
    for u in range(17):
        for v in range(17):
            if not L[u][v]:
                continue
            d = ws17[u] ^ ws17[v]
            b2 = gf16_mul(gf16_mul(lam17[u], lam17[v]), gf16_mul(d, d))
            fe1 = gf16_mul(b2, gf16_mul(ws17[v] ^ ws17[p], ws17[u] ^ ws17[r]))
            fe2 = gf16_mul(b2, gf16_mul(wp17[v][10], wp17[u][4]))
            for i1 in range(10):
                for j1 in range(4):
                    idx = i1 * 4 + j1
                    mon = gf16_mul(wp17[u][i1], wp17[v][j1])
                    if fe1:
                        M[idx][48] ^= gf16_mul(fe1, mon)
                    if fe2:
                        M[idx][49] ^= gf16_mul(fe2, mon)
    for idx in range(40):
        M[48][idx] = M[idx][48]
        M[49][idx] = M[idx][49]
    for k, ak in enumerate((a1, a2)):
        Tk = [u for u in range(17) if u != r and L[u][ak] != L[u][r]]
        for u in Tk:
            d = ws17[u] ^ ws17[r]
            d2 = gf16_mul(d, d)
            d3 = gf16_mul(d2, d)
            b3 = gf16_mul(lam17[u], d3)
            b2 = gf16_mul(lam17[u], d2)
            for i1 in range(10):
                for j1 in range(4):
                    idx = i1 * 4 + j1
                    fu = gf16_mul(wp17[u][i1], wp17[r][j1])
                    for m in range(4):
                        val = gf16_mul(b3, gf16_mul(wp17[u][m], fu))
                        M[idx][40 + 4 * k + m] ^= val
                        M[40 + 4 * k + m][idx] ^= val
            for m in range(4):
                val = gf16_mul(b2, gf16_mul(wp17[u][10 + m], wp17[r][4]))
                M[49][40 + 4 * k + m] ^= val
                M[40 + 4 * k + m][49] ^= val
    return M


def check_engineA_lemma_1_1_and_1_2(L, ws15, wr0, wp0, al1, al2, ar, ap, rp=6):
    r, p, a1, a2 = 15, 16, 17, 18
    ws17 = ws15 + [wr0, wp0]
    lam17 = lagrange_weights_gf16(ws17)
    dMA = gf16_det(build_M50_engineA_gf16(L, ws17))
    if dMA == 0:
        fail("Engine A test matrix M^{(A)}_{50,L} is unexpectedly singular")

    # Lemma 1.1: Strict precision-tracked Laurent check of 2-Coalesce (transformed basis)
    we = [l_const(ws17[u], 0) for u in range(17)] + [
        l_add(l_const(ws17[r], 0), l_const(al1, 1)),
        l_add(l_const(ws17[r], 0), l_const(al2, 1)),
    ]
    lame = []
    for u in range(19):
        prod = l_const(1, 0)
        for v in range(19):
            if v != u:
                prod = l_mul(prod, l_add(we[u], we[v]), rp)
        lame.append(l_inv(prod, rp))
    wpe = [[l_const(1, 0)] for _ in range(19)]
    for u in range(19):
        for _ in range(13):
            wpe[u].append(l_mul(wpe[u][-1], we[u], rp))
    Qe = [l_mul(l_add(we[u], we[a1]), l_add(we[u], we[a2]), rp) for u in range(19)]
    Fe = []
    for i in range(10):
        for j in range(4):
            mat = [[None] * 19 for _ in range(19)]
            for u in range(19):
                if Qe[u] is None:
                    continue
                xu = l_mul(Qe[u], wpe[u][i], rp)
                for v in range(19):
                    mat[u][v] = l_mul(xu, wpe[v][j], rp)
            Fe.append(mat)
    for ak_other in (a2, a1):
        for m in range(4):
            mat = [[None] * 19 for _ in range(19)]
            for u in range(19):
                xu = l_mul(l_const(1, 1), l_add(we[u], we[ak_other]), rp)
                if xu is None:
                    continue
                for v in range(19):
                    mat[u][v] = l_mul(xu, wpe[v][m], rp)
            Fe.append(mat)
    Ne = [[None] * 50 for _ in range(50)]
    for u in range(19):
        for v in range(19):
            if not L[u][v]:
                continue
            d = l_add(we[u], we[v])
            d2 = l_mul(d, d, rp)
            d3 = l_mul(d2, d, rp)
            ll = l_mul(lame[u], lame[v], rp)
            b3 = l_mul(ll, d3, rp)
            b2 = l_mul(ll, d2, rp)
            for a in range(48):
                fa = Fe[a][u][v]
                if fa is None:
                    continue
                ba = l_mul(b3, fa, rp)
                for b in range(a + 1, 48):
                    fb = Fe[b][v][u]
                    if fb is not None:
                        Ne[a][b] = l_add(Ne[a][b], l_mul(ba, fb, rp))
            if Qe[v] is not None:
                g1vu = l_mul(Qe[v], l_mul(l_add(we[v], we[p]), l_add(we[u], we[r]), rp), rp)
                if g1vu is not None:
                    fe1 = l_mul(b2, g1vu, rp)
                    for a in range(48):
                        fa = Fe[a][u][v]
                        if fa is not None:
                            Ne[a][48] = l_add(Ne[a][48], l_mul(fe1, fa, rp))
                g2vu = l_mul(Qe[v], l_mul(wpe[v][10], wpe[u][4], rp), rp)
                if g2vu is not None:
                    fe2 = l_mul(b2, g2vu, rp)
                    for a in range(48):
                        fa = Fe[a][u][v]
                        if fa is not None:
                            Ne[a][49] = l_add(Ne[a][49], l_mul(fe2, fa, rp))
    for i in range(50):
        for j in range(i + 1, 50):
            if Ne[i][j] is not None:
                Ne[j][i] = Ne[i][j]
    N0 = [[0] * 50 for _ in range(50)]
    for i in range(50):
        for j in range(50):
            x = Ne[i][j]
            if x is None:
                continue
            if x[0] == "ZERO_O":
                if x[1] <= 0:
                    fail(f"Engine A Lemma 1.1 ambiguous truncated zero {x} at ({i},{j})")
            else:
                va, ca, ea = x
                if va < 0:
                    fail(f"Engine A Lemma 1.1 negative valuation {va} at ({i},{j})")
                if ea is not None and ea <= 0:
                    fail(f"Engine A Lemma 1.1 insufficient precision {x} at ({i},{j})")
                if va == 0:
                    N0[i][j] = ca[0]
    dN0 = gf16_det(N0)
    pred1 = gf16_mul(gf16_pow(lam17[r], 16), gf16_inv(gf16_mul(gf16_pow(al1, 8), gf16_pow(al2, 8))))
    pred1 = gf16_mul(pred1, dMA)
    if dN0 == 0 or dN0 != pred1:
        fail(f"Engine A Lemma 1.1 mismatch: got {dN0}, expected {pred1}")

    # Also verify exact raw Laurent determinant of N^{(g1,g2)} at 1 point? No, Delta_init^2 = eps^{24}(al1+al2)^8
    # is algebraic; cross-check transformed det with l_det directly to verify leading valuation = 0!
    dNe_full = l_det(Ne, rel_prec=4)
    if dNe_full is None or dNe_full[0] != 0 or dNe_full[1][0] != pred1:
        fail(f"Engine A Lemma 1.1 full Laurent l_det mismatch: {dNe_full} vs {pred1}")

    # Lemma 1.2: Strict precision-tracked Laurent check of single-scale 1-Peel (w_r=ar t^{-2}, w_p=ap t^{-2})
    wt = [l_const(ws15[u], 0) for u in range(15)] + [l_const(ar, -2), l_const(ap, -2)]
    lamt = []
    for u in range(17):
        prod = l_const(1, 0)
        for v in range(17):
            if v != u:
                prod = l_mul(prod, l_add(wt[u], wt[v]), rp)
        lamt.append(l_inv(prod, rp))
    wpt = [[l_const(1, 0)] for _ in range(17)]
    for u in range(17):
        for _ in range(14):
            wpt[u].append(l_mul(wpt[u][-1], wt[u], rp))
    Ft = []
    for i in range(9):
        for j in range(3):
            mat = [[None] * 17 for _ in range(17)]
            for u in range(17):
                xu = l_mul(l_add(wt[u], wt[p]), wpt[u][i], rp)
                if xu is None:
                    continue
                for v in range(17):
                    yv = l_mul(l_add(wt[v], wt[r]), wpt[v][j], rp)
                    if yv is not None:
                        mat[u][v] = l_mul(xu, yv, rp)
            Ft.append(mat)
    for i in range(10):
        mat = [[None] * 17 for _ in range(17)]
        for u in range(17):
            for v in range(17):
                mat[u][v] = l_mul(wpt[u][i], wpt[v][3], rp)
        Ft.append(mat)
    for j in range(3):
        mat = [[None] * 17 for _ in range(17)]
        for u in range(17):
            for v in range(17):
                yv = l_mul(l_add(wt[v], wt[r]), wpt[v][j], rp)
                if yv is not None:
                    mat[u][v] = l_mul(wpt[u][9], yv, rp)
        Ft.append(mat)
    f_to_m = list(range(27)) + list(range(28, 38)) + list(range(39, 42))
    scales = [0] * 28 + [-3] * 11 + [-1] * 3 + [11] * 8
    Mt = [[None] * 50 for _ in range(50)]
    for u in range(17):
        for v in range(17):
            if not L[u][v]:
                continue
            d = l_add(wt[u], wt[v])
            d2 = l_mul(d, d, rp)
            d3 = l_mul(d2, d, rp)
            ll = l_mul(lamt[u], lamt[v], rp)
            b3 = l_mul(ll, d3, rp)
            b2 = l_mul(ll, d2, rp)
            for a in range(40):
                fa = Ft[a][u][v]
                if fa is None:
                    continue
                ba = l_mul(b3, fa, rp)
                ma = f_to_m[a]
                for b in range(a + 1, 40):
                    fb = Ft[b][v][u]
                    if fb is not None:
                        mb = f_to_m[b]
                        Mt[ma][mb] = l_add(Mt[ma][mb], l_mul(ba, fb, rp))
            fe1 = l_mul(b2, l_mul(l_add(wt[v], wt[p]), l_add(wt[u], wt[r]), rp), rp)
            if fe1 is not None:
                for a in range(40):
                    fa = Ft[a][u][v]
                    if fa is not None:
                        ma = f_to_m[a]
                        Mt[ma][27] = l_add(Mt[ma][27], l_mul(fe1, fa, rp))
            fe2 = l_mul(b2, l_mul(wpt[v][10], wpt[u][4], rp), rp)
            if fe2 is not None:
                for a in range(40):
                    fa = Ft[a][u][v]
                    if fa is not None:
                        ma = f_to_m[a]
                        Mt[ma][38] = l_add(Mt[ma][38], l_mul(fe2, fa, rp))
    for i in range(50):
        for j in range(i + 1, 50):
            if Mt[i][j] is not None and Mt[j][i] is None:
                Mt[j][i] = Mt[i][j]
            elif Mt[j][i] is not None and Mt[i][j] is None:
                Mt[i][j] = Mt[j][i]
    for k, ak in enumerate((a1, a2)):
        Tk = [u for u in range(17) if u != r and L[u][ak] != L[u][r]]
        for u in Tk:
            d = l_add(wt[u], wt[r])
            d2 = l_mul(d, d, rp)
            d3 = l_mul(d2, d, rp)
            b3 = l_mul(lamt[u], d3, rp)
            b2 = l_mul(lamt[u], d2, rp)
            for a in range(40):
                fa = Ft[a][u][r]
                if fa is None:
                    continue
                ma = f_to_m[a]
                for m in range(4):
                    val = l_mul(b3, l_mul(wpt[u][m], fa, rp), rp)
                    Mt[ma][42 + 4 * k + m] = l_add(Mt[ma][42 + 4 * k + m], val)
                    Mt[42 + 4 * k + m][ma] = Mt[ma][42 + 4 * k + m]
            for m in range(4):
                val = l_mul(b2, l_mul(wpt[u][10 + m], wpt[r][4], rp), rp)
                Mt[38][42 + 4 * k + m] = l_add(Mt[38][42 + 4 * k + m], val)
                Mt[42 + 4 * k + m][38] = Mt[38][42 + 4 * k + m]
    M0t = [[0] * 50 for _ in range(50)]
    for i in range(50):
        for j in range(50):
            x = Mt[i][j]
            if x is None:
                continue
            sc = scales[i] + scales[j]
            if x[0] == "ZERO_O":
                if x[1] + sc <= 0:
                    fail(f"Engine A Lemma 1.2 ambiguous truncated zero {x} at ({i},{j})")
            else:
                va, ca, ea = x
                if va + sc < 0:
                    fail(f"Engine A Lemma 1.2 negative scaled valuation {va + sc} at ({i},{j})")
                if ea is not None and ea + sc <= 0:
                    fail(f"Engine A Lemma 1.2 insufficient precision {x} at ({i},{j})")
                if va + sc == 0:
                    M0t[i][j] = ca[0]
    dM0t = gf16_det(M0t)
    dN28 = gf16_det(build_N28_15_gf16(L, ws15))
    lam15 = lagrange_weights_gf16(ws15)
    wp15 = [[1] for _ in range(15)]
    for u in range(15):
        for _ in range(14):
            wp15[u].append(gf16_mul(wp15[u][-1], ws15[u]))
    T1 = [u for u in range(15) if L[u][a1] != L[u][r]]
    T2 = [u for u in range(15) if L[u][a2] != L[u][r]]
    Tp = [u for u in range(15) if L[u][p] != L[u][r]]
    H11 = [[0] * 11 for _ in range(11)]
    for i in range(11):
        for m in range(4):
            s1 = 0
            s2 = 0
            for u in T1:
                s1 ^= gf16_mul(lam15[u], wp15[u][i + m])
            for u in T2:
                s2 ^= gf16_mul(lam15[u], wp15[u][i + m])
            H11[i][m] = s1
            H11[i][4 + m] = s2
        for m in range(3):
            sp = 0
            for u in Tp:
                sp ^= gf16_mul(lam15[u], wp15[u][i + m])
            H11[i][8 + m] = sp
    dH11 = gf16_det(H11)
    pred2 = gf16_mul(dN28, gf16_mul(dH11, dH11))
    pred2 = gf16_mul(pred2, gf16_pow(ar, 80))
    pred2 = gf16_mul(pred2, gf16_inv(gf16_mul(gf16_pow(ap, 22), gf16_pow(ap ^ ar, 6))))
    if dM0t == 0 or dM0t != pred2:
        fail(f"Engine A Lemma 1.2 mismatch: got {dM0t}, expected {pred2}")
    # Also check exact scaled Laurent l_det directly to verify valuation = 0!
    Ms = [[l_mul(Mt[i][j], l_const(1, scales[i] + scales[j]), rp) if Mt[i][j] is not None else None for j in range(50)] for i in range(50)]
    dMs_full = l_det(Ms, rel_prec=4)
    if dMs_full is None or dMs_full[0] != 0 or dMs_full[1][0] != pred2:
        fail(f"Engine A Lemma 1.2 full Laurent l_det mismatch: {dMs_full} vs {pred2}")
    return dN0, dM0t


def crit_443_15_fixed(c0, c1, c2, c3, c4, c5, c6, c7):
    if c0 > 4 or c1 > 4 or c2 > 4 or c3 > 4 or c4 > 4 or c5 > 4 or c6 > 4 or c7 > 4:
        return False
    if c0 + c4 > 7 or c1 + c5 > 7 or c2 + c6 > 7 or c3 + c7 > 7:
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
    for w in (c1 + c3 + c5 + c7, c2 + c3 + c6 + c7, c1 + c2 + c5 + c6):
        if w < 4 or w > 11:
            return False
    for w in (c4 + c5 + c6 + c7, c1 + c3 + c4 + c6, c2 + c3 + c4 + c5, c1 + c2 + c4 + c7):
        if w < 3 or w > 12:
            return False
    return True


def crit_443_15(c0, c1, c2, c3, c4, c5, c6, c7):
    if c0 > 4 or c1 > 4 or c2 > 4 or c3 > 4 or c4 > 4 or c5 > 4 or c6 > 4 or c7 > 4:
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
    w1 = c1 + c3 + c5 + c7
    if w1 < 3 or w1 > 12:
        return False
    w2 = c2 + c3 + c6 + c7
    if w2 < 3 or w2 > 12:
        return False
    w3 = c1 + c2 + c5 + c6
    if w3 < 3 or w3 > 12:
        return False
    w4 = c4 + c5 + c6 + c7
    if w4 < 3 or w4 > 12:
        return False
    w5 = c1 + c3 + c4 + c6
    if w5 < 3 or w5 > 12:
        return False
    w6 = c2 + c3 + c4 + c5
    if w6 < 3 or w6 > 12:
        return False
    w7 = c1 + c2 + c4 + c7
    if w7 < 3 or w7 > 12:
        return False
    if (
        4 <= w1 <= 11 and 4 <= w2 <= 11 and 4 <= w3 <= 11
        and c0 + c4 <= 7 and c1 + c5 <= 7 and c2 + c6 <= 7 and c3 + c7 <= 7
    ):
        return True
    if (
        4 <= w2 <= 11 and 4 <= w4 <= 11 and 4 <= w6 <= 11
        and c0 + c1 <= 7 and c2 + c3 <= 7 and c4 + c5 <= 7 and c6 + c7 <= 7
    ):
        return True
    if (
        4 <= w1 <= 11 and 4 <= w4 <= 11 and 4 <= w5 <= 11
        and c0 + c2 <= 7 and c1 + c3 <= 7 and c4 + c6 <= 7 and c5 + c7 <= 7
    ):
        return True
    if (
        4 <= w3 <= 11 and 4 <= w5 <= 11 and 4 <= w6 <= 11
        and c0 + c7 <= 7 and c1 + c6 <= 7 and c2 + c5 <= 7 and c3 + c4 <= 7
    ):
        return True
    return False


def _vand_gf16(arr):
    pr = 1
    for i in range(len(arr)):
        for j in range(i + 1, len(arr)):
            pr = gf16_mul(pr, arr[i] ^ arr[j])
    return pr


def run_section_1():
    print("\n=== Section 1: Engine A (50x50 2-Coalesce + 1-Peel & Zero-Slack Edmonds crit_443_15) ===")
    t0 = time.monotonic_ns()
    rng = random.Random(1912410)
    # 1.1 Two independent random 19-tournaments verifying Lemmas 1.1 & 1.2
    for tr in range(2):
        L = [[0] * 19 for _ in range(19)]
        for u in range(19):
            for v in range(u + 1, 19):
                b = rng.randrange(2)
                L[u][v] = b
                L[v][u] = 1 - b
        # Ensure (T1, T2, Tp) on R=0..14 has a winning 8-atom vector (2,2,2,2,2,2,2,1) so det(H11) != 0
        for u in range(15):
            code = u & 7
            L[u][15] = 1
            L[15][u] = 0
            b1 = code & 1
            b2 = (code >> 1) & 1
            bp = (code >> 2) & 1
            L[u][17] = 1 ^ b1
            L[17][u] = b1
            L[u][18] = 1 ^ b2
            L[18][u] = b2
            L[u][16] = 1 ^ bp
            L[16][u] = bp
        pts = sample_range_int(rng, 1, 65536, 21)
        ws15 = pts[:15]
        wr0, wp0, al1, al2, ar, ap = pts[15], pts[16], pts[17], pts[18], pts[19], pts[20]
        d1, d2 = check_engineA_lemma_1_1_and_1_2(L, ws15, wr0, wp0, al1, al2, ar, ap, rp=6)
        print(f"  1.1 trial {tr + 1}/2 PASS: Lemma 1.1 det={d1}, Lemma 1.2 det={d2} (EXACT match!)", flush=True)

    # 1.2 Exhaustive checks of 70 4-subsets of F_2^3, 4 3-subsets of F_2^2, 315 P_aff-orbits, 234 packings, 12 HL checks
    aff3_bases = []
    aff3_planes = 0
    for quad in itertools.combinations(range(8), 4):
        if (quad[0] ^ quad[1] ^ quad[2] ^ quad[3]) != 0:
            aff3_bases.append(quad)
        else:
            aff3_planes += 1
    if len(aff3_bases) != 56 or aff3_planes != 14:
        fail(f"Expected 56 affine bases + 14 planes in F_2^3, got {len(aff3_bases)} + {aff3_planes}")

    # Verify det(C_k) = V_4(y)^{-1} on all 56 affine bases of F_2^3 and det(C^{(2)}) = V_3(w)^{-1} on all 4 triples of F_2^2
    y4 = sample_range_int(rng, 1, 65536, 4)
    lam4 = lagrange_weights_gf16(y4)
    v4_inv = gf16_inv(_vand_gf16(y4))
    for quad in aff3_bases:
        Ck = [[0] * 3 for _ in range(3)]
        for i in range(3):
            for bit in range(3):
                s = 0
                for j in range(4):
                    if (quad[j] >> bit) & 1:
                        s ^= gf16_mul(lam4[j], gf16_pow(y4[j], i))
                Ck[i][bit] = s
        if gf16_det(Ck) != v4_inv:
            fail(f"det(C_k) != V_4(y)^-1 on affine base {quad}")

    w3 = sample_range_int(rng, 1, 65536, 3)
    lam3 = lagrange_weights_gf16(w3)
    v3_inv = gf16_inv(_vand_gf16(w3))
    for tri in itertools.combinations(range(4), 3):
        C2 = [[0] * 2 for _ in range(2)]
        for i in range(2):
            for bit in range(2):
                s = 0
                for j in range(3):
                    if (tri[j] >> bit) & 1:
                        s ^= gf16_mul(lam3[j], gf16_pow(w3[j], i))
                C2[i][bit] = s
        if gf16_det(C2) != v3_inv:
            fail(f"det(C^(2)) != V_3(w)^-1 on F_2^2 triple {tri}")

    # Build P_aff (size 192: invertible 3x3 F_2 matrices fixing e_2=4, plus 8 shifts)
    paff = []
    for v0 in range(8):
        if (v0 & 3) == 0:
            continue
        for v1 in range(8):
            if (v1 & 3) == 0 or (v1 & 3) == (v0 & 3):
                continue
            for shift in range(8):
                mp = [0] * 8
                for x in range(8):
                    y = shift
                    if x & 1:
                        y ^= v0
                    if x & 2:
                        y ^= v1
                    if x & 4:
                        y ^= 4
                    mp[x] = y
                paff.append(tuple(mp))
    paff = sorted(set(paff))
    if len(paff) != 192:
        fail(f"Expected |P_aff|=192, got {len(paff)}")

    paff_orbs = set()
    for comp in gen_comps(15, 8):
        if max(comp) <= 4:
            best = None
            for mp in paff:
                t = tuple(comp[mp[i]] for i in range(8))
                if best is None or t < best:
                    best = t
            paff_orbs.add(best)
    if len(paff_orbs) != 315:
        fail(f"Expected 315 P_aff-orbits of 15 with max<=4, got {len(paff_orbs)}")

    ws15 = sample_range_int(rng, 1, 65536, 15)
    lam15 = lagrange_weights_gf16(ws15)
    wp15 = [[1] for _ in range(15)]
    for u in range(15):
        for _ in range(14):
            wp15[u].append(gf16_mul(wp15[u][-1], ws15[u]))

    def find_zero_slack_packing(c):
        rem = list(c)

        def dfs(k, sidx, chosen):
            if k == 3:
                u3 = []
                for x in range(8):
                    u3.extend([x] * rem[x])
                if len(u3) == 3 and len({x & 3 for x in u3}) == 3:
                    return chosen + [tuple(u3)]
                return None
            for idx in range(sidx, len(aff3_bases)):
                B = aff3_bases[idx]
                if rem[B[0]] and rem[B[1]] and rem[B[2]] and rem[B[3]]:
                    for x in B:
                        rem[x] -= 1
                    res = dfs(k + 1, idx, chosen + [B])
                    if res is not None:
                        return res
                    for x in B:
                        rem[x] += 1
            return None

        return dfs(0, 0, [])

    wins_paff = []
    packings = {}
    for c in sorted(paff_orbs):
        pred = crit_443_15_fixed(*c)
        bits = []
        for x in range(8):
            bits.extend([x] * c[x])
        T1 = [u for u in range(15) if bits[u] & 1]
        T2 = [u for u in range(15) if bits[u] & 2]
        Tp = [u for u in range(15) if bits[u] & 4]
        H = [[0] * 11 for _ in range(11)]
        for i in range(11):
            for m in range(4):
                s1 = 0
                s2 = 0
                for u in T1:
                    s1 ^= gf16_mul(lam15[u], wp15[u][i + m])
                for u in T2:
                    s2 ^= gf16_mul(lam15[u], wp15[u][i + m])
                H[i][m] = s1
                H[i][4 + m] = s2
            for m in range(3):
                sp = 0
                for u in Tp:
                    sp ^= gf16_mul(lam15[u], wp15[u][i + m])
                H[i][8 + m] = sp
        actual = gf16_det(H) != 0
        if pred != actual:
            fail(f"crit_443_15_fixed mismatch on {c}: pred={pred}, actual={actual}")
        if pred:
            wins_paff.append(c)
            pk = find_zero_slack_packing(c)
            if pk is None:
                fail(f"Zero-slack packing not found for winning P_aff-orbit {c}")
            # Verify packing atom counts match c identically
            chk = [0] * 8
            for blk in pk:
                for x in blk:
                    chk[x] += 1
            if tuple(chk) != c:
                fail(f"Packing count mismatch on {c}")
            packings[c] = pk
    if len(wins_paff) != 234:
        fail(f"Expected 234 winning P_aff-orbits, got {len(wins_paff)}")

    # Exact eps^{-18} Hermite-Lagrange Laurent formula check on 12 winning orbits
    hl_indices = [i * 19 for i in range(12)]
    rp_hl = 8
    for idx in hl_indices:
        c = wins_paff[idx]
        B1, B2, B3, B4 = packings[c]
        bits = list(B1) + list(B2) + list(B3) + list(B4)
        z_u = sample_range_int(rng, 1, 65536, 6)
        zs, wu3 = z_u[:3], z_u[3:]
        ys = [sample_range_int(rng, 1, 65536, 4) for _ in range(3)]
        w = []
        for k in range(3):
            for j in range(4):
                w.append(l_add(l_const(zs[k], 0), l_const(ys[k][j], 1)))
        for j in range(3):
            w.append(l_const(wu3[j], 0))
        lam = []
        for u in range(15):
            pr = l_const(1, 0)
            for v in range(15):
                if v != u:
                    pr = l_mul(pr, l_add(w[u], w[v]), rp_hl)
            lam.append(l_inv(pr, rp_hl))
        wp = [[l_const(1, 0)] for _ in range(15)]
        for u in range(15):
            for _ in range(13):
                wp[u].append(l_mul(wp[u][-1], w[u], rp_hl))
        T1 = [u for u in range(15) if bits[u] & 1]
        T2 = [u for u in range(15) if bits[u] & 2]
        Tp = [u for u in range(15) if bits[u] & 4]
        H = [[None] * 11 for _ in range(11)]
        for i in range(11):
            for m in range(4):
                s1 = None
                s2 = None
                for u in T1:
                    s1 = l_add(s1, l_mul(lam[u], wp[u][i + m], rp_hl))
                for u in T2:
                    s2 = l_add(s2, l_mul(lam[u], wp[u][i + m], rp_hl))
                H[i][m] = s1
                H[i][4 + m] = s2
            for m in range(3):
                sp = None
                for u in Tp:
                    sp = l_add(sp, l_mul(lam[u], wp[u][i + m], rp_hl))
                H[i][8 + m] = sp
        dH = l_det(H, rp_hl)
        Vz = _vand_gf16(zs)
        Vu3 = _vand_gf16(wu3)
        pred = gf16_inv(gf16_mul(gf16_pow(Vz, 6), Vu3))
        for k in range(3):
            Dk = 1
            for l_i in range(3):
                if l_i != k:
                    Dk = gf16_mul(Dk, zs[k] ^ zs[l_i])
            Ek = 1
            for wu in wu3:
                Ek = gf16_mul(Ek, zs[k] ^ wu)
            qk = gf16_inv(gf16_mul(Dk, Ek))
            pred = gf16_mul(pred, gf16_mul(gf16_pow(qk, 3), gf16_inv(_vand_gf16(ys[k]))))
        if dH is None or dH[0] != -18 or dH[1][0] != pred:
            fail(f"Engine A HL eps^-18 mismatch on {c}: {dH} vs {pred}")

    print(
        f"  1.2 PASS: 56 F_2^3 bases + 4 F_2^2 triples exact, 315/315 P_aff-orbits (234 WIN / 81 FAIL, 0 mismatches), "
        f"234/234 zero-slack packings, 12/12 exact eps^-18 HL checks ({fmt_elapsed_ns(time.monotonic_ns() - t0)})!",
        flush=True,
    )


# =============================================================================
# Section 2: Engine B — 50x50 Zero-Peel 2-Coalesce (N = 19 -> 16) & H_{10}^{(5,5)}
# =============================================================================
def is_H10_55_win_16(a, b, c, d):
    if a > b:
        a, b = b, a
    if c > d:
        c, d = d, c
    if a > c:
        a, c = c, a
    if b > d:
        b, d = d, b
    if b > c:
        b, c = c, b
    return d <= 6 and (a + b) >= 5


def build_M50_engineB_gf16(L, ws17):
    """50x50 zero-corner coalesced limit matrix M^{(B)}_{50, L} on P_{9,3} [40] + L1 [4] + L2 [4] + e1 [1] + e2 [1],
    for {r=16, a1=17, a2=18}, R = 0..15, V_rem = 0..16."""
    r, a1, a2 = 16, 17, 18
    lam17 = lagrange_weights_gf16(ws17)
    wp17 = [[1] for _ in range(17)]
    for u in range(17):
        for _ in range(15):
            wp17[u].append(gf16_mul(wp17[u][-1], ws17[u]))
    B40 = build_B3_gf16(17, 9, 3, L, ws17)
    M = [row + [0] * 10 for row in B40] + [[0] * 50 for _ in range(10)]
    for k, ak in enumerate((a1, a2)):
        Tk = [u for u in range(16) if L[u][ak] != L[u][r]]
        for u in Tk:
            d = ws17[u] ^ ws17[r]
            d2 = gf16_mul(d, d)
            d3 = gf16_mul(d2, d)
            b3 = gf16_mul(lam17[u], d3)
            b2 = gf16_mul(lam17[u], d2)
            for i1 in range(10):
                for j1 in range(4):
                    idx = i1 * 4 + j1
                    fu = gf16_mul(wp17[u][i1], wp17[r][j1])
                    for m in range(4):
                        val = gf16_mul(b3, gf16_mul(wp17[u][m], fu))
                        M[idx][40 + 4 * k + m] ^= val
                        M[40 + 4 * k + m][idx] ^= val
                    ve = gf16_mul(b2, gf16_mul(wp17[u][4], fu))
                    M[idx][48 + k] ^= ve
                    M[48 + k][idx] ^= ve
    return M


def check_engineB_lemma_2_1_and_2_2(L, ws16, wr0, al1, al2, ar, rp=6):
    r, a1, a2 = 16, 17, 18
    ws17 = ws16 + [wr0]
    lam17 = lagrange_weights_gf16(ws17)
    dMB = gf16_det(build_M50_engineB_gf16(L, ws17))
    if dMB == 0:
        fail("Engine B test matrix M^{(B)}_{50,L} is unexpectedly singular")

    # Lemma 2.1: Strict precision-tracked Laurent check of 2-Coalesce
    we = [l_const(ws17[u], 0) for u in range(17)] + [
        l_add(l_const(ws17[r], 0), l_const(al1, 1)),
        l_add(l_const(ws17[r], 0), l_const(al2, 1)),
    ]
    lame = []
    for u in range(19):
        prod = l_const(1, 0)
        for v in range(19):
            if v != u:
                prod = l_mul(prod, l_add(we[u], we[v]), rp)
        lame.append(l_inv(prod, rp))
    wpe = [[l_const(1, 0)] for _ in range(19)]
    for u in range(19):
        for _ in range(11):
            wpe[u].append(l_mul(wpe[u][-1], we[u], rp))
    Qe = [l_mul(l_add(we[u], we[a1]), l_add(we[u], we[a2]), rp) for u in range(19)]
    Fe = []
    for i in range(10):
        for j in range(4):
            mat = [[None] * 19 for _ in range(19)]
            for u in range(19):
                if Qe[u] is None:
                    continue
                xu = l_mul(Qe[u], wpe[u][i], rp)
                for v in range(19):
                    mat[u][v] = l_mul(xu, wpe[v][j], rp)
            Fe.append(mat)
    for ak_other in (a2, a1):
        for m in range(4):
            mat = [[None] * 19 for _ in range(19)]
            for u in range(19):
                xu = l_mul(l_const(1, 1), l_add(we[u], we[ak_other]), rp)
                if xu is None:
                    continue
                for v in range(19):
                    mat[u][v] = l_mul(xu, wpe[v][m], rp)
            Fe.append(mat)
    Ne = [[None] * 50 for _ in range(50)]
    for u in range(19):
        for v in range(19):
            if not L[u][v]:
                continue
            d = l_add(we[u], we[v])
            d2 = l_mul(d, d, rp)
            d3 = l_mul(d2, d, rp)
            ll = l_mul(lame[u], lame[v], rp)
            b3 = l_mul(ll, d3, rp)
            b2 = l_mul(ll, d2, rp)
            for a in range(48):
                fa = Fe[a][u][v]
                if fa is None:
                    continue
                ba = l_mul(b3, fa, rp)
                for b in range(a + 1, 48):
                    fb = Fe[b][v][u]
                    if fb is not None:
                        Ne[a][b] = l_add(Ne[a][b], l_mul(ba, fb, rp))
            for idx_e, ak_other in ((48, a2), (49, a1)):
                hv = l_mul(l_const(1, 1), l_add(we[v], we[ak_other]), rp)
                if hv is not None:
                    fe = l_mul(b2, l_mul(hv, wpe[u][4], rp), rp)
                    for a in range(48):
                        fa = Fe[a][u][v]
                        if fa is not None:
                            Ne[a][idx_e] = l_add(Ne[a][idx_e], l_mul(fe, fa, rp))
    for i in range(50):
        for j in range(i + 1, 50):
            if Ne[i][j] is not None:
                Ne[j][i] = Ne[i][j]
    N0 = [[0] * 50 for _ in range(50)]
    for i in range(50):
        for j in range(50):
            x = Ne[i][j]
            if x is None:
                continue
            if x[0] == "ZERO_O":
                if x[1] <= 0:
                    fail(f"Engine B Lemma 2.1 ambiguous truncated zero {x} at ({i},{j})")
            else:
                va, ca, ea = x
                if va < 0:
                    fail(f"Engine B Lemma 2.1 negative valuation {va} at ({i},{j})")
                if ea is not None and ea <= 0:
                    fail(f"Engine B Lemma 2.1 insufficient precision {x} at ({i},{j})")
                if va == 0:
                    N0[i][j] = ca[0]
    dN0 = gf16_det(N0)
    pred1 = gf16_mul(gf16_pow(lam17[r], 20), gf16_inv(gf16_mul(gf16_pow(al1, 10), gf16_pow(al2, 10))))
    pred1 = gf16_mul(pred1, dMB)
    if dN0 == 0 or dN0 != pred1:
        fail(f"Engine B Lemma 2.1 mismatch: got {dN0}, expected {pred1}")
    dNe_full = l_det(Ne, rel_prec=4)
    if dNe_full is None or dNe_full[0] != 0 or dNe_full[1][0] != pred1:
        fail(f"Engine B Lemma 2.1 full Laurent l_det mismatch: {dNe_full} vs {pred1}")

    # Lemma 2.2: Strict precision-tracked Laurent check of zero-peel (w_r = ar s^{-2})
    ws = [l_const(ws16[u], 0) for u in range(16)] + [l_const(ar, -2)]
    lams = []
    for u in range(17):
        prod = l_const(1, 0)
        for v in range(17):
            if v != u:
                prod = l_mul(prod, l_add(ws[u], ws[v]), rp)
        lams.append(l_inv(prod, rp))
    wps = [[l_const(1, 0)] for _ in range(17)]
    for u in range(17):
        for _ in range(14):
            wps[u].append(l_mul(wps[u][-1], ws[u], rp))
    Fs = []
    for i in range(10):
        for j in range(3):
            mat = [[None] * 17 for _ in range(17)]
            for u in range(17):
                for v in range(17):
                    yv = l_mul(l_add(ws[v], ws[r]), wps[v][j], rp)
                    if yv is not None:
                        mat[u][v] = l_mul(wps[u][i], yv, rp)
            Fs.append(mat)
    for i in range(10):
        mat = [[None] * 17 for _ in range(17)]
        for u in range(17):
            for v in range(17):
                mat[u][v] = l_mul(wps[u][i], wps[v][3], rp)
        Fs.append(mat)
    scalesB = [0] * 30 + [-1] * 10 + [11] * 8 + [9] * 2
    Ms = [[None] * 50 for _ in range(50)]
    for u in range(17):
        for v in range(17):
            if not L[u][v]:
                continue
            d = l_add(ws[u], ws[v])
            b3 = l_mul(l_mul(lams[u], lams[v], rp), l_mul(d, l_mul(d, d, rp), rp), rp)
            for a in range(40):
                fa = Fs[a][u][v]
                if fa is None:
                    continue
                ba = l_mul(b3, fa, rp)
                for b in range(a + 1, 40):
                    fb = Fs[b][v][u]
                    if fb is not None:
                        Ms[a][b] = l_add(Ms[a][b], l_mul(ba, fb, rp))
    for a in range(40):
        for b in range(a + 1, 40):
            Ms[b][a] = Ms[a][b]
    for k, ak in enumerate((a1, a2)):
        Tk = [u for u in range(16) if L[u][ak] != L[u][r]]
        for u in Tk:
            d = l_add(ws[u], ws[r])
            d2 = l_mul(d, d, rp)
            d3 = l_mul(d2, d, rp)
            b3 = l_mul(lams[u], d3, rp)
            b2 = l_mul(lams[u], d2, rp)
            for a in range(40):
                fa = Fs[a][u][r]
                if fa is None:
                    continue
                for m in range(4):
                    val = l_mul(b3, l_mul(wps[u][m], fa, rp), rp)
                    Ms[a][40 + 4 * k + m] = l_add(Ms[a][40 + 4 * k + m], val)
                    Ms[40 + 4 * k + m][a] = Ms[a][40 + 4 * k + m]
                ve = l_mul(b2, l_mul(wps[u][4], fa, rp), rp)
                Ms[a][48 + k] = l_add(Ms[a][48 + k], ve)
                Ms[48 + k][a] = Ms[a][48 + k]
    M0s = [[0] * 50 for _ in range(50)]
    for i in range(50):
        for j in range(50):
            x = Ms[i][j]
            if x is None:
                continue
            sc = scalesB[i] + scalesB[j]
            if x[0] == "ZERO_O":
                if x[1] + sc <= 0:
                    fail(f"Engine B Lemma 2.2 ambiguous truncated zero {x} at ({i},{j})")
            else:
                va, ca, ea = x
                if va + sc < 0:
                    fail(f"Engine B Lemma 2.2 negative scaled valuation {va + sc} at ({i},{j})")
                if ea is not None and ea + sc <= 0:
                    fail(f"Engine B Lemma 2.2 insufficient precision {x} at ({i},{j})")
                if va + sc == 0:
                    M0s[i][j] = ca[0]
    dM0s = gf16_det(M0s)
    dB30 = gf16_det(build_B3_gf16(16, 9, 2, L, ws16))
    lam16 = lagrange_weights_gf16(ws16)
    wp16 = [[1] for _ in range(16)]
    for u in range(16):
        for _ in range(14):
            wp16[u].append(gf16_mul(wp16[u][-1], ws16[u]))
    T1 = [u for u in range(16) if L[u][a1] != L[u][r]]
    T2 = [u for u in range(16) if L[u][a2] != L[u][r]]
    H10 = [[0] * 10 for _ in range(10)]
    for i in range(10):
        for m in range(5):
            s1 = 0
            s2 = 0
            for u in T1:
                s1 ^= gf16_mul(lam16[u], wp16[u][i + m])
            for u in T2:
                s2 ^= gf16_mul(lam16[u], wp16[u][i + m])
            H10[i][m] = s1
            H10[i][5 + m] = s2
    dH10 = gf16_det(H10)
    pred2 = gf16_mul(gf16_mul(dB30, gf16_mul(dH10, dH10)), gf16_pow(ar, 96))
    if dM0s == 0 or dM0s != pred2:
        fail(f"Engine B Lemma 2.2 mismatch: got {dM0s}, expected {pred2}")
    Ms_sc = [[l_mul(Ms[i][j], l_const(1, scalesB[i] + scalesB[j]), rp) if Ms[i][j] is not None else None for j in range(50)] for i in range(50)]
    dMs_full = l_det(Ms_sc, rel_prec=4)
    if dMs_full is None or dMs_full[0] != 0 or dMs_full[1][0] != pred2:
        fail(f"Engine B Lemma 2.2 full Laurent l_det mismatch: {dMs_full} vs {pred2}")
    return dN0, dM0s


def run_section_2():
    print("\n=== Section 2: Engine B (50x50 Zero-Peel 2-Coalesce & H_{10}^{(5,5)} Criterion) ===")
    t0 = time.monotonic_ns()
    rng = random.Random(1912420)
    # 2.1 Two independent random 19-tournaments verifying Lemmas 2.1 & 2.2
    for tr in range(2):
        L = [[0] * 19 for _ in range(19)]
        for u in range(19):
            for v in range(u + 1, 19):
                b = rng.randrange(2)
                L[u][v] = b
                L[v][u] = 1 - b
        # Ensure (T1, T2) on R=0..15 has winning 4-part partition (4,4,4,4) or (3,4,4,5)
        counts = (4, 4, 4, 4) if tr == 0 else (3, 4, 4, 5)
        codes = []
        for idx_c, sz in enumerate(counts):
            codes.extend([idx_c] * sz)
        for u in range(16):
            L[u][16] = 1
            L[16][u] = 0
            b1 = codes[u] & 1
            b2 = (codes[u] >> 1) & 1
            L[u][17] = 1 ^ b1
            L[17][u] = b1
            L[u][18] = 1 ^ b2
            L[18][u] = b2
        pts = sample_range_int(rng, 1, 65536, 20)
        ws16 = pts[:16]
        wr0, al1, al2, ar = pts[16], pts[17], pts[18], pts[19]
        d1, d2 = check_engineB_lemma_2_1_and_2_2(L, ws16, wr0, al1, al2, ar, rp=6)
        print(f"  2.1 trial {tr + 1}/2 PASS: Lemma 2.1 det={d1}, Lemma 2.2 det={d2} (EXACT match!)", flush=True)

    # 2.2 Exhaustive check of all 64 4-part partitions of 16 + S_4-invariance + 10/10 HL eps^{-15} checks
    parts16 = []
    for a in range(17):
        for b in range(a, 17 - a):
            for c in range(b, 17 - a - b):
                d = 16 - a - b - c
                if d >= c:
                    parts16.append((a, b, c, d))
    if len(parts16) != 64:
        fail(f"Expected 64 4-part partitions of 16, got {len(parts16)}")

    ws16 = sample_range_int(rng, 1, 65536, 16)
    lam16 = lagrange_weights_gf16(ws16)
    wp16 = [[1] for _ in range(16)]
    for u in range(16):
        for _ in range(14):
            wp16[u].append(gf16_mul(wp16[u][-1], ws16[u]))

    wins16 = []
    for p in parts16:
        pred = is_H10_55_win_16(*p)
        # Check S_4 invariance across all 3 bipartition pairings of the 4 atoms
        for pair_map in (((1, 3), (2, 3)), ((1, 2), (2, 3)), ((1, 2), (1, 3))):
            bits = []
            for idx_c, sz in enumerate(p):
                bits.extend([idx_c] * sz)
            T1 = [u for u in range(16) if bits[u] in pair_map[0]]
            T2 = [u for u in range(16) if bits[u] in pair_map[1]]
            H = [[0] * 10 for _ in range(10)]
            for i in range(10):
                for m in range(5):
                    s1 = 0
                    s2 = 0
                    for u in T1:
                        s1 ^= gf16_mul(lam16[u], wp16[u][i + m])
                    for u in T2:
                        s2 ^= gf16_mul(lam16[u], wp16[u][i + m])
                    H[i][m] = s1
                    H[i][5 + m] = s2
            if (gf16_det(H) != 0) != pred:
                fail(f"H_10^(5,5) mismatch on partition {p}, pairing {pair_map}")
        if pred:
            wins16.append(p)
    if len(wins16) != 10:
        fail(f"Expected 10 winning 4-part partitions of 16, got {len(wins16)}")

    # Exact eps^{-15} 5-rainbow-triple Hermite-Lagrange check on ALL 10/10 winning partitions
    rp_hl = 6
    for p in wins16:
        rem = list(p)
        rem[3] -= 1
        if max(rem) > 5:
            fail(f"Residual atom > 5 after deleting 1 from A_3 on {p}")
        triples = []
        for _ in range(5):
            order = sorted(range(4), key=lambda i: -rem[i])
            t = (order[0], order[1], order[2])
            for x in t:
                if rem[x] <= 0:
                    fail(f"Greedy rainbow triple failed on {p}")
                rem[x] -= 1
            triples.append(t)
        if sum(rem) != 0:
            fail(f"Nonzero remainder after 5 rainbow triples on {p}")
        bits = []
        for t in triples:
            bits.extend(t)
        bits.append(3)
        # Verify exact atom counts match p
        chk = [bits.count(i) for i in range(4)]
        if tuple(chk) != p:
            fail(f"Atom count mismatch in 5-triple packing for {p}")
        zs_all = sample_range_int(rng, 1, 65536, 6)
        zs, wstar = zs_all[:5], zs_all[5]
        ys = [sample_range_int(rng, 1, 65536, 3) for _ in range(5)]
        w = []
        for k in range(5):
            for j in range(3):
                w.append(l_add(l_const(zs[k], 0), l_const(ys[k][j], 1)))
        w.append(l_const(wstar, 0))
        lam = []
        for u in range(16):
            pr = l_const(1, 0)
            for v in range(16):
                if v != u:
                    pr = l_mul(pr, l_add(w[u], w[v]), rp_hl)
            lam.append(l_inv(pr, rp_hl))
        wp = [[l_const(1, 0)] for _ in range(16)]
        for u in range(16):
            for _ in range(14):
                wp[u].append(l_mul(wp[u][-1], w[u], rp_hl))
        T1 = [u for u in range(16) if bits[u] & 1]
        T2 = [u for u in range(16) if bits[u] & 2]
        H = [[None] * 10 for _ in range(10)]
        for i in range(10):
            for m in range(5):
                s1 = None
                s2 = None
                for u in T1:
                    s1 = l_add(s1, l_mul(lam[u], wp[u][i + m], rp_hl))
                for u in T2:
                    s2 = l_add(s2, l_mul(lam[u], wp[u][i + m], rp_hl))
                H[i][m] = s1
                H[i][5 + m] = s2
        dH = l_det(H, rp_hl)
        Vz = _vand_gf16(zs)
        pred = gf16_inv(gf16_mul(Vz, Vz))
        for k in range(5):
            Dk = 1
            for l_i in range(5):
                if l_i != k:
                    Dk = gf16_mul(Dk, zs[k] ^ zs[l_i])
            qk = gf16_inv(gf16_mul(Dk, zs[k] ^ wstar))
            pred = gf16_mul(pred, gf16_mul(gf16_mul(qk, qk), gf16_inv(_vand_gf16(ys[k]))))
        if dH is None or dH[0] != -15 or dH[1][0] != pred:
            fail(f"Engine B HL eps^-15 mismatch on {p}: {dH} vs {pred}")

    print(
        f"  2.2 PASS: 64/64 4-part partitions of 16 (10 WIN / 54 FAIL, S_4-invariant, 0 mismatches), "
        f"10/10 exact eps^-15 5-rainbow-triple HL checks ({fmt_elapsed_ns(time.monotonic_ns() - t0)})!",
        flush=True,
    )


# =============================================================================
# Section 3: Exhaustive Zero-SAT Classification & Direct 48x48 GF(32) Certification
# =============================================================================
def is_dual_free_19(rows19):
    for a in range(19):
        ma = rows19[a]
        for b in range(a + 1, 19):
            dab = ma ^ rows19[b]
            for c in range(b + 1, 19):
                dac = ma ^ rows19[c]
                m = ALL19 ^ ((1 << a) | (1 << b) | (1 << c))
                if is_H10_55_win_16(
                    (m & ~dab & ~dac).bit_count(),
                    (m & ~dab & dac).bit_count(),
                    (m & dab & ~dac).bit_count(),
                    (m & dab & dac).bit_count(),
                ):
                    return False
    for a in range(19):
        ma = rows19[a]
        for b in range(a + 1, 19):
            x0_ab = ma ^ rows19[b]
            for c in range(b + 1, 19):
                x1_ac = ma ^ rows19[c]
                x01 = x0_ab ^ x1_ac
                for d in range(c + 1, 19):
                    mR = ALL19 ^ ((1 << a) | (1 << b) | (1 << c) | (1 << d))
                    x0 = x0_ab & mR
                    w1 = x0.bit_count()
                    if w1 < 3 or w1 > 12:
                        continue
                    x1 = x1_ac & mR
                    w2 = x1.bit_count()
                    if w2 < 3 or w2 > 12:
                        continue
                    c3 = x01 & mR
                    w3 = c3.bit_count()
                    if w3 < 3 or w3 > 12:
                        continue
                    x2 = (ma ^ rows19[d]) & mR
                    w4 = x2.bit_count()
                    if w4 < 3 or w4 > 12:
                        continue
                    w5 = (x0 ^ x2).bit_count()
                    if w5 < 3 or w5 > 12:
                        continue
                    w6 = (x1 ^ x2).bit_count()
                    if w6 < 3 or w6 > 12:
                        continue
                    w7 = (c3 ^ x2).bit_count()
                    if w7 < 3 or w7 > 12:
                        continue
                    nx0 = mR ^ x0
                    nx1 = mR ^ x1
                    nx2 = mR ^ x2
                    a00 = nx0 & nx1
                    a01 = x0 & nx1
                    a10 = nx0 & x1
                    a11 = x0 & x1
                    if crit_443_15(
                        (a00 & nx2).bit_count(), (a01 & nx2).bit_count(),
                        (a10 & nx2).bit_count(), (a11 & nx2).bit_count(),
                        (a00 & x2).bit_count(), (a01 & x2).bit_count(),
                        (a10 & x2).bit_count(), (a11 & x2).bit_count(),
                    ):
                        return False
    return True


def _build_gf32_point_sets_19():
    rng = random.Random(1912432)
    out = []
    for _ in range(12):
        ws = sample_range_int(rng, 0, 32, 19)
        lam = []
        for i in range(19):
            p = 1
            wi = ws[i]
            for j in range(19):
                if i != j:
                    p = MUL32[p][wi ^ ws[j]]
            lam.append(gf32_inv(p))
        wp = [[1] for _ in range(19)]
        for u in range(19):
            for _ in range(15):
                wp[u].append(MUL32[wp[u][-1]][ws[u]])
        wt3 = [[0] * 19 for _ in range(19)]
        for u in range(19):
            for v in range(19):
                if u != v:
                    d = ws[u] ^ ws[v]
                    d3 = MUL32[MUL32[d][d]][d]
                    wt3[u][v] = MUL32[MUL32[lam[u]][lam[v]]][d3]
        out.append((ws, lam, wp, wt3))
    return tuple(out)


GF32_PT_SETS_19 = _build_gf32_point_sets_19()
PAIRS_48 = tuple((i, j) for i in range(12) for j in range(4))


def certify_leaf_48_gf32_strict(rows19):
    """Validate rows19 as a 19-tournament and directly certify det(B^{(3)}_{19,L}|_{P_{11,3}}) != 0
    over GF(32) via explicit 48x48 Gauss-Jordan inversion and full 2,304-entry B * B^{-1} = I_{48} check."""
    require_tournament_rows(rows19, 19)
    for pidx, (_ws, _lam, wp, wt3) in enumerate(GF32_PT_SETS_19):
        S = [[0] * 15 for _ in range(15)]
        for u in range(19):
            ru = rows19[u]
            wpu = wp[u]
            wt3u = wt3[u]
            for v in range(19):
                if (ru >> v) & 1:
                    wt = wt3u[v]
                    wpv = wp[v]
                    for p in range(15):
                        c = MUL32[wt][wpu[p]]
                        Sp = S[p]
                        for q in range(15):
                            Sp[q] ^= MUL32[c][wpv[q]]
        M = [[S[i1 + j2][j1 + i2] for (i2, j2) in PAIRS_48] for (i1, j1) in PAIRS_48]
        A = [row[:] for row in M]
        Inv = [[1 if r == c else 0 for c in range(48)] for r in range(48)]
        ok = True
        for col in range(48):
            piv = -1
            for r in range(col, 48):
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
                for c in range(col, 48):
                    ac[c] = MUL32[ac[c]][inv_pv]
                for c in range(48):
                    ic[c] = MUL32[ic[c]][inv_pv]
            for r in range(48):
                if r != col and A[r][col] != 0:
                    fac = A[r][col]
                    ar = A[r]
                    ir = Inv[r]
                    for c in range(col, 48):
                        if ac[c] != 0:
                            ar[c] ^= MUL32[fac][ac[c]]
                    for c in range(48):
                        if ic[c] != 0:
                            ir[c] ^= MUL32[fac][ic[c]]
        if ok:
            for r in range(48):
                Mr = M[r]
                for c in range(48):
                    s = 0
                    for k in range(48):
                        s ^= MUL32[Mr[k]][Inv[k][c]]
                    if s != (1 if r == c else 0):
                        fail(f"48x48 GF(32) inverse verification failed at ({r}, {c})")
            return pidx
    fail("Leaf failed 48x48 GF(32) certification across all 12 point sets!")


def qmat_survives_H10_55(c15, qmat):
    for q_out in range(4):
        rp, o1, o2 = [q for q in range(4) if q != q_out]
        lr = qmat[rp][q_out]
        pat = (lr ^ qmat[o1][q_out]) | ((lr ^ qmat[o2][q_out]) << 1)
        cnt = [0, 0, 0, 0]
        for i in range(8):
            Lqi = (1, 1 ^ (i & 1), 1 ^ ((i >> 1) & 1), 1 ^ ((i >> 2) & 1))
            lri = Lqi[rp]
            code = (lri ^ Lqi[o1]) | ((lri ^ Lqi[o2]) << 1)
            cnt[code] += c15[i]
        cnt[pat] += 1
        if is_H10_55_win_16(cnt[0], cnt[1], cnt[2], cnt[3]):
            return False
    return True


def build_case2_orbits_n19_124():
    """Enumerate all 467 h10_15_edmonds G_{192}-orbits of 15, extract the 189 orbits failing
    crit_443_15, split into 118 dead-at-Q under Engine B (rank -1) + 71 live orbits (ranks 0..70)."""
    win_15 = set()

    def gen_c8(idx, rem, cur):
        if idx == 7:
            if rem <= 5:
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
        fail(f"Expected 467 h10_15 winning G_192-orbits of 15, got {len(win_15)}")

    # Verify G_192-invariance of crit_443_15 across all 467 orbits
    for orb in win_15:
        v0 = crit_443_15(*orb)
        for g in G192:
            if crit_443_15(*(orb[g[x]] for x in range(8))) != v0:
                fail(f"crit_443_15 not G_192-invariant on {orb}")

    surv_raw = [c for c in win_15 if not crit_443_15(*c)]
    if len(surv_raw) != 189:
        fail(f"Expected 189 Case-2 orbits failing crit_443_15, got {len(surv_raw)}")
    for c in surv_raw:
        if max(c) != 5:
            fail(f"Expected max(c)==5 on all 189 Case-2 orbits, got {c}")

    dead_q_orbs = []
    live_q_orbs = []
    for c in surv_raw:
        qrs = [x for x in q_canon_set(c) if qmat_survives_H10_55(c, x[1])]
        if qrs:
            live_q_orbs.append(c)
        else:
            dead_q_orbs.append(c)
    if len(dead_q_orbs) != 118 or len(live_q_orbs) != 71:
        fail(f"Expected 118 dead-at-Q + 71 live orbits, got {len(dead_q_orbs)} + {len(live_q_orbs)}")

    live_q_orbs.sort(key=lambda c: (-sum(1 for v in c if v > 0), max(c), sum(v * v for v in c), c))
    rank_map = {}
    for can in dead_q_orbs:
        for g in G192:
            rank_map[tuple(can[g[x]] for x in range(8))] = -1
    for idx, can in enumerate(live_q_orbs):
        for g in G192:
            rank_map[tuple(can[g[x]] for x in range(8))] = idx
    if len(rank_map) != 27384:
        fail(f"Expected 27,384 rank_map tuples, got {len(rank_map)}")
    return live_q_orbs, rank_map


def run_section_3_0():
    print("\n=== Section 3.0: Case-2 Orbits, Q-Stabilizer & Dual-Engine Swap Cross-Checks, Non-Vacuity ===")
    t0 = time.monotonic_ns()
    orbits19, rank_map19 = build_case2_orbits_n19_124()
    rng = random.Random(1912430)

    # 1. 1,000 random cross-checks of crit_443_15 against 4 explicit direction maps to crit_443_15_fixed
    DIR_MAPS = (
        (0, 1, 2, 3, 4, 5, 6, 7),
        (0, 4, 2, 6, 1, 5, 3, 7),
        (0, 1, 4, 5, 2, 3, 6, 7),
        (0, 1, 2, 3, 7, 6, 5, 4),
    )
    for _ in range(1000):
        k = (4, 5, 6, 7, 8)[rng.randrange(5)]
        atoms = sample_range_int(rng, 0, 8, k)
        cnt = [0] * 8
        for _ in range(15):
            cnt[atoms[rng.randrange(k)]] += 1
        ref_win = False
        for dm in DIR_MAPS:
            if crit_443_15_fixed(*(cnt[dm[x]] for x in range(8))):
                ref_win = True
                break
        if crit_443_15(*cnt) != ref_win:
            fail(f"crit_443_15 mismatch against 4-direction reference on {cnt}")

    # 2. 500 adversarial q_canon_set normalization tests on random 19-tournaments
    pairs6 = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))
    qcanon_cache = {}
    FULL15 = (1 << 15) - 1
    for _ in range(500):
        rows = [0] * 19
        for i in range(19):
            for j in range(i + 1, 19):
                if rng.randrange(2):
                    rows[i] |= 1 << j
                else:
                    rows[j] |= 1 << i
        r0 = rows[15]
        d1 = r0 ^ rows[16]
        d2 = r0 ^ rows[17]
        d3 = r0 ^ rows[18]
        raw_c = [0] * 8
        for u in range(15):
            code = ((d1 >> u) & 1) | (((d2 >> u) & 1) << 1) | (((d3 >> u) & 1) << 2)
            raw_c[code] += 1
        c15 = canon_192_max(raw_c)
        if c15 not in qcanon_cache:
            qcanon_cache[c15] = {rep for rep, _ in q_canon_set(c15)}
        valid_qbits = qcanon_cache[c15]
        found_norm = False
        for rev in (0, 1):
            r_rev = [(ALL19 ^ (1 << u) ^ rows[u]) for u in range(19)] if rev else rows[:]
            for perm in itertools.permutations(range(4)):
                for swQ in range(8):
                    q_new = [15 + perm[i] for i in range(4)]
                    s_bits = (0, swQ & 1, (swQ >> 1) & 1, (swQ >> 2) & 1)
                    nc = [0] * 8
                    for u in range(15):
                        b0 = ((r_rev[q_new[0]] >> u) & 1) ^ s_bits[0]
                        b1 = ((r_rev[q_new[1]] >> u) & 1) ^ s_bits[1]
                        b2 = ((r_rev[q_new[2]] >> u) & 1) ^ s_bits[2]
                        b3 = ((r_rev[q_new[3]] >> u) & 1) ^ s_bits[3]
                        code = (b0 ^ b1) | ((b0 ^ b2) << 1) | ((b0 ^ b3) << 2)
                        nc[code] += 1
                    if tuple(nc) != c15:
                        continue
                    qb = 0
                    for bi, (i, j) in enumerate(pairs6):
                        val = ((r_rev[q_new[i]] >> q_new[j]) & 1) ^ s_bits[i] ^ s_bits[j]
                        if val:
                            qb |= 1 << bi
                    if qb in valid_qbits:
                        p19 = list(range(15)) + q_new
                        t19 = [0] * 19
                        for i in range(19):
                            m = 0
                            ri = r_rev[p19[i]]
                            for j in range(19):
                                if (ri >> p19[j]) & 1:
                                    m |= 1 << j
                            t19[i] = m
                        sw19 = swQ << 16
                        for u in range(15):
                            if not ((t19[15] >> u) & 1):
                                sw19 |= 1 << u
                        t19 = switch_rows_n(t19, sw19, 19)
                        require_tournament_rows(t19, 19)
                        if (t19[15] & FULL15) != FULL15:
                            fail("q_canon_set normalizer failed to achieve 15 -> U")
                        found_norm = True
                        break
                if found_norm:
                    break
            if found_norm:
                break
        if not found_norm:
            fail("Adversarial q_canon_set normalization failed on random 19-tournament")

    # 3. 500 brute-force cross-checks of 0-swap (qmat_survives_H10_55), 1-swap, 2-swap, and 3-swap dual-engine logic
    for _ in range(500):
        rows = [0] * 19
        for i in range(19):
            for j in range(i + 1, 19):
                if rng.randrange(2):
                    rows[i] |= 1 << j
                else:
                    rows[j] |= 1 << i
        sw = 0
        for u in range(15):
            if not ((rows[15] >> u) & 1):
                sw |= 1 << u
        rows = switch_rows_n(rows, sw, 19)
        q_rows19 = rows[15:19]
        qmat = [[(q_rows19[i] >> (15 + j)) & 1 for j in range(4)] for i in range(4)]
        c15 = [0] * 8
        atom_of = [0] * 15
        for u in range(15):
            r0 = (q_rows19[0] >> u) & 1
            code = (r0 ^ ((q_rows19[1] >> u) & 1)) | ((r0 ^ ((q_rows19[2] >> u) & 1)) << 1) | ((r0 ^ ((q_rows19[3] >> u) & 1)) << 2)
            atom_of[u] = code
            c15[code] += 1
        # 0-swap check: qmat_survives_H10_55 vs brute force over all 4 3-subsets of Q
        bf_q_surv = True
        for q_out in range(4):
            rp, o1, o2 = [15 + q for q in range(4) if q != q_out]
            m16 = ALL19 ^ ((1 << rp) | (1 << o1) | (1 << o2))
            d1 = rows[rp] ^ rows[o1]
            d2 = rows[rp] ^ rows[o2]
            if is_H10_55_win_16(
                (m16 & ~d1 & ~d2).bit_count(), (m16 & ~d1 & d2).bit_count(),
                (m16 & d1 & ~d2).bit_count(), (m16 & d1 & d2).bit_count(),
            ):
                bf_q_surv = False
                break
        if qmat_survives_H10_55(c15, qmat) != bf_q_surv:
            fail("0-swap qmat_survives_H10_55 mismatch against brute force")

        # 1-swap check on random u in 0..14: BOTH 6 3-subsets {q1,q2,u} AND 4 4-subsets (Q\{q_out}) U {u}
        u, v, w = sample_range_int(rng, 0, 15, 3)
        ru, rv, rw = rows[u], rows[v], rows[w]
        a = atom_of[u]
        Lqu = (1, 1 ^ (a & 1), 1 ^ ((a >> 1) & 1), 1 ^ ((a >> 2) & 1))
        c14 = list(c15)
        c14[a] -= 1
        bs = [0] * 8
        for z in range(15):
            if z != u and ((ru >> z) & 1):
                bs[atom_of[z]] += 1
        for q1 in range(4):
            for q2 in range(q1 + 1, 4):
                others = [q for q in range(4) if q != q1 and q != q2]
                tc = [0, 0, 0, 0]
                for qo in others:
                    lq1 = qmat[q1][qo]
                    tc[(lq1 ^ qmat[q2][qo]) | ((lq1 ^ (1 ^ Lqu[qo])) << 1)] += 1
                for i in range(8):
                    Lqi = (1, 1 ^ (i & 1), 1 ^ ((i >> 1) & 1), 1 ^ ((i >> 2) & 1))
                    lq1i = Lqi[q1]
                    cb = lq1i ^ Lqi[q2]
                    tc[cb | ((lq1i ^ 0) << 1)] += c14[i] - bs[i]
                    tc[cb | ((lq1i ^ 1) << 1)] += bs[i]
                va, vb, vc = 15 + q1, 15 + q2, u
                bf_tc = [0, 0, 0, 0]
                for z in range(19):
                    if z in (va, vb, vc):
                        continue
                    lra = (rows[va] >> z) & 1
                    bf_tc[(lra ^ ((rows[vb] >> z) & 1)) | ((lra ^ ((rows[vc] >> z) & 1)) << 1)] += 1
                if tc != bf_tc:
                    fail(f"1-swap 3-subset count mismatch: {tc} vs {bf_tc}")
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
                nc[cb | ((lri ^ 0) << 2)] += c14[i] - bs[i]
                nc[cb | ((lri ^ 1) << 2)] += bs[i]
            vr, v1, v2 = 15 + rp, 15 + o1, 15 + o2
            bf_nc = [0] * 8
            for z in range(19):
                if z in (vr, v1, v2, u):
                    continue
                lrz = (rows[vr] >> z) & 1
                code = (lrz ^ ((rows[v1] >> z) & 1)) | ((lrz ^ ((rows[v2] >> z) & 1)) << 1) | ((lrz ^ ((rows[u] >> z) & 1)) << 2)
                bf_nc[code] += 1
            if nc != bf_nc:
                fail(f"1-swap 4-subset count mismatch: {nc} vs {bf_nc}")

        # 2-swap check: BOTH 4 3-subsets {q, u, v} AND 6 4-subsets {q1, q2, u, v}
        keep2 = ALL19 ^ ((1 << u) | (1 << v))
        duv = ru ^ rv
        k0 = keep2 & ~duv
        k1 = keep2 & duv
        for q in range(4):
            kq = ALL19 ^ (1 << (15 + q))
            duq = ru ^ q_rows19[q]
            fast_t = [
                (k0 & ~duq & kq).bit_count(), (k0 & duq & kq).bit_count(),
                (k1 & ~duq & kq).bit_count(), (k1 & duq & kq).bit_count(),
            ]
            bf_t = [0, 0, 0, 0]
            vq = 15 + q
            for z in range(19):
                if z in (u, v, vq):
                    continue
                lu = (rows[u] >> z) & 1
                bf_t[((lu ^ ((rows[v] >> z) & 1)) << 1) | (lu ^ ((rows[vq] >> z) & 1))] += 1
            if fast_t != bf_t:
                fail(f"2-swap 3-subset mismatch: {fast_t} vs {bf_t}")
        for q1 in range(4):
            for q2 in range(q1 + 1, 4):
                vq1, vq2 = 15 + q1, 15 + q2
                base = ALL19 ^ ((1 << vq1) | (1 << vq2))
                r0 = q_rows19[q1]
                d1 = r0 ^ q_rows19[q2]
                a0 = base & ~d1
                a1 = base & d1
                d2 = r0 ^ ru
                d3 = r0 ^ rv
                b00 = (a0 & ~d2) & keep2
                b10 = (a1 & ~d2) & keep2
                b01 = (a0 & d2) & keep2
                b11 = (a1 & d2) & keep2
                fast_q2 = [
                    (b00 & ~d3).bit_count(), (b10 & ~d3).bit_count(),
                    (b01 & ~d3).bit_count(), (b11 & ~d3).bit_count(),
                    (b00 & d3).bit_count(), (b10 & d3).bit_count(),
                    (b01 & d3).bit_count(), (b11 & d3).bit_count(),
                ]
                bf_q2 = [0] * 8
                for z in range(19):
                    if z in (vq1, vq2, u, v):
                        continue
                    l0 = (rows[vq1] >> z) & 1
                    code = (l0 ^ ((rows[vq2] >> z) & 1)) | ((l0 ^ ((rows[u] >> z) & 1)) << 1) | ((l0 ^ ((rows[v] >> z) & 1)) << 2)
                    bf_q2[code] += 1
                if fast_q2 != bf_q2:
                    fail(f"2-swap 4-subset mismatch: {fast_q2} vs {bf_q2}")

        # 3-swap check: BOTH {u, v, w} (3-subset) AND 4 4-subsets {q, u, v, w}
        d12 = rv ^ rw
        d1u = rv ^ ru
        keep3 = ALL19 ^ ((1 << u) | (1 << v) | (1 << w))
        b0 = keep3 & ~d12
        b1 = keep3 & d12
        b00 = b0 & ~d1u
        b01 = b1 & ~d1u
        b10 = b0 & d1u
        b11 = b1 & d1u
        bf_3t = [0, 0, 0, 0]
        for z in range(19):
            if z in (u, v, w):
                continue
            lv = (rows[v] >> z) & 1
            bf_3t[(lv ^ ((rows[w] >> z) & 1)) | ((lv ^ ((rows[u] >> z) & 1)) << 1)] += 1
        if [b00.bit_count(), b01.bit_count(), b10.bit_count(), b11.bit_count()] != bf_3t:
            fail("3-swap 3-subset mismatch")
        for q in range(4):
            vq = 15 + q
            d1q = rv ^ q_rows19[q]
            kq = ALL19 ^ (1 << vq)
            fast_q3 = [
                (b00 & ~d1q & kq).bit_count(), (b01 & ~d1q & kq).bit_count(),
                (b10 & ~d1q & kq).bit_count(), (b11 & ~d1q & kq).bit_count(),
                (b00 & d1q & kq).bit_count(), (b01 & d1q & kq).bit_count(),
                (b10 & d1q & kq).bit_count(), (b11 & d1q & kq).bit_count(),
            ]
            bf_q3 = [0] * 8
            for z in range(19):
                if z in (u, v, w, vq):
                    continue
                lv = (rows[v] >> z) & 1
                code = (lv ^ ((rows[w] >> z) & 1)) | ((lv ^ ((rows[u] >> z) & 1)) << 1) | ((lv ^ ((rows[vq] >> z) & 1)) << 2)
                bf_q3[code] += 1
            if fast_q3 != bf_q3:
                fail(f"3-swap 4-subset mismatch: {fast_q3} vs {bf_q3}")

    # 4. Non-vacuity witnesses (Case 1: T_7[C_3^6, T_1]; Case 2: T_5[S_4^4, C_3])
    C3 = [0b010, 0b100, 0b001]
    S4 = [0b0110, 0b1100, 0b1000, 0b0001]
    T1 = [0]
    w_c1 = make_blowup([C3, C3, C3, C3, C3, C3, T1])
    if not is_H10_free_19(w_c1):
        fail("Case-1 non-vacuity witness T_7[C_3^6, T_1] failed H10-free check")
    p_c1 = certify_leaf_48_gf32_strict(w_c1)
    w_c2 = make_blowup([S4, S4, S4, S4, C3])
    if is_H10_free_19(w_c2) or not is_dual_free_19(w_c2):
        fail("Case-2 non-vacuity witness T_5[S_4^4, C_3] failed Case-2 dual-free check")
    p_c2 = certify_leaf_48_gf32_strict(w_c2)
    print(
        f"  3.0 PASS: 467->189->(118 dead-at-Q + 71 live, 27,384 tuples), 1,000 crit_443_15, "
        f"500 q_canon_set, 500 0/1/2/3-swap checks, Case-1 T_7[C_3^6,T_1] (pt {p_c1}) & Case-2 T_5[S_4^4,C_3] (pt {p_c2}) CERTIFIED ({fmt_elapsed_ns(time.monotonic_ns() - t0)})!",
        flush=True,
    )
    return orbits19, rank_map19


def run_section_3_1(n_workers):
    print("\n=== Section 3.1: Case 1 (Zero-Deletion Reconstruction of All 166 H_{10}^{(15)}-Free 19-Tournaments -> 48x48 GF(32) Certified) ===")
    t0 = time.monotonic_ns()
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
    print(f"  3.1a PASS: 403/403 H_9^(14)-free 18-tournaments (153-arc witnesses) -> 61 classes ({fmt_elapsed_ns(time.monotonic_ns() - t0)})!", flush=True)

    t1 = time.monotonic_ns()
    _N19_CANON18[:] = canon18
    n19_lists = run_parallel_or_seq(_worker_n19_c1, list(range(61)), n_workers, chunksize=1)
    leaves19 = [r for lst in n19_lists for r in lst]
    if len(leaves19) != 166:
        fail(f"Expected 166 H_10^(15)-free 19-tournaments, got {len(leaves19)}")
    canon19 = []
    sigs19 = []
    w19 = 0
    hist_c1 = {}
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
        pidx = certify_leaf_48_gf32_strict(r19)
        hist_c1[pidx] = hist_c1.get(pidx, 0) + 1
    if w19 != 166 or len(canon19) != 9:
        fail(f"Expected 166/166 19-witnesses -> 9 classes, got {w19} -> {len(canon19)}")
    print(
        f"  3.1b PASS: 166/166 H_10^(15)-free 19-tournaments (171-arc witnesses -> 9 classes) "
        f"ALL DIRECTLY 48x48 GF(32)-CERTIFIED (pts={dict(sorted(hist_c1.items()))}, {fmt_elapsed_ns(time.monotonic_ns() - t1)})!",
        flush=True,
    )
    return len(leaves19), hist_c1


# =============================================================================
# Section 3.2: Case 2 — All 71 Live Ranked Dual-Engine Orbits -> Direct 48x48 GF(32)
# =============================================================================
def _worker_n19_124_c2(orb_idx):
    c15 = _N19_ORBITS[orb_idx]
    rank_map = _N19_RANKMAP
    q_reps = [x for x in q_canon_set(c15) if qmat_survives_H10_55(c15, x[1])]
    atom_of = []
    atoms = [[] for _ in range(8)]
    for a in range(8):
        for _ in range(c15[a]):
            u = len(atom_of)
            atom_of.append(a)
            atoms[a].append(u)

    u_atom_opts = []
    for u in range(15):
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
    u_to_Q_bits = [0] * 15
    for u in range(15):
        a = atom_of[u]
        Lqu = (1, 1 ^ (a & 1), 1 ^ ((a >> 1) & 1), 1 ^ ((a >> 2) & 1))
        ub = 0
        for q in range(4):
            if Lqu[q]:
                q_rows_U[q] |= 1 << u
            else:
                ub |= 1 << (15 + q)
        u_to_Q_bits[u] = ub

    all_bs_by_atom = {}
    for a in range(8):
        if c15[a] == 0:
            continue
        c14 = list(c15)
        c14[a] -= 1
        all_bs_by_atom[a] = list(itertools.product(*(range(c14[i] + 1) for i in range(8))))

    total_nodes = 0
    total_leaves = 0
    hist = {}

    for _qrep, qmat in q_reps:
        surv_b = {}
        dead = False
        for a in range(8):
            if c15[a] == 0:
                continue
            c14 = list(c15)
            c14[a] -= 1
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
            maps_t = []
            for q1 in range(4):
                for q2 in range(q1 + 1, 4):
                    others = [q for q in range(4) if q != q1 and q != q2]
                    qp_list = []
                    for qo in others:
                        lq1 = qmat[q1][qo]
                        qp_list.append((lq1 ^ qmat[q2][qo]) | ((lq1 ^ (1 ^ Lqu[qo])) << 1))
                    tm0 = [0] * 8
                    tm1 = [0] * 8
                    for i in range(8):
                        Lqi = (1, 1 ^ (i & 1), 1 ^ ((i >> 1) & 1), 1 ^ ((i >> 2) & 1))
                        lq1i = Lqi[q1]
                        cb = lq1i ^ Lqi[q2]
                        tm0[i] = cb | ((lq1i ^ 0) << 1)
                        tm1[i] = cb | ((lq1i ^ 1) << 1)
                    maps_t.append((qp_list, tm0, tm1))

            ok_bs = []
            for bs in all_bs_by_atom[a]:
                bad = False
                for qp_list, tm0, tm1 in maps_t:
                    tc = [0, 0, 0, 0]
                    tc[qp_list[0]] += 1
                    tc[qp_list[1]] += 1
                    for i in range(8):
                        ci = c14[i]
                        if ci == 0:
                            continue
                        bi = bs[i]
                        if ci - bi:
                            tc[tm0[i]] += ci - bi
                        if bi:
                            tc[tm1[i]] += bi
                    if is_H10_55_win_16(tc[0], tc[1], tc[2], tc[3]):
                        bad = True
                        break
                if bad:
                    continue
                for qp, m0, m1 in maps_q:
                    nc = [0] * 8
                    nc[qp] += 1
                    for i in range(8):
                        ci = c14[i]
                        if ci == 0:
                            continue
                        bi = bs[i]
                        if ci - bi:
                            nc[m0[i]] += ci - bi
                        if bi:
                            nc[m1[i]] += bi
                    if crit_443_15(*nc):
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
        for u in range(15):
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

        q_rows19 = []
        for q in range(4):
            m = q_rows_U[q]
            for q2 in range(4):
                if qmat[q][q2]:
                    m |= 1 << (15 + q2)
            q_rows19.append(m)

        q2_pre = []
        for q1 in range(4):
            for q2 in range(q1 + 1, 4):
                base = ALL19 ^ ((1 << (15 + q1)) | (1 << (15 + q2)))
                r0 = q_rows19[q1]
                d1 = r0 ^ q_rows19[q2]
                q2_pre.append((r0, base & ~d1, base & d1))

        def pair_ok(u, ru, v, rv):
            if ((ru >> v) & 1) == ((rv >> u) & 1):
                return False
            keep = ALL19 ^ ((1 << u) | (1 << v))
            duv = ru ^ rv
            k0 = keep & ~duv
            k1 = keep & duv
            for q in range(4):
                kq = ALL19 ^ (1 << (15 + q))
                duq = ru ^ q_rows19[q]
                if is_H10_55_win_16(
                    (k0 & ~duq & kq).bit_count(), (k0 & duq & kq).bit_count(),
                    (k1 & ~duq & kq).bit_count(), (k1 & duq & kq).bit_count(),
                ):
                    return False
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
                if crit_443_15(c0, c1, c2, c3, c4, c5, c6, c7):
                    return False
                rk = rank_map.get((c0, c1, c2, c3, c4, c5, c6, c7))
                if rk is not None and rk < orb_idx:
                    return False
            return True

        for _rd in range(2):
            changed = False
            for u in range(15):
                du = doms[u]
                for v in range(u + 1, 15):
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

        assigned = [None] * 15
        assigned_list = []

        def bt(cur_doms, depth):
            nonlocal total_nodes, total_leaves
            total_nodes += 1
            if depth == 15:
                r19 = assigned + q_rows19
                if is_dual_free_19(r19):
                    total_leaves += 1
                    pidx = certify_leaf_48_gf32_strict(r19)
                    hist[pidx] = hist.get(pidx, 0) + 1
                return
            best_u = -1
            best_len = 10**9
            for u in range(15):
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
                if len(assigned_list) >= 2:
                    for i1 in range(len(assigned_list)):
                        v1, r1 = assigned_list[i1]
                        d1u = r1 ^ ru
                        for i2 in range(i1 + 1, len(assigned_list)):
                            v2, r2 = assigned_list[i2]
                            d12 = r1 ^ r2
                            keep3 = ALL19 ^ ((1 << u) | (1 << v1) | (1 << v2))
                            b0 = keep3 & ~d12
                            b1 = keep3 & d12
                            b00 = b0 & ~d1u
                            b01 = b1 & ~d1u
                            b10 = b0 & d1u
                            b11 = b1 & d1u
                            if is_H10_55_win_16(b00.bit_count(), b01.bit_count(), b10.bit_count(), b11.bit_count()):
                                ok3 = False
                                break
                            for q in range(4):
                                rq = q_rows19[q]
                                d1q = r1 ^ rq
                                kq = ALL19 ^ (1 << (15 + q))
                                c0 = (b00 & ~d1q & kq).bit_count()
                                c1 = (b01 & ~d1q & kq).bit_count()
                                c2 = (b10 & ~d1q & kq).bit_count()
                                c3 = (b11 & ~d1q & kq).bit_count()
                                c4 = (b00 & d1q & kq).bit_count()
                                c5 = (b01 & d1q & kq).bit_count()
                                c6 = (b10 & d1q & kq).bit_count()
                                c7 = (b11 & d1q & kq).bit_count()
                                if crit_443_15(c0, c1, c2, c3, c4, c5, c6, c7):
                                    ok3 = False
                                    break
                                rk = rank_map.get((c0, c1, c2, c3, c4, c5, c6, c7))
                                if rk is not None and rk < orb_idx:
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
                for v in range(15):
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


def run_section_3_2(orbits19, rank_map19, n_workers):
    print("\n=== Section 3.2: Case 2 (All 71 Live Ranked Dual-Engine Orbits -> Direct 48x48 GF(32) Certification) ===")
    t0 = time.monotonic_ns()
    _N19_ORBITS[:] = orbits19
    _N19_RANKMAP.clear()
    _N19_RANKMAP.update(rank_map19)
    res = run_parallel_or_seq(_worker_n19_124_c2, list(range(len(orbits19))), n_workers, chunksize=2)
    tot_nodes = 0
    tot_leaves = 0
    dead0 = 0
    active = 0
    hist_c2 = {}
    for _idx, nn, nl, h in res:
        tot_nodes += nn
        tot_leaves += nl
        if nn == 0:
            dead0 += 1
        else:
            active += 1
        for k, v in h.items():
            hist_c2[k] = hist_c2.get(k, 0) + v
    if dead0 != 32 or active != 39 or tot_nodes != 42043 or tot_leaves != 1794:
        fail(f"Case-2 count mismatch: dead0={dead0}, active={active}, nodes={tot_nodes}, leaves={tot_leaves}")
    print(
        f"  3.2 PASS: All 71 live orbits exhausted (32 dead at 0 nodes, 39 active, {tot_nodes} MRV nodes; "
        f"+118 dead-at-Q = 189 total) -> {tot_leaves}/{tot_leaves} Case-2 leaves DIRECTLY 48x48 GF(32)-CERTIFIED "
        f"(pts={dict(sorted(hist_c2.items()))}, {fmt_elapsed_ns(time.monotonic_ns() - t0)})!",
        flush=True,
    )
    return tot_leaves, hist_c2


def main():
    t_start = time.monotonic_ns()
    n_workers = min(8, os.cpu_count() or 1)
    print(f"Conjecture D N = 19, (12, 4) Pure-Math Zero-SAT Verifier (workers={n_workers})", flush=True)
    run_section_0()
    run_section_0_bridge()
    run_section_1()
    run_section_2()
    orbits19, rank_map19 = run_section_3_0()
    c1_leaves, _ = run_section_3_1(n_workers)
    c2_leaves, _ = run_section_3_2(orbits19, rank_map19, n_workers)
    tot = c1_leaves + c2_leaves
    if tot != 1960:
        fail(f"Grand total leaf count mismatch: expected 1960, got {tot}")
    print(
        f"\nALL SECTIONS PASSED (ZERO SAT, ZERO ASSERTS, ZERO FLOAT MATH, ZERO DIVISIONS, "
        f"{tot}/{tot} LEAVES DIRECTLY 48x48 GF(32) CERTIFIED) in {fmt_elapsed_ns(time.monotonic_ns() - t_start)}!"
    )


if __name__ == "__main__":
    main()
