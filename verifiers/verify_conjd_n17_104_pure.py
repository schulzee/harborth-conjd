"""Standalone Zero-SAT verification for Conjecture D at N = 17, (10, 4).

Verifies all computational claims for N = 17, (10, 4) (paper/paper_conjd.tex,
Proposition 5.7) using pure
Python stdlib and exact finite-field arithmetic over GF(2^16) and GF(32)
(zero SAT, zero external libraries, zero assert, zero float math;
time.monotonic() is used solely for runtime logging):

  Section 0   : Exact field primitivity checks (GF(2^16) and GF(32)), 0**k
                (k <= 0) rejection, strict precision-tracked Laurent regression
                tests (ZERO_O pivot rejection and exactness separation at large
                finite precisions), and finite spot-check of 40x40 B^(3) vs 55x55
                B_{17, L} + Seidel-switching & arc-reversal invariance.
  Section 1.1 : Finite Laurent spot-checks (two parameter pairs on a seeded
                tournament) of the eps^{-24} 2-coalescing identity of 40x40
                B^(3)_{17,L}|_{P_{9,3}} to 40x40 M^{(2)}_{17,L}; universality is
                proved algebraically in paper/paper_conjd.tex, Section 5.5.
  Section 1.2 : Finite Laurent spot-checks (two trials) of the single-scale
                t^{-32} limit of 40x40 M^{(2)}_{17,L} to
                a_r^{32} * (det H_8)^2 * det(B^(3)_{14, L|_R}|_{P_{7,2}});
                universality is proved algebraically in Prop. 5.7, Step 1.
  Section 1.3 : Finite-field spot-checks across all 47 4-part partitions of 14
                (12 winning, 35 failing; the written rank argument establishes
                necessity of c_3 <= 6 and c_0 + c_1 >= 4) + explicit 4-cluster
                rainbow Hermite-Lagrange eps^{-12} specialization (checking exact
                atom counts and closed-form leading coefficient V^{-2} prod q_k^2 det C_k)
                on all 12 winning partitions.
  Section 2.0 : Exhaustive arithmetic check of the 6 Case-2 boundary partitions,
                independent brute-force cross-check of 1-swap/2-swap ok8 tables,
                and explicit non-vacuity check on T_5[R_5, C_3^4].
  Section 2.1 : Exhaustive Case 1 (all 2-vertex extensions of T_5[C_3^5]) with
                direct 40x40 GF(32) B * B^{-1} = I_{40} certification of every
                surviving H_8-free leaf.
  Section 2.2 : Exhaustive Case 2 (AC-3 + MRV over all 6 boundary partitions)
                with direct 40x40 GF(32) B * B^{-1} = I_{40} certification of
                every single surviving H_8-free leaf (no caching, no signature
                deduplication).
"""
import random
import sys
import time


def fail(msg):
    raise RuntimeError(msg)


# =============================================================================
# Exact GF(2^16) arithmetic: x^16 + x^12 + x^3 + x + 1 (0x1100b)
# =============================================================================
GF16_POLY = 0x1100B
GF16_EXP = [0] * 131072
GF16_LOG = [0] * 65536


def gf16_mul_raw(a, b):
    r = 0
    x = a
    y = b
    while y:
        if y & 1:
            r ^= x
        x <<= 1
        if x & 0x10000:
            x ^= GF16_POLY
        y >>= 1
    return r


def _init_gf16():
    x = 1
    for i in range(65535):
        if i > 0 and x == 1:
            fail(f"GF16_POLY not primitive: alpha^{i} == 1")
        GF16_EXP[i] = x
        GF16_EXP[i + 65535] = x
        GF16_LOG[x] = i
        x <<= 1
        if x & 0x10000:
            x ^= GF16_POLY
    if x != 1:
        fail("GF16_POLY did not return to 1 at 65535")


_init_gf16()


def gf16_mul(a, b):
    if a == 0 or b == 0:
        return 0
    return GF16_EXP[GF16_LOG[a] + GF16_LOG[b]]


def gf16_inv(a):
    if a == 0:
        raise ZeroDivisionError("Zero inversion in GF(2^16)")
    return GF16_EXP[65535 - GF16_LOG[a]]


def gf16_pow(a, e):
    if a == 0:
        if e <= 0:
            raise ValueError(f"0**{e} is undefined in GF(2^16)")
        return 0
    if e == 0:
        return 1
    return GF16_EXP[(GF16_LOG[a] * (e % 65535)) % 65535]


def gf16_det(M):
    n = len(M)
    A = [row[:] for row in M]
    det = 1
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv == -1:
            return 0
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        det = gf16_mul(det, pv)
        inv = gf16_inv(pv)
        Ac = A[col]
        for r in range(col + 1, n):
            Ar = A[r]
            f = Ar[col]
            if f != 0:
                fc = gf16_mul(f, inv)
                for c in range(col + 1, n):
                    v = Ac[c]
                    if v != 0:
                        Ar[c] ^= gf16_mul(fc, v)
    return det


def lagrange_weights_gf16(ws):
    n = len(ws)
    if len(set(ws)) != n:
        fail("Duplicate evaluation points in GF(2^16)")
    lam = []
    for i in range(n):
        p = 1
        wi = ws[i]
        for j in range(n):
            if i != j:
                p = gf16_mul(p, wi ^ ws[j])
        lam.append(gf16_inv(p))
    return lam


# =============================================================================
# Exact GF(32) arithmetic: x^5 + x^2 + 1 (0x25)
# =============================================================================
GF32_POLY = 0x25
GF32_MUL = [[0] * 32 for _ in range(32)]
GF32_INV = [0] * 32


def gf32_mul_raw(a, b):
    r = 0
    x = a
    y = b
    while y:
        if y & 1:
            r ^= x
        x <<= 1
        if x & 32:
            x ^= GF32_POLY
        y >>= 1
    return r


def _init_gf32():
    for a in range(32):
        for b in range(32):
            GF32_MUL[a][b] = gf32_mul_raw(a, b)
    for a in range(1, 32):
        found = 0
        for b in range(1, 32):
            if GF32_MUL[a][b] == 1:
                found = b
                break
        if found == 0:
            fail(f"No inverse for {a} in GF(32)")
        GF32_INV[a] = found
    x = 1
    for i in range(31):
        if i > 0 and x == 1:
            fail(f"GF32_POLY not primitive: alpha^{i} == 1")
        x = GF32_MUL[x][2]
    if x != 1:
        fail("GF32_POLY did not return to 1 at 31")


_init_gf32()


# =============================================================================
# Strict precision-tracked Laurent series over GF(2^16)
# Represented as:
#   - Exact zero: None
#   - Truncated zero O(t^end): ("ZERO_O", end) with finite integer end
#   - Nonzero series: (val, coeffs, end) with coeffs[0] != 0 and either:
#       * end is None (exact finite Laurent polynomial, no truncation), or
#       * end is a finite integer > val (series known up to O(t^end); trailing
#         known zero coefficients may be omitted, so len(coeffs) <= end - val).
# Exact precision (end=None) is strictly separated from every finite integer end.
# =============================================================================
def _l_min_end(ea, eb):
    if ea is None:
        return eb
    if eb is None:
        return ea
    return ea if ea < eb else eb


def l_zero():
    return None


def l_zero_o(end):
    if end is None:
        fail("l_zero_o requires a finite integer end")
    return ("ZERO_O", end)


def l_const(c, val=0):
    if c == 0:
        return None
    return (val, [c], None)


def _l_norm(val, coeffs, end):
    k = 0
    n = len(coeffs)
    while k < n and coeffs[k] == 0:
        k += 1
    if k == n:
        if end is None:
            return None
        return ("ZERO_O", end)
    new_val = val + k
    if end is not None and new_val >= end:
        return ("ZERO_O", end)
    return (new_val, coeffs[k:], end)


def l_add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    if a[0] == "ZERO_O" and b[0] == "ZERO_O":
        return ("ZERO_O", min(a[1], b[1]))
    if a[0] == "ZERO_O":
        end_a = a[1]
        vb, cb, end_b = b
        end = _l_min_end(end_a, end_b)
        if vb >= end:
            return ("ZERO_O", end)
        keep = min(len(cb), end - vb)
        return _l_norm(vb, cb[:keep], end)
    if b[0] == "ZERO_O":
        return l_add(b, a)
    va, ca, ea = a
    vb, cb, eb = b
    end = _l_min_end(ea, eb)
    v = min(va, vb)
    if end is not None and v >= end:
        return ("ZERO_O", end)
    max_a = va + len(ca)
    max_b = vb + len(cb)
    hi = max(max_a, max_b)
    if end is not None:
        hi = min(hi, end)
    out = [0] * (hi - v)
    da = va - v
    for i, c in enumerate(ca):
        idx = da + i
        if idx < len(out):
            out[idx] ^= c
    db = vb - v
    for i, c in enumerate(cb):
        idx = db + i
        if idx < len(out):
            out[idx] ^= c
    return _l_norm(v, out, end)


def l_mul(a, b, rel_prec=None):
    if a is None or b is None:
        return None
    if a[0] == "ZERO_O" or b[0] == "ZERO_O":
        if a[0] == "ZERO_O" and b[0] == "ZERO_O":
            return ("ZERO_O", a[1] + b[1])
        if a[0] == "ZERO_O":
            return ("ZERO_O", a[1] + b[0])
        return ("ZERO_O", b[1] + a[0])
    va, ca, ea = a
    vb, cb, eb = b
    v = va + vb
    end_a = None if ea is None else ea + vb
    end_b = None if eb is None else eb + va
    end = _l_min_end(end_a, end_b)
    if rel_prec is not None:
        end = _l_min_end(end, v + rel_prec)
    if end is None:
        out_len = len(ca) + len(cb) - 1
    else:
        if v >= end:
            return ("ZERO_O", end)
        out_len = min(len(ca) + len(cb) - 1, end - v)
    out = [0] * out_len
    for i, ci in enumerate(ca):
        if ci == 0 or i >= out_len:
            continue
        lim = min(len(cb), out_len - i)
        for j in range(lim):
            cj = cb[j]
            if cj != 0:
                out[i + j] ^= gf16_mul(ci, cj)
    return _l_norm(v, out, end)


def l_inv(a, rel_prec):
    if a is None:
        raise ZeroDivisionError("Exact zero inversion in Laurent series")
    if a[0] == "ZERO_O":
        raise RuntimeError(f"Unresolved ZERO_O(t^{a[1]}) inversion in Laurent series")
    va, ca, ea = a
    avail = rel_prec if ea is None else min(rel_prec, ea - va)
    if avail <= 0:
        raise RuntimeError("Precision exhausted in l_inv")
    inv0 = gf16_inv(ca[0])
    out = [0] * avail
    out[0] = inv0
    na = len(ca)
    for k in range(1, avail):
        s = 0
        lim = min(k + 1, na)
        for i in range(1, lim):
            ci = ca[i]
            if ci != 0:
                oj = out[k - i]
                if oj != 0:
                    s ^= gf16_mul(ci, oj)
        out[k] = gf16_mul(s, inv0) if s != 0 else 0
    return (-va, out, -va + avail)


def l_det(M, rel_prec):
    """Exact Gaussian elimination over strict precision-tracked Laurent series.
    Raises RuntimeError if any required pivot is unresolved ZERO_O!
    """
    n = len(M)
    A = [row[:] for row in M]
    det = l_const(1, 0)
    for col in range(n):
        piv = -1
        best_v = None
        has_zero_o = False
        zero_o_min = None
        for r in range(col, n):
            entry = A[r][col]
            if entry is None:
                continue
            if entry[0] == "ZERO_O":
                has_zero_o = True
                if zero_o_min is None or entry[1] < zero_o_min:
                    zero_o_min = entry[1]
                continue
            vr = entry[0]
            if best_v is None or vr < best_v:
                best_v = vr
                piv = r
        if piv == -1:
            if has_zero_o:
                raise RuntimeError(
                    f"Unresolved ZERO_O(t^{zero_o_min}) pivot at column {col} in l_det"
                )
            return None
        if has_zero_o and zero_o_min <= best_v:
            raise RuntimeError(
                f"Ambiguous pivot at column {col}: nonzero val {best_v} vs ZERO_O(t^{zero_o_min})"
            )
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        det = l_mul(det, pv, rel_prec=rel_prec)
        if det is None or det[0] == "ZERO_O":
            raise RuntimeError(f"Precision exhausted in det product at column {col}")
        inv_pv = l_inv(pv, rel_prec=rel_prec)
        Ac = A[col]
        for r in range(col + 1, n):
            Ar = A[r]
            f = Ar[col]
            if f is None:
                continue
            if f[0] == "ZERO_O":
                # Even a ZERO_O below pivot limits precision of row r!
                fc = l_mul(f, inv_pv, rel_prec=rel_prec)
            else:
                fc = l_mul(f, inv_pv, rel_prec=rel_prec)
            Ar[col] = None
            for c in range(col + 1, n):
                ac_c = Ac[c]
                if ac_c is not None:
                    Ar[c] = l_add(Ar[c], l_mul(fc, ac_c, rel_prec=rel_prec))
    return det


# =============================================================================
# Tournament helpers & exact bridge matrices
# =============================================================================
def require_tournament_mat(L, N):
    if len(L) != N:
        fail(f"Expected {N} rows, got {len(L)}")
    for i in range(N):
        if len(L[i]) != N or L[i][i] != 0:
            fail(f"Invalid diagonal or row length at row {i}")
        for j in range(i + 1, N):
            a = L[i][j]
            b = L[j][i]
            if a not in (0, 1) or b not in (0, 1) or (a ^ b) != 1:
                fail(f"Invalid tournament arc ({i},{j}): {a}, {b}")


def require_tournament_rows(rows, N):
    if len(rows) != N:
        fail(f"Expected {N} bitmask rows, got {len(rows)}")
    full = (1 << N) - 1
    for i in range(N):
        ri = rows[i]
        if ri < 0 or ri > full or ((ri >> i) & 1) != 0:
            fail(f"Invalid bitmask row {i}")
        for j in range(i + 1, N):
            if (((ri >> j) & 1) ^ ((rows[j] >> i) & 1)) != 1:
                fail(f"Invalid bitmask arc ({i},{j})")


def build_B3_gf16(N, d1, d2, L, ws):
    require_tournament_mat(L, N)
    lam = lagrange_weights_gf16(ws)
    max_p = d1 + d2
    wp = [[1] for _ in range(N)]
    for u in range(N):
        wu = ws[u]
        for _ in range(max_p):
            wp[u].append(gf16_mul(wp[u][-1], wu))
    S = [[0] * (max_p + 1) for _ in range(max_p + 1)]
    for u in range(N):
        lu = lam[u]
        wu = ws[u]
        wpu = wp[u]
        for v in range(N):
            if L[u][v] == 0:
                continue
            d = wu ^ ws[v]
            d3 = gf16_mul(gf16_mul(d, d), d)
            wt = gf16_mul(gf16_mul(lu, lam[v]), d3)
            wpv = wp[v]
            for p in range(max_p + 1):
                c = gf16_mul(wt, wpu[p])
                Sp = S[p]
                for q in range(max_p + 1):
                    Sp[q] ^= gf16_mul(c, wpv[q])
    pairs = [(i, j) for i in range(d1 + 1) for j in range(d2 + 1)]
    return [[S[i1 + j2][j1 + i2] for (i2, j2) in pairs] for (i1, j1) in pairs]


def build_B1_gf16(N, e1, e2, L, ws):
    """Full (e1+1)*(e2+1) local detector matrix B_{N, L}|_{P_{e1, e2}} over GF(2^16)."""
    require_tournament_mat(L, N)
    lam = lagrange_weights_gf16(ws)
    max_p = e1 + e2
    wp = [[1] for _ in range(N)]
    for u in range(N):
        wu = ws[u]
        for _ in range(max_p):
            wp[u].append(gf16_mul(wp[u][-1], wu))
    S = [[0] * (max_p + 1) for _ in range(max_p + 1)]
    for u in range(N):
        lu = lam[u]
        wu = ws[u]
        wpu = wp[u]
        for v in range(N):
            if L[u][v] == 0:
                continue
            d = wu ^ ws[v]
            wt = gf16_mul(gf16_mul(lu, lam[v]), d)
            wpv = wp[v]
            for p in range(max_p + 1):
                c = gf16_mul(wt, wpu[p])
                Sp = S[p]
                for q in range(max_p + 1):
                    Sp[q] ^= gf16_mul(c, wpv[q])
    pairs = [(i, j) for i in range(e1 + 1) for j in range(e2 + 1)]
    return [[S[i1 + j2][j1 + i2] for (i2, j2) in pairs] for (i1, j1) in pairs]


def hankel_rect_gf16(ws, lam, T, r, c):
    M = [[0] * c for _ in range(r)]
    for q in T:
        w = ws[q]
        v = lam[q]
        pows = [v]
        for _ in range(r + c - 1):
            pows.append(gf16_mul(pows[-1], w))
        for i in range(r):
            for m in range(c):
                M[i][m] ^= pows[i + m]
    return M


def build_M2_17_gf16(L, wVrem):
    """Exact 40x40 M^{(2)}_{17, L} over GF(2^16) on Vrem = [0] + [3..16]."""
    require_tournament_mat(L, 17)
    Vrem = [0] + list(range(3, 17))
    lam = lagrange_weights_gf16(wVrem)
    wp = [[1] for _ in range(15)]
    for u in range(15):
        for _ in range(12):
            wp[u].append(gf16_mul(wp[u][-1], wVrem[u]))
    pairs = [(i, j) for i in range(8) for j in range(4)]
    M = [[0] * 40 for _ in range(40)]
    for ui in range(15):
        u = Vrem[ui]
        for vi in range(15):
            v = Vrem[vi]
            if L[u][v] == 0:
                continue
            d = wVrem[ui] ^ wVrem[vi]
            d3 = gf16_mul(gf16_mul(d, d), d)
            wt = gf16_mul(gf16_mul(lam[ui], lam[vi]), d3)
            for r_i, (i1, j1) in enumerate(pairs):
                v1 = gf16_mul(wt, gf16_mul(wp[ui][i1], wp[vi][j1]))
                for c_i, (i2, j2) in enumerate(pairs):
                    M[r_i][c_i] ^= gf16_mul(v1, gf16_mul(wp[vi][i2], wp[ui][j2]))
    for ak_v, col_off in ((1, 32), (2, 36)):
        for ui in range(1, 15):
            u = Vrem[ui]
            if L[u][ak_v] == L[u][0]:
                continue
            d = wVrem[ui] ^ wVrem[0]
            d3 = gf16_mul(gf16_mul(d, d), d)
            wt = gf16_mul(lam[ui], d3)
            for r_i, (i1, j1) in enumerate(pairs):
                b3 = gf16_mul(wt, wp[0][j1])
                for m in range(4):
                    val = gf16_mul(b3, wp[ui][i1 + m])
                    M[r_i][col_off + m] ^= val
                    M[col_off + m][r_i] ^= val
    return M


def build_B3_17_coal_laurent(L, wVrem, alp1, alp2, rel_prec):
    require_tournament_mat(L, 17)
    ws = [
        l_const(wVrem[0], 0),
        l_add(l_const(wVrem[0], 0), l_const(alp1, 1)),
        l_add(l_const(wVrem[0], 0), l_const(alp2, 1)),
    ] + [l_const(x, 0) for x in wVrem[1:]]
    lam = []
    for i in range(17):
        p = l_const(1, 0)
        for j in range(17):
            if i != j:
                p = l_mul(p, l_add(ws[i], ws[j]), rel_prec=rel_prec)
        lam.append(l_inv(p, rel_prec=rel_prec))
    wp = [[l_const(1, 0)] for _ in range(17)]
    for u in range(17):
        for _ in range(12):
            wp[u].append(l_mul(wp[u][-1], ws[u], rel_prec=rel_prec))
    S = [[None] * 13 for _ in range(13)]
    for u in range(17):
        for v in range(17):
            if L[u][v] == 0:
                continue
            d = l_add(ws[u], ws[v])
            d3 = l_mul(l_mul(d, d, rel_prec=rel_prec), d, rel_prec=rel_prec)
            wt = l_mul(l_mul(lam[u], lam[v], rel_prec=rel_prec), d3, rel_prec=rel_prec)
            for p in range(13):
                c = l_mul(wt, wp[u][p], rel_prec=rel_prec)
                for q in range(13):
                    S[p][q] = l_add(S[p][q], l_mul(c, wp[v][q], rel_prec=rel_prec))
    pairs = [(i, j) for i in range(10) for j in range(4)]
    M = [[S[i1 + j2][j1 + i2] for (i2, j2) in pairs] for (i1, j1) in pairs]
    return l_det(M, rel_prec=rel_prec)


def build_M2_17_peel_laurent(L, wR, ar, rel_prec):
    require_tournament_mat(L, 17)
    Vrem = [0] + list(range(3, 17))
    ws = [l_const(ar, -1)] + [l_const(x, 0) for x in wR]
    lam = []
    for i in range(15):
        p = l_const(1, 0)
        for j in range(15):
            if i != j:
                p = l_mul(p, l_add(ws[i], ws[j]), rel_prec=rel_prec)
        lam.append(l_inv(p, rel_prec=rel_prec))
    wp = [[l_const(1, 0)] for _ in range(15)]
    for u in range(15):
        for _ in range(12):
            wp[u].append(l_mul(wp[u][-1], ws[u], rel_prec=rel_prec))
    pairs = [(i, j) for i in range(8) for j in range(4)]
    M = [[None] * 40 for _ in range(40)]
    for ui in range(15):
        u = Vrem[ui]
        for vi in range(15):
            v = Vrem[vi]
            if L[u][v] == 0:
                continue
            d = l_add(ws[ui], ws[vi])
            d3 = l_mul(l_mul(d, d, rel_prec=rel_prec), d, rel_prec=rel_prec)
            wt = l_mul(l_mul(lam[ui], lam[vi], rel_prec=rel_prec), d3, rel_prec=rel_prec)
            for r_i, (i1, j1) in enumerate(pairs):
                v1 = l_mul(wt, l_mul(wp[ui][i1], wp[vi][j1], rel_prec=rel_prec), rel_prec=rel_prec)
                for c_i, (i2, j2) in enumerate(pairs):
                    M[r_i][c_i] = l_add(
                        M[r_i][c_i],
                        l_mul(v1, l_mul(wp[vi][i2], wp[ui][j2], rel_prec=rel_prec), rel_prec=rel_prec),
                    )
    for ak_v, col_off in ((1, 32), (2, 36)):
        for ui in range(1, 15):
            u = Vrem[ui]
            if L[u][ak_v] == L[u][0]:
                continue
            d = l_add(ws[ui], ws[0])
            d3 = l_mul(l_mul(d, d, rel_prec=rel_prec), d, rel_prec=rel_prec)
            wt = l_mul(lam[ui], d3, rel_prec=rel_prec)
            for r_i, (i1, j1) in enumerate(pairs):
                b3 = l_mul(wt, wp[0][j1], rel_prec=rel_prec)
                for m in range(4):
                    val = l_mul(b3, wp[ui][i1 + m], rel_prec=rel_prec)
                    M[r_i][col_off + m] = l_add(M[r_i][col_off + m], val)
                    M[col_off + m][r_i] = l_add(M[col_off + m][r_i], val)
    return l_det(M, rel_prec=rel_prec)


# =============================================================================
# GF(32) direct 40x40 matrix inversion & 1,600-entry B * B^{-1} = I_{40} certifier
# =============================================================================
WS32_CANDS = [
    list(range(17)),
    list(range(1, 18)),
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17],
    [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 1],
]
WS32_PRE = []
for _ws in WS32_CANDS:
    if len(set(_ws)) != 17 or any(x < 0 or x >= 32 for x in _ws):
        fail("Invalid GF(32) evaluation point list")
    _lam = []
    for _i in range(17):
        _p = 1
        for _j in range(17):
            if _i != _j:
                _p = GF32_MUL[_p][_ws[_i] ^ _ws[_j]]
        _lam.append(GF32_INV[_p])
    _wp = [[1] for _ in range(17)]
    for _u in range(17):
        for _ in range(12):
            _wp[_u].append(GF32_MUL[_wp[_u][-1]][_ws[_u]])
    _wt_uv = [[0] * 17 for _ in range(17)]
    for _u in range(17):
        for _v in range(17):
            if _u != _v:
                _d = _ws[_u] ^ _ws[_v]
                _d3 = GF32_MUL[GF32_MUL[_d][_d]][_d]
                _wt_uv[_u][_v] = GF32_MUL[GF32_MUL[_lam[_u]][_lam[_v]]][_d3]
    WS32_PRE.append((_ws, _wp, _wt_uv))

PAIRS40 = [(i, j) for i in range(10) for j in range(4)]


def build_B3_gf32(rows17, ci):
    _, wp, wt_uv = WS32_PRE[ci]
    S = [[0] * 13 for _ in range(13)]
    for u in range(17):
        ru = rows17[u]
        wpu = wp[u]
        wtu = wt_uv[u]
        for v in range(17):
            if not ((ru >> v) & 1):
                continue
            wt = wtu[v]
            wpv = wp[v]
            for p in range(13):
                c = GF32_MUL[wt][wpu[p]]
                Sp = S[p]
                for q in range(13):
                    Sp[q] ^= GF32_MUL[c][wpv[q]]
    return [[S[i1 + j2][j1 + i2] for (i2, j2) in PAIRS40] for (i1, j1) in PAIRS40]


def invert_and_verify_40_gf32(B):
    """Exact Gauss-Jordan inverse over GF(32) + full 1,600-entry B * B^{-1} == I_40 check."""
    # Verify symmetry and zero diagonal as well!
    for i in range(40):
        if B[i][i] != 0:
            fail(f"Nonzero diagonal entry at {i} in B^(3)_{{17,L}}")
        for j in range(i + 1, 40):
            if B[i][j] != B[j][i]:
                fail(f"Asymmetry at ({i},{j}) in B^(3)_{{17,L}}")
    aug = [B[r][:] + [1 if c == r else 0 for c in range(40)] for r in range(40)]
    for col in range(40):
        piv = -1
        for r in range(col, 40):
            if aug[r][col] != 0:
                piv = r
                break
        if piv == -1:
            return False
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        inv = GF32_INV[aug[col][col]]
        ac = aug[col]
        for c in range(col, 80):
            ac[c] = GF32_MUL[ac[c]][inv]
        for r in range(40):
            if r != col and aug[r][col] != 0:
                ar = aug[r]
                f = ar[col]
                for c in range(col, 80):
                    ar[c] ^= GF32_MUL[f][ac[c]]
    Binv = [aug[r][40:] for r in range(40)]
    for i in range(40):
        Bi = B[i]
        for j in range(40):
            s = 0
            for k in range(40):
                b_ik = Bi[k]
                if b_ik != 0:
                    s ^= GF32_MUL[b_ik][Binv[k][j]]
            if s != (1 if i == j else 0):
                return False
    return True


def certify_leaf_gf32_strict(rows17):
    require_tournament_rows(rows17, 17)
    for ci in range(len(WS32_PRE)):
        B = build_B3_gf32(rows17, ci)
        if invert_and_verify_40_gf32(B):
            return ci
    fail("Failed to certify surviving H_8-free 17-tournament over GF(32)!")


# =============================================================================
# Section 0: Field primitivity, Laurent regression tests, and Bridge checks
# =============================================================================
def run_section_0():
    print("=== Section 0: Field Primitivity, Laurent Regression, and Bridge Checks ===")
    # 1. Exact GF(2^16) primitivity (65535 = 3 * 5 * 17 * 257) + cross-check
    if gf16_pow(2, 65535) != 1:
        fail("alpha^65535 != 1 in GF(2^16)")
    for d in (3, 5, 17, 257):
        if gf16_pow(2, 65535 // d) == 1:
            fail(f"GF16_POLY not primitive: alpha^(65535/{d}) == 1")
    rng = random.Random(17104)
    for _ in range(200):
        a = rng.randrange(65536)
        b = rng.randrange(65536)
        if gf16_mul(a, b) != gf16_mul_raw(a, b):
            fail("GF(2^16) table vs raw mul mismatch")
        if a != 0 and gf16_mul(a, gf16_inv(a)) != 1:
            fail("GF(2^16) inverse check failed")
    # 2. Check 0**k rejection for k <= 0
    for bad_e in (0, -1, -5):
        raised = False
        try:
            gf16_pow(0, bad_e)
        except ValueError:
            raised = True
        if not raised:
            fail(f"gf16_pow(0, {bad_e}) failed to raise ValueError")
    # 3. Strict precision-tracked Laurent regression tests
    z_o = l_add(l_const(1, 0), l_inv(l_const(1, 0), rel_prec=4))
    if z_o != ("ZERO_O", 4):
        fail(f"Expected ('ZERO_O', 4), got {z_o}")
    for big_p in (10**9, 10**12):
        a_big = l_add(l_zero_o(big_p), l_const(1, 0))
        z_big = l_add(a_big, l_const(1, 0))
        if z_big != ("ZERO_O", big_p):
            fail(f"Large finite precision {big_p} wrongly promoted to exact: got {z_big}")
    raised_det = False
    try:
        l_det([[z_o, l_const(1, 5)], [l_const(1, 5), l_const(1, 0)]], rel_prec=4)
    except RuntimeError:
        raised_det = True
    if not raised_det:
        fail("l_det failed to reject ambiguous/unresolved ZERO_O pivot")
    raised_inv = False
    try:
        l_inv(z_o, rel_prec=4)
    except RuntimeError:
        raised_inv = True
    if not raised_inv:
        fail("l_inv failed to reject ZERO_O inversion")
    # 4. Bridge & exact Seidel-switching + arc-reversal invariance on N = 17, (10, 4)
    w17 = rng.sample(range(100, 60000), 17)
    L = [[0] * 17 for _ in range(17)]
    for i in range(17):
        for j in range(i + 1, 17):
            b = rng.randrange(2)
            L[i][j] = b
            L[j][i] = 1 - b
    B3_orig = build_B3_gf16(17, 9, 3, L, w17)
    d40 = gf16_det(B3_orig)
    B1_orig = build_B1_gf16(17, 10, 4, L, w17)
    d55 = gf16_det(B1_orig)
    if d40 == 0 or d55 == 0:
        fail("Random 17-tournament unexpectedly singular on B3 or B1")
    # Check Seidel-switching invariance entry-for-entry across 5 random switches
    for _ in range(5):
        sw = [rng.randrange(2) for _ in range(17)]
        Ls = [[0] * 17 for _ in range(17)]
        for i in range(17):
            for j in range(17):
                if i != j:
                    Ls[i][j] = L[i][j] ^ sw[i] ^ sw[j]
        B3_sw = build_B3_gf16(17, 9, 3, Ls, w17)
        if B3_sw != B3_orig:
            fail("Seidel-switching invariance FAILED on B^(3)_{17,L}|_{P_{9,3}}")
    # Check arc-reversal invariance entry-for-entry
    Lop = [[1 - L[i][j] if i != j else 0 for j in range(17)] for i in range(17)]
    if build_B3_gf16(17, 9, 3, Lop, w17) != B3_orig:
        fail("Arc-reversal invariance FAILED on B^(3)_{17,L}|_{P_{9,3}}")
    print(f"  PASS: GF(2^16) & GF(32) primitive; 0**k & ZERO_O regressions pass;")
    print(f"  PASS: 40x40 B^(3) det={hex(d40)}, 55x55 B_{{17,L}} det={hex(d55)}; Seidel & reversal exact.")


# =============================================================================
# Section 1.1 & 1.2: Exact 2-Coalesce (eps^{-24}) and Single-Scale Peel (t^{-32})
# =============================================================================
def run_section_1_1_and_1_2():
    print("\n=== Section 1.1 & 1.2: Exact 2-Coalesce (eps^-24) and Peel (t^-32) Identities ===")
    rng = random.Random(17104)
    wVrem = rng.sample(range(100, 60000), 15)
    L0 = [[0] * 17 for _ in range(17)]
    for i in range(17):
        for j in range(i + 1, 17):
            b = rng.randrange(2)
            L0[i][j] = b
            L0[j][i] = 1 - b
    lam_r15 = lagrange_weights_gf16(wVrem)[0]
    for tr, (alp1, alp2) in enumerate(((13, 29), (47, 103))):
        d_coal = build_B3_17_coal_laurent(L0, wVrem, alp1, alp2, rel_prec=10)
        d_M2 = gf16_det(build_M2_17_gf16(L0, wVrem))
        pref = gf16_mul(
            gf16_pow(lam_r15, 16),
            gf16_inv(
                gf16_mul(
                    gf16_mul(gf16_pow(alp1, 8), gf16_pow(alp2, 8)),
                    gf16_pow(alp1 ^ alp2, 8),
                )
            ),
        )
        pred = gf16_mul(pref, d_M2)
        if d_coal is None or d_coal[0] != -24 or d_coal[1][0] != pred or pred == 0:
            fail(f"Section 1.1 mismatch on trial {tr}: got {d_coal}, pred (-24, {hex(pred)})")
        print(f"  1.1 trial {tr} (alp1={alp1}, alp2={alp2}): eps^{d_coal[0]} * {hex(d_coal[1][0])} == pred EXACT!")

    wR = wVrem[1:]
    lamR = lagrange_weights_gf16(wR)
    for tr, ar in enumerate((19, 73)):
        L = [row[:] for row in L0]
        if tr == 1:
            for i in range(3, 17):
                for j in range(i + 1, 17):
                    b = rng.randrange(2)
                    L[i][j] = b
                    L[j][i] = 1 - b
        LR = [[L[i][j] for j in range(3, 17)] for i in range(3, 17)]
        d14 = gf16_det(build_B3_gf16(14, 7, 2, LR, wR))
        d40 = build_M2_17_peel_laurent(L, wR, ar, rel_prec=20)
        T1 = [i for i, q in enumerate(range(3, 17)) if L[q][1] != L[q][0]]
        T2 = [i for i, q in enumerate(range(3, 17)) if L[q][2] != L[q][0]]
        H8 = [
            hankel_rect_gf16(wR, lamR, T1, 8, 4)[r] + hankel_rect_gf16(wR, lamR, T2, 8, 4)[r]
            for r in range(8)
        ]
        dH8 = gf16_det(H8)
        pred = gf16_mul(gf16_mul(gf16_pow(ar, 32), gf16_mul(dH8, dH8)), d14)
        if d40 is None or d40[0] != -32 or d40[1][0] != pred or pred == 0:
            fail(f"Section 1.2 mismatch on trial {tr}: got {d40}, pred (-32, {hex(pred)})")
        print(f"  1.2 trial {tr} (ar={ar}): t^{d40[0]} * {hex(d40[1][0])} == pred EXACT!")


# =============================================================================
# Section 1.3: Exhaustive 47-partition IFF & 4-cluster rainbow specialization
# =============================================================================
def is_H8_win_14(c0, c1, c2, c3):
    if c0 > c1:
        c0, c1 = c1, c0
    if c2 > c3:
        c2, c3 = c3, c2
    if c0 > c2:
        c0, c2 = c2, c0
    if c1 > c3:
        c1, c3 = c3, c1
    if c1 > c2:
        c1, c2 = c2, c1
    return c3 <= 6 and (c0 + c1) >= 4


def run_section_1_3():
    print("\n=== Section 1.3: All 47 4-Part Partitions of 14 & Rainbow eps^-12 Check ===")
    rng = random.Random(171043)
    wR = rng.sample(range(100, 60000), 14)
    lamR = lagrange_weights_gf16(wR)
    win_parts = []
    fail_parts = []
    for c0 in range(15):
        for c1 in range(c0, 15 - c0):
            for c2 in range(c1, 15 - c0 - c1):
                c3 = 14 - c0 - c1 - c2
                if c3 < c2:
                    continue
                atoms = [
                    list(range(0, c0)),
                    list(range(c0, c0 + c1)),
                    list(range(c0 + c1, c0 + c1 + c2)),
                    list(range(c0 + c1 + c2, 14)),
                ]
                bips = [atoms[0] + atoms[1], atoms[0] + atoms[2], atoms[0] + atoms[3]]
                # Since H_8 = [H_4(T_1) | H_4(T_2)] is invariant under swapping T_1 <-> T_2,
                # check all 3 unordered pairs of distinct bipartitions!
                any_nz = False
                all_nz = True
                for i in range(3):
                    for j in range(i + 1, 3):
                        H8 = [
                            hankel_rect_gf16(wR, lamR, bips[i], 8, 4)[r]
                            + hankel_rect_gf16(wR, lamR, bips[j], 8, 4)[r]
                            for r in range(8)
                        ]
                        if gf16_det(H8) != 0:
                            any_nz = True
                        else:
                            all_nz = False
                pred = is_H8_win_14(c0, c1, c2, c3)
                if any_nz != pred or (pred and not all_nz):
                    fail(f"H_8 IFF mismatch on {(c0, c1, c2, c3)}: any={any_nz}, all={all_nz}, pred={pred}")
                if pred:
                    win_parts.append((c0, c1, c2, c3))
                else:
                    fail_parts.append((c0, c1, c2, c3))
    if len(win_parts) != 12 or len(fail_parts) != 35:
        fail(f"Expected 12 win / 35 fail partitions, got {len(win_parts)} / {len(fail_parts)}")

    # Verify explicit 4-cluster rainbow greedy packing + eps^{-12} Laurent limit on ALL 12 winners,
    # preserving the exact dropped atom codes and checking the exact closed-form leading coefficient
    # V^{-2} * prod_{k=1}^4 q_k^2 * det(C_k) from Prop. 5.7, Step 2!
    z4 = rng.sample(range(100, 10000), 4)
    u_unused = rng.sample(range(10001, 20000), 2)
    y_offs = rng.sample(range(20001, 50000), 12)
    V_z = 1
    for i in range(4):
        for j in range(i + 1, 4):
            V_z = gf16_mul(V_z, z4[i] ^ z4[j])
    q_k_sq = []
    for k in range(4):
        Dk = 1
        for ell in range(4):
            if ell != k:
                Dk = gf16_mul(Dk, z4[k] ^ z4[ell])
        Ek = gf16_mul(z4[k] ^ u_unused[0], z4[k] ^ u_unused[1])
        qk = gf16_inv(gf16_mul(Dk, Ek))
        q_k_sq.append(gf16_mul(qk, qk))
    inv_V2 = gf16_inv(gf16_mul(V_z, V_z))

    for part in win_parts:
        rem = list(part)
        # Drop 2 unused vertices from currently largest atoms, recording their exact atom codes:
        dropped = []
        for _ in range(2):
            mx = max(rem)
            idx = rem.index(mx)
            rem[idx] -= 1
            dropped.append(idx)
        if max(rem) > 4 or sum(rem) != 12:
            fail(f"Drop-2 failed on {part}: rem={rem}")
        # Greedily form 4 rainbow triples (each hitting 3 distinct atoms):
        clusters = []
        for _ in range(4):
            order = sorted(range(4), key=lambda a: rem[a], reverse=True)
            triple = order[:3]
            if any(rem[a] <= 0 for a in triple):
                fail(f"Greedy rainbow packing failed on {part}")
            for a in triple:
                rem[a] -= 1
            clusters.append(triple)
        if any(x != 0 for x in rem):
            fail(f"Leftover vertices after greedy packing on {part}")
        # Build Laurent w_q for the 14 vertices (12 in 4 clusters + 2 unused with exact recorded codes)
        ws_L = []
        atom_of = []
        y_idx = 0
        pred_lead = inv_V2
        for ci, triple in enumerate(clusters):
            ys = y_offs[y_idx : y_idx + 3]
            lam_loc = lagrange_weights_gf16(ys)
            c00 = c01 = c10 = c11 = 0
            for j, a in enumerate(triple):
                ws_L.append(l_add(l_const(z4[ci], 0), l_const(ys[j], 1)))
                atom_of.append(a)
                if a in (1, 3):
                    c00 ^= lam_loc[j]
                    c10 ^= gf16_mul(lam_loc[j], ys[j])
                if a in (2, 3):
                    c01 ^= lam_loc[j]
                    c11 ^= gf16_mul(lam_loc[j], ys[j])
            det_Ck = gf16_mul(c00, c11) ^ gf16_mul(c01, c10)
            pred_lead = gf16_mul(pred_lead, gf16_mul(q_k_sq[ci], det_Ck))
            y_idx += 3
        ws_L.append(l_const(u_unused[0], 0))
        atom_of.append(dropped[0])
        ws_L.append(l_const(u_unused[1], 0))
        atom_of.append(dropped[1])
        if tuple(atom_of.count(a) for a in range(4)) != part:
            fail(
                f"Rainbow atom_of count mismatch on {part}: "
                f"got {tuple(atom_of.count(a) for a in range(4))}"
            )
        lam_L = []
        for i in range(14):
            p = l_const(1, 0)
            for j in range(14):
                if i != j:
                    p = l_mul(p, l_add(ws_L[i], ws_L[j]), rel_prec=10)
            lam_L.append(l_inv(p, rel_prec=10))
        T1 = [i for i in range(14) if atom_of[i] in (1, 3)]
        T2 = [i for i in range(14) if atom_of[i] in (2, 3)]
        H8_L = [[None] * 8 for _ in range(8)]
        for col_off, Tset in ((0, T1), (4, T2)):
            for q in Tset:
                pows = [lam_L[q]]
                for _ in range(11):
                    pows.append(l_mul(pows[-1], ws_L[q], rel_prec=10))
                for r in range(8):
                    for m in range(4):
                        H8_L[r][col_off + m] = l_add(H8_L[r][col_off + m], pows[r + m])
        dH = l_det(H8_L, rel_prec=10)
        if dH is None or dH[0] != -12 or dH[1][0] != pred_lead or pred_lead == 0:
            fail(
                f"Rainbow eps^-12 specialization mismatch on {part}: "
                f"got {dH}, pred (-12, {hex(pred_lead)})"
            )
    print(f"  PASS: 12/47 partitions win (exact IFF c_3 <= 6 & c_0 + c_1 >= 4; ALL 3 unordered pairs win!);")
    print(f"  PASS: All 12 winning partitions verified via greedy 4-rainbow-triple eps^-12 Laurent limit.")


# =============================================================================
# Section 2.0: Boundary partition exhaustiveness, table cross-check, non-vacuity
# =============================================================================
S0_ADJ = []
for _t in range(8):
    _e01, _e02, _e12 = (_t >> 0) & 1, (_t >> 1) & 1, (_t >> 2) & 1
    S0_ADJ.append([[0, _e01, _e02], [1 - _e01, 0, _e12], [1 - _e02, 1 - _e12, 0]])

WIN12_TAB = {}
for _c0 in range(13):
    for _c1 in range(13 - _c0):
        for _c2 in range(13 - _c0 - _c1):
            _c3 = 12 - _c0 - _c1 - _c2
            _m16 = 0
            for _p1 in range(4):
                for _p2 in range(4):
                    _cc = [_c0, _c1, _c2, _c3]
                    _cc[_p1] += 1
                    _cc[_p2] += 1
                    if is_H8_win_14(_cc[0], _cc[1], _cc[2], _cc[3]):
                        _m16 |= 1 << (_p1 * 4 + _p2)
            WIN12_TAB[(_c0 << 8) | (_c1 << 4) | _c2] = _m16


def is_H8_forced_win_13(c0, c1, c2, c3):
    return (
        is_H8_win_14(c0 + 1, c1, c2, c3)
        and is_H8_win_14(c0, c1 + 1, c2, c3)
        and is_H8_win_14(c0, c1, c2 + 1, c3)
        and is_H8_win_14(c0, c1, c2, c3 + 1)
    )


def is_H8_free_full17(rows):
    FULL = 0x1FFFF
    for a in range(17):
        ra = rows[a]
        for b in range(a + 1, 17):
            dab = ra ^ rows[b]
            for c in range(b + 1, 17):
                dac = ra ^ rows[c]
                ext = FULL ^ ((1 << a) | (1 << b) | (1 << c))
                if is_H8_win_14(
                    (ext & ~dab & ~dac).bit_count(),
                    (ext & ~dab & dac).bit_count(),
                    (ext & dab & ~dac).bit_count(),
                    (ext & dab & dac).bit_count(),
                ):
                    return False
    return True


def run_section_2_0():
    print("\n=== Section 2.0: Exhaustiveness, Table Cross-Check, and Non-Vacuity ===")
    # 1. Exact enumeration of all 14-vertex non-H8-winning partitions obtainable by
    #    adding 2 vertices to a winning N=15 triple (b_3 <= 5, b_0 + b_1 >= 3, sum = 12):
    boundary = set()
    for b0 in range(13):
        for b1 in range(b0, 13 - b0):
            for b2 in range(b1, 13 - b0 - b1):
                b3 = 12 - b0 - b1 - b2
                if b3 < b2:
                    continue
                if b3 <= 5 and b0 + b1 >= 3:
                    for i in range(4):
                        for j in range(i, 4):
                            cc = [b0, b1, b2, b3]
                            cc[i] += 1
                            cc[j] += 1
                            cc.sort()
                            if not is_H8_win_14(cc[0], cc[1], cc[2], cc[3]):
                                boundary.add(tuple(cc))
    expected = {(2, 2, 3, 7), (1, 3, 3, 7), (1, 2, 4, 7), (0, 3, 4, 7), (1, 2, 5, 6), (0, 3, 5, 6)}
    if boundary != expected:
        fail(f"Boundary partition mismatch: got {sorted(boundary)}")

    # 2. Independent brute-force cross-check of 1-swap and 2-swap ok8 formulas on 500 random 17-tournaments
    rng = random.Random(171042)
    for _ in range(500):
        # Build random 17-tournament with s0=14 beating 0..13
        rows = [0] * 17
        for u in range(14):
            for v in range(u + 1, 14):
                if rng.randrange(2):
                    rows[u] |= 1 << v
                else:
                    rows[v] |= 1 << u
        # s0=14 beats all 0..13; s1=15, s2=16 random to 0..13
        rows[14] = (1 << 14) - 1
        for k in (15, 16):
            for u in range(14):
                if rng.randrange(2):
                    rows[k] |= 1 << u
                else:
                    rows[u] |= 1 << k
        # Pick random t in 0..7 for S0 internal edges
        t_true = rng.randrange(8)
        adj = S0_ADJ[t_true]
        for a in range(3):
            for b in range(3):
                if a != b and adj[a][b]:
                    rows[14 + a] |= 1 << (14 + b)
        require_tournament_rows(rows, 17)
        rs = [rows[14] & 0x3FFF, rows[15] & 0x3FFF, rows[16] & 0x3FFF]
        # Test 1-swap on random p in 0..13
        p = rng.randrange(14)
        mp = rows[p] & 0x3FFF
        m13 = 0x3FFF ^ (1 << p)
        for sa, sb, sc in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):
            dab = rs[sa] ^ rs[sb]
            dap = rs[sa] ^ mp
            c0 = (m13 & ~dab & ~dap).bit_count()
            c1 = (m13 & ~dab & dap).bit_count()
            c2 = (m13 & dab & ~dap).bit_count()
            c3 = (m13 & dab & dap).bit_count()
            l_sc_p = (rs[sc] >> p) & 1
            pat = ((S0_ADJ[t_true][sc][sa] ^ S0_ADJ[t_true][sc][sb]) << 1) | (
                S0_ADJ[t_true][sc][sa] ^ l_sc_p
            )
            cc = [c0, c1, c2, c3]
            cc[pat] += 1
            fast_win = is_H8_win_14(cc[0], cc[1], cc[2], cc[3])
            # Brute-force directly on rows17 for triple {14+sa, 14+sb, p}
            va, vb, vc = 14 + sa, 14 + sb, p
            b_dab = rows[va] ^ rows[vb]
            b_dac = rows[va] ^ rows[vc]
            ext = 0x1FFFF ^ ((1 << va) | (1 << vb) | (1 << vc))
            brute_win = is_H8_win_14(
                (ext & ~b_dab & ~b_dac).bit_count(),
                (ext & ~b_dab & b_dac).bit_count(),
                (ext & b_dab & ~b_dac).bit_count(),
                (ext & b_dab & b_dac).bit_count(),
            )
            if fast_win != brute_win:
                fail("1-swap ok8 formula mismatch against brute force!")
        # Test 2-swap on random pair (u, v) in 0..13
        u, v = rng.sample(range(14), 2)
        mu = rows[u] & 0x3FFF
        mv = rows[v] & 0x3FFF
        m12 = 0x3FFF ^ ((1 << u) | (1 << v))
        duv = mu ^ mv
        m12_0 = m12 & ~duv
        m12_1 = m12 & duv
        for sa, sb, sc in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):
            dsu = rs[sa] ^ mu
            c0 = (m12_0 & ~dsu).bit_count()
            c1 = (m12_1 & ~dsu).bit_count()
            c2 = (m12_0 & dsu).bit_count()
            w16 = WIN12_TAB[(c0 << 8) | (c1 << 4) | c2]
            l_sb_u = (rs[sb] >> u) & 1
            l_sb_v = (rs[sb] >> v) & 1
            l_sc_u = (rs[sc] >> u) & 1
            l_sc_v = (rs[sc] >> v) & 1
            p_sb = ((S0_ADJ[t_true][sb][sa] ^ l_sb_u) << 1) | (l_sb_u ^ l_sb_v)
            p_sc = ((S0_ADJ[t_true][sc][sa] ^ l_sc_u) << 1) | (l_sc_u ^ l_sc_v)
            fast_win = ((w16 >> (p_sb * 4 + p_sc)) & 1) == 1
            va, vb, vc = 14 + sa, u, v
            b_dab = rows[va] ^ rows[vb]
            b_dac = rows[va] ^ rows[vc]
            ext = 0x1FFFF ^ ((1 << va) | (1 << vb) | (1 << vc))
            brute_win = is_H8_win_14(
                (ext & ~b_dab & ~b_dac).bit_count(),
                (ext & ~b_dab & b_dac).bit_count(),
                (ext & b_dab & ~b_dac).bit_count(),
                (ext & b_dab & b_dac).bit_count(),
            )
            if fast_win != brute_win:
                fail("2-swap WIN12_TAB formula mismatch against brute force!")

    # 3. Non-vacuity check on explicit H_8-free tournament T_5[R_5, C_3^4]
    C3 = [[0, 1, 0], [0, 0, 1], [1, 0, 0]]
    R5 = [[1 if (j - i) % 5 in (1, 2) else 0 for j in range(5)] for i in range(5)]
    L_nv = [[0] * 17 for _ in range(17)]
    blks = [R5, C3, C3, C3, C3]
    offs = [0, 5, 8, 11, 14]
    for bi, b in enumerate(blks):
        for i in range(len(b)):
            for j in range(len(b)):
                L_nv[offs[bi] + i][offs[bi] + j] = b[i][j]
        for bj in range(bi + 1, 5):
            for i in range(len(b)):
                for j in range(len(blks[bj])):
                    L_nv[offs[bi] + i][offs[bj] + j] = 1
    r_nv = [sum(L_nv[u][v] << v for v in range(17)) for u in range(17)]
    if not is_H8_free_full17(r_nv):
        fail("Non-vacuity check failed: T_5[R_5, C_3^4] unexpectedly won H_8")
    ci_nv = certify_leaf_gf32_strict(r_nv)
    print(f"  PASS: Exactly 6 boundary partitions verified; 500/500 1-swap & 2-swap cross-checks match;")
    print(f"  PASS: Non-vacuity check T_5[R_5, C_3^4] is H_8-free and GF(32)-certified (point #{ci_nv}).")


# =============================================================================
# Section 2.1: Case 1 (All 2-vertex extensions of T_5[C_3^5])
# =============================================================================
def run_section_2_1():
    print("\n=== Section 2.1: Case 1 (All 2-Vertex Extensions of T_5[C_3^5]) ===")
    t0 = time.monotonic()
    C3 = [[0, 1, 0], [0, 0, 1], [1, 0, 0]]
    L15 = [[0] * 15 for _ in range(15)]
    for bi in range(5):
        for i in range(3):
            for j in range(3):
                L15[3 * bi + i][3 * bi + j] = C3[i][j]
        for bj in range(bi + 1, 5):
            for i in range(3):
                for j in range(3):
                    L15[3 * bi + i][3 * bj + j] = 1
    rows15 = [sum(L15[u][v] << v for v in range(15)) for u in range(15)]

    valid_v1 = []
    FULL16 = (1 << 16) - 1
    for m in range(1 << 14):
        mv = m << 1  # Seidel-switch u_1 so 0 -> u_1 (bit 0 = 0)
        r16 = [rows15[u] | ((((mv >> u) & 1) ^ 1) << 15) for u in range(15)] + [mv]
        ok = True
        for a in range(15):
            dab_v = r16[a] ^ mv
            for b in range(a + 1, 15):
                dab = r16[a] ^ r16[b]
                ext = FULL16 ^ ((1 << a) | (1 << b) | (1 << 15))
                if is_H8_forced_win_13(
                    (ext & ~dab & ~dab_v).bit_count(),
                    (ext & ~dab & dab_v).bit_count(),
                    (ext & dab & ~dab_v).bit_count(),
                    (ext & dab & dab_v).bit_count(),
                ):
                    ok = False
                    break
            if not ok:
                break
        if ok:
            valid_v1.append(mv)

    leaves = 0
    cand_hist = {}
    for i in range(len(valid_v1)):
        m1 = valid_v1[i]
        for j in range(i, len(valid_v1)):
            m2 = valid_v1[j]  # Seidel-switch u_2 so 0 -> u_2 (bit 0 = 0); WLOG i <= j
            for e1516 in (0, 1):
                r17 = [
                    rows15[u]
                    | ((((m1 >> u) & 1) ^ 1) << 15)
                    | ((((m2 >> u) & 1) ^ 1) << 16)
                    for u in range(15)
                ]
                r17.append(m1 | (e1516 << 16))
                r17.append(m2 | ((1 - e1516) << 15))
                if is_H8_free_full17(r17):
                    leaves += 1
                    ci = certify_leaf_gf32_strict(r17)
                    cand_hist[ci] = cand_hist.get(ci, 0) + 1
    if len(valid_v1) != 30:
        fail(f"Case 1 one-extension count guard failed: expected 30, got {len(valid_v1)}")
    if leaves != 195:
        fail(f"Case 1 H_8-free leaf count guard failed: expected 195, got {leaves}")
    dt = time.monotonic() - t0
    print(
        f"  PASS Case 1: {len(valid_v1)}/16384 valid 1-extensions, "
        f"{leaves} H_8-free 17-tournaments -> ALL {leaves} GF(32) B*B^-1=I_40 CERTIFIED "
        f"(points={cand_hist}, {dt:.2f}s)."
    )
    return leaves


# =============================================================================
# Section 2.2: Case 2 (All 6 Boundary Partitions, AC-3 + MRV + Direct GF(32))
# =============================================================================
def solve_boundary_partition(sizes):
    t1 = time.monotonic()
    atoms = []
    code_of = []
    cur = 0
    for code, sz in enumerate(sizes):
        if sz > 0:
            atoms.append(list(range(cur, cur + sz)))
            code_of.extend([code] * sz)
            cur += sz
    FULL14 = (1 << 14) - 1
    rs = [FULL14, 0, 0]
    for q in range(14):
        c = code_of[q]
        if not ((c >> 1) & 1):
            rs[1] |= 1 << q
        if not ((c >> 0) & 1):
            rs[2] |= 1 << q

    # 1. Single-vertex domains with Redei paths inside each atom + exact 8-bit ok_S0
    doms = []
    for p in range(14):
        ap = next(A for A in atoms if p in A)
        idx = ap.index(p)
        req1 = (1 << ap[idx + 1]) if idx + 1 < len(ap) else 0
        req0 = (1 << ap[idx - 1]) if idx - 1 >= 0 else 0
        m13 = FULL14 ^ (1 << p)
        free_q = [q for q in range(14) if q != p and not (((req1 | req0) >> q) & 1)]
        nf = len(free_q)
        swap_info = []
        for sa, sb, sc in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):
            dab = rs[sa] ^ rs[sb]
            l_sc_p = (rs[sc] >> p) & 1
            b_tmask = [0] * 4
            for t in range(8):
                pat = ((S0_ADJ[t][sc][sa] ^ S0_ADJ[t][sc][sb]) << 1) | (
                    S0_ADJ[t][sc][sa] ^ l_sc_p
                )
                b_tmask[pat] |= 1 << t
            swap_info.append((dab, rs[sa], b_tmask))
        valid = []
        for sub in range(1 << nf):
            mp = req1
            for j in range(nf):
                if (sub >> j) & 1:
                    mp |= 1 << free_q[j]
            ok8 = 0xFF
            for dab, rsa, b_tmask in swap_info:
                dap = rsa ^ mp
                c0 = (m13 & ~dab & ~dap).bit_count()
                c1 = (m13 & ~dab & dap).bit_count()
                c2 = (m13 & dab & ~dap).bit_count()
                c3 = (m13 & dab & dap).bit_count()
                if b_tmask[0] and (ok8 & b_tmask[0]) and is_H8_win_14(c0 + 1, c1, c2, c3):
                    ok8 &= ~b_tmask[0]
                if b_tmask[1] and (ok8 & b_tmask[1]) and is_H8_win_14(c0, c1 + 1, c2, c3):
                    ok8 &= ~b_tmask[1]
                if b_tmask[2] and (ok8 & b_tmask[2]) and is_H8_win_14(c0, c1, c2 + 1, c3):
                    ok8 &= ~b_tmask[2]
                if b_tmask[3] and (ok8 & b_tmask[3]) and is_H8_win_14(c0, c1, c2, c3 + 1):
                    ok8 &= ~b_tmask[3]
                if ok8 == 0:
                    break
            if ok8 != 0:
                valid.append((mp, ok8))
        if not valid:
            return 0, 0, {}, time.monotonic() - t1
        doms.append(valid)

    # Precompute 2-swap group table per ordered pair (u, v)
    pair_t_table = {}
    for u in range(14):
        for v in range(14):
            if u == v:
                continue
            entries = []
            for sa, sb, sc in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):
                l_sb_u = (rs[sb] >> u) & 1
                l_sb_v = (rs[sb] >> v) & 1
                l_sc_u = (rs[sc] >> u) & 1
                l_sc_v = (rs[sc] >> v) & 1
                b0_sb = l_sb_u ^ l_sb_v
                b0_sc = l_sc_u ^ l_sc_v
                grp = {}
                for t in range(8):
                    p_sb = ((S0_ADJ[t][sb][sa] ^ l_sb_u) << 1) | b0_sb
                    p_sc = ((S0_ADJ[t][sc][sa] ^ l_sc_u) << 1) | b0_sc
                    idx16 = p_sb * 4 + p_sc
                    grp[idx16] = grp.get(idx16, 0) | (1 << t)
                entries.append((rs[sa], tuple(grp.items())))
            pair_t_table[(u, v)] = tuple(entries)

    def fast_pair_ok8(u, mu, ok_u, v, mv, ok_v):
        if ((mu >> v) & 1) == ((mv >> u) & 1):
            return 0
        ok8 = ok_u & ok_v
        if ok8 == 0:
            return 0
        m12 = FULL14 ^ ((1 << u) | (1 << v))
        duv = mu ^ mv
        m12_0 = m12 & ~duv
        m12_1 = m12 & duv
        for rsa, grp in pair_t_table[(u, v)]:
            dsu = rsa ^ mu
            c0 = (m12_0 & ~dsu).bit_count()
            c1 = (m12_1 & ~dsu).bit_count()
            c2 = (m12_0 & dsu).bit_count()
            w16 = WIN12_TAB[(c0 << 8) | (c1 << 4) | c2]
            if w16:
                for idx16, tmask in grp:
                    if (w16 >> idx16) & 1:
                        ok8 &= ~tmask
                if ok8 == 0:
                    return 0
        return ok8

    # Two rounds of AC-3 on pairs with product <= 250,000
    for _round in range(2):
        nD = [len(d) for d in doms]
        has_compat = [[False] * 14 for _ in range(14)]
        compat = [[[0] * 14 for _ in range(nD[u])] for u in range(14)]
        for u in range(14):
            for v in range(u + 1, 14):
                if nD[u] * nD[v] > 250000:
                    continue
                has_compat[u][v] = has_compat[v][u] = True
                du = doms[u]
                dv = doms[v]
                for ui, (mu, oku) in enumerate(du):
                    mm = 0
                    for vi, (mv, okv) in enumerate(dv):
                        if fast_pair_ok8(u, mu, oku, v, mv, okv):
                            mm |= 1 << vi
                            compat[v][vi][u] |= 1 << ui
                    compat[u][ui][v] = mm
        alive = [(1 << nD[u]) - 1 for u in range(14)]
        changed = True
        while changed:
            changed = False
            for u in range(14):
                au = alive[u]
                if au == 0:
                    return 0, 0, {}, time.monotonic() - t1
                new_au = au
                x = au
                while x:
                    b = x & -x
                    ui = b.bit_length() - 1
                    x ^= b
                    cu = compat[u][ui]
                    for v in range(14):
                        if has_compat[u][v] and (cu[v] & alive[v]) == 0:
                            new_au ^= b
                            changed = True
                            break
                alive[u] = new_au
        if _round == 0:
            doms = [[doms[u][ui] for ui in range(nD[u]) if (alive[u] >> ui) & 1] for u in range(14)]

    split = [[[0, 0] for _ in range(14)] for _ in range(14)]
    for v in range(14):
        for vi, (mv, _) in enumerate(doms[v]):
            bit = 1 << vi
            for u in range(14):
                if u != v:
                    split[v][u][(mv >> u) & 1] |= bit
    v_to_s = [
        ((1 - ((rs[0] >> v) & 1)) << 14)
        | ((1 - ((rs[1] >> v) & 1)) << 15)
        | ((1 - ((rs[2] >> v) & 1)) << 16)
        for v in range(14)
    ]

    assigned = [-1] * 14
    nodes = 0
    leaves_h8 = 0
    cand_hist = {}

    def bt(al, ok8_cur, depth):
        nonlocal nodes, leaves_h8
        nodes += 1
        if depth == 14:
            for t in range(8):
                if not ((ok8_cur >> t) & 1):
                    continue
                adj = S0_ADJ[t]
                r17 = [doms[u][assigned[u]][0] | v_to_s[u] for u in range(14)]
                r17.append(rs[0] | (adj[0][1] << 15) | (adj[0][2] << 16))
                r17.append(rs[1] | (adj[1][0] << 14) | (adj[1][2] << 16))
                r17.append(rs[2] | (adj[2][0] << 14) | (adj[2][1] << 15))
                require_tournament_rows(r17, 17)
                if is_H8_free_full17(r17):
                    leaves_h8 += 1
                    ci = certify_leaf_gf32_strict(r17)
                    cand_hist[ci] = cand_hist.get(ci, 0) + 1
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
        while x:
            b = x & -x
            ui = b.bit_length() - 1
            x ^= b
            mu, ok_u = doms[best_u][ui]
            ok8_nxt = ok8_cur & ok_u
            if ok8_nxt == 0:
                continue
            for vp in prev:
                mvp, okvp = doms[vp][assigned[vp]]
                ok8_nxt = fast_pair_ok8(best_u, mu, ok8_nxt, vp, mvp, okvp)
                if ok8_nxt == 0:
                    break
            if ok8_nxt == 0:
                continue
            if len(prev) >= 2:
                ru17 = mu | v_to_s[best_u]
                p_rows = [(v, doms[v][assigned[v]][0] | v_to_s[v]) for v in prev]
                bad3 = False
                for i in range(len(p_rows)):
                    va, ra = p_rows[i]
                    dau = ra ^ ru17
                    for j in range(i + 1, len(p_rows)):
                        vb, rb = p_rows[j]
                        dab = ra ^ rb
                        ext = 0x1FFFF ^ ((1 << va) | (1 << vb) | (1 << best_u))
                        if is_H8_win_14(
                            (ext & ~dab & ~dau).bit_count(),
                            (ext & ~dab & dau).bit_count(),
                            (ext & dab & ~dau).bit_count(),
                            (ext & dab & dau).bit_count(),
                        ):
                            bad3 = True
                            break
                    if bad3:
                        break
                if bad3:
                    continue
            nxt = al[:]
            nxt[best_u] = b
            dead = False
            cu = compat[best_u][ui]
            for v in range(14):
                if assigned[v] == -1 and v != best_u:
                    if has_compat[best_u][v]:
                        nv = nxt[v] & cu[v]
                    else:
                        nv = nxt[v] & split[v][best_u][1 - ((mu >> v) & 1)]
                    if nv == 0:
                        dead = True
                        break
                    nxt[v] = nv
            if not dead:
                assigned[best_u] = ui
                bt(nxt, ok8_nxt, depth + 1)
                assigned[best_u] = -1

    bt(alive, 0xFF, 0)
    return nodes, leaves_h8, cand_hist, time.monotonic() - t1


def run_section_2_2():
    print("\n=== Section 2.2: Case 2 (All 6 Boundary Partitions, Direct GF(32) Every Leaf) ===")
    expected_leaves = (0, 16, 334, 832, 302, 850)
    expected_nodes = (241, 12672, 56849, 94981, 62718, 89508)
    parts = (
        (2, 2, 3, 7),
        (1, 3, 3, 7),
        (1, 2, 4, 7),
        (0, 3, 4, 7),
        (1, 2, 5, 6),
        (0, 3, 5, 6),
    )
    tot_nodes = 0
    tot_leaves = 0
    got_leaves = []
    got_nodes = []
    for sizes in parts:
        nd, lv, ch, dt = solve_boundary_partition(sizes)
        tot_nodes += nd
        tot_leaves += lv
        got_leaves.append(lv)
        got_nodes.append(nd)
        print(
            f"  PASS Case 2 {sizes}: nodes={nd:6d}, H_8-free leaves={lv:4d} "
            f"-> ALL {lv:4d} GF(32) B*B^-1=I_40 CERTIFIED (points={ch}, {dt:.2f}s)"
        )
    if tuple(got_leaves) != expected_leaves:
        fail(f"Case 2 leaf count vector guard failed: expected {expected_leaves}, got {tuple(got_leaves)}")
    if tuple(got_nodes) != expected_nodes:
        fail(f"Case 2 node count vector guard failed: expected {expected_nodes}, got {tuple(got_nodes)}")
    return tot_nodes, tot_leaves


def main():
    t_start = time.monotonic()
    run_section_0()
    run_section_1_1_and_1_2()
    run_section_1_3()
    run_section_2_0()
    c1_leaves = run_section_2_1()
    c2_nodes, c2_leaves = run_section_2_2()
    tot_leaves = c1_leaves + c2_leaves
    if c1_leaves != 195 or c2_leaves != 2334 or tot_leaves != 2529 or c2_nodes != 316969:
        fail(
            f"Grand-total enumeration count guard failed: c1={c1_leaves}, "
            f"c2={c2_leaves}, tot={tot_leaves}, nodes={c2_nodes}"
        )
    print(
        f"\nALL CHECKS PASSED: Conjecture D at N = 17, (10, 4) CERTIFIED "
        f"(Case 1 + Case 2: {c2_nodes} MRV nodes, {tot_leaves}/{tot_leaves} surviving "
        f"H_8-free leaves directly certified via B*B^-1 = I_40 over GF(32); "
        f"total {time.monotonic() - t_start:.2f}s)."
    )


if __name__ == "__main__":
    main()
