r"""Master standalone runner for the Conjecture D (Unbalanced Tournament Detectors
for Harborth's Conjecture) verification bundle (paper/paper_conjd.tex, v6.0.0):

  - Theorem 1.1: Complete 100% pure-math resolution of Conjecture D for all
    min(e_1, e_2) <= 2 and all |e_1 - e_2| <= 2 and every N >= 5.
  - Theorem 1.2: Complete zero-SAT resolution of Conjecture D for e_2 = 3 and
    all N <= 21 (N in {12, 13, 14, 15, 16, 17, 18, 19, 20, 21}).
  - Theorem 1.3 & Proposition 5.15: Complete zero-SAT resolution of ALL e_2 = 4
    boxes through N = 21 with zero gaps plus e_2 = 5 cases (ten closed higher
    boxes: N=14,(7,4), N=15,(8,4), N=16,(9,4), N=17,(10,4), N=17,(9,5),
    N=18,(11,4), N=18,(10,5), N=19,(12,4), N=20,(13,4), and N=21,(14,4)),
    together with pure-algebraic multi-target reduction engines and 10/10
    explicit F_32 blowup certificates for the sole remaining open box across
    all N <= 17, namely N=16,(8,5).
  - Corollary 1.4: Complete zero-SAT closure of ALL e_2 <= 4 through N = 21,
    all N <= 15 and N = 17, upgraded coverage across N in {16, 18, 19, 20, 21},
    and resulting iocr(K_{l, m, N}) >= dim S(l, m, N) bounds (using Lemma 3.1,
    Corollary 3.1, and Theorem 3 of Schaefer and Stefankovic 2026).
  - Corollary 1.5: Exact l = 2 specialization proving full Harborth equality
    iocr(K_{2, m, N}) = cr(K_{2, m, N}) = rcr(K_{2, m, N}) = H(2, m, N) for
    ALL m, N >= 1 using ordinary rows and [SS] alone (standalone note:
    schulzee/harborth-k2mn v2.0.0, DOI: 10.5281/zenodo.24972789).
  - Theorem 1.6 (NEW in v5.0.0, Section 6): Universal transitive local detector
    over every field and any distinct nodes (also Lean 4.33.1 verified),
    signed-exponent determinant factorization, and self-contained classical cr
    lower bounds cr(K_{l, m, N}) >= dim S(l, m, N) for ALL l, m, N >= 1
    (eliminating every open Conjecture-D box in the classical cr setting, zero
    reliance on [SS] Theorem 3), including classical Zarankiewicz and K_{2,m,N}.
  - Theorem 1.7 (Section 7): Extended derivation law & +1 free
    extension of [SS] Lemma 6.4 (with finite diagnostics 7 -> 6 -> 3 -> 0);
    universal zero-bulk (e_2 + 3)-pole coalescing (even & odd N; 63/64,
    1,695/1,858, K_7/K_8, 8/8 explicit canonical blowups incl. five at N=22);
    unconditional infinite-family pure-math e_2 = 3 closure of T_{2m}[C_3^{2m}]
    for ALL m >= 2 (N = 6m -> infinity) via Z/3Z Fourier + bidiagonal
    congruence + exact symbolic period-4 cycle S_{1,6}(tau) = S_{1,2}(tau) in
    F_4(tau)^{6x6}; and universal zero-delta two-target (s, s) engine e_2 -> e_2 - 2.
  - Theorem 1.8 (NEW in v6.0.0, Section 8): Universal arbitrary-quotient 3-module
    blowup theorem at e_2 = 3 — unconditional pure-math resolution of Conjecture D
    for EVERY Q[M_1, ..., M_{2m}] (all m >= 2, N = 6m -> infinity, every 2m-tournament
    Q, every independent M_r in {C_3, T_3}, and every Seidel-switching equivalent
    tournament), via Balanced g-Bipartition Parity + Dual-Vandermonde twin T -> infinity
    scalings + Kronecker Pfaffian top coefficient + F_2 orientation-sum nonvanishing.
  - Theorem 1.9 (NEW in v6.0.0, Section 9): Unconditional all-e_2 >= 1 infinite-family
    resolution of Conjecture D (e_2 = 1, 2, 3, 4, 5, ... to infinity) for EVERY
    arbitrary (e_2 + 3)-vertex module M_0 and every unipotent-pencil quotient Q
    (including T_{2^k} for all k >= 1, N = 2^k(e_2 + 3) -> infinity), via odd-order
    roots-of-unity Fourier 4-band Toeplitz diagonalization, rank-2 alternating kernel
    pairing, and unipotent Kronecker pencils.

Usage:
    python3 -B -O -W error run_all_conjd.py

Strictly verifies the SHA256SUMS manifest (requiring it to exist, be non-empty,
have zero duplicate entries, match the exact 30-file bundle inventory, and have
zero stray physical files in the bundle tree excluding .git/) and executes all
25 standalone pure-Python standard-library verifiers in logical proof order
under `sys.executable -B -O -W error` (zero SAT solvers, zero third-party
packages, zero assert statements, zero temporary files), checking exit code 0,
strictly byte-empty stderr, and an exact script-specific anchored full-banner
match on the final non-empty stdout line(s) of every verifier.
"""

import hashlib
import os
import re
import subprocess
import sys
import time

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))

# Each entry: (label, short_desc, script_relpath, tail_lines, anchored_fullmatch_regex)
STEPS = [
    (
        "Prop 4.1",
        "N=12, (6, 3): 1-pair+1-peel, T_4[C_3^4] (corrob.)",
        "verifiers/verify_conjd_n12_63_pure.py",
        1,
        r"ALL 4 SECTIONS PASSED with 0 errors in \d+\.\d{2}s!",
    ),
    (
        "Prop 4.2",
        "N=13, (7, 3): odd-N bridge N_13, 0 exc. (corrob.)",
        "verifiers/verify_conjd_n13_73_pure.py",
        1,
        r"ALL 4 SECTIONS PASSED IN \d+\.\d{2}s!",
    ),
    (
        "Prop 4.3",
        "N=14, (8, 3): zero-peel + F_16 cert T_5[C_3^4, T_2]",
        "verifiers/verify_conjd_n14_83_pure.py",
        1,
        r"ALL 4 SECTIONS PASSED in \d+\.\d{2}s \(0 errors\)\.",
    ),
    (
        "Prop 4.4",
        "N=15, (9, 3): N_15 finite checks + F_16 T_5[C_3^5]",
        "verifiers/verify_conjd_n15_93_pure.py",
        1,
        r"ALL 4 SECTIONS OF verify_conjd_n15_93_pure\.py PASSED 100%!",
    ),
    (
        "Prop 4.5",
        "N=16, (10, 3): Dual-Engine A/B + F_16 T_6[C_3^5, T_1]",
        "verifiers/verify_conjd_n16_103_pure.py",
        1,
        r"ALL SECTIONS PASSED \(0 errors, 0 SAT, unique dual-engine exception T_6\[C_3\^5, T_1\] certified over F_16\) in \d+\.\d{2}s\.",
    ),
    (
        "Prop 4.6",
        "N=17, (11, 3): H_9 4+4+3+2, 4 classes + F_32 certs",
        "verifiers/verify_conjd_n17_113_pure.py",
        1,
        r"ALL SECTIONS PASSED \(0 errors, 0 SAT\) in \d+\.\d{2}s!",
    ),
    (
        "Prop 4.7",
        "N=18, (12, 3): 3-coal H_9^(14) + 403/403 F_32 I_36",
        "verifiers/verify_conjd_n18_123_pure.py",
        1,
        r"ALL CHECKS PASSED: Conjecture D at N = 18, \(12, 3\) CERTIFIED \(Case 1: 222 leaves \{0: 210, 1: 10, 2: 2\}; Case 2: 145 orbits, 9486 MRV nodes, 181 leaves \{0: 181\}; GRAND TOTAL 403/403 surviving H_9\^\(14\)-free leaves directly certified via B\*B\^-1 = I_36 over GF\(32\); total \d+\.\d{2}s\)\.",
    ),
    (
        "Prop 4.8",
        "N=19, (13, 3): 3-coal H_10^(15) + 166/166 F_32 I_40",
        "verifiers/verify_conjd_n19_133_pure.py",
        1,
        r"ALL SECTIONS PASSED: Conjecture D at N = 19, \(13, 3\) CERTIFIED \(ZERO SAT, ZERO ASSERTS, ZERO FLOAT MATH, 166/166 LEAVES DIRECTLY 40x40 GF\(32\) CERTIFIED \[Case 1: 166 \{0: 162, 1: 4\}; Case 2: 0 \{\}\]\) in \d+\.\d{2}s!",
    ),
    (
        "Prop 4.9",
        "N=20, (14, 3): 3-coal+1-peel H_11 + 20,844 F_32 I_42",
        "verifiers/verify_conjd_n20_143_pure.py",
        1,
        r"ALL CHECKS PASSED: Conjecture D at N = 20, \(14, 3\) PROVED & CERTIFIED \(Case 1: 3,621/3,621 \{0: 3510, 1: 105, 2: 6\}; Case 2: 17,223/17,223 \{0: 16669, 1: 541, 2: 13\}; Total: 20,844/20,844 leaves directly 42x42 GF\(32\)-certified, elapsed \d+\.\d{2}s\)!",
    ),
    (
        "Prop 4.10",
        "N=21, (15, 3): Dual 46/48 3-coal + 7,268 F_32 I_46",
        "verifiers/verify_conjd_n21_153_pure.py",
        1,
        r"ALL CHECKS PASSED: Conjecture D at N = 21, \(15, 3\) PROVED & CERTIFIED \(Case 1: 4,857/4,857 \{0: 4714, 1: 139, 2: 4\}; Case 2: 2,411/2,411 \{0: 2323, 1: 85, 2: 3\}; Overinclusive cover total: 7,268/7,268 search records directly 46x46 GF\(32\)-certified, elapsed \d+\.\d{2}s\)!",
    ),
    (
        "Thm 1.3(a)",
        "N=14, (7, 4): 3-scale (1,1) + 121 G-orbits (0 exc.)",
        "verifiers/verify_conjd_n14_74_pure.py",
        1,
        r"ALL SECTIONS PASSED \(0 errors, 0 SAT\) in \d+\.\d{2}s!",
    ),
    (
        "Prop 5.6",
        "N=15, (8, 4): 1-coal+1-peel 15->12 + F_16 T_5[C_3^5]",
        "verifiers/verify_conjd_n15_84_pure.py",
        1,
        r"ALL SECTIONS PASSED \(0 errors, 0 SAT\) in \d+\.\d{2}s!",
    ),
    (
        "Prop 5.7",
        "N=17, (10, 4): 2-coal H_8 17->14 + 2,529 F_32 I_40",
        "verifiers/verify_conjd_n17_104_pure.py",
        1,
        r"ALL CHECKS PASSED: Conjecture D at N = 17, \(10, 4\) CERTIFIED \(Case 1 \+ Case 2: 316969 MRV nodes, 2529/2529 surviving H_8-free leaves directly certified via B\*B\^-1 = I_40 over GF\(32\); total \d+\.\d{2}s\)\.",
    ),
    (
        "Prop 5.8",
        "N=18, (10, 5): 1-coal+1-peel H_9 + 3,086 F_32 I_50",
        "verifiers/verify_conjd_n18_105_pure.py",
        1,
        r"ALL SECTIONS PASSED \(ZERO SAT, ZERO ASSERTS, ZERO FLOAT MATH, 3086/3086 LEAVES DIRECTLY 50x50 GF\(32\) CERTIFIED\) in \d+\.\d{2}s!",
    ),
    (
        "Prop 5.9",
        "N=16, (9, 4): 38x38 1-coal+1-peel + 67 F_32 I_36",
        "verifiers/verify_conjd_n16_94_pure.py",
        3,
        r"ALL SECTIONS PASSED: 67 / 67 H_8-free leaves directly 36x36 GF\(32\) certified!\nEval-point breakdown: \{0: 64, 1: 3\} \| Total wall time: \d+\.\d{2}s\n={73}",
    ),
    (
        "Prop 5.10",
        "N=17, (9, 5): Dual-Eng H_9/H_18 + 5,727 F_32 I_46",
        "verifiers/verify_conjd_n17_95_pure.py",
        3,
        r"ALL SECTIONS PASSED: 5,727 / 5,727 leaves directly 46x46 GF\(32\) certified!\nEval-point breakdown: \{(?:\d+: \d+(?:, \d+: \d+)*)\} \| Total wall time: \d+\.\d{2}s\n={73}",
    ),
    (
        "Prop 5.11",
        "N=18, (11, 4): 46x46 2-coal H_9 + 3,086 F_32 I_44",
        "verifiers/verify_conjd_n18_114_pure.py",
        1,
        r"ALL SECTIONS PASSED \(ZERO SAT, ZERO ASSERTS, ZERO FLOAT MATH, 3086/3086 LEAVES DIRECTLY 44x44 GF\(32\) CERTIFIED\) in \d+\.\d{2}s!",
    ),
    (
        "Prop 5.12",
        "N=20, (13, 4): 52x52 2-coal+1-peel + 651 F_32 I_52",
        "verifiers/verify_conjd_n20_134_pure.py",
        1,
        r"ALL CHECKS PASSED: Conjecture D at N = 20, \(13, 4\) PROVED & CERTIFIED \(Case 1: 70/70 \{0: 66, 1: 4\}; Case 2: 581/581 \{0: 560, 1: 20, 2: 1\}; Total: 651/651 leaves directly 52x52 GF\(32\)-certified, elapsed \d+\.\d{2}s\)!",
    ),
    (
        "Prop 5.13",
        "N=21, (14, 4): 58x58 zero-slack H_12 + 4,857 I_56",
        "verifiers/verify_conjd_n21_144_pure.py",
        1,
        r"ALL CHECKS PASSED: Conjecture D at N = 21, \(14, 4\) PROVED & CERTIFIED \(Case 1: 786/786 \{0: 758, 1: 28\}; Case 2: 4,071/4,071 \{0: 3963, 1: 103, 2: 5\}; Total: 4,857/4,857 leaves directly 56x56 GF\(32\)-certified, elapsed \d+\.\d{2}s\)!",
    ),
    (
        "Prop 5.14",
        "N=19, (12, 4): Dual 50x50 engines + 1,960 F_32 I_48",
        "verifiers/verify_conjd_n19_124_pure.py",
        1,
        r"ALL SECTIONS PASSED \(ZERO SAT, ZERO ASSERTS, ZERO FLOAT MATH, ZERO DIVISIONS, 1960/1960 LEAVES DIRECTLY 48x48 GF\(32\) CERTIFIED\) in \d+\.\d{2}s!",
    ),
    (
        "Prop 5.15",
        "N=16, (8, 5): Multi-target engines + 10/10 I_40 (part.)",
        "verifiers/verify_conjd_n16_85_engines_pure.py",
        7,
        r"ALL CHECKS PASSED: Conjecture D N = 16, \(8, 5\) Algebraic Reduction Engines & Certificates \[\d+\.\d{3}s\]\nSpot-checked: Lemma 0\.1 \(40x40 & 42x42 symmetry/invariance \+ 54x54 fixture\),\nEngine 1 \(Lemmas 1\.1-1\.2: 42x42 Zero-Corner 2-Target \(1,1\) N=16->12, \|T1\|=\|T2\|=6\),\nEngine 2 \(Lemmas 2\.1-2\.2: 40x40 Zero-Corner 3-Target \(1,1,1\) N=16->10, \|T1\|=\|T2\|=\|T3\|=5\),\nLemma 3\.1 \(40x40 Exact 1-Source-Peel N=16->15\);\nCertified:    10/10 canonical blowup 40x40 GF\(32\) B\*B\^\{-1\}=I_\{40\} at w_u=u \(0 floats, 0 asserts, 0 div\)\.\n={92}",
    ),
    (
        "Cor 1.5",
        "K_{2,m,N} Harborth corollary (dim S=H, 21 F_{2^16} drawings)",
        "verifiers/verify_k2mn_and_alleven_3axis.py",
        2,
        r"ALL SECTIONS PASSED: K_\{2,m,N\} HARBORTH COROLLARY & ALL-EVEN 3-AXIS VERIFIED \(\d+ ms\)!\n={92}",
    ),
    (
        "Thm 1.7",
        "Zero-bulk (e_2+3)-pole, T_{2m}[C_3^{2m}] F_4(tau), 2-target",
        "verifiers/verify_conjd_zero_bulk_and_e2_3_pure.py",
        1,
        r"ALL CHECKS PASSED in \d+\.\d{3}s \(0 floats, 0 divisions, 0 asserts\)\.",
    ),
    (
        "Thm 1.8",
        "All-Q 3-module blowups Q[M_1..M_{2m}] at e_2=3 (corrob.)",
        "verifiers/verify_conjd_all_q_m3_blowups_pure.py",
        1,
        r"ALL SECTIONS PASSED in \d+\.\d{3}s!",
    ),
    (
        "Thm 1.9",
        "All-e_2>=1 infinite families (Fourier + unipotent pencil)",
        "verifiers/verify_conjd_all_e2_infinite_pure.py",
        1,
        r"ALL SECTIONS PASSED in \d+\.\d{3}s!",
    ),
]

EXPECTED_FILES = frozenset(
    [
        "CITATION.cff",
        "README.md",
        "run_all_conjd.py",
        "paper/paper_conjd.tex",
        "paper/paper_conjd.pdf",
    ]
    + [script for _, _, script, _, _ in STEPS]
)

EXPECTED_PHYSICAL_FILES = EXPECTED_FILES | frozenset(["SHA256SUMS"])

HEX_CHARS = frozenset("0123456789abcdef")


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def collect_physical_files(root):
    physical = set()
    for dirpath, dirnames, filenames in os.walk(root, followlinks=False):
        kept_dirs = []
        for dname in dirnames:
            if dname == ".git":
                continue
            dpath = os.path.join(dirpath, dname)
            rel_d = os.path.relpath(dpath, root).replace("\\", "/")
            if os.path.islink(dpath):
                raise RuntimeError(f"Disallowed directory symlink in bundle tree: {rel_d}")
            kept_dirs.append(dname)
        dirnames[:] = kept_dirs
        for fname in filenames:
            fpath = os.path.join(dirpath, fname)
            rel = os.path.relpath(fpath, root).replace("\\", "/")
            if os.path.islink(fpath):
                raise RuntimeError(f"Disallowed file symlink in bundle tree: {rel}")
            if not os.path.isfile(fpath):
                raise RuntimeError(f"Disallowed non-regular file in bundle tree: {rel}")
            physical.add(rel)
    return physical


def verify_sha256sums(base_dir=None, sums_path=None):
    root = SCRIPT_DIR if base_dir is None else base_dir
    manifest = os.path.join(root, "SHA256SUMS") if sums_path is None else sums_path
    if not os.path.isfile(manifest):
        raise RuntimeError(f"Required manifest SHA256SUMS is missing: {manifest}")

    seen = set()
    entries = []
    with open(manifest, "r", encoding="utf-8") as f:
        for lineno, raw in enumerate(f, 1):
            line = raw.strip()
            if not line or line.startswith("#"):
                continue
            parts = line.split(None, 1)
            if len(parts) != 2:
                raise RuntimeError(f"Malformed SHA256SUMS line {lineno}: {line}")
            expected_hex = parts[0].lower()
            rel_name = parts[1].lstrip("*")
            if len(expected_hex) != 64 or any(c not in HEX_CHARS for c in expected_hex):
                raise RuntimeError(f"Invalid SHA-256 digest on line {lineno}: {parts[0]}")
            if os.path.isabs(rel_name) or ".." in rel_name.replace("\\", "/").split("/"):
                raise RuntimeError(f"Unsafe path in SHA256SUMS line {lineno}: {rel_name}")
            if rel_name in seen:
                raise RuntimeError(f"Duplicate filename in SHA256SUMS line {lineno}: {rel_name}")
            seen.add(rel_name)
            entries.append((expected_hex, rel_name))

    if not entries:
        raise RuntimeError("SHA256SUMS manifest is empty (0 entries).")

    missing = sorted(EXPECTED_FILES - seen)
    extra = sorted(seen - EXPECTED_FILES)
    if missing or extra:
        msg_parts = []
        if missing:
            msg_parts.append(f"missing={missing}")
        if extra:
            msg_parts.append(f"extra={extra}")
        raise RuntimeError(
            "SHA256SUMS file set does not match expected bundle inventory: "
            + ", ".join(msg_parts)
        )

    physical = collect_physical_files(root)
    stray = sorted(physical - EXPECTED_PHYSICAL_FILES)
    missing_phys = sorted(EXPECTED_PHYSICAL_FILES - physical)
    if stray or missing_phys:
        msg_parts = []
        if stray:
            msg_parts.append(f"stray={stray}")
        if missing_phys:
            msg_parts.append(f"missing={missing_phys}")
        raise RuntimeError(
            "Physical bundle directory inventory mismatch: " + ", ".join(msg_parts)
        )

    for expected_hex, rel_name in entries:
        fpath = os.path.join(root, rel_name)
        if not os.path.isfile(fpath):
            raise RuntimeError(f"Missing bundle file listed in SHA256SUMS: {rel_name}")
        actual_hex = sha256_file(fpath)
        if actual_hex != expected_hex:
            raise RuntimeError(
                f"SHA-256 mismatch for {rel_name}: expected {expected_hex}, got {actual_hex}"
            )

    return len(entries)


def verify_completion_banner(script, stdout, tail_lines, banner_pattern):
    nonempty = [ln.strip() for ln in stdout.splitlines() if ln.strip()]
    if len(nonempty) < tail_lines:
        raise RuntimeError(
            f"Too few output lines in {script}: got {len(nonempty)}, need at least {tail_lines}"
        )
    tail_block = "\n".join(nonempty[-tail_lines:])
    if re.fullmatch(banner_pattern, tail_block) is None:
        raise RuntimeError(
            f"Unexpected completion banner in {script}: got {tail_block!r}, "
            f"expected full match for {banner_pattern!r}"
        )
    return nonempty[-tail_lines]


def main():
    t_total = time.monotonic()
    print("=" * 98, flush=True)
    print("MASTER VERIFICATION SUITE: Unbalanced Tournament Detectors for Harborth's Conjecture", flush=True)
    print(
        f"Python: {sys.version.split()[0]} | Flags: -B -O -W error | Pure stdlib, zero SAT, zero numpy",
        flush=True,
    )
    print("=" * 98, flush=True)

    sums_checked = verify_sha256sums()
    print(
        f"[SHA256SUMS] Verified exact {sums_checked}/{len(EXPECTED_FILES)} bundle file digests "
        f"(+ 0 stray physical files) OK.\n",
        flush=True,
    )

    results = []
    for idx, (label, desc, script, tail_lines, banner_pattern) in enumerate(STEPS, 1):
        script_path = os.path.join(SCRIPT_DIR, script)
        if not os.path.isfile(script_path):
            raise RuntimeError(f"Missing verifier script: {script}")

        script_sha = sha256_file(script_path)[:16]
        print(f"[{idx:02d}/{len(STEPS):02d}] Running {script} ({label}: {desc}) ...", flush=True)
        t0 = time.monotonic()
        proc = subprocess.run(
            [sys.executable, "-B", "-O", "-W", "error", script_path],
            cwd=SCRIPT_DIR,
            capture_output=True,
            text=True,
        )
        dt = time.monotonic() - t0
        if proc.returncode != 0:
            print(proc.stdout, flush=True)
            print(proc.stderr, file=sys.stderr, flush=True)
            raise RuntimeError(f"FAILED {script} with exit code {proc.returncode}")
        if proc.stderr != "":
            print(proc.stderr, file=sys.stderr, flush=True)
            raise RuntimeError(f"Non-empty stderr / warning in {script}: {proc.stderr!r}")

        try:
            summary_line = verify_completion_banner(script, proc.stdout, tail_lines, banner_pattern)
        except RuntimeError:
            print(proc.stdout, flush=True)
            raise
        print(f"       -> PASS in {dt:.2f}s | {summary_line}", flush=True)
        results.append((idx, label, os.path.basename(script), script_sha, dt))

    elapsed = time.monotonic() - t_total
    print("\n" + "=" * 98, flush=True)
    print(f"{'#':>2}  {'Result':<12} {'Script':<33} {'SHA256[0:16]':<18} {'Time':>8}  Status", flush=True)
    print("-" * 98, flush=True)
    for idx, label, fname, sha16, dt in results:
        print(f"{idx:2d}  {label:<12} {fname:<33} {sha16:<18} {dt:7.2f}s  PASS", flush=True)
    print("-" * 98, flush=True)
    print(
        f"ALL {len(results)}/{len(results)} VERIFIERS PASSED | Total runtime: {elapsed:.2f}s",
        flush=True,
    )
    print("Conclusions (paper/paper_conjd.tex, v6.0.0):", flush=True)
    print(
        "  - Theorem 1.1: Conjecture D holds for all min(e_1, e_2) <= 2 and all |e_1 - e_2| <= 2 "
        "and every N >= 5 (100% pure math).",
        flush=True,
    )
    print("  - Theorem 1.2: Conjecture D holds for e_2 = 3 and all N <= 21 (zero SAT).", flush=True)
    print(
        "  - Theorem 1.3 & Prop. 5.15: Conjecture D holds for ALL e_2 = 4 through N = 21 with zero gaps "
        "plus N=17,(9,5) and N=18,(10,5) (ten closed higher boxes, zero SAT), together with multi-target "
        "algebraic reduction engines and 10/10 explicit F_32 blowup certificates for N=16,(8,5).",
        flush=True,
    )
    print(
        "  - Corollary 1.4: Complete closure of all e_2 <= 4 through N = 21, all N <= 15 and N = 17, "
        "plus upgraded N = 16, 18..21 crossing-number bounds.",
        flush=True,
    )
    print(
        "  - Corollary 1.5: Exact l = 2 specialization proving iocr = cr = rcr = H(2, m, N) for ALL "
        "K_{2, m, N} (m, N >= 1) modulo [SS] alone (DOI: 10.5281/zenodo.24972789).",
        flush=True,
    )
    print(
        "  - Theorem 1.6 (Sec. 6): Universal transitive detector over every field (also Lean 4.33.1) "
        "+ self-contained classical cr(K_{l,m,N}) >= dim S(l,m,N) for ALL l, m, N >= 1 (zero [SS]).",
        flush=True,
    )
    print(
        "  - Theorem 1.7 (Sec. 7): +1 derivation extension; universal zero-bulk (e_2+3)-pole coalescing "
        "(63/64, 1,695/1,858, K_7/K_8, 8/8 blowups incl. five N=22); unconditional infinite-family "
        "e_2 = 3 closure of T_{2m}[C_3^{2m}] (all m >= 2); universal zero-delta 2-target (s, s) engine.",
        flush=True,
    )
    print(
        "  - Theorem 1.8 (Sec. 8): Unconditional pure-math e_2 = 3 closure of ALL arbitrary-quotient "
        "3-module blowups Q[M_1,...,M_{2m}] (all m >= 2, all 2m-tournaments Q, all M_r in {C_3, T_3}).",
        flush=True,
    )
    print(
        "  - Theorem 1.9 (Sec. 9): Unconditional pure-math all-e_2 >= 1 infinite-family closure for "
        "ALL arbitrary (e_2+3)-modules M_0 and all unipotent-pencil quotients Q (incl. T_{2^k}, all k >= 1).",
        flush=True,
    )
    print("=" * 98, flush=True)


if __name__ == "__main__":
    main()
