r"""Master standalone runner for the Conjecture D (Unbalanced Tournament Detectors
for Harborth's Conjecture) verification bundle (paper/paper_conjd.tex):

  - Theorem 1.1: Complete 100% pure-math resolution of Conjecture D for all
    min(e_1, e_2) <= 2 (and |e_1 - e_2| <= 2) and every N >= 5.
  - Theorem 1.2: Complete zero-SAT resolution of Conjecture D for e_2 = 3 and
    all N <= 17 (N in {12, 13, 14, 15, 16, 17}).
  - Theorem 1.3: First two e_2 = 4 theorems: complete zero-SAT resolution of
    Conjecture D at N = 14, (7, 4) (zero exceptions) and N = 15, (8, 4)
    (unique exception T_5[C_3^5], closed over F_16).
  - Corollary 1.4: Complete zero-SAT closure of Conjecture D for all N <= 15
    and resulting iocr(K_{l, m, N}) >= dim S(l, m, N) bounds (using
    Lemma 3.1, Corollary 3.1, and Theorem 3 of Schaefer and Stefankovic 2026).

Usage:
    python3 -B -O -W error run_all_conjd.py

Strictly verifies the SHA256SUMS manifest (requiring it to exist, be non-empty,
have zero duplicate entries, and match the exact 12-file bundle inventory) and
executes all 8 standalone pure-Python standard-library verifiers in logical
proof order under `sys.executable -B -O -W error` (zero SAT solvers, zero
third-party packages, zero assert statements, zero temporary files), checking
exit code 0 and zero stderr warnings on every verifier.
"""

import hashlib
import os
import subprocess
import sys
import time

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))

STEPS = [
    (
        "Prop 4.1",
        "N=12, (6, 3): 1-pair+1-peel, T_4[C_3^4] (corrob.)",
        "verifiers/verify_conjd_n12_63_pure.py",
    ),
    (
        "Prop 4.2",
        "N=13, (7, 3): odd-N bridge N_13, 0 exc. (corrob.)",
        "verifiers/verify_conjd_n13_73_pure.py",
    ),
    (
        "Prop 4.3",
        "N=14, (8, 3): zero-peel + F_16 cert T_5[C_3^4, T_2]",
        "verifiers/verify_conjd_n14_83_pure.py",
    ),
    (
        "Prop 4.4",
        "N=15, (9, 3): N_15 finite checks + F_16 T_5[C_3^5]",
        "verifiers/verify_conjd_n15_93_pure.py",
    ),
    (
        "Prop 4.5",
        "N=16, (10, 3): Dual-Engine A/B + F_16 T_6[C_3^5, T_1]",
        "verifiers/verify_conjd_n16_103_pure.py",
    ),
    (
        "Prop 4.6",
        "N=17, (11, 3): H_9 4+4+3+2, 4 classes + F_32 certs",
        "verifiers/verify_conjd_n17_113_pure.py",
    ),
    (
        "Thm 1.3(a)",
        "N=14, (7, 4): 3-scale (1,1) + 121 G-orbits (0 exc.)",
        "verifiers/verify_conjd_n14_74_pure.py",
    ),
    (
        "Prop 5.6",
        "N=15, (8, 4): 1-coal+1-peel 15->12 + F_16 T_5[C_3^5]",
        "verifiers/verify_conjd_n15_84_pure.py",
    ),
]

EXPECTED_FILES = frozenset(
    [
        "README.md",
        "run_all_conjd.py",
        "paper/paper_conjd.tex",
        "paper/paper_conjd.pdf",
    ]
    + [script for _, _, script in STEPS]
)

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
        f"[SHA256SUMS] Verified exact {sums_checked}/{len(EXPECTED_FILES)} bundle file digests OK.\n",
        flush=True,
    )

    results = []
    for idx, (label, desc, script) in enumerate(STEPS, 1):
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
        if proc.stderr.strip():
            print(proc.stderr, file=sys.stderr, flush=True)
            raise RuntimeError(f"Non-empty stderr / warning in {script}")

        last_line = ""
        for ln in reversed(proc.stdout.splitlines()):
            if ln.strip():
                last_line = ln.strip()
                break
        print(f"       -> PASS in {dt:.2f}s | {last_line}", flush=True)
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
    print("Conclusions (paper/paper_conjd.tex):", flush=True)
    print("  - Theorem 1.1: Conjecture D holds for all min(e_1, e_2) <= 2 and every N >= 5 (100% pure math).", flush=True)
    print("  - Theorem 1.2: Conjecture D holds for e_2 = 3 and all N <= 17 (zero SAT).", flush=True)
    print("  - Theorem 1.3: Conjecture D holds for N = 14, (7, 4) (0 exc.) and N = 15, (8, 4) (zero SAT).", flush=True)
    print("  - Corollary 1.4: Conjecture D holds completely for all N <= 15 (closing all N <= 15 for iocr).", flush=True)
    print("=" * 98, flush=True)


if __name__ == "__main__":
    main()
