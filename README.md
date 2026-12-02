# Unbalanced Tournament Detectors for Harborth's Conjecture (`harborth-conjd`)

**Author:** Thomas Schulze  
**Release:** `v1.0.0` (December 2026)

Self-contained zero-SAT verification bundle and standalone LaTeX preprint ([`paper/paper_conjd.pdf`](paper/paper_conjd.pdf) / [`paper/paper_conjd.tex`](paper/paper_conjd.tex)) resolving **Conjecture D** (non-degeneracy of the tournament-weighted bivariate bilinear form over $\mathbb{F}_2(w_1, \dots, w_N)$ and generically over $\mathbb{Q}(w_1, \dots, w_N)$) for **all** $e_2 \le 2$ ($N \ge 5$), **all** $e_2 = 3$ ($N \le 17$), and **all** bidegree boxes at $N \le 15$ — including the first two $e_2 = 4$ theorems at $N = 14, (7, 4)$ and $N = 15, (8, 4)$.

---

## Main Results

Let $L = (L_{p, q})$ be an arbitrary (not necessarily transitive) tournament on $V = \lbrace 1, \dots, N \rbrace$, let $w_1, \dots, w_N$ be algebraically independent over $\mathbb{F}_2$, and set $\lambda_p = \prod_{r \ne p}(w_p + w_r)^{-1}$. For integers $e_1, e_2 \ge 0$ with $e_1 + e_2 = N - 3$, consider the bilinear form on $\mathcal{P}_{e_1, e_2} = \mathrm{span}\lbrace X^i Y^j : 0 \le i \le e_1,\; 0 \le j \le e_2 \rbrace$:

```math
\mathcal{B}_{N, L}(f, g) := \sum_{\substack{p, q \in V \\ L_{p, q} = 1}} \lambda_p \lambda_q (w_p + w_q)\, f(w_p, w_q)\, g(w_q, w_p).
```

> **Theorem 1.1 (Complete Pure-Math Resolution for $e_2 \le 2$, All $N \ge 5$).**  
> For every integer $N \ge 5$, every pair $e_1, e_2 \ge 0$ with $e_1 + e_2 = N - 3$ satisfying $\min(e_1, e_2) \le 2$ or $|e_1 - e_2| \le 2$, and every $N$-tournament $L$, $\mathcal{B}_{N, L}$ is non-degenerate on $\mathcal{P}_{e_1, e_2}$ over $\mathbb{F}_2(w_1, \dots, w_N)$ (and generically over $\mathbb{Q}(w_1, \dots, w_N)$). The proof across all four residue classes $N \equiv 0, 1, 2, 3 \pmod 4$ is **100% pure mathematics with zero computer assistance**.

> **Theorem 1.2 (Complete Zero-SAT Resolution for $e_2 = 3$, All $N \le 17$).**  
> For every $N \in \lbrace 12, 13, 14, 15, 16, 17 \rbrace$ (and all $6 \le N \le 17$) and every $N$-tournament $L$, $\mathcal{B}_{N, L}$ is non-degenerate on $\mathcal{P}_{N - 6, 3}$ over $\mathbb{F}_2(w_1, \dots, w_N)$. The cases $N = 12, (6, 3)$ and $N = 13, (7, 3)$ are 100% pure mathematics; $N \in \lbrace 14, 15, 16, 17 \rbrace$ combine exact peel/coalesce, telescoping odd-$N$ borders, dual-engine $(2, 2)$ zero-$\delta$ factorizations, and Edmonds `4+4+3+2=13` matroid-union packings with exact exceptional-class classifications ($T_5[C_3^4, T_2]$, $T_5[C_3^5]$, $T_6[C_3^5, T_1]$, and the exact four $H_9$-free classes $E_1, E_2, E_3, E_4$ at $N = 17$) and explicit $\mathbb{F}_{16}$/$\mathbb{F}_{32}$ matrix-inverse witnesses.

> **Theorem 1.3 (First Two $e_2 = 4$ Theorems: Zero-SAT Closure of $N = 14, (7, 4)$ and $N = 15, (8, 4)$).**  
> 1. For every $14$-tournament $L$, $\mathcal{B}_{14, L}$ is non-degenerate on $\mathcal{P}_{7, 4}$ over $\mathbb{F}_2(w_1, \dots, w_{14})$ with **zero** exceptional switching classes, proved via a three-scale simultaneous $(1, 1)$ coalescing factorization (annihilating $D_{12}$ unconditionally at $O(s^2)$), an exact $4$-case residue criterion, and a Burnside-verified $121$-orbit elimination ($23{,}232 / 192 = 121$) under $G = \mathbb{F}_2^3 \rtimes S_4$.  
> 2. For every $15$-tournament $L$, $\mathcal{B}_{15, L}$ is non-degenerate on $\mathcal{P}_{8, 4}$ over $\mathbb{F}_2(w_1, \dots, w_{15})$, proved via an exact `1-coalesce + 1-peel` reduction $N = 15 \to 12$ onto $H_7$ and $B^{(3)}_{12}|_{\mathcal{P}_{5, 2}}$, direct reuse of the $N = 15$ unique-exception classification ($T_5[C_3^5]$), and a single explicit $\mathbb{F}_{16}$ certificate $B \cdot B^{-1} = I_{32}$.

> **Corollary 1.4 (Complete Closure of All $N \le 15$ & Crossing-Number Lower Bounds).**  
> Conjecture D holds completely for every $3 \le N \le 15$ and all $e_1 + e_2 = N - 3$ (zero SAT). Building self-containedly on Lemma 3.1, Corollary 3.1, and Theorem 3 of Schaefer and Štefankovič (2026, `arXiv:2611.21516v1`), the tripartite polynomial space $S(l, m, N)$ defined in Section 6 of [`paper/paper_conjd.pdf`](paper/paper_conjd.pdf) yields the full algebraic lower bound
>
> ```math
> \mathrm{iocr}(K_{l, m, N}) \ge \dim S(l, m, N)
> ```
>
> for **every** $1 \le N \le 15$ and **all** $l, m \ge 1$; for **every** $N \ge 7$, all $l \in \lbrace 1, 2, 3, 4 \rbrace \cup \lbrace N - 5, \dots, N - 1 \rbrace \cup \mathbb{Z}_{\ge N}$ (plus $l = 5$ for odd $N \ge 7$), and all $m \ge 1$; for $N = 16$ with all $l \notin \lbrace 5, 6, 7, 8 \rbrace$; and for $N = 17$ with all $l \notin \lbrace 6, 7, 8, 9 \rbrace$.

---

## Reproducing All Computational Certificates in One Command

Requirements: **Python 3.10+ standard library only** (zero SAT solvers, zero `numpy`/`scipy`, no third-party packages or compiled extensions, zero `assert` statements, zero temporary files).

```bash
python3 -B -O -W error run_all_conjd.py
```

This strictly verifies the `SHA256SUMS` integrity manifest (requiring it to exist, be non-empty, have zero duplicate entries, and match the exact 12-file bundle inventory) and runs all **8** standalone verifiers under `python3 -B -O -W error`, checking exit code `0` and zero stderr warnings on every step.

---

## Repository Structure

```text
harborth-conjd/
├── paper/
│   ├── paper_conjd.tex        # Standalone LaTeX manuscript (33 pages)
│   └── paper_conjd.pdf        # Compiled PDF manuscript
├── verifiers/
│   ├── verify_conjd_n12_63_pure.py
│   ├── verify_conjd_n13_73_pure.py
│   ├── verify_conjd_n14_83_pure.py
│   ├── verify_conjd_n15_93_pure.py
│   ├── verify_conjd_n16_103_pure.py
│   ├── verify_conjd_n17_113_pure.py
│   ├── verify_conjd_n14_74_pure.py
│   └── verify_conjd_n15_84_pure.py
├── run_all_conjd.py           # Master runner: verifies SHA256SUMS and runs all 8 verifiers
├── SHA256SUMS                 # SHA-256 manifest for all 12 other files in the bundle
└── README.md
```

---

## Theorem-to-Script Verification Map

All proposition and theorem numbers match [`paper/paper_conjd.tex`](paper/paper_conjd.tex) and [`run_all_conjd.py`](run_all_conjd.py) identically.

| # | Paper Reference | Target Box | Role in Proof | Verifier Script | Key Certified Checks |
|---:|---|---|---|---|---|
| 1 | Prop. 4.1 | `N = 12, (6, 3)` | Corroboration (100% pure math) | [`verify_conjd_n12_63_pure.py`](verifiers/verify_conjd_n12_63_pure.py) | Exact Laurent $\tau, z, \varepsilon^{-7}$; Case 2; $T_4[C_3^4]$ $D = 0$ witness |
| 2 | Prop. 4.2 | `N = 13, (7, 3)` | Corroboration (100% pure math) | [`verify_conjd_n13_73_pure.py`](verifiers/verify_conjd_n13_73_pure.py) | Odd-$N$ bridge $\mathcal{N}_{13}$; $\varepsilon^{-8}, \tau^4, z^{32}$; all 7 HL poles |
| 3 | Prop. 4.3 | `N = 14, (8, 3)` | **Proof** ($\mathbb{F}_{16}$ cert) + corrob. | [`verify_conjd_n14_83_pure.py`](verifiers/verify_conjd_n14_83_pure.py) | Exact Seidel inv.; $T_5[C_3^4, T_2]$ $\det B = \alpha$, $B B^{-1} = I_{24}$ |
| 4 | Prop. 4.4 | `N = 15, (9, 3)` | **Proof** (finite checks + $\mathbb{F}_{16}$) | [`verify_conjd_n15_93_pure.py`](verifiers/verify_conjd_n15_93_pure.py) | Telescoping $\mathcal{N}_{15}$; Case 2 checks; $T_5[C_3^5]$ $\mathcal{N}\mathcal{N}^{-1} = I_{28}$ |
| 5 | Prop. 4.5 | `N = 16, (10, 3)` | **Proof** (finite checks + $\mathbb{F}_{16}$) | [`verify_conjd_n16_103_pure.py`](verifiers/verify_conjd_n16_103_pure.py) | Dual-Engine A/B; $16{,}384$ + 13 partitions; $T_6[C_3^5, T_1]$ $B B^{-1} = I_{30}$ |
| 6 | Prop. 4.6 | `N = 17, (11, 3)` | **Proof** (finite checks + $\mathbb{F}_{32}$) | [`verify_conjd_n17_113_pure.py`](verifiers/verify_conjd_n17_113_pure.py) | $H_9$ `4+4+3+2`, 18 parts $\to$ 4 classes $E_1$--$E_4$; $\mathcal{N}\mathcal{N}^{-1} = I_{34}$ |
| 7 | Thm. 1.3(a) | `N = 14, (7, 4)` | **Proof** (121-orbit + $k_4^* \le 4$) | [`verify_conjd_n14_74_pure.py`](verifiers/verify_conjd_n14_74_pure.py) | Three-scale $(1, 1)$; Burnside $23{,}232 / 192 = 121$; $0$ survivors |
| 8 | Prop. 5.6 | `N = 15, (8, 4)` | **Proof** ($\mathbb{F}_{16}$ cert) + corrob. | [`verify_conjd_n15_84_pure.py`](verifiers/verify_conjd_n15_84_pure.py) | `1-coal+1-peel` $15 \to 12$ Laurent; $T_5[C_3^5]$ $\det B = \mathtt{0xf}$, $B B^{-1} = I_{32}$ |

---

## Scope, Dependencies, & AI-Assistance Disclosure

- **Self-contained algebraic theorems:** Theorems 1.1, 1.2, and 1.3 (and Corollary 1.4(a)) are self-contained algebraic theorems over $\mathbb{F}_2(w_1, \dots, w_N)$ (citing the balanced base case $|e_1 - e_2| \le 1$ from Schaefer and Štefankovič 2026, Theorem 3, and the symmetric-space lemmas from Lemmas 6.2 and 6.4). The independent odd crossing number bounds in Corollary 1.4(b) are proved self-containedly in Section 6 from the characteristic-$2$ crossing-parity pairing (Schaefer and Štefankovič 2026, `arXiv:2611.21516v1`, Lemma 3.1 and Corollary 3.1) and Theorem 3.
- **Exact arithmetic only:** Every computational step uses exact integer and finite-field ($\mathbb{F}_{16}, \mathbb{F}_{32}, \mathbb{F}_{2^{16}}$) arithmetic in pure standard-library Python with strict precision-tracking Laurent series and zero SAT solvers.
- **Origin & referee status:** This manuscript and its accompanying verification suite were developed with AI assistance and independently checked by an automated referee; **no human mathematician has refereed this manuscript yet**. Independent human inspection of both the paper and the standalone verification scripts is warmly encouraged.
