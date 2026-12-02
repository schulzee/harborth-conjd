# Unbalanced Tournament Detectors for Harborth's Conjecture (`harborth-conjd`)

**Author:** Thomas Schulze  
**Release:** `v2.0.0` (December 2026)

Self-contained zero-SAT verification bundle and standalone LaTeX preprint ([`paper/paper_conjd.pdf`](paper/paper_conjd.pdf) / [`paper/paper_conjd.tex`](paper/paper_conjd.tex)) resolving **Conjecture D** (non-degeneracy of the tournament-weighted bivariate bilinear form over $\mathbb{F}_2(w_1, \dots, w_N)$ and generically over $\mathbb{Q}(w_1, \dots, w_N)$) for **all** $e_2 \le 2$ ($N \ge 5$), **all** $e_2 = 3$ ($N \le 20$), **all** bidegree boxes at $N \le 15$, and higher unbalanced boxes including $N = 17, (10, 4)$ ($7/8$ boxes at $N = 17$) and the **first unbalanced $e_2 = 5$ theorem** at $N = 18, (10, 5)$ ($6/8$ boxes at $N = 18$).

---

## Main Results

Let $L = (L_{p, q})$ be an arbitrary (not necessarily transitive) tournament on $V = \lbrace 1, \dots, N \rbrace$, let $w_1, \dots, w_N$ be algebraically independent over $\mathbb{F}_2$, and set $\lambda_p = \prod_{r \ne p}(w_p + w_r)^{-1}$. For integers $e_1, e_2 \ge 0$ with $e_1 + e_2 = N - 3$, consider the bilinear form on $\mathcal{P}_{e_1, e_2} = \mathrm{span}\lbrace X^i Y^j : 0 \le i \le e_1,\; 0 \le j \le e_2 \rbrace$:

```math
\mathcal{B}_{N, L}(f, g) := \sum_{\substack{p, q \in V \\ L_{p, q} = 1}} \lambda_p \lambda_q (w_p + w_q)\, f(w_p, w_q)\, g(w_q, w_p).
```

> **Theorem 1.1 (Complete Pure-Math Resolution for $e_2 \le 2$, All $N \ge 5$).**  
> For every integer $N \ge 5$, every pair $e_1, e_2 \ge 0$ with $e_1 + e_2 = N - 3$ satisfying $\min(e_1, e_2) \le 2$ or $|e_1 - e_2| \le 2$, and every $N$-tournament $L$, $\mathcal{B}_{N, L}$ is non-degenerate on $\mathcal{P}_{e_1, e_2}$ over $\mathbb{F}_2(w_1, \dots, w_N)$ (and generically over $\mathbb{Q}(w_1, \dots, w_N)$). The proof across all four residue classes $N \equiv 0, 1, 2, 3 \pmod 4$ is **100% pure mathematics with zero computer assistance**.

> **Theorem 1.2 (Complete Zero-SAT Resolution for $e_2 = 3$, All $N \le 20$).**  
> For every $N \in \lbrace 12, 13, 14, 15, 16, 17, 18, 19, 20 \rbrace$ (and all $6 \le N \le 20$) and every $N$-tournament $L$, $\mathcal{B}_{N, L}$ is non-degenerate on $\mathcal{P}_{N - 6, 3}$ over $\mathbb{F}_2(w_1, \dots, w_N)$:
> - $N = 12, (6, 3)$ and $N = 13, (7, 3)$ are 100% pure mathematics;
> - $N \in \lbrace 14, 15, 16, 17 \rbrace$ combine exact peel/coalesce, telescoping odd-$N$ borders, dual-engine $(2, 2)$ zero-$\delta$ factorizations, and Edmonds `4+4+3+2=13` matroid-union packings with exact exceptional-class classifications ($T_5[C_3^4, T_2]$, $T_5[C_3^5]$, $T_6[C_3^5, T_1]$, and the exact four $H_9$-free classes $E_1$--$E_4$ at $N = 17$) and explicit $\mathbb{F}_{16}$/$\mathbb{F}_{32}$ inverse witnesses;
> - **`N = 18, (12, 3)` (new in `v2.0.0`):** Zero-peel `3-coalesce` $18 \to 14$ onto $H_9^{(14)}$ ($M_{\mathrm{aff}}(\mathbb{F}_2^3)^{\vee 3}$, `321 / 1,012` winning $G_{192}$-orbits), exhaustive Case 1 (`222` leaves) + Case 2 (`145` orbits, `181` leaves), and direct every-leaf **`403 / 403`** $\mathbb{F}_{32}$ $B \cdot B^{-1} = I_{36}$ certification;
> - **`N = 19, (13, 3)` (new in `v2.0.0`):** Bordered $40 \times 40$ zero-peel `3-coalesce` telescoping $19 \to 15$ onto $H_{10}^{(15)}$ ($M_{\mathrm{aff}}^{\vee 3} \vee M_{T_{k_0}}$, `467 / 1,397` winning $G_{192}$-orbits), exhaustive Case 1 (`61` canonical $18$-classes $\to$ `166` leaves) + Case 2 (`85` orbits $\to$ **`0` leaves!**), and direct every-leaf **`166 / 166`** $\mathbb{F}_{32}$ $\mathcal{N} \cdot \mathcal{N}^{-1} = I_{40}$ certification;
> - **`N = 20, (14, 3)` (new in `v2.0.0`):** Unbordered $42 \times 42$ two-scale `3-coalesce + 1-peel` $20 \to 15$ onto $H_{11}^{(15)}$ ($M_{\mathrm{aff}(\mathbb{F}_2^4)}^{\vee 2} \vee M_{\mathrm{aff}(\mathbb{F}_2^3)}$, $B_1(5) + B_2(5) + B_3(4) + \lbrace u_* \rbrace$), exhaustive Case 1 (`9` canonical $19$-classes $\to$ `3,621` leaves) + Case 2 (`829` ranked orbits $\to$ `17,223` leaves), and direct every-leaf **`20,844 / 20,844`** $\mathbb{F}_{32}$ $B \cdot B^{-1} = I_{42}$ certification.

> **Theorem 1.3 (Higher Unbalanced Boxes $e_2 \in \lbrace 4, 5 \rbrace$: Zero-SAT Closure of $N = 14, (7, 4)$, $N = 15, (8, 4)$, $N = 17, (10, 4)$, and $N = 18, (10, 5)$).**  
> 1. **`N = 14, (7, 4)`:** Zero exceptional switching classes via three-scale simultaneous $(1, 1)$ coalescing, exact $4$-case residue criterion, and Burnside-verified $121$-orbit elimination ($23{,}232 / 192 = 121$).  
> 2. **`N = 15, (8, 4)`:** Exact `1-coalesce + 1-peel` reduction $15 \to 12$ onto $H_7$ and $B^{(3)}_{12}|_{\mathcal{P}_{5, 2}}$, reusing $T_5[C_3^5]$ and a single $\mathbb{F}_{16}$ witness $B \cdot B^{-1} = I_{32}$.  
> 3. **`N = 17, (10, 4)` (new in `v2.0.0`):** Zero-peel `2-coalesce` $17 \to 14$ onto $H_8$ ($12 / 47$ partitions of $14$) and $B^{(3)}_{14}|_{\mathcal{P}_{7, 2}}$, exhaustive Case 1 (`195` leaves) + Case 2 (`6` boundary partitions, `2,334` leaves), and direct every-leaf **`2,529 / 2,529`** $\mathbb{F}_{32}$ $B \cdot B^{-1} = I_{40}$ certification.  
> 4. **`N = 18, (10, 5)` — First Unbalanced $e_2 = 5$ Theorem (new in `v2.0.0`):** Two-scale `1-coalesce + 1-peel` $18 \to 15$ onto $H_9$ ($12 / 54$ partitions of $15$) and $B^{(3)}_{15}|_{\mathcal{P}_{7, 3}}$, exhaustive Case 1 (`28` canonical $17$-classes $\to$ `180` leaves) + Case 2 (`4` ranked boundary partitions, `2,906` leaves), and direct every-leaf **`3,086 / 3,086`** $\mathbb{F}_{32}$ $B \cdot B^{-1} = I_{50}$ certification.

> **Corollary 1.4 (Complete Closure of All $N \le 15$, Upgraded $N = 16\text{--}20$ Coverage, & Crossing-Number Bounds).**  
> Building self-containedly on Lemma 3.1, Corollary 3.1, and Theorem 3 of Schaefer and Štefankovič (2026, `arXiv:2611.21516v1`), the tripartite polynomial space $S(l, m, N)$ defined in Section 6 of [`paper/paper_conjd.pdf`](paper/paper_conjd.pdf) yields $\mathrm{iocr}(K_{l, m, N}) \ge \dim S(l, m, N)$ for all $m \ge 1$ and:
>
> | $N$ | Closed / Total Boxes (up to dual) | Remaining Open Boxes | Open $l$ for $\mathrm{iocr}(K_{l, m, N}) \ge \dim S(l, m, N)$ |
> |---:|---|---|---|
> | $5\text{--}15$ | **100%** (all boxes) | None | **None** (all $l \ge 1$) |
> | $16$ | $5/7$ | $(9, 4), (8, 5)$ | $l \in \lbrace 5, 6, 7, 8 \rbrace$ |
> | $17$ | **$7/8$** | $(9, 5)$ only | $l \in \lbrace 6, 7 \rbrace$ only (newly closed $l \in \lbrace 8, 9 \rbrace$) |
> | $18$ | **$6/8$** | $(11, 4), (9, 6)$ | $l \in \lbrace 5, 6, 8, 9, 10 \rbrace$ (newly closed $l \in \lbrace 7, 11, 12 \rbrace$) |
> | $19$ | **$6/9$** | $(12, 4), (11, 5), (10, 6)$ | $l \in \lbrace 6, 7, 8, 9, 10, 11 \rbrace$ (newly closed $l \in \lbrace 12, 13 \rbrace$) |
> | $20$ | **$5/9$** | $(13, 4), (12, 5), (11, 6), (10, 7)$ | $l \in \lbrace 5, \dots, 12 \rbrace$ (newly closed $l \in \lbrace 13, 14 \rbrace$) |
> | $\ge 7$ (all $N$) | $\min(e_1, e_2) \le 2$ & $\|e_1 - e_2\| \le 2$ | — | All $l \in \lbrace 1..4, N{-}5..N{-}1 \rbrace \cup \mathbb{Z}_{\ge N}$ (+ $l{=}5$ for odd $N$) closed |

---

## Reproducing All Computational Certificates in One Command

Requirements: **Python 3.10+ standard library only** (zero SAT solvers, zero `numpy`/`scipy`, no third-party packages or compiled extensions, zero `assert` statements, zero temporary files).

```bash
python3 -B -O -W error run_all_conjd.py
```

This strictly verifies the `SHA256SUMS` integrity manifest (failing closed if missing, empty, duplicated, or mismatched against the exact 17-file bundle inventory) and runs all **13** standalone verifiers under `python3 -B -O -W error`, checking exit code `0`, zero stderr warnings, and an explicit completion PASS banner on every step.

---

## Repository Structure

```text
harborth-conjd/
├── paper/
│   ├── paper_conjd.tex        # Standalone LaTeX manuscript
│   └── paper_conjd.pdf        # Compiled PDF manuscript
├── verifiers/                 # 13 standalone pure-stdlib zero-SAT verifiers
│   ├── verify_conjd_n12_63_pure.py
│   ├── verify_conjd_n13_73_pure.py
│   ├── verify_conjd_n14_83_pure.py
│   ├── verify_conjd_n15_93_pure.py
│   ├── verify_conjd_n16_103_pure.py
│   ├── verify_conjd_n17_113_pure.py
│   ├── verify_conjd_n18_123_pure.py
│   ├── verify_conjd_n19_133_pure.py
│   ├── verify_conjd_n20_143_pure.py
│   ├── verify_conjd_n14_74_pure.py
│   ├── verify_conjd_n15_84_pure.py
│   ├── verify_conjd_n17_104_pure.py
│   └── verify_conjd_n18_105_pure.py
├── run_all_conjd.py           # Master runner: verifies SHA256SUMS and runs all 13 verifiers
├── SHA256SUMS                 # SHA-256 manifest for all 17 other files in the bundle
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
| 7 | Prop. 4.7 | `N = 18, (12, 3)` | **Proof** (finite checks + $\mathbb{F}_{32}$) | [`verify_conjd_n18_123_pure.py`](verifiers/verify_conjd_n18_123_pure.py) | $H_9^{(14)}$ (`321/1,012`), 145 orbs; **403/403** $B B^{-1} = I_{36}$ |
| 8 | Prop. 4.8 | `N = 19, (13, 3)` | **Proof** (finite checks + $\mathbb{F}_{32}$) | [`verify_conjd_n19_133_pure.py`](verifiers/verify_conjd_n19_133_pure.py) | $H_{10}^{(15)}$ (`467/1,397`), 85 orbs (`0` C2); **166/166** $\mathcal{N}\mathcal{N}^{-1} = I_{40}$ |
| 9 | Prop. 4.9 | `N = 20, (14, 3)` | **Proof** (finite checks + $\mathbb{F}_{32}$) | [`verify_conjd_n20_143_pure.py`](verifiers/verify_conjd_n20_143_pure.py) | $H_{11}^{(15)}$, 829 orbs; **20,844/20,844** $B B^{-1} = I_{42}$ |
| 10 | Thm. 1.3(a) | `N = 14, (7, 4)` | **Proof** (121-orbit + $k_4^* \le 4$) | [`verify_conjd_n14_74_pure.py`](verifiers/verify_conjd_n14_74_pure.py) | Three-scale $(1, 1)$; Burnside $23{,}232 / 192 = 121$; $0$ survivors |
| 11 | Prop. 5.6 | `N = 15, (8, 4)` | **Proof** ($\mathbb{F}_{16}$ cert) + corrob. | [`verify_conjd_n15_84_pure.py`](verifiers/verify_conjd_n15_84_pure.py) | `1-coal+1-peel` $15 \to 12$ Laurent; $T_5[C_3^5]$ $\det B = \mathtt{0xf}$, $B B^{-1} = I_{32}$ |
| 12 | Prop. 5.7 | `N = 17, (10, 4)` | **Proof** (finite checks + $\mathbb{F}_{32}$) | [`verify_conjd_n17_104_pure.py`](verifiers/verify_conjd_n17_104_pure.py) | $H_8$ (`12/47`), 6 boundary parts; **2,529/2,529** $B B^{-1} = I_{40}$ |
| 13 | Prop. 5.8 | `N = 18, (10, 5)` | **Proof** (finite checks + $\mathbb{F}_{32}$) | [`verify_conjd_n18_105_pure.py`](verifiers/verify_conjd_n18_105_pure.py) | $H_9$ (`12/54`), 4 boundary parts; **3,086/3,086** $B B^{-1} = I_{50}$ |

---

## Scope, Dependencies, & AI-Assistance Disclosure

- **Algebraic theorems and stated dependencies:** Theorems 1.1, 1.2, and 1.3 (and Corollary 1.4(a)) are algebraic theorems over $\mathbb{F}_2(w_1, \dots, w_N)$ that are self-contained relative to the cited balanced base case $|e_1 - e_2| \le 1$ (Schaefer and Štefankovič 2026, `arXiv:2611.21516v1`, Theorem 3), the symmetric-space lemmas (Lemmas 6.2 and 6.4), Edmonds' matroid-union theorem, and Rédei's theorem. The independent odd crossing number bounds in Corollary 1.4(b) follow directly in Section 6 from our unbalanced detector theorems together with the characteristic-$2$ crossing-parity pairing (Lemma 3.1 and Corollary 3.1) and Theorem 3 of Schaefer and Štefankovič (2026).
- **Exact arithmetic only:** Every computational step uses exact integer and finite-field ($\mathbb{F}_{16}, \mathbb{F}_{32}, \mathbb{F}_{2^{16}}$) arithmetic in pure standard-library Python with strict precision-tracking Laurent series and zero SAT solvers.
- **Origin & referee status:** This manuscript and its accompanying verification suite were developed with AI assistance and independently checked by an automated referee; **no human mathematician has refereed this manuscript yet**. Independent human inspection of both the paper and the standalone verification scripts is warmly encouraged.
