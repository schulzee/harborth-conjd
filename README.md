# Unbalanced Tournament Detectors for Harborth's Conjecture (`harborth-conjd` v6.0.0)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24775759.svg)](https://doi.org/10.5281/zenodo.24775759)
[![Latest Release](https://img.shields.io/github/v/release/schulzee/harborth-conjd)](https://github.com/schulzee/harborth-conjd/releases/latest)

**Author:** Thomas Schulze · **Release:** `v6.0.0` (`2026-12-09`) · **Research Program Hub:** [`schulzee/harborth-research`](https://github.com/schulzee/harborth-research)

Standalone zero-SAT verification bundle and LaTeX preprint ([`paper/paper_conjd.pdf`](paper/paper_conjd.pdf) / [`paper/paper_conjd.tex`](paper/paper_conjd.tex), 78 pp.) resolving **Conjecture D** (non-degeneracy of the tournament-weighted bivariate bilinear form over $\mathbb{F}_2(w_1, \dots, w_N)$ and generically over $\mathbb{Q}(w_1, \dots, w_N)$) for **all** $e_2 \le 2$ ($N \ge 5$), **all** $e_2 \in \{3, 4\}$ through **$N = 21$ with zero gaps**, **all** bidegree boxes at **$N \le 15$ and $N = 17$**, plus $e_2 = 5$ closures at $N = 17, 18$, pure-algebraic multi-target reduction engines for $N = 16, (8, 5)$, the exact $l = 2$ specialization proving **Harborth's conjecture for all $K_{2,m,N}$**, universal transitive local detectors with **self-contained classical $\mathrm{cr}(K_{l,m,N}) \ge \dim S(l,m,N)$ across all boxes without `[SS]` Theorem 3** (Section 6), universal zero-bulk $(e_2 + 3)$ pole coalescing and two-target engines (Section 7), and **(NEW in v6.0.0)** two 100% pure-mathematics infinite-family breakthroughs: **(i)** unconditional $e_2 = 3$ closure of **every arbitrary-quotient 3-module blowup $Q[M_1, \dots, M_{2m}]$ for all $m \ge 2$ ($N = 6m \to \infty$)** (Theorem 1.8, Section 8), and **(ii)** the **first unconditional all $e_2 \ge 1$ infinite-family resolution of Conjecture D** ($e_2 = 1, 2, 3, 4, 5, \dots \to \infty$) for **every arbitrary $(e_2 + 3)$ vertex module $M_0$** and every unipotent-pencil quotient $Q$ including $T_{2^k}$ for all $k \ge 1$ (Theorem 1.9, Section 9).

---

## Main Results (`paper/paper_conjd.pdf`)

1. **Theorem 1.1 (100% Pure Mathematics — All $e_2 \le 2$ and All $N \ge 5$):**
   For every $N \ge 5$, every $e_1, e_2 \ge 0$ with $e_1 + e_2 = N - 3$ and $\min(e_1, e_2) \le 2$ (or $|e_1 - e_2| \le 2$), and every tournament $L$ on $N$ vertices, the bilinear form $\mathcal{B}_{N, L}$ is non-degenerate on $\mathcal{P}_{e_1, e_2}$ over $\mathbb{F}_2(w_1, \dots, w_N)$ (and generically over $\mathbb{Q}(w_1, \dots, w_N)$). Zero computer assistance is used across all four residue classes $N \equiv 0, 1, 2, 3 \pmod 4$.

2. **Theorem 1.2 (Complete Zero-SAT Resolution of $e_2 = 3$ for All $N \le 21$):**
   For every $N \in \{12, 13, 14, 15, 16, 17, 18, 19, 20, 21\}$ and every tournament $L$ on $N$ vertices, $\mathcal{B}_{N, L}$ is non-degenerate on $\mathcal{P}_{N - 6, 3}$ (and $\mathcal{P}_{3, N - 6}$).
   - **$N = 12, (6, 3)$ and $N = 13, (7, 3)$:** 100% pure-mathematics proofs (corroborated computationally).
   - **$N = 14, (8, 3)$ through $N = 17, (11, 3)$:** Exact algebraic reductions plus zero-SAT boundary classifications and explicit $\mathbb{F}_{16}/\mathbb{F}_{32}$ inverse witnesses ($I_{24}, I_{28}, I_{30}$, and $4$ classes $I_{34}$).
   - **$N = 18, (12, 3)$:** Zero-peel `3-coalesce` $18 \to 14$, Edmonds $M_{\mathrm{aff}}(\mathbb{F}_2^3)^{\vee 3}$ ($321/1{,}012$ $G_{192}$ orbits), $145$ boundary orbits, and direct every-leaf $\mathbb{F}_{32}$ certification $B B^{-1} = I_{36}$ on all **$403 / 403$** leaves.
   - **$N = 19, (13, 3)$:** Bordered $40 \times 40$ zero-peel `3-coalesce` $19 \to 15$, Edmonds $M_{\mathrm{aff}}^{\vee 3} \vee M_{T_{k_0}}$ ($467/1{,}397$ orbits), **zero** Case-2 leaves across all $85$ boundary orbits, and direct every-leaf $\mathbb{F}_{32}$ certification $\mathcal{N}\mathcal{N}^{-1} = I_{40}$ on all **$166 / 166$** leaves.
   - **$N = 20, (14, 3)$:** Unbordered $42 \times 42$ two-scale `3-coalesce + 1-peel` $20 \to 15$, Edmonds $M_{\mathrm{aff}(\mathbb{F}_2^4)}^{\vee 2} \vee M_{\mathrm{aff}(\mathbb{F}_2^3)}$, $829$ ranked boundary orbits, and direct every-leaf $\mathbb{F}_{32}$ certification $B B^{-1} = I_{42}$ on all **$20{,}844 / 20{,}844$** leaves.
   - **$N = 21, (15, 3)$ (extends $e_2 = 3$ through $N = 21$ with zero gaps):** Dual bordered engines — Engine A ($46 \times 46$ single-bordered $\mathcal{N}^{(1)}_{21, L}$, two-scale `3-coalesce + 1-peel` $21 \to 16$ with zero-slack Edmonds $M_{\mathrm{aff}(\mathbb{F}_2^4)}^{\vee 2} \vee M_{\mathrm{aff}(\mathbb{F}_2^3)} \vee M_{T_1}$ across $30 = 5 \times 6$ $S_5$ roles) and Engine B ($48 \times 48$ triple-bordered $\mathcal{N}^{(g_1, g_2, g_3)}_{21, L}$, zero-peel `3-coalesce` $21 \to 17$ with pure $G_{192}$ invariant $M_{\mathrm{aff}(\mathbb{F}_2^3)}^{\vee 4}$, $566/862$ capped orbits) — zero-vertex-deletion split against $N = 21, (14, 4)$ ($200$ ranked Case-2 orbits, $1{,}180{,}493$ MRV nodes), and direct every-leaf $\mathbb{F}_{32}$ certification $\mathcal{N}^{(1)}(\mathcal{N}^{(1)})^{-1} = I_{46}$ on an overinclusive cover of all **$7{,}268 / 7{,}268$** search records ($4{,}857$ Case 1 + $2{,}411$ Case 2).

3. **Theorem 1.3 & Proposition 5.15 (Complete Zero-SAT Resolution of $e_2 = 4$ Through $N = 21$ and $e_2 = 5$ Advances):**
   - **(a) $N = 14, (7, 4)$:** Three-scale $(1, 1)$ reduction + 121-orbit Burnside/zero-SAT covering (**zero** exceptional classes).
   - **(b) $N = 15, (8, 4)$:** Exact `1-coalesce + 1-peel` reduction $15 \to 12$ + single explicit $\mathbb{F}_{16}$ witness ($B B^{-1} = I_{32}$).
   - **(c) $N = 17, (10, 4)$:** Zero-peel `2-coalesce` $17 \to 14$, 4-rainbow-triple criterion ($12/47$ partitions), $6$ boundary partitions, and direct every-leaf $\mathbb{F}_{32}$ certification $B B^{-1} = I_{40}$ on all **$2{,}529 / 2{,}529$** leaves.
   - **(d) $N = 18, (10, 5)$ (first unbalanced $e_2 = 5$ theorem):** Two-scale `1-coalesce + 1-peel` $18 \to 15$, $U_3$ plus 4-rainbow-triple criterion ($12/54$ partitions), $4$ ranked boundary partitions, and direct every-leaf $\mathbb{F}_{32}$ certification $B B^{-1} = I_{50}$ on all **$3{,}086 / 3{,}086$** leaves.
   - **(e) $N = 16, (9, 4)$:** Weight-dependent $38 \times 38$ double-bordered `1-coalesce + 1-peel` $16 \to 13$, 3-rainbow-triple plus $U_4$ criterion ($9/39$ partitions), $4$ boundary partitions ($1{,}487$ MRV nodes), and direct every-leaf $\mathbb{F}_{32}$ certification $B B^{-1} = I_{36}$ on all **$67 / 67$** leaves.
   - **(f) $N = 17, (9, 5)$ (completing all of $N = 17$):** Dual pure-algebra engines (zero-coalescing `1-source-peel + equal-scale 2-peel` $17 \to 14$ on $\mathcal{N}^{(X^9 Y^4)}$ and `zero-corner 3-target (1, 1, 1) + 1-peel` $17 \to 10$ on $\mathcal{N}^{(1)}$), $10$ ranked boundary partitions ($834{,}014$ MRV nodes), and direct every-leaf $\mathbb{F}_{32}$ certification $\mathcal{N}^{(1)}(\mathcal{N}^{(1)})^{-1} = I_{46}$ on all **$5{,}727 / 5{,}727$** dual-uncovered leaves.
   - **(g) $N = 18, (11, 4)$ (closing all $e_2 \le 4$ at $N = 18$):** Weight-dependent $46 \times 46$ double-bordered zero-peel `2-coalesce` $18 \to 15$, $S_4$ invariant $H_9$ criterion ($12/54$ partitions), and direct every-leaf $\mathbb{F}_{32}$ certification $B B^{-1} = I_{44}$ on all **$3{,}086 / 3{,}086$** leaves (leaving only $(9, 6)$ open at $N = 18$).
   - **(h) $N = 20, (13, 4)$ (first $e_2 = 4$ theorem at $N = 20$):** Unbordered $52 \times 52$ single-scale `2-coalesce + 1-peel` $20 \to 16$, Edmonds $M_{\mathrm{aff}(\mathbb{F}_2^3)}^{\vee 3} \vee M_{\mathrm{aff}(\mathbb{F}_2^2)}$ ($518/1{,}955$ $P_{\mathrm{aff}}$ orbits), $238$ ranked boundary orbits ($104{,}390$ MRV nodes), and direct every-leaf $\mathbb{F}_{32}$ certification $B B^{-1} = I_{52}$ on all **$651 / 651$** leaves.
   - **(i) $N = 21, (14, 4)$ (first non-trivial $N = 21$ Conjecture D theorem):** Dual $56 \times 56$ / weight-dependent $58 \times 58$ double-bordered single-scale `2-coalesce + 1-peel` $21 \to 17$, zero-slack Edmonds $M_{\mathrm{aff}(\mathbb{F}_2^3)}^{\vee 3} \vee M_{\mathrm{aff}(\mathbb{F}_2^2)} \vee M_{T_1}$ ($766/862$ capped $G_{192}$ orbits), $278$ ranked $\max = 6$ boundary orbits ($460{,}110$ MRV nodes), and direct every-leaf $\mathbb{F}_{32}$ certification $B B^{-1} = I_{56}$ on all **$4{,}857 / 4{,}857$** leaves.
   - **(j) $N = 19, (12, 4)$ (completes ALL $e_2 = 4$ through $N = 21$ with zero gaps):** Dual $50 \times 50$ weight-dependent double-bordered engines — Engine A (`2-coalesce + 1-peel` $19 \to 15$, zero-slack Edmonds $M_{\mathrm{aff}(\mathbb{F}_2^3)}^{\vee 3} \vee M_{\mathrm{aff}(\mathbb{F}_2^2)}$, $234/315$ $P_{\mathrm{aff}}$ orbits) and Engine B (zero-peel `2-coalesce` $19 \to 16$, $S_4$ invariant $H_{10}^{(5, 5)}$, $10/64$ partitions) — zero-vertex-deletion split against $N = 19, (13, 3)$ ($118/189$ orbits dead at $Q$ + $71$ live orbits, $42{,}043$ MRV nodes), and direct every-leaf $\mathbb{F}_{32}$ certification $B B^{-1} = I_{48}$ on an overinclusive cover of all **$1{,}960 / 1{,}960$** search records ($166$ Case 1 + $1{,}794$ Case 2).
   - **Proposition 5.15 ($N = 16, (8, 5)$ — partial algebraic framework):** Pure-algebraic multi-target zero-corner reduction engines ($42 \times 42$ 2-target $(1, 1)$ $16 \to 12$ and $40 \times 40$ 3-target $(1, 1, 1)$ $16 \to 10$), exact $s^{80}$ 1-source-peel $16 \to 15$, and **$10 / 10$** explicit $40 \times 40$ $\mathbb{F}_{32}$ blowup certificates $B B^{-1} = I_{40}$ for the sole remaining open box across all $N \le 17$ (universal closure of $N = 16, (8, 5)$ remains open).

4. **Corollary 1.4 (Zero-Gap $e_2 \le 4$ Through $N = 21$, Complete $N \le 15$ & $N = 17$, and Upgraded Crossing-Number Bounds):**
   Building on Lemma 3.1, Corollary 3.1, and Theorem 3 of Schaefer and Štefankovič (2026, `arXiv:2611.21516v1`), the tripartite polynomial space $S(l, m, N)$ defined in Section 10 of [`paper/paper_conjd.pdf`](paper/paper_conjd.pdf) yields $\mathrm{iocr}(K_{l, m, N}) \ge \dim S(l, m, N)$ for all $m \ge 1$ and:
   - **every** $N \in \{1, \dots, 15\} \cup \{17\}$ and **all** $l \ge 1$;
   - **every** $N \ge 7$ and all $l \in \{1, 2, 3, 4\} \cup \{N - 5, \dots, N - 1\} \cup \mathbb{Z}_{\ge N}$ (plus $l = 5$ for all odd $N \ge 7$);
   - **$N = 16$:** all $l \notin \{5, 6\}$ (`6/7` boxes closed; only `(8, 5)` open across all $N \le 17$);
   - **$N = 18$:** all $l \notin \{5, 6\}$ (`7/8` boxes closed; only `(9, 6)` open);
   - **$N = 19$:** all $l \notin \{6, 7, 8, 9\}$ (`7/9` boxes closed; **newly closing $l \in \{10, 11\}$**);
   - **$N = 20$:** all $l \notin \{5, 6, 7, 8, 9, 10\}$ (`6/9` boxes closed);
   - **$N = 21$:** all $l \notin \{6, 7, 8, 9, 10, 11\}$ (`7/10` boxes closed; **newly closing $l \in \{13, 14, 15\}$**).

5. **Corollary 1.5 (Exact $l = 2$ Specialization: Full $K_{2,m,N}$ Harborth Theorem Modulo `[SS]`):**
   At $l = 2$, both slice divisors of $S(l, m, N)$ collapse to the single shared bidegree $(1, 1)$ divisor $(u + t_{a_1})(v + t_{a_2})$, yielding $\dim_{\mathbb{K}} S(2, m, N) = Z(m + 2, N + 2) - mN = z(m)z(N) + N\,z(m) + m\,z(N) = H(2, m, N)$ identically for all $m, N \ge 1$. Testing the $m$ ordinary rows alone against `[SS]` Theorem 3 gives $m > m - 1 = d_x + d_y$ roots (requiring no special-row or unbalanced detectors whatsoever), proving completely computer-free (conditional solely on Lemma 3.1, Corollary 3.1, and Theorem 3 of Schaefer and Štefankovič 2026, `arXiv:2611.21516v1`):

   $$\mathrm{iocr}(K_{2,m,N}) = \mathrm{cr}(K_{2,m,N}) = \overline{\mathrm{cr}}(K_{2,m,N}) = H(2,m,N) = z(m)z(N) + N\,z(m) + m\,z(N) \qquad (\forall m, N \ge 1).$$

   See also the dedicated standalone paper in [`schulzee/harborth-k2mn`](https://github.com/schulzee/harborth-k2mn) (`v2.0.0`, [`DOI: 10.5281/zenodo.24972789`](https://doi.org/10.5281/zenodo.24972789)).

6. **Theorem 1.6 (Section 6 — Universal Transitive Local Detector and Self-Contained Classical $\mathrm{cr}$ Closure Across All Boxes):**
   - **Universal Transitive Detector (Theorem 6.1):** A short elementary cyclic-invariance and single-term-isolation proof (independently machine-checked in Lean 4.33.1 with zero `sorryAx` and standard axioms) proves that $\mathcal{B}_{N, L_{\mathrm{trans}}}$ is non-degenerate on $\mathcal{P}_{e_1, e_2}$ for **all** $N \ge 3$, **all** $e_1 + e_2 = N - 3$, **every** field $\mathbb{K}$, and **any** distinct nodes, with signed-exponent determinant factorization $\det \mathcal{B}_{N, L_{\mathrm{trans}}} = \varepsilon \prod_{1 \le p < q \le N} (w_p - w_q)^{a(d_{\mathrm{cyc}}(p,q))}$ ($\varepsilon \in \{\pm 1\}$, total degree $-N(e_1 + 1)(e_2 + 1)$, Corollary 6.3; proposed exponent formula tested across 870 boxes in $\mathbb{F}_{2^{16}}$ and $\mathbb{F}_{10^9+7}$).
   - **Self-Contained Classical $\mathrm{cr}$ Bounds (Lemma 6.5 & Theorem 6.6):** Combining Theorem 6.1 with an elementary simple-drawing ribbon-perturbation pairing gives a self-contained lower-bound proof of $\mathrm{cr}(K_{l, m, N}) \ge \dim_{\mathbb{K}} S(l, m, N)$ for **all** $l \ge 0$ and $m, N \ge 1$ over any finite field $\mathbb{F}_{2^k}$ with $2^k \ge \max(m + l, N + l)$ — eliminating every open Conjecture D box in the classical $\mathrm{cr}$ setting with zero reliance on `[SS]` Theorem 3 — and yielding self-contained lower-bound proofs of Zarankiewicz's $\mathrm{cr}(K_{m, N}) = \overline{\mathrm{cr}}(K_{m, N}) = Z(m, N)$ and Harborth's $\mathrm{cr}(K_{2, m, N}) = \overline{\mathrm{cr}}(K_{2, m, N}) = H(2, m, N)$ (combined with published straight-line upper bounds; see [`schulzee/harborth-k2mn`](https://github.com/schulzee/harborth-k2mn) `v2.0.0`).

7. **Theorem 1.7 (Section 7 — Zero-Bulk Coalescing, $T_{2m}[C_3^{2m}]$ Closure, Two-Target Engine, and $+1$ Derivations):**
   - **Extended Derivation Law & $+1$ Extension (Theorem 7.1 & Proposition 7.2):** Exact characteristic 2 extended derivation law $\mathcal{D}_a(\lambda_p) = \lambda_p \partial_p h_{a - N + 1} + (a \bmod 2)\lambda_p^2 u_p^{a - 1}$, $+1$ free extension of `[SS]` Lemma 6.4 for both even and odd $N$ on the ordered $p \ne q$ sum $\Phi(g)$, exact first-order derivation-span dimension ($\lceil N/2 \rceil$ odd $N$, $N/2 + 1$ even $N$), and finite computational diagnostics at $N = 6, 7, 8$ (Grassmann ranks `3/3, 6/6, 9/10` on $T_6, T_6^{\mathrm{op}}$; universal constant-coefficient $\mathbb{F}_2$ symmetric-map upper bounds dropping `7 -> 6 -> 3 -> 0` at $|e_1 - e_2| = 0, 1, 2, 3$).
   - **Universal Zero-Bulk $(e_2 + 3)$ Pole Pure-Corner Coalescing (Theorem 7.3):** Eliminates the bulk $B^{(3)}$, all Lagrange weights, and all intra-block arcs simultaneously for both even $e_1 e_2$ (unbordered $D^{(e_2)}$) and odd $e_1 e_2$ (bordered $\widehat{D}^{(e_2)}$); proves the block-rank bound $e_2 s_k \le \sum_{j \ne k}\min(s_k, s_j)$, exact $\det_{\mathbb{F}_2}(\delta^{(1,2)}) = g(P_1, P_2)$, and the all $s$ bipartite $K_{3,3}$ diagonalization theorem; certifies generic non-singularity of `63/64` $K_{3,3}$ supergraphs, `1,695/1,858` $\min\deg \ge 3$ labeled 6-vertex graphs, full-rank $K_7$ ($e_2 = 4$) and $K_8$ ($e_2 = 5$), and **8/8 explicit canonical blowups** (including five canonical $N = 22, (16, 3)$ blowups) via exact $D \cdot D^{-1} = I$.
   - **Infinite-Family Pure-Math $e_2 = 3$ Closure of $T_{2m}[C_3^{2m}]$ (Theorem 7.4):** Proves unconditionally for **every** $m \ge 2$ ($N = 6m \to \infty$) and every tournament in the Seidel-switching class of $T_{2m}[C_3^{2m}]$ that $\mathcal{B}_{6m, L}$ is non-degenerate on $\mathcal{P}_{6m - 6, 3}$, via reversed-tail interleaved 6-partition, $\mathbb{Z}/3\mathbb{Z}$ Fourier decomposition over $\mathbb{F}_4(\tau)$, exact bidiagonal congruence $X \mapsto U_s^{-1} X U_s^{-T}$, mod $\tau^3$ Schur-complement induction for $M_0(\tau)$, and an exact symbolic period-4 cycle $S_{1, 6}(\tau) = S_{1, 2}(\tau)$ in $\mathbb{F}_4(\tau)^{6 \times 6}$ for $M_1(\tau)$.
   - **Universal Zero-Delta Two-Target $(s, s)$ Engine (Theorem 7.5):** Reduces $e_2 \mapsto e_2 - 2$ for all $e_2 \ge 2, s \ge 1$ at $N = (e_2 + 2)s + e_2 + 3$ with arbitrary cross-target arcs $\delta \in \mathbb{F}_2^{s \times s}$ killed identically, yielding unconditional non-degeneracy whenever $e_2 s \equiv 0 \pmod 2$ and both $H$ determinants and the residual $e_2 - 2$ determinant are nonzero.

8. **Theorem 1.8 (NEW in v6.0.0, Section 8 — 100% Pure Mathematics: Universal Arbitrary-Quotient 3-Module Blowup Theorem at $e_2 = 3$):**
   - **Balanced $g$ Bipartition Parity (Lemma 8.1):** For every $m \ge 1$ and every $2m$ vertex tournament $Q$, $\sum_{\{V_A, V_B\}} g_Q(V_A, V_B) \equiv 1 \pmod 2$ (single-arc reversal invariance + Ferrers uniqueness on $T_{2m}$).
   - **Universal Arbitrary-Quotient $Q[M_1, \dots, M_{2m}]$ Closure (Theorem 8.2):** Generalizes Theorem 7.4 to **every** $m \ge 2$ ($N = 6m \to \infty$), **every** $2m$ vertex quotient tournament $Q$, **every** independent choice of 3-vertex modules $M_1, \dots, M_{2m} \in \{C_3, T_3\}$, and **every** tournament $L$ in its Seidel-switching class: self-converse orientation parameterization + twin Dual-Vandermonde $T \to \infty$ scalings prove strict multilinearity of $\mathrm{Pf}_{\mathrm{lead}}(\sigma, \tau)$, an exact $18 \times 18 \to 6 \times 6$ hand Pfaffian $1 + \sigma\tau$ and Kronecker factorization evaluate $[\sigma_1 \cdots \sigma_s \tau_1 \cdots \tau_s]\mathrm{Pf}_{\mathrm{lead}} = (\det\Delta)^{-2} = 1$, and characteristic 2 orientation summation yields $\sum_{(\sigma,\tau)\in\{0,1\}^{2s}}\mathrm{Pf}_{\mathrm{lead}}(\sigma,\tau) = 1 \ne 0$, certifying existence of a winning orientation $(\sigma^*, \tau^*)$ and non-degeneracy of $\mathcal{B}_{6m, L}|_{\mathcal{P}_{6m - 6, 3}}$ (corroborated in Step 24).

9. **Theorem 1.9 (NEW in v6.0.0, Section 9 — 100% Pure Mathematics: Unconditional All $e_2 \ge 1$ Infinite-Family Resolution of Conjecture D):**
   - **Universal Complete & Almost-Complete Corner Theorem (Theorem 9.4):** Via odd-order roots-of-unity Fourier block-diagonalization, an exact 4-band Toeplitz recurrence $T_n$ (Lemma 9.1), cyclic band blocks (Lemma 9.2), and an exact rank 2 alternating perturbation on a corank 2 kernel (Lemma 9.3), proves for **every** $e_2 \ge 1$ ($K_{\mathrm{p}} := e_2 + 3$) that $\det D^{(e_2)}(K_{K_{\mathrm{p}}}) \not\equiv 0$ whenever $e_2 \equiv 0, 1 \pmod 4$ and $\det D^{(e_2)}(K_{K_{\mathrm{p}}} - e) \not\equiv 0$ whenever $e_2 \equiv 2, 3 \pmod 4$.
   - **Unipotent Kronecker Pencils & All $e_2 \ge 1$ Infinite Families (Lemma 9.5 & Theorem 9.6):** For **every** $e_2 \ge 1$, **every** arbitrary $(e_2 + 3)$ vertex tournament $M_0$ (all $2^{\binom{e_2 + 3}{2}}$ tournaments, zero symmetry assumptions), and **every** unipotent-pencil $m$ vertex quotient $Q$ ($\det_{\mathbb{F}_2[\lambda]}(\lambda A + A^T) = (\lambda + 1)^{m - 1}$, including **$Q = T_{2^k}$ for every $k \ge 1$**, giving $N = 2^k(e_2 + 3) \to \infty$, plus `48/64` of all 4-tournaments), proves identically $\det D^{(e_2)}(L; P_0, \dots, P_{K_{\mathrm{p}} - 1}) = (\det D^{(e_2)}(G_{e_2}))^{m - 1} \not\equiv 0$ for every $L$ Seidel-switching equivalent to $L_{Q, M_0}$, closing $\mathcal{B}_{N, L}|_{\mathcal{P}_{(m - 1)(e_2 + 3), e_2}}$ over $\mathbb{F}_2(w)$ and generically over $\mathbb{Q}(w)$ (corroborated in Step 25).

| $N$ | Closed / Total Boxes (up to duality) | Open Boxes | Open $l$ for $\mathrm{iocr}(K_{l, m, N}) \ge \dim S(l, m, N)$ |
|---:|:---:|:---|:---|
| $5\text{--}11$ | **All (100%)** | None | **None** (all $l \ge 1$, 100% pure math) |
| $12, 13$ | **5/5, 6/6 (100%)** | None | **None** (all $l \ge 1$, 100% pure math) |
| $14, 15$ | **6/6, 7/7 (100%)** | None | **None** (all $l \ge 1$, zero-SAT complete) |
| $16$ | **6/7** | $(8, 5)$ | $l \in \{5, 6\}$ only |
| $17$ | **8/8 (100%)** | None | **None** (all $l \ge 1$, zero-SAT complete) |
| $18$ | **7/8** | $(9, 6)$ | $l \in \{5, 6\}$ only |
| $19$ | **7/9** | $(11, 5), (10, 6)$ | $l \in \{6, 7, 8, 9\}$ ($l \in \{10, 11\}$ newly closed) |
| $20$ | **6/9** | $(12, 5), (11, 6), (10, 7)$ | $l \in \{5, 6, 7, 8, 9, 10\}$ |
| $21$ | **7/10** | $(13, 5), (12, 6), (11, 7)$ | $l \in \{6, 7, 8, 9, 10, 11\}$ ($l \in \{13, 14, 15\}$ newly closed) |

---

## Repository Layout

```text
.
├── CITATION.cff
├── README.md
├── SHA256SUMS
├── run_all_conjd.py
├── paper/
│   ├── paper_conjd.tex
│   └── paper_conjd.pdf
└── verifiers/
    ├── verify_conjd_n12_63_pure.py
    ├── verify_conjd_n13_73_pure.py
    ├── verify_conjd_n14_83_pure.py
    ├── verify_conjd_n15_93_pure.py
    ├── verify_conjd_n16_103_pure.py
    ├── verify_conjd_n17_113_pure.py
    ├── verify_conjd_n18_123_pure.py
    ├── verify_conjd_n19_133_pure.py
    ├── verify_conjd_n20_143_pure.py
    ├── verify_conjd_n21_153_pure.py
    ├── verify_conjd_n14_74_pure.py
    ├── verify_conjd_n15_84_pure.py
    ├── verify_conjd_n17_104_pure.py
    ├── verify_conjd_n18_105_pure.py
    ├── verify_conjd_n16_94_pure.py
    ├── verify_conjd_n17_95_pure.py
    ├── verify_conjd_n18_114_pure.py
    ├── verify_conjd_n20_134_pure.py
    ├── verify_conjd_n21_144_pure.py
    ├── verify_conjd_n19_124_pure.py
    ├── verify_conjd_n16_85_engines_pure.py
    ├── verify_k2mn_and_alleven_3axis.py
    ├── verify_conjd_zero_bulk_and_e2_3_pure.py
    ├── verify_conjd_all_q_m3_blowups_pure.py
    └── verify_conjd_all_e2_infinite_pure.py
```

---

## Reproducing All 25 Verifiers

Requirements: **Python 3.10+** (standard library only; zero `pip` packages, zero SAT solvers, zero NumPy, zero `assert` statements).

```bash
# 1. Verify all 30 bundle file checksums
shasum -a 256 -c SHA256SUMS

# 2. Run the complete fail-closed master verification suite
python3 -B -O -W error run_all_conjd.py
```

`run_all_conjd.py` fails closed if `SHA256SUMS` is missing, malformed, has duplicate or mismatched filenames/digests, or if any stray physical file or non-`.git` symlink (file or directory) is present; executes every verifier under `python3 -B -O -W error`; and requires exit code `0`, strictly byte-empty `stderr`, and an exact script-specific anchored completion banner on every verifier.

### Verifier Cross-Reference

| # | Result | Box | Proof Role | Script | Key Certified Output |
|---:|---|---|---|---|---|
| 1 | Prop. 4.1 | `N = 12, (6, 3)` | Corroboration (pure math) | [`verify_conjd_n12_63_pure.py`](verifiers/verify_conjd_n12_63_pure.py) | Laurent $\tau, z, \varepsilon^{-7}$; Case 2; $T_4[C_3^4]$ |
| 2 | Prop. 4.2 | `N = 13, (7, 3)` | Corroboration (pure math) | [`verify_conjd_n13_73_pure.py`](verifiers/verify_conjd_n13_73_pure.py) | $\mathcal{N}_{13}$, $\varepsilon^{-8}, \tau^4, z^{32}$; $7$ HL poles |
| 3 | Prop. 4.3 | `N = 14, (8, 3)` | **Proof** ($\mathbb{F}_{16}$ cert) + corrob. | [`verify_conjd_n14_83_pure.py`](verifiers/verify_conjd_n14_83_pure.py) | Seidel inv.; $\det B = \alpha$, $B B^{-1} = I_{24}$ |
| 4 | Prop. 4.4 | `N = 15, (9, 3)` | **Proof** (finite checks + $\mathbb{F}_{16}$) | [`verify_conjd_n15_93_pure.py`](verifiers/verify_conjd_n15_93_pure.py) | Case 2 checks; $\det\mathcal{N} = \mathtt{0xf}$, $\mathcal{N}\mathcal{N}^{-1} = I_{28}$ |
| 5 | Prop. 4.5 | `N = 16, (10, 3)` | **Proof** (finite checks + $\mathbb{F}_{16}$) | [`verify_conjd_n16_103_pure.py`](verifiers/verify_conjd_n16_103_pure.py) | Dual-Engine A/B; $16{,}384$ + $13$ parts; $B B^{-1} = I_{30}$ |
| 6 | Prop. 4.6 | `N = 17, (11, 3)` | **Proof** (finite checks + $\mathbb{F}_{32}$) | [`verify_conjd_n17_113_pure.py`](verifiers/verify_conjd_n17_113_pure.py) | $H_9$ `4+4+3+2`, $18$ parts $\to 4$ classes; $\mathcal{N}\mathcal{N}^{-1} = I_{34}$ |
| 7 | Prop. 4.7 | `N = 18, (12, 3)` | **Proof** (finite checks + $\mathbb{F}_{32}$) | [`verify_conjd_n18_123_pure.py`](verifiers/verify_conjd_n18_123_pure.py) | $H_9^{(14)}$ (`321/1012`), $145$ orbs; **403/403** $B B^{-1} = I_{36}$ |
| 8 | Prop. 4.8 | `N = 19, (13, 3)` | **Proof** (finite checks + $\mathbb{F}_{32}$) | [`verify_conjd_n19_133_pure.py`](verifiers/verify_conjd_n19_133_pure.py) | $H_{10}^{(15)}$ (`467/1397`), $85$ orbs (**0** C2); **166/166** $\mathcal{N}\mathcal{N}^{-1} = I_{40}$ |
| 9 | Prop. 4.9 | `N = 20, (14, 3)` | **Proof** (finite checks + $\mathbb{F}_{32}$) | [`verify_conjd_n20_143_pure.py`](verifiers/verify_conjd_n20_143_pure.py) | $H_{11}^{(15)}$, $829$ orbs; **20,844/20,844** $B B^{-1} = I_{42}$ |
| 10 | Prop. 4.10 | `N = 21, (15, 3)` | **Proof** (Dual-Eng + $\mathbb{F}_{32}$) | [`verify_conjd_n21_153_pure.py`](verifiers/verify_conjd_n21_153_pure.py) | Dual $46/48$ `3-coal`, $200$ orbs; **7,268/7,268** $\mathcal{N}\mathcal{N}^{-1} = I_{46}$ |
| 11 | Thm. 1.3(a) | `N = 14, (7, 4)` | **Proof** (121-orbit + $k_4^* \le 4$) | [`verify_conjd_n14_74_pure.py`](verifiers/verify_conjd_n14_74_pure.py) | Three-scale $(1, 1)$; Burnside $23{,}232 / 192 = 121$; $0$ survivors |
| 12 | Prop. 5.6 | `N = 15, (8, 4)` | **Proof** ($\mathbb{F}_{16}$ cert) + corrob. | [`verify_conjd_n15_84_pure.py`](verifiers/verify_conjd_n15_84_pure.py) | `1-coal+1-peel` $15 \to 12$ Laurent; $T_5[C_3^5]$ $\det B = \mathtt{0xf}$, $B B^{-1} = I_{32}$ |
| 13 | Prop. 5.7 | `N = 17, (10, 4)` | **Proof** (finite checks + $\mathbb{F}_{32}$) | [`verify_conjd_n17_104_pure.py`](verifiers/verify_conjd_n17_104_pure.py) | $H_8$ (`12/47`), $6$ boundary parts; **2,529/2,529** $B B^{-1} = I_{40}$ |
| 14 | Prop. 5.8 | `N = 18, (10, 5)` | **Proof** (finite checks + $\mathbb{F}_{32}$) | [`verify_conjd_n18_105_pure.py`](verifiers/verify_conjd_n18_105_pure.py) | $H_9$ (`12/54`), $4$ boundary parts; **3,086/3,086** $B B^{-1} = I_{50}$ |
| 15 | Prop. 5.9 | `N = 16, (9, 4)` | **Proof** (finite checks + $\mathbb{F}_{32}$) | [`verify_conjd_n16_94_pure.py`](verifiers/verify_conjd_n16_94_pure.py) | $38 \times 38$ `1-coal+1-peel` $16 \to 13$, $4$ parts; **67/67** $B B^{-1} = I_{36}$ |
| 16 | Prop. 5.10 | `N = 17, (9, 5)` | **Proof** (Dual-Eng + $\mathbb{F}_{32}$) | [`verify_conjd_n17_95_pure.py`](verifiers/verify_conjd_n17_95_pure.py) | $H_9/\widehat{H}_{18}$, $10$ parts; **5,727/5,727** $\mathcal{N}^{(1)}(\mathcal{N}^{(1)})^{-1} = I_{46}$ |
| 17 | Prop. 5.11 | `N = 18, (11, 4)` | **Proof** (finite checks + $\mathbb{F}_{32}$) | [`verify_conjd_n18_114_pure.py`](verifiers/verify_conjd_n18_114_pure.py) | $46 \times 46$ zero-peel `2-coal` $18 \to 15$, $4$ parts; **3,086/3,086** $B B^{-1} = I_{44}$ |
| 18 | Prop. 5.12 | `N = 20, (13, 4)` | **Proof** (finite checks + $\mathbb{F}_{32}$) | [`verify_conjd_n20_134_pure.py`](verifiers/verify_conjd_n20_134_pure.py) | $52 \times 52$ `2-coal+1-peel` $20 \to 16$, $238$ orbs; **651/651** $B B^{-1} = I_{52}$ |
| 19 | Prop. 5.13 | `N = 21, (14, 4)` | **Proof** (finite checks + $\mathbb{F}_{32}$) | [`verify_conjd_n21_144_pure.py`](verifiers/verify_conjd_n21_144_pure.py) | $58 \times 58$ zero-slack $H_{12}$, $278$ orbs; **4,857/4,857** $B B^{-1} = I_{56}$ |
| 20 | Prop. 5.14 | `N = 19, (12, 4)` | **Proof** (Dual-Eng + $\mathbb{F}_{32}$) | [`verify_conjd_n19_124_pure.py`](verifiers/verify_conjd_n19_124_pure.py) | Dual $50 \times 50$ `2-coal`, $71$ live orbs; **1,960/1,960** $B B^{-1} = I_{48}$ |
| 21 | Prop. 5.15 | `N = 16, (8, 5)` | Engines + $\mathbb{F}_{32}$ (partial) | [`verify_conjd_n16_85_engines_pure.py`](verifiers/verify_conjd_n16_85_engines_pure.py) | Multi-target $42/40$ + peel; **10/10** blowups $B B^{-1} = I_{40}$ |
| 22 | Cor. 1.5 | `K_{2,m,N}` | Corroboration (pure math) | [`verify_k2mn_and_alleven_3axis.py`](verifiers/verify_k2mn_and_alleven_3axis.py) | $\dim S = H$ ($1 \le m, N \le 60$); 21 $\mathbb{F}_{2^{16}}$ drawings ($K_{2,1,3}$ to $K_{2,5,5}$) |
| 23 | Thm. 1.7 (Sec. 7) | Zero-bulk & $e_2 = 3$ | **Proof** (certs + $\mathbb{F}_4(\tau)$) | [`verify_conjd_zero_bulk_and_e2_3_pure.py`](verifiers/verify_conjd_zero_bulk_and_e2_3_pure.py) | $+1$ deriv.; $63/64$, $1{,}695/1{,}858$, $K_7/K_8$, $8/8$ blowups; $S_{1,6} = S_{1,2}$ |
| 24 | Thm. 1.8 (Sec. 8) | All $Q[M_1,\dots,M_{2m}]$, $e_2 = 3$ | Corroboration (pure math) | [`verify_conjd_all_q_m3_blowups_pure.py`](verifiers/verify_conjd_all_q_m3_blowups_pure.py) | Parity $2m \le 10$; twin scalings; $6 \times 6$ Pf; 12 blowups ($N \le 24$) |
| 25 | Thm. 1.9 (Sec. 9) | All $e_2 \ge 1$ infinite families | Corroboration (pure math) | [`verify_conjd_all_e2_infinite_pure.py`](verifiers/verify_conjd_all_e2_infinite_pure.py) | $T_n$ ($n \le 20$); $\mathbb{F}_{2^{12}}$ Fourier; $U_s$ pencil; $e_2 = 1$ to $8$ ($N \le 44$) |

---

## Scope, Dependencies, Attribution, and AI-Assistance Disclosure

- **Methodological attribution:** The characteristic 2 polynomial isotropy approach used here builds directly on the polynomial / Lagrange-weight method originated by OpenAI (2026) and on the characteristic 2 edge-chain formulation, red–blue resolution pairing, and local-detector architecture of Schaefer and Štefankovič (2026, `arXiv:2611.21516v1`), which in turn acknowledges Tutte (1970).
- **Algebraic theorems and stated dependencies:** Theorems 1.1, 1.2, and 1.3 (and Corollary 1.4(a)) are algebraic theorems over $\mathbb{F}_2(w_1, \dots, w_N)$ that are self-contained relative to the balanced base case $|e_1 - e_2| \le 1$ (Schaefer and Štefankovič 2026, `arXiv:2611.21516v1`, Theorem 3), the symmetric-space lemmas (Lemmas 6.2 and 6.4), Edmonds' matroid-union theorem, and Rédei's theorem. The $\mathrm{iocr}$ bounds in Corollary 1.4(b) and Corollary 1.5 follow from our unbalanced detector theorems together with Lemma 3.1, Corollary 3.1, and Theorem 3 of Schaefer and Štefankovič (2026). By contrast, **Theorem 1.6 (Section 6)** gives self-contained lower-bound proofs of $\mathrm{cr}(K_{l, m, N}) \ge \dim_{\mathbb{K}} S(l, m, N)$ for all $l, m, N \ge 1$, classical Zarankiewicz $\mathrm{cr}(K_{m, N}) = Z(m, N)$, and classical Harborth $\mathrm{cr}(K_{2, m, N}) = H(2, m, N)$ (combined with published straight-line upper bounds) without relying on `[SS]` Theorem 3; likewise, **Theorems 1.8 and 1.9 (Sections 8 and 9)** are 100% self-contained pure-mathematics theorems over $\mathbb{F}_2(w_1, \dots, w_N)$ requiring neither `[SS]` nor computer search. Universal arbitrary-tournament closure of $N = 16, (8, 5)$ and of general non-blowup tournaments at $e_2 \ge 3$ ($N \ge 22$ for $e_2 = 3$) remains open.
- **Exact arithmetic only:** Every computational step uses exact integer, rational-function, and finite-field ($\mathbb{F}_4, \mathbb{F}_{16}, \mathbb{F}_{32}, \mathbb{F}_{2^{12}}, \mathbb{F}_{2^{16}}$) arithmetic in pure standard-library Python with strict precision-tracking Laurent series and zero SAT solvers.
- **Origin & referee status:** This manuscript and its accompanying verification suite were developed with AI assistance and independently checked by an automated referee; **no human mathematician has refereed this manuscript yet**. Independent human inspection of both the paper and the standalone verification scripts is warmly encouraged.
