# Formalization of arXiv:2012.02999v1 — *A Theory for Backtrack-Downweighted Walks*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Francesca Arrigo, Desmond J. Higham, and Vanni Noferini, *A Theory for Backtrack-Downweighted Walks*, SIAM Journal on Matrix Analysis and Applications ([arXiv:2012.02999v1](https://arxiv.org/abs/2012.02999v1))
- **Source**: `btdws_arxiv.tex` (`arXiv:2012.02999v1`, submitted 2020-12-05)
- **Root umbrella**: `Papers/arxiv_2012_02999.lean` (`Papers.arxiv_2012_02999`)
- **Companion Library**: `PaperLib.Combinatorics.Digraph.BacktrackWalk`
- **Verification**: `0` errors, `0` warnings, `0` `sorry`s, standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

## Formalization Notes

This section documents source-precision clarifications and minor typographical corrections in `btdws_arxiv.tex` (*A Theory for Backtrack-Downweighted Walks*, `arXiv:2012.02999v1`, by Francesca Arrigo, Desmond J. Higham, and Vanni Noferini), together with the corresponding Lean 4 witnesses and theorems.

---

### 1. Cubic Sign Discrepancy in Background Nonbacktracking Katz Linear System (Section 2, Eq. (5), line 381)

1. **Source location**:
   - `btdws_arxiv.tex`, Section 2, Eq. (5), line 381.
2. **Explanation**:
   Line 381 states that the fully nonbacktracking ($\theta = 0$) Katz centrality vector $\mathbf{x}$ of Eq. (4) solves
   $$
   \left(I - \alpha A + \alpha^2(D - I) - \alpha^3(A - S)\right)\mathbf{x} = (1 - \alpha^2)\mathbf{1},
   $$
   with a minus sign in front of $\alpha^3(A - S)$. However, specializing the general backtrack-downweighted Katz system of Corollary 4.2 (Eq. (17), line 742) at $\theta = 0$ ($\mu = 1 - \theta = 1$) gives $+\alpha^3(A - S)$. On the loopless two-vertex single-arc digraph $0 \to 1$ ($A = \bigl(\begin{smallmatrix} 0 & 1 \\ 0 & 0 \end{smallmatrix}\bigr)$, $D = 0$, $S = 0$) at $\alpha = 1/2$, the nonbacktracking Katz vector is $\mathbf{x} = (3/2, 1)^T$, so $(1 - \alpha^2)\mathbf{1} = (3/4, 3/4)^T$, whereas the printed operator $(I - \frac{1}{2}A - \frac{1}{4}I - \frac{1}{8}A)\mathbf{x}$ evaluates at node $0$ to $\frac{3}{4}\cdot\frac{3}{2} - \frac{5}{8}\cdot 1 = \frac{1}{2} \ne \frac{3}{4}$.
3. **Compiling Lean witnesses** (`Papers/arxiv_2012_02999/ResolventKatz.lean`):
   - `Papers.arxiv_2012_02999.singleEdgeFin2`, `Papers.arxiv_2012_02999.isLoopless_singleEdgeFin2`, `Papers.arxiv_2012_02999.summable_singleEdgeFin2_zero_half`
   - `Papers.arxiv_2012_02999.singleEdgeFin2_printed_eq_neg_cube_ne`
4. **Repaired theorems** (`Papers/arxiv_2012_02999/ResolventKatz.lean`):
   - `Papers.arxiv_2012_02999.btdwPolyMatrix_zero_left`
   - `Papers.arxiv_2012_02999.btdwPolyMatrix_zero_left_mulVec_btdwKatzCentrality` (proving $\left(I - \alpha A - \alpha^2(I - D) + \alpha^3(A - S)\right)\mathbf{x} = (1 - \alpha^2)\mathbf{1}$)
   - `Papers.arxiv_2012_02999.btdwPolyMatrix_mulVec_eq_iff`

---

### 2. Reversed Upper/Lower Bound Order for the Convergence Radius in $\theta \in (0, 1)$ (Section 4, lines 768–770)

1. **Source location**:
   - `btdws_arxiv.tex`, Section 4, lines 768–770.
2. **Explanation**:
   Lines 768–770 state: *"the radius of convergence in (15) for a general $0 < \theta < 1$ must be bounded above and below by the corresponding radius of convergence when $\theta = 1$ and $\theta = 0$, respectively."* This reverses "above" and "below": because each walk weight $\theta^{\mathrm{bt}(w)}$ is monotone nondecreasing in $\theta \ge 0$, the walk-counting entries $(q_k(A; \theta))_{ij}$ increase with $\theta$, so the power-series convergence radius $R(\theta)$ is **antitone** in $\theta \ge 0$:
   $$
   R(1) \le R(\theta) \le R(0) \qquad (0 \le \theta \le 1).
   $$
   On the loopless symmetric two-vertex digraph $K_2$ (`Digraph.directedCycleTwo`), $R(1) = 1$ while $R(0) = \infty$ (since $p_k(A) = 0$ for all $k \ge 2$), so $R(1) < R(0)$ strictly.
3. **Compiling Lean witnesses** (`Papers/arxiv_2012_02999/ResolventKatz.lean` and `Papers/arxiv_2012_02999/EigenvectorLimit.lean`):
   - `Papers.arxiv_2012_02999.btdwRadius_directedCycleTwo_one_lt_zero` (`btdwRadius Digraph.directedCycleTwo 1 < btdwRadius Digraph.directedCycleTwo 0`)
   - `Papers.arxiv_2012_02999.btdwRadius_directedCycleTwo_one` (`btdwRadius Digraph.directedCycleTwo 1 = 1`)
4. **Repaired theorems** (`Papers/arxiv_2012_02999/ResolventKatz.lean`):
   - `Papers.arxiv_2012_02999.btdwRadius_anti` (for $0 \le \theta_1 \le \theta_2$, `btdwRadius D θ₂ ≤ btdwRadius D θ₁`)
   - `Papers.arxiv_2012_02999.btdwRadius_bounds_of_mem_Icc` (for $\theta \in [0, 1]$, `btdwRadius D 1 ≤ btdwRadius D θ ∧ btdwRadius D θ ≤ btdwRadius D 0`)

---

### 3. Implicit Standing Hypotheses in Star-Graph Even Walk Closed Form (Section 5, Theorem 5.2(ii), line 916; Appendix A, line 1692)

1. **Source location**:
   - `btdws_arxiv.tex`, Section 5, Theorem 5.2(ii), lines 916–920; Appendix A, lines 1683–1692.
2. **Explanation**:
   Theorem 5.2(ii) states that for $k \ge 2$ and $\theta \ne 0$,
   $$
   q_{2k}(A) = \eta^{k-1} A^2 \left(I - \left(\frac{1-\theta}{\eta} B\right)^k\right)\left(I - \frac{1-\theta}{\eta} B\right)^{-1} - (1-\theta)^k D B^{k-1},
   $$
   where $\eta = \theta(\theta + m - 1)$ and $B = (1 - \theta)I - D$. Under the paper's standing assumptions $0 \le \theta \le 1$ (so $0 < \theta \le 1$ when $\theta \ne 0$) and $m \ge 1$ (stars with leaves), $\eta = \theta(\theta + m - 1) > 0$ holds automatically, so the division by $\eta$ and the matrix inversion are always well-defined. In the Lean 4 formalization, these implicit standing conditions are made explicit: `backtrackWalkMatrix_starGraph_even_sum` establishes the division-free polynomial geometric-sum formula unconditionally for all $k \ge 1$, $m \ge 0$, and $\theta$ over any commutative ring, while `backtrackWalkMatrix_starGraph_fin_even_inv` and `backtrackWalkMatrix_starGraph_fin_even_inv_real` establish the inverted closed form for all $k \ge 1$ under explicit non-degeneracy / positivity hypotheses.
3. **Formalized theorems** (`Papers/arxiv_2012_02999/StarGraphs.lean`):
   - `Papers.arxiv_2012_02999.backtrackWalkMatrix_starGraph_even_eq_starEvenMatrix` and `Papers.arxiv_2012_02999.backtrackWalkMatrix_starGraph_even_sum` (unconditional division-free polynomial geometric-sum formula valid for all $k \ge 1$, $m \ge 0$, and $\theta$ over any commutative ring)
   - `Papers.arxiv_2012_02999.backtrackWalkMatrix_starGraph_fin_even_inv` (exact inverted closed form for all $k \ge 1$ under $\theta \ne 0$, $\theta + m - 1 \ne 0$, and $1 \le m$ over any characteristic-zero field)
   - `Papers.arxiv_2012_02999.backtrackWalkMatrix_starGraph_fin_even_inv_real` (over $\mathbb{R}$, valid for all $k \ge 1$, $1 \le m$, and $0 < \theta$, where $\eta = \theta(\theta + m - 1) > 0$ holds automatically)

---

### 4. Ambient Dimension Error (`rank = n - 1` vs `rank = 3n - 1`) in the Eigenvector Centrality Limit Theorem (Section 6, Theorem 6.3, line 1114)

1. **Source location**:
   - `btdws_arxiv.tex`, Section 6, Theorem 6.3, line 1114.
2. **Explanation**:
   Line 1114 assumes that $I - \rho(Z)^{-1} Z$ has rank $n - 1$ in order to conclude that $Z \in \mathbb{R}^{3n \times 3n}$ has a unique eigenvector associated with $\rho(Z)$. Because the companion block structure forces $\ker(I_{3n} - r Z) \cong \ker(P(\theta, r))$ for all $r$, rank-nullity gives
   $$
   \mathrm{rank}(I_{3n} - r Z) = 2n + \mathrm{rank}(P(\theta, r)) \ge 2n > n - 1
   $$
   for every nonempty graph ($n \ge 1$). Thus $\mathrm{rank}(I - \rho(Z)^{-1} Z) = n - 1$ is impossible for every $n \ge 1$ (it conflates the rank $n - 1$ of the $n \times n$ polynomial matrix $P(\theta, \rho(Z)^{-1})$ with the rank $3n - 1$ of $I_{3n} - \rho(Z)^{-1} Z$). In addition, Theorem 6.3 implicitly requires $\theta \ge 0$ (for walk-count nonnegativity) and nonnegative normalization of the eigenvector's last $n$ components (since $-v$ reverses the node ranking).
3. **Compiling Lean witnesses** (`Papers/arxiv_2012_02999/EigenvectorLimit.lean`):
   - `Papers.arxiv_2012_02999.finrank_range_one_sub_smul_btdwBlockMatrix_ne_card_sub_one` (universal refutation for all nonempty finite digraphs `[Nonempty V]`, fields `K`, and parameters $\theta, r \in K$)
   - `Papers.arxiv_2012_02999.directedCycleTwo_rank_erratum_witness` (concrete `[Nontrivial]` witness on `Digraph.directedCycleTwo` at $\theta = 1$, where $\rho(Z) = 1$, $R(\theta) = 1/\rho(Z) = 1$, and $\mathrm{rank}(I - \rho(Z)^{-1} Z) = 5 = 3 \cdot 2 - 1 \ne 2 - 1 = 1$)
4. **Repaired theorems** (`Papers/arxiv_2012_02999/EigenvectorLimit.lean`):
   - `Papers.arxiv_2012_02999.kerBlockEquivKerPoly`, `Papers.arxiv_2012_02999.finrank_range_one_sub_smul_btdwBlockMatrix`, `Papers.arxiv_2012_02999.finrank_range_one_sub_smul_btdwBlockMatrix_eq_three_mul_sub_one_iff`, `Papers.arxiv_2012_02999.finrank_range_one_sub_smul_btdwBlockMatrix_eq_iff_poly`
   - `Papers.arxiv_2012_02999.tendsto_sum_btdwKatzCentrality_nhdsWithin_lt`
   - `Papers.arxiv_2012_02999.existsUnique_simplex_eigenvector_btdwBlockMatrix`
   - `Papers.arxiv_2012_02999.existsUnique_eigenvector_and_tendsto_btdwKatzCentrality` ($\ell^1$-normalized limit)
   - `Papers.arxiv_2012_02999.tendsto_l2Normalized_btdwKatzCentrality_of_eigenvector` ($\ell^2$-normalized limit in `EuclideanSpace ℝ V`)
   - `Papers.arxiv_2012_02999.eventually_btdwKatzCentrality_lt_of_eigenvector_lt` (strict pairwise ranking convergence)

---

### 5. Left Block-Row Projector ($[0, 0, I]$ Instead of $[I, 0, 0]$) in Theorem 7.1, Eq. (21), and Remark 7.2 (Section 7, lines 1189–1204 and 1447)

1. **Source location**:
   - `btdws_arxiv.tex`, Section 7, Theorem 7.1, Eq. (21) (lines 1189–1204), and Remark 7.2 (line 1447).
2. **Explanation**:
   Line 1215 (Eq. (22)) correctly shows $Z^k \begin{bmatrix} I \\ A \\ A^2 - \mu D \end{bmatrix} = \begin{bmatrix} q_k(A) \\ q_{k+1}(A) \\ q_{k+2}(A) \end{bmatrix}$, whose **first** block row ($[I, 0, 0]$) is $q_k(A)$ and whose **third** block row ($[0, 0, I]$) is $q_{k+2}(A)$. However, Eq. (21) writes
   $$
   \sum_{k=0}^{\infty} c_k q_k(A) = \begin{bmatrix} 0 & 0 & I \end{bmatrix} f_0(Z) \begin{bmatrix} I \\ A \\ A^2 - \mu D \end{bmatrix},
   $$
   which actually evaluates to the index-$2$-shifted series $\sum_{k=0}^\infty c_k q_{k+2}(A)$ (conflating the unshifted identity with the $(3, 3)$-block formula $[0, 0, I](f_0(Z) - \mu^2 f_2(Z))[0; 0; I]$ in lines 1205–1206, which *is* valid). On the loopless two-vertex digraph $0 \to 1$ (`Papers.arxiv_2012_02999.singleEdgeFin2`) with $c_k = \alpha^k / k!$, $q_k(A) = 0$ for all $k \ge 2$, so the printed RHS vanishes identically while $\sum_{k=0}^\infty \frac{\alpha^k}{k!} q_k(A) = I + \alpha A$ has $(0, 0)$-entry $1 \ne 0$ for every $\theta, \alpha \in \mathbb{R}$. The same failure occurs on the connected symmetric loopless graph $K_2$ (`Digraph.directedCycleTwo`) at $\theta = 0$ for every $\alpha \in \mathbb{R}$.
3. **Compiling Lean witnesses** (`Papers/arxiv_2012_02999/GeneratingFunction.lean`):
   - `Papers.arxiv_2012_02999.leftProj_mul_btdwSeries_mul_btdwInitTriple` and `Papers.arxiv_2012_02999.leftProj_mul_exp_mul_btdwInitTriple` (proving the printed $[0, 0, I]$ product equals $\sum_k c_k q_{k+2}(A)$ / $F''(\alpha)$)
   - `Papers.arxiv_2012_02999.singleEdgeFin2_printed_fZgen_ne` (counterexample to printed Eq. (21) for all $\theta, \alpha \in \mathbb{R}$)
   - `Papers.arxiv_2012_02999.directedCycleTwo_printed_fZgen_ne` (counterexample to printed Eq. (21) on $K_2$ at $\theta = 0$ for all $\alpha \in \mathbb{R}$)
4. **Repaired theorems** (`Papers/arxiv_2012_02999/GeneratingFunction.lean`):
   - `Papers.arxiv_2012_02999.btdwGenFun_eq_topProj_mul_btdwSeries` (`btdwTopProj V ℝ * btdwSeries c Z * btdwInitTriple D θ`, using $[I, 0, 0]$)
   - `Papers.arxiv_2012_02999.btdwExpFun_eq_topProj_mul_exp` (`btdwTopProj V ℝ * NormedSpace.exp (α • Z) * btdwInitTriple D θ`)
   - `Papers.arxiv_2012_02999.btdwGenFun_eq_leftProj_sub_shifted_two` and `Papers.arxiv_2012_02999.btdwExpFun_eq_leftProj_exp_sub_shifted_two` (exact $(3, 3)$-block formulas of $f_0(Z) - (1 - \theta)^2 f_2(Z)$)

---

### 6. Source Precision Clarifications & Minor Typographical Notes

The following minor typographical slips and informal asymptotic shorthands do not require extra hypotheses on target theorems, and are handled in exact generality:

1. **Typo in Theorem 4.1 proof & Corollary 4.2 citation** (`btdws_arxiv.tex`, lines 695, 755–756):
   Line 695 writes $\alpha^{k+2} q_{k+1}(A)$ where $\alpha^{k+1} q_{k+1}(A)$ is meant, and line 756 cites Theorem 7.1 instead of Theorem 4.1 while writing $\Psi(A)^{-1}\mathbf{x} = \mathbf{1}$ (which would require $1 - (1 - \theta)^2 \alpha^2 \ne 0$). In `Papers/arxiv_2012_02999/ResolventKatz.lean`, `Papers.arxiv_2012_02999.btdwResolvent_mul_btdwPolyMatrix` and `Papers.arxiv_2012_02999.btdwPolyMatrix_mulVec_btdwKatzCentrality` prove both Theorem 4.1 and Corollary 4.2 unconditionally for arbitrary finite digraphs (allowing self-loops) and arbitrary real $\theta, \alpha$ whenever the series is summable, without needing $1 - (1 - \theta)^2 \alpha^2 \ne 0$.
2. **Star-graph hub-to-leaf ratio asymptotic regime** (`btdws_arxiv.tex`, lines 960–965; Appendix A line 1651):
   Lines 960–965 write $x_1 / x_2 \approx 1/\alpha + \theta$ for large $n = m + 1$ at fixed $\alpha$, whereas for fixed $\theta > 0$ and $\alpha > 0$ the convergence condition $\alpha^2 \theta(\theta + m - 1) < 1$ fails for sufficiently large $m$. `Papers/arxiv_2012_02999/StarKatz.lean` proves both the exact algebraic walk-excess ratio limit $\lim_{m \to \infty} (x_1 - 1)/(x_2 - 1) = \alpha^{-1} + \theta$ (`Papers.arxiv_2012_02999.tendsto_starGraph_excess_ratio_atTop`) and, at $\theta = 0$ (where convergence holds for all $m$ and $\alpha$), the full centrality ratio limit $\lim_{m \to \infty} x_1 / x_2 = \alpha^{-1}$ (`Papers.arxiv_2012_02999.tendsto_btdwKatzCentrality_starGraph_zero_weight_ratio_atTop`). (Appendix A line 1651 also prints $\beta\mathbf{1}^T$ instead of $\beta\mathbf{1}$ in the lower-left block of $q_{2k+1}(A)$.)
3. **Cross-reference typo in Remark 6.2** (`btdws_arxiv.tex`, line 1088):
   Line 1088 refers to "the bound $1/\rho(Z)$ in Theorem 6.3", intending Theorem 6.1.
4. **Localization notation and $\theta$ typo in Section 8** (`btdws_arxiv.tex`, lines 1479, 1492):
   Line 1479 writes "$S(n) = O(1)$ as $n \to \infty$" for localization, whereas $S(\mathbf{v}) = \sum_{i=1}^n v_i^4 \le 1$ holds for *every* $\ell^2$-unit vector (`Papers.arxiv_2012_02999.inverseParticipationRatio_le_one`), so `Papers.arxiv_2012_02999.IsLocalizedSequence` formalizes the intended asymptotic positive lower bound $\exists c > 0,\; \forall^\infty k,\; c \le S(\mathbf{v}_k)$ ($\Theta(1)$ vs $o(1)$). Line 1492 writes "standard Katz, that is $\theta = 0$" where $\theta = 1$ is meant (`Papers.arxiv_2012_02999.btdwKatzCentrality_one_left_apply`).

## Source & Attribution

- **Title**: *A Theory for Backtrack-Downweighted Walks*
- **Author(s)**: Francesca Arrigo, Desmond J. Higham, Vanni Noferini
- **Copyright**: Copyright © 2020 Francesca Arrigo, Desmond J. Higham, Vanni Noferini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.02999v1 (`arXiv:2012.02999v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Highlights & Architectural Design

1. **Reusable Digraph Backtrack-Walk Theory (`PaperLib/Combinatorics/Digraph/BacktrackWalk.lean`)**:
   - Developed `backtrackCount` and `IsNonbacktracking` without `[DecidableEq V]`, fixed-length digraph walks `Digraph.WalkOfLength` (`Digraph.adjMatrix_pow_apply`), reciprocal adjacency `Digraph.recipAdjMatrix`, return-degree diagonal `Digraph.returnDegMatrix`, and the parametric backtrack-downweighted walk matrix `Digraph.backtrackWalkMatrix` (recovering `Digraph.nonbacktrackingWalkMatrix` at $\theta = 0$ and `D.adjMatrix R ^ k` at $\theta = 1$).
   - Proved the order-$3$ four-term right and left recurrences unconditionally over *any* commutative ring `R` and *any* finite digraph (requiring no `IsLoopless` hypothesis), together with oriented and symmetric specializations.
2. **Walk Recurrences, Resolvent Generating Series & BTDW Katz Centrality (`WalkRecurrence.lean`, `ResolventKatz.lean`)**:
   - Formalized classical Katz centrality, Bowen–Lanford nonbacktracking recurrences, the illustrative $5$-node digraph (`fig1Digraph`) and exact polynomial matrix $q_4(A)$ (`fig1Q4Matrix`), $\theta \ne 1$ non-commutativity witnesses, the cubic matrix polynomial `btdwPolyMatrix`, formal power series convergence radius `btdwRadius` ($\theta$-antitonicity and positivity), right and left resolvent identities, unique BTDW Katz linear-system characterization, and the $\theta = 0$ cubic sign-discrepancy witness (`singleEdgeFin2_printed_eq_neg_cube_ne`).
3. **Squid, Star, and Regular Graph Theory (`GraphExamples.lean`, `StarGraphs.lean`, `StarKatz.lean`, `RegularGraphs.lean`)**:
   - Proved topological distinction across automorphism orbits, exact Perron–Frobenius spectral iso-centrality at $\lambda = (1 + \sqrt{17})/2$, and the complete strict BTDW Katz centrality crossover between nodes $1$, $6$, and $8$ at $\alpha = 39/100 < \lambda^{-1}$ on the $11$-node squid graph (`squidGraph`).
   - Derived exact odd and even BTDW walk polynomials on `SimpleGraph.starGraph` (both division-free over any `CommRing` and inverted over characteristic-zero fields), closed-form star-graph BTDW Katz centralities, exact convergence radius $\eta^{-1/2}$, strict $\theta$-monotonicity of hub prioritization, and regular-graph uniform centrality and singularity at $\alpha = (d - 1 + \theta)^{-1}$.
4. **Block Companion Spectral Limit & General Matrix Generating Functions (`SpectralLimit.lean`, `EigenvectorLimit.lean`, `GeneratingFunction.lean`)**:
   - Defined the canonical $3n \times 3n$ block companion matrix `btdwBlockMatrix` and state-column iteration `btdwStateCol`, proved the Gelfand spectral convergence bound $|α|\rho(Z) < 1$ (`(ENNReal.ofReal ρ(Z))⁻¹ ≤ btdwRadius`), and established the exact star-graph companion spectral radius $\max(1 - \theta, \sqrt{\eta})$ and sharpness equivalence `(ENNReal.ofReal ρ(Z))⁻¹ = btdwRadius ↔ 1 / (m + 1) ≤ θ` across $\theta \in [0, 1]$ (Remark 6.2).
   - Constructed the exact linear equivalence `kerBlockEquivKerPoly` ($\mathrm{rank}(I - r Z) = 2n + \mathrm{rank}(P(\theta, r))$), refuted the printed $\mathrm{rank} = n - 1$ condition universally on nonempty graphs, proved boundary divergence via Cramer's rule and `PaperLib`'s Vivanti–Pringsheim theorem, and established the repaired eigenvector centrality limit theorem (Theorem 6.3) in $\ell^1$, $\ell^2$ (`EuclideanSpace ℝ V`), and strict node-ranking forms.
   - Proved Cayley–Hamilton shifted-series convergence equivalence (`f_0(Z)` iff `f_s(Z)` without nonsingularity of $Z$), the repaired $[I, 0, 0]$ and $(3, 3)$-block formulas of Theorem 7.1 with compiling witnesses refuting the printed $[0, 0, I]$ projector in Eq. (21), and the exponential third-order linear matrix ODE (Remark 7.2).
5. **Kendall's Tau Ranking Concordance & Normalized IPR (`ResolventKatz.lean`, `RankingConcordance.lean`)**:
   - Built `nodeKendallTau` and `btdwKendallTau` directly atop `ProbabilityTheory.kendallUStat` (`PaperLib.Statistics.Dependence.Concordance.Kendall`), proving $\ell^1$-normalization rank invariance, exact $\pm 1$ characterizations, regular-graph ranking vanishing, and sharp `normalizedIPR` delocalization/localization bounds.

## Source-to-Lean Correspondence

| Paper Item (`arXiv:2012.02999v1`) | Primary Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2 (Eqs. (1)–(3)) | `WalkRecurrence.lean`, `BacktrackWalk.lean` | `Papers.arxiv_2012_02999.katzCentrality`, `Papers.arxiv_2012_02999.one_sub_smul_adjMatrix_mulVec_eq_one_iff`, `Papers.arxiv_2012_02999.nonbacktrackingWalkMatrix_succ_of_two_le`, `Papers.arxiv_2012_02999.nonbacktrackingWalkMatrix_of_isOriented` |
| Sec. 2 (Eqs. (4)–(5)) | `ResolventKatz.lean` | `Papers.arxiv_2012_02999.btdwKatzCentrality_zero_left_apply`, `Papers.arxiv_2012_02999.btdwPolyMatrix_zero_left_mulVec_btdwKatzCentrality`, `Papers.arxiv_2012_02999.singleEdgeFin2_printed_eq_neg_cube_ne` |
| Sec. 3 (Figure 1, Theorem 3.1, Eqs. (6), (14)) | `BacktrackWalk.lean`, `WalkRecurrence.lean` | `Digraph.backtrackWalkMatrix_add_three`, `Digraph.backtrackWalkMatrix_add_three_left`, `Papers.arxiv_2012_02999.fig1Digraph`, `Papers.arxiv_2012_02999.backtrackWalkMatrix_fig1Digraph_four`, `Papers.arxiv_2012_02999.backtrackWalkMatrix_succ_of_two_le`, `Papers.arxiv_2012_02999.backtrackWalkMatrix_succ_left_of_two_le` |
| Sec. 4 (Eq. (15), Theorem 4.1, Corollary 4.2, Eq. (17)) | `ResolventKatz.lean` | `Papers.arxiv_2012_02999.btdwPolyMatrix`, `Papers.arxiv_2012_02999.btdwResolvent`, `Papers.arxiv_2012_02999.btdwRadius_bounds_of_mem_Icc`, `Papers.arxiv_2012_02999.btdwResolvent_mul_btdwPolyMatrix`, `Papers.arxiv_2012_02999.btdwPolyMatrix_mulVec_btdwKatzCentrality`, `Papers.arxiv_2012_02999.btdwPolyMatrix_mulVec_eq_iff` |
| Sec. 5 (Figures 2–3, Remark 5.1) | `GraphExamples.lean` | `Papers.arxiv_2012_02999.squidGraph`, `Papers.arxiv_2012_02999.squidGraph_iso_topological_distinction`, `Papers.arxiv_2012_02999.squidLambda`, `Papers.arxiv_2012_02999.squidPerronVec`, `Papers.arxiv_2012_02999.adjSpectralRadius_squidGraph`, `Papers.arxiv_2012_02999.squidDigraph_btdwKatzCentrality_crossover` |
| Sec. 5 & App. A (Theorem 5.2, Corollary 5.3) | `StarGraphs.lean`, `StarKatz.lean` | `Papers.arxiv_2012_02999.starEta`, `Papers.arxiv_2012_02999.backtrackWalkMatrix_starGraph_odd`, `Papers.arxiv_2012_02999.backtrackWalkMatrix_starGraph_even_sum`, `Papers.arxiv_2012_02999.backtrackWalkMatrix_starGraph_fin_even_inv`, `Papers.arxiv_2012_02999.btdwKatzCentrality_starGraph_fin`, `Papers.arxiv_2012_02999.btdwRadius_starGraph_fin`, `Papers.arxiv_2012_02999.tendsto_starGraph_excess_ratio_atTop` |
| Sec. 5 Regular Graphs (lines 978–998) | `RegularGraphs.lean` | `Papers.arxiv_2012_02999.btdwPolyMatrix_toDigraph_mulVec_one_of_isRegularOfDegree`, `Papers.arxiv_2012_02999.btdwKatzCentrality_toDigraph_of_isRegularOfDegree`, `Papers.arxiv_2012_02999.det_btdwPolyMatrix_toDigraph_eq_zero_of_isRegularOfDegree` |
| Sec. 6 (Eq. (18), Theorem 6.1, Remark 6.2) | `SpectralLimit.lean` | `Papers.arxiv_2012_02999.btdwBlockMatrix`, `Papers.arxiv_2012_02999.btdwStateCol_eq_pow_mul`, `Papers.arxiv_2012_02999.summable_btdw_of_abs_mul_realSpectralRadius_lt_one`, `Papers.arxiv_2012_02999.inv_ofReal_realSpectralRadius_le_btdwRadius`, `Papers.arxiv_2012_02999.realSpectralRadius_btdwBlockMatrix_starGraph`, `Papers.arxiv_2012_02999.inv_ofReal_realSpectralRadius_eq_btdwRadius_starGraph_iff` |
| Sec. 6 (Theorem 6.3) | `EigenvectorLimit.lean` | `Papers.arxiv_2012_02999.kerBlockEquivKerPoly`, `Papers.arxiv_2012_02999.finrank_range_one_sub_smul_btdwBlockMatrix`, `Papers.arxiv_2012_02999.finrank_range_one_sub_smul_btdwBlockMatrix_ne_card_sub_one`, `Papers.arxiv_2012_02999.tendsto_sum_btdwKatzCentrality_nhdsWithin_lt`, `Papers.arxiv_2012_02999.existsUnique_eigenvector_and_tendsto_btdwKatzCentrality`, `Papers.arxiv_2012_02999.eventually_btdwKatzCentrality_lt_of_eigenvector_lt` |
| Sec. 7 (Theorem 7.1, Eq. (21), Remark 7.2) | `GeneratingFunction.lean` | `Papers.arxiv_2012_02999.summable_smul_pow_iff_summable_shifted`, `Papers.arxiv_2012_02999.btdwGenFun_eq_topProj_mul_btdwSeries`, `Papers.arxiv_2012_02999.btdwGenFun_eq_leftProj_sub_shifted_two`, `Papers.arxiv_2012_02999.singleEdgeFin2_printed_fZgen_ne`, `Papers.arxiv_2012_02999.deriv_three_btdwExpFun`, `Papers.arxiv_2012_02999.btdwExpTriple_eq_exp_mul_btdwInitTriple` |
| Sec. 8 (Figures 4–5) | `ResolventKatz.lean`, `RankingConcordance.lean` | `Papers.arxiv_2012_02999.inverseParticipationRatio`, `Papers.arxiv_2012_02999.IsLocalizedSequence`, `Papers.arxiv_2012_02999.normalizedIPR`, `Papers.arxiv_2012_02999.nodeKendallTau`, `Papers.arxiv_2012_02999.btdwKendallTau`, `Papers.arxiv_2012_02999.nodeKendallTau_div_sum_btdwKatzCentrality`, `Papers.arxiv_2012_02999.btdwKendallTau_eq_zero_of_isRegular` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `PaperLib/Combinatorics/Digraph/BacktrackWalk.lean` | 1,210 |
| `Papers/arxiv_2012_02999.lean` | 137 |
| `Papers/arxiv_2012_02999/WalkRecurrence.lean` | 836 |
| `Papers/arxiv_2012_02999/ResolventKatz.lean` | 1,210 |
| `Papers/arxiv_2012_02999/GraphExamples.lean` | 693 |
| `Papers/arxiv_2012_02999/StarGraphs.lean` | 1,013 |
| `Papers/arxiv_2012_02999/StarKatz.lean` | 624 |
| `Papers/arxiv_2012_02999/RegularGraphs.lean` | 289 |
| `Papers/arxiv_2012_02999/SpectralLimit.lean` | 764 |
| `Papers/arxiv_2012_02999/EigenvectorLimit.lean` | 983 |
| `Papers/arxiv_2012_02999/GeneratingFunction.lean` | 1,332 |
| `Papers/arxiv_2012_02999/RankingConcordance.lean` | 912 |
| **Total** | **10,003** |
