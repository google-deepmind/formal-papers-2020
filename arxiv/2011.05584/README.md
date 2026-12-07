# An Elementary Construction of the Wiener Measure (`arXiv:2011.05584v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *An elementary construction of the Wiener measure* by R. P. Pakshirajan and M. Sreehari (`arXiv:2011.05584v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

**Paper**: R. P. Pakshirajan and M. Sreehari, *"An elementary construction of the Wiener measure"*, `arXiv:2011.05584v1` (https://arxiv.org/abs/2011.05584, submitted 2020-11-11).

All main definitions and main theorems of `arXiv:2011.05584v1` — the cylindrical intersection identity (Equation (1)), Theorem 1.1, the compact set function $\varphi$ (Equation (2)), Lemma 1.2, Remark 1, Theorem 1.4(iii), the inner-regular Borel set function $\mu$ (Equation (4)), Remark 2, Lemma 2.1, Remark 3, Theorem 2.2(ii)–(iii), Theorem 2.3, Theorem 2.4, and Remark 5 identifying $\mu$ as the Wiener probability measure on $\mathbf{C} = C_0([0, 1])$ — hold unconditionally as stated.

During formalization of `main.tex` (`arXiv:2011.05584v1`), four auxiliary boundary-set statements (along with one point-set remark on line 136) required explicit hypotheses because every compact subset of the infinite-dimensional Banach space $\mathbf{C}$ has empty interior. Each item below cites the compiled location in `arXiv:2011.05584v1`, describes the discrepancy, points to a compiling counterexample on genuine carriers satisfying all standing assumptions of the paper, and points to the proved amended statement.

---

### 1. Topological Boundary Remark (`main.tex`, Section 1, line 136; `arXiv:2011.05584v1`)

- **Compiled statement**: Following the definition of a *boundary set* as a closed set with empty interior (line 135), line 136 remarks that for a subset $A$ of a topological space, its boundary $\partial A = \overline{A} \setminus \mathrm{Int}(A)$ is a boundary set.
- **Mathematical note**: While $\partial A$ (`frontier A`) is always closed, its interior need not be empty for an arbitrary subset $A$. For example, in $X = \mathbb{R}$, taking $A = \mathbb{Q}$ gives $\overline{\mathbb{Q}} = \mathbb{R}$ and $\mathrm{Int}(\mathbb{Q}) = \emptyset$, so $\partial \mathbb{Q} = \mathbb{R}$, whose interior is $\mathbb{R} \neq \emptyset$. By contrast, $\partial A$ is a boundary set if and only if $\mathrm{Int}(\partial A) = \emptyset$, which holds whenever $A$ is closed or open (and in particular for every compact set $K_n$ in a Hausdorff space, as used for $C_n = \partial K_n$ on line 208).
- **Lean counterexample**: `Papers.arxiv_2011_05584.not_isBoundarySet_frontier_ratCast_range` and `Papers.arxiv_2011_05584.exists_set_real_not_isBoundarySet_frontier` in `Papers/arxiv_2011_05584/BoundarySets.lean`.
- **Amended statements**: `Papers.arxiv_2011_05584.isBoundarySet_frontier_iff`, `IsClosed.isBoundarySet_frontier`, `IsOpen.isBoundarySet_frontier`, and `IsCompact.isBoundarySet_frontier` in `Papers/arxiv_2011_05584/BoundarySets.lean`.

---

### 2. Lemma 1.3 (`main.tex`, Section 1, lines 137–141; `arXiv:2011.05584v1`)

- **Compiled statement**: *"Let $f$ be a continuous map of a topological space $X$ into a topological space $Y$. If $A \subset X$ is a boundary set and if $f(A)$ is a closed set, then $f(A)$ is a boundary set in $Y$."*
- **Mathematical note**: Line 141 argues that if $G \subseteq f(A)$ is open in $Y$, then $f^{-1}(G)$ is an open subset of $A$. In general, $G \subseteq f(A)$ implies $f^{-1}(G) \subseteq f^{-1}(f(A))$, which is guaranteed to lie inside $A$ when $A$ is $f$-saturated ($f^{-1}(f(A)) \subseteq A$, for instance when $f$ is injective), but not for general continuous projections. Taking $X = \mathbb{R}^2$, $Y = \mathbb{R}$, $f = \mathrm{Prod.fst}$, and $A = [0, 1] \times \{0\}$ gives a compact boundary set $A \subset \mathbb{R}^2$ whose image $f(A) = [0, 1]$ is closed in $\mathbb{R}$ with nonempty interior $(0, 1)$.
- **Lean counterexample**: `Papers.arxiv_2011_05584.not_isBoundarySet_fst_image_lemma13CounterexampleSet` and `Papers.arxiv_2011_05584.exists_continuous_isBoundarySet_isClosed_image_not_isBoundarySet` in `Papers/arxiv_2011_05584/BoundarySets.lean`.
- **Amended statements**: `Papers.arxiv_2011_05584.IsBoundarySet.image_of_preimage_image_subset` (under the saturation hypothesis $f^{-1}(f(A)) \subseteq A$) and `Papers.arxiv_2011_05584.IsBoundarySet.image_of_injective` (when $f$ is injective) in `Papers/arxiv_2011_05584/BoundarySets.lean`.

---

### 3. Theorem 1.4(i) (`main.tex`, Section 1, lines 143 and 148; `arXiv:2011.05584v1`)

- **Compiled statement**: *"If $E \subset \mathbf{C}$ is a compact boundary set, then $\varphi(E) = 0$."*
- **Mathematical note**: Because $\mathbf{C} = \{x \in C([0, 1], \mathbb{R}) : x(0) = 0\}$ is an infinite-dimensional Banach space (`not_finiteDimensional_wienerPath0`), Riesz's lemma implies that no compact subset of $\mathbf{C}$ can contain a closed ball of positive radius; consequently, *every* compact subset $E \subseteq \mathbf{C}$ is closed with empty interior and is therefore a compact boundary set (`IsCompact.isBoundarySet_wienerPath0`). Meanwhile, $\sup_{K \subseteq \mathbf{C},\, K \text{ compact}} \varphi(K) = \mu(\mathbf{C}) = 1$, so for every sequence $t : \mathbb{N} \to (0, 1]$ with dense range in $[0, 1]$ (including `ratDenseSeq`), there exists a compact boundary set $E \subseteq \mathbf{C}$ satisfying $\varphi(E) \ge 1/2 > 0$. (In addition, on line 148, even when a projection $\pi_{t_1, \dots, t_r}(E) \subseteq \mathbb{R}^r$ is closed with empty interior, such a set need not have Lebesgue measure zero — e.g. a fat Cantor set — unless its Lebesgue measure is explicitly zero.)
- **Lean counterexample**: `Papers.arxiv_2011_05584.exists_isCompact_isBoundarySet_half_le_compactPhiReal`, `exists_isCompact_isBoundarySet_compactPhiReal_pos`, `exists_isCompact_isBoundarySet_compactPhiReal_ratDenseSeq_pos`, and `not_forall_isCompact_isBoundarySet_compactPhiReal_eq_zero` in `Papers/arxiv_2011_05584/WienerMeasure.lean`.
- **Amended statements**: Whenever a finite-dimensional coordinate projection $\pi_{t_1, \dots, t_r}(E)$ has Lebesgue measure zero in $\mathbb{R}^r$, absolute continuity of the non-degenerate $r$-variate Gaussian distribution $\nu_{t_1, \dots, t_r}$ with respect to Lebesgue measure implies $\varphi(E) = 0$ (`compactPhiReal_eq_zero_of_volume_coordProj_image_eq_zero` and `compactPhiReal_eq_zero_of_iUnion_volume_coordProj_image_eq_zero` in `Papers/arxiv_2011_05584/CompactSetFunction.lean`). In particular, $\varphi(E) = 0$ holds for every subset $E$ contained in a finite-dimensional linear subspace of $\mathbf{C}$ (`compactPhiReal_eq_zero_of_subset_finiteDimensional`).

---

### 4. Theorem 1.4(ii) (`main.tex`, Section 1, lines 144 and 149; `arXiv:2011.05584v1`)

- **Compiled statement**: *"Let $K_n, n \ge 1$ be compact boundary sets and let $K_n \to K$ where $K$ is a compact set. Then $\varphi(K) = 0$."*
- **Mathematical note**: Taking the constant sequence $K_n = E$ for any compact set $E \subseteq \mathbf{C}$ with $\varphi(E) \ge 1/2 > 0$ gives compact boundary sets converging to $E$ (both monotonically and in Hausdorff distance) while $\varphi(E) > 0$. In Section 2 (line 207), Theorem 1.4(ii) is invoked specifically for an increasing sequence of compact sets $K \cap K_n \uparrow K$ of $\varphi$-value zero. Replacing the boundary-set condition on $K_n$ by $\varphi(K_n) = 0$ under monotone increasing convergence $K_n \uparrow K$ yields $\varphi(K) = 0$.
- **Lean counterexample**: `Papers.arxiv_2011_05584.exists_seq_isCompact_isBoundarySet_compactPhiReal_pos` and `Papers.arxiv_2011_05584.not_forall_seq_isCompact_isBoundarySet_compactPhiReal_eq_zero` in `Papers/arxiv_2011_05584/WienerMeasure.lean`.
- **Formalized statement**: `Papers.arxiv_2011_05584.compactPhiReal_eq_zero_of_monotone_isCompact_iUnion_eq` in `Papers/arxiv_2011_05584/WienerMeasure.lean`.

---

### 5. Theorem 2.2(i) (`main.tex`, Section 2, lines 202 and 207; `arXiv:2011.05584v1`)

- **Compiled statement**: *"Let $K_n \uparrow, K_n$ be a compact boundary set for $n \ge 1$. If $A = \bigcup_{n=1}^\infty K_n$, then $\mu(A) = 0$."*
- **Mathematical note**: Because every compact subset of $\mathbf{C}$ is a compact boundary set (`IsCompact.isBoundarySet_wienerPath0`), an increasing compact measure-theoretic exhaustion $(K_n)$ of $\mathbf{C}$ satisfies $\mu\big(\bigcup_{n=1}^\infty K_n\big) = 1 > 0$ (though not a setwise exhaustion $\bigcup_{n=1}^\infty K_n = \mathbf{C}$, which is impossible by the Baire category theorem; even a constant sequence $K_n = E$ with $\varphi(E) \ge 1/2$ gives $\mu(\bigcup_n K_n) \ge 1/2 > 0$). Replacing the boundary-set assumption with $\varphi(K_n) = 0$ for all $n$ (for instance when each $K_n$ lies in a finite-dimensional subspace of $\mathbf{C}$) preserves the compact-inner-approximation proof on line 207 and yields $\mu\big(\bigcup_{n=1}^\infty K_n\big) = 0$.
- **Lean counterexample**: `Papers.arxiv_2011_05584.exists_monotone_isCompact_isBoundarySet_wienerSetFunReal_iUnion_pos` and `Papers.arxiv_2011_05584.not_forall_monotone_isCompact_isBoundarySet_wienerSetFunReal_iUnion_eq_zero` in `Papers/arxiv_2011_05584/WienerMeasure.lean`.
- **Amended statements**: `Papers.arxiv_2011_05584.wienerSetFunReal_iUnion_eq_zero_of_monotone_isCompact` and `Papers.arxiv_2011_05584.wienerSetFunReal_iUnion_eq_zero_of_subset_finiteDimensional` in `Papers/arxiv_2011_05584/WienerMeasure.lean`.

---

### Proof-Level Notes (Statements Hold Unchanged)

- **Lemma 1.2 (`main.tex`, lines 113–121)**: For disjoint compact sets $K_1, K_2 \subseteq \mathbf{C}$, the finite-dimensional projections $\pi_{t_1, \dots, t_n}(K_1)$ and $\pi_{t_1, \dots, t_n}(K_2)$ need not be disjoint at every finite $n$, but compactness of $K_1, K_2$ and density of $T$ imply that they are disjoint for all sufficiently large $n$ (`exists_forall_ge_disjoint_coordProj_image`), so $\varphi(K_1 \cup K_2) = \varphi(K_1) + \varphi(K_2)$ (`compactPhiReal_union`) holds as stated.
- **Lemma 2.1, Case 2 (`main.tex`, lines 196–197)**: For disjoint Borel sets $A, B \in \mathfrak{C}$ with $d(A, B) = 0$ and a compact subset $K \subseteq A \cup B$, the intersections $K \cap A$ and $K \cap B$ need not be compact individually (a convergent sequence in $K \cap B$ can converge to a point of $K \cap A \subseteq K$, so compactness of $K$ does not imply compactness of $K \cap A$ and $K \cap B$). Finite additivity $\mu(A \cup B) = \mu(A) + \mu(B)$ nevertheless holds unconditionally (`wienerSetFunReal_union`).
- **Section 2 proofs (tightness $\mu(\mathbf{C}) = 1$, Lemma 2.1, Theorem 2.2(ii)–(iii), Theorem 2.3, Theorem 2.4, Remark 5)**: Because the paper's Section 2 prose appeals to the unguarded boundary-set claims in Theorem 1.4(i)–(ii) and Theorem 2.2(i), relies on the Case 2 compactness claim in Lemma 2.1, and infers $\mu(\mathbf{C}) = 1$ on line 247 directly from line 96's $\varphi(\mathbf{C}) = 1$ without a tightness proof (alongside minor cross-reference typos on line 233 citing Theorem 1.4(ii) where Theorem 2.2(i) is intended and line 243 citing Theorem 2.3(i) where Theorem 2.3(ii) is needed for a general Borel union), the formalization establishes Section 2 **standalone and elementarily directly from $\varphi$ and $\mu$** without appealing to `Donsker` or any pre-existing Wiener measure:
  1. Tightness $\mu(\mathbf{C}) = 1$ (`wienerOuterSetFun_univ`, `wienerSetFunReal_univ` in `Tightness.lean`) is proved from Arzelà–Ascoli compactness of $(1/8)$-Hölder balls (`isCompact_holderCompactSet`) and a uniform finite-set Gaussian 4th-moment dyadic chaining bound (`compactPhi_holderCompactSet_ge`).
  2. Finite and countable Borel additivity (`wienerOuterSetFun_union`, `wienerOuterSetFun_iUnion` in `WienerMeasure.lean`) are proved via Carathéodory compact splitting (`IsCompactSplit`) using `compactPhi_union` and upper continuity `tendsto_compactPhi_iInter_of_antitone` on compact neighborhoods $\{x \in K : d(x, K \setminus U) \le 1/(n+1)\}$.
  3. Theorem 2.4 (`pakshirajanWienerMeasure` via `Measure.ofMeasurable`) and monotone continuity (Theorems 2.2(ii)–(iii), 2.3(i)–(ii)) follow directly on the intrinsic measure, and Remark 5 (`map_coordProj_pakshirajanWienerMeasure`, `isWienerMeasure_map_subtype_val_pakshirajanWienerMeasure`) is proved via prefix projections and characteristic-function convergence along dense sequences.
  4. `CanonicalBridge.lean` provides an optional post-hoc comparison identifying `pakshirajanWienerMeasure` with `canonicalWienerMeasure0` / `ProbabilityTheory.stdWienerMeasure`.

## Source & Attribution

- **Title**: *An elementary construction of the Wiener measure*
- **Authors**: R. P. Pakshirajan and M. Sreehari
- **Copyright**: Copyright © 2020 R. P. Pakshirajan and M. Sreehari (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: https://arxiv.org/abs/2011.05584 (`arXiv:2011.05584v1`, submitted 2020-11-11, `math.PR`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed under CC BY 4.0 and provided on an "as-is" and "as-available" basis without warranties of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2011_05584/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from `arXiv:2011.05584v1`, translating its mathematical definitions, lemmas, theorems, and remarks into Lean 4 and documenting auxiliary boundary-set discrepancies with formal counterexamples and repaired statements. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, equations, lemmas, theorems, and mathematical remarks of `arXiv:2011.05584v1` under standard Lean axioms only (zero custom axioms or external megatheorems, and zero conditional conjecture assumptions):

- **Path space and finite-dimensional Gaussian cylinder structure**: The Banach and Polish space $\mathbf{C} = \{x \in C([0, 1], \mathbb{R}) : x(0) = 0\}$ (`WienerPath0`) with supremum norm $\|x\| = \sup_{0 \le t \le 1} |x(t)|$ and Borel $\sigma$-field $\mathfrak{C}$; coordinate projections $\pi_{t_1, \dots, t_k} : \mathbf{C} \to \mathbb{R}^k$ (`coordProj`) into Euclidean space `EuclideanSpace ℝ (Fin k)`; centered $k$-variate Gaussian distributions $\nu_{t_1, \dots, t_k}$ (`fddGaussian`) with positive-definite covariance $(\min\{t_j, t_r\})_{j, r}$ (`bmCovMatrix`, `posDef_bmCovMatrix`) and Lebesgue density $f_{t_1, \dots, t_k}$ (`fddDensityReal`); and cylinder probability measures $\alpha_{t_1, \dots, t_k}$ (`cylMeasure`) on $\pi_{t_1, \dots, t_k}^{-1}(\mathfrak{R}^k)$.
- **Compact set function $\varphi$ (Section 1)**: For any sequence $t : \mathbb{N} \to [0, 1]$ with dense range in $[0, 1]$, every compact subset $K \subseteq \mathbf{C}$ satisfies the cylindrical intersection identity (Equation (1)) $K = \bigcap_{n=1}^\infty \pi_{t_1, \dots, t_n}^{-1}\big(\pi_{t_1, \dots, t_n}(K)\big)$ (`eq_iInter_preimage_image_coordProj_of_isCompact`), the cylinder probabilities decrease monotonically (Theorem 1.1, `antitone_cylMeasure_preimage_image_of_isCompact`) to $\varphi(K)$ (Equation (2), `tendsto_cylMeasure_toReal_compactPhiReal`), $\varphi$ is nonnegative, monotone, finitely additive on disjoint compact sets (Lemma 1.2 & Remark 1, `compactPhiReal_union`, `compactPhiReal_biUnion_finset`), and continuous from above along decreasing compact sequences $K_n \downarrow K$ (Theorem 1.4(iii), `tendsto_compactPhiReal_iInter_of_antitone`).
- **Elementary tightness and inner-regular Borel extension $\mu$ (Section 2)**: Defining $\mu(A) = \sup_{K \subseteq A,\, K \text{ compact}} \varphi(K)$ (Equation (4), `wienerOuterSetFun`, `wienerSetFunReal`), the formalization establishes $\mu(\mathbf{C}) = 1$ elementarily via compact Hölder balls and Gaussian 4th-moment dyadic chaining (`Tightness.lean`), finite and countable Borel additivity via Carathéodory compact splitting (`wienerOuterSetFun_union`, `wienerOuterSetFun_iUnion`), set-difference formulas on $\mathfrak{C}$ (`wienerSetFunReal_diff`), upward continuity along compact and Borel sequences (Theorems 2.2(ii)–(iii) & 2.3(i)–(ii), `tendsto_wienerSetFunReal_of_monotone_isCompact_iUnion_eq`, `tendsto_wienerSetFunReal_iUnion_of_monotone_isCompact`, `tendsto_wienerSetFunReal_of_monotone_measurableSet_iUnion_eq_isCompact`, `tendsto_wienerSetFunReal_iUnion_of_monotone_measurableSet`), monotone compact approximation (`exists_monotone_isCompact_subset_tendsto_wienerSetFunReal`), and the radial segment examples of Remark 2 (`rayTruncSet`, `rayUnitSet`, `rayTruncAugSet`).
- **Main theorem and Wiener identification (Theorem 2.4 & Remark 5)**: Constructing the Borel measure `pakshirajanWienerMeasure` directly from `wienerOuterSetFun` via `Measure.ofMeasurable`, we prove standalone that it is a probability measure on $\mathfrak{C}$ (`isProbabilityMeasure_pakshirajanWienerMeasure`), that every finite-dimensional coordinate vector $\pi_{u_1, \dots, u_p}$ has the centered $p$-variate normal distribution with covariance $\min\{u_j, u_r\}$ (`map_coordProj_pakshirajanWienerMeasure`, `hasLaw_coordProj_pakshirajanWienerMeasure`, `covariance_eval_pakshirajanWienerMeasure`), and that its pushforward to $C([0, 1], \mathbb{R})$ satisfies `ProbabilityTheory.IsWienerMeasure 1` (`isWienerMeasure_map_subtype_val_pakshirajanWienerMeasure`), instantiated concretely at `ratDenseSeq` (`ratPakshirajanWienerMeasure`) and compared post hoc with `ProbabilityTheory.stdWienerMeasure` (`map_subtype_val_pakshirajanWienerMeasure` in `CanonicalBridge.lean`).
- **Boundary-set discrepancies (`## Formalization Notes`)**: Auxiliary claims asserting that continuous closed images of boundary sets remain boundary sets (Lemma 1.3) and that compact boundary sets in $\mathbf{C}$ have vanishing $\varphi$- and $\mu$-values (Theorems 1.4(i)–(ii) and 2.2(i)) are accompanied by formal counterexamples on genuine carriers and sharp amended statements; see `## Formalization Notes`.

## Module Overview

| Source section (`main.tex`) | Lean module | Key contents |
|:--- |:--- |:--- |
| Section 1 (lines 45–57, 91–96) & Section 2 (Equation (4), lines 176–182) | `Papers/arxiv_2011_05584/Defs.lean` | `WienerPath0`, `coordProj`, `bmCovMatrix`, `posDef_bmCovMatrix`, `fddGaussian`, `fddDensityReal`, `cylMeasure`, `compactPhi`, `wienerOuterSetFun`, `ratDenseSeq` |
| Section 1 (lines 135–141, Lemma 1.3) & Section 2 (line 212) | `Papers/arxiv_2011_05584/BoundarySets.lean` | `IsBoundarySet`, finite unions, frontier criteria, saturated repair & counterexample for Lemma 1.3, `IsCompact.isBoundarySet_of_not_finiteDimensional` |
| Section 1 (Equation (1), Theorem 1.1, Equation (2), Lemma 1.2, Remark 1, Theorem 1.4) | `Papers/arxiv_2011_05584/CompactSetFunction.lean` | Cylindrical intersection (1), monotonicity & limit (2), compact additivity, Lebesgue-null / finite-dimensional vanishing repairs, continuity from above $K_n \downarrow K$ |
| Section 2 (tightness $\mu(\mathbf{C}) = 1$, line 247) | `Papers/arxiv_2011_05584/Tightness.lean` | `holderCompactSet`, `isCompact_holderCompactSet` (Arzelà–Ascoli), piecewise linear interpolation, finite-set Gaussian 4th-moment dyadic chaining, `compactPhi_holderCompactSet_ge`, `wienerOuterSetFun_univ`, `wienerSetFunReal_univ` |
| Section 2 (Lemma 2.1, Remark 3, Theorems 2.2–2.4, Remark 5) & Theorem 1.4(i, ii) counterexamples | `Papers/arxiv_2011_05584/WienerMeasure.lean` | Standalone Carathéodory compact-splitting Borel additivity, boundary-set counterexamples & monotone-union repairs, `pakshirajanWienerMeasure`, Brownian marginals, `IsWienerMeasure 1`, `ratPakshirajanWienerMeasure` |
| Section 2 (Equation (4) properties, Remark 2, lines 180–184) & post-hoc canonical comparison | `Papers/arxiv_2011_05584/CanonicalBridge.lean` | Monotone compact exhaustion, unit ramp & radial segment examples, `canonicalWienerMeasure0`, post-hoc identification `map_subtype_val_pakshirajanWienerMeasure` & `pakshirajanWienerMeasure_eq_canonicalWienerMeasure0` |

## Source-to-Lean Correspondence

| Compiled TeX item | `main.tex` span | Lean declaration(s) |
|:--- |:--- |:--- |
| Equation (1) | `main.tex:62-64` | `Papers.arxiv_2011_05584.eq_iInter_preimage_image_coordProj_of_isCompact` |
| Theorem 1.1 | `main.tex:69-73` | `Papers.arxiv_2011_05584.antitone_cylMeasure_preimage_image_of_isCompact` |
| Equation (2) | `main.tex:91-96` | `Papers.arxiv_2011_05584.compactPhi`, `Papers.arxiv_2011_05584.tendsto_cylMeasure_toReal_compactPhiReal`, `Papers.arxiv_2011_05584.compactPhiReal_univ` |
| Lemma 1.2 | `main.tex:99-129` | `Papers.arxiv_2011_05584.compactPhiReal_union`, `Papers.arxiv_2011_05584.exists_forall_ge_disjoint_coordProj_image` |
| Remark 1(a–c) | `main.tex:130-133` | `Papers.arxiv_2011_05584.compactPhiReal_biUnion_finset`, `Papers.arxiv_2011_05584.compactPhiReal_nonneg`, `Papers.arxiv_2011_05584.compactPhiReal_mono` |
| Definition & frontier remark | `main.tex:135-136` | `Papers.arxiv_2011_05584.IsBoundarySet`, `Papers.arxiv_2011_05584.isBoundarySet_frontier_iff`, `Papers.arxiv_2011_05584.not_isBoundarySet_frontier_ratCast_range` |
| Lemma 1.3 | `main.tex:137-141` | `Papers.arxiv_2011_05584.IsBoundarySet.image_of_preimage_image_subset`, `Papers.arxiv_2011_05584.not_isBoundarySet_fst_image_lemma13CounterexampleSet` |
| Theorem 1.4(i) | `main.tex:143,148` | `Papers.arxiv_2011_05584.not_forall_isCompact_isBoundarySet_compactPhiReal_eq_zero`, `Papers.arxiv_2011_05584.compactPhiReal_eq_zero_of_volume_coordProj_image_eq_zero`, `Papers.arxiv_2011_05584.compactPhiReal_eq_zero_of_subset_finiteDimensional` |
| Theorem 1.4(ii) | `main.tex:144,149` | `Papers.arxiv_2011_05584.not_forall_seq_isCompact_isBoundarySet_compactPhiReal_eq_zero`, `Papers.arxiv_2011_05584.compactPhiReal_eq_zero_of_monotone_isCompact_iUnion_eq` |
| Theorem 1.4(iii) | `main.tex:145,150-173` | `Papers.arxiv_2011_05584.tendsto_compactPhiReal_iInter_of_antitone` |
| Equation (4) | `main.tex:177-182` | `Papers.arxiv_2011_05584.wienerOuterSetFun`, `Papers.arxiv_2011_05584.wienerSetFunReal`, `Papers.arxiv_2011_05584.exists_monotone_isCompact_subset_tendsto_wienerSetFunReal` |
| Remark 2 | `main.tex:183-184` | `Papers.arxiv_2011_05584.iUnion_rayTruncSet_ssubset_rayUnitSet`, `Papers.arxiv_2011_05584.tendsto_wienerSetFunReal_rayTruncSet`, `Papers.arxiv_2011_05584.iUnion_rayTruncAugSet_eq_rayUnitSet` |
| Lemma 2.1 | `main.tex:186-197` | `Papers.arxiv_2011_05584.wienerSetFunReal_union` |
| Remark 3(a, b) | `main.tex:198-200` | `Papers.arxiv_2011_05584.wienerSetFunReal_biUnion_finset`, `Papers.arxiv_2011_05584.wienerSetFunReal_diff` |
| Theorem 2.2(i) | `main.tex:202,207` | `Papers.arxiv_2011_05584.not_forall_monotone_isCompact_isBoundarySet_wienerSetFunReal_iUnion_eq_zero`, `Papers.arxiv_2011_05584.wienerSetFunReal_iUnion_eq_zero_of_monotone_isCompact` |
| Theorem 2.2(ii) | `main.tex:203,208-213` | `Papers.arxiv_2011_05584.tendsto_wienerSetFunReal_of_monotone_isCompact_iUnion_eq` |
| Theorem 2.2(iii) | `main.tex:204,214-218` | `Papers.arxiv_2011_05584.tendsto_wienerSetFunReal_iUnion_of_monotone_isCompact` |
| Theorem 2.3(i) | `main.tex:222,228-233` | `Papers.arxiv_2011_05584.tendsto_wienerSetFunReal_of_monotone_measurableSet_iUnion_eq_isCompact` |
| Theorem 2.3(ii) | `main.tex:223,234-238` | `Papers.arxiv_2011_05584.tendsto_wienerSetFunReal_iUnion_of_monotone_measurableSet`, `Papers.arxiv_2011_05584.tendsto_wienerSetFunReal_of_monotone_measurableSet_iUnion_eq` |
| Theorem 2.4 | `main.tex:239-247` | `Papers.arxiv_2011_05584.pakshirajanWienerMeasure`, `Papers.arxiv_2011_05584.isProbabilityMeasure_pakshirajanWienerMeasure`, `Papers.arxiv_2011_05584.wienerSetFunReal_univ`, `Papers.arxiv_2011_05584.hasSum_wienerSetFunReal_iUnion` |
| Remark 5(i, ii) | `main.tex:248-251` | `Papers.arxiv_2011_05584.map_coordProj_pakshirajanWienerMeasure`, `Papers.arxiv_2011_05584.covariance_eval_pakshirajanWienerMeasure`, `Papers.arxiv_2011_05584.isWienerMeasure_map_subtype_val_pakshirajanWienerMeasure`, `Papers.arxiv_2011_05584.map_subtype_val_pakshirajanWienerMeasure` |

## Verification

From the package directory:

```bash
lake build --no-ansi -q Papers_arxiv_2011_05584
```
