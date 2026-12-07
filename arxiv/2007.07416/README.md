# On Metric Spaces with Given Transfinite Asymptotic Dimensions (`arXiv:2007.07416v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete, `sorry`-free Lean 4 formalization of Yan Wu, Jingming Zhu, and Taras Radul, *"On metric spaces with given transfinite asymptotic dimensions"* (`arXiv:2007.07416v4`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record minor formal discrepancies and convention alignments encountered when formalizing Yan Wu, Jingming Zhu, and Taras Radul, *"On metric spaces with given transfinite asymptotic dimensions"* (`arXiv:2007.07416v4`, `main.tex`), together with the exact formulations proved in Lean 4 (`namespace Papers.arxiv_2007_07416`).

### 1. Finite Ordinal Case in Remark 3.2 (`main.tex:305–310`, Bullet 1)

- **Source statement**: For every countable ordinal $\xi = \gamma(\xi) + n(\xi)$, Remark 3.2 states that $\sigma \in S_\xi$ whenever $\sigma \in \mathrm{Fin}\,\mathbb{N}$ satisfies $|\sigma| \le n(\xi) + 1$.
- **Note**: For infinite countable ordinals $\xi \ge \omega$, the inductive clause (`main.tex:300`) applies and $K(\sigma, n(\xi)) = \varnothing$ whenever $|\sigma| \le n(\xi) + 1$, so $\sigma \in S_\xi$ holds (`remarkadd_infinite`). However, for finite ordinals $\xi = n \in \mathbb{N}$ ($\gamma(n) = 0$ and $n(n) = n$), the base clause (`main.tex:299`) defines $S_n = \{\sigma \in \mathrm{Fin}\,\mathbb{N} \mid |\sigma| \le n\}$. Taking $n = 1$ and $\sigma = \{1, 2\}$ gives $|\sigma| = 2 \le n(1) + 1$, whereas $\{1, 2\} \notin S_1$ (indeed $\mathrm{Ord}\,S_1 = 1$).
- **Formalization & Counterexample**:
  - `Papers.arxiv_2007_07416.remarkadd_finite` proves $\sigma \in S_n \iff |\sigma| \le n$ for finite $n$.
  - `Papers.arxiv_2007_07416.remarkadd_infinite` proves $\sigma \in S_\xi$ whenever $\omega \le \xi < \omega_1$ and $|\sigma| \le n(\xi) + 1$.
  - `Papers.arxiv_2007_07416.not_mem_familyS_one_one_two` exhibits the explicit counterexample `({1, 2} : Finset ℕ+) ∉ familyS 1`.

### 2. Fundamental-Sequence Argument in Lemma 3.5 (`main.tex:419–432`, Lines `427–428`)

- **Source statement**: In the inductive step of Lemma 3.5 for a countable ordinal $\xi = \gamma(\xi) + n(\xi)$, the proof writes $\zeta_l(\xi)$ in place of $\zeta_l(\gamma(\xi))$.
- **Note**: Fundamental sequences $\zeta_l(\alpha)$ are defined only for limit ordinals $\alpha$ (`main.tex:287–290`), whereas $\xi$ may be a successor ordinal ($n(\xi) > 0$).
- **Formalization**: `Papers.arxiv_2007_07416.mem_familyS_of_pointwiseLE` evaluates `fundamentalSeq` on the limit part `Ordinal.limitPart ξ` ($\gamma(\xi)$), matching the definition of $S_\xi$ at `main.tex:300`.

### 3. Shift `+ 1` in the $n(\xi) = 0$ Branch of Lemma 3.4 (`main.tex:372–413`, Line `398`)

- **Source statement**: In the limit-ordinal case $n(\xi) = 0$, the subcase $i(\{a\} \sqcup \sigma, 0) = a$ yields $\sigma \in S_{\zeta_l(\gamma(\xi)) + l}$, and line `402` deduces $S_\xi^a \subseteq \bigcup_{l=1}^a S_{\zeta_l(\gamma(\xi)) + l + 1}$ by citing Lemma 3.3.
- **Note**: Lemma 3.3 is stated only for limit ordinals $\gamma$, whereas $\zeta_l(\gamma(\xi))$ may equal $0$ (for example, when $\gamma(\xi) = \omega$, where $\zeta_l(\omega) = 0$ at `main.tex:290`). For $\zeta_l(\gamma(\xi)) = 0$, the inclusion $S_l \subseteq S_{l+1}$ holds directly from the finite cardinality definition $|\sigma| \le l \implies |\sigma| \le l + 1$.
- **Formalization**: `Papers.arxiv_2007_07416.familyS_subset_add_one` proves $S_\alpha \subseteq S_{\alpha + 1}$ uniformly for all countable ordinals $\alpha < \omega_1$ (both finite and infinite), supporting `Papers.arxiv_2007_07416.ord_familyS_le`.

### 4. Boundary Case $\xi = 0$ in Theorem 3.3 (`main.tex:297, 687–689`)

- **Source statement**: Theorem 3.3 states that $\mathrm{coasdim}(X_\xi) = \xi$ and $\mathrm{trasdim}(X_\xi) = \xi$ "for every countable ordinal $\xi$."
- **Note**: The paper takes $\mathbb{N} = \{1, 2, \dots\}$ (`main.tex:297`), so $S_0 = \varnothing$ and $X_0 = \varnothing$. By the paper's own convention $\mathrm{coasdim}(\varnothing) = -1$ (`main.tex:251`), one has $\mathrm{coasdim}(X_0) = -1$ (`⊥` in `WithBot (WithTop Ordinal)`) rather than $0$, whereas $\mathrm{trasdim}(X_0) = 0$. For every nonzero countable ordinal $0 < \xi < \omega_1$, $X_\xi$ is nonempty and both identities hold as stated.
- **Formalization**:
  - `Papers.arxiv_2007_07416.coasdim_and_trasdim_spaceXi` proves $\mathrm{coasdim}(X_\xi) = \xi$ and $\mathrm{trasdim}(X_\xi) = \xi$ for every nonzero countable ordinal $0 < \xi < \omega_1$.
  - `Papers.arxiv_2007_07416.trasdim_spaceXi` proves $\mathrm{trasdim}(X_\xi) = \xi$ uniformly for all countable ordinals $\xi < \omega_1$ (including $\xi = 0$).
  - `Papers.arxiv_2007_07416.trasdim_spaceXi_zero`, `Papers.arxiv_2007_07416.coasdim_spaceXi_zero`, and `Papers.arxiv_2007_07416.not_coasdim_spaceXi_zero` record and witness the exact $\xi = 0$ boundary values (`Metric.trasdim (SpaceXi 0) = 0` and `Metric.coasdim (SpaceXi 0) = ⊥ ≠ 0`).

### 5. Empty-Space Boundary Case $X = \varnothing$ in Lemma 3.8 (`main.tex:679–684`)

- **Source statement**: Lemma 3.8 states that $\mathrm{trasdim}(X) \le \mathrm{coasdim}(X)$ for every metric space $X$ with $\mathrm{coasdim}(X) < \infty$.
- **Note**: Under the paper's conventions $\mathrm{trasdim}(\varnothing) = \mathrm{Ord}(\varnothing) = 0$ (`main.tex:173`) and $\mathrm{coasdim}(\varnothing) = -1$ (`main.tex:251`), the inequality fails for $X = \varnothing$ since $0 \not\le -1$. For every nonempty metric space $X$, the inequality holds unconditionally (including when $\mathrm{coasdim}(X) = \infty$).
- **Formalization**:
  - `Papers.arxiv_2007_07416.trasdim_le_coasdim` (recalling `Metric.trasdim_le_coasdim` from `PaperLib.Topology.Coarse.TransfiniteDimension`) proves $\mathrm{trasdim}(X) \le \mathrm{coasdim}(X)$ under `[Nonempty X]`.
  - `Metric.HasCoasdimLE.trasdim_le` proves `Metric.HasCoasdimLE γ X → Metric.trasdim X ≤ γ` without `[Nonempty X]`.
  - `Papers.arxiv_2007_07416.not_trasdim_le_coasdim_spaceXi_zero` witnesses the empty-space boundary case on `SpaceXi 0` (`Metric.HasCoasdimLE 0 (SpaceXi 0)` holds, while `Metric.trasdim (SpaceXi 0) ≰ Metric.coasdim (SpaceXi 0)`).

### 6. Non-Strict vs. Strict $r$-Disjointness (`main.tex:126, 221–228, 253, 498–503, 554–557`)

- **Source statement**: Section 2 (`main.tex:126`) defines a family $\mathcal{U}$ to be $r$-disjoint if $d(U, V) \ge r$ for distinct $U, V \in \mathcal{U}$, whereas the shared `PaperLib` predicate `Metric.IsScaleDisjointFamily r 𝒰` uses strict inequality $r < \mathrm{dist}(x, y)$.
- **Note**: For fixed scales, non-strict $r$-disjointness is strictly weaker than strict $r$-disjointness (so Lemma 3.7's hypothesis is weaker and Proposition 3.2's fixed-$\tau$ conclusion is stronger under non-strict $r$-disjointness). However, the asymptotic dimension invariants $\mathrm{trasdim}(X)$ and $\mathrm{coasdim}(X)$ are completely unchanged between the two conventions.
- **Formalization**:
  - `Papers.arxiv_2007_07416.IsNonStrictScaleDisjointFamily` captures `main.tex:126`'s non-strict $d(U, V) \ge r$.
  - `Papers.arxiv_2007_07416.partition2` (Lemma 3.7) and `Papers.arxiv_2007_07416.mem_trasdimTwoFamilyNonStrict_spaceTau` (Proposition 3.2) are proved directly under non-strict $r$-disjointness (with `mem_trasdimTwoFamily_spaceTau` as a direct corollary).
  - `Papers.arxiv_2007_07416.ord_trasdimFamilyNonStrict_eq_trasdim`, `Papers.arxiv_2007_07416.ord_trasdimTwoFamilyNonStrict_eq_trasdim`, and `Papers.arxiv_2007_07416.hasCoasdimLENonStrict_iff_hasCoasdimLE` prove exact equivalence of `Metric.trasdim` and `Metric.coasdim` under non-strict vs. strict $r$-disjointness.

## Source & Attribution

- **Title**: *On metric spaces with given transfinite asymptotic dimensions*
- **Author(s)**: Yan Wu, Jingming Zhu, Taras Radul
- **Copyright**: Copyright © 2020 Yan Wu, Jingming Zhu, Taras Radul (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2007.07416 (`arXiv:2007.07416v4`); arXiv math.GN (2020, revised 2022-01-20)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary & Scope

For every countable ordinal $\xi < \omega_1$, Wu, Zhu, and Radul construct:
1. An inclusive family $S_\xi$ of nonempty finite subsets of $\mathbb{N}_+$ with Borst ordinal rank $\mathrm{Ord}\,S_\xi = \xi$, together with its shifted copy $S_\xi[L] = \{\{k_0+2, \dots, k_s+2\} \mid \{k_0, \dots, k_s\} \in S_\xi\}$ of rank $\mathrm{Ord}\,S_\xi[L] = \xi$.
2. For each $\tau = \{k_0+2, \dots, k_m+2\} \in S_\xi[L]$, a finite-dimensional lattice subspace
   $$X_\tau = \left\{(x_0, \dots, x_m) \in (2^{k_0}\mathbb{Z})^{m+1} \;\middle|\; |\{j \mid x_j \notin 2^{k_p}\mathbb{Z}\}| \le p \text{ for all } 0 \le p \le m\right\}$$
   equipped with the $\ell^\infty$ sup-metric, satisfying $\tau \in A_2(X_\tau, d)$ under non-strict $2^i$-disjointness.
3. A disjoint-union metric space $X_\xi = \bigsqcup_{\tau \in S_\xi[L]} X_\tau$ whose metric combines the $\ell^\infty$ metric on $\bigoplus \mathbb{Z}$ with separation scales $s(\tau) = 2^{\max \tau}$, proving that for every nonzero countable ordinal $0 < \xi < \omega_1$,
   $$\mathrm{coasdim}(X_\xi) = \xi \quad \text{and} \quad \mathrm{trasdim}(X_\xi) = \xi.$$
   (At $\xi = 0$, $S_0 = \varnothing$ and $X_0 = \varnothing$, giving $\mathrm{trasdim}(X_0) = 0$ and $\mathrm{coasdim}(X_0) = -1$.)

All results are formalized on canonical shared carriers (`Borst.ord`, `Metric.trasdim`, `Metric.coasdim`, `Metric.HasCoasdimLE`, `Metric.IsEpsPartitionOn`, `Finsupp`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Organization

| Module | Contents |
|:--- |:--- |
| [`Papers.arxiv_2007_07416.Families`](Papers/arxiv_2007_07416/Families.lean) | Section 2 Borst rank preliminaries (Lemmas 2.1–2.4, Corollary 2.1), canonical fundamental sequences `fundamentalSeq`, tail/threshold operators `tailDrop` / `nthOrMax`, inductive families `familyS` ($S_\xi$) and `shiftedFamilyS` ($S_\xi[L]$), and Remark 3.2. |
| [`Papers.arxiv_2007_07416.FamilyRank`](Papers/arxiv_2007_07416/FamilyRank.lean) | Inductive family lemmas (Lemmas 3.1–3.5), Proposition 3.1 (`ord_familyS`, $\mathrm{Ord}\,S_\xi = \xi$), and Corollary 2.1 applied to $S_\xi[L]$ (`ord_shiftedFamilyS`, $\mathrm{Ord}\,S_\xi[L] = \xi$). |
| [`Papers.arxiv_2007_07416.SpaceTau`](Papers/arxiv_2007_07416/SpaceTau.lean) | Section 2 `trasdim`/`coasdim` preliminaries (Lemma 2.5, Remark 2.1, Lemma 2.6), non-strict $r$-disjointness (`IsNonStrictScaleDisjointFamily`), Lemma 3.6 (`engelking_cube_partition`), Lemma 3.7 (`partition2`), witness subspaces `SpaceTau` ($X_\tau$), and Proposition 3.2 (`mem_trasdimTwoFamilyNonStrict_spaceTau`, `mem_trasdimTwoFamily_spaceTau`). |
| [`Papers.arxiv_2007_07416.MainTheorem`](Papers/arxiv_2007_07416/MainTheorem.lean) | Sequence space `ℕ →₀ ℤ` with $\ell^\infty$ metric, isometric embeddings `embedTau` ($i_\tau$), disjoint-union spaces `SpaceXi` ($X_\xi$), Theorem 3.1 (`le_trasdim_spaceXi`), Theorem 3.2 (`hasCoasdimLE_spaceXi`, `coasdim_spaceXi_le`), Lemma 3.8 (`trasdim_le_coasdim`), and Theorem 3.3 (`coasdim_and_trasdim_spaceXi`, `trasdim_spaceXi`). |

## Statement Correspondence

All paper-specific declarations live in `namespace Papers.arxiv_2007_07416`. Line numbers refer to `main.tex` (`arXiv:2007.07416v4`).

| Source item (`main.tex`) | Lean declaration | Notes |
|:--- |:--- |:--- |
| Definition 2.1 (`main.tex:138-151`) | `asdimLE` | Finite asymptotic dimension $\mathrm{asdim}(X) \le n$ via `CoarseSpace.HasAsymptoticDimLE`. |
| Definition 2.2 (`main.tex:166-179`) | `borstOrd` | Borst ordinal rank $\mathrm{Ord}\,M$ via `Borst.ord`. |
| Lemmas 2.1–2.4 (`main.tex:185-206`) | `borst_ord_le_nat_iff`, `borst_ord_mono`, `borst_ord_union_le`, `borst_ord_le_of_map` | Recalled from `PaperLib.Topology.Coarse.BorstOrdinal`. |
| Corollary 2.1 (`main.tex:212-215`) | `borst_ord_subseq`, `ord_shiftedFamilyS` | Subsequence rank preservation; specialized to $S_\xi[L]$. |
| Definition 2.3 (`main.tex:217-233`) | `metricTrasdim`, `trasdimFamilyNonStrict`, `trasdimTwoFamilyNonStrict` | Transfinite asymptotic dimension $\mathrm{trasdim}(X) = \mathrm{Ord}\,A(X, d)$ (strict and non-strict). |
| Lemma 2.5 (`main.tex:235-240`) | `ord_trasdimFamilySet_eq_trasdimTwoFamilySet`, `ord_trasdimFamilyNonStrict_eq_trasdim`, `ord_trasdimTwoFamilyNonStrict_eq_trasdim` | Dyadic-scale invariance and non-strict vs. strict $r$-disjointness invariance. |
| Definition 2.4 (`main.tex:248-262`) | `metricCoasdim`, `HasCoasdimLENonStrict` | Complementary-finite asymptotic dimension $\mathrm{coasdim}(X)$ (strict and non-strict). |
| Remark 2.1 & Lemma 2.6 (`main.tex:263-273`) | `coasdim_le_natCast_iff_hasAsymptoticDimLE`, `coasdimSet_union`, `hasCoasdimLENonStrict_iff_hasCoasdimLE` | Agreement with `asdim`, union formula, and non-strict invariance. |
| Definition 3.1 ($S_\xi$, `main.tex:281-302`) | `fundamentalSeq`, `nthOrMax`, `tailDrop`, `familyS` | Inductive countable-rank Borst family $S_\xi \subseteq \mathrm{Finset}\,\mathbb{N}_+$. |
| Remark 3.2 (`main.tex:305-310`) | `remarkadd_finite`, `remarkadd_infinite`, `remarkadd_prelimit`, `remarkadd_cons`, `not_mem_familyS_one_one_two` | Separates finite $\xi = n$ ($|\sigma| \le n$) from infinite $\xi \ge \omega$ ($|\sigma| \le n(\xi)+1$); see Formalization Note 1. |
| Lemma 3.1 (`main.tex:312-316`) | `mem_familyS_fundamentalSeq_of_mem`, `mem_shiftedFamilyS_fundamentalSeq_of_mem` | Reduces $\tau \in S_\xi$ to $S_{\zeta_l(\gamma(\xi)) + l + n(\xi) + 1}$. |
| Lemma 3.2 (`main.tex:327-330`) | `isInclusive_familyS`, `isInclusive_shiftedFamilyS` | Downward closure of $S_\xi$ and $S_\xi[L]$ under nonempty subsets. |
| Lemma 3.3 (`main.tex:349-352`) | `familyS_add_mono_nat`, `familyS_subset_add_one` | Monotonicity $S_{\gamma+n} \subseteq S_{\gamma+m}$ for $n \le m$, plus uniform $S_\alpha \subseteq S_{\alpha+1}$. |
| Lemma 3.4 (`main.tex:372-375`) | `ord_familyS_le` | Upper bound $\mathrm{Ord}\,S_\xi \le \xi$ for all $\xi < \omega_1$. |
| Lemma 3.5 (`main.tex:419-432`) | `mem_familyS_of_pointwiseLE` | Upward closure under pointwise cardinality-preserving order `FinsetPointwiseLE`. |
| Proposition 3.1 (`main.tex:444-447`) | `ord_familyS` | Exact Borst rank $\mathrm{Ord}\,S_\xi = \xi$ for all $\xi < \omega_1$. |
| Definitions 3.2–3.3 (`main.tex:482-493`) | `isPartition`, `isEpsPartition` | Topological partition and metric $\varepsilon$-partition between opposite faces. |
| Lemma 3.6 (`main.tex:494-497`) | `engelking_cube_partition`, `exists_mem_cubeSet_of_forall_isPartitionOn` | Engelking cube partition theorem on $[0, B]^n$ via `PaperLib.Topology.Dimension.CubePartition`. |
| Lemma 3.7 (`main.tex:498-503`) | `partition2` | Iterated $\varepsilon$-partition construction on $[0, B]^n$ under non-strict $\varepsilon$-disjointness. |
| Shifted family $S_\xi[L]$ (`main.tex:540-541`) | `shiftedFamilyS`, `ord_shiftedFamilyS` | Shifted family under $n \mapsto n + 2$ with $\mathrm{Ord}\,S_\xi[L] = \xi$. |
| Definition 3.4 ($X_\tau$, `main.tex:548-552`) | `tauElem`, `tauExp`, `spaceTauSet`, `SpaceTau` | Bounded-defect lattice subspace $X_\tau \subseteq (\mathrm{Fin}\,\tau.\mathrm{card} \to \mathbb{Z})$. |
| Proposition 3.2 (`main.tex:554-557`) | `mem_trasdimTwoFamilyNonStrict_spaceTau`, `mem_trasdimTwoFamily_spaceTau` | $\tau \in A_2(X_\tau, d)$ under non-strict $2^i$-disjointness (and strict corollary) for every $\tau \in S_\xi[L]$. |
| Definition 3.5 ($\bigoplus \mathbb{Z}, i_\tau, X_\xi$, `main.tex:611-631`) | `finsuppIntDist`, `instMetricSpaceFinsuppInt`, `embedTau`, `isometry_embedTau`, `FamilySpace`, `instMetricSpaceFamilySpace`, `SpaceXi` | Finitely supported integer sequences `ℕ →₀ ℤ` with $\ell^\infty$ metric and disjoint-union space $X_\xi$. |
| Theorem 3.1 (`main.tex:643-646`) | `le_trasdim_spaceXi` | Lower bound $\xi \le \mathrm{trasdim}(X_\xi)$ for all $\xi < \omega_1$. |
| Theorem 3.2 (`main.tex:656-657`) | `hasCoasdimLE_spaceXi`, `coasdim_spaceXi_le` | Upper bound $\mathrm{coasdim}(X_\xi) \le \xi$ for all $\xi < \omega_1$. |
| Lemma 3.8 (`main.tex:679-684`) | `trasdim_le_coasdim`, `Metric.HasCoasdimLE.trasdim_le`, `not_trasdim_le_coasdim_spaceXi_zero` | $\mathrm{trasdim}(X) \le \mathrm{coasdim}(X)$ for nonempty $X$ (plus empty-space boundary witness); see Formalization Note 5. |
| Theorem 3.3 (`main.tex:687-689`) | `coasdim_and_trasdim_spaceXi`, `trasdim_spaceXi`, `trasdim_spaceXi_zero`, `coasdim_spaceXi_zero`, `not_coasdim_spaceXi_zero` | Exact realization $\mathrm{coasdim}(X_\xi) = \xi$ and $\mathrm{trasdim}(X_\xi) = \xi$ for $0 < \xi < \omega_1$ ($\mathrm{trasdim}(X_\xi) = \xi$ for all $\xi < \omega_1$, plus $\xi = 0$ boundary witness); see Formalization Note 4. |
