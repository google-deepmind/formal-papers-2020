# Combined Algebraic Properties in Gaussian and Quaternion Ring (`arXiv:2010.10306v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Aninda Chakraborty, *Combined Algebraic Properties in Gaussian and Quaternion Ring* (`arXiv:2010.10306v1`, 2020-10-18), formalized directly on canonical `Mathlib` and `PaperLib` carriers inside `namespace Papers.arxiv_2010_10306`.

## Formalization Notes

All notes below refer to the compiled LaTeX source of Aninda Chakraborty, *Combined Algebraic Properties in Gaussian and Quaternion Ring*, `arXiv:2010.10306v1` (`main.tex`, submitted 2020-10-18).

### 1. Missing Pairwise Disjointness Hypothesis in Lemma 2.15

- **Source location**: `main.tex:372-394`, Section 2.
- **Note**: The lemma assumes a sequence $\langle H_n \rangle_{n=1}^\infty$ in $\mathcal{P}_f(\mathbb{N})$ and asserts that for any $f \colon \mathbb{N} \to \mathbb{Z}[i]$ and $z \in \mathbb{Z}[i] \setminus \{0\}$, there exists a union subsystem $\langle G_n \rangle_{n=1}^\infty$ with $\sum_{t \in G_n} f(t) \in z\mathbb{Z}[i]$ for all $n$. In the proof (`main.tex:392`), the deduction
  $$z \mid \sum_{t \in K_n} \sum_{i \in H_t} f(i) \implies z \mid \sum_{t \in G_n} f(t)$$
  for $G_n = \bigcup_{t \in K_n} H_t$ implicitly assumes that the blocks $H_t$ are pairwise disjoint so that the union does not collapse overlapping indices.
- **Counterexample without disjointness**: Take $f(t) = 1$, $H_n = \{1\}$ for every $n \in \mathbb{N}_+$, and $z = 2 \in \mathbb{Z}[i] \setminus \{0\}$. Every block $H_n$ belongs to $\mathcal{P}_f(\mathbb{N}_+)$, yet every union subsystem $G$ satisfies $G_n = \bigcup_{t \in K_n} \{1\} = \{1\}$, giving $\sum_{t \in G_n} f(t) = 1 \notin 2\mathbb{Z}[i]$.
  - Formalized in `Papers/arxiv_2010_10306/GaussianIntegers.lean` as `Papers.arxiv_2010_10306.not_exists_unionSubsystem_sum_mem_mul_gaussianInt_of_non_disjoint`.
- **Amended formalization**: `Papers.arxiv_2010_10306.exists_unionSubsystem_sum_mem_mul_gaussianInt` includes the pairwise disjointness hypothesis `Pairwise (Function.onFun Disjoint H)`. In the downstream application (Lemma 2.16, `exists_disjoint_finsets_sum_mem_mul_gaussianInt`), the initial sequence $H_n = \{n\}$ is strictly ordered (hence pairwise disjoint), and `IsUnionSubsystem.max'_lt_min'` preserves strict ordering along each iterative extraction step.

### 2. Missing Nonzero Hypotheses in Lemma 3.2

- **Source location**: `main.tex:631-646`, Section 3.
- **Note**: The lemma states "Let $A \subseteq L$, and let $a, b \in L$" without excluding $a = 0$ or $b = 0$, and asserts that whenever $A$ is $\mathrm{central}^\ast$ in $(L, +)$, the preimages $a^{-1} A$, $A b^{-1}$, and $a^{-1} A b^{-1}$ are also $\mathrm{central}^\ast$ in $(L, +)$. Both the preceding Lemma 3.1 (`main.tex:614`) and the Gaussian-integer analogue Lemma 2.19 (`main.tex:486-489`) explicitly require nonzero multipliers ($a, b \in L \setminus \{0\}$ and $z \in \mathbb{Z}[i] \setminus \{0\}$), and the proof reference (`main.tex:645`, citing Lemma 2.19) relies on Lemma 3.1.
- **Counterexamples at $0$**: Let $A = L \setminus \{0\} = \{q \in \mathbb{H}[\mathbb{Z}] \mid q \neq 0\}$. Since $(L, +)$ is an infinite cancellative commutative group, every minimal additive idempotent ultrafilter on $L$ is nonprincipal, so $A$ belongs to every minimal additive idempotent and is therefore a proper $\mathrm{central}^\ast$ set (`isAddCentralStarSet_ne_zero_lipschitz`). Whenever $a = 0$ or $b = 0$, the multiplicative preimages $0^{-1} A$, $A 0^{-1}$, $0^{-1} A b^{-1}$, and $a^{-1} A 0^{-1}$ are empty, whereas $\emptyset$ is never $\mathrm{central}^\ast$:
  - `not_isAddCentralStarSet_zero_leftMulPreimage_lipschitz`
  - `not_isAddCentralStarSet_zero_rightMulPreimage_lipschitz`
  - `not_isAddCentralStarSet_zero_twoSidedMulPreimage_lipschitz`
  - `not_isAddCentralStarSet_twoSidedMulPreimage_zero_lipschitz`
  (all formalized in `Papers/arxiv_2010_10306/IntegerQuaternions.lean`).
- **Amended formalization**: `isAddCentralStarSet_leftMulPreimage_lipschitz` adds `a ≠ 0`, `isAddCentralStarSet_rightMulPreimage_lipschitz` adds `b ≠ 0`, and `isAddCentralStarSet_twoSidedMulPreimage_lipschitz` adds `a ≠ 0` and `b ≠ 0`. In Theorems 3.4 and 3.5 (`centralStar_minimalSeq_*`), all chosen terms and finite prefix products $AP(\langle x_n \rangle_{n=1}^k)$ are explicitly maintained nonzero by intersecting with $L \setminus \{0\}$ and using zero-divisor freedom of $\mathbb{H}[\mathbb{Z}]$ (`lipschitz_mul_ne_zero`).

### 3. Formalization Conventions and Minor Typographical Notes

- **Positive integer indexing**: Throughout `main.tex`, $\mathbb{N}$ denotes $\{1, 2, 3, \dots\}$ (for example `m ≥ 2` and `\mathcal{P}_f(\mathbb{N})` in finite sums and all-products). The formalization uses `ℕ+` (`PNat`) canonically.
- **Nonempty partition cells in Theorem 1.2**: `main.tex:80` asks for a finite partition $\mathcal{R}$ of $\mathbb{N}$; `hindman_pairwise_sum_prod_partition` explicitly enforces all standard partition conditions: nonempty cells (`∀ i, (R i).Nonempty`), full coverage (`(⋃ i, R i) = Set.univ`), and pairwise disjointness (`Pairwise (Function.onFun Disjoint R)`).
- **Minor LaTeX notation slips**: Purely typographical slips in the source LaTeX (such as `G_r` / `r` for `G_m` / `m` in Definition 2.6 at `main.tex:210-211`, `d` for `z` in the proof of Lemma 2.18(b) at `main.tex:470-471`, and `S` for `L` in the proof of Theorem 3.4 at `main.tex:675`) are resolved cleanly in the formal definitions and proofs without altering the mathematical content.

## Source & Attribution

- **Title**: *Combined Algebraic Properties in Gaussian and Quaternion Ring*
- **Author(s)**: Aninda Chakraborty
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2010.10306 (`arXiv:2010.10306v1`); arXiv math.CO (2020)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version formalized**: `arXiv:2010.10306v1` (`main.tex`, submitted 2020-10-18).
- **Axiom trust base**: All declarations are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, zero custom axioms, and zero megatheorems.
- **Coverage and amended statements**: Every definition, fact, lemma, and theorem from Sections 1–3 of `arXiv:2010.10306v1` is formalized. Two statements in the preprint (Lemma 2.15 and Lemma 3.2) omit hypotheses required for the stated conclusions; both are formalized in amended form alongside compiling counterexamples in `## Formalization Notes`.

## Canonical Shared Carriers & Reusable Prerequisites

- Positive natural numbers (`(\mathbb{N}, +)`): `ℕ+` (`PNat`).
- Gaussian integers & rationals: `GaussianInt` (`ℤ[i]`) and `QuadraticAlgebra ℚ (-1) 0` (`ℚ[i]`).
- Lipschitz integer quaternions: `Quaternion ℤ` (`ℍ[ℤ]`, via `PaperLib.NumberTheory.QuadraticForm.LipschitzQuaternion`).
- Stone–Čech semigroup, minimal kernels, `IP`/`IP*`, `J`-sets, `C`-sets, `C*`-sets, and `central*`-sets: `Ultrafilter S` (`open scoped UltrafilterSemigroup`), `AddSemigroup.minimalIdeal`, `AddSemigroup.IsMinimalIdempotentElem`, `Set.IsAddCentralSet`, `Set.IsAddCentralStarSet`, `Set.IsAddJSet`, `Ultrafilter.addJUltrafilters`, `Set.IsAddCSet`, `Set.IsAddCStarSet`, `Set.IsIPStar`, `Set.tailFinsetSums`, and `Ultrafilter.tailFinsetSumsClosure` from:
  - `PaperLib.Combinatorics.CentralSet.Basic`
  - `PaperLib.Combinatorics.CentralSet.StoneCech`
  - `PaperLib.Combinatorics.CentralSet.IdealKernel`
  - `PaperLib.Combinatorics.CentralSet.KernelTransport`
  - `PaperLib.Combinatorics.CentralSet.CSet`
  - `PaperLib.Combinatorics.IPSet.Basic`
  - `PaperLib.Combinatorics.Ramsey.CombinatoriallyRich`

## Modules

- `Papers/arxiv_2010_10306.lean`: umbrella module re-exporting all six files below.
- `Papers/arxiv_2010_10306/Defs.lean`: `FS`, `FP`, `PS`, `PP`, `IsSumSubsystem`, `IsUnionSubsystem`, `IsMinimalSeq`, `IsAlmostMinimalSeq`, `nonemptyListProd`, `allProductsPrefix`, `allProducts`, multiplicative preimages, and `gaussianIntToRat`.
- `Papers/arxiv_2010_10306/PartitionColoring.lean`: Hindman's finite coloring `colNat` and base-case contradictions (`case1_bounded_bVal`, `case2b_mid_bin`).
- `Papers/arxiv_2010_10306/HindmanPartition.lean`: Section 1 theorems (`hindman_theorem`, `hindman_pairwise_sum_prod_partition`).
- `Papers/arxiv_2010_10306/BackgroundSubsystems.lean`: Section 2 background theorems (Theorems 2.2, 2.4, 2.5, 2.8, 2.11, and `IP* → C* → central*`).
- `Papers/arxiv_2010_10306/GaussianIntegers.lean`: Section 2 Gaussian-integer theory (Fact 2.12 through Theorem 2.20, amended Lemma 2.15 + counterexample, and joint non-vacuity witness).
- `Papers/arxiv_2010_10306/IntegerQuaternions.lean`: Section 3 Lipschitz-quaternion theory (4-way interleaving, Lemma 3.1, amended Lemma 3.2 + counterexamples, Theorems 3.4–3.5, and joint non-vacuity witness).

## Paper-to-Lean Theorem Index

| Paper Item (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Theorem 1.1 (`L56-65`) | `Papers.arxiv_2010_10306.hindman_theorem` |
| Theorem 1.2 (`L79-84`) | `Papers.arxiv_2010_10306.hindman_pairwise_sum_prod_partition` |
| Definition 2.1 (`L137-146`) | `Papers.arxiv_2010_10306.IsSumSubsystem` |
| Theorem 2.2 (`L150-155`) | `Papers.arxiv_2010_10306.ipStar_sum_subsystem_fs_fp` |
| Definition 2.3 (`L160-167`) | `Papers.arxiv_2010_10306.IsMinimalSeq` |
| Theorem 2.4 (`L169-175`) | `Papers.arxiv_2010_10306.centralStar_minimalSeq_sum_subsystem_fs_fp` |
| Theorem 2.5 (`L180-196`) | `Papers.arxiv_2010_10306.central_sets_theorem` (`Set.IsAddCentralSet.isAddCSet`) |
| Definition 2.6 (`L200-217`) | `Set.IsAddCSet` |
| Definition 2.7 (`L220-229`) | `Set.IsAddJSet`, `Ultrafilter.addJUltrafilters` |
| Theorem 2.8 (`L233-241`) | `jSet_iff_inter_addJUltrafilters_nonempty`, `cSet_iff_exists_idempotent_addJUltrafilters` |
| Definition 2.9 (`L245-254`) | `Set.IsAddCStarSet`, `ipStar_imp_cStar_and_centralStar` |
| Definition 2.10 (`L260-267`) | `Papers.arxiv_2010_10306.IsAlmostMinimalSeq` |
| Theorem 2.11 (`L271-279`) | `Papers.arxiv_2010_10306.cStar_almostMinimalSeq_sum_subsystem_fs_fp` |
| Fact 2.12 (`L281-308`) | `interleaveGaussianInt`, `isAddJSet_prod_gaussianInt_of_isAlmostMinimalSeq`, `isAlmostMinimalSeq_interleaveGaussianInt`, `not_isMinimalSeq_interleaveGaussianInt`, `isMinimalSeq_interleaveGaussianInt` |
| Theorem 2.13 (`L310-349`) | `Papers.arxiv_2010_10306.almostMinimalSeq_tfae_gaussianInt` |
| Lemma 2.14 (`L350-369`) | `exists_finset_sum_dvd_gaussianInt`, `isIPStar_mul_univ_gaussianInt` |
| Lemma 2.15 (`L372-394`, repaired) | `exists_unionSubsystem_sum_mem_mul_gaussianInt` (+ `not_exists_unionSubsystem_sum_mem_mul_gaussianInt_of_non_disjoint`) |
| Lemma 2.16 (`L395-418`) | `Papers.arxiv_2010_10306.exists_disjoint_finsets_sum_mem_mul_gaussianInt` |
| Lemma 2.17 (`L419-435`) | `Papers.arxiv_2010_10306.gaussianRat_mul_ultrafilter_idempotent` |
| Lemma 2.18 (`L436-483`) | `isAddCentralSet_mul_gaussianInt`, `isAddCentralSet_leftMulPreimage_gaussianInt`, `isAddCSet_mul_gaussianInt`, `isAddCSet_leftMulPreimage_gaussianInt` |
| Lemma 2.19 (`L484-501`) | `isAddCentralStarSet_leftMulPreimage_gaussianInt`, `isAddCStarSet_leftMulPreimage_gaussianInt` |
| Theorem 2.20 (`L502-583`) | `centralStar_minimalSeq_gaussianInt`, `cStar_almostMinimalSeq_gaussianInt` (+ `exists_nontrivial_gaussianInt_main_witnesses`) |
| Sec. 3 interleaving (`L599-611`) | `interleaveLipschitz`, `interleaveLipschitz_prod_subset_finiteSums`, `isMinimalSeq_interleaveLipschitz` |
| Lemma 3.1 (`L612-630`) | `isAddCentralSet_leftMul_lipschitz`, `isAddCentralSet_rightMul_lipschitz`, `isAddCentralSet_twoSidedMul_lipschitz` |
| Lemma 3.2 (`L631-646`, repaired) | `isAddCentralStarSet_leftMulPreimage_lipschitz`, `isAddCentralStarSet_rightMulPreimage_lipschitz`, `isAddCentralStarSet_twoSidedMulPreimage_lipschitz` (+ `not_isAddCentralStarSet_*_lipschitz`) |
| Definition 3.3 (`L648-656`) | `allProductsPrefix`, `allProducts` |
| Theorem 3.4 (`L658-730`) | `centralStar_minimalSeq_allProducts_sum_lipschitz`, `centralStar_minimalSeq_fs_and_ap_mul_lipschitz` |
| Theorem 3.5 (`L731-761`) | `centralStar_minimalSeq_fs_union_ap_lipschitz` (+ `exists_nontrivial_lipschitz_main_witnesses`) |
