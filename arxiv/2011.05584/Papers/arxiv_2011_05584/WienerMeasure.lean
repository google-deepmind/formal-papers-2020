module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: R. P. Pakshirajan and M. Sreehari,
"An elementary construction of the Wiener measure", arXiv:2011.05584 (v1),
https://arxiv.org/abs/2011.05584. Original paper copyright (c) 2020 R. P. Pakshirajan and
M. Sreehari, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2011_05584.BoundarySets
public import Papers.arxiv_2011_05584.Defs
public import PaperLib.Probability.FunctionalLimit.BrownianGluing

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Papers.arxiv_2011_05584.CompactSetFunction
import Papers.arxiv_2011_05584.Tightness

/-!
# Standalone Elementary Construction of the Wiener Measure (`arXiv:2011.05584v1`)

This module formalizes Section 2 (`main.tex`, lines 174–251) of R. P. Pakshirajan and M. Sreehari,
*An elementary construction of the Wiener measure* (`arXiv:2011.05584v1`) **standalone and
elementarily** directly from the intrinsic set functions `compactPhi` ($\varphi$) and
`wienerOuterSetFun` ($\mu$), together with the standing-assumption-compliant counterexamples and
sharp repairs for the compact boundary-set vanishing claims in Section 1 (Theorem 1.4(i, ii)) and
Section 2 (Theorem 2.2(i)).

Specifically, without appealing to `Donsker` or any pre-existing Wiener measure:
1. Using subadditivity of `compactPhi` on compact sets, finite additivity `compactPhi_union` on
   disjoint compact sets, and upper continuity `tendsto_compactPhi_iInter_of_antitone` along
   `{x ∈ K | d(x, K \ U) ≤ 1/(n+1)}`, we show that the Carathéodory compact-splitting class
   `{A | ∀ K compact, φ(K) ≤ μ(K ∩ A) + μ(K \ A)}` forms a $\sigma$-algebra containing all open
   sets, hence contains the Borel $\sigma$-field $\mathfrak{C}$.
2. This yields finite additivity (Lemma 2.1, Remark 3(a)), the set-difference identity
   (Remark 3(b)), and countable additivity (`wienerOuterSetFun_iUnion`) directly on
   `wienerOuterSetFun`.
3. Combining countable additivity with the elementary tightness identity `wienerOuterSetFun_univ`
   from `Tightness.lean`, `Measure.ofMeasurable` defines the Borel probability measure
   `pakshirajanWienerMeasure`, from which monotone continuity along compact and Borel sequences
   (Theorems 2.2(ii, iii) and 2.3(i, ii)) follows immediately.
4. For Remark 5(i, ii), comparing probabilities of finite-dimensional projections on prefixes
   $\pi_{t_0, \dots, t_n}$ and passing to dense limits via characteristic functions establishes
   `map_coordProj_pakshirajanWienerMeasure` and
   `isWienerMeasure_map_subtype_val_pakshirajanWienerMeasure` (`IsWienerMeasure 1`), which also
   yields independence of the dense sequence `pakshirajanWienerMeasure_congr`.

## Main declarations

* **Finite additivity and set-difference formula on Borel sets**:
  `wienerOuterSetFun_union`, `wienerSetFunReal_union`, `wienerOuterSetFun_biUnion_finset`,
  `wienerSetFunReal_biUnion_finset`, `wienerSetFunReal_diff`.
* **Countable additivity, `pakshirajanWienerMeasure`, and probability normalization**:
  `wienerOuterSetFun_iUnion`, `hasSum_wienerSetFunReal_iUnion`, `pakshirajanWienerMeasure`,
  `pakshirajanWienerMeasure_def`, `pakshirajanWienerMeasure_apply`,
  `pakshirajanWienerMeasure_real_apply`, `isProbabilityMeasure_pakshirajanWienerMeasure`.
* **Boundary-set counterexamples on `WienerPath0`, monotone compact limits, and sharp repairs**:
  `exists_isCompact_isBoundarySet_half_le_compactPhiReal`,
  `exists_isCompact_isBoundarySet_compactPhiReal_pos`,
  `exists_isCompact_isBoundarySet_compactPhiReal_ratDenseSeq_pos`,
  `not_forall_isCompact_isBoundarySet_compactPhiReal_eq_zero`,
  `exists_seq_isCompact_isBoundarySet_compactPhiReal_pos`,
  `not_forall_seq_isCompact_isBoundarySet_compactPhiReal_eq_zero`,
  `exists_monotone_isCompact_isBoundarySet_wienerSetFunReal_iUnion_pos`,
  `not_forall_monotone_isCompact_isBoundarySet_wienerSetFunReal_iUnion_eq_zero`,
  `monotone_wienerOuterSetFun_of_monotone`, `monotone_wienerSetFunReal_of_monotone`,
  `tendsto_compactPhiReal_of_monotone_isCompact_iUnion_eq`,
  `tendsto_wienerSetFunReal_of_monotone_isCompact_iUnion_eq`,
  `compactPhiReal_eq_zero_of_monotone_isCompact_iUnion_eq`,
  `wienerSetFunReal_iUnion_eq_zero_of_monotone_isCompact`,
  `wienerSetFunReal_iUnion_eq_zero_of_subset_finiteDimensional`,
  `tendsto_wienerSetFunReal_iUnion_of_monotone_isCompact`.
* **Monotone convergence on Borel sets**:
  `tendsto_wienerSetFunReal_of_monotone_measurableSet_iUnion_eq_isCompact`,
  `tendsto_wienerSetFunReal_iUnion_of_monotone_measurableSet`,
  `tendsto_wienerOuterSetFun_iUnion_of_monotone_measurableSet`,
  `tendsto_wienerSetFunReal_of_monotone_measurableSet_iUnion_eq`.
* **Brownian marginals, uniqueness, and concrete witness**:
  `map_coordProj_pakshirajanWienerMeasure`, `hasLaw_coordProj_pakshirajanWienerMeasure`,
  `integral_eval_pakshirajanWienerMeasure`, `covariance_eval_pakshirajanWienerMeasure`,
  `isWienerMeasure_map_subtype_val_pakshirajanWienerMeasure`, `pakshirajanWienerMeasure_congr`,
  `ratPakshirajanWienerMeasure`, `ratPakshirajanWienerMeasure_def`,
  `ratPakshirajanWienerMeasure_apply`, `ratPakshirajanWienerMeasure_real_apply`,
  `isProbabilityMeasure_ratPakshirajanWienerMeasure`.

## Source correspondence

* Section 1, Theorem 1.4(i, ii) (`main.tex`, lines 143–144, 148–149):
  counterexamples `exists_isCompact_isBoundarySet_compactPhiReal_pos`,
  `not_forall_isCompact_isBoundarySet_compactPhiReal_eq_zero`,
  `exists_seq_isCompact_isBoundarySet_compactPhiReal_pos`, and
  `not_forall_seq_isCompact_isBoundarySet_compactPhiReal_eq_zero`; monotone-limit repair
  `compactPhiReal_eq_zero_of_monotone_isCompact_iUnion_eq` (complementing the Lebesgue-null and
  finite-dimensional repairs in `CompactSetFunction.lean`).
* Section 2, Lemma 2.1 (`main.tex`, lines 186–197) and Remark 3(a, b) (`main.tex`,
  lines 198–200): `wienerOuterSetFun_union`, `wienerSetFunReal_union`,
  `wienerOuterSetFun_biUnion_finset`, `wienerSetFunReal_biUnion_finset`, and
  `wienerSetFunReal_diff`.
* Section 2, Theorem 2.2 (`main.tex`, lines 201–218):
  - Part (i) (`main.tex`, lines 202, 207): counterexamples
    `exists_monotone_isCompact_isBoundarySet_wienerSetFunReal_iUnion_pos` and
    `not_forall_monotone_isCompact_isBoundarySet_wienerSetFunReal_iUnion_eq_zero`, together with
    repairs `wienerSetFunReal_iUnion_eq_zero_of_monotone_isCompact` and
    `wienerSetFunReal_iUnion_eq_zero_of_subset_finiteDimensional`.
  - Part (ii) (`main.tex`, lines 203, 208–213): `monotone_wienerSetFunReal_of_monotone`,
    `tendsto_compactPhiReal_of_monotone_isCompact_iUnion_eq`, and
    `tendsto_wienerSetFunReal_of_monotone_isCompact_iUnion_eq`.
  - Part (iii) (`main.tex`, lines 204, 214–218):
    `tendsto_wienerSetFunReal_iUnion_of_monotone_isCompact`.
* Section 2, Theorem 2.3 (`main.tex`, lines 221–238):
  `tendsto_wienerSetFunReal_of_monotone_measurableSet_iUnion_eq_isCompact`,
  `tendsto_wienerSetFunReal_iUnion_of_monotone_measurableSet`, and
  `tendsto_wienerSetFunReal_of_monotone_measurableSet_iUnion_eq`.
* Section 2, Theorem 2.4 (`main.tex`, lines 239–247):
  `wienerOuterSetFun_iUnion`, `hasSum_wienerSetFunReal_iUnion`, `pakshirajanWienerMeasure`, and
  `isProbabilityMeasure_pakshirajanWienerMeasure` (paired with `wienerOuterSetFun_univ` in
  `Tightness.lean`).
* Section 2, Remark 5(i, ii) (`main.tex`, lines 248–251):
  `map_coordProj_pakshirajanWienerMeasure`, `hasLaw_coordProj_pakshirajanWienerMeasure`,
  `integral_eval_pakshirajanWienerMeasure`, `covariance_eval_pakshirajanWienerMeasure`,
  `isWienerMeasure_map_subtype_val_pakshirajanWienerMeasure`, and `ratPakshirajanWienerMeasure`.

## Formalization notes

1. **Statement discrepancies in Theorem 1.4(i, ii) (`main.tex`, lines 143–144) and
   Theorem 2.2(i) (`main.tex`, line 202)**: Because $\mathbf{C}$ is an
   infinite-dimensional Banach space, Riesz's theorem (`IsCompact.isBoundarySet_wienerPath0`) shows
   that *every* compact subset $E \subseteq \mathbf{C}$ is a topological boundary set. Since
   $\mu(\mathbf{C}) = \sup_{E \text{ compact}} \varphi(E) = 1$ (`wienerSetFunReal_univ`), there
   exists a compact boundary set $E \subseteq \mathbf{C}$ with $\varphi(E) \ge 1/2 > 0$
   (`exists_isCompact_isBoundarySet_half_le_compactPhiReal`), refuting unguarded Theorem 1.4(i) on
   the concrete dense sequence `ratDenseSeq` in $(0, 1]$
   (`not_forall_isCompact_isBoundarySet_compactPhiReal_eq_zero`). Taking the constant sequence
   $K_n = E$ simultaneously refutes unguarded Theorem 1.4(ii) under monotone, antitone,
   set-theoretic, and Hausdorff convergence
   (`not_forall_seq_isCompact_isBoundarySet_compactPhiReal_eq_zero`) as well as unguarded Theorem
   2.2(i) (`not_forall_monotone_isCompact_isBoundarySet_wienerSetFunReal_iUnion_eq_zero`). Replacing
   the vacuous boundary-set hypothesis on $K_n$ by $\varphi(K_n) = 0$ (or containment in
   finite-dimensional subspaces) restores both results
   (`compactPhiReal_eq_zero_of_monotone_isCompact_iUnion_eq`,
   `wienerSetFunReal_iUnion_eq_zero_of_monotone_isCompact`,
   `wienerSetFunReal_iUnion_eq_zero_of_subset_finiteDimensional`).
2. **Formalization notes on Section 2 proofs (Lemma 2.1, Theorem 2.2(ii), Theorem 2.3(i),
   Theorem 2.4)**: In Lemma 2.1, Case 2 (`main.tex`, lines 196–197), for disjoint Borel sets
   $A, B$ with $d(A, B) = 0$ and compact $K \subseteq A \cup B$, the intersections $K \cap A$ and
   $K \cap B$ need not be compact individually (a sequence in $K \cap B$ can converge to a point of
   $K \cap A \subseteq K$). Similarly, the inline proofs of Theorem 2.2(ii) (`main.tex`, lines
   208–213) and Theorem 2.3(i) (`main.tex`, lines 228–233) appeal to the unguarded boundary-set
   claims of Theorem 1.4(i, ii) and Theorem 2.2(i), and line 243 cites Theorem 2.3(i) where Theorem
   2.3(ii) is needed for a general Borel union $A = \bigcup_n A_n$. This module avoids all of
   those flawed steps by replacing them with an elementary standalone Carathéodory-on-compacts
   proof directly from `compactPhi` and `wienerOuterSetFun` combined with the Arzelà–Ascoli and
   4th-moment dyadic chaining tightness proof in `Tightness.lean`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Function NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2011_05584

/-! ### 1. Standalone Carathéodory-on-compacts Borel additivity of `wienerOuterSetFun` -/

private lemma compactPhi_union_le {t : ℕ → unitInterval} {K₁ K₂ : Set WienerPath0}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) :
    compactPhi t (K₁ ∪ K₂) ≤ compactPhi t K₁ + compactPhi t K₂ := by
  have hlim_u := tendsto_fddGaussian_image_compactPhi t (hK₁.union hK₂)
  have hlim_s := (tendsto_fddGaussian_image_compactPhi t hK₁).add
    (tendsto_fddGaussian_image_compactPhi t hK₂)
  refine le_of_tendsto_of_tendsto hlim_u hlim_s (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [Set.image_union]
  exact measure_union_le _ _

private lemma ennreal_le_sub_of_add_le_right {a b c : ℝ≥0∞} (hb : b ≠ ⊤) (hc : c ≠ ⊤)
    (h : a + b ≤ c) : a ≤ c - b := by
  have ha : a ≠ ⊤ := ne_top_of_le_ne_top hc (le_self_add.trans h)
  have hle : a.toReal + b.toReal ≤ c.toReal := by
    rw [← ENNReal.toReal_add ha hb]
    exact ENNReal.toReal_mono hc h
  have hba : b ≤ c := le_add_self.trans h
  rw [← ENNReal.toReal_le_toReal ha (ENNReal.sub_ne_top hc), ENNReal.toReal_sub_of_le hba hc]
  linarith

private lemma wienerOuterSetFun_inter_add_sdiff_le {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) (K A : Set WienerPath0) :
    wienerOuterSetFun t (K ∩ A) + wienerOuterSetFun t (K \ A) ≤ compactPhi t K := by
  have hsdiff_le : wienerOuterSetFun t (K \ A) ≤ compactPhi t K := by
    rw [wienerOuterSetFun_def]
    refine iSup₂_le fun C₂ hC₂K ↦ iSup_le fun _ ↦ ?_
    exact compactPhi_mono (hC₂K.trans Set.sdiff_subset)
  have hinter_le : wienerOuterSetFun t (K ∩ A) ≤ compactPhi t K - wienerOuterSetFun t (K \ A) := by
    rw [wienerOuterSetFun_def]
    refine iSup₂_le fun C₁ hC₁K ↦ iSup_le fun hC₁ ↦ ?_
    have hC₁_le : compactPhi t C₁ ≤ compactPhi t K :=
      compactPhi_mono (hC₁K.trans Set.inter_subset_left)
    have hsdiff_sub : wienerOuterSetFun t (K \ A) ≤ compactPhi t K - compactPhi t C₁ := by
      rw [wienerOuterSetFun_def]
      refine iSup₂_le fun C₂ hC₂K ↦ iSup_le fun hC₂ ↦ ?_
      have hdisj : Disjoint C₁ C₂ :=
        disjoint_sdiff_self_right.mono (hC₁K.trans Set.inter_subset_right) hC₂K
      have hsum : compactPhi t C₂ + compactPhi t C₁ ≤ compactPhi t K := by
        rw [add_comm, ← compactPhi_union ht_dense hC₁ hC₂ hdisj]
        exact compactPhi_mono (Set.union_subset (hC₁K.trans Set.inter_subset_left)
          (hC₂K.trans Set.sdiff_subset))
      exact ennreal_le_sub_of_add_le_right (compactPhi_ne_top t C₁) (compactPhi_ne_top t K) hsum
    have hadd : compactPhi t C₁ + wienerOuterSetFun t (K \ A) ≤ compactPhi t K := by
      calc
        compactPhi t C₁ + wienerOuterSetFun t (K \ A)
            ≤ compactPhi t C₁ + (compactPhi t K - compactPhi t C₁) := by gcongr
        _ = compactPhi t K := add_tsub_cancel_of_le hC₁_le
    exact ennreal_le_sub_of_add_le_right
      (wienerOuterSetFun_ne_top t (K \ A)) (compactPhi_ne_top t K) hadd
  calc
    wienerOuterSetFun t (K ∩ A) + wienerOuterSetFun t (K \ A)
        ≤ (compactPhi t K - wienerOuterSetFun t (K \ A)) + wienerOuterSetFun t (K \ A) := by
          gcongr
    _ = compactPhi t K := tsub_add_cancel_of_le hsdiff_le

private def IsCompactSplit (t : ℕ → unitInterval) (A : Set WienerPath0) : Prop :=
  ∀ K : Set WienerPath0, IsCompact K →
    compactPhi t K ≤ wienerOuterSetFun t (K ∩ A) + wienerOuterSetFun t (K \ A)

private lemma wienerOuterSetFun_split {t : ℕ → unitInterval} (ht_dense : Dense (Set.range t))
    {A : Set WienerPath0} (hA : IsCompactSplit t A) (S : Set WienerPath0) :
    wienerOuterSetFun t S = wienerOuterSetFun t (S ∩ A) + wienerOuterSetFun t (S \ A) := by
  refine le_antisymm ?_ ?_
  · rw [wienerOuterSetFun_def]
    refine iSup₂_le fun K hKS ↦ iSup_le fun hK ↦ ?_
    refine (hA K hK).trans (add_le_add ?_ ?_)
    · exact wienerOuterSetFun_mono (Set.inter_subset_inter_left A hKS)
    · exact wienerOuterSetFun_mono (Set.sdiff_subset_sdiff_left hKS)
  · have hsdiff_le : wienerOuterSetFun t (S \ A) ≤ wienerOuterSetFun t S :=
      wienerOuterSetFun_mono Set.sdiff_subset
    have hinter_le :
        wienerOuterSetFun t (S ∩ A) ≤ wienerOuterSetFun t S - wienerOuterSetFun t (S \ A) := by
      rw [wienerOuterSetFun_def]
      refine iSup₂_le fun C₁ hC₁S ↦ iSup_le fun hC₁ ↦ ?_
      have hC₁_le : compactPhi t C₁ ≤ wienerOuterSetFun t S :=
        compactPhi_le_wienerOuterSetFun_of_subset (hC₁S.trans Set.inter_subset_left) hC₁
      have hsdiff_sub : wienerOuterSetFun t (S \ A) ≤ wienerOuterSetFun t S - compactPhi t C₁ := by
        rw [wienerOuterSetFun_def]
        refine iSup₂_le fun C₂ hC₂S ↦ iSup_le fun hC₂ ↦ ?_
        have hdisj : Disjoint C₁ C₂ :=
          disjoint_sdiff_self_right.mono (hC₁S.trans Set.inter_subset_right) hC₂S
        have hsum : compactPhi t C₂ + compactPhi t C₁ ≤ wienerOuterSetFun t S := by
          rw [add_comm, ← compactPhi_union ht_dense hC₁ hC₂ hdisj]
          exact compactPhi_le_wienerOuterSetFun_of_subset
            (Set.union_subset (hC₁S.trans Set.inter_subset_left) (hC₂S.trans Set.sdiff_subset))
            (hC₁.union hC₂)
        exact ennreal_le_sub_of_add_le_right
          (compactPhi_ne_top t C₁) (wienerOuterSetFun_ne_top t S) hsum
      have hadd : compactPhi t C₁ + wienerOuterSetFun t (S \ A) ≤ wienerOuterSetFun t S := by
        calc
          compactPhi t C₁ + wienerOuterSetFun t (S \ A)
              ≤ compactPhi t C₁ + (wienerOuterSetFun t S - compactPhi t C₁) := by gcongr
          _ = wienerOuterSetFun t S := add_tsub_cancel_of_le hC₁_le
      exact ennreal_le_sub_of_add_le_right
        (wienerOuterSetFun_ne_top t (S \ A)) (wienerOuterSetFun_ne_top t S) hadd
    calc
      wienerOuterSetFun t (S ∩ A) + wienerOuterSetFun t (S \ A)
          ≤ (wienerOuterSetFun t S - wienerOuterSetFun t (S \ A)) +
              wienerOuterSetFun t (S \ A) := by gcongr
      _ = wienerOuterSetFun t S := tsub_add_cancel_of_le hsdiff_le

private lemma isCompactSplit_empty (t : ℕ → unitInterval) : IsCompactSplit t ∅ := by
  intro K hK
  rw [Set.inter_empty, Set.sdiff_empty, wienerOuterSetFun_empty, zero_add,
    wienerOuterSetFun_eq_compactPhi_of_isCompact hK]

private lemma isCompactSplit_compl {t : ℕ → unitInterval} {A : Set WienerPath0}
    (hA : IsCompactSplit t A) : IsCompactSplit t Aᶜ := by
  intro K hK
  have h1 : K ∩ Aᶜ = K \ A := by rw [Set.sdiff_eq]
  have h2 : K \ Aᶜ = K ∩ A := by rw [Set.sdiff_eq, compl_compl]
  rw [h1, h2, add_comm]
  exact hA K hK

private lemma isCompactSplit_union {t : ℕ → unitInterval} (ht_dense : Dense (Set.range t))
    {A B : Set WienerPath0} (hA : IsCompactSplit t A) (hB : IsCompactSplit t B) :
    IsCompactSplit t (A ∪ B) := by
  intro K hK
  have h1 : wienerOuterSetFun t (K ∩ (A ∪ B)) =
      wienerOuterSetFun t (K ∩ A) + wienerOuterSetFun t ((K \ A) ∩ B) := by
    have hs := wienerOuterSetFun_split ht_dense hA (K ∩ (A ∪ B))
    have heq1 : (K ∩ (A ∪ B)) ∩ A = K ∩ A := by ext x; simp; tauto
    have heq2 : (K ∩ (A ∪ B)) \ A = (K \ A) ∩ B := by ext x; simp; tauto
    rwa [heq1, heq2] at hs
  have h2 : wienerOuterSetFun t (K \ A) =
      wienerOuterSetFun t ((K \ A) ∩ B) + wienerOuterSetFun t (K \ (A ∪ B)) := by
    have hs := wienerOuterSetFun_split ht_dense hB (K \ A)
    have heq : (K \ A) \ B = K \ (A ∪ B) := by ext x; simp; tauto
    rwa [heq] at hs
  calc
    compactPhi t K ≤ wienerOuterSetFun t (K ∩ A) + wienerOuterSetFun t (K \ A) := hA K hK
    _ = wienerOuterSetFun t (K ∩ A) +
          (wienerOuterSetFun t ((K \ A) ∩ B) + wienerOuterSetFun t (K \ (A ∪ B))) := by
        rw [h2]
    _ = (wienerOuterSetFun t (K ∩ A) + wienerOuterSetFun t ((K \ A) ∩ B)) +
          wienerOuterSetFun t (K \ (A ∪ B)) := by rw [add_assoc]
    _ = wienerOuterSetFun t (K ∩ (A ∪ B)) + wienerOuterSetFun t (K \ (A ∪ B)) := by rw [h1]

private lemma isCompactSplit_inter {t : ℕ → unitInterval} (ht_dense : Dense (Set.range t))
    {A B : Set WienerPath0} (hA : IsCompactSplit t A) (hB : IsCompactSplit t B) :
    IsCompactSplit t (A ∩ B) := by
  rw [← compl_compl (A ∩ B), Set.compl_inter]
  exact isCompactSplit_compl
    (isCompactSplit_union ht_dense (isCompactSplit_compl hA) (isCompactSplit_compl hB))

private lemma isCompactSplit_sdiff {t : ℕ → unitInterval} (ht_dense : Dense (Set.range t))
    {A B : Set WienerPath0} (hA : IsCompactSplit t A) (hB : IsCompactSplit t B) :
    IsCompactSplit t (A \ B) := by
  rw [Set.sdiff_eq]
  exact isCompactSplit_inter ht_dense hA (isCompactSplit_compl hB)

private lemma isCompactSplit_biUnion_finset {ι : Type*} {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) {s : Finset ι} {A : ι → Set WienerPath0}
    (hA : ∀ i ∈ s, IsCompactSplit t (A i)) :
    IsCompactSplit t (⋃ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isCompactSplit_empty t
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact isCompactSplit_union ht_dense (hA a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))

private lemma wienerOuterSetFun_union_le_of_split {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) {A B : Set WienerPath0} (hA : IsCompactSplit t A) :
    wienerOuterSetFun t (A ∪ B) ≤ wienerOuterSetFun t A + wienerOuterSetFun t B := by
  have hs := wienerOuterSetFun_split ht_dense hA (A ∪ B)
  have heq1 : (A ∪ B) ∩ A = A := by ext x; simp
  have hsub2 : (A ∪ B) \ A ⊆ B := by
    intro x hx
    simp only [Set.mem_sdiff, Set.mem_union] at hx
    tauto
  rw [heq1] at hs
  rw [hs]
  gcongr
  exact wienerOuterSetFun_mono hsub2

private lemma wienerOuterSetFun_biUnion_finset_le_of_split {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) {C : ℕ → Set WienerPath0}
    (hC : ∀ k, IsCompactSplit t (C k)) (n : ℕ) :
    wienerOuterSetFun t (⋃ k ∈ Finset.range n, C k) ≤
      ∑ k ∈ Finset.range n, wienerOuterSetFun t (C k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.set_biUnion_insert, Finset.sum_insert Finset.notMem_range_self]
    refine (wienerOuterSetFun_union_le_of_split ht_dense (hC n)).trans ?_
    gcongr

private lemma wienerOuterSetFun_union_of_split_disjoint {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) {A B : Set WienerPath0} (hA : IsCompactSplit t A)
    (hdisj : Disjoint A B) :
    wienerOuterSetFun t (A ∪ B) = wienerOuterSetFun t A + wienerOuterSetFun t B := by
  have hs := wienerOuterSetFun_split ht_dense hA (A ∪ B)
  have heq1 : (A ∪ B) ∩ A = A := by ext x; simp
  have heq2 : (A ∪ B) \ A = B := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_union]
    exact ⟨fun ⟨hx, hna⟩ ↦ hx.resolve_left hna,
      fun hx ↦ ⟨Or.inr hx, fun ha ↦ Set.disjoint_left.mp hdisj ha hx⟩⟩
  rwa [heq1, heq2] at hs

private lemma wienerOuterSetFun_biUnion_finset_of_split_disjoint {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) {A : ℕ → Set WienerPath0}
    (hA : ∀ k, IsCompactSplit t (A k)) (hdisj : Pairwise (Disjoint on A)) (n : ℕ) :
    wienerOuterSetFun t (⋃ k ∈ Finset.range n, A k) =
      ∑ k ∈ Finset.range n, wienerOuterSetFun t (A k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.set_biUnion_insert, Finset.sum_insert Finset.notMem_range_self]
    have hdn : Disjoint (A n) (⋃ k ∈ Finset.range n, A k) :=
      Set.disjoint_iUnion₂_right.mpr fun k hk ↦
        hdisj (Nat.ne_of_gt (Finset.mem_range.mp hk))
    rw [wienerOuterSetFun_union_of_split_disjoint ht_dense (hA n) hdn, ih]

private lemma isCompactSplit_isOpen {t : ℕ → unitInterval} {U : Set WienerPath0}
    (hU : IsOpen U) : IsCompactSplit t U := by
  intro K hK
  let F : Set WienerPath0 := K \ U
  rcases F.eq_empty_or_nonempty with hF_empty | hF_ne
  · have hKU : K ⊆ U := Set.sdiff_eq_empty.mp hF_empty
    change K \ U = ∅ at hF_empty
    rw [Set.inter_eq_left.mpr hKU, hF_empty, wienerOuterSetFun_empty, add_zero,
      wienerOuterSetFun_eq_compactPhi_of_isCompact hK]
  have hF_closed : IsClosed F := hK.isClosed.sdiff hU
  let Kseq : ℕ → Set WienerPath0 := fun n ↦ {x ∈ K | 1 / ((n : ℝ) + 1) ≤ Metric.infDist x F}
  let Gseq : ℕ → Set WienerPath0 := fun n ↦ {x ∈ K | Metric.infDist x F ≤ 1 / ((n : ℝ) + 1)}
  have hKseq_comp (n : ℕ) : IsCompact (Kseq n) := by
    have hcl : IsClosed {x : WienerPath0 | 1 / ((n : ℝ) + 1) ≤ Metric.infDist x F} :=
      isClosed_le continuous_const (Metric.continuous_infDist_pt F)
    exact hK.inter_right hcl
  have hKseq_sub (n : ℕ) : Kseq n ⊆ K ∩ U := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    by_contra hxU
    have hxF : x ∈ F := ⟨hx.1, hxU⟩
    have h0 : Metric.infDist x F = 0 := Metric.infDist_zero_of_mem hxF
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith [hx.2]
  have hGseq_comp (n : ℕ) : IsCompact (Gseq n) := by
    have hcl : IsClosed {x : WienerPath0 | Metric.infDist x F ≤ 1 / ((n : ℝ) + 1)} :=
      isClosed_le (Metric.continuous_infDist_pt F) continuous_const
    exact hK.inter_right hcl
  have hGseq_ant : Antitone Gseq := by
    intro m n hmn x hx
    refine ⟨hx.1, hx.2.trans ?_⟩
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hGseq_iInter : (⋂ n : ℕ, Gseq n) = F := by
    ext x
    simp only [Set.mem_iInter, Gseq, Set.mem_sep_iff]
    constructor
    · intro hx
      have hxK : x ∈ K := (hx 0).1
      have hle0 : Metric.infDist x F ≤ 0 := by
        refine le_of_tendsto_of_tendsto tendsto_const_nhds
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (Eventually.of_forall fun n ↦ ?_)
        exact (hx n).2
      have h0 : Metric.infDist x F = 0 := le_antisymm hle0 Metric.infDist_nonneg
      exact (hF_closed.mem_iff_infDist_zero hF_ne).mpr h0
    · intro hxF n
      exact ⟨hxF.1, (Metric.infDist_zero_of_mem hxF).le.trans (by positivity)⟩
  have hbound (n : ℕ) :
      compactPhi t K ≤ wienerOuterSetFun t (K ∩ U) + compactPhi t (Gseq n) := by
    have hcov : K = Kseq n ∪ Gseq n := by
      ext x
      simp only [Set.mem_union, Kseq, Gseq, Set.mem_sep_iff]
      constructor
      · intro hxK
        rcases le_total (1 / ((n : ℝ) + 1)) (Metric.infDist x F) with h1 | h2
        · exact Or.inl ⟨hxK, h1⟩
        · exact Or.inr ⟨hxK, h2⟩
      · rintro (⟨hxK, _⟩ | ⟨hxK, _⟩) <;> exact hxK
    calc
      compactPhi t K = compactPhi t (Kseq n ∪ Gseq n) := by rw [← hcov]
      _ ≤ compactPhi t (Kseq n) + compactPhi t (Gseq n) :=
          compactPhi_union_le (hKseq_comp n) (hGseq_comp n)
      _ ≤ wienerOuterSetFun t (K ∩ U) + compactPhi t (Gseq n) := by
            gcongr
            exact compactPhi_le_wienerOuterSetFun_of_subset (hKseq_sub n) (hKseq_comp n)
  have hlim : Tendsto (fun n : ℕ ↦ wienerOuterSetFun t (K ∩ U) + compactPhi t (Gseq n))
      atTop (𝓝 (wienerOuterSetFun t (K ∩ U) + compactPhi t F)) := by
    have hphi := tendsto_compactPhi_iInter_of_antitone (t := t) hGseq_comp hGseq_ant
    rw [hGseq_iInter] at hphi
    exact tendsto_const_nhds.add hphi
  have hleF : compactPhi t K ≤ wienerOuterSetFun t (K ∩ U) + compactPhi t F :=
    ge_of_tendsto hlim (Eventually.of_forall hbound)
  refine hleF.trans ?_
  gcongr
  exact compactPhi_le_wienerOuterSetFun_of_subset le_rfl (hK.diff hU)

private lemma isCompactSplit_of_isClosed {t : ℕ → unitInterval} {F : Set WienerPath0}
    (hF : IsClosed F) : IsCompactSplit t F := by
  simpa only [compl_compl] using
    isCompactSplit_compl (isCompactSplit_isOpen (t := t) hF.isOpen_compl)

private lemma isCompactSplit_of_isCompact {t : ℕ → unitInterval} {K : Set WienerPath0}
    (hK : IsCompact K) : IsCompactSplit t K :=
  isCompactSplit_of_isClosed hK.isClosed

private lemma exists_compact_sdiff_le {t : ℕ → unitInterval} (ht_dense : Dense (Set.range t))
    {A : Set WienerPath0} (_hA : IsCompactSplit t A) (K : Set WienerPath0) (_hK : IsCompact K)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ E : Set WienerPath0, IsCompact E ∧ E ⊆ K \ A ∧
      wienerOuterSetFun t ((K \ A) \ E) ≤ δ := by
  by_cases hle : wienerOuterSetFun t (K \ A) ≤ δ
  · exact ⟨∅, isCompact_empty, Set.empty_subset _, by simpa using hle⟩
  have hgt : δ < wienerOuterSetFun t (K \ A) := lt_of_not_ge hle
  have hsub_lt : wienerOuterSetFun t (K \ A) - δ < wienerOuterSetFun t (K \ A) :=
    ENNReal.sub_lt_self (wienerOuterSetFun_ne_top t (K \ A)) hgt.bot_lt.ne' hδ.ne'
  conv_rhs at hsub_lt => rw [wienerOuterSetFun_def]
  obtain ⟨E, hE⟩ := lt_iSup_iff.mp hsub_lt
  obtain ⟨hE_sub, hE⟩ := lt_iSup_iff.mp hE
  obtain ⟨hE_comp, hE_gt⟩ := lt_iSup_iff.mp hE
  refine ⟨E, hE_comp, hE_sub, ?_⟩
  have hE_split : IsCompactSplit t E := isCompactSplit_of_isCompact hE_comp
  have hsp := wienerOuterSetFun_split ht_dense hE_split (K \ A)
  rw [Set.inter_eq_right.mpr hE_sub, wienerOuterSetFun_eq_compactPhi_of_isCompact hE_comp] at hsp
  have hsub : wienerOuterSetFun t ((K \ A) \ E) =
      wienerOuterSetFun t (K \ A) - compactPhi t E := by
    rw [hsp, add_comm, ENNReal.add_sub_cancel_right (compactPhi_ne_top t E)]
  rw [hsub]
  exact tsub_le_iff_left.mpr (add_comm δ _ ▸ tsub_le_iff_left.mp hE_gt.le)

private lemma sum_two_inv_pow_succ_le (n : ℕ) :
    (∑ k ∈ Finset.range n, (2⁻¹ : ℝ) ^ (k + 1)) ≤ 1 := by
  have hsum : ∀ m : ℕ, (∑ k ∈ Finset.range m, (2⁻¹ : ℝ) ^ (k + 1)) = 1 - (2⁻¹ : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [hsum n]
  linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹) n]

private lemma ennreal_le_of_forall_pos_nnreal_add {a b : ℝ≥0∞}
    (h : ∀ ε : ℝ≥0, 0 < ε → a ≤ b + ε) : a ≤ b := by
  let ε : ℕ → ℝ≥0 := fun n ↦ ⟨1 / ((n : ℝ) + 1), by positivity⟩
  have hlim : Tendsto (fun n : ℕ ↦ b + (ε n : ℝ≥0∞)) atTop (𝓝 (b + 0)) := by
    have hcoe : ∀ n : ℕ, (ε n : ℝ≥0∞) = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n ↦ by
      rw [ENNReal.ofReal_eq_coe_nnreal]
      rfl
    simp_rw [hcoe]
    have h0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_const_nhds.add h0
  have hpos (n : ℕ) : 0 < ε n :=
    NNReal.coe_pos.mp (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
  simpa only [add_zero] using
    ge_of_tendsto hlim (Eventually.of_forall fun n ↦ h (ε n) (hpos n))

private lemma compactPhi_le_iUnion_of_pairwise_disjoint_split {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) {A : ℕ → Set WienerPath0}
    (hA : ∀ n, IsCompactSplit t (A n)) (hdisj : Pairwise (Disjoint on A))
    {K : Set WienerPath0} (hK : IsCompact K) :
    compactPhi t K ≤ wienerOuterSetFun t (K ∩ ⋃ n, A n) + wienerOuterSetFun t (K \ ⋃ n, A n) ∧
      (K ⊆ ⋃ n, A n → compactPhi t K ≤ ∑' n, wienerOuterSetFun t (A n)) := by
  let U := ⋃ n, A n
  have hsplit_main : ∀ (ε : ℝ≥0), 0 < ε →
      compactPhi t K ≤ wienerOuterSetFun t (K ∩ U) + wienerOuterSetFun t (K \ U) + ε ∧
        (K ⊆ U → compactPhi t K ≤ (∑' n, wienerOuterSetFun t (A n)) + ε) := by
    intro ε hε
    have hex (k : ℕ) : ∃ E : Set WienerPath0, IsCompact E ∧ E ⊆ K \ A k ∧
        wienerOuterSetFun t ((K \ A k) \ E) ≤ (ε : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (k + 1) :=
      exists_compact_sdiff_le ht_dense (hA k) K hK
        (ENNReal.mul_pos (ENNReal.coe_pos.mpr hε).ne' (pow_ne_zero (k + 1) (by simp)))
    choose E hE_comp hE_sub hE_err using hex
    let F : ℕ → Set WienerPath0 := fun n ↦ K ∩ ⋂ k ∈ Finset.range n, E k
    have hF_comp (n : ℕ) : IsCompact (F n) := by
      refine hK.inter_right ?_
      exact isClosed_biInter fun k _ ↦ (hE_comp k).isClosed
    have hF_ant : Antitone F := by
      intro m n hmn x ⟨hxK, hxE⟩
      exact ⟨hxK, Set.mem_iInter₂.mpr fun k hk ↦
        Set.mem_iInter₂.mp hxE k (Finset.range_mono hmn hk)⟩
    have hF_iInter_sub : (⋂ n : ℕ, F n) ⊆ K \ U := by
      intro x hx
      have hxK : x ∈ K := (Set.mem_iInter.mp hx 0).1
      refine ⟨hxK, ?_⟩
      rw [Set.mem_iUnion]
      rintro ⟨k, hxk⟩
      have hxF : x ∈ F (k + 1) := Set.mem_iInter.mp hx (k + 1)
      have hxEk : x ∈ E k := Set.mem_iInter₂.mp hxF.2 k (Finset.mem_range.mpr (Nat.lt_succ_self k))
      exact (hE_sub k hxEk).2 hxk
    let B : ℕ → Set WienerPath0 := fun n ↦ ⋃ k ∈ Finset.range n, A k
    let C : ℕ → Set WienerPath0 := fun k ↦ (K \ A k) \ E k
    have hK_split : IsCompactSplit t K := isCompactSplit_of_isCompact hK
    have hC_split (k : ℕ) : IsCompactSplit t (C k) :=
      isCompactSplit_sdiff ht_dense (isCompactSplit_sdiff ht_dense hK_split (hA k))
        (isCompactSplit_of_isCompact (hE_comp k))
    have hsum_eps (n : ℕ) :
        (∑ k ∈ Finset.range n, (ε : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (k + 1)) ≤ ε := by
      rw [← Finset.mul_sum]
      have hle1 : (∑ k ∈ Finset.range n, (2⁻¹ : ℝ≥0∞) ^ (k + 1)) ≤ 1 := by
        have hcoe : ∀ k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) = ENNReal.ofReal ((2⁻¹ : ℝ) ^ (k + 1)) := by
          intro k
          rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
            ENNReal.ofReal_ofNat]
        simp_rw [hcoe]
        rw [← ENNReal.ofReal_sum_of_nonneg (s := Finset.range n)
          (f := fun k ↦ (2⁻¹ : ℝ) ^ (k + 1)) (fun _ _ ↦ by positivity)]
        exact (ENNReal.ofReal_le_ofReal (sum_two_inv_pow_succ_le n)).trans_eq ENNReal.ofReal_one
      exact (mul_le_mul_of_nonneg_left hle1 (by positivity)).trans_eq (mul_one _)
    have hdiff_bound (n : ℕ) :
        wienerOuterSetFun t (K \ B n) ≤ compactPhi t (F n) + ε := by
      have hsub_cov : K \ B n ⊆ F n ∪ ⋃ k ∈ Finset.range n, C k := by
        intro x ⟨hxK, hxB⟩
        by_cases hxF : x ∈ F n
        · exact Or.inl hxF
        · refine Or.inr ?_
          have hnot_all : ¬ ∀ k ∈ Finset.range n, x ∈ E k :=
            fun hall ↦ hxF ⟨hxK, by simpa using hall⟩
          push Not at hnot_all
          obtain ⟨k, hk, hxk_not⟩ := hnot_all
          refine Set.mem_iUnion₂.mpr ⟨k, hk, ⟨⟨hxK, ?_⟩, hxk_not⟩⟩
          exact fun hxa ↦ hxB (Set.mem_iUnion₂.mpr ⟨k, hk, hxa⟩)
      have hF_sp : IsCompactSplit t (F n) := isCompactSplit_of_isCompact (hF_comp n)
      calc
        wienerOuterSetFun t (K \ B n)
            ≤ wienerOuterSetFun t (F n ∪ ⋃ k ∈ Finset.range n, C k) :=
              wienerOuterSetFun_mono hsub_cov
        _ ≤ wienerOuterSetFun t (F n) + wienerOuterSetFun t (⋃ k ∈ Finset.range n, C k) :=
              wienerOuterSetFun_union_le_of_split ht_dense hF_sp
        _ ≤ compactPhi t (F n) + ∑ k ∈ Finset.range n, wienerOuterSetFun t (C k) := by
              rw [wienerOuterSetFun_eq_compactPhi_of_isCompact (hF_comp n)]
              gcongr
              exact wienerOuterSetFun_biUnion_finset_le_of_split ht_dense hC_split n
        _ ≤ compactPhi t (F n) + ∑ k ∈ Finset.range n, (ε : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
              gcongr
              exact hE_err _
        _ ≤ compactPhi t (F n) + ε := by
              gcongr
              exact hsum_eps n
    have hB_split (n : ℕ) : IsCompactSplit t (B n) :=
      isCompactSplit_biUnion_finset ht_dense fun k _ ↦ hA k
    have hstep1 (n : ℕ) :
        compactPhi t K ≤ wienerOuterSetFun t (K ∩ U) + (compactPhi t (F n) + ε) := by
      have hBn := hB_split n K hK
      have hBn_sub : K ∩ B n ⊆ K ∩ U :=
        Set.inter_subset_inter_right K (Set.iUnion₂_subset fun k _ ↦ Set.subset_iUnion A k)
      exact hBn.trans (add_le_add (wienerOuterSetFun_mono hBn_sub) (hdiff_bound n))
    have hlim1 :
        Tendsto (fun n : ℕ ↦ wienerOuterSetFun t (K ∩ U) + (compactPhi t (F n) + ε))
          atTop (𝓝 (wienerOuterSetFun t (K ∩ U) + (compactPhi t (⋂ n, F n) + ε))) :=
      tendsto_const_nhds.add
        ((tendsto_compactPhi_iInter_of_antitone (t := t) hF_comp hF_ant).add tendsto_const_nhds)
    have hbound1 :
        compactPhi t K ≤ wienerOuterSetFun t (K ∩ U) + (compactPhi t (⋂ n, F n) + ε) :=
      ge_of_tendsto hlim1 (Eventually.of_forall hstep1)
    have hbound1' :
        compactPhi t K ≤ wienerOuterSetFun t (K ∩ U) + wienerOuterSetFun t (K \ U) + ε := by
      refine hbound1.trans ?_
      have hF_inter_comp : IsCompact (⋂ n, F n) :=
        IsCompact.of_isClosed_subset (hF_comp 0) (isClosed_iInter fun n ↦ (hF_comp n).isClosed)
          (Set.iInter_subset F 0)
      have hle_diff : compactPhi t (⋂ n, F n) ≤ wienerOuterSetFun t (K \ U) :=
        compactPhi_le_wienerOuterSetFun_of_subset hF_iInter_sub hF_inter_comp
      calc
        wienerOuterSetFun t (K ∩ U) + (compactPhi t (⋂ n, F n) + ε)
            ≤ wienerOuterSetFun t (K ∩ U) + (wienerOuterSetFun t (K \ U) + ε) := by gcongr
        _ = wienerOuterSetFun t (K ∩ U) + wienerOuterSetFun t (K \ U) + ε := by
              rw [add_assoc]
    refine ⟨hbound1', fun hKU ↦ ?_⟩
    have hinter_empty : (⋂ n : ℕ, F n) = ∅ :=
      Set.eq_empty_of_subset hF_iInter_sub (Set.sdiff_eq_empty.mpr hKU)
    have hKA_split (k : ℕ) : IsCompactSplit t (K ∩ A k) :=
      isCompactSplit_inter ht_dense hK_split (hA k)
    have hKA_disj : Pairwise (Disjoint on fun k ↦ K ∩ A k) :=
      fun i j hij ↦ (hdisj hij).mono Set.inter_subset_right Set.inter_subset_right
    have hstep2 (n : ℕ) :
        compactPhi t K ≤ (∑' k, wienerOuterSetFun t (A k)) + (compactPhi t (F n) + ε) := by
      have hBn := hB_split n K hK
      have heq_int : K ∩ B n = ⋃ k ∈ Finset.range n, (K ∩ A k) := Set.inter_iUnion₂ K _
      have hsum_int :
          wienerOuterSetFun t (K ∩ B n) =
            ∑ k ∈ Finset.range n, wienerOuterSetFun t (K ∩ A k) := by
        rw [heq_int]
        exact wienerOuterSetFun_biUnion_finset_of_split_disjoint ht_dense hKA_split hKA_disj n
      have hsum_le :
          ∑ k ∈ Finset.range n, wienerOuterSetFun t (K ∩ A k) ≤ ∑' k, wienerOuterSetFun t (A k) :=
        (Finset.sum_le_sum fun k _ ↦ wienerOuterSetFun_mono Set.inter_subset_right).trans
          (sum_le_tsum (Finset.range n))
      exact hBn.trans (add_le_add (hsum_int.le.trans hsum_le) (hdiff_bound n))
    have hlim2 :
        Tendsto (fun n : ℕ ↦ (∑' k, wienerOuterSetFun t (A k)) + (compactPhi t (F n) + ε))
          atTop (𝓝 ((∑' k, wienerOuterSetFun t (A k)) + (compactPhi t (⋂ n, F n) + ε))) :=
      tendsto_const_nhds.add
        ((tendsto_compactPhi_iInter_of_antitone (t := t) hF_comp hF_ant).add tendsto_const_nhds)
    have hbound2 := ge_of_tendsto hlim2 (Eventually.of_forall hstep2)
    simpa only [hinter_empty, compactPhi_empty, zero_add] using hbound2
  refine ⟨ennreal_le_of_forall_pos_nnreal_add fun ε hε ↦ (hsplit_main ε hε).1, fun hKU ↦ ?_⟩
  exact ennreal_le_of_forall_pos_nnreal_add fun ε hε ↦ (hsplit_main ε hε).2 hKU

private lemma isCompactSplit_iUnion_of_pairwise_disjoint {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) {A : ℕ → Set WienerPath0}
    (hA : ∀ n, IsCompactSplit t (A n)) (hdisj : Pairwise (Disjoint on A)) :
    IsCompactSplit t (⋃ n, A n) := fun _K hK ↦
  (compactPhi_le_iUnion_of_pairwise_disjoint_split ht_dense hA hdisj hK).1

private lemma isCompactSplit_measurableSet {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) {A : Set WienerPath0} (hA : MeasurableSet A) :
    IsCompactSplit t A := by
  have hbm :
      (Subtype.instMeasurableSpace : MeasurableSpace WienerPath0) = borel WienerPath0 :=
    (Subtype.borelSpace (fun f : C(unitInterval, ℝ) ↦ f ∈ wienerSubmodule0)).measurable_eq
  let mSplit : MeasurableSpace WienerPath0 :=
    { MeasurableSet' := IsCompactSplit t
      measurableSet_empty := isCompactSplit_empty t
      measurableSet_compl := fun _ hs ↦ isCompactSplit_compl hs
      measurableSet_iUnion := fun f hf ↦ by
        rw [← iUnion_disjointed]
        refine isCompactSplit_iUnion_of_pairwise_disjoint ht_dense ?_ (disjoint_disjointed f)
        refine fun n ↦ disjointedRec (fun ⦃s i⦄ hs ↦ ?_) (hf n)
        exact isCompactSplit_sdiff ht_dense hs (hf i) }
  have hle : (Subtype.instMeasurableSpace : MeasurableSpace WienerPath0) ≤ mSplit := by
    rw [hbm]
    exact MeasurableSpace.generateFrom_le fun U hU ↦ isCompactSplit_isOpen hU
  exact hle A hA

/-- Additivity of `wienerOuterSetFun` on two disjoint Borel subsets of $\mathbf{C}$ when $t$ has
dense range in $[0, 1]$. -/
theorem wienerOuterSetFun_union {t : ℕ → unitInterval} (ht_dense : Dense (Set.range t))
    {A B : Set WienerPath0} (hA : MeasurableSet A) (_hB : MeasurableSet B)
    (hdisj : Disjoint A B) :
    wienerOuterSetFun t (A ∪ B) = wienerOuterSetFun t A + wienerOuterSetFun t B :=
  wienerOuterSetFun_union_of_split_disjoint ht_dense (isCompactSplit_measurableSet ht_dense hA)
    hdisj

/-- Lemma 2.1 (`main.tex:186-188`): additivity of $\mu$ on two disjoint Borel subsets
$A, B \subseteq \mathbf{C}$, $\mu(A \cup B) = \mu(A) + \mu(B)$. -/
theorem wienerSetFunReal_union {t : ℕ → unitInterval} (ht_dense : Dense (Set.range t))
    {A B : Set WienerPath0} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hdisj : Disjoint A B) :
    wienerSetFunReal t (A ∪ B) = wienerSetFunReal t A + wienerSetFunReal t B := by
  rw [wienerSetFunReal_def, wienerSetFunReal_def, wienerSetFunReal_def,
    wienerOuterSetFun_union ht_dense hA hB hdisj,
    ENNReal.toReal_add (wienerOuterSetFun_ne_top t A) (wienerOuterSetFun_ne_top t B)]

/-- Finite additivity of `wienerOuterSetFun` over any pairwise disjoint `Finset`-indexed family of
Borel subsets of $\mathbf{C}$. -/
theorem wienerOuterSetFun_biUnion_finset {ι : Type*} {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) {s : Finset ι} {A : ι → Set WienerPath0}
    (hA : ∀ i ∈ s, MeasurableSet (A i)) (hdisj : (s : Set ι).PairwiseDisjoint A) :
    wienerOuterSetFun t (⋃ i ∈ s, A i) = ∑ i ∈ s, wienerOuterSetFun t (A i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [← Finset.set_biUnion_coe, Finset.coe_cons, Set.biUnion_insert, Finset.set_biUnion_coe,
      Finset.sum_cons]
    have hAa : MeasurableSet (A a) := hA a (Finset.mem_cons_self a s)
    have hAs : MeasurableSet (⋃ i ∈ s, A i) :=
      s.measurableSet_biUnion fun i hi ↦ hA i (Finset.mem_cons_of_mem hi)
    have hdisj_as : Disjoint (A a) (⋃ i ∈ s, A i) :=
      Set.disjoint_iUnion₂_right.mpr fun i hi ↦
        hdisj (Finset.mem_cons_self a s) (Finset.mem_cons_of_mem hi)
          (ne_of_mem_of_not_mem hi ha).symm
    rw [wienerOuterSetFun_union ht_dense hAa hAs hdisj_as,
      ih (fun i hi ↦ hA i (Finset.mem_cons_of_mem hi))
        (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_cons ha)))]

/-- Remark 3(a) (`main.tex:199`): finite additivity of $\mu$ over any pairwise disjoint
`Finset`-indexed family of Borel subsets of $\mathbf{C}$. -/
theorem wienerSetFunReal_biUnion_finset {ι : Type*} {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) {s : Finset ι} {A : ι → Set WienerPath0}
    (hA : ∀ i ∈ s, MeasurableSet (A i)) (hdisj : (s : Set ι).PairwiseDisjoint A) :
    wienerSetFunReal t (⋃ i ∈ s, A i) = ∑ i ∈ s, wienerSetFunReal t (A i) := by
  rw [wienerSetFunReal_def, wienerOuterSetFun_biUnion_finset ht_dense hA hdisj,
    ENNReal.toReal_sum fun i _ ↦ wienerOuterSetFun_ne_top t (A i)]
  simp_rw [← wienerSetFunReal_def]

/-- Remark 3(b) (`main.tex:200`): subtractive formula for $\mu$ on nested Borel subsets; if
$A, B \subseteq \mathbf{C}$ are Borel sets with $A \subseteq B$, then
$\mu(B \setminus A) = \mu(B) - \mu(A)$. -/
theorem wienerSetFunReal_diff {t : ℕ → unitInterval} (ht_dense : Dense (Set.range t))
    {A B : Set WienerPath0} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B) :
    wienerSetFunReal t (B \ A) = wienerSetFunReal t B - wienerSetFunReal t A := by
  have hunion : wienerSetFunReal t B =
      wienerSetFunReal t A + wienerSetFunReal t (B \ A) := by
    conv_lhs => rw [← Set.union_sdiff_cancel hAB]
    exact wienerSetFunReal_union ht_dense hA (hB.diff hA) disjoint_sdiff_self_right
  linarith

/-! ### 2. Countable additivity, `pakshirajanWienerMeasure`, and probability normalization -/

/-- Countable additivity of `wienerOuterSetFun` over pairwise disjoint Borel subsets of $\mathbf{C}$
when $t$ has dense range in $[0, 1]$, proved directly from compact inner approximation and
Carathéodory splitting. -/
theorem wienerOuterSetFun_iUnion {t : ℕ → unitInterval} (ht_dense : Dense (Set.range t))
    {A : ℕ → Set WienerPath0} (hA : ∀ n, MeasurableSet (A n))
    (hdisj : Pairwise (Disjoint on A)) :
    wienerOuterSetFun t (⋃ n, A n) = ∑' n, wienerOuterSetFun t (A n) := by
  refine le_antisymm ?_ ?_
  · rw [wienerOuterSetFun_def]
    refine iSup₂_le fun K hKU ↦ iSup_le fun hK ↦ ?_
    exact (compactPhi_le_iUnion_of_pairwise_disjoint_split ht_dense
      (fun n ↦ isCompactSplit_measurableSet ht_dense (hA n)) hdisj hK).2 hKU
  · have hpart (N : ℕ) :
        (∑ n ∈ Finset.range N, wienerOuterSetFun t (A n)) ≤ wienerOuterSetFun t (⋃ n, A n) := by
      rw [← wienerOuterSetFun_biUnion_finset ht_dense (fun n _ ↦ hA n) (hdisj.set_pairwise _)]
      exact wienerOuterSetFun_mono (Set.iUnion₂_subset fun n _ ↦ Set.subset_iUnion A n)
    exact tendsto_le_of_eventuallyLE (ENNReal.tendsto_nat_tsum _) tendsto_const_nhds
      (Eventually.of_forall hpart)

/-- Theorem 2.4 (`main.tex:239-241`): the Borel measure $\mu$ on `WienerPath0` constructed
directly from `wienerOuterSetFun t` via `Measure.ofMeasurable` for a sequence
$t : \mathbb{N} \to [0, 1]$ with dense range. -/
noncomputable def pakshirajanWienerMeasure (t : ℕ → unitInterval)
    (ht_dense : Dense (Set.range t)) : Measure WienerPath0 :=
  Measure.ofMeasurable (fun A _ ↦ wienerOuterSetFun t A) (wienerOuterSetFun_empty t)
    (fun _ ↦ wienerOuterSetFun_iUnion ht_dense)

/-- Unfolding identity for `pakshirajanWienerMeasure`. -/
theorem pakshirajanWienerMeasure_def (t : ℕ → unitInterval) (ht_dense : Dense (Set.range t)) :
    pakshirajanWienerMeasure t ht_dense =
      Measure.ofMeasurable (fun A _ ↦ wienerOuterSetFun t A) (wienerOuterSetFun_empty t)
        (fun _ ↦ wienerOuterSetFun_iUnion ht_dense) :=
  (rfl)

@[simp, grind =]
theorem pakshirajanWienerMeasure_apply {t : ℕ → unitInterval} (ht_dense : Dense (Set.range t))
    {A : Set WienerPath0} (hA : MeasurableSet A) :
    pakshirajanWienerMeasure t ht_dense A = wienerOuterSetFun t A := by
  rw [pakshirajanWienerMeasure_def, Measure.ofMeasurable_apply A hA]

@[simp]
theorem pakshirajanWienerMeasure_real_apply {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) {A : Set WienerPath0} (hA : MeasurableSet A) :
    (pakshirajanWienerMeasure t ht_dense).real A = wienerSetFunReal t A := by
  rw [Measure.real, pakshirajanWienerMeasure_apply ht_dense hA, wienerSetFunReal_def]

/-- Theorem 2.4 (`main.tex:239-241`): `pakshirajanWienerMeasure t ht_dense` is a probability measure
on the Borel $\sigma$-field $\mathfrak{C}$ of `WienerPath0`. -/
instance isProbabilityMeasure_pakshirajanWienerMeasure {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) :
    IsProbabilityMeasure (pakshirajanWienerMeasure t ht_dense) :=
  ⟨by rw [pakshirajanWienerMeasure_apply ht_dense MeasurableSet.univ,
    wienerOuterSetFun_univ ht_dense]⟩

/-- Countable additivity of $\mu$ in `ℝ`: for any pairwise disjoint sequence $(A_n)$ of Borel
subsets of $\mathbf{C}$, the series $\sum_{n = 0}^\infty \mu(A_n)$ converges to
$\mu(\bigcup_n A_n)$. -/
theorem hasSum_wienerSetFunReal_iUnion {t : ℕ → unitInterval} (ht_dense : Dense (Set.range t))
    {A : ℕ → Set WienerPath0} (hA : ∀ n, MeasurableSet (A n))
    (hdisj : Pairwise (Disjoint on A)) :
    HasSum (fun n ↦ wienerSetFunReal t (A n)) (wienerSetFunReal t (⋃ n, A n)) := by
  have hsum := wienerOuterSetFun_iUnion ht_dense hA hdisj
  have hne : ∑' n, wienerOuterSetFun t (A n) ≠ ⊤ :=
    hsum ▸ wienerOuterSetFun_ne_top t (⋃ n, A n)
  have htsum :
      ∑' n, (wienerOuterSetFun t (A n)).toReal = (∑' n, wienerOuterSetFun t (A n)).toReal :=
    (ENNReal.tsum_toReal_eq fun n ↦ wienerOuterSetFun_ne_top t (A n)).symm
  simpa only [wienerSetFunReal_def, hsum, htsum] using ENNReal.hasSum_toReal hne

/-! ### 3. Boundary-set counterexamples on `WienerPath0`, monotone compact limits, and repairs -/

/-- For any sequence $t : \mathbb{N} \to [0, 1]$ with dense range, there exists a compact boundary
set $E \subseteq \mathbf{C}$ with $\varphi(E) \ge 1/2$. -/
theorem exists_isCompact_isBoundarySet_half_le_compactPhiReal {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) :
    ∃ E : Set WienerPath0, IsCompact E ∧ IsBoundarySet E ∧ (1 / 2 : ℝ) ≤ compactPhiReal t E := by
  let S : Set ℝ :=
    {r : ℝ | ∃ K ⊆ (Set.univ : Set WienerPath0), IsCompact K ∧ compactPhiReal t K = r}
  have hS_ne : S.Nonempty :=
    ⟨0, ∅, Set.empty_subset _, isCompact_empty, compactPhiReal_empty t⟩
  have hS_bdd : BddAbove S := ⟨1, by
    rintro r ⟨K, _, _, rfl⟩
    exact compactPhiReal_le_one t K⟩
  have hsSup : sSup S = 1 := by
    rw [← wienerSetFunReal_eq_sSup t Set.univ, wienerSetFunReal_univ ht_dense]
  have hlt : (1 / 2 : ℝ) < sSup S := by
    rw [hsSup]
    norm_num
  obtain ⟨_, ⟨E, _, hE_comp, rfl⟩, hE_gt⟩ := (lt_csSup_iff hS_bdd hS_ne).mp hlt
  exact ⟨E, hE_comp, IsCompact.isBoundarySet_wienerPath0 hE_comp, hE_gt.le⟩

/-- For any sequence $t : \mathbb{N} \to [0, 1]$ with dense range, there exists a compact boundary
set $E \subseteq \mathbf{C}$ with strictly positive $\varphi(E) > 0$. -/
theorem exists_isCompact_isBoundarySet_compactPhiReal_pos {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) :
    ∃ E : Set WienerPath0, IsCompact E ∧ IsBoundarySet E ∧ 0 < compactPhiReal t E := by
  obtain ⟨E, hE_comp, hE_bdry, hE_ge⟩ :=
    exists_isCompact_isBoundarySet_half_le_compactPhiReal ht_dense
  exact ⟨E, hE_comp, hE_bdry, by linarith⟩

/-- Concrete witness on `ratDenseSeq`: there exists a compact boundary set $E \subseteq \mathbf{C}$
with `0 < compactPhiReal ratDenseSeq E`. -/
theorem exists_isCompact_isBoundarySet_compactPhiReal_ratDenseSeq_pos :
    ∃ E : Set WienerPath0, IsCompact E ∧ IsBoundarySet E ∧ 0 < compactPhiReal ratDenseSeq E :=
  exists_isCompact_isBoundarySet_compactPhiReal_pos dense_range_ratDenseSeq

/-- Counterexample to unguarded Theorem 1.4(i) (`main.tex:143`): refutation on `ratDenseSeq` of
the claim that every compact boundary subset of $\mathbf{C}$ has $\varphi$-value zero. -/
theorem not_forall_isCompact_isBoundarySet_compactPhiReal_eq_zero :
    ¬ ∀ E : Set WienerPath0, IsCompact E → IsBoundarySet E → compactPhiReal ratDenseSeq E = 0 := by
  intro h
  obtain ⟨E, hE_comp, hE_bdry, hE_pos⟩ :=
    exists_isCompact_isBoundarySet_compactPhiReal_ratDenseSeq_pos
  exact hE_pos.ne' (h E hE_comp hE_bdry)

/-- For any sequence $t : \mathbb{N} \to [0, 1]$ with dense range, there exist compact boundary sets
$K_n \subseteq \mathbf{C}$ and a compact limit $E \subseteq \mathbf{C}$ such that $(K_n)$ converges
to $E$ monotonically, antitonically, setwise, and in `Metric.hausdorffEDist`, while
$\varphi(E) > 0$. -/
theorem exists_seq_isCompact_isBoundarySet_compactPhiReal_pos {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) :
    ∃ (K : ℕ → Set WienerPath0) (E : Set WienerPath0),
      (∀ n, IsCompact (K n)) ∧ (∀ n, IsBoundarySet (K n)) ∧ IsCompact E ∧
      Monotone K ∧ Antitone K ∧ (⋃ n, K n) = E ∧ (⋂ n, K n) = E ∧
      Filter.Tendsto (fun n ↦ Metric.hausdorffEDist (K n) E) Filter.atTop (𝓝 0) ∧
      0 < compactPhiReal t E := by
  obtain ⟨E, hE_comp, hE_bdry, hE_pos⟩ :=
    exists_isCompact_isBoundarySet_compactPhiReal_pos ht_dense
  refine ⟨fun _ ↦ E, E, fun _ ↦ hE_comp, fun _ ↦ hE_bdry, hE_comp, monotone_const,
    antitone_const, Set.iUnion_const E, Set.iInter_const E, ?_, hE_pos⟩
  simp_rw [Metric.hausdorffEDist_self]
  exact tendsto_const_nhds

/-- Counterexample to unguarded Theorem 1.4(ii) (`main.tex:144`): concrete refutation on
`ratDenseSeq` of the claim that a limit $E$ of compact boundary subsets $K_n \subseteq \mathbf{C}$
must satisfy $\varphi(E) = 0$. -/
theorem not_forall_seq_isCompact_isBoundarySet_compactPhiReal_eq_zero :
    ¬ ∀ (K : ℕ → Set WienerPath0) (E : Set WienerPath0),
      (∀ n, IsCompact (K n)) → (∀ n, IsBoundarySet (K n)) → IsCompact E →
      Monotone K → Antitone K → (⋃ n, K n) = E → (⋂ n, K n) = E →
      Filter.Tendsto (fun n ↦ Metric.hausdorffEDist (K n) E) Filter.atTop (𝓝 0) →
      compactPhiReal ratDenseSeq E = 0 := by
  intro h
  obtain ⟨K, E, hK_comp, hK_bdry, hE_comp, hmono, hant, hunion, hinter, hhaus, hE_pos⟩ :=
    exists_seq_isCompact_isBoundarySet_compactPhiReal_pos dense_range_ratDenseSeq
  exact hE_pos.ne' (h K E hK_comp hK_bdry hE_comp hmono hant hunion hinter hhaus)

/-- For any sequence $t : \mathbb{N} \to [0, 1]$ with dense range, there exists a monotone
increasing sequence $(K_n)$ of compact boundary subsets of $\mathbf{C}$ whose union satisfies
$\mu(\bigcup_n K_n) > 0$. -/
theorem exists_monotone_isCompact_isBoundarySet_wienerSetFunReal_iUnion_pos
    {t : ℕ → unitInterval} (ht_dense : Dense (Set.range t)) :
    ∃ K : ℕ → Set WienerPath0,
      Monotone K ∧ (∀ n, IsCompact (K n)) ∧ (∀ n, IsBoundarySet (K n)) ∧
      0 < wienerSetFunReal t (⋃ n, K n) := by
  obtain ⟨E, hE_comp, hE_bdry, hE_pos⟩ :=
    exists_isCompact_isBoundarySet_compactPhiReal_pos ht_dense
  refine ⟨fun _ ↦ E, monotone_const, fun _ ↦ hE_comp, fun _ ↦ hE_bdry, ?_⟩
  rw [Set.iUnion_const, wienerSetFunReal_eq_compactPhiReal_of_isCompact hE_comp]
  exact hE_pos

/-- Counterexample to unguarded Theorem 2.2(i) (`main.tex:202`): refutation on `ratDenseSeq` of
the claim that every monotone increasing sequence of compact boundary subsets of $\mathbf{C}$ has
union of $\mu$-value zero. -/
theorem not_forall_monotone_isCompact_isBoundarySet_wienerSetFunReal_iUnion_eq_zero :
    ¬ ∀ K : ℕ → Set WienerPath0,
      Monotone K → (∀ n, IsCompact (K n)) → (∀ n, IsBoundarySet (K n)) →
      wienerSetFunReal ratDenseSeq (⋃ n, K n) = 0 := by
  intro h
  obtain ⟨K, hmono, hK_comp, hK_bdry, hpos⟩ :=
    exists_monotone_isCompact_isBoundarySet_wienerSetFunReal_iUnion_pos dense_range_ratDenseSeq
  exact hpos.ne' (h K hmono hK_comp hK_bdry)

/-- If $A : \mathbb{N} \to \mathrm{Set}\;\mathbf{C}$ is monotone, then
`n ↦ wienerOuterSetFun t (A n)` is monotone. -/
theorem monotone_wienerOuterSetFun_of_monotone {t : ℕ → unitInterval} {A : ℕ → Set WienerPath0}
    (hmono : Monotone A) : Monotone fun n ↦ wienerOuterSetFun t (A n) :=
  fun _ _ hmn ↦ wienerOuterSetFun_mono (hmono hmn)

/-- If $A : \mathbb{N} \to \mathrm{Set}\;\mathbf{C}$ is monotone, then $n \mapsto \mu(A_n)$ is
monotone. -/
theorem monotone_wienerSetFunReal_of_monotone {t : ℕ → unitInterval} {A : ℕ → Set WienerPath0}
    (hmono : Monotone A) : Monotone fun n ↦ wienerSetFunReal t (A n) :=
  fun _ _ hmn ↦ wienerSetFunReal_mono (hmono hmn)

/-- Continuity of $\varphi$ from below along compact subsets exhausting a compact set: if $K_n$ and
$K_0$ are compact subsets of $\mathbf{C}$ with $K_n \uparrow K_0$, then
$\varphi(K_n) \to \varphi(K_0)$ as $n \to \infty$. -/
theorem tendsto_compactPhiReal_of_monotone_isCompact_iUnion_eq {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) {K : ℕ → Set WienerPath0} {K₀ : Set WienerPath0}
    (hK : ∀ n, IsCompact (K n)) (hK₀ : IsCompact K₀) (hmono : Monotone K)
    (hunion : (⋃ n, K n) = K₀) :
    Filter.Tendsto (fun n ↦ compactPhiReal t (K n)) Filter.atTop
      (𝓝 (compactPhiReal t K₀)) := by
  have heq_n (n : ℕ) :
      compactPhiReal t (K n) = (pakshirajanWienerMeasure t ht_dense).real (K n) := by
    rw [pakshirajanWienerMeasure_real_apply ht_dense (hK n).isClosed.measurableSet,
      wienerSetFunReal_eq_compactPhiReal_of_isCompact (hK n)]
  have heq_0 : compactPhiReal t K₀ = (pakshirajanWienerMeasure t ht_dense).real K₀ := by
    rw [pakshirajanWienerMeasure_real_apply ht_dense hK₀.isClosed.measurableSet,
      wienerSetFunReal_eq_compactPhiReal_of_isCompact hK₀]
  simp_rw [heq_n, heq_0, ← hunion, Measure.real]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hmono)

/-- Theorem 2.2(ii) (`main.tex:203`): continuity of $\mu$ from below along compact subsets
exhausting a compact set; if $K_n$ and $K_0$ are compact subsets of $\mathbf{C}$ with
$K_n \uparrow K_0$, then $\mu(K_n) \to \mu(K_0)$ as $n \to \infty$. -/
theorem tendsto_wienerSetFunReal_of_monotone_isCompact_iUnion_eq {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) {K : ℕ → Set WienerPath0} {K₀ : Set WienerPath0}
    (hK : ∀ n, IsCompact (K n)) (hK₀ : IsCompact K₀) (hmono : Monotone K)
    (hunion : (⋃ n, K n) = K₀) :
    Filter.Tendsto (fun n ↦ wienerSetFunReal t (K n)) Filter.atTop
      (𝓝 (wienerSetFunReal t K₀)) := by
  simp_rw [fun n ↦ wienerSetFunReal_eq_compactPhiReal_of_isCompact (t := t) (hK n),
    wienerSetFunReal_eq_compactPhiReal_of_isCompact (t := t) hK₀]
  exact tendsto_compactPhiReal_of_monotone_isCompact_iUnion_eq ht_dense hK hK₀ hmono hunion

/-- Amended Theorem 1.4(ii) (`main.tex:144`): sharp monotone-exhaustion vanishing principle for
$\varphi$; if $K_n$ and $K_0$ are compact subsets of $\mathbf{C}$ with $K_n \uparrow K_0$ and
$\varphi(K_n) = 0$ for every $n$, then $\varphi(K_0) = 0$. -/
theorem compactPhiReal_eq_zero_of_monotone_isCompact_iUnion_eq {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) {K : ℕ → Set WienerPath0} {K₀ : Set WienerPath0}
    (hK : ∀ n, IsCompact (K n)) (hK₀ : IsCompact K₀) (hmono : Monotone K)
    (hunion : (⋃ n, K n) = K₀) (hzero : ∀ n, compactPhiReal t (K n) = 0) :
    compactPhiReal t K₀ = 0 := by
  have hlim := tendsto_compactPhiReal_of_monotone_isCompact_iUnion_eq ht_dense hK hK₀ hmono hunion
  simp_rw [hzero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- Amended Theorem 2.2(i) (`main.tex:202, 207`): sharp monotone-union vanishing principle for
$\mu$; if $(K_n)$ is a monotone increasing sequence of compact subsets of $\mathbf{C}$ with
$\varphi(K_n) = 0$ for every $n$, then $\mu(\bigcup_n K_n) = 0$. -/
theorem wienerSetFunReal_iUnion_eq_zero_of_monotone_isCompact {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) {K : ℕ → Set WienerPath0}
    (hK : ∀ n, IsCompact (K n)) (hmono : Monotone K)
    (hzero : ∀ n, compactPhiReal t (K n) = 0) :
    wienerSetFunReal t (⋃ n, K n) = 0 := by
  refine le_antisymm ?_ (wienerSetFunReal_nonneg t (⋃ n, K n))
  rw [wienerSetFunReal_eq_sSup]
  refine csSup_le ⟨0, ∅, Set.empty_subset _, isCompact_empty, compactPhiReal_empty t⟩ ?_
  rintro r ⟨C, hCU, hC, rfl⟩
  have hCK_comp (n : ℕ) : IsCompact (C ∩ K n) := hC.inter_right (hK n).isClosed
  have hCK_mono : Monotone fun n ↦ C ∩ K n :=
    fun _ _ hmn ↦ Set.inter_subset_inter_right C (hmono hmn)
  have hCK_union : (⋃ n, C ∩ K n) = C := by
    rw [← Set.inter_iUnion, Set.inter_eq_left.mpr hCU]
  have hCK_zero (n : ℕ) : compactPhiReal t (C ∩ K n) = 0 :=
    le_antisymm ((compactPhiReal_mono Set.inter_subset_right).trans_eq (hzero n))
      (compactPhiReal_nonneg t (C ∩ K n))
  exact (compactPhiReal_eq_zero_of_monotone_isCompact_iUnion_eq ht_dense hCK_comp hC hCK_mono
    hCK_union hCK_zero).le

/-- Specialization of `wienerSetFunReal_iUnion_eq_zero_of_monotone_isCompact` to compact sets lying
in finite-dimensional subspaces: for an injective sequence $t : \mathbb{N} \to (0, 1]$ with dense
range in $[0, 1]$, if $(K_n)$ is a monotone sequence of compact sets with $K_n \subseteq V_n$ for
finite-dimensional subspaces $V_n \le \mathbf{C}$, then $\mu(\bigcup_n K_n) = 0$. -/
theorem wienerSetFunReal_iUnion_eq_zero_of_subset_finiteDimensional {t : ℕ → unitInterval}
    (ht_pos : ∀ n, 0 < (t n : ℝ)) (ht_inj : Function.Injective t)
    (ht_dense : Dense (Set.range t))
    {V : ℕ → Submodule ℝ WienerPath0} [∀ n, FiniteDimensional ℝ (V n)]
    {K : ℕ → Set WienerPath0} (hK : ∀ n, IsCompact (K n)) (hmono : Monotone K)
    (hKV : ∀ n, K n ⊆ (V n : Set WienerPath0)) :
    wienerSetFunReal t (⋃ n, K n) = 0 :=
  wienerSetFunReal_iUnion_eq_zero_of_monotone_isCompact ht_dense hK hmono fun n ↦
    compactPhiReal_eq_zero_of_subset_finiteDimensional ht_pos ht_inj (hKV n)

/-- Theorem 2.2(iii) (`main.tex:204`): continuity of $\mu$ along any monotone increasing sequence of
compact subsets of $\mathbf{C}$; if $K_n$ are compact and $K_n \uparrow$, then
$\mu(K_n) \to \mu(\bigcup_n K_n)$ as $n \to \infty$. -/
theorem tendsto_wienerSetFunReal_iUnion_of_monotone_isCompact {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) {K : ℕ → Set WienerPath0}
    (hK : ∀ n, IsCompact (K n)) (hmono : Monotone K) :
    Filter.Tendsto (fun n ↦ wienerSetFunReal t (K n)) Filter.atTop
      (𝓝 (wienerSetFunReal t (⋃ n, K n))) := by
  have hmeas (n : ℕ) : MeasurableSet (K n) := (hK n).isClosed.measurableSet
  simp_rw [← pakshirajanWienerMeasure_real_apply ht_dense (hmeas _),
    ← pakshirajanWienerMeasure_real_apply ht_dense (MeasurableSet.iUnion hmeas), Measure.real]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hmono)

/-! ### 4. Monotone convergence of $\mu$ on Borel sets -/

/-- Theorem 2.3(i) (`main.tex:222`): continuity of $\mu$ from below for Borel sets exhausting a
compact set; if $A_n \in \mathfrak{C}$ satisfy $A_n \uparrow K$ for a compact subset
$K \subseteq \mathbf{C}$, then $\mu(A_n) \to \mu(K)$ as $n \to \infty$. -/
theorem tendsto_wienerSetFunReal_of_monotone_measurableSet_iUnion_eq_isCompact
    {t : ℕ → unitInterval} (ht_dense : Dense (Set.range t))
    {A : ℕ → Set WienerPath0} {K : Set WienerPath0}
    (hA : ∀ n, MeasurableSet (A n)) (hK : IsCompact K) (hmono : Monotone A)
    (hunion : (⋃ n, A n) = K) :
    Filter.Tendsto (fun n ↦ wienerSetFunReal t (A n)) Filter.atTop
      (𝓝 (wienerSetFunReal t K)) := by
  simp_rw [← pakshirajanWienerMeasure_real_apply ht_dense (hA _),
    ← pakshirajanWienerMeasure_real_apply ht_dense hK.isClosed.measurableSet, ← hunion,
    Measure.real]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hmono)

/-- Theorem 2.3(ii) (`main.tex:223`): continuity of $\mu$ from below along any monotone increasing
sequence of Borel subsets of $\mathbf{C}$; if $A_n \in \mathfrak{C}$ satisfy $A_n \uparrow$, then
$\mu(A_n) \to \mu(\bigcup_n A_n)$ as $n \to \infty$. -/
theorem tendsto_wienerSetFunReal_iUnion_of_monotone_measurableSet {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) {A : ℕ → Set WienerPath0}
    (hA : ∀ n, MeasurableSet (A n)) (hmono : Monotone A) :
    Filter.Tendsto (fun n ↦ wienerSetFunReal t (A n)) Filter.atTop
      (𝓝 (wienerSetFunReal t (⋃ n, A n))) := by
  simp_rw [← pakshirajanWienerMeasure_real_apply ht_dense (hA _),
    ← pakshirajanWienerMeasure_real_apply ht_dense (MeasurableSet.iUnion hA), Measure.real]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hmono)

/-- `ℝ≥0∞`-valued companion to `tendsto_wienerSetFunReal_iUnion_of_monotone_measurableSet`: along
any monotone increasing sequence of Borel subsets $A_n \subseteq \mathbf{C}$,
`wienerOuterSetFun t (A n)` converges to `wienerOuterSetFun t (⋃ n, A n)`. -/
theorem tendsto_wienerOuterSetFun_iUnion_of_monotone_measurableSet {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) {A : ℕ → Set WienerPath0}
    (hA : ∀ n, MeasurableSet (A n)) (hmono : Monotone A) :
    Filter.Tendsto (fun n ↦ wienerOuterSetFun t (A n)) Filter.atTop
      (𝓝 (wienerOuterSetFun t (⋃ n, A n))) := by
  simp_rw [← pakshirajanWienerMeasure_apply ht_dense (hA _),
    ← pakshirajanWienerMeasure_apply ht_dense (MeasurableSet.iUnion hA)]
  exact tendsto_measure_iUnion_atTop hmono

/-- Theorem 2.3(ii) (`main.tex:223`) with an explicit Borel target set: if
$A_n, A_0 \in \mathfrak{C}$ satisfy $A_n \uparrow A_0$, then $\mu(A_n) \to \mu(A_0)$ as
$n \to \infty$. -/
theorem tendsto_wienerSetFunReal_of_monotone_measurableSet_iUnion_eq {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) {A : ℕ → Set WienerPath0} {A₀ : Set WienerPath0}
    (hA : ∀ n, MeasurableSet (A n)) (hA₀ : MeasurableSet A₀) (hmono : Monotone A)
    (hunion : (⋃ n, A n) = A₀) :
    Filter.Tendsto (fun n ↦ wienerSetFunReal t (A n)) Filter.atTop
      (𝓝 (wienerSetFunReal t A₀)) := by
  simp_rw [← pakshirajanWienerMeasure_real_apply ht_dense (hA _),
    ← pakshirajanWienerMeasure_real_apply ht_dense hA₀, ← hunion, Measure.real]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hmono)

/-! ### 5. Brownian finite-dimensional distributions, Wiener characterization, and uniqueness -/

private lemma map_prefixTime_pakshirajanWienerMeasure {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) (n : ℕ) :
    (pakshirajanWienerMeasure t ht_dense).map (coordProj (prefixTime t n)) =
      fddGaussian (prefixTime t n) := by
  have hle : ∀ B : Set (EuclideanSpace ℝ (Fin (n + 1))), MeasurableSet B →
      (pakshirajanWienerMeasure t ht_dense).map (coordProj (prefixTime t n)) B ≤
        fddGaussian (prefixTime t n) B := by
    intro B hB
    rw [Measure.map_apply (measurable_coordProj (prefixTime t n)) hB,
      pakshirajanWienerMeasure_apply ht_dense (hB.preimage (measurable_coordProj (prefixTime t n))),
      wienerOuterSetFun_def]
    refine iSup₂_le fun K hKB ↦ iSup_le fun _ ↦ ?_
    calc
      compactPhi t K ≤ fddGaussian (prefixTime t n) (coordProj (prefixTime t n) '' K) := by
        rw [compactPhi_def]
        exact iInf_le _ n
      _ ≤ fddGaussian (prefixTime t n) B :=
          measure_mono (Set.image_subset_iff.mpr hKB)
  ext B hB
  have h1 : ((pakshirajanWienerMeasure t ht_dense).map (coordProj (prefixTime t n)) B).toReal ≤
      (fddGaussian (prefixTime t n) B).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (hle B hB)
  have hle_compl := hle Bᶜ hB.compl
  rw [measure_compl hB (measure_ne_top _ _), measure_compl hB (measure_ne_top _ _),
    measure_univ, measure_univ] at hle_compl
  have h2 :
      (1 - (pakshirajanWienerMeasure t ht_dense).map (coordProj (prefixTime t n)) B).toReal ≤
        (1 - fddGaussian (prefixTime t n) B).toReal :=
    ENNReal.toReal_mono (by simp) hle_compl
  have hb1 : (pakshirajanWienerMeasure t ht_dense).map (coordProj (prefixTime t n)) B ≤ 1 :=
    (measure_mono (Set.subset_univ B)).trans_eq measure_univ
  have hb2 : fddGaussian (prefixTime t n) B ≤ 1 :=
    (measure_mono (Set.subset_univ B)).trans_eq measure_univ
  rw [ENNReal.toReal_sub_of_le hb1 (by simp), ENNReal.toReal_sub_of_le hb2 (by simp),
    ENNReal.toReal_one] at h2
  have heq_real :
      ((pakshirajanWienerMeasure t ht_dense).map (coordProj (prefixTime t n)) B).toReal =
        (fddGaussian (prefixTime t n) B).toReal := by linarith
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp heq_real

private lemma quadForm_weighted_single {N p : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (idx : Fin p → Fin N) (ξ : Fin p → ℝ) :
    let w : EuclideanSpace ℝ (Fin N) := ∑ j : Fin p, ξ j • EuclideanSpace.single (idx j) 1
    w.ofLp ⬝ᵥ M.mulVec w.ofLp =
      ∑ j : Fin p, ∑ r : Fin p, ξ j * ξ r * M (idx j) (idx r) := by
  intro w
  have hev (a : Fin N) : w.ofLp a = ∑ j : Fin p, if idx j = a then ξ j else 0 := by
    simp [w, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.single_apply, eq_comm]
  have hmulVec (a : Fin N) : (M.mulVec w.ofLp) a = ∑ r : Fin p, ξ r * M a (idx r) := by
    rw [Matrix.mulVec, dotProduct]
    simp_rw [hev, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [mul_comm]
  rw [dotProduct]
  simp_rw [hev, hmulVec, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- Remark 5(i) (`main.tex:248-250`): pushing `pakshirajanWienerMeasure` forward along any
coordinate projection `coordProj u` yields the centered $p$-variate Brownian Gaussian measure
`fddGaussian u`. -/
theorem map_coordProj_pakshirajanWienerMeasure {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) {p : ℕ} (u : Fin p → unitInterval) :
    (pakshirajanWienerMeasure t ht_dense).map (coordProj u) = fddGaussian u := by
  let P := pakshirajanWienerMeasure t ht_dense
  have happrox (j : Fin p) : ∃ idx : ℕ → ℕ, Tendsto (fun m ↦ t (idx m)) atTop (𝓝 (u j)) := by
    have hball : ∀ m : ℕ, ∃ k : ℕ, dist (t k) (u j) < 1 / ((m : ℝ) + 1) := by
      intro m
      obtain ⟨y, hy_ball, ⟨k, rfl⟩⟩ := Metric.dense_iff.mp ht_dense (u j) (1 / ((m : ℝ) + 1))
        (by positivity)
      exact ⟨k, Metric.mem_ball.mp hy_ball⟩
    choose idx hidx using hball
    refine ⟨idx, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    exact ⟨M, fun m hm ↦ (hidx m).trans (lt_of_le_of_lt
      (one_div_le_one_div_of_le (by positivity) (by gcongr)) hM)⟩
  choose idx hidx using happrox
  let u_seq : ℕ → Fin p → unitInterval := fun m j ↦ t (idx j m)
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  have hcf_seq (m : ℕ) :
      charFun (P.map (coordProj (u_seq m))) ξ = charFun (fddGaussian (u_seq m)) ξ := by
    let N : ℕ := Finset.univ.sup fun j : Fin p ↦ idx j m
    let idx' : Fin p → Fin (N + 1) := fun j ↦
      ⟨idx j m,
        Nat.lt_succ_of_le (Finset.le_sup (f := fun j : Fin p ↦ idx j m) (Finset.mem_univ j))⟩
    let L : EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
      { toFun := fun y ↦ WithLp.toLp 2 (fun j ↦ y (idx' j))
        map_add' := fun _ _ ↦ by ext j; rfl
        map_smul' := fun _ _ ↦ by ext j; rfl
        cont := by fun_prop }
    have hcomp : coordProj (u_seq m) = L ∘ coordProj (prefixTime t N) := by
      ext x j
      simp [coordProj_apply, L, u_seq, prefixTime_apply, idx']
    have hmap : P.map (coordProj (u_seq m)) = (fddGaussian (prefixTime t N)).map L := by
      rw [hcomp, ← Measure.map_map L.measurable (measurable_coordProj (prefixTime t N)),
        map_prefixTime_pakshirajanWienerMeasure ht_dense N]
    rw [hmap, charFun_apply]
    let w : EuclideanSpace ℝ (Fin (N + 1)) := ∑ j : Fin p, ξ j • EuclideanSpace.single (idx' j) 1
    have hinner (y : EuclideanSpace ℝ (Fin (N + 1))) :
        inner ℝ (L y) ξ = inner ℝ y w := by
      have hw : ∀ a : Fin (N + 1), w.ofLp a = ∑ j : Fin p, if idx' j = a then ξ j else 0 := by
        intro a
        simp [w, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.single_apply, eq_comm]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, L, ContinuousLinearMap.coe_mk',
        LinearMap.coe_mk, AddHom.coe_mk, hw]
      simp_rw [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp
    have hint :
        ∫ z : EuclideanSpace ℝ (Fin p), Complex.exp (↑(inner ℝ z ξ) * Complex.I)
            ∂((fddGaussian (prefixTime t N)).map L) =
          charFun (fddGaussian (prefixTime t N)) w := by
      rw [integral_map L.measurable.aemeasurable (by fun_prop), charFun_apply]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [hinner y]
    rw [hint, charFun_fddGaussian, charFun_fddGaussian]
    congr 1
    have hq1 := quadForm_weighted_single (bmCovMatrix (prefixTime t N)) idx' ξ
    dsimp only at hq1
    have hq2 : ξ.ofLp ⬝ᵥ (bmCovMatrix (u_seq m)).mulVec ξ.ofLp =
        ∑ j : Fin p, ∑ r : Fin p, ξ j * ξ r * (bmCovMatrix (prefixTime t N)) (idx' j) (idx' r) := by
      simp only [dotProduct, Matrix.mulVec, bmCovMatrix_apply, prefixTime_apply, idx', u_seq,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hq1, hq2]
  have hlim_lhs :
      Tendsto (fun m ↦ charFun (P.map (coordProj (u_seq m))) ξ) atTop
        (𝓝 (charFun (P.map (coordProj u)) ξ)) := by
    have hrew (u' : Fin p → unitInterval) :
        charFun (P.map (coordProj u')) ξ =
          ∫ x : WienerPath0, Complex.exp (↑(inner ℝ (coordProj u' x) ξ) * Complex.I) ∂P := by
      rw [charFun_apply, integral_map (measurable_coordProj u').aemeasurable (by fun_prop)]
    simp_rw [hrew]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun m ↦ (Continuous.aestronglyMeasurable (by fun_prop)))
      (integrable_const (1 : ℝ))
      (fun m ↦ Eventually.of_forall fun x ↦ by
        simp [Complex.norm_exp_ofReal_mul_I])
      (Eventually.of_forall fun x ↦ ?_)
    have hinner_lim : Tendsto (fun m ↦ inner ℝ (coordProj (u_seq m) x) ξ) atTop
        (𝓝 (inner ℝ (coordProj u x) ξ)) := by
      have heq (u' : Fin p → unitInterval) :
          inner ℝ (coordProj u' x) ξ = ∑ j : Fin p, ξ.ofLp j * (x : C(unitInterval, ℝ)) (u' j) := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, coordProj_apply]
      simp_rw [heq]
      refine tendsto_finsetSum _ fun j _ ↦ ?_
      exact tendsto_const_nhds.mul
        ((x : C(unitInterval, ℝ)).continuous.continuousAt.tendsto.comp (hidx j))
    have hcont_exp : Continuous fun r : ℝ ↦ Complex.exp ((r : ℂ) * Complex.I) := by fun_prop
    exact hcont_exp.continuousAt.tendsto.comp hinner_lim
  have hlim_rhs :
      Tendsto (fun m ↦ charFun (fddGaussian (u_seq m)) ξ) atTop
        (𝓝 (charFun (fddGaussian u) ξ)) := by
    simp_rw [charFun_fddGaussian]
    have hquad_lim :
        Tendsto (fun m ↦ ξ.ofLp ⬝ᵥ (bmCovMatrix (u_seq m)).mulVec ξ.ofLp) atTop
          (𝓝 (ξ.ofLp ⬝ᵥ (bmCovMatrix u).mulVec ξ.ofLp)) := by
      have hsum (u' : Fin p → unitInterval) :
          ξ.ofLp ⬝ᵥ (bmCovMatrix u').mulVec ξ.ofLp =
            ∑ j : Fin p, ∑ r : Fin p, ξ j * ξ r * min (u' j : ℝ) (u' r : ℝ) := by
        simp only [dotProduct, Matrix.mulVec, bmCovMatrix_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
      simp_rw [hsum]
      refine tendsto_finsetSum _ fun j _ ↦ tendsto_finsetSum _ fun r _ ↦ ?_
      refine tendsto_const_nhds.mul ?_
      exact (continuous_subtype_val.tendsto _ |>.comp (hidx j)).min
        (continuous_subtype_val.tendsto _ |>.comp (hidx r))
    have hcont : Continuous fun r : ℝ ↦ Complex.exp (-(r : ℂ) / 2) := by fun_prop
    exact hcont.continuousAt.tendsto.comp hquad_lim
  refine tendsto_nhds_unique hlim_lhs
    (hlim_rhs.congr' (Eventually.of_forall fun m ↦ (hcf_seq m).symm))

/-- Under `pakshirajanWienerMeasure`, any finite coordinate vector $\pi_{u_1, \dots, u_p}$ has the
multivariate Gaussian law $\mathcal{N}(0, (\min\{u_j, u_r\})_{j, r})$. -/
theorem hasLaw_coordProj_pakshirajanWienerMeasure {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) {p : ℕ} (u : Fin p → unitInterval) :
    HasLaw (coordProj u) (ProbabilityTheory.multivariateGaussian 0 (bmCovMatrix u))
      (pakshirajanWienerMeasure t ht_dense) := by
  refine HasLaw.mk (measurable_coordProj u).aemeasurable ?_
  rw [← fddGaussian_def, map_coordProj_pakshirajanWienerMeasure ht_dense u]

/-- Every coordinate evaluation $x \mapsto x(u)$ ($u \in [0, 1]$) has expectation $0$ under
`pakshirajanWienerMeasure`. -/
theorem integral_eval_pakshirajanWienerMeasure {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) (u : unitInterval) :
    ∫ x : WienerPath0, (x : C(unitInterval, ℝ)) u ∂(pakshirajanWienerMeasure t ht_dense) = 0 := by
  let u₀ : Fin 1 → unitInterval := fun _ ↦ u
  have hmeas_eval : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
      ((pakshirajanWienerMeasure t ht_dense).map (coordProj u₀)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.aestronglyMeasurable
  have hmap := integral_map (measurable_coordProj u₀).aemeasurable hmeas_eval
  have heval : (fun x : WienerPath0 ↦ (x : C(unitInterval, ℝ)) u) =
      fun x : WienerPath0 ↦ coordProj u₀ x 0 := by
    ext x
    simp only [coordProj_apply, u₀]
  rw [heval, ← hmap, map_coordProj_pakshirajanWienerMeasure ht_dense u₀,
    integral_eval_fddGaussian u₀ 0]

/-- Remark 5(i) (`main.tex:249`): under `pakshirajanWienerMeasure`, the covariance between $x(u_1)$
and $x(u_2)$ equals $\min\{u_1, u_2\}$ for all $u_1, u_2 \in [0, 1]$. -/
theorem covariance_eval_pakshirajanWienerMeasure {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) (u₁ u₂ : unitInterval) :
    cov[fun x : WienerPath0 ↦ (x : C(unitInterval, ℝ)) u₁,
      fun x : WienerPath0 ↦ (x : C(unitInterval, ℝ)) u₂;
      pakshirajanWienerMeasure t ht_dense] = min (u₁ : ℝ) (u₂ : ℝ) := by
  let u : Fin 2 → unitInterval := fun j ↦ if j = 0 then u₁ else u₂
  have hu0 : u 0 = u₁ := rfl
  have hu1 : u 1 = u₂ := rfl
  have hmeas0 : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
      ((pakshirajanWienerMeasure t ht_dense).map (coordProj u)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.aestronglyMeasurable
  have hmeas1 : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)
      ((pakshirajanWienerMeasure t ht_dense).map (coordProj u)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable.aestronglyMeasurable
  have hcov := covariance_map hmeas0 hmeas1 (measurable_coordProj u).aemeasurable
  have hf0 : ((fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) ∘ coordProj u) =
      fun x : WienerPath0 ↦ (x : C(unitInterval, ℝ)) u₁ := by
    ext x
    simp only [Function.comp_apply, coordProj_apply, hu0]
  have hf1 : ((fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) ∘ coordProj u) =
      fun x : WienerPath0 ↦ (x : C(unitInterval, ℝ)) u₂ := by
    ext x
    simp only [Function.comp_apply, coordProj_apply, hu1]
  rw [← hf0, ← hf1, ← hcov, map_coordProj_pakshirajanWienerMeasure ht_dense u,
    covariance_eval_fddGaussian u 0 1, hu0, hu1]

/-- Remark 5(i, ii) (`main.tex:250-251`): the pushforward of `pakshirajanWienerMeasure` to
$C([0, 1], \mathbb{R})$ satisfies the standard unit-variance Wiener measure characterization
`ProbabilityTheory.IsWienerMeasure 1`. -/
theorem isWienerMeasure_map_subtype_val_pakshirajanWienerMeasure {t : ℕ → unitInterval}
    (ht_dense : Dense (Set.range t)) :
    ProbabilityTheory.IsWienerMeasure 1
      ((pakshirajanWienerMeasure t ht_dense).map Subtype.val) := by
  rw [ProbabilityTheory.isWienerMeasure_iff]
  intro J
  refine (MeasurableEquiv.toLp 2 (J → ℝ)).map_measurableEquiv_injective ?_
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  rw [MeasurableEquiv.coe_toLp, charFun_map_toLp_wienerFDD, NNReal.coe_one, one_mul]
  let e : Fin J.card ≃ J := (Finset.equivFinOfCardEq rfl).symm
  let u : Fin J.card → unitInterval := fun j ↦ (e j : unitInterval)
  let L : EuclideanSpace ℝ (Fin J.card) →L[ℝ] EuclideanSpace ℝ J :=
    { toFun := fun y ↦ WithLp.toLp 2 (fun s : J ↦ y (e.symm s))
      map_add' := fun _ _ ↦ by ext s; rfl
      map_smul' := fun _ _ ↦ by ext s; rfl
      cont := by fun_prop }
  have hcomp :
      (WithLp.toLp 2 ∘ ContinuousMap.evalFinset J) ∘ Subtype.val = L ∘ coordProj u := by
    ext x s
    simp [L, coordProj_apply, u]
  have hmap :
      (((pakshirajanWienerMeasure t ht_dense).map Subtype.val).map
          (ContinuousMap.evalFinset J)).map (WithLp.toLp 2) =
        (fddGaussian u).map L := by
    rw [Measure.map_map (by fun_prop) (ContinuousMap.measurable_evalFinset J),
      Measure.map_map (by fun_prop) measurable_subtype_coe,
      hcomp, ← Measure.map_map L.measurable (measurable_coordProj u),
      map_coordProj_pakshirajanWienerMeasure ht_dense u]
  rw [hmap, charFun_apply]
  let w : EuclideanSpace ℝ (Fin J.card) := WithLp.toLp 2 (fun j : Fin J.card ↦ ξ (e j))
  have hinner (y : EuclideanSpace ℝ (Fin J.card)) : inner ℝ (L y) ξ = inner ℝ y w := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, L, w,
      ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
    exact (Fintype.sum_equiv e (fun j : Fin J.card ↦ w.ofLp j * y.ofLp j)
      (fun s : J ↦ ξ.ofLp s * y.ofLp (e.symm s)) fun j ↦ by simp [w]).symm
  have hint :
      ∫ z : EuclideanSpace ℝ J, Complex.exp (↑(inner ℝ z ξ) * Complex.I) ∂((fddGaussian u).map L) =
        charFun (fddGaussian u) w := by
    rw [integral_map L.measurable.aemeasurable (by fun_prop), charFun_apply]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [hinner y]
  rw [hint, charFun_fddGaussian]
  congr 1
  have hdot : w.ofLp ⬝ᵥ (bmCovMatrix u).mulVec w.ofLp =
      ∑ s : J, ∑ t' : J, ξ.ofLp s * ξ.ofLp t' * min (s : ℝ) (t' : ℝ) := by
    simp only [dotProduct, Matrix.mulVec, bmCovMatrix_apply, w, Finset.mul_sum]
    have hrew :
        (∑ j : Fin J.card, ∑ k : Fin J.card,
          ξ.ofLp (e j) * (min (u j : ℝ) (u k : ℝ) * ξ.ofLp (e k))) =
        ∑ s : J, ∑ t' : J, ξ.ofLp s * ξ.ofLp t' * min (s : ℝ) (t' : ℝ) := by
      refine (Fintype.sum_equiv e _ (fun s : J ↦ ∑ k : Fin J.card,
        ξ.ofLp s * (min (s : ℝ) (u k : ℝ) * ξ.ofLp (e k))) fun j ↦ ?_).trans ?_
      · simp [u]
      · refine Finset.sum_congr rfl fun s _ ↦ Fintype.sum_equiv e _ _ fun k ↦ ?_
        simp [u]
        ring
    exact hrew
  rw [hdot]

/-- `pakshirajanWienerMeasure` is independent of the choice of dense sequence in $[0, 1]$. -/
theorem pakshirajanWienerMeasure_congr {t₁ t₂ : ℕ → unitInterval}
    (ht₁ : Dense (Set.range t₁)) (ht₂ : Dense (Set.range t₂)) :
    pakshirajanWienerMeasure t₁ ht₁ = pakshirajanWienerMeasure t₂ ht₂ := by
  have heq_map :
      (pakshirajanWienerMeasure t₁ ht₁).map Subtype.val =
        (pakshirajanWienerMeasure t₂ ht₂).map Subtype.val :=
    (isWienerMeasure_map_subtype_val_pakshirajanWienerMeasure ht₁).eq_of_isWienerMeasure
      (isWienerMeasure_map_subtype_val_pakshirajanWienerMeasure ht₂)
  exact (MeasurableEmbedding.subtype_coe measurableSet_wienerSubmodule0).map_injective heq_map

/-- Concrete specialization of `pakshirajanWienerMeasure` on the injective enumeration `ratDenseSeq`
of the rational numbers in $(0, 1]$. -/
noncomputable def ratPakshirajanWienerMeasure : Measure WienerPath0 :=
  pakshirajanWienerMeasure ratDenseSeq dense_range_ratDenseSeq

/-- Unfolding identity for `ratPakshirajanWienerMeasure`. -/
theorem ratPakshirajanWienerMeasure_def :
    ratPakshirajanWienerMeasure =
      pakshirajanWienerMeasure ratDenseSeq dense_range_ratDenseSeq :=
  (rfl)

@[simp, grind =]
theorem ratPakshirajanWienerMeasure_apply {A : Set WienerPath0} (hA : MeasurableSet A) :
    ratPakshirajanWienerMeasure A = wienerOuterSetFun ratDenseSeq A := by
  rw [ratPakshirajanWienerMeasure_def,
    pakshirajanWienerMeasure_apply dense_range_ratDenseSeq hA]

@[simp]
theorem ratPakshirajanWienerMeasure_real_apply {A : Set WienerPath0} (hA : MeasurableSet A) :
    ratPakshirajanWienerMeasure.real A = wienerSetFunReal ratDenseSeq A := by
  rw [ratPakshirajanWienerMeasure_def,
    pakshirajanWienerMeasure_real_apply dense_range_ratDenseSeq hA]

/-- `ratPakshirajanWienerMeasure` is a probability measure on `WienerPath0`. -/
instance isProbabilityMeasure_ratPakshirajanWienerMeasure :
    IsProbabilityMeasure ratPakshirajanWienerMeasure := by
  rw [ratPakshirajanWienerMeasure_def]
  infer_instance

/- Concrete intended-domain witness simultaneously instantiating all standing hypotheses of the
construction on `ratDenseSeq` — strict positivity in `(0, 1]`, injectivity, density in `[0, 1]`,
strict positive-definiteness of all finite-dimensional Brownian covariance matrices, probability
normalization of `ratPakshirajanWienerMeasure`, and the `IsWienerMeasure 1` property of its ambient
pushforward. -/
example :
    (∀ n, 0 < (ratDenseSeq n : ℝ)) ∧
      Function.Injective ratDenseSeq ∧
      Dense (Set.range ratDenseSeq) ∧
      (∀ n, (bmCovMatrix (prefixTime ratDenseSeq n)).PosDef) ∧
      IsProbabilityMeasure ratPakshirajanWienerMeasure ∧
      ProbabilityTheory.IsWienerMeasure 1 (ratPakshirajanWienerMeasure.map Subtype.val) := by
  refine ⟨ratDenseSeq_pos, injective_ratDenseSeq, dense_range_ratDenseSeq,
    fun n ↦ posDef_bmCovMatrix (prefixTime_pos ratDenseSeq_pos n)
      (injective_prefixTime injective_ratDenseSeq n),
    inferInstance, ?_⟩
  rw [ratPakshirajanWienerMeasure_def]
  exact isWienerMeasure_map_subtype_val_pakshirajanWienerMeasure dense_range_ratDenseSeq

end Papers.arxiv_2011_05584
