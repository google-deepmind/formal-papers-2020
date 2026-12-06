/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henrik Eisenmann, Yuji Nakatsukasa,
   "Solving two-parameter eigenvalue problems using an alternating method", arXiv:2008.03385v2
   (2020, rev. 2021), https://arxiv.org/abs/2008.03385; published in Linear Algebra and its
   Applications (2022), DOI: https://doi.org/10.1016/j.laa.2022.02.024. Original paper
   copyright (c) 2020-2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.GeneralizedSpectrum
public import PaperLib.Analysis.Matrix.PencilInertia
public import Papers.arxiv_2008_03385.Setting

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Two-Parameter Eigenvalue Index, Sylvester Inertia Congruence, and Unique Index Existence

Formalization of Section 2.2 (index definition, Sylvester inertia lemma for generalized
eigenvalue problems, and existence and uniqueness of the eigenvalue of every index under standard
Lean axioms) of *Solving two-parameter eigenvalue problems using an alternating method*
(`arXiv:2008.03385v2`).

## Main declarations

* `HasTwoParamIndex`, `hasTwoParamIndex_def`, `hasTwoParamIndex_iff`,
  `hasTwoParamIndex_iff_of_isHermitian`, `IsRightDefinite.hasTwoParamIndex_iff`,
  `HasTwoParamIndex.isTwoParamEigenvalue`,
  `isTwoParamEigenvalue_exists_hasTwoParamIndex`: index `(i, j)` of a real two-parameter
  eigenvalue `(lam, mu)` and bidirectional link with `IsTwoParamEigenvalue`.
* `eigenvaluesInc_lt_zero_iff_lt_negInertia`,
  `zero_lt_eigenvaluesInc_iff_lt_neg_negInertia`,
  `eigenvaluesInc_eq_zero_iff_negInertia`,
  `eigenvaluesInc_transpose_mul_mul_eq_zero_iff`,
  `eigenvalues₀_transpose_mul_mul_eq_zero_iff`,
  `eigenvaluesInc_smul_pos_eq_zero_iff`,
  `eigenvalues₀_add_smul_one`,
  `eigenvalues₀_sub_smul_one`,
  `eigenvaluesInc_add_smul_one`,
  `eigenvaluesInc_sub_smul_one`: inertia characterizations of `0` as the
  `i`-th eigenvalue, Sylvester congruence invariance, positive scaling, and diagonal scalar shifts.
* `pencilNormalized_one`, `eigenvalues₀_eq_iff_pencilNormalized_eigenvalues₀_eq`,
  `eigenvaluesInc_eq_iff_pencilNormalized_eigenvaluesInc_eq`,
  `pencilNormalized_eigenvaluesInc_eq_iff_sub_smul_eigenvaluesInc_eq_zero`,
  `eigenvaluesInc_eq_iff_pencilNormalized_eigenvaluesInc_eq_of_posDef`,
  `eigenvaluesInc_sub_smul_add_smul_one_eq_iff_pencilNormalized_eigenvaluesInc_eq`,
  `mulVec_eq_smul_mulVec_iff_pencilNormalized`,
  `isPencilEigenpair_iff_pencilNormalized`,
  `isPencilEigenpair_add_smul_one_add_iff_pencilNormalized`: Sylvester generalized-eigenvalue
  lemma in both descending (`eigenvalues₀`) and ascending (`eigenvaluesInc`) forms, general
  positive-definite metric forms, and eigenvector congruence bridges.
* `existsUnique_hasTwoParamIndex`: existence and uniqueness (under standard Lean axioms) of a
  real two-parameter eigenvalue of every index `(i, j)` under `IsRightDefinite`.
* `exists_isRightDefinite_hasTwoParamIndex_fin_two`,
  `exists_evlemma_non_diagonal_fin_two`: concrete non-diagonal `Fin 2` witnesses.

## Source correspondence

Corresponds to `arXiv:2008.03385v2` (`main.tex`):
* Definition 5 (`main.tex:315-319`): `HasTwoParamIndex`, `hasTwoParamIndex_def`,
  `hasTwoParamIndex_iff`, `hasTwoParamIndex_iff_of_isHermitian`,
  `IsRightDefinite.hasTwoParamIndex_iff`, `HasTwoParamIndex.isTwoParamEigenvalue`,
  `isTwoParamEigenvalue_exists_hasTwoParamIndex`.
* Theorem 6 (`main.tex:321-323`): `existsUnique_hasTwoParamIndex`.
* Lemma 7 (`main.tex:328-348`) and applications (`main.tex:405-424`):
  `eigenvaluesInc_eq_zero_iff_negInertia`,
  `eigenvaluesInc_transpose_mul_mul_eq_zero_iff`,
  `eigenvalues₀_transpose_mul_mul_eq_zero_iff`,
  `eigenvaluesInc_smul_pos_eq_zero_iff`,
  `eigenvalues₀_eq_iff_pencilNormalized_eigenvalues₀_eq`,
  `eigenvaluesInc_eq_iff_pencilNormalized_eigenvaluesInc_eq`,
  `eigenvaluesInc_eq_iff_pencilNormalized_eigenvaluesInc_eq_of_posDef`,
  `eigenvaluesInc_sub_smul_add_smul_one_eq_iff_pencilNormalized_eigenvaluesInc_eq`,
  `mulVec_eq_smul_mulVec_iff_pencilNormalized`,
  `isPencilEigenpair_iff_pencilNormalized`,
  `isPencilEigenpair_add_smul_one_add_iff_pencilNormalized`.
-/

@[expose] public section

namespace Papers.arxiv_2008_03385

open Matrix

open scoped Finset Kronecker Matrix.Norms.L2Operator MatrixOrder

/-! ### 1. Index of a two-parameter eigenvalue -/

section TwoParamIndex

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- `(lam, mu)` has index `(i, j)` for the two-parameter eigenvalue problem
`(A₁, B₁, C₁)` and `(A₂, B₂, C₂)` if `A₁ + lam • B₁ + mu • C₁` and `A₂ + lam • B₂ + mu • C₂`
are symmetric and have `0` as their `i`-th smallest and `j`-th smallest eigenvalues, respectively.
-/
def HasTwoParamIndex (A₁ B₁ C₁ : Matrix n n ℝ) (A₂ B₂ C₂ : Matrix m m ℝ)
    (i : Fin (Fintype.card n)) (j : Fin (Fintype.card m)) (lam mu : ℝ) : Prop :=
  ∃ (h₁ : (A₁ + lam • B₁ + mu • C₁).IsHermitian)
    (h₂ : (A₂ + lam • B₂ + mu • C₂).IsHermitian),
    h₁.eigenvaluesInc i = 0 ∧ h₂.eigenvaluesInc j = 0

/-- Unfolded definition of `HasTwoParamIndex`. -/
theorem hasTwoParamIndex_def (A₁ B₁ C₁ : Matrix n n ℝ) (A₂ B₂ C₂ : Matrix m m ℝ)
    (i : Fin (Fintype.card n)) (j : Fin (Fintype.card m)) (lam mu : ℝ) :
    HasTwoParamIndex A₁ B₁ C₁ A₂ B₂ C₂ i j lam mu =
      (∃ (h₁ : (A₁ + lam • B₁ + mu • C₁).IsHermitian)
        (h₂ : (A₂ + lam • B₂ + mu • C₂).IsHermitian),
        h₁.eigenvaluesInc i = 0 ∧ h₂.eigenvaluesInc j = 0) := by rfl

/-- Characterization of `HasTwoParamIndex`. -/
@[simp, grind =]
theorem hasTwoParamIndex_iff {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    {i : Fin (Fintype.card n)} {j : Fin (Fintype.card m)} {lam mu : ℝ} :
    HasTwoParamIndex A₁ B₁ C₁ A₂ B₂ C₂ i j lam mu ↔
      ∃ (h₁ : (A₁ + lam • B₁ + mu • C₁).IsHermitian)
        (h₂ : (A₂ + lam • B₂ + mu • C₂).IsHermitian),
        h₁.eigenvaluesInc i = 0 ∧ h₂.eigenvaluesInc j = 0 := by rfl

/-- Explicit-witness characterization of `HasTwoParamIndex` given Hermiticity proofs of the
two parameter-evaluated pencils. -/
theorem hasTwoParamIndex_iff_of_isHermitian
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    {i : Fin (Fintype.card n)} {j : Fin (Fintype.card m)} {lam mu : ℝ}
    (h₁ : (A₁ + lam • B₁ + mu • C₁).IsHermitian)
    (h₂ : (A₂ + lam • B₂ + mu • C₂).IsHermitian) :
    HasTwoParamIndex A₁ B₁ C₁ A₂ B₂ C₂ i j lam mu ↔
      h₁.eigenvaluesInc i = 0 ∧ h₂.eigenvaluesInc j = 0 :=
  ⟨fun ⟨h₁', h₂', hi, hj⟩ ↦
    ⟨by simpa only [IsHermitian.eigenvaluesInc_congr rfl h₁ h₁'] using hi,
      by simpa only [IsHermitian.eigenvaluesInc_congr rfl h₂ h₂'] using hj⟩,
   fun ⟨hi, hj⟩ ↦ ⟨h₁, h₂, hi, hj⟩⟩

section

variable {n m : Type*}

/-- Left pencil Hermiticity for arbitrary real parameters `(lam, mu)` under right-definiteness. -/
theorem IsRightDefinite.isHermitian_add_smul_left
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂) (lam mu : ℝ) :
    (A₁ + lam • B₁ + mu • C₁).IsHermitian :=
  (hRD.isHermitian_A₁.add (hRD.isHermitian_B₁.smul (IsSelfAdjoint.all lam))).add
    (hRD.isHermitian_C₁.smul (IsSelfAdjoint.all mu))

/-- Right pencil Hermiticity for arbitrary real parameters `(lam, mu)` under right-definiteness. -/
theorem IsRightDefinite.isHermitian_add_smul_right
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂) (lam mu : ℝ) :
    (A₂ + lam • B₂ + mu • C₂).IsHermitian :=
  (hRD.isHermitian_A₂.add (hRD.isHermitian_B₂.smul (IsSelfAdjoint.all lam))).add
    (hRD.isHermitian_C₂.smul (IsSelfAdjoint.all mu))

end

/-- Simplification of `HasTwoParamIndex` under `IsRightDefinite`. -/
theorem IsRightDefinite.hasTwoParamIndex_iff
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂)
    {i : Fin (Fintype.card n)} {j : Fin (Fintype.card m)} {lam mu : ℝ} :
    HasTwoParamIndex A₁ B₁ C₁ A₂ B₂ C₂ i j lam mu ↔
      (hRD.isHermitian_add_smul_left lam mu).eigenvaluesInc i = 0 ∧
        (hRD.isHermitian_add_smul_right lam mu).eigenvaluesInc j = 0 :=
  hasTwoParamIndex_iff_of_isHermitian _ _

private lemma exists_ne_zero_mulVec_eq_zero_of_eigenvaluesInc_eq_zero
    {p : Type*} [Fintype p] [DecidableEq p] {M : Matrix p p ℝ} (hM : M.IsHermitian)
    {k : Fin (Fintype.card p)} (hk : hM.eigenvaluesInc k = 0) :
    ∃ u : p → ℝ, u ≠ 0 ∧ M *ᵥ u = 0 := by
  let e : Fin (Fintype.card p) ≃ p := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card p))
  let r : p := e k.rev
  have hr : hM.eigenvalues r = 0 := by
    change hM.eigenvalues (e k.rev) = 0
    rw [hM.eigenvalues_apply_equivOfCardEq, ← IsHermitian.eigenvaluesInc_def, hk]
  let u : p → ℝ := ⇑(hM.eigenvectorBasis r)
  have hu0 : u ≠ 0 := fun h0 ↦
    hM.eigenvectorBasis.orthonormal.ne_zero r (WithLp.ofLp_injective 2 (by simpa [u] using h0))
  have hMu : M *ᵥ u = 0 := by
    simpa [u, hr] using hM.mulVec_eigenvectorBasis r
  exact ⟨u, hu0, hMu⟩

/-- Every pair `(lam, mu)` admitting an index `(i, j)` under `HasTwoParamIndex` is a real
two-parameter eigenvalue. -/
theorem HasTwoParamIndex.isTwoParamEigenvalue
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    {i : Fin (Fintype.card n)} {j : Fin (Fintype.card m)} {lam mu : ℝ}
    (h : HasTwoParamIndex A₁ B₁ C₁ A₂ B₂ C₂ i j lam mu) :
    IsTwoParamEigenvalue A₁ B₁ C₁ A₂ B₂ C₂ lam mu := by
  obtain ⟨h₁, h₂, hi, hj⟩ := h
  obtain ⟨u, hu0, h1u⟩ := exists_ne_zero_mulVec_eq_zero_of_eigenvaluesInc_eq_zero h₁ hi
  obtain ⟨v, hv0, h2v⟩ := exists_ne_zero_mulVec_eq_zero_of_eigenvaluesInc_eq_zero h₂ hj
  exact isTwoParamEigenvalue_iff.mpr
    ⟨u, v, isTwoParamEigenpair_real_iff.mpr ⟨hu0, hv0, h1u, h2v⟩⟩

private lemma exists_eigenvaluesInc_eq_zero_of_mulVec_eq_zero
    {p : Type*} [Fintype p] [DecidableEq p] {M : Matrix p p ℝ} (hM : M.IsHermitian)
    {u : p → ℝ} (hu : u ≠ 0) (hMu : M *ᵥ u = 0) :
    ∃ k : Fin (Fintype.card p), hM.eigenvaluesInc k = 0 := by
  have hdet : M.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hu, hMu⟩
  rw [hM.det_eq_prod_eigenvalues, Finset.prod_eq_zero_iff] at hdet
  obtain ⟨r, -, hr⟩ := hdet
  have hr' : hM.eigenvalues r = 0 := hr
  let e : Fin (Fintype.card p) ≃ p := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card p))
  refine ⟨(e.symm r).rev, ?_⟩
  rw [IsHermitian.eigenvaluesInc_def, Fin.rev_rev, ← hM.eigenvalues_apply_equivOfCardEq,
    Equiv.apply_symm_apply, hr']

/-- When all six matrices are symmetric, every real two-parameter eigenvalue `(lam, mu)` has at
least one index `(i, j)` satisfying `HasTwoParamIndex`. -/
theorem isTwoParamEigenvalue_exists_hasTwoParamIndex
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hA₁ : A₁.IsHermitian) (hB₁ : B₁.IsHermitian) (hC₁ : C₁.IsHermitian)
    (hA₂ : A₂.IsHermitian) (hB₂ : B₂.IsHermitian) (hC₂ : C₂.IsHermitian)
    {lam mu : ℝ} (h : IsTwoParamEigenvalue A₁ B₁ C₁ A₂ B₂ C₂ lam mu) :
    ∃ (i : Fin (Fintype.card n)) (j : Fin (Fintype.card m)),
      HasTwoParamIndex A₁ B₁ C₁ A₂ B₂ C₂ i j lam mu := by
  obtain ⟨u, v, huv⟩ := isTwoParamEigenvalue_iff.mp h
  obtain ⟨hu0, hv0, h1u, h2v⟩ := isTwoParamEigenpair_real_iff.mp huv
  have h₁ : (A₁ + lam • B₁ + mu • C₁).IsHermitian :=
    (hA₁.add (hB₁.smul (IsSelfAdjoint.all lam))).add (hC₁.smul (IsSelfAdjoint.all mu))
  have h₂ : (A₂ + lam • B₂ + mu • C₂).IsHermitian :=
    (hA₂.add (hB₂.smul (IsSelfAdjoint.all lam))).add (hC₂.smul (IsSelfAdjoint.all mu))
  obtain ⟨i, hi⟩ := exists_eigenvaluesInc_eq_zero_of_mulVec_eq_zero h₁ hu0 h1u
  obtain ⟨j, hj⟩ := exists_eigenvaluesInc_eq_zero_of_mulVec_eq_zero h₂ hv0 h2v
  exact ⟨i, j, h₁, h₂, hi, hj⟩

end TwoParamIndex

/-! ### 2. Sylvester inertia characterization and generalized-eigenvalue lemma -/

section InertiaAndEvLemma

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma lt_zero_iff_lt_card_filter_of_monotone {N : ℕ} {f : Fin N → ℝ}
    (hf : Monotone f) (i : Fin N) :
    f i < 0 ↔ i.1 < #{k : Fin N | f k < 0} := by
  constructor
  · intro hi
    have hsub : Finset.Iic i ⊆ Finset.univ.filter (fun k ↦ f k < 0) := fun k hk ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, (hf (Finset.mem_Iic.mp hk)).trans_lt hi⟩
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hcard
    omega
  · intro hlt
    by_contra hge
    have hnot : ¬ (Finset.univ.filter (fun k ↦ f k < 0) ⊆ Finset.Iio i) := by
      intro hsub
      have hcard := Finset.card_le_card hsub
      rw [Fin.card_Iio] at hcard
      omega
    obtain ⟨k, hk_mem, hk_not⟩ := Finset.not_subset.mp hnot
    have hk_lt : f k < 0 := (Finset.mem_filter.mp hk_mem).2
    have hik : i ≤ k := not_lt.mp (by simpa [Finset.mem_Iio] using hk_not)
    exact hge ((hf hik).trans_lt hk_lt)

/-- Strict negativity of the `i`-th ascending eigenvalue `hH.eigenvaluesInc i < 0` holds iff
`i < hH.negInertia`. -/
theorem eigenvaluesInc_lt_zero_iff_lt_negInertia
    {H : Matrix n n ℝ} (hH : H.IsHermitian) (i : Fin (Fintype.card n)) :
    hH.eigenvaluesInc i < 0 ↔ i.1 < hH.negInertia := by
  rw [hH.negInertia_eq_card_eigenvaluesInc]
  exact lt_zero_iff_lt_card_filter_of_monotone hH.eigenvaluesInc_mono i

/-- Strict positivity of the `i`-th ascending eigenvalue `0 < hH.eigenvaluesInc i` holds iff
`Fintype.card n - 1 - i < hH.neg.negInertia`. -/
theorem zero_lt_eigenvaluesInc_iff_lt_neg_negInertia
    {H : Matrix n n ℝ} (hH : H.IsHermitian) (i : Fin (Fintype.card n)) :
    0 < hH.eigenvaluesInc i ↔ Fintype.card n - 1 - i.1 < hH.neg.negInertia := by
  have hneg := eigenvaluesInc_lt_zero_iff_lt_negInertia hH.neg i.rev
  rw [hH.eigenvaluesInc_neg, Fin.rev_rev, neg_lt_zero, Fin.val_rev] at hneg
  simpa only [Nat.sub_sub, add_comm 1 i.1] using hneg

/-- Vanishing of the `i`-th ascending eigenvalue `hH.eigenvaluesInc i = 0` holds iff
`hH.negInertia ≤ i` and `hH.neg.negInertia ≤ Fintype.card n - 1 - i`. -/
theorem eigenvaluesInc_eq_zero_iff_negInertia
    {H : Matrix n n ℝ} (hH : H.IsHermitian) (i : Fin (Fintype.card n)) :
    hH.eigenvaluesInc i = 0 ↔
      hH.negInertia ≤ i.1 ∧ hH.neg.negInertia ≤ Fintype.card n - 1 - i.1 := by
  have hlt := eigenvaluesInc_lt_zero_iff_lt_negInertia hH i
  have hgt := zero_lt_eigenvaluesInc_iff_lt_neg_negInertia hH i
  constructor
  · intro h0
    rw [h0] at hlt hgt
    exact ⟨not_lt.mp (fun h ↦ lt_irrefl (0 : ℝ) (hlt.mpr h)),
      not_lt.mp (fun h ↦ lt_irrefl (0 : ℝ) (hgt.mpr h))⟩
  · rintro ⟨h1, h2⟩
    refine le_antisymm ?_ ?_
    · exact not_lt.mp fun h ↦ absurd (hgt.mp h) (not_lt.mpr h2)
    · exact not_lt.mp fun h ↦ absurd (hlt.mp h) (not_lt.mpr h1)

/-- Sylvester congruence invariance of `0` as the `i`-th ascending eigenvalue: for invertible `C`,
`(Cᵀ * H * C).eigenvaluesInc i = 0 ↔ H.eigenvaluesInc i = 0`. -/
theorem eigenvaluesInc_transpose_mul_mul_eq_zero_iff
    {H C : Matrix n n ℝ} (hH : H.IsHermitian) (hC : IsUnit C.det)
    (i : Fin (Fintype.card n)) :
    (isHermitian_transpose_mul_mul C hH).eigenvaluesInc i = 0 ↔ hH.eigenvaluesInc i = 0 := by
  rw [eigenvaluesInc_eq_zero_iff_negInertia (isHermitian_transpose_mul_mul C hH) i,
    eigenvaluesInc_eq_zero_iff_negInertia hH i,
    hH.negInertia_transpose_mul_mul hC]
  have hneg_eq : -(Cᵀ * H * C) = Cᵀ * (-H) * C := by
    simp only [Matrix.mul_neg, Matrix.neg_mul]
  have hneg_in : (isHermitian_transpose_mul_mul C hH).neg.negInertia = hH.neg.negInertia := by
    rw [IsHermitian.negInertia_congr_eq hneg_eq (isHermitian_transpose_mul_mul C hH).neg
      (isHermitian_transpose_mul_mul C hH.neg)]
    exact hH.neg.negInertia_transpose_mul_mul hC
  rw [hneg_in]

/-- Sylvester congruence invariance of `0` as the `i`-th descending eigenvalue: for invertible `C`,
`(Cᵀ * H * C).eigenvalues₀ i = 0 ↔ H.eigenvalues₀ i = 0`. -/
theorem eigenvalues₀_transpose_mul_mul_eq_zero_iff
    {H C : Matrix n n ℝ} (hH : H.IsHermitian) (hC : IsUnit C.det)
    (i : Fin (Fintype.card n)) :
    (isHermitian_transpose_mul_mul C hH).eigenvalues₀ i = 0 ↔ hH.eigenvalues₀ i = 0 := by
  rw [← (isHermitian_transpose_mul_mul C hH).eigenvaluesInc_rev_eq_eigenvalues₀,
    ← hH.eigenvaluesInc_rev_eq_eigenvalues₀]
  exact eigenvaluesInc_transpose_mul_mul_eq_zero_iff hH hC i.rev

/-- Positive scalar multiplication preserves whether `0` is the `i`-th ascending eigenvalue. -/
theorem eigenvaluesInc_smul_pos_eq_zero_iff
    {H : Matrix n n ℝ} (hH : H.IsHermitian) {c : ℝ} (hc : 0 < c)
    (i : Fin (Fintype.card n)) :
    (hH.smul (IsSelfAdjoint.all c)).eigenvaluesInc i = 0 ↔ hH.eigenvaluesInc i = 0 := by
  let p : Polynomial ℝ := Polynomial.C c * Polynomial.X
  have hp : Polynomial.aeval H p = c • H := by
    simp [p, Algebra.algebraMap_eq_smul_one]
  have hp_neg : Polynomial.aeval (-H) p = -(c • H) := by
    simp [p, Algebra.algebraMap_eq_smul_one]
  have hneg_in : (hH.smul (IsSelfAdjoint.all c)).negInertia = hH.negInertia := by
    rw [IsHermitian.negInertia_congr_eq hp.symm (hH.smul (IsSelfAdjoint.all c)) (hH.aeval p),
      (hH.aeval p).negInertia_def, hH.card_eigenvalues_aeval p (fun x ↦ x < 0), hH.negInertia_def]
    refine congrArg Finset.card (Finset.filter_congr fun k _ ↦ ?_)
    simp only [p, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_neg_iff]
    exact ⟨fun h ↦ h.elim (fun ⟨_, hk⟩ ↦ hk) (fun ⟨hc', _⟩ ↦ absurd hc' hc.not_gt),
      fun hk ↦ Or.inl ⟨hc, hk⟩⟩
  have hpos_in : (hH.smul (IsSelfAdjoint.all c)).neg.negInertia = hH.neg.negInertia := by
    rw [IsHermitian.negInertia_congr_eq hp_neg.symm (hH.smul (IsSelfAdjoint.all c)).neg
        (hH.neg.aeval p),
      (hH.neg.aeval p).negInertia_def, hH.neg.card_eigenvalues_aeval p (fun x ↦ x < 0),
      hH.neg.negInertia_def]
    refine congrArg Finset.card (Finset.filter_congr fun k _ ↦ ?_)
    simp only [p, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_neg_iff]
    exact ⟨fun h ↦ h.elim (fun ⟨_, hk⟩ ↦ hk) (fun ⟨hc', _⟩ ↦ absurd hc' hc.not_gt),
      fun hk ↦ Or.inl ⟨hc, hk⟩⟩
  rw [eigenvaluesInc_eq_zero_iff_negInertia (hH.smul (IsSelfAdjoint.all c)) i,
    eigenvaluesInc_eq_zero_iff_negInertia hH i, hneg_in, hpos_in]

private lemma eigenvalues₀_smul_one (s : ℝ) (k : Fin (Fintype.card n)) :
    (isHermitian_one.smul (IsSelfAdjoint.all s) :
      (s • (1 : Matrix n n ℝ)).IsHermitian).eigenvalues₀ k = s := by
  let hI : (s • (1 : Matrix n n ℝ)).IsHermitian := isHermitian_one.smul (IsSelfAdjoint.all s)
  change hI.eigenvalues₀ k = s
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let j : n := e k
  have hj : hI.eigenvalues j = s := by
    let v : n → ℝ := ⇑(hI.eigenvectorBasis j)
    have hv0 : v ≠ 0 := fun h0 ↦
      hI.eigenvectorBasis.orthonormal.ne_zero j (WithLp.ofLp_injective 2 (by simpa [v] using h0))
    have hmul : (s • (1 : Matrix n n ℝ)) *ᵥ v = s • v := by
      rw [smul_mulVec, one_mulVec]
    have heig := hI.mulVec_eigenvectorBasis j
    change (s • (1 : Matrix n n ℝ)) *ᵥ v = (hI.eigenvalues j) • v at heig
    rw [hmul] at heig
    exact (smul_left_injective ℝ hv0 heig).symm
  rw [← hI.eigenvalues_apply_equivOfCardEq k]
  exact hj

/-- Shifting a real symmetric matrix `H` by `s • 1` adds `s` to every descending eigenvalue. -/
theorem eigenvalues₀_add_smul_one
    {H : Matrix n n ℝ} (hH : H.IsHermitian) (s : ℝ) (i : Fin (Fintype.card n)) :
    (hH.add (isHermitian_one.smul (IsSelfAdjoint.all s))).eigenvalues₀ i =
      hH.eigenvalues₀ i + s := by
  have hcard : 0 < Fintype.card n := Nat.zero_lt_of_lt i.isLt
  let hI : (s • (1 : Matrix n n ℝ)).IsHermitian := isHermitian_one.smul (IsSelfAdjoint.all s)
  have hle : (hH.add hI).eigenvalues₀ i ≤ hH.eigenvalues₀ i + s := by
    have h := hH.eigenvalues₀_add_le hI (i := i) (j := ⟨0, hcard⟩) (k := i) (by simp)
    simpa [eigenvalues₀_smul_one] using h
  have hge : hH.eigenvalues₀ i + s ≤ (hH.add hI).eigenvalues₀ i := by
    have h := hH.le_eigenvalues₀_add hI
      (i := i) (j := ⟨Fintype.card n - 1, Nat.sub_lt hcard Nat.one_pos⟩) (k := i) (by dsimp; omega)
    simpa [eigenvalues₀_smul_one] using h
  exact le_antisymm hle hge

private lemma eigenvalues₀_congr
    {A B : Matrix n n ℝ} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by
  subst h; rfl

/-- Subtracting `s • 1` from a real symmetric matrix `H` subtracts `s` from every descending
eigenvalue. -/
theorem eigenvalues₀_sub_smul_one
    {H : Matrix n n ℝ} (hH : H.IsHermitian) (s : ℝ) (i : Fin (Fintype.card n)) :
    (hH.sub (isHermitian_one.smul (IsSelfAdjoint.all s))).eigenvalues₀ i =
      hH.eigenvalues₀ i - s := by
  have heq : H - s • (1 : Matrix n n ℝ) = H + (-s) • (1 : Matrix n n ℝ) := by
    rw [sub_eq_add_neg, neg_smul]
  rw [eigenvalues₀_congr heq (hH.sub (isHermitian_one.smul (IsSelfAdjoint.all s)))
    (hH.add (isHermitian_one.smul (IsSelfAdjoint.all (-s)))),
    eigenvalues₀_add_smul_one hH (-s) i, sub_eq_add_neg]

/-- Shifting a real symmetric matrix `H` by `s • 1` adds `s` to every ascending eigenvalue. -/
theorem eigenvaluesInc_add_smul_one
    {H : Matrix n n ℝ} (hH : H.IsHermitian) (s : ℝ) (i : Fin (Fintype.card n)) :
    (hH.add (isHermitian_one.smul (IsSelfAdjoint.all s))).eigenvaluesInc i =
      hH.eigenvaluesInc i + s := by
  rw [IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvaluesInc_def,
    eigenvalues₀_add_smul_one hH s i.rev]

/-- Subtracting `s • 1` from a real symmetric matrix `H` subtracts `s` from every ascending
eigenvalue. -/
theorem eigenvaluesInc_sub_smul_one
    {H : Matrix n n ℝ} (hH : H.IsHermitian) (s : ℝ) (i : Fin (Fintype.card n)) :
    (hH.sub (isHermitian_one.smul (IsSelfAdjoint.all s))).eigenvaluesInc i =
      hH.eigenvaluesInc i - s := by
  rw [IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvaluesInc_def,
    eigenvalues₀_sub_smul_one hH s i.rev]

/-- Evaluating `pencilNormalized M D 1` simplifies to `(CFC.sqrt D)⁻¹ * M * (CFC.sqrt D)⁻¹`. -/
theorem pencilNormalized_one (M D : Matrix n n ℝ) :
    pencilNormalized M D (1 : Matrix n n ℝ) = (CFC.sqrt D)⁻¹ * M * (CFC.sqrt D)⁻¹ := by
  simp only [pencilNormalized_def, transpose_one, Matrix.one_mul, Matrix.mul_one]

private lemma inv_cfcSqrt_isUnit_and_symm {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    IsUnit ((CFC.sqrt Q)⁻¹).det ∧ ((CFC.sqrt Q)⁻¹)ᵀ = (CFC.sqrt Q)⁻¹ ∧
      ((CFC.sqrt Q)⁻¹)ᵀ * Q * (CFC.sqrt Q)⁻¹ = 1 := by
  have hS_det : IsUnit (CFC.sqrt Q).det := hQ.posDef_cfcSqrt.2
  have hU_det : IsUnit ((CFC.sqrt Q)⁻¹).det := isUnit_nonsing_inv_det _ hS_det
  have hS_herm : (CFC.sqrt Q).IsHermitian :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Q)).isHermitian
  have hU_symm : ((CFC.sqrt Q)⁻¹)ᵀ = (CFC.sqrt Q)⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hS_herm.inv.eq
  have hS_sq : CFC.sqrt Q * CFC.sqrt Q = Q := CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg
  have hUQU : ((CFC.sqrt Q)⁻¹)ᵀ * Q * (CFC.sqrt Q)⁻¹ = 1 := by
    rw [hU_symm]
    calc (CFC.sqrt Q)⁻¹ * Q * (CFC.sqrt Q)⁻¹
        = (CFC.sqrt Q)⁻¹ * (CFC.sqrt Q * CFC.sqrt Q) * (CFC.sqrt Q)⁻¹ := by
          conv_lhs => lhs; rhs; rw [← hS_sq]
      _ = ((CFC.sqrt Q)⁻¹ * CFC.sqrt Q) * (CFC.sqrt Q * (CFC.sqrt Q)⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [nonsing_inv_mul _ hS_det, mul_nonsing_inv _ hS_det, Matrix.mul_one]
  exact ⟨hU_det, hU_symm, hUQU⟩

private lemma transpose_inv_sqrt_mul_sub_eq
    {P Q : Matrix n n ℝ} (hQ : Q.PosDef) (lam₀ : ℝ) :
    ((CFC.sqrt Q)⁻¹)ᵀ * (P - lam₀ • Q) * (CFC.sqrt Q)⁻¹ =
      pencilNormalized P Q (1 : Matrix n n ℝ) - lam₀ • 1 := by
  obtain ⟨_, hU_symm, hUQU⟩ := inv_cfcSqrt_isUnit_and_symm hQ
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hUQU, pencilNormalized_one]
  nth_rewrite 1 [hU_symm]
  rfl

/-- For a symmetric pencil `(P, Q)` with `Q.PosDef`, `lam₀` is the `i`-th ascending eigenvalue of
`pencilNormalized P Q 1` iff `0` is the `i`-th ascending eigenvalue of `P - lam₀ • Q`. -/
theorem pencilNormalized_eigenvaluesInc_eq_iff_sub_smul_eigenvaluesInc_eq_zero
    {P Q : Matrix n n ℝ} (hP : P.IsHermitian) (hQ : Q.PosDef)
    (lam₀ : ℝ) (i : Fin (Fintype.card n)) :
    (isHermitian_pencilNormalized hP Q (1 : Matrix n n ℝ)).eigenvaluesInc i = lam₀ ↔
      (hP.sub (hQ.isHermitian.smul (IsSelfAdjoint.all lam₀))).eigenvaluesInc i = 0 := by
  obtain ⟨hU_det, _, _⟩ := inv_cfcSqrt_isUnit_and_symm hQ
  have hsub : (isHermitian_pencilNormalized hP Q (1 : Matrix n n ℝ)).eigenvaluesInc i = lam₀ ↔
      ((isHermitian_pencilNormalized hP Q (1 : Matrix n n ℝ)).sub
        (isHermitian_one.smul (IsSelfAdjoint.all lam₀))).eigenvaluesInc i = 0 := by
    rw [eigenvaluesInc_sub_smul_one (isHermitian_pencilNormalized hP Q (1 : Matrix n n ℝ))
      lam₀ i, sub_eq_zero]
  rw [hsub, ← eigenvaluesInc_transpose_mul_mul_eq_zero_iff
    (hP.sub (hQ.isHermitian.smul (IsSelfAdjoint.all lam₀))) hU_det i]
  exact (congrArg (fun f ↦ f i = 0) (IsHermitian.eigenvaluesInc_congr
    (transpose_inv_sqrt_mul_sub_eq hQ lam₀).symm
    ((isHermitian_pencilNormalized hP Q (1 : Matrix n n ℝ)).sub
      (isHermitian_one.smul (IsSelfAdjoint.all lam₀)))
    (isHermitian_transpose_mul_mul (CFC.sqrt Q)⁻¹
      (hP.sub (hQ.isHermitian.smul (IsSelfAdjoint.all lam₀)))))).to_iff

/-- For a symmetric pencil `(P, Q)` with `Q.PosDef`, `lam₀` is the `i`-th descending eigenvalue of
`pencilNormalized P Q 1` iff `0` is the `i`-th descending eigenvalue of `P - lam₀ • Q`. -/
theorem pencilNormalized_eigenvalues₀_eq_iff_sub_smul_eigenvalues₀_eq_zero
    {P Q : Matrix n n ℝ} (hP : P.IsHermitian) (hQ : Q.PosDef)
    (lam₀ : ℝ) (i : Fin (Fintype.card n)) :
    (isHermitian_pencilNormalized hP Q (1 : Matrix n n ℝ)).eigenvalues₀ i = lam₀ ↔
      (hP.sub (hQ.isHermitian.smul (IsSelfAdjoint.all lam₀))).eigenvalues₀ i = 0 := by
  rw [← (isHermitian_pencilNormalized hP Q (1 : Matrix n n ℝ)).eigenvaluesInc_rev_eq_eigenvalues₀,
    ← (hP.sub (hQ.isHermitian.smul (IsSelfAdjoint.all lam₀))).eigenvaluesInc_rev_eq_eigenvalues₀]
  exact pencilNormalized_eigenvaluesInc_eq_iff_sub_smul_eigenvaluesInc_eq_zero hP hQ lam₀ i.rev

/-- **Generalized-eigenvalue Sylvester inertia lemma (descending `eigenvalues₀` form)**:
for symmetric `A, B` with `(1 + B).PosDef`, `lam₀` is the `i`-th largest eigenvalue of `A` iff
it is the `i`-th largest eigenvalue of
`(CFC.sqrt (1 + B))⁻¹ * (A + lam₀ • B) * (CFC.sqrt (1 + B))⁻¹`
(`pencilNormalized (A + lam₀ • B) (1 + B) 1`). -/
theorem eigenvalues₀_eq_iff_pencilNormalized_eigenvalues₀_eq
    {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hIB : (1 + B).PosDef) (lam₀ : ℝ) (i : Fin (Fintype.card n)) :
    hA.eigenvalues₀ i = lam₀ ↔
      (isHermitian_pencilNormalized (hA.add (hB.smul (IsSelfAdjoint.all lam₀)))
        (1 + B) (1 : Matrix n n ℝ)).eigenvalues₀ i = lam₀ := by
  have heq : (A + lam₀ • B) - lam₀ • (1 + B) = A - lam₀ • 1 := by
    rw [smul_add]; abel
  rw [pencilNormalized_eigenvalues₀_eq_iff_sub_smul_eigenvalues₀_eq_zero
    (hA.add (hB.smul (IsSelfAdjoint.all lam₀))) hIB lam₀ i]
  have hcongr := congrArg (fun f ↦ f i = 0) (eigenvalues₀_congr heq
    ((hA.add (hB.smul (IsSelfAdjoint.all lam₀))).sub
      (hIB.isHermitian.smul (IsSelfAdjoint.all lam₀)))
    (hA.sub (isHermitian_one.smul (IsSelfAdjoint.all lam₀))))
  rw [hcongr, eigenvalues₀_sub_smul_one hA lam₀ i, sub_eq_zero]

/-- **Generalized-eigenvalue Sylvester inertia lemma (ascending `eigenvaluesInc` form)**:
for symmetric `A, B` with `(1 + B).PosDef`, `lam₀` is the `i`-th smallest eigenvalue of `A` iff
it is the `i`-th smallest eigenvalue of
`(CFC.sqrt (1 + B))⁻¹ * (A + lam₀ • B) * (CFC.sqrt (1 + B))⁻¹`
(`pencilNormalized (A + lam₀ • B) (1 + B) 1`). -/
theorem eigenvaluesInc_eq_iff_pencilNormalized_eigenvaluesInc_eq
    {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hIB : (1 + B).PosDef) (lam₀ : ℝ) (i : Fin (Fintype.card n)) :
    hA.eigenvaluesInc i = lam₀ ↔
      (isHermitian_pencilNormalized (hA.add (hB.smul (IsSelfAdjoint.all lam₀)))
        (1 + B) (1 : Matrix n n ℝ)).eigenvaluesInc i = lam₀ := by
  rw [IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvaluesInc_def]
  exact eigenvalues₀_eq_iff_pencilNormalized_eigenvalues₀_eq hA hB hIB lam₀ i.rev

/-- **General positive-definite metric form of the Sylvester generalized-eigenvalue lemma**:
for symmetric `P` and `Q.PosDef`, `lam₀` is the `i`-th smallest eigenvalue of `P - lam₀ • (Q - 1)`
iff it is the `i`-th smallest eigenvalue of `pencilNormalized P Q 1`. -/
theorem eigenvaluesInc_eq_iff_pencilNormalized_eigenvaluesInc_eq_of_posDef
    {P Q : Matrix n n ℝ} (hP : P.IsHermitian) (hQ : Q.PosDef)
    (lam₀ : ℝ) (i : Fin (Fintype.card n)) :
    (hP.sub ((hQ.isHermitian.sub isHermitian_one).smul
        (IsSelfAdjoint.all lam₀))).eigenvaluesInc i = lam₀ ↔
      (isHermitian_pencilNormalized hP Q (1 : Matrix n n ℝ)).eigenvaluesInc i = lam₀ := by
  let hA := hP.sub ((hQ.isHermitian.sub isHermitian_one).smul (IsSelfAdjoint.all lam₀))
  have hB : (Q - 1).IsHermitian := hQ.isHermitian.sub isHermitian_one
  have hIB : (1 + (Q - 1)).PosDef := by simpa only [add_sub_cancel] using hQ
  have h := eigenvaluesInc_eq_iff_pencilNormalized_eigenvaluesInc_eq hA hB hIB lam₀ i
  have hP_eq : (P - lam₀ • (Q - 1)) + lam₀ • (Q - 1) = P := sub_add_cancel P (lam₀ • (Q - 1))
  have hQ_eq : (1 : Matrix n n ℝ) + (Q - 1) = Q := add_sub_cancel 1 Q
  have hPN : pencilNormalized ((P - lam₀ • (Q - 1)) + lam₀ • (Q - 1))
      (1 + (Q - 1)) (1 : Matrix n n ℝ) = pencilNormalized P Q (1 : Matrix n n ℝ) := by
    rw [hP_eq, hQ_eq]
  rw [h, IsHermitian.eigenvaluesInc_congr hPN _
    (isHermitian_pencilNormalized hP Q (1 : Matrix n n ℝ))]

/-- **Shifted metric form for fixed-point index verification**: for symmetric `P` and `Q.PosDef`,
`lam₀` is the `i`-th smallest eigenvalue of `P - lam₀ • Q + lam₀ • 1` iff it is the `i`-th
smallest eigenvalue of `pencilNormalized P Q 1`. -/
theorem eigenvaluesInc_sub_smul_add_smul_one_eq_iff_pencilNormalized_eigenvaluesInc_eq
    {P Q : Matrix n n ℝ} (hP : P.IsHermitian) (hQ : Q.PosDef)
    (lam₀ : ℝ) (i : Fin (Fintype.card n)) :
    ((hP.sub (hQ.isHermitian.smul (IsSelfAdjoint.all lam₀))).add
        (isHermitian_one.smul (IsSelfAdjoint.all lam₀))).eigenvaluesInc i = lam₀ ↔
      (isHermitian_pencilNormalized hP Q (1 : Matrix n n ℝ)).eigenvaluesInc i = lam₀ := by
  have heq : P - lam₀ • Q + lam₀ • 1 = P - lam₀ • (Q - 1) := by
    rw [smul_sub]; abel
  rw [IsHermitian.eigenvaluesInc_congr heq _ _]
  exact eigenvaluesInc_eq_iff_pencilNormalized_eigenvaluesInc_eq_of_posDef hP hQ lam₀ i

/-- **Generalized eigenvector equation equivalence**: for `Q.PosDef`, `u` satisfies
`P *ᵥ u = r • (Q *ᵥ u)` iff `CFC.sqrt Q *ᵥ u` is an eigenvector of `pencilNormalized P Q 1`
with eigenvalue `r`. -/
theorem mulVec_eq_smul_mulVec_iff_pencilNormalized
    (P : Matrix n n ℝ) {Q : Matrix n n ℝ} (hQ : Q.PosDef) (r : ℝ) (u : n → ℝ) :
    P *ᵥ u = r • (Q *ᵥ u) ↔
      pencilNormalized P Q (1 : Matrix n n ℝ) *ᵥ (CFC.sqrt Q *ᵥ u) = r • (CFC.sqrt Q *ᵥ u) := by
  have hS_det : IsUnit (CFC.sqrt Q).det := hQ.posDef_cfcSqrt.2
  have hS_sq : CFC.sqrt Q * CFC.sqrt Q = Q := CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg
  have hLHS : pencilNormalized P Q (1 : Matrix n n ℝ) *ᵥ (CFC.sqrt Q *ᵥ u) =
      (CFC.sqrt Q)⁻¹ *ᵥ (P *ᵥ u) := by
    rw [pencilNormalized_one, mulVec_mulVec, Matrix.mul_assoc ((CFC.sqrt Q)⁻¹ * P),
      nonsing_inv_mul _ hS_det, Matrix.mul_one, ← mulVec_mulVec]
  rw [hLHS]
  constructor
  · intro h
    rw [h, mulVec_smul]
    congr 1
    calc (CFC.sqrt Q)⁻¹ *ᵥ (Q *ᵥ u)
        = (CFC.sqrt Q)⁻¹ *ᵥ ((CFC.sqrt Q * CFC.sqrt Q) *ᵥ u) := by rw [hS_sq]
      _ = ((CFC.sqrt Q)⁻¹ * CFC.sqrt Q) *ᵥ (CFC.sqrt Q *ᵥ u) := by
          simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = CFC.sqrt Q *ᵥ u := by rw [nonsing_inv_mul _ hS_det, one_mulVec]
  · intro h
    have h' := congrArg (fun w ↦ CFC.sqrt Q *ᵥ w) h
    rw [mulVec_mulVec, mul_nonsing_inv _ hS_det, one_mulVec, mulVec_smul, mulVec_mulVec, hS_sq]
      at h'
    exact h'

/-- **Generalized eigenpair equivalence**: for `Q.PosDef`, `IsPencilEigenpair P Q r u` holds iff
`IsPencilEigenpair (pencilNormalized P Q 1) 1 r (CFC.sqrt Q *ᵥ u)`. -/
theorem isPencilEigenpair_iff_pencilNormalized
    (P : Matrix n n ℝ) {Q : Matrix n n ℝ} (hQ : Q.PosDef) (r : ℝ) (u : n → ℝ) :
    IsPencilEigenpair P Q r u ↔
      IsPencilEigenpair (pencilNormalized P Q (1 : Matrix n n ℝ)) 1 r (CFC.sqrt Q *ᵥ u) := by
  have hS_inj : Function.Injective (CFC.sqrt Q).mulVec :=
    mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr hQ.posDef_cfcSqrt.2)
  have hne : CFC.sqrt Q *ᵥ u ≠ 0 ↔ u ≠ 0 := by
    refine not_congr ⟨fun h ↦ hS_inj (h.trans (mulVec_zero (CFC.sqrt Q)).symm), fun h ↦ ?_⟩
    rw [h, mulVec_zero]
  rw [isPencilEigenpair_iff, isPencilEigenpair_iff, one_mulVec, hne,
    mulVec_eq_smul_mulVec_iff_pencilNormalized P hQ r u]

/-- Specialization of `isPencilEigenpair_iff_pencilNormalized` to the pencil
`(A + lam₀ • B, 1 + B)` when `(1 + B).PosDef`. -/
theorem isPencilEigenpair_add_smul_one_add_iff_pencilNormalized
    (A B : Matrix n n ℝ) (hIB : (1 + B).PosDef) (lam₀ r : ℝ) (u : n → ℝ) :
    IsPencilEigenpair (A + lam₀ • B) (1 + B) r u ↔
      IsPencilEigenpair (pencilNormalized (A + lam₀ • B) (1 + B) (1 : Matrix n n ℝ)) 1 r
        (CFC.sqrt (1 + B) *ᵥ u) :=
  isPencilEigenpair_iff_pencilNormalized (A + lam₀ • B) hIB r u

end InertiaAndEvLemma

/-! ### 3. Existence and uniqueness of the two-parameter eigenvalue of index `(i, j)` -/

section IndexExistenceUniqueness

private lemma exists_unit_eigenvector_eigenvalues₀_zero {p : Type*} [Fintype p] [DecidableEq p]
    [Nonempty p] {M : Matrix p p ℝ} (hM : M.IsHermitian) :
    ∃ x : p → ℝ, x ≠ 0 ∧ x ⬝ᵥ x = 1 ∧
      M *ᵥ x = hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ • x := by
  let r : p := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card p)) ⟨0, Fintype.card_pos⟩
  let x : p → ℝ := ⇑(hM.eigenvectorBasis r)
  have hx0 : x ≠ 0 := fun h0 ↦
    hM.eigenvectorBasis.orthonormal.ne_zero r (WithLp.ofLp_injective 2 (by simpa [x] using h0))
  have hx1 : x ⬝ᵥ x = 1 := by
    simpa only [x, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
      hM.eigenvectorBasis.inner_eq_one r
  have hMx : M *ᵥ x = hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ • x := by
    simpa only [x, r, hM.eigenvalues_apply_equivOfCardEq] using hM.mulVec_eigenvectorBasis r
  exact ⟨x, hx0, hx1, hMx⟩

private lemma dotProduct_mulVec_le_eigenvalues₀_zero {p : Type*} [Fintype p] [DecidableEq p]
    [Nonempty p] {M : Matrix p p ℝ} (hM : M.IsHermitian) (w : p → ℝ) :
    w ⬝ᵥ M *ᵥ w ≤ hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * (w ⬝ᵥ w) := by
  let x : EuclideanSpace ℝ p := WithLp.toLp 2 w
  have hT := isSymmetric_toEuclideanLin_iff.mpr hM
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  have hparseval : ∑ k : Fin (Fintype.card p), ‖b.repr x k‖ ^ 2 = w ⬝ᵥ w := by
    have hp : ∑ k : Fin (Fintype.card p), ‖b.repr x k‖ ^ 2 = ‖x‖ ^ 2 := by
      simpa only [b.repr_apply_apply] using b.sum_sq_norm_inner_right x
    rw [hp, ← real_inner_self_eq_norm_sq x, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hdiag : w ⬝ᵥ M *ᵥ w =
      ∑ k : Fin (Fintype.card p), hM.eigenvalues₀ k * ‖b.repr x k‖ ^ 2 := by
    have hs := hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace x
    simpa only [RCLike.re_to_real, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      toEuclideanLin, toLpLin_apply, x, IsHermitian.eigenvalues₀] using hs
  rw [hdiag, ← hparseval, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_right (hM.eigenvalues₀_antitone (Fin.zero_le k)) (sq_nonneg _)

private lemma eigenvalues₀_zero_smul_le_of_nonneg {p : Type*} [Fintype p] [DecidableEq p]
    [Nonempty p] {M : Matrix p p ℝ} (hM : M.IsHermitian) {δ : ℝ} (hδ : 0 ≤ δ) :
    (hM.smul (IsSelfAdjoint.all δ)).eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤
      δ * hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  let hδM := hM.smul (IsSelfAdjoint.all δ)
  obtain ⟨w, _, hw1, hwEig⟩ := exists_unit_eigenvector_eigenvalues₀_zero hδM
  have hquad : hδM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = δ * (w ⬝ᵥ M *ᵥ w) := by
    calc hδM.eigenvalues₀ ⟨0, Fintype.card_pos⟩
        = hδM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * (w ⬝ᵥ w) := by rw [hw1, mul_one]
      _ = w ⬝ᵥ hδM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ • w := by rw [dotProduct_smul, smul_eq_mul]
      _ = w ⬝ᵥ (δ • M) *ᵥ w := by rw [hwEig]
      _ = δ * (w ⬝ᵥ M *ᵥ w) := by rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hbound : w ⬝ᵥ M *ᵥ w ≤ hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    simpa only [hw1, mul_one] using dotProduct_mulVec_le_eigenvalues₀_zero hM w
  rw [hquad]
  exact mul_le_mul_of_nonneg_left hbound hδ

private lemma eigenvaluesInc_add_smul_le_of_nonneg
    {p : Type*} [Fintype p] [DecidableEq p] [Nonempty p]
    {A B : Matrix p p ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (k : Fin (Fintype.card p)) (lam₁ : ℝ) {lam₂ : ℝ} (hle : lam₁ ≤ lam₂) :
    ((hA.add (hB.smul (IsSelfAdjoint.all lam₂))).eigenvaluesInc k) ≤
      ((hA.add (hB.smul (IsSelfAdjoint.all lam₁))).eigenvaluesInc k) +
        (lam₂ - lam₁) * hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  let δ := lam₂ - lam₁
  have hδ : 0 ≤ δ := sub_nonneg.mpr hle
  let h1 := hA.add (hB.smul (IsSelfAdjoint.all lam₁))
  let h2 := hA.add (hB.smul (IsSelfAdjoint.all lam₂))
  let hδB := hB.smul (IsSelfAdjoint.all δ)
  have heq : A + lam₂ • B = (A + lam₁ • B) + δ • B := by
    simp only [δ, sub_smul]; abel
  have hweyl := h1.eigenvalues₀_add_le hδB (i := k.rev) (j := ⟨0, Fintype.card_pos⟩)
    (k := k.rev) (by simp)
  rw [eigenvalues₀_congr heq.symm (h1.add hδB) h2,
    ← h2.eigenvaluesInc_def, ← h1.eigenvaluesInc_def] at hweyl
  exact hweyl.trans (add_le_add_right (eigenvalues₀_zero_smul_le_of_nonneg hB hδ) _)

private lemma mulVec_dotProduct_mulVec_mulVec {p q : Type*} [Fintype p] [Fintype q]
    (U : Matrix p q ℝ) (M : Matrix p p ℝ) (x : q → ℝ) :
    (U *ᵥ x) ⬝ᵥ M *ᵥ (U *ᵥ x) = x ⬝ᵥ (Uᵀ * M * U) *ᵥ x := by
  have h1 : U *ᵥ x = x ᵥ* Uᵀ := by
    ext i; simp [mulVec, vecMul, dotProduct, mul_comm]
  calc (U *ᵥ x) ⬝ᵥ M *ᵥ (U *ᵥ x)
      = (x ᵥ* Uᵀ) ⬝ᵥ M *ᵥ (U *ᵥ x) := by conv_lhs => lhs; rw [h1]
    _ = x ⬝ᵥ Uᵀ *ᵥ (M *ᵥ (U *ᵥ x)) := (dotProduct_mulVec x Uᵀ _).symm
    _ = x ⬝ᵥ (Uᵀ * M * U) *ᵥ x := by simp only [mulVec_mulVec, Matrix.mul_assoc]

/-- **Existence and uniqueness of the two-parameter eigenvalue of index `(i, j)`**:
under `IsRightDefinite`, for every pair `(i, j)` there exists a unique `(lam, mu) : ℝ × ℝ`
such that `0` is the `i`-th smallest eigenvalue of `A₁ + lam • B₁ + mu • C₁` and the `j`-th
smallest eigenvalue of `A₂ + lam • B₂ + mu • C₂`. -/
theorem existsUnique_hasTwoParamIndex {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂)
    (i : Fin (Fintype.card n)) (j : Fin (Fintype.card m)) :
    ∃! p : ℝ × ℝ, HasTwoParamIndex A₁ B₁ C₁ A₂ B₂ C₂ i j p.1 p.2 := by
  have hn : Nonempty n := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt i.isLt)
  have hm : Nonempty m := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt j.isLt)
  let U₁ : Matrix n n ℝ := (CFC.sqrt (-C₁))⁻¹
  let U₂ : Matrix m m ℝ := (CFC.sqrt C₂)⁻¹
  obtain ⟨hU₁_det, hU₁_symm, hU₁_C₁⟩ := inv_cfcSqrt_isUnit_and_symm hRD.posDef_neg_C₁
  obtain ⟨hU₂_det, hU₂_symm, hU₂_C₂⟩ := inv_cfcSqrt_isUnit_and_symm hRD.posDef_C₂
  have hU₁C₁ : U₁ᵀ * C₁ * U₁ = -1 := by
    have hneg : -(U₁ᵀ * C₁ * U₁) = U₁ᵀ * (-C₁) * U₁ := by simp only [Matrix.mul_neg, Matrix.neg_mul]
    rw [← neg_eq_iff_eq_neg.mp (hneg.trans hU₁_C₁)]
  let A₁' : Matrix n n ℝ := U₁ᵀ * A₁ * U₁
  let B₁' : Matrix n n ℝ := U₁ᵀ * B₁ * U₁
  let A₂' : Matrix m m ℝ := U₂ᵀ * A₂ * U₂
  let B₂' : Matrix m m ℝ := U₂ᵀ * B₂ * U₂
  have hA₁' : A₁'.IsHermitian := isHermitian_transpose_mul_mul U₁ hRD.isHermitian_A₁
  have hB₁' : B₁'.IsHermitian := isHermitian_transpose_mul_mul U₁ hRD.isHermitian_B₁
  have hA₂' : A₂'.IsHermitian := isHermitian_transpose_mul_mul U₂ hRD.isHermitian_A₂
  have hB₂' : B₂'.IsHermitian := isHermitian_transpose_mul_mul U₂ hRD.isHermitian_B₂
  let h₁' : ∀ lam : ℝ, (A₁' + lam • B₁').IsHermitian := fun lam ↦
    hA₁'.add (hB₁'.smul (IsSelfAdjoint.all lam))
  let h₂' : ∀ lam : ℝ, (A₂' + lam • B₂').IsHermitian := fun lam ↦
    hA₂'.add (hB₂'.smul (IsSelfAdjoint.all lam))
  have hnorm_iff : ∀ lam mu : ℝ,
      HasTwoParamIndex A₁ B₁ C₁ A₂ B₂ C₂ i j lam mu ↔
        mu = (h₁' lam).eigenvaluesInc i ∧
          (h₁' lam).eigenvaluesInc i + (h₂' lam).eigenvaluesInc j = 0 := by
    intro lam mu
    rw [hRD.hasTwoParamIndex_iff]
    have hleft_eq : U₁ᵀ * (A₁ + lam • B₁ + mu • C₁) * U₁ = (A₁' + lam • B₁') - mu • 1 := by
      dsimp only [A₁', B₁']
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [hU₁C₁, smul_neg, sub_eq_add_neg]
    have hright_eq : U₂ᵀ * (A₂ + lam • B₂ + mu • C₂) * U₂ = (A₂' + lam • B₂') + mu • 1 := by
      dsimp only [A₂', B₂']
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [hU₂_C₂]
    have hL : (hRD.isHermitian_add_smul_left lam mu).eigenvaluesInc i = 0 ↔
        (h₁' lam).eigenvaluesInc i - mu = 0 := by
      rw [← eigenvaluesInc_transpose_mul_mul_eq_zero_iff
        (hRD.isHermitian_add_smul_left lam mu) hU₁_det i]
      rw [congrArg (fun f ↦ f i = 0) (IsHermitian.eigenvaluesInc_congr hleft_eq _
        ((h₁' lam).sub (isHermitian_one.smul (IsSelfAdjoint.all mu)))),
        eigenvaluesInc_sub_smul_one (h₁' lam) mu i]
    have hR : (hRD.isHermitian_add_smul_right lam mu).eigenvaluesInc j = 0 ↔
        (h₂' lam).eigenvaluesInc j + mu = 0 := by
      rw [← eigenvaluesInc_transpose_mul_mul_eq_zero_iff
        (hRD.isHermitian_add_smul_right lam mu) hU₂_det j]
      rw [congrArg (fun f ↦ f j = 0) (IsHermitian.eigenvaluesInc_congr hright_eq _
        ((h₂' lam).add (isHermitian_one.smul (IsSelfAdjoint.all mu)))),
        eigenvaluesInc_add_smul_one (h₂' lam) mu j]
    rw [hL, hR, sub_eq_zero]
    constructor
    · rintro ⟨hmu, hsum⟩
      exact ⟨hmu.symm, by linarith⟩
    · rintro ⟨hmu, hsum⟩
      exact ⟨hmu.symm, by linarith⟩
  have hmax_neg :
      hB₁'.eigenvalues₀ ⟨0, Fintype.card_pos⟩ + hB₂'.eigenvalues₀ ⟨0, Fintype.card_pos⟩ < 0 := by
    obtain ⟨x, hx0, hx1, hxEig⟩ := exists_unit_eigenvector_eigenvalues₀_zero hB₁'
    obtain ⟨y, hy0, hy1, hyEig⟩ := exists_unit_eigenvector_eigenvalues₀_zero hB₂'
    let u : n → ℝ := U₁ *ᵥ x
    let v : m → ℝ := U₂ *ᵥ y
    have hu0 : u ≠ 0 := by
      intro h0
      exact hx0 (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det U₁).mpr hU₁_det)
        (h0.trans (mulVec_zero U₁).symm))
    have hv0 : v ≠ 0 := by
      intro h0
      exact hy0 (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det U₂).mpr hU₂_det)
        (h0.trans (mulVec_zero U₂).symm))
    have hC₁u : u ⬝ᵥ C₁ *ᵥ u = -1 := by
      rw [show u ⬝ᵥ C₁ *ᵥ u = x ⬝ᵥ (U₁ᵀ * C₁ * U₁) *ᵥ x from
        mulVec_dotProduct_mulVec_mulVec U₁ C₁ x, hU₁C₁, neg_mulVec, one_mulVec,
        dotProduct_neg, hx1]
    have hC₂v : v ⬝ᵥ C₂ *ᵥ v = 1 := by
      rw [show v ⬝ᵥ C₂ *ᵥ v = y ⬝ᵥ (U₂ᵀ * C₂ * U₂) *ᵥ y from
        mulVec_dotProduct_mulVec_mulVec U₂ C₂ y, hU₂_C₂, one_mulVec, hy1]
    have hB₁u : u ⬝ᵥ B₁ *ᵥ u = hB₁'.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
      rw [show u ⬝ᵥ B₁ *ᵥ u = x ⬝ᵥ B₁' *ᵥ x from mulVec_dotProduct_mulVec_mulVec U₁ B₁ x,
        hxEig, dotProduct_smul, smul_eq_mul, hx1, mul_one]
    have hB₂v : v ⬝ᵥ B₂ *ᵥ v = hB₂'.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
      rw [show v ⬝ᵥ B₂ *ᵥ v = y ⬝ᵥ B₂' *ᵥ y from mulVec_dotProduct_mulVec_mulVec U₂ B₂ y,
        hyEig, dotProduct_smul, smul_eq_mul, hy1, mul_one]
    have hk := hRD.kronecker_quadForm_pos hu0 hv0
    rw [hC₁u, hC₂v, hB₁u, hB₂v] at hk
    linarith
  let κ : ℝ :=
    -(hB₁'.eigenvalues₀ ⟨0, Fintype.card_pos⟩ + hB₂'.eigenvalues₀ ⟨0, Fintype.card_pos⟩)
  have hκ : 0 < κ := neg_pos.mpr hmax_neg
  let φ : ℝ → ℝ := fun lam ↦ (h₁' lam).eigenvaluesInc i + (h₂' lam).eigenvaluesInc j
  have hφ_decr : ∀ lam₁ lam₂ : ℝ, lam₁ ≤ lam₂ → φ lam₂ ≤ φ lam₁ - κ * (lam₂ - lam₁) := by
    intro lam₁ lam₂ hle
    have hL := eigenvaluesInc_add_smul_le_of_nonneg hA₁' hB₁' i lam₁ hle
    have hR := eigenvaluesInc_add_smul_le_of_nonneg hA₂' hB₂' j lam₁ hle
    dsimp only [φ, κ]
    linarith
  have hφ_lip : ∀ t s : ℝ, |φ t - φ s| ≤ (‖B₁'‖ + ‖B₂'‖) * |t - s| := by
    intro t s
    have h1 : |(h₁' t).eigenvaluesInc i - (h₁' s).eigenvaluesInc i| ≤ |t - s| * ‖B₁'‖ := by
      have hw : |(h₁' t).eigenvaluesInc i - (h₁' s).eigenvaluesInc i| ≤
          ‖(A₁' + t • B₁') - (A₁' + s • B₁')‖ := by
        simpa only [IsHermitian.eigenvaluesInc_def] using
          (h₁' t).abs_eigenvalues₀_sub_le_norm (h₁' s) i.rev
      refine hw.trans ?_
      have hdiff : (A₁' + t • B₁') - (A₁' + s • B₁') = (t - s) • B₁' := by
        rw [sub_smul]; abel
      rw [hdiff]
      exact (norm_smul_le (t - s) B₁').trans_eq (by rw [Real.norm_eq_abs])
    have h2 : |(h₂' t).eigenvaluesInc j - (h₂' s).eigenvaluesInc j| ≤ |t - s| * ‖B₂'‖ := by
      have hw : |(h₂' t).eigenvaluesInc j - (h₂' s).eigenvaluesInc j| ≤
          ‖(A₂' + t • B₂') - (A₂' + s • B₂')‖ := by
        simpa only [IsHermitian.eigenvaluesInc_def] using
          (h₂' t).abs_eigenvalues₀_sub_le_norm (h₂' s) j.rev
      refine hw.trans ?_
      have hdiff : (A₂' + t • B₂') - (A₂' + s • B₂') = (t - s) • B₂' := by
        rw [sub_smul]; abel
      rw [hdiff]
      exact (norm_smul_le (t - s) B₂').trans_eq (by rw [Real.norm_eq_abs])
    have hsplit : φ t - φ s = ((h₁' t).eigenvaluesInc i - (h₁' s).eigenvaluesInc i) +
        ((h₂' t).eigenvaluesInc j - (h₂' s).eigenvaluesInc j) := by
      dsimp only [φ]; ring
    rw [hsplit]
    calc |((h₁' t).eigenvaluesInc i - (h₁' s).eigenvaluesInc i) +
            ((h₂' t).eigenvaluesInc j - (h₂' s).eigenvaluesInc j)|
        ≤ |(h₁' t).eigenvaluesInc i - (h₁' s).eigenvaluesInc i| +
            |(h₂' t).eigenvaluesInc j - (h₂' s).eigenvaluesInc j| := abs_add_le _ _
      _ ≤ |t - s| * ‖B₁'‖ + |t - s| * ‖B₂'‖ := add_le_add h1 h2
      _ = (‖B₁'‖ + ‖B₂'‖) * |t - s| := by ring
  have hφ_cont : Continuous φ := by
    rw [Metric.continuous_iff]
    intro x ε hε
    let L : ℝ := ‖B₁'‖ + ‖B₂'‖ + 1
    have hL : 0 < L := by positivity
    refine ⟨ε / L, div_pos hε hL, fun y hy ↦ ?_⟩
    rw [Real.dist_eq] at hy ⊢
    calc |φ y - φ x| ≤ (‖B₁'‖ + ‖B₂'‖) * |y - x| := hφ_lip y x
      _ ≤ L * |y - x| := mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (abs_nonneg _)
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hy hL
      _ = ε := mul_div_cancel₀ ε hL.ne'
  let R : ℝ := (|φ 0| + 1) / κ
  have hR : 0 < R := by positivity
  have hκR : κ * R = |φ 0| + 1 := mul_div_cancel₀ _ hκ.ne'
  have hR_neg : φ R ≤ 0 := by
    have h := hφ_decr 0 R hR.le
    rw [sub_zero, hκR] at h
    linarith [le_abs_self (φ 0)]
  have hR_pos : 0 ≤ φ (-R) := by
    have h := hφ_decr (-R) 0 (neg_nonpos.mpr hR.le)
    rw [sub_neg_eq_add, zero_add, hκR] at h
    linarith [neg_abs_le (φ 0)]
  obtain ⟨lam, _, hlam⟩ :=
    intermediate_value_Icc' (neg_le_self hR.le) hφ_cont.continuousOn ⟨hR_neg, hR_pos⟩
  refine ⟨(lam, (h₁' lam).eigenvaluesInc i), (hnorm_iff lam _).mpr ⟨rfl, hlam⟩, ?_⟩
  rintro ⟨lam', mu'⟩ h'
  obtain ⟨hmu', hsum'⟩ := (hnorm_iff lam' mu').mp h'
  have hlam_eq : lam' = lam := by
    change φ lam' = 0 at hsum'
    rcases lt_trichotomy lam' lam with hlt | heq | hgt
    · have h := hφ_decr lam' lam hlt.le
      rw [hsum', hlam] at h
      linarith [mul_pos hκ (sub_pos.mpr hlt)]
    · exact heq
    · have h := hφ_decr lam lam' hgt.le
      rw [hsum', hlam] at h
      linarith [mul_pos hκ (sub_pos.mpr hgt)]
  subst hlam_eq
  exact Prod.ext rfl hmu'

end IndexExistenceUniqueness

/-! ### 4. Concrete non-diagonal `Fin 2` witnesses -/

section Witnesses

private def bisymmFinTwo (a c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then a else c

private lemma bisymmFinTwo_isSymm (a c : ℝ) : (bisymmFinTwo a c).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bisymmFinTwo]

private lemma bisymmFinTwo_isHermitian (a c : ℝ) : (bisymmFinTwo a c).IsHermitian :=
  isHermitian_iff_isSymm.mpr (bisymmFinTwo_isSymm a c)

private lemma bisymmFinTwo_posDef {a c : ℝ} (ha : 0 < a) (hdet : c ^ 2 < a ^ 2) :
    (bisymmFinTwo a c).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (bisymmFinTwo_isHermitian a c) fun x hx ↦ ?_
  rw [star_trivial]
  have hquad : x ⬝ᵥ bisymmFinTwo a c *ᵥ x = a * (x 0 ^ 2 + x 1 ^ 2) + 2 * c * x 0 * x 1 := by
    simp [bisymmFinTwo, dotProduct, mulVec, Fin.sum_univ_two]; ring
  rw [hquad]
  by_cases hx1 : x 1 = 0
  · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> assumption)
    rw [hx1]
    nlinarith [sq_pos_of_ne_zero hx0]
  · have hid : a * (a * (x 0 ^ 2 + x 1 ^ 2) + 2 * c * x 0 * x 1) =
        (a * x 0 + c * x 1) ^ 2 + (a ^ 2 - c ^ 2) * x 1 ^ 2 := by ring
    have hpos : 0 < a * (a * (x 0 ^ 2 + x 1 ^ 2) + 2 * c * x 0 * x 1) := by
      rw [hid]
      have h1 : 0 ≤ (a * x 0 + c * x 1) ^ 2 := sq_nonneg _
      have h2 : 0 < (a ^ 2 - c ^ 2) * x 1 ^ 2 :=
        mul_pos (sub_pos.mpr hdet) (sq_pos_of_ne_zero hx1)
      linarith
    exact pos_of_mul_pos_right hpos ha.le

private lemma bisymmFinTwo_eigenvaluesInc {a c : ℝ} (hc : 0 ≤ c) :
    (bisymmFinTwo_isHermitian a c).eigenvaluesInc 0 = a - c ∧
      (bisymmFinTwo_isHermitian a c).eigenvaluesInc 1 = a + c := by
  have hzero_eig : ∀ s : ℝ, 0 ≤ s → ∀ sign : ℝ, sign = 1 ∨ sign = -1 →
      (bisymmFinTwo_isHermitian s (sign * s)).eigenvaluesInc 0 = 0 := by
    intro s hs sign hsign
    have hpsd : (bisymmFinTwo s (sign * s)).PosSemidef := by
      refine PosSemidef.of_dotProduct_mulVec_nonneg (bisymmFinTwo_isHermitian s (sign * s))
        fun x ↦ ?_
      rw [star_trivial]
      have hquad : x ⬝ᵥ bisymmFinTwo s (sign * s) *ᵥ x = s * (x 0 + sign * x 1) ^ 2 := by
        simp only [bisymmFinTwo, dotProduct, mulVec, Fin.sum_univ_two, of_apply,
          Fin.isValue, ↓reduceIte, Fin.reduceEq]
        rcases hsign with rfl | rfl <;> ring
      rw [hquad]
      exact mul_nonneg hs (sq_nonneg _)
    have hnull : bisymmFinTwo s (sign * s) *ᵥ ![1, -sign] = 0 := by
      rcases hsign with rfl | rfl <;> ext i <;> fin_cases i <;>
        simp [bisymmFinTwo, mulVec, dotProduct]
    have hne : (![(1 : ℝ), -sign]) ≠ 0 := fun h ↦ by simpa using congrFun h 0
    obtain ⟨k, hk⟩ :=
      exists_eigenvaluesInc_eq_zero_of_mulVec_eq_zero (bisymmFinTwo_isHermitian s (sign * s))
        hne hnull
    exact le_antisymm
      (((bisymmFinTwo_isHermitian s (sign * s)).eigenvaluesInc_mono
        (Fin.le_def.mpr (Nat.zero_le _))).trans hk.le)
      (hpsd.eigenvaluesInc_nonneg 0)
  have h1_eq : bisymmFinTwo a c - (a - c) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      bisymmFinTwo c (1 * c) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [bisymmFinTwo]
  have h2_eq : -(bisymmFinTwo a c - (a + c) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      bisymmFinTwo c ((-1) * c) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [bisymmFinTwo]
  refine ⟨?_, ?_⟩
  · have hsub := eigenvaluesInc_sub_smul_one (bisymmFinTwo_isHermitian a c) (a - c) 0
    rw [IsHermitian.eigenvaluesInc_congr h1_eq _ (bisymmFinTwo_isHermitian c (1 * c)),
      hzero_eig c hc 1 (Or.inl rfl)] at hsub
    linarith
  · have hsub := eigenvaluesInc_sub_smul_one (bisymmFinTwo_isHermitian a c) (a + c) 1
    have hneg := ((bisymmFinTwo_isHermitian a c).sub
      (isHermitian_one.smul (IsSelfAdjoint.all (a + c)))).eigenvaluesInc_neg 0
    have hrev : (0 : Fin (Fintype.card (Fin 2))).rev = 1 := by decide
    rw [hrev, hsub,
      IsHermitian.eigenvaluesInc_congr h2_eq _ (bisymmFinTwo_isHermitian c ((-1) * c)),
      hzero_eig c hc (-1) (Or.inr rfl)] at hneg
    linarith

/-- **Joint non-vacuity `Fin 2` witness** for `IsRightDefinite`, `HasTwoParamIndex`,
`IsTwoParamEigenpair`, and `existsUnique_hasTwoParamIndex` on non-diagonal real
symmetric `2 × 2` matrices: `(lam, mu) = (1, 1)` is the unique two-parameter eigenvalue of index
`(1, 0)`, with off-diagonal entries all nonzero. -/
theorem exists_isRightDefinite_hasTwoParamIndex_fin_two :
    ∃ (A₁ B₁ C₁ A₂ B₂ C₂ : Matrix (Fin 2) (Fin 2) ℝ),
      A₁ 0 1 ≠ 0 ∧ B₁ 0 1 ≠ 0 ∧ C₁ 0 1 ≠ 0 ∧
      A₂ 0 1 ≠ 0 ∧ B₂ 0 1 ≠ 0 ∧ C₂ 0 1 ≠ 0 ∧
      IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂ ∧
      HasTwoParamIndex A₁ B₁ C₁ A₂ B₂ C₂ 1 0 1 1 ∧
      IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ (1 : ℝ) 1 ![1, -1] ![1, -1] ∧
      (∀ p : ℝ × ℝ, HasTwoParamIndex A₁ B₁ C₁ A₂ B₂ C₂ 1 0 p.1 p.2 → p = (1, 1)) := by
  let A₁ := bisymmFinTwo 4 1
  let B₁ := bisymmFinTwo (-3) (-1)
  let C₁ := bisymmFinTwo (-2) (-1)
  let A₂ := bisymmFinTwo 3 1
  let B₂ := bisymmFinTwo (-4) (-1)
  let C₂ := bisymmFinTwo 2 1
  have hnegC₁_eq : -C₁ = bisymmFinTwo 2 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C₁, bisymmFinTwo]
  have hnegB₁_eq : -B₁ = bisymmFinTwo 3 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B₁, bisymmFinTwo]
  have hnegB₂_eq : -B₂ = bisymmFinTwo 4 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B₂, bisymmFinTwo]
  have hC₁_pd : (-C₁).PosDef := hnegC₁_eq ▸ bisymmFinTwo_posDef (by norm_num) (by norm_num)
  have hC₂_pd : C₂.PosDef := bisymmFinTwo_posDef (by norm_num) (by norm_num)
  have hB₁_pd : (-B₁).PosDef := hnegB₁_eq ▸ bisymmFinTwo_posDef (by norm_num) (by norm_num)
  have hB₂_pd : (-B₂).PosDef := hnegB₂_eq ▸ bisymmFinTwo_posDef (by norm_num) (by norm_num)
  have hK_eq : C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂ = (-C₁) ⊗ₖ (-B₂) + (-B₁) ⊗ₖ C₂ := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, kroneckerMap_apply, Matrix.neg_apply]
    ring
  have hK_pd : (C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂).PosDef := by
    rw [hK_eq]
    exact (hC₁_pd.kronecker hB₂_pd).add (hB₁_pd.kronecker hC₂_pd)
  have hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂ :=
    ⟨bisymmFinTwo_isHermitian 4 1, bisymmFinTwo_isHermitian (-3) (-1),
     bisymmFinTwo_isHermitian 3 1, bisymmFinTwo_isHermitian (-4) (-1),
     hC₁_pd, hC₂_pd, hK_pd⟩
  have h1_eq : A₁ + (1 : ℝ) • B₁ + (1 : ℝ) • C₁ = bisymmFinTwo (-1) (-1) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₁, B₁, C₁, bisymmFinTwo] <;> norm_num
  have h2_eq : A₂ + (1 : ℝ) • B₂ + (1 : ℝ) • C₂ = bisymmFinTwo 1 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₂, B₂, C₂, bisymmFinTwo] <;> norm_num
  have h1_neg_eq : -(bisymmFinTwo (1 : ℝ) 1) = A₁ + (1 : ℝ) • B₁ + (1 : ℝ) • C₁ := by
    rw [h1_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [bisymmFinTwo]
  have h1_idx : (hRD.isHermitian_add_smul_left 1 1).eigenvaluesInc 1 = 0 := by
    have heig : (bisymmFinTwo_isHermitian (1 : ℝ) 1).eigenvaluesInc 0 = 0 := by
      simpa using (bisymmFinTwo_eigenvaluesInc (a := (1 : ℝ)) (c := 1) zero_le_one).1
    have hneg := (bisymmFinTwo_isHermitian (1 : ℝ) 1).eigenvaluesInc_neg 1
    rw [IsHermitian.eigenvaluesInc_congr h1_neg_eq (bisymmFinTwo_isHermitian 1 1).neg
      (hRD.isHermitian_add_smul_left 1 1)] at hneg
    have hrev : (1 : Fin (Fintype.card (Fin 2))).rev = 0 := by decide
    rw [hrev, heig, neg_zero] at hneg
    exact hneg
  have h2_idx : (hRD.isHermitian_add_smul_right 1 1).eigenvaluesInc 0 = 0 := by
    rw [IsHermitian.eigenvaluesInc_congr h2_eq _ (bisymmFinTwo_isHermitian 1 1)]
    simpa using (bisymmFinTwo_eigenvaluesInc (a := (1 : ℝ)) (c := 1) zero_le_one).1
  have hIdx : HasTwoParamIndex A₁ B₁ C₁ A₂ B₂ C₂ 1 0 1 1 :=
    (hRD.hasTwoParamIndex_iff).mpr ⟨h1_idx, h2_idx⟩
  have hEig : IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ (1 : ℝ) 1 ![1, -1] ![1, -1] := by
    rw [isTwoParamEigenpair_real_iff]
    refine ⟨by intro h; simpa using congrFun h 0, by intro h; simpa using congrFun h 0, ?_, ?_⟩
    · rw [h1_eq]; ext i; fin_cases i <;> simp [bisymmFinTwo, mulVec, dotProduct]
    · rw [h2_eq]; ext i; fin_cases i <;> simp [bisymmFinTwo, mulVec, dotProduct]
  refine ⟨A₁, B₁, C₁, A₂, B₂, C₂, ?_, ?_, ?_, ?_, ?_, ?_, hRD, hIdx, hEig, ?_⟩
  · simp [A₁, bisymmFinTwo]
  · simp [B₁, bisymmFinTwo]
  · simp [C₁, bisymmFinTwo]
  · simp [A₂, bisymmFinTwo]
  · simp [B₂, bisymmFinTwo]
  · simp [C₂, bisymmFinTwo]
  · intro p hp
    obtain ⟨q, -, hq⟩ := existsUnique_hasTwoParamIndex hRD 1 0
    exact (hq p hp).trans (hq (1, 1) hIdx).symm

/-- **Non-diagonal `Fin 2` witness for the Sylvester generalized-eigenvalue lemma**:
for `A = bisymmFinTwo 2 1` and `B = bisymmFinTwo 1 (1 / 2)` (`(1 + B).PosDef`), `3` is
simultaneously the `0`-th largest eigenvalue (`eigenvalues₀ 0`), the `1`-st smallest eigenvalue
(`eigenvaluesInc 1`), and an eigenvalue of `pencilNormalized (A + 3 • B) (1 + B) 1` at the same
positions, with `![1, 1]` solving `(A + 3 • B) *ᵥ u = 3 • ((1 + B) *ᵥ u)`. -/
theorem exists_evlemma_non_diagonal_fin_two :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ)
      (hA : A.IsHermitian) (hB : B.IsHermitian),
      (1 + B).PosDef ∧
      A 0 1 ≠ 0 ∧ B 0 1 ≠ 0 ∧
      hA.eigenvalues₀ 0 = 3 ∧ hA.eigenvaluesInc 1 = 3 ∧
      (isHermitian_pencilNormalized (hA.add (hB.smul (IsSelfAdjoint.all (3 : ℝ))))
        (1 + B) (1 : Matrix (Fin 2) (Fin 2) ℝ)).eigenvalues₀ 0 = 3 ∧
      (isHermitian_pencilNormalized (hA.add (hB.smul (IsSelfAdjoint.all (3 : ℝ))))
        (1 + B) (1 : Matrix (Fin 2) (Fin 2) ℝ)).eigenvaluesInc 1 = 3 ∧
      IsPencilEigenpair (A + (3 : ℝ) • B) (1 + B) 3 ![1, 1] := by
  have hA := bisymmFinTwo_isHermitian 2 1
  have hB := bisymmFinTwo_isHermitian 1 (1 / 2)
  have hIB_eq : 1 + bisymmFinTwo 1 (1 / 2) = bisymmFinTwo 2 (1 / 2) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [bisymmFinTwo] <;> norm_num
  have hIB : (1 + bisymmFinTwo 1 (1 / 2)).PosDef :=
    hIB_eq ▸ bisymmFinTwo_posDef (by norm_num) (by norm_num)
  have hA_inc' : hA.eigenvaluesInc 1 = 3 := by
    have h := (bisymmFinTwo_eigenvaluesInc (a := (2 : ℝ)) (c := 1) zero_le_one).2
    norm_num at h
    exact h
  have hA_dec : hA.eigenvalues₀ 0 = 3 := by
    rw [← hA.eigenvaluesInc_rev_eq_eigenvalues₀]
    have hrev : (0 : Fin (Fintype.card (Fin 2))).rev = 1 := by decide
    rw [hrev]
    exact hA_inc'
  have hpair : IsPencilEigenpair (bisymmFinTwo 2 1 + (3 : ℝ) • bisymmFinTwo 1 (1 / 2))
      (1 + bisymmFinTwo 1 (1 / 2)) 3 ![1, 1] := by
    rw [isPencilEigenpair_iff]
    refine ⟨by intro h; simpa using congrFun h 0, ?_⟩
    ext i; fin_cases i <;> simp [bisymmFinTwo, mulVec, dotProduct] <;> norm_num
  refine ⟨bisymmFinTwo 2 1, bisymmFinTwo 1 (1 / 2), hA, hB, hIB, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [bisymmFinTwo]
  · simp [bisymmFinTwo]
  · exact hA_dec
  · exact hA_inc'
  · rw [← eigenvalues₀_eq_iff_pencilNormalized_eigenvalues₀_eq hA hB hIB 3 0]
    exact hA_dec
  · rw [← eigenvaluesInc_eq_iff_pencilNormalized_eigenvaluesInc_eq hA hB hIB 3 1]
    exact hA_inc'
  · exact hpair

end Witnesses

end Papers.arxiv_2008_03385
