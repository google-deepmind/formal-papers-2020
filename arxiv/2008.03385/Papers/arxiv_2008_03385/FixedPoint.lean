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

public import Papers.arxiv_2008_03385.InertiaAndIndex
public import Papers.arxiv_2008_03385.TensorEigenspace

import PaperLib.LinearAlgebra.Matrix.Kronecker
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Sign-Flip Reductions, Residual Characterizations, and Subproblem Fixed Points

Formalization of Remark 1 (`main.tex:122-124`), the numerical residual error characterization and
similarity-diagonal test family (`main.tex:742, 749-751`), and subproblem fixed points (Lemma 4,
`main.tex:260, 289-312`) of *Solving two-parameter eigenvalue problems using an alternating method*
(`arXiv:2008.03385v2`).

## Main declarations

* `isTwoParamEigenpair_neg_left_iff`, `isTwoParamEigenpair_neg_right_iff`,
  `isTwoParamEigenpair_neg_B_iff`, `isTwoParamEigenpair_neg_C_iff`,
  `hasTwoParamIndex_neg_left_iff`, `hasTwoParamIndex_neg_right_iff`,
  `hasTwoParamIndex_neg_B_iff`, `hasTwoParamIndex_neg_C_iff`,
  `exists_signFlip_isRightDefinite`: Remark 1 sign-flip reductions showing that any definite sign
  combination of `(C₁, C₂, C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂)` reduces to `IsRightDefinite`.
* `abs_eigenvaluesInc_add_abs_eigenvaluesInc_eq_zero_iff_hasTwoParamIndex`,
  `isRightDefinite_similarity_diagonal_iff`, `isRightDefinite_similarity_diagonal`,
  `isRightDefinite_similarity_diagonal_Ioo`: residual error characterization of
  `HasTwoParamIndex` and the similarity-diagonal right-definite matrix family.
* `IsTwoParamSubproblemFixedPoint`, `IsAlgoFixedPointAt`, `IsRightDefinite.isAlgoFixedPointAt_iff`,
  `fixed_point_eigenvalues_eq_and_isTwoParamEigenpair`: subproblem fixed points and Lemma 4.

## Source correspondence

Corresponds to `arXiv:2008.03385v2` (`main.tex`):
* Remark 1 (`main.tex:122-124`): `isTwoParamEigenpair_neg_*_iff`, `hasTwoParamIndex_neg_*_iff`,
  `exists_signFlip_isRightDefinite`.
* Fixed points & Lemma 4 (`main.tex:260, 289-312`):
  `IsTwoParamSubproblemFixedPoint`, `IsAlgoFixedPointAt`,
  `fixed_point_eigenvalues_eq_and_isTwoParamEigenpair`.
* Numerical residual & test family (`main.tex:742, 749-751`):
  `abs_eigenvaluesInc_add_abs_eigenvaluesInc_eq_zero_iff_hasTwoParamIndex`,
  `isRightDefinite_similarity_diagonal`, `isRightDefinite_similarity_diagonal_Ioo`.
-/

@[expose] public section

namespace Papers.arxiv_2008_03385

open Filter Matrix Topology
open scoped Kronecker MatrixOrder

/-! ### 1. Remark 1 sign-flip reductions, residual characterization, and similarity family -/

section SignFlipsAndNumerics

variable {n m : Type*}

private lemma map_algebraMap_neg {p K : Type*} [CommRing K] [Algebra ℝ K] (M : Matrix p p ℝ) :
    (-M).map (algebraMap ℝ K) = -(M.map (algebraMap ℝ K)) := by
  ext i j; simp

section EigenpairSignFlips

variable [Fintype n] [Fintype m] {K : Type*} [CommRing K] [Algebra ℝ K]

/-- Negating the first equation preserves `IsTwoParamEigenpair`. -/
theorem isTwoParamEigenpair_neg_left_iff {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    {lam mu : K} {u : n → K} {v : m → K} :
    IsTwoParamEigenpair (-A₁) (-B₁) (-C₁) A₂ B₂ C₂ lam mu u v ↔
      IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam mu u v := by
  have heq : ((-A₁).map (algebraMap ℝ K) + lam • (-B₁).map (algebraMap ℝ K) +
      mu • (-C₁).map (algebraMap ℝ K)) *ᵥ u =
      -((A₁.map (algebraMap ℝ K) + lam • B₁.map (algebraMap ℝ K) +
        mu • C₁.map (algebraMap ℝ K)) *ᵥ u) := by
    rw [map_algebraMap_neg, map_algebraMap_neg, map_algebraMap_neg, smul_neg, smul_neg,
      ← neg_add, ← neg_add, neg_mulVec]
  rw [isTwoParamEigenpair_iff, isTwoParamEigenpair_iff, heq, neg_eq_zero]

/-- Negating the second equation preserves `IsTwoParamEigenpair`. -/
theorem isTwoParamEigenpair_neg_right_iff {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    {lam mu : K} {u : n → K} {v : m → K} :
    IsTwoParamEigenpair A₁ B₁ C₁ (-A₂) (-B₂) (-C₂) lam mu u v ↔
      IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam mu u v := by
  have heq : ((-A₂).map (algebraMap ℝ K) + lam • (-B₂).map (algebraMap ℝ K) +
      mu • (-C₂).map (algebraMap ℝ K)) *ᵥ v =
      -((A₂.map (algebraMap ℝ K) + lam • B₂.map (algebraMap ℝ K) +
        mu • C₂.map (algebraMap ℝ K)) *ᵥ v) := by
    rw [map_algebraMap_neg, map_algebraMap_neg, map_algebraMap_neg, smul_neg, smul_neg,
      ← neg_add, ← neg_add, neg_mulVec]
  rw [isTwoParamEigenpair_iff, isTwoParamEigenpair_iff, heq, neg_eq_zero]

/-- Negating `(B₁, B₂)` flips the sign of `lam` in `IsTwoParamEigenpair`. -/
theorem isTwoParamEigenpair_neg_B_iff {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    {lam mu : K} {u : n → K} {v : m → K} :
    IsTwoParamEigenpair A₁ (-B₁) C₁ A₂ (-B₂) C₂ lam mu u v ↔
      IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ (-lam) mu u v := by
  simp only [isTwoParamEigenpair_iff, map_algebraMap_neg, smul_neg, neg_smul]

/-- Negating `(C₁, C₂)` flips the sign of `mu` in `IsTwoParamEigenpair`. -/
theorem isTwoParamEigenpair_neg_C_iff {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    {lam mu : K} {u : n → K} {v : m → K} :
    IsTwoParamEigenpair A₁ B₁ (-C₁) A₂ B₂ (-C₂) lam mu u v ↔
      IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam (-mu) u v := by
  simp only [isTwoParamEigenpair_iff, map_algebraMap_neg, smul_neg, neg_smul]

end EigenpairSignFlips

section IndexSignFlips

variable [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

private lemma isHermitian_neg_eigenvaluesInc_rev_eq_zero_iff
    {p : Type*} [Fintype p] [DecidableEq p] {M : Matrix p p ℝ}
    (hM : M.IsHermitian) (k : Fin (Fintype.card p)) :
    hM.neg.eigenvaluesInc k.rev = 0 ↔ hM.eigenvaluesInc k = 0 := by
  rw [hM.eigenvaluesInc_neg, Fin.rev_rev, neg_eq_zero]

private lemma neg_pencil_eigenvaluesInc_rev_iff
    {p : Type*} [Fintype p] [DecidableEq p] {A B C : Matrix p p ℝ} {lam mu : ℝ}
    (k : Fin (Fintype.card p)) :
    (∃ h : (-A + lam • (-B) + mu • (-C)).IsHermitian, h.eigenvaluesInc k.rev = 0) ↔
      ∃ h : (A + lam • B + mu • C).IsHermitian, h.eigenvaluesInc k = 0 := by
  have heq : -A + lam • (-B) + mu • (-C) = -(A + lam • B + mu • C) := by
    simp only [smul_neg, ← neg_add]
  constructor
  · rintro ⟨h, hk⟩
    have h' : (A + lam • B + mu • C).IsHermitian := by
      rw [← neg_neg (A + lam • B + mu • C), ← heq]; exact h.neg
    refine ⟨h', (isHermitian_neg_eigenvaluesInc_rev_eq_zero_iff h' k).mp ?_⟩
    simpa only [IsHermitian.eigenvaluesInc_congr heq _ h'.neg] using hk
  · rintro ⟨h, hk⟩
    have h' : (-A + lam • (-B) + mu • (-C)).IsHermitian := heq ▸ h.neg
    refine ⟨h', ?_⟩
    rw [IsHermitian.eigenvaluesInc_congr heq h' h.neg]
    exact (isHermitian_neg_eigenvaluesInc_rev_eq_zero_iff h k).mpr hk

/-- Negating the first pencil reverses the left index `i ↦ i.rev` in `HasTwoParamIndex`. -/
theorem hasTwoParamIndex_neg_left_iff {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    {i : Fin (Fintype.card n)} {j : Fin (Fintype.card m)} {lam mu : ℝ} :
    HasTwoParamIndex (-A₁) (-B₁) (-C₁) A₂ B₂ C₂ i.rev j lam mu ↔
      HasTwoParamIndex A₁ B₁ C₁ A₂ B₂ C₂ i j lam mu := by
  simp only [hasTwoParamIndex_iff]
  exact ⟨fun ⟨h₁, h₂, hi, hj⟩ ↦ let ⟨h₁', hi'⟩ := (neg_pencil_eigenvaluesInc_rev_iff i).mp ⟨h₁, hi⟩
      ⟨h₁', h₂, hi', hj⟩,
    fun ⟨h₁, h₂, hi, hj⟩ ↦ let ⟨h₁', hi'⟩ := (neg_pencil_eigenvaluesInc_rev_iff i).mpr ⟨h₁, hi⟩
      ⟨h₁', h₂, hi', hj⟩⟩

/-- Negating the second pencil reverses the right index `j ↦ j.rev` in `HasTwoParamIndex`.
-/
theorem hasTwoParamIndex_neg_right_iff {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    {i : Fin (Fintype.card n)} {j : Fin (Fintype.card m)} {lam mu : ℝ} :
    HasTwoParamIndex A₁ B₁ C₁ (-A₂) (-B₂) (-C₂) i j.rev lam mu ↔
      HasTwoParamIndex A₁ B₁ C₁ A₂ B₂ C₂ i j lam mu := by
  simp only [hasTwoParamIndex_iff]
  exact ⟨fun ⟨h₁, h₂, hi, hj⟩ ↦ let ⟨h₂', hj'⟩ := (neg_pencil_eigenvaluesInc_rev_iff j).mp ⟨h₂, hj⟩
      ⟨h₁, h₂', hi, hj'⟩,
    fun ⟨h₁, h₂, hi, hj⟩ ↦ let ⟨h₂', hj'⟩ := (neg_pencil_eigenvaluesInc_rev_iff j).mpr ⟨h₂, hj⟩
      ⟨h₁, h₂', hi, hj'⟩⟩

/-- Negating `(B₁, B₂)` flips `lam` in `HasTwoParamIndex`. -/
theorem hasTwoParamIndex_neg_B_iff {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    {i : Fin (Fintype.card n)} {j : Fin (Fintype.card m)} {lam mu : ℝ} :
    HasTwoParamIndex A₁ (-B₁) C₁ A₂ (-B₂) C₂ i j lam mu ↔
      HasTwoParamIndex A₁ B₁ C₁ A₂ B₂ C₂ i j (-lam) mu := by
  simp only [hasTwoParamIndex_iff, smul_neg, neg_smul]

/-- Negating `(C₁, C₂)` flips `mu` in `HasTwoParamIndex`. -/
theorem hasTwoParamIndex_neg_C_iff {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    {i : Fin (Fintype.card n)} {j : Fin (Fintype.card m)} {lam mu : ℝ} :
    HasTwoParamIndex A₁ B₁ (-C₁) A₂ B₂ (-C₂) i j lam mu ↔
      HasTwoParamIndex A₁ B₁ C₁ A₂ B₂ C₂ i j lam (-mu) := by
  simp only [hasTwoParamIndex_iff, smul_neg, neg_smul]

end IndexSignFlips

private lemma exists_sign_posDef {p : Type*} {M : Matrix p p ℝ} (hM : M.PosDef ∨ (-M).PosDef) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ (σ • M).PosDef := by
  rcases hM with hpos | hneg
  · exact ⟨1, Or.inl rfl, by simpa only [one_smul] using hpos⟩
  · exact ⟨-1, Or.inr rfl, by simpa only [neg_one_smul] using hneg⟩

private lemma kronecker_smul_sign (s₁ s₂ sμ : ℝ) (B₁ C₁ : Matrix n n ℝ) (B₂ C₂ : Matrix m m ℝ) :
    ((s₁ * sμ) • C₁) ⊗ₖ (s₂ • B₂) - (s₁ • B₁) ⊗ₖ ((s₂ * sμ) • C₂) =
      (s₁ * s₂ * sμ) • (C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.sub_apply, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma isHermitian_smul_real {p : Type*} {M : Matrix p p ℝ} (hM : M.IsHermitian) (c : ℝ) :
    (c • M).IsHermitian :=
  hM.smul (IsSelfAdjoint.all c)

/-- **Sign-flip reduction to `IsRightDefinite`**: for symmetric matrices `A₁, B₁, A₂, B₂` and any
definite sign combination of `C₁`, `C₂`, and `C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂`, there exist signs
`s₁, s₂, sμ ∈ {1, -1}` such that `(s₁ • A₁, s₁ • B₁, (s₁ * sμ) • C₁)` and
`(s₂ • A₂, s₂ • B₂, (s₂ * sμ) • C₂)` satisfy `IsRightDefinite`, preserving two-parameter
eigenpairs up to `mu ↦ sμ * mu`. -/
theorem exists_signFlip_isRightDefinite [Fintype n] [Fintype m]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hA₁ : A₁.IsHermitian) (hB₁ : B₁.IsHermitian)
    (hA₂ : A₂.IsHermitian) (hB₂ : B₂.IsHermitian)
    (hC₁ : C₁.PosDef ∨ (-C₁).PosDef) (hC₂ : C₂.PosDef ∨ (-C₂).PosDef)
    (hK : (C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂).PosDef ∨ (-(C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂)).PosDef) :
    ∃ s₁ s₂ sμ : ℝ,
      (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧ (sμ = 1 ∨ sμ = -1) ∧
      IsRightDefinite (s₁ • A₁) (s₁ • B₁) ((s₁ * sμ) • C₁)
        (s₂ • A₂) (s₂ • B₂) ((s₂ * sμ) • C₂) ∧
      ∀ (lam mu : ℝ) (u : n → ℝ) (v : m → ℝ),
        IsTwoParamEigenpair (s₁ • A₁) (s₁ • B₁) ((s₁ * sμ) • C₁)
          (s₂ • A₂) (s₂ • B₂) ((s₂ * sμ) • C₂) lam mu u v ↔
          IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam (sμ * mu) u v := by
  obtain ⟨σ₁, hσ₁, hC₁_pd⟩ := exists_sign_posDef hC₁
  obtain ⟨σ₂, hσ₂, hC₂_pd⟩ := exists_sign_posDef hC₂
  obtain ⟨σK, hσK, hK_pd⟩ := exists_sign_posDef hK
  let sμ := -σ₁ * σ₂ * σK; let s₁ := σ₂ * σK; let s₂ := -σ₁ * σK
  have hs₁ : s₁ = 1 ∨ s₁ = -1 := by
    rcases hσ₂ with rfl | rfl <;> rcases hσK with rfl | rfl <;> simp [s₁]
  have hs₂ : s₂ = 1 ∨ s₂ = -1 := by
    rcases hσ₁ with rfl | rfl <;> rcases hσK with rfl | rfl <;> simp [s₂]
  have hsμ : sμ = 1 ∨ sμ = -1 := by
    rcases hσ₁ with rfl | rfl <;> rcases hσ₂ with rfl | rfl <;>
      rcases hσK with rfl | rfl <;> simp [sμ]
  have hσ₁_sq : σ₁ * σ₁ = 1 := by rcases hσ₁ with rfl | rfl <;> norm_num
  have hσ₂_sq : σ₂ * σ₂ = 1 := by rcases hσ₂ with rfl | rfl <;> norm_num
  have hσK_sq : σK * σK = 1 := by rcases hσK with rfl | rfl <;> norm_num
  have hnegC₁_eq : -((s₁ * sμ) • C₁) = σ₁ • C₁ := by
    rw [← neg_smul, show -(s₁ * sμ) = σ₁ by
      dsimp only [s₁, sμ]
      calc -(σ₂ * σK * (-σ₁ * σ₂ * σK)) = σ₁ * (σ₂ * σ₂) * (σK * σK) := by ring
        _ = σ₁ := by rw [hσ₂_sq, hσK_sq, mul_one, mul_one]]
  have hC₂_eq : (s₂ * sμ) • C₂ = σ₂ • C₂ := by
    rw [show s₂ * sμ = σ₂ by
      dsimp only [s₂, sμ]
      calc (-σ₁ * σK) * (-σ₁ * σ₂ * σK) = (σ₁ * σ₁) * σ₂ * (σK * σK) := by ring
        _ = σ₂ := by rw [hσ₁_sq, hσK_sq, one_mul, mul_one]]
  have hK_eq : ((s₁ * sμ) • C₁) ⊗ₖ (s₂ • B₂) - (s₁ • B₁) ⊗ₖ ((s₂ * sμ) • C₂) =
      σK • (C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂) := by
    rw [kronecker_smul_sign, show s₁ * s₂ * sμ = σK by
      dsimp only [s₁, s₂, sμ]
      calc (σ₂ * σK) * (-σ₁ * σK) * (-σ₁ * σ₂ * σK) =
          (σ₁ * σ₁) * (σ₂ * σ₂) * (σK * σK) * σK := by ring
        _ = σK := by rw [hσ₁_sq, hσ₂_sq, hσK_sq, one_mul, one_mul, one_mul]]
  refine ⟨s₁, s₂, sμ, hs₁, hs₂, hsμ,
    ⟨isHermitian_smul_real hA₁ s₁, isHermitian_smul_real hB₁ s₁,
      isHermitian_smul_real hA₂ s₂, isHermitian_smul_real hB₂ s₂,
      hnegC₁_eq ▸ hC₁_pd, hC₂_eq ▸ hC₂_pd, hK_eq ▸ hK_pd⟩, fun lam mu u v ↦ ?_⟩
  have h1 : (s₁ • A₁ + lam • (s₁ • B₁) + mu • ((s₁ * sμ) • C₁)) *ᵥ u =
      s₁ • ((A₁ + lam • B₁ + (sμ * mu) • C₁) *ᵥ u) := by
    rw [← smul_mulVec]; congr 1; ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have h2 : (s₂ • A₂ + lam • (s₂ • B₂) + mu • ((s₂ * sμ) • C₂)) *ᵥ v =
      s₂ • ((A₂ + lam • B₂ + (sμ * mu) • C₂) *ᵥ v) := by
    rw [← smul_mulVec]; congr 1; ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hs₁_ne : s₁ ≠ 0 := by rcases hs₁ with h | h <;> rw [h] <;> norm_num
  have hs₂_ne : s₂ ≠ 0 := by rcases hs₂ with h | h <;> rw [h] <;> norm_num
  rw [isTwoParamEigenpair_real_iff, isTwoParamEigenpair_real_iff, h1, h2,
    smul_eq_zero_iff_right hs₁_ne, smul_eq_zero_iff_right hs₂_ne]

/-- **Numerical residual characterization**: `|h₁.eigenvaluesInc i| + |h₂.eigenvaluesInc j| = 0`
if and only if `(lam, mu)` has index `(i, j)` (`HasTwoParamIndex`). -/
theorem abs_eigenvaluesInc_add_abs_eigenvaluesInc_eq_zero_iff_hasTwoParamIndex
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    {i : Fin (Fintype.card n)} {j : Fin (Fintype.card m)} {lam mu : ℝ}
    (h₁ : (A₁ + lam • B₁ + mu • C₁).IsHermitian)
    (h₂ : (A₂ + lam • B₂ + mu • C₂).IsHermitian) :
    |h₁.eigenvaluesInc i| + |h₂.eigenvaluesInc j| = 0 ↔
      HasTwoParamIndex A₁ B₁ C₁ A₂ B₂ C₂ i j lam mu := by
  rw [add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _), abs_eq_zero, abs_eq_zero,
    ← hasTwoParamIndex_iff_of_isHermitian h₁ h₂]

/-- Necessary and sufficient condition for the similarity-diagonal test family
`B₁ = S₁ * diagonal b₁ * S₁ᵀ`, `B₂ = S₂ * diagonal b₂ * S₂ᵀ`, `C₁ = -S₁ * S₁ᵀ`,
`C₂ = S₂ * S₂ᵀ` (with invertible `S₁, S₂` and symmetric `A₁, A₂`) to satisfy
`IsRightDefinite`: `∀ i j, b₁ i + b₂ j < 0`. -/
theorem isRightDefinite_similarity_diagonal_iff
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {A₁ : Matrix n n ℝ} {A₂ : Matrix m m ℝ}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian)
    {S₁ : Matrix n n ℝ} {S₂ : Matrix m m ℝ} (hS₁ : IsUnit S₁) (hS₂ : IsUnit S₂)
    (b₁ : n → ℝ) (b₂ : m → ℝ) :
    IsRightDefinite A₁ (S₁ * diagonal b₁ * S₁ᵀ) (-S₁ * S₁ᵀ)
        A₂ (S₂ * diagonal b₂ * S₂ᵀ) (S₂ * S₂ᵀ) ↔
      ∀ i j, b₁ i + b₂ j < 0 := by
  have hB₁_herm : (S₁ * diagonal b₁ * S₁ᵀ).IsHermitian := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      isHermitian_mul_mul_conjTranspose S₁ (isHermitian_diagonal_of_self_adjoint b₁ (by ext; simp))
  have hB₂_herm : (S₂ * diagonal b₂ * S₂ᵀ).IsHermitian := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      isHermitian_mul_mul_conjTranspose S₂ (isHermitian_diagonal_of_self_adjoint b₂ (by ext; simp))
  have hnegC₁_pd : (-(-S₁ * S₁ᵀ)).PosDef := by
    rw [show -(-S₁ * S₁ᵀ) = S₁ * 1 * star S₁ by
      rw [Matrix.neg_mul, neg_neg, Matrix.mul_one, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial],
      Matrix.IsUnit.posDef_star_right_conjugate_iff hS₁]
    exact PosDef.one
  have hC₂_pd : (S₂ * S₂ᵀ).PosDef := by
    rw [show S₂ * S₂ᵀ = S₂ * 1 * star S₂ by
      rw [Matrix.mul_one, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial],
      Matrix.IsUnit.posDef_star_right_conjugate_iff hS₂]
    exact PosDef.one
  have hK_eq : (-S₁ * S₁ᵀ) ⊗ₖ (S₂ * diagonal b₂ * S₂ᵀ) -
      (S₁ * diagonal b₁ * S₁ᵀ) ⊗ₖ (S₂ * S₂ᵀ) =
      (S₁ ⊗ₖ S₂) * diagonal (fun ij : n × m ↦ -(b₁ ij.1 + b₂ ij.2)) * star (S₁ ⊗ₖ S₂) := by
    have hk1 : (-S₁ * S₁ᵀ) ⊗ₖ (S₂ * diagonal b₂ * S₂ᵀ) =
        (S₁ ⊗ₖ S₂) * diagonal (fun ij : n × m ↦ -b₂ ij.2) * (S₁ ⊗ₖ S₂)ᵀ := by
      have hl : -S₁ * S₁ᵀ = S₁ * diagonal (fun _ : n ↦ (-1 : ℝ)) * S₁ᵀ := by
        rw [show diagonal (fun _ : n ↦ (-1 : ℝ)) = -1 by
          ext i j; simp [diagonal_apply, Matrix.one_apply]; split_ifs <;> ring]
        simp
      rw [hl, mul_kronecker_mul, mul_kronecker_mul, diagonal_kronecker_diagonal,
        transpose_kronecker]
      congr 2; ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2]
    have hk2 : (S₁ * diagonal b₁ * S₁ᵀ) ⊗ₖ (S₂ * S₂ᵀ) =
        (S₁ ⊗ₖ S₂) * diagonal (fun ij : n × m ↦ b₁ ij.1) * (S₁ ⊗ₖ S₂)ᵀ := by
      have hr : S₂ * S₂ᵀ = S₂ * diagonal (fun _ : m ↦ (1 : ℝ)) * S₂ᵀ := by
        rw [diagonal_one, Matrix.mul_one]
      rw [hr, mul_kronecker_mul, mul_kronecker_mul, diagonal_kronecker_diagonal,
        transpose_kronecker]
      congr 2; ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2]
    rw [hk1, hk2, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial]
    congr 2; ext ⟨i, j⟩; simp only [diagonal_apply]; split_ifs <;> ring
  have hS_kron : IsUnit (S₁ ⊗ₖ S₂) := Matrix.IsUnit.kronecker hS₁ hS₂
  rw [isRightDefinite_iff]
  refine ⟨fun ⟨_, _, _, _, _, _, hK⟩ i j ↦ ?_, fun hb ↦
    ⟨hA₁, hB₁_herm, hA₂, hB₂_herm, hnegC₁_pd, hC₂_pd, ?_⟩⟩
  · rw [hK_eq, Matrix.IsUnit.posDef_star_right_conjugate_iff hS_kron, posDef_diagonal_iff] at hK
    linarith [hK (i, j)]
  · rw [hK_eq, Matrix.IsUnit.posDef_star_right_conjugate_iff hS_kron, posDef_diagonal_iff]
    exact fun ⟨i, j⟩ ↦ neg_pos.mpr (hb i j)

/-- Similarity-diagonal test family satisfying `IsRightDefinite` whenever
`∀ i j, b₁ i + b₂ j < 0` (in particular for `b₁ i ∈ (-0.5, 0.5)` and `b₂ j ∈ (-1.5, -0.5)`). -/
theorem isRightDefinite_similarity_diagonal
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {A₁ : Matrix n n ℝ} {A₂ : Matrix m m ℝ}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian)
    {S₁ : Matrix n n ℝ} {S₂ : Matrix m m ℝ} (hS₁ : IsUnit S₁) (hS₂ : IsUnit S₂)
    {b₁ : n → ℝ} {b₂ : m → ℝ} (hb : ∀ i j, b₁ i + b₂ j < 0) :
    IsRightDefinite A₁ (S₁ * diagonal b₁ * S₁ᵀ) (-S₁ * S₁ᵀ)
      A₂ (S₂ * diagonal b₂ * S₂ᵀ) (S₂ * S₂ᵀ) :=
  (isRightDefinite_similarity_diagonal_iff hA₁ hA₂ hS₁ hS₂ b₁ b₂).mpr hb

/-- For `b₁ i ∈ (-0.5, 0.5)`, `b₂ j ∈ (-1.5, -0.5)`, and invertible `S₁, S₂`, the
similarity-diagonal matrices satisfy `IsRightDefinite`. -/
theorem isRightDefinite_similarity_diagonal_Ioo
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {A₁ : Matrix n n ℝ} {A₂ : Matrix m m ℝ}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian)
    {S₁ : Matrix n n ℝ} {S₂ : Matrix m m ℝ} (hS₁ : IsUnit S₁) (hS₂ : IsUnit S₂)
    {b₁ : n → ℝ} {b₂ : m → ℝ}
    (hb₁ : ∀ i, b₁ i ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2))
    (hb₂ : ∀ j, b₂ j ∈ Set.Ioo (-3 / 2 : ℝ) (-1 / 2)) :
    IsRightDefinite A₁ (S₁ * diagonal b₁ * S₁ᵀ) (-S₁ * S₁ᵀ)
      A₂ (S₂ * diagonal b₂ * S₂ᵀ) (S₂ * S₂ᵀ) :=
  isRightDefinite_similarity_diagonal hA₁ hA₂ hS₁ hS₂ fun i j ↦
    by linarith [(hb₁ i).2, (hb₂ j).2]

end SignFlipsAndNumerics

/-! ### 2. Subproblem fixed points and Lemma 4 -/

section FixedPoints

variable {n m : Type*}

/-- A pair `(u, v)` is a subproblem fixed point when `u` solves the left generalized pencil
`(subprobLeftMat, subprobLeftMetric)` and `v` solves the right generalized pencil
`(subprobRightMat, subprobRightMetric)` for some generalized eigenvalues `lam₁, lam₂`. -/
def IsTwoParamSubproblemFixedPoint [Fintype n] [Fintype m]
    (A₁ B₁ C₁ : Matrix n n ℝ) (A₂ B₂ C₂ : Matrix m m ℝ) (u : n → ℝ) (v : m → ℝ) : Prop :=
  (∃ lam₁ : ℝ, IsPencilEigenpair (subprobLeftMat A₁ C₁ A₂ C₂ v)
    (subprobLeftMetric B₁ C₁ B₂ C₂ v) lam₁ u) ∧
  (∃ lam₂ : ℝ, IsPencilEigenpair (subprobRightMat A₁ C₁ A₂ C₂ u)
    (subprobRightMetric B₁ C₁ B₂ C₂ u) lam₂ v)

/-- Unfolded definition of `IsTwoParamSubproblemFixedPoint`. -/
theorem isTwoParamSubproblemFixedPoint_def [Fintype n] [Fintype m]
    (A₁ B₁ C₁ : Matrix n n ℝ) (A₂ B₂ C₂ : Matrix m m ℝ) (u : n → ℝ) (v : m → ℝ) :
    IsTwoParamSubproblemFixedPoint A₁ B₁ C₁ A₂ B₂ C₂ u v =
      ((∃ lam₁ : ℝ, IsPencilEigenpair (subprobLeftMat A₁ C₁ A₂ C₂ v)
        (subprobLeftMetric B₁ C₁ B₂ C₂ v) lam₁ u) ∧
      (∃ lam₂ : ℝ, IsPencilEigenpair (subprobRightMat A₁ C₁ A₂ C₂ u)
        (subprobRightMetric B₁ C₁ B₂ C₂ u) lam₂ v)) := rfl

/-- Characterization of `IsTwoParamSubproblemFixedPoint`. -/
@[simp, grind =]
theorem isTwoParamSubproblemFixedPoint_iff [Fintype n] [Fintype m]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ} {u : n → ℝ} {v : m → ℝ} :
    IsTwoParamSubproblemFixedPoint A₁ B₁ C₁ A₂ B₂ C₂ u v ↔
      (∃ lam₁ : ℝ, IsPencilEigenpair (subprobLeftMat A₁ C₁ A₂ C₂ v)
        (subprobLeftMetric B₁ C₁ B₂ C₂ v) lam₁ u) ∧
      (∃ lam₂ : ℝ, IsPencilEigenpair (subprobRightMat A₁ C₁ A₂ C₂ u)
        (subprobRightMetric B₁ C₁ B₂ C₂ u) lam₂ v) := Iff.rfl

/-- `(u, v, lam, mu)` is a fixed point of the alternating subproblem iteration at index `(i, j)`
when `(lamR, v)` solves the right subproblem at the `j`-th smallest generalized eigenvalue `lamR`,
`(lam, u)` solves the left subproblem at the `i`-th smallest generalized eigenvalue `lam`, and
`mu = -(quadForm A₂ v + lam * quadForm B₂ v) / quadForm C₂ v`. -/
def IsAlgoFixedPointAt [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (A₁ B₁ C₁ : Matrix n n ℝ) (A₂ B₂ C₂ : Matrix m m ℝ)
    (i : Fin (Fintype.card n)) (j : Fin (Fintype.card m))
    (u : n → ℝ) (v : m → ℝ) (lam mu : ℝ) : Prop :=
  ∃ (hP₁ : (subprobLeftMat A₁ C₁ A₂ C₂ v).IsHermitian)
    (hP₂ : (subprobRightMat A₁ C₁ A₂ C₂ u).IsHermitian) (lamR : ℝ),
    (subprobLeftMetric B₁ C₁ B₂ C₂ v).PosDef ∧ (subprobRightMetric B₁ C₁ B₂ C₂ u).PosDef ∧
    quadForm C₂ v ≠ 0 ∧
    IsPencilEigenpair (subprobRightMat A₁ C₁ A₂ C₂ u) (subprobRightMetric B₁ C₁ B₂ C₂ u) lamR v ∧
    (isHermitian_pencilNormalized hP₂ (subprobRightMetric B₁ C₁ B₂ C₂ u) 1).eigenvaluesInc j =
      lamR ∧
    IsPencilEigenpair (subprobLeftMat A₁ C₁ A₂ C₂ v) (subprobLeftMetric B₁ C₁ B₂ C₂ v) lam u ∧
    (isHermitian_pencilNormalized hP₁ (subprobLeftMetric B₁ C₁ B₂ C₂ v) 1).eigenvaluesInc i =
      lam ∧ mu = -(quadForm A₂ v + lam * quadForm B₂ v) / quadForm C₂ v

/-- Unfolded definition of `IsAlgoFixedPointAt`. -/
theorem isAlgoFixedPointAt_def [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (A₁ B₁ C₁ : Matrix n n ℝ) (A₂ B₂ C₂ : Matrix m m ℝ)
    (i : Fin (Fintype.card n)) (j : Fin (Fintype.card m))
    (u : n → ℝ) (v : m → ℝ) (lam mu : ℝ) :
    IsAlgoFixedPointAt A₁ B₁ C₁ A₂ B₂ C₂ i j u v lam mu =
      (∃ (hP₁ : (subprobLeftMat A₁ C₁ A₂ C₂ v).IsHermitian)
        (hP₂ : (subprobRightMat A₁ C₁ A₂ C₂ u).IsHermitian) (lamR : ℝ),
        (subprobLeftMetric B₁ C₁ B₂ C₂ v).PosDef ∧ (subprobRightMetric B₁ C₁ B₂ C₂ u).PosDef ∧
        quadForm C₂ v ≠ 0 ∧ IsPencilEigenpair (subprobRightMat A₁ C₁ A₂ C₂ u)
          (subprobRightMetric B₁ C₁ B₂ C₂ u) lamR v ∧ (isHermitian_pencilNormalized hP₂
          (subprobRightMetric B₁ C₁ B₂ C₂ u) 1).eigenvaluesInc j = lamR ∧
        IsPencilEigenpair (subprobLeftMat A₁ C₁ A₂ C₂ v)
          (subprobLeftMetric B₁ C₁ B₂ C₂ v) lam u ∧ (isHermitian_pencilNormalized hP₁
          (subprobLeftMetric B₁ C₁ B₂ C₂ v) 1).eigenvaluesInc i = lam ∧
        mu = -(quadForm A₂ v + lam * quadForm B₂ v) / quadForm C₂ v) := rfl

/-- Characterization of `IsAlgoFixedPointAt`. -/
@[grind =]
theorem isAlgoFixedPointAt_iff [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    {i : Fin (Fintype.card n)} {j : Fin (Fintype.card m)}
    {u : n → ℝ} {v : m → ℝ} {lam mu : ℝ} :
    IsAlgoFixedPointAt A₁ B₁ C₁ A₂ B₂ C₂ i j u v lam mu ↔
      ∃ (hP₁ : (subprobLeftMat A₁ C₁ A₂ C₂ v).IsHermitian)
        (hP₂ : (subprobRightMat A₁ C₁ A₂ C₂ u).IsHermitian) (lamR : ℝ),
        (subprobLeftMetric B₁ C₁ B₂ C₂ v).PosDef ∧ (subprobRightMetric B₁ C₁ B₂ C₂ u).PosDef ∧
        quadForm C₂ v ≠ 0 ∧ IsPencilEigenpair (subprobRightMat A₁ C₁ A₂ C₂ u)
          (subprobRightMetric B₁ C₁ B₂ C₂ u) lamR v ∧ (isHermitian_pencilNormalized hP₂
          (subprobRightMetric B₁ C₁ B₂ C₂ u) 1).eigenvaluesInc j = lamR ∧
        IsPencilEigenpair (subprobLeftMat A₁ C₁ A₂ C₂ v)
          (subprobLeftMetric B₁ C₁ B₂ C₂ v) lam u ∧ (isHermitian_pencilNormalized hP₁
          (subprobLeftMetric B₁ C₁ B₂ C₂ v) 1).eigenvaluesInc i = lam ∧
        mu = -(quadForm A₂ v + lam * quadForm B₂ v) / quadForm C₂ v := Iff.rfl

/-- Simplification of `IsAlgoFixedPointAt` under `IsRightDefinite`. -/
theorem IsRightDefinite.isAlgoFixedPointAt_iff
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂)
    {i : Fin (Fintype.card n)} {j : Fin (Fintype.card m)}
    {u : n → ℝ} {v : m → ℝ} {lam mu : ℝ} :
    IsAlgoFixedPointAt A₁ B₁ C₁ A₂ B₂ C₂ i j u v lam mu ↔
      (∃ lamR : ℝ,
        IsPencilEigenpair (subprobRightMat A₁ C₁ A₂ C₂ u)
          (subprobRightMetric B₁ C₁ B₂ C₂ u) lamR v ∧
        (isHermitian_pencilNormalized
          (isHermitian_subprobRightMat A₁ C₁ hRD.isHermitian_A₂ hRD.isHermitian_C₂ u)
          (subprobRightMetric B₁ C₁ B₂ C₂ u) 1).eigenvaluesInc j = lamR) ∧
      IsPencilEigenpair (subprobLeftMat A₁ C₁ A₂ C₂ v)
        (subprobLeftMetric B₁ C₁ B₂ C₂ v) lam u ∧
      (isHermitian_pencilNormalized
        (isHermitian_subprobLeftMat A₂ C₂ hRD.isHermitian_A₁ hRD.isHermitian_C₁ v)
        (subprobLeftMetric B₁ C₁ B₂ C₂ v) 1).eigenvaluesInc i = lam ∧
      mu = -(quadForm A₂ v + lam * quadForm B₂ v) / quadForm C₂ v := by
  constructor
  · rintro ⟨_, _, lamR, _, _, _, hR_pair, hR_idx, hL_pair, hL_idx, hmu⟩
    exact ⟨⟨lamR, hR_pair, by simpa only [IsHermitian.eigenvaluesInc_congr rfl] using hR_idx⟩,
      hL_pair, by simpa only [IsHermitian.eigenvaluesInc_congr rfl] using hL_idx, hmu⟩
  · rintro ⟨⟨lamR, hR_pair, hR_idx⟩, hL_pair, hL_idx, hmu⟩
    exact ⟨isHermitian_subprobLeftMat A₂ C₂ hRD.isHermitian_A₁ hRD.isHermitian_C₁ v,
      isHermitian_subprobRightMat A₁ C₁ hRD.isHermitian_A₂ hRD.isHermitian_C₂ u, lamR,
      subprobLeftMetric_posDef hRD.isHermitian_B₁ hRD.isHermitian_C₁ hRD.posDef_kronecker
        hR_pair.ne_zero,
      subprobRightMetric_posDef hRD.isHermitian_B₂ hRD.isHermitian_C₂ hRD.posDef_kronecker
        hL_pair.ne_zero,
      by rw [quadForm_apply]; exact (hRD.C₂_dotProduct_mulVec_pos hR_pair.ne_zero).ne',
      hR_pair, hR_idx, hL_pair, hL_idx, hmu⟩

private lemma vecMulVec_ne_zero_of_ne_zero {p q : Type*} {u : p → ℝ} {v : q → ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) : vecMulVec u v ≠ 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hu
  obtain ⟨b, hb⟩ := Function.ne_iff.mp hv
  exact fun h ↦ mul_ne_zero ha hb
    (by simpa only [vecMulVec_apply, Matrix.zero_apply] using congr_fun₂ h a b)

/-- **Subproblem fixed-point equivalence**: under `IsRightDefinite`, if `(lam₁, u)` solves the left
subproblem pencil for `v` and `(lam₂, v)` solves the right subproblem pencil for `u`, then
`lam₁ = lam₂`, `lam₁` equals `twoParamRayleigh A₁ B₁ C₁ A₂ B₂ C₂ (vecMulVec u v)`, the two Rayleigh
quotient formulas for `mu` agree, `M₁(vecMulVec u v) + lam₁ • M₀(vecMulVec u v) = 0`, and
`(lam₁, mu, u, v)` is a two-parameter eigenpair. -/
theorem fixed_point_eigenvalues_eq_and_isTwoParamEigenpair [Fintype n] [Fintype m]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂)
    {lam₁ lam₂ : ℝ} {u : n → ℝ} {v : m → ℝ}
    (hL : IsPencilEigenpair (subprobLeftMat A₁ C₁ A₂ C₂ v)
      (subprobLeftMetric B₁ C₁ B₂ C₂ v) lam₁ u)
    (hR : IsPencilEigenpair (subprobRightMat A₁ C₁ A₂ C₂ u)
      (subprobRightMetric B₁ C₁ B₂ C₂ u) lam₂ v) :
    lam₁ = lam₂ ∧
      lam₁ = twoParamRayleigh A₁ B₁ C₁ A₂ B₂ C₂ (vecMulVec u v) ∧
      -(quadForm A₂ v + lam₁ * quadForm B₂ v) / quadForm C₂ v =
        -(quadForm A₁ u + lam₁ * quadForm B₁ u) / quadForm C₁ u ∧
      (vecMulVec u v ≠ 0 ∧
        twoParamM₁ A₁ C₁ A₂ C₂ (vecMulVec u v) +
          lam₁ • twoParamM₀ B₁ C₁ B₂ C₂ (vecMulVec u v) = 0) ∧
      IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam₁
        (-(quadForm A₂ v + lam₁ * quadForm B₂ v) / quadForm C₂ v) u v := by
  have hu := hL.ne_zero; have hv := hR.ne_zero
  have hQ₁ := subprobLeftMetric_posDef hRD.isHermitian_B₁ hRD.isHermitian_C₁
    hRD.posDef_kronecker hv
  have hQ₂ := subprobRightMetric_posDef hRD.isHermitian_B₂ hRD.isHermitian_C₂
    hRD.posDef_kronecker hu
  have hlam₁_ray : lam₁ = twoParamRayleigh A₁ B₁ C₁ A₂ B₂ C₂ (vecMulVec u v) := by
    rw [twoParamRayleigh_vecMulVec_left]
    simpa only [quadForm_apply] using hL.eq_rayleigh_div_of_posDef hQ₁
  have hlam₂_ray : lam₂ = twoParamRayleigh A₁ B₁ C₁ A₂ B₂ C₂ (vecMulVec u v) := by
    rw [twoParamRayleigh_vecMulVec_right]
    simpa only [quadForm_apply] using hR.eq_rayleigh_div_of_posDef hQ₂
  have hlam_eq : lam₁ = lam₂ := hlam₁_ray.trans hlam₂_ray.symm
  have hC₁_neg : quadForm C₁ u < 0 := by
    have hpos := hRD.neg_C₁_dotProduct_mulVec_pos hu
    rw [neg_mulVec, dotProduct_neg, ← quadForm_apply] at hpos; linarith
  have hC₂_pos : 0 < quadForm C₂ v := by rw [quadForm_apply]; exact hRD.C₂_dotProduct_mulVec_pos hv
  have hdotL : quadForm C₂ v * quadForm A₁ u - quadForm A₂ v * quadForm C₁ u =
      lam₁ * (quadForm B₂ v * quadForm C₁ u - quadForm C₂ v * quadForm B₁ u) := by
    simpa only [subprobLeftMat_apply, subprobLeftMetric_apply, sub_mulVec, smul_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, ← quadForm_apply] using
      congrArg (dotProduct u) hL.mulVec_eq
  have hmu_eq : -(quadForm A₂ v + lam₁ * quadForm B₂ v) / quadForm C₂ v =
      -(quadForm A₁ u + lam₁ * quadForm B₁ u) / quadForm C₁ u := by
    rw [div_eq_div_iff hC₂_pos.ne' hC₁_neg.ne]; linarith
  set mu := -(quadForm A₂ v + lam₁ * quadForm B₂ v) / quadForm C₂ v
  have hmu_left : quadForm A₂ v + lam₁ * quadForm B₂ v = -(mu * quadForm C₂ v) := by
    dsimp only [mu]; rw [neg_div, neg_mul, neg_neg, div_mul_cancel₀ _ hC₂_pos.ne']
  have hmu_right : quadForm A₁ u + lam₁ * quadForm B₁ u = -(mu * quadForm C₁ u) := by
    rw [hmu_eq, neg_div, neg_mul, neg_neg, div_mul_cancel₀ _ hC₁_neg.ne]
  have heq₁ : (A₁ + lam₁ • B₁ + mu • C₁) *ᵥ u = 0 := by
    have hL' := hL.mulVec_eq
    rw [subprobLeftMat_apply, subprobLeftMetric_apply, sub_mulVec, sub_mulVec, smul_mulVec,
      smul_mulVec, smul_mulVec, smul_mulVec, smul_sub, smul_smul, smul_smul] at hL'
    have hsc : quadForm C₂ v • ((A₁ + lam₁ • B₁ + mu • C₁) *ᵥ u) = 0 := by
      rw [add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, smul_add, smul_add, smul_smul,
        smul_smul]
      ext i; have hi := congrFun hL' i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      linarith [congrArg (fun t ↦ t * (C₁ *ᵥ u) i) hmu_left]
    exact (smul_eq_zero.mp hsc).resolve_left hC₂_pos.ne'
  have heq₂ : (A₂ + lam₁ • B₂ + mu • C₂) *ᵥ v = 0 := by
    have hR' := hR.mulVec_eq
    rw [← hlam_eq, subprobRightMat_apply, subprobRightMetric_apply, sub_mulVec, sub_mulVec,
      smul_mulVec, smul_mulVec, smul_mulVec, smul_mulVec, smul_sub, smul_smul, smul_smul] at hR'
    have hsc : (-quadForm C₁ u) • ((A₂ + lam₁ • B₂ + mu • C₂) *ᵥ v) = 0 := by
      rw [add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, smul_add, smul_add, smul_smul,
        smul_smul]
      ext j; have hj := congrFun hR' j
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
      linarith [congrArg (fun t ↦ t * (C₂ *ᵥ v) j) hmu_right]
    exact (smul_eq_zero.mp hsc).resolve_left (neg_pos.mpr hC₁_neg).ne'
  have hpair := isTwoParamEigenpair_real_iff.mpr ⟨hu, hv, heq₁, heq₂⟩
  exact ⟨hlam_eq, hlam₁_ray, hmu_eq,
    ⟨vecMulVec_ne_zero_of_ne_zero hu hv,
      (isTwoParamEigenpair_implies_twoParamM₁_twoParamM₂ hpair).1⟩, hpair⟩

end FixedPoints

end Papers.arxiv_2008_03385
