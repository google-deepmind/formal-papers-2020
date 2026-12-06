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

public import Papers.arxiv_2008_03385.AlternatingAlgorithm
public import Papers.arxiv_2008_03385.TensorEigenspace

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Extremal Rayleigh-Ritz Bounds and Tensor-Pencil Simplicity

Rayleigh-Ritz extremal inequalities for symmetric positive-definite matrix pencils, negation
duality between minimal index `(0, 0)` and maximal index `((0 : Fin _).rev, (0 : Fin _).rev)`,
and equivalence between 1D kernel of the generalized tensor pencil `X ↦ M₁(X) + lam • M₀(X)` and
1D kernels of the individual parameter pencils at extremal indices in `arXiv:2008.03385v2`
Section 2.4 (`main.tex:519-521, 552-596`), formalized under standard Lean axioms.

## Main declarations

* `eigenvaluesInc_zero_le_rayleigh`, `rayleigh_le_eigenvaluesInc_rev_zero`: Rayleigh-Ritz lower and
  upper bounds for symmetric positive-definite pencils.
* `twoParamM₁Lin`, `twoParamM₁Lin_apply`: linear-map wrapper for `X ↦ M₁(X) + lam • M₀(X)`.
* `twoParamM₁_simple_iff_pencil_simple_of_extremal`: equivalence between tensor-pencil simplicity
  and sub-pencil simplicity at extremal indices `(0, 0)` and `((0 : Fin _).rev, (0 : Fin _).rev)`.
* `isRightDefinite_neg_A`, `isTwoParamEigenpair_neg_A_iff`, `hasTwoParamIndex_neg_A_iff`,
  `twoParamM₁Lin_neg_A_ker`, `isAlternatingSeq_neg_A_iff`: negation duality `(-A₁, -A₂)` exchanging
  minimal and maximal indices.
* `isAlternatingSeq_smul_pos_iff`, `isPencilEigenpair_subprob_of_isTwoParamEigenpair`: positive
  rescaling invariance of `IsAlternatingSeq` and induced subproblem eigenpairs.

## Source correspondence

Corresponds to `arXiv:2008.03385v2` (`main.tex`) Section 2.4 (Theorem 12,
`main.tex:519-521, 552-596`).
-/

public section

namespace Papers.arxiv_2008_03385

open Matrix
open scoped InnerProductSpace MatrixOrder

/-! ### 1. Rayleigh-Ritz extremal inequalities -/

section RayleighRitz

private lemma isHermitian_eigenvalues_ge_eigenvaluesInc_zero
    {p : Type*} [Fintype p] [DecidableEq p] [Nonempty p]
    {H : Matrix p p ℝ} (hH : H.IsHermitian) (r : p) :
    hH.eigenvaluesInc 0 ≤ hH.eigenvalues r := by
  let e : Fin (Fintype.card p) ≃ p := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card p))
  let k : Fin (Fintype.card p) := (e.symm r).rev
  have h0_le : (0 : Fin (Fintype.card p)) ≤ k := Fin.zero_le k
  have hmono := hH.eigenvaluesInc_mono h0_le
  have hk_val : hH.eigenvaluesInc k = hH.eigenvalues r := by
    rw [IsHermitian.eigenvaluesInc_def, Fin.rev_rev, ← hH.eigenvalues_apply_equivOfCardEq,
      Equiv.apply_symm_apply]
  rwa [hk_val] at hmono

private lemma quadForm_ge_eigenvaluesInc_zero_mul_dotProduct
    {p : Type*} [Fintype p] [DecidableEq p] [Nonempty p]
    {H : Matrix p p ℝ} (hH : H.IsHermitian) (x : p → ℝ) :
    hH.eigenvaluesInc 0 * (x ⬝ᵥ x) ≤ quadForm H x := by
  let b := hH.eigenvectorBasis
  let xL : EuclideanSpace ℝ p := WithLp.toLp 2 x
  have hexp : xL = ∑ r : p, ⟪b r, xL⟫_ℝ • b r := (b.sum_repr' xL).symm
  have hx_eq : x = ∑ r : p, ⟪b r, xL⟫_ℝ • (b r).ofLp := by
    have h := congrArg WithLp.ofLp hexp
    simpa only [xL, WithLp.ofLp_sum, WithLp.ofLp_smul] using h
  have horth : ∀ r s : p, (b r).ofLp ⬝ᵥ (b s).ofLp = if r = s then 1 else 0 := fun r s ↦ by
    have h := orthonormal_iff_ite.mp b.orthonormal r s
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] using h
  have hnorm : x ⬝ᵥ x = ∑ r : p, ⟪b r, xL⟫_ℝ ^ 2 := by
    nth_rewrite 1 [hx_eq]; nth_rewrite 1 [hx_eq]
    simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul, horth]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_eq_single r
      (fun s _ hrs ↦ by simp [hrs])
      (fun hr ↦ absurd (Finset.mem_univ r) hr)]
    simp only [↓reduceIte, mul_one, sq]
  have hHx : H *ᵥ x = ∑ r : p, (hH.eigenvalues r * ⟪b r, xL⟫_ℝ) • (b r).ofLp := by
    rw [hx_eq, mulVec_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mulVec_smul, hH.mulVec_eigenvectorBasis r, smul_smul, mul_comm]
  have hquad : quadForm H x = ∑ r : p, hH.eigenvalues r * ⟪b r, xL⟫_ℝ ^ 2 := by
    rw [quadForm_apply]
    nth_rewrite 1 [hx_eq]
    rw [hHx]
    simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul, horth]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_eq_single r
      (fun s _ hrs ↦ by simp [hrs])
      (fun hr ↦ absurd (Finset.mem_univ r) hr)]
    simp only [↓reduceIte, mul_one]; ring
  rw [hnorm, hquad, Finset.mul_sum]
  exact Finset.sum_le_sum fun r _ ↦
    mul_le_mul_of_nonneg_right (isHermitian_eigenvalues_ge_eigenvaluesInc_zero hH r) (sq_nonneg _)

/-- **Rayleigh-Ritz minimum principle for symmetric positive-definite pencils**: for symmetric `P`,
positive-definite `Q`, `[Nonempty p]`, and any `w ≠ 0`, the minimal generalized eigenvalue satisfies
`(isHermitian_pencilNormalized hP Q 1).eigenvaluesInc 0 ≤ quadForm P w / quadForm Q w`. -/
theorem eigenvaluesInc_zero_le_rayleigh
    {p : Type*} [Fintype p] [DecidableEq p] [Nonempty p]
    {P Q : Matrix p p ℝ} (hP : P.IsHermitian) (hQ : Q.PosDef) {w : p → ℝ} (hw : w ≠ 0) :
    (isHermitian_pencilNormalized hP Q (1 : Matrix p p ℝ)).eigenvaluesInc 0 ≤
      quadForm P w / quadForm Q w := by
  let S : Matrix p p ℝ := CFC.sqrt Q
  obtain ⟨hS_pd, hS_det⟩ := hQ.posDef_cfcSqrt
  let R : Matrix p p ℝ := S⁻¹
  have hRS : R * S = 1 := Matrix.nonsing_inv_mul S hS_det
  have hS_tr : Sᵀ = S := by simpa only [conjTranspose_eq_transpose_of_trivial] using hS_pd.1.eq
  have hR_tr : Rᵀ = R := by
    have hSRt : S * Rᵀ = 1 := by
      calc S * Rᵀ = Sᵀ * Rᵀ := by rw [hS_tr]
        _ = (R * S)ᵀ := (transpose_mul R S).symm
        _ = 1 := by rw [hRS, transpose_one]
    calc Rᵀ = (R * S) * Rᵀ := by rw [hRS, Matrix.one_mul]
      _ = R * (S * Rᵀ) := Matrix.mul_assoc R S Rᵀ
      _ = R := by rw [hSRt, Matrix.mul_one]
  let x : p → ℝ := S *ᵥ w
  have hRx : R *ᵥ x = w := by dsimp only [x]; rw [mulVec_mulVec, hRS, one_mulVec]
  have hS_sq : S * S = Q := CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg
  have hQw_pos : 0 < quadForm Q w := by
    simpa only [quadForm_apply, star_trivial] using hQ.dotProduct_mulVec_pos hw
  have hxx : x ⬝ᵥ x = quadForm Q w := by
    calc x ⬝ᵥ x = (S *ᵥ w) ⬝ᵥ (S *ᵥ w) := rfl
      _ = w ⬝ᵥ (Sᵀ *ᵥ (S *ᵥ w)) := by rw [← vecMul_transpose, dotProduct_mulVec]
      _ = w ⬝ᵥ ((S * S) *ᵥ w) := by rw [hS_tr, mulVec_mulVec]
      _ = quadForm Q w := by rw [hS_sq, quadForm_apply]
  have hHx : quadForm (pencilNormalized P Q (1 : Matrix p p ℝ)) x = quadForm P w := by
    calc quadForm (pencilNormalized P Q (1 : Matrix p p ℝ)) x
        = x ⬝ᵥ ((R * P * R) *ᵥ x) := by rw [quadForm_apply, pencilNormalized_one]
      _ = x ⬝ᵥ (R *ᵥ (P *ᵥ (R *ᵥ x))) := by simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = x ⬝ᵥ (Rᵀ *ᵥ (P *ᵥ (R *ᵥ x))) := by rw [hR_tr]
      _ = (R *ᵥ x) ⬝ᵥ (P *ᵥ (R *ᵥ x)) := by rw [dotProduct_mulVec, vecMul_transpose]
      _ = quadForm P w := by rw [hRx, quadForm_apply]
  have hineq := quadForm_ge_eigenvaluesInc_zero_mul_dotProduct
    (isHermitian_pencilNormalized hP Q (1 : Matrix p p ℝ)) x
  rw [hxx, hHx] at hineq
  exact (le_div_iff₀ hQw_pos).mpr hineq

/-- **Rayleigh-Ritz maximum principle for symmetric positive-definite pencils**: for symmetric `P`,
positive-definite `Q`, `[Nonempty p]`, and any `w ≠ 0`, the maximal generalized eigenvalue satisfies
`quadForm P w / quadForm Q w ≤
  (isHermitian_pencilNormalized hP Q 1).eigenvaluesInc (0 : Fin _).rev`. -/
theorem rayleigh_le_eigenvaluesInc_rev_zero
    {p : Type*} [Fintype p] [DecidableEq p] [Nonempty p]
    {P Q : Matrix p p ℝ} (hP : P.IsHermitian) (hQ : Q.PosDef) {w : p → ℝ} (hw : w ≠ 0) :
    quadForm P w / quadForm Q w ≤
      (isHermitian_pencilNormalized hP Q (1 : Matrix p p ℝ)).eigenvaluesInc
        (0 : Fin (Fintype.card p)).rev := by
  have hmin := eigenvaluesInc_zero_le_rayleigh hP.neg hQ hw
  have hnegP : pencilNormalized (-P) Q (1 : Matrix p p ℝ) =
      -(pencilNormalized P Q (1 : Matrix p p ℝ)) := by
    simp only [pencilNormalized_one, Matrix.mul_neg, Matrix.neg_mul]
  have hH := isHermitian_pencilNormalized hP Q (1 : Matrix p p ℝ)
  rw [IsHermitian.eigenvaluesInc_congr hnegP _ hH.neg, hH.eigenvaluesInc_neg 0] at hmin
  have hq : quadForm (-P) w = -quadForm P w := by
    simp only [quadForm_apply, neg_mulVec, dotProduct_neg]
  rw [hq, neg_div] at hmin
  linarith

end RayleighRitz

/-! ### 2. Negation duality and positive-scaling invariance -/

section DualityAndScaling

/-- Linear map `X ↦ twoParamM₁ A₁ C₁ A₂ C₂ X + lam • twoParamM₀ B₁ C₁ B₂ C₂ X` on
`Matrix n m ℝ`. -/
def twoParamM₁Lin {n m : Type*} [Fintype n] [Fintype m]
    (A₁ B₁ C₁ : Matrix n n ℝ) (A₂ B₂ C₂ : Matrix m m ℝ) (lam : ℝ) :
    Matrix n m ℝ →ₗ[ℝ] Matrix n m ℝ where
  toFun X := twoParamM₁ A₁ C₁ A₂ C₂ X + lam • twoParamM₀ B₁ C₁ B₂ C₂ X
  map_add' X Y := by rw [twoParamM₁_add, twoParamM₀_add, smul_add]; abel
  map_smul' c X := by
    rw [twoParamM₁_smul, twoParamM₀_smul, RingHom.id_apply, smul_comm lam c, ← smul_add]

/-- Evaluation of `twoParamM₁Lin`. -/
@[simp]
theorem twoParamM₁Lin_apply {n m : Type*} [Fintype n] [Fintype m]
    (A₁ B₁ C₁ : Matrix n n ℝ) (A₂ B₂ C₂ : Matrix m m ℝ) (lam : ℝ) (X : Matrix n m ℝ) :
    twoParamM₁Lin A₁ B₁ C₁ A₂ B₂ C₂ lam X =
      twoParamM₁ A₁ C₁ A₂ C₂ X + lam • twoParamM₀ B₁ C₁ B₂ C₂ X := by rfl

/-- Negating `(A₁, A₂)` preserves `IsRightDefinite`. -/
theorem isRightDefinite_neg_A
    {n m : Type*}
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂) :
    IsRightDefinite (-A₁) B₁ C₁ (-A₂) B₂ C₂ :=
  ⟨hRD.isHermitian_A₁.neg, hRD.isHermitian_B₁, hRD.isHermitian_A₂.neg, hRD.isHermitian_B₂,
    hRD.posDef_neg_C₁, hRD.posDef_C₂, hRD.posDef_kronecker⟩

/-- Negating `(A₁, A₂)` negates two-parameter eigenvalues while preserving eigenvectors. -/
theorem isTwoParamEigenpair_neg_A_iff
    {n m : Type*} [Fintype n] [Fintype m]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    {lam mu : ℝ} {u : n → ℝ} {v : m → ℝ} :
    IsTwoParamEigenpair (-A₁) B₁ C₁ (-A₂) B₂ C₂ (-lam) (-mu) u v ↔
      IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam mu u v := by
  rw [isTwoParamEigenpair_real_iff, isTwoParamEigenpair_real_iff]
  have h1 : (-A₁ + (-lam) • B₁ + (-mu) • C₁) = -(A₁ + lam • B₁ + mu • C₁) := by
    simp only [neg_smul]; abel
  have h2 : (-A₂ + (-lam) • B₂ + (-mu) • C₂) = -(A₂ + lam • B₂ + mu • C₂) := by
    simp only [neg_smul]; abel
  rw [h1, h2, neg_mulVec, neg_mulVec, neg_eq_zero, neg_eq_zero]

/-- Negating `(A₁, A₂)` reverses eigenvalue indices `(i, j) ↔ (i.rev, j.rev)` and negates
`(lam, mu)`. -/
theorem hasTwoParamIndex_neg_A_iff
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂)
    {i : Fin (Fintype.card n)} {j : Fin (Fintype.card m)} {lam mu : ℝ} :
    HasTwoParamIndex (-A₁) B₁ C₁ (-A₂) B₂ C₂ i.rev j.rev (-lam) (-mu) ↔
      HasTwoParamIndex A₁ B₁ C₁ A₂ B₂ C₂ i j lam mu := by
  have hRD' := isRightDefinite_neg_A hRD
  rw [hRD'.hasTwoParamIndex_iff, hRD.hasTwoParamIndex_iff]
  have h1 : (-A₁ + (-lam) • B₁ + (-mu) • C₁) = -(A₁ + lam • B₁ + mu • C₁) := by
    simp only [neg_smul]; abel
  have h2 : (-A₂ + (-lam) • B₂ + (-mu) • C₂) = -(A₂ + lam • B₂ + mu • C₂) := by
    simp only [neg_smul]; abel
  have hH₁ := hRD.isHermitian_add_smul_left lam mu
  have hH₂ := hRD.isHermitian_add_smul_right lam mu
  rw [IsHermitian.eigenvaluesInc_congr h1 _ hH₁.neg, hH₁.eigenvaluesInc_neg, Fin.rev_rev,
    neg_eq_zero, IsHermitian.eigenvaluesInc_congr h2 _ hH₂.neg, hH₂.eigenvaluesInc_neg,
    Fin.rev_rev, neg_eq_zero]

/-- Negating `(A₁, A₂)` and `lam` leaves `LinearMap.ker (twoParamM₁Lin ...)` invariant. -/
theorem twoParamM₁Lin_neg_A_ker
    {n m : Type*} [Fintype n] [Fintype m]
    (A₁ B₁ C₁ : Matrix n n ℝ) (A₂ B₂ C₂ : Matrix m m ℝ) (lam : ℝ) :
    LinearMap.ker (twoParamM₁Lin (-A₁) B₁ C₁ (-A₂) B₂ C₂ (-lam)) =
      LinearMap.ker (twoParamM₁Lin A₁ B₁ C₁ A₂ B₂ C₂ lam) := by
  ext X
  simp only [LinearMap.mem_ker, twoParamM₁Lin_apply]
  have heq : twoParamM₁ (-A₁) C₁ (-A₂) C₂ X + (-lam) • twoParamM₀ B₁ C₁ B₂ C₂ X =
      -(twoParamM₁ A₁ C₁ A₂ C₂ X + lam • twoParamM₀ B₁ C₁ B₂ C₂ X) := by
    simp only [twoParamM₁_apply, twoParamM₀_apply, Matrix.neg_mul, transpose_neg, Matrix.mul_neg,
      neg_smul]
    abel
  rw [heq, neg_eq_zero]

private lemma isPencilEigenpair_neg_left_iff
    {p : Type*} [Fintype p] {P Q : Matrix p p ℝ} {r : ℝ} {w : p → ℝ} :
    IsPencilEigenpair (-P) Q (-r) w ↔ IsPencilEigenpair P Q r w := by
  rw [isPencilEigenpair_iff, isPencilEigenpair_iff, neg_mulVec, neg_smul, neg_inj]

private lemma pencilNormalized_eigenvaluesInc_neg_left
    {p : Type*} [Fintype p] [DecidableEq p] {P Q P' : Matrix p p ℝ}
    (hP : P.IsHermitian) (hP' : P'.IsHermitian) (heq : P' = -P)
    (idx : Fin (Fintype.card p)) :
    (isHermitian_pencilNormalized hP' Q (1 : Matrix p p ℝ)).eigenvaluesInc idx.rev =
      -(isHermitian_pencilNormalized hP Q (1 : Matrix p p ℝ)).eigenvaluesInc idx := by
  have hPN : pencilNormalized P' Q (1 : Matrix p p ℝ) =
      -pencilNormalized P Q (1 : Matrix p p ℝ) := by
    rw [heq]; simp only [pencilNormalized_one, Matrix.mul_neg, Matrix.neg_mul]
  have hH := isHermitian_pencilNormalized hP Q (1 : Matrix p p ℝ)
  rw [IsHermitian.eigenvaluesInc_congr hPN _ hH.neg, hH.eigenvaluesInc_neg, Fin.rev_rev]

/-- Negating `(A₁, A₂)` transforms alternating sequences at `(i, j)` with `(u, v, lam)` into
alternating sequences at `(i.rev, j.rev)` with `(u, v, -lam)`. -/
theorem isAlternatingSeq_neg_A_iff
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂)
    {i : Fin (Fintype.card n)} {j : Fin (Fintype.card m)}
    {u : ℕ → n → ℝ} {v : ℕ → m → ℝ} {lam : ℕ → ℝ} :
    IsAlternatingSeq (-A₁) B₁ C₁ (-A₂) B₂ C₂ i.rev j.rev u v (fun k ↦ -lam k) ↔
      IsAlternatingSeq A₁ B₁ C₁ A₂ B₂ C₂ i j u v lam := by
  have hRD' := isRightDefinite_neg_A hRD
  rw [hRD'.isAlternatingSeq_iff, hRD.isAlternatingSeq_iff]
  have hPL : ∀ w : m → ℝ, subprobLeftMat (-A₁) C₁ (-A₂) C₂ w = -subprobLeftMat A₁ C₁ A₂ C₂ w :=
    fun w ↦ by
      simp only [subprobLeftMat_apply, quadForm_apply, neg_mulVec, dotProduct_neg,
        smul_neg, neg_smul]
      abel
  have hPR : ∀ w : n → ℝ, subprobRightMat (-A₁) C₁ (-A₂) C₂ w = -subprobRightMat A₁ C₁ A₂ C₂ w :=
    fun w ↦ by
      simp only [subprobRightMat_apply, quadForm_apply, neg_mulVec, dotProduct_neg,
        smul_neg, neg_smul]
      abel
  refine and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  constructor
  · rintro ⟨⟨lamR', hR_pair', hR_idx'⟩, hL_pair', hL_idx'⟩
    have hR_pair : IsPencilEigenpair (subprobRightMat A₁ C₁ A₂ C₂ (u k))
        (subprobRightMetric B₁ C₁ B₂ C₂ (u k)) (-lamR') (v (k + 1)) := by
      rw [← isPencilEigenpair_neg_left_iff, neg_neg, ← hPR]; exact hR_pair'
    have hR_idx : (isHermitian_pencilNormalized
        (isHermitian_subprobRightMat A₁ C₁ hRD.isHermitian_A₂ hRD.isHermitian_C₂ (u k))
        (subprobRightMetric B₁ C₁ B₂ C₂ (u k)) 1).eigenvaluesInc j = -lamR' := by
      have h := pencilNormalized_eigenvaluesInc_neg_left
        (isHermitian_subprobRightMat A₁ C₁ hRD.isHermitian_A₂ hRD.isHermitian_C₂ (u k))
        (isHermitian_subprobRightMat (-A₁) C₁ hRD'.isHermitian_A₂ hRD'.isHermitian_C₂ (u k))
        (hPR (u k)) (Q := subprobRightMetric B₁ C₁ B₂ C₂ (u k)) j
      linarith
    have hL_pair : IsPencilEigenpair (subprobLeftMat A₁ C₁ A₂ C₂ (v (k + 1)))
        (subprobLeftMetric B₁ C₁ B₂ C₂ (v (k + 1))) (lam (k + 1)) (u (k + 1)) := by
      rw [← isPencilEigenpair_neg_left_iff, ← hPL]; exact hL_pair'
    have hL_idx : (isHermitian_pencilNormalized
        (isHermitian_subprobLeftMat A₂ C₂ hRD.isHermitian_A₁ hRD.isHermitian_C₁ (v (k + 1)))
        (subprobLeftMetric B₁ C₁ B₂ C₂ (v (k + 1))) 1).eigenvaluesInc i = lam (k + 1) := by
      have h := pencilNormalized_eigenvaluesInc_neg_left
        (isHermitian_subprobLeftMat A₂ C₂ hRD.isHermitian_A₁ hRD.isHermitian_C₁ (v (k + 1)))
        (isHermitian_subprobLeftMat (-A₂) C₂ hRD'.isHermitian_A₁ hRD'.isHermitian_C₁ (v (k + 1)))
        (hPL (v (k + 1))) (Q := subprobLeftMetric B₁ C₁ B₂ C₂ (v (k + 1))) i
      linarith
    exact ⟨⟨-lamR', hR_pair, hR_idx⟩, hL_pair, hL_idx⟩
  · rintro ⟨⟨lamR, hR_pair, hR_idx⟩, hL_pair, hL_idx⟩
    have hR_pair' : IsPencilEigenpair (subprobRightMat (-A₁) C₁ (-A₂) C₂ (u k))
        (subprobRightMetric B₁ C₁ B₂ C₂ (u k)) (-lamR) (v (k + 1)) := by
      rw [hPR, isPencilEigenpair_neg_left_iff]; exact hR_pair
    have hR_idx' : (isHermitian_pencilNormalized
        (isHermitian_subprobRightMat (-A₁) C₁ hRD'.isHermitian_A₂ hRD'.isHermitian_C₂ (u k))
        (subprobRightMetric B₁ C₁ B₂ C₂ (u k)) 1).eigenvaluesInc j.rev = -lamR := by
      have h := pencilNormalized_eigenvaluesInc_neg_left
        (isHermitian_subprobRightMat A₁ C₁ hRD.isHermitian_A₂ hRD.isHermitian_C₂ (u k))
        (isHermitian_subprobRightMat (-A₁) C₁ hRD'.isHermitian_A₂ hRD'.isHermitian_C₂ (u k))
        (hPR (u k)) (Q := subprobRightMetric B₁ C₁ B₂ C₂ (u k)) j
      linarith
    have hL_pair' : IsPencilEigenpair (subprobLeftMat (-A₁) C₁ (-A₂) C₂ (v (k + 1)))
        (subprobLeftMetric B₁ C₁ B₂ C₂ (v (k + 1))) (-lam (k + 1)) (u (k + 1)) := by
      rw [hPL, isPencilEigenpair_neg_left_iff]; exact hL_pair
    have hL_idx' : (isHermitian_pencilNormalized
        (isHermitian_subprobLeftMat (-A₂) C₂ hRD'.isHermitian_A₁ hRD'.isHermitian_C₁ (v (k + 1)))
        (subprobLeftMetric B₁ C₁ B₂ C₂ (v (k + 1))) 1).eigenvaluesInc i.rev = -lam (k + 1) := by
      have h := pencilNormalized_eigenvaluesInc_neg_left
        (isHermitian_subprobLeftMat A₂ C₂ hRD.isHermitian_A₁ hRD.isHermitian_C₁ (v (k + 1)))
        (isHermitian_subprobLeftMat (-A₂) C₂ hRD'.isHermitian_A₁ hRD'.isHermitian_C₁ (v (k + 1)))
        (hPL (v (k + 1))) (Q := subprobLeftMetric B₁ C₁ B₂ C₂ (v (k + 1))) i
      linarith
    exact ⟨⟨-lamR, hR_pair', hR_idx'⟩, hL_pair', hL_idx'⟩

private lemma isPencilEigenpair_smul_pos_iff
    {p : Type*} [Fintype p] {P Q : Matrix p p ℝ} {r : ℝ} {w : p → ℝ}
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    IsPencilEigenpair (c • P) (c • Q) r (d • w) ↔ IsPencilEigenpair P Q r w := by
  rw [isPencilEigenpair_iff, isPencilEigenpair_iff, smul_ne_zero_iff, and_iff_right hd.ne']
  refine ⟨fun ⟨hw, heq⟩ ↦ ⟨hw, ?_⟩, fun ⟨hw, heq⟩ ↦ ⟨hw, ?_⟩⟩
  · have heq' : (c * d) • (P *ᵥ w) = (c * d) • (r • (Q *ᵥ w)) := by
      ext a; have ha := congrFun heq a
      simp only [smul_mulVec, mulVec_smul, Pi.smul_apply, smul_eq_mul] at ha ⊢; linarith
    exact smul_right_injective (p → ℝ) (mul_ne_zero hc.ne' hd.ne') heq'
  · ext a; have ha := congrFun heq a
    simp only [smul_mulVec, mulVec_smul, Pi.smul_apply, smul_eq_mul] at ha ⊢; rw [ha]; ring

private lemma pencilNormalized_eigenvaluesInc_smul_pos
    {p : Type*} [Fintype p] [DecidableEq p] {P Q P' Q' : Matrix p p ℝ}
    (hP : P.IsHermitian) (hQ : Q.PosDef) (hP' : P'.IsHermitian)
    {c : ℝ} (hc : 0 < c) (hPe : c • P = P') (hQe : c • Q = Q') (idx : Fin (Fintype.card p)) :
    (isHermitian_pencilNormalized hP' Q' (1 : Matrix p p ℝ)).eigenvaluesInc idx =
      (isHermitian_pencilNormalized hP Q (1 : Matrix p p ℝ)).eigenvaluesInc idx := by
  set r := (isHermitian_pencilNormalized hP Q (1 : Matrix p p ℝ)).eigenvaluesInc idx
  have hzero :=
    (pencilNormalized_eigenvaluesInc_eq_iff_sub_smul_eigenvaluesInc_eq_zero hP hQ r idx).mp rfl
  have hpos :=
    (eigenvaluesInc_smul_pos_eq_zero_iff (hP.sub (hQ.isHermitian.smul (IsSelfAdjoint.all r)))
      hc idx).mpr hzero
  have heq : c • (P - r • Q) = c • P - r • (c • Q) := by rw [smul_sub, smul_comm c r Q]
  have hQc : (c • Q).PosDef := hQ.smul hc
  have hPc : (c • P).IsHermitian := hP.smul (IsSelfAdjoint.all c)
  rw [IsHermitian.eigenvaluesInc_congr heq _
    (hPc.sub (hQc.isHermitian.smul (IsSelfAdjoint.all r)))] at hpos
  have hsmul := (pencilNormalized_eigenvaluesInc_eq_iff_sub_smul_eigenvaluesInc_eq_zero
    hPc hQc r idx).mpr hpos
  have hcongr := IsHermitian.eigenvaluesInc_congr
    (congrArg₂ (fun X Y ↦ pencilNormalized X Y (1 : Matrix p p ℝ)) hPe hQe)
    (isHermitian_pencilNormalized hPc (c • Q) (1 : Matrix p p ℝ))
    (isHermitian_pencilNormalized hP' Q' (1 : Matrix p p ℝ))
  exact (congrFun hcongr idx).symm.trans hsmul

/-- Positive scalar rescaling of iterates `(u k, v k)` leaves `IsAlternatingSeq` invariant. -/
theorem isAlternatingSeq_smul_pos_iff
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂)
    {i : Fin (Fintype.card n)} {j : Fin (Fintype.card m)}
    {u : ℕ → n → ℝ} {v : ℕ → m → ℝ} {lam : ℕ → ℝ}
    {α β : ℕ → ℝ} (hα : ∀ k, 0 < α k) (hβ : ∀ k, 0 < β k) :
    IsAlternatingSeq A₁ B₁ C₁ A₂ B₂ C₂ i j
      (fun k ↦ α k • u k) (fun k ↦ β k • v k) lam ↔
      IsAlternatingSeq A₁ B₁ C₁ A₂ B₂ C₂ i j u v lam := by
  rw [hRD.isAlternatingSeq_iff, hRD.isAlternatingSeq_iff]
  have hu0_iff : α 0 • u 0 ≠ 0 ↔ u 0 ≠ 0 := smul_ne_zero_iff.trans (and_iff_right (hα 0).ne')
  constructor
  · rintro ⟨hu0', hstep'⟩
    have hu0 : u 0 ≠ 0 := hu0_iff.mp hu0'
    have hu_ne : ∀ k : ℕ, u k ≠ 0 := fun k ↦ by
      induction k with
      | zero => exact hu0
      | succ k _ => exact (smul_ne_zero_iff.mp (hstep' k).2.1.ne_zero).2
    refine ⟨hu0, fun k ↦ ?_⟩
    obtain ⟨⟨lamR, hR_pair', hR_idx'⟩, hL_pair', hL_idx'⟩ := hstep' k
    have hv_ne : v (k + 1) ≠ 0 := (smul_ne_zero_iff.mp hR_pair'.ne_zero).2
    have hPR : α k ^ 2 • subprobRightMat A₁ C₁ A₂ C₂ (u k) =
        subprobRightMat A₁ C₁ A₂ C₂ (α k • u k) := by
      simp only [subprobRightMat_apply, quadForm_smul, smul_sub, smul_smul]
    have hQR : α k ^ 2 • subprobRightMetric B₁ C₁ B₂ C₂ (u k) =
        subprobRightMetric B₁ C₁ B₂ C₂ (α k • u k) := by
      simp only [subprobRightMetric_apply, quadForm_smul, smul_sub, smul_smul]
    have hPL : β (k + 1) ^ 2 • subprobLeftMat A₁ C₁ A₂ C₂ (v (k + 1)) =
        subprobLeftMat A₁ C₁ A₂ C₂ (β (k + 1) • v (k + 1)) := by
      simp only [subprobLeftMat_apply, quadForm_smul, smul_sub, smul_smul]
    have hQL : β (k + 1) ^ 2 • subprobLeftMetric B₁ C₁ B₂ C₂ (v (k + 1)) =
        subprobLeftMetric B₁ C₁ B₂ C₂ (β (k + 1) • v (k + 1)) := by
      simp only [subprobLeftMetric_apply, quadForm_smul, smul_sub, smul_smul]
    have hR_pair : IsPencilEigenpair (subprobRightMat A₁ C₁ A₂ C₂ (u k))
        (subprobRightMetric B₁ C₁ B₂ C₂ (u k)) lamR (v (k + 1)) := by
      rw [← isPencilEigenpair_smul_pos_iff (sq_pos_of_pos (hα k)) (hβ (k + 1)), hPR, hQR]
      exact hR_pair'
    have hL_pair : IsPencilEigenpair (subprobLeftMat A₁ C₁ A₂ C₂ (v (k + 1)))
        (subprobLeftMetric B₁ C₁ B₂ C₂ (v (k + 1))) (lam (k + 1)) (u (k + 1)) := by
      rw [← isPencilEigenpair_smul_pos_iff (sq_pos_of_pos (hβ (k + 1))) (hα (k + 1)), hPL, hQL]
      exact hL_pair'
    have hR_idx : (isHermitian_pencilNormalized
        (isHermitian_subprobRightMat A₁ C₁ hRD.isHermitian_A₂ hRD.isHermitian_C₂ (u k))
        (subprobRightMetric B₁ C₁ B₂ C₂ (u k)) 1).eigenvaluesInc j = lamR := by
      have h := pencilNormalized_eigenvaluesInc_smul_pos
        (isHermitian_subprobRightMat A₁ C₁ hRD.isHermitian_A₂ hRD.isHermitian_C₂ (u k))
        (subprobRightMetric_posDef hRD.isHermitian_B₂ hRD.isHermitian_C₂ hRD.posDef_kronecker
          (hu_ne k))
        (isHermitian_subprobRightMat A₁ C₁ hRD.isHermitian_A₂ hRD.isHermitian_C₂ (α k • u k))
        (sq_pos_of_pos (hα k)) hPR hQR j
      linarith
    have hL_idx : (isHermitian_pencilNormalized
        (isHermitian_subprobLeftMat A₂ C₂ hRD.isHermitian_A₁ hRD.isHermitian_C₁ (v (k + 1)))
        (subprobLeftMetric B₁ C₁ B₂ C₂ (v (k + 1))) 1).eigenvaluesInc i = lam (k + 1) := by
      have h := pencilNormalized_eigenvaluesInc_smul_pos
        (isHermitian_subprobLeftMat A₂ C₂ hRD.isHermitian_A₁ hRD.isHermitian_C₁ (v (k + 1)))
        (subprobLeftMetric_posDef hRD.isHermitian_B₁ hRD.isHermitian_C₁ hRD.posDef_kronecker hv_ne)
        (isHermitian_subprobLeftMat A₂ C₂ hRD.isHermitian_A₁ hRD.isHermitian_C₁
          (β (k + 1) • v (k + 1)))
        (sq_pos_of_pos (hβ (k + 1))) hPL hQL i
      linarith
    exact ⟨⟨lamR, hR_pair, hR_idx⟩, hL_pair, hL_idx⟩
  · rintro ⟨hu0, hstep⟩
    have hu_ne : ∀ k : ℕ, u k ≠ 0 := fun k ↦ by
      induction k with | zero => exact hu0 | succ k _ => exact (hstep k).2.1.ne_zero
    refine ⟨hu0_iff.mpr hu0, fun k ↦ ?_⟩
    obtain ⟨⟨lamR, hR_pair, hR_idx⟩, hL_pair, hL_idx⟩ := hstep k
    have hv_ne : v (k + 1) ≠ 0 := hR_pair.ne_zero
    have hPR : α k ^ 2 • subprobRightMat A₁ C₁ A₂ C₂ (u k) =
        subprobRightMat A₁ C₁ A₂ C₂ (α k • u k) := by
      simp only [subprobRightMat_apply, quadForm_smul, smul_sub, smul_smul]
    have hQR : α k ^ 2 • subprobRightMetric B₁ C₁ B₂ C₂ (u k) =
        subprobRightMetric B₁ C₁ B₂ C₂ (α k • u k) := by
      simp only [subprobRightMetric_apply, quadForm_smul, smul_sub, smul_smul]
    have hPL : β (k + 1) ^ 2 • subprobLeftMat A₁ C₁ A₂ C₂ (v (k + 1)) =
        subprobLeftMat A₁ C₁ A₂ C₂ (β (k + 1) • v (k + 1)) := by
      simp only [subprobLeftMat_apply, quadForm_smul, smul_sub, smul_smul]
    have hQL : β (k + 1) ^ 2 • subprobLeftMetric B₁ C₁ B₂ C₂ (v (k + 1)) =
        subprobLeftMetric B₁ C₁ B₂ C₂ (β (k + 1) • v (k + 1)) := by
      simp only [subprobLeftMetric_apply, quadForm_smul, smul_sub, smul_smul]
    have hR_pair' : IsPencilEigenpair (subprobRightMat A₁ C₁ A₂ C₂ (α k • u k))
        (subprobRightMetric B₁ C₁ B₂ C₂ (α k • u k)) lamR (β (k + 1) • v (k + 1)) := by
      rw [← hPR, ← hQR, isPencilEigenpair_smul_pos_iff (sq_pos_of_pos (hα k)) (hβ (k + 1))]
      exact hR_pair
    have hL_pair' : IsPencilEigenpair (subprobLeftMat A₁ C₁ A₂ C₂ (β (k + 1) • v (k + 1)))
        (subprobLeftMetric B₁ C₁ B₂ C₂ (β (k + 1) • v (k + 1))) (lam (k + 1))
        (α (k + 1) • u (k + 1)) := by
      rw [← hPL, ← hQL, isPencilEigenpair_smul_pos_iff (sq_pos_of_pos (hβ (k + 1))) (hα (k + 1))]
      exact hL_pair
    have hR_idx' : (isHermitian_pencilNormalized
        (isHermitian_subprobRightMat A₁ C₁ hRD.isHermitian_A₂ hRD.isHermitian_C₂ (α k • u k))
        (subprobRightMetric B₁ C₁ B₂ C₂ (α k • u k)) 1).eigenvaluesInc j = lamR := by
      have h := pencilNormalized_eigenvaluesInc_smul_pos
        (isHermitian_subprobRightMat A₁ C₁ hRD.isHermitian_A₂ hRD.isHermitian_C₂ (u k))
        (subprobRightMetric_posDef hRD.isHermitian_B₂ hRD.isHermitian_C₂ hRD.posDef_kronecker
          (hu_ne k))
        (isHermitian_subprobRightMat A₁ C₁ hRD.isHermitian_A₂ hRD.isHermitian_C₂ (α k • u k))
        (sq_pos_of_pos (hα k)) hPR hQR j
      linarith
    have hL_idx' : (isHermitian_pencilNormalized
        (isHermitian_subprobLeftMat A₂ C₂ hRD.isHermitian_A₁ hRD.isHermitian_C₁
          (β (k + 1) • v (k + 1)))
        (subprobLeftMetric B₁ C₁ B₂ C₂ (β (k + 1) • v (k + 1))) 1).eigenvaluesInc i =
        lam (k + 1) := by
      have h := pencilNormalized_eigenvaluesInc_smul_pos
        (isHermitian_subprobLeftMat A₂ C₂ hRD.isHermitian_A₁ hRD.isHermitian_C₁ (v (k + 1)))
        (subprobLeftMetric_posDef hRD.isHermitian_B₁ hRD.isHermitian_C₁ hRD.posDef_kronecker hv_ne)
        (isHermitian_subprobLeftMat A₂ C₂ hRD.isHermitian_A₁ hRD.isHermitian_C₁
          (β (k + 1) • v (k + 1)))
        (sq_pos_of_pos (hβ (k + 1))) hPL hQL i
      linarith
    exact ⟨⟨lamR, hR_pair', hR_idx'⟩, hL_pair', hL_idx'⟩

/-- Every two-parameter eigenpair `(lam, mu, u, v)` yields generalized eigenpairs for both
`subprobLeftMat`/`subprobLeftMetric` and `subprobRightMat`/`subprobRightMetric` at `lam`. -/
theorem isPencilEigenpair_subprob_of_isTwoParamEigenpair
    {n m : Type*} [Fintype n] [Fintype m]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    {lam mu : ℝ} {u : n → ℝ} {v : m → ℝ}
    (hPair : IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam mu u v) :
    IsPencilEigenpair (subprobLeftMat A₁ C₁ A₂ C₂ v)
        (subprobLeftMetric B₁ C₁ B₂ C₂ v) lam u ∧
      IsPencilEigenpair (subprobRightMat A₁ C₁ A₂ C₂ u)
        (subprobRightMetric B₁ C₁ B₂ C₂ u) lam v := by
  obtain ⟨hu, hv, h1, h2⟩ := isTwoParamEigenpair_real_iff.mp hPair
  have hd1 : quadForm A₁ u + lam * quadForm B₁ u + mu * quadForm C₁ u = 0 := by
    simpa only [quadForm_apply, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, dotProduct_zero] using congrArg (dotProduct u) h1
  have hd2 : quadForm A₂ v + lam * quadForm B₂ v + mu * quadForm C₂ v = 0 := by
    simpa only [quadForm_apply, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, dotProduct_zero] using congrArg (dotProduct v) h2
  refine ⟨isPencilEigenpair_iff.mpr ⟨hu, ?_⟩, isPencilEigenpair_iff.mpr ⟨hv, ?_⟩⟩
  · ext a
    have h1a := congrFun h1 a
    simp only [add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at h1a
    simp only [subprobLeftMat_apply, subprobLeftMetric_apply, sub_mulVec, smul_mulVec,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination quadForm C₂ v * h1a - (C₁ *ᵥ u) a * hd2
  · ext b
    have h2b := congrFun h2 b
    simp only [add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at h2b
    simp only [subprobRightMat_apply, subprobRightMetric_apply, sub_mulVec, smul_mulVec,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -(quadForm C₁ u) * h2b + (C₂ *ᵥ v) b * hd1

end DualityAndScaling

/-! ### 3. Extremal simplicity equivalence -/

section ExtremalSimplicity

private lemma vecMulVec_ne_zero_of_ne_zero {n m : Type*}
    {u : n → ℝ} {v : m → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    vecMulVec u v ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  exact fun h ↦ mul_ne_zero hi hj (by simpa [vecMulVec_apply] using congrFun (congrFun h i) j)

private lemma vecMulVec_mem_span_singleton_of_mem_span {n m : Type*}
    {u u₀ : n → ℝ} {v v₀ : m → ℝ}
    (hu : u ∈ Submodule.span ℝ {u₀}) (hv : v ∈ Submodule.span ℝ {v₀}) :
    vecMulVec u v ∈ Submodule.span ℝ {vecMulVec u₀ v₀} := by
  rw [Submodule.mem_span_singleton] at hu hv ⊢
  obtain ⟨a, rfl⟩ := hu
  obtain ⟨b, rfl⟩ := hv
  refine ⟨a * b, ?_⟩
  ext i j
  simp only [Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma mem_span_factors_of_vecMulVec_mem_span {n m : Type*}
    {u u₀ : n → ℝ} {v v₀ : m → ℝ}
    (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (hmem : vecMulVec u v ∈ Submodule.span ℝ {vecMulVec u₀ v₀}) :
    u ∈ Submodule.span ℝ {u₀} ∧ v ∈ Submodule.span ℝ {v₀} := by
  rw [Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hc_ne : c ≠ 0 := fun h0 ↦
    vecMulVec_ne_zero_of_ne_zero hu hv (by rw [← hc, h0, zero_smul])
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu₀
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv₀
  have hci₀ : c * u₀ i₀ ≠ 0 := mul_ne_zero hc_ne hi₀
  have hentry : ∀ (i : n) (j : m), c * u₀ i * v₀ j = u i * v j := fun i j ↦ by
    have h := congr_fun₂ hc i j
    simp only [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul] at h
    linarith
  have hij₀ : c * u₀ i₀ * v₀ j₀ = u i₀ * v j₀ := hentry i₀ j₀
  have hv_j₀ : v j₀ ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hij₀
    exact mul_ne_zero hci₀ hj₀ hij₀
  have hu_i₀ : u i₀ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hij₀
    exact mul_ne_zero hci₀ hj₀ hij₀
  rw [Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  refine ⟨⟨(c * v₀ j₀) / v j₀, ?_⟩, ⟨(c * u₀ i₀) / u i₀, ?_⟩⟩
  · ext i
    simp only [Pi.smul_apply, smul_eq_mul]
    have hi := hentry i j₀
    calc (c * v₀ j₀ / v j₀) * u₀ i = (c * u₀ i * v₀ j₀) / v j₀ := by ring
      _ = (u i * v j₀) / v j₀ := by rw [hi]
      _ = u i := mul_div_cancel_right₀ (u i) hv_j₀
  · ext j
    simp only [Pi.smul_apply, smul_eq_mul]
    have hj := hentry i₀ j
    calc (c * u₀ i₀ / u i₀) * v₀ j = (c * u₀ i₀ * v₀ j) / u i₀ := by ring
      _ = (u i₀ * v j) / u i₀ := by rw [hj]
      _ = v j := mul_div_cancel_left₀ (v j) hu_i₀

private lemma mu_eq_of_extremal_eigenpair_zero
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    [Nonempty n] [Nonempty m]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂)
    {lam mu mu' : ℝ} {u' : n → ℝ} {v' : m → ℝ}
    (hIdx : HasTwoParamIndex A₁ B₁ C₁ A₂ B₂ C₂ 0 0 lam mu)
    (hPair' : IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam mu' u' v') :
    mu' = mu := by
  obtain ⟨h1_zero, h2_zero⟩ := (hRD.hasTwoParamIndex_iff).mp hIdx
  obtain ⟨hu'_ne, hv'_ne, h1u', h2v'⟩ := isTwoParamEigenpair_real_iff.mp hPair'
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let H₁ := A₁ + lam • B₁ + mu • C₁
    have hH₁ := hRD.isHermitian_add_smul_left lam mu
    have hC₁_pos : 0 < u' ⬝ᵥ (-C₁) *ᵥ u' := by
      simpa only [star_trivial] using hRD.posDef_neg_C₁.dotProduct_mulVec_pos hu'_ne
    have hq1_neg : quadForm H₁ u' < 0 := by
      have hd := congrArg (dotProduct u') h1u'
      simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
        dotProduct_zero] at hd
      rw [neg_mulVec, dotProduct_neg] at hC₁_pos
      have hq : quadForm H₁ u' = (mu - mu') * (u' ⬝ᵥ C₁ *ᵥ u') := by
        dsimp only [H₁]
        simp only [quadForm_apply, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
          smul_eq_mul]
        linarith
      rw [hq]
      exact mul_neg_of_pos_of_neg (sub_pos.mpr hlt) (by linarith)
    have hnn : 0 ≤ quadForm H₁ u' := by
      have h := quadForm_ge_eigenvaluesInc_zero_mul_dotProduct hH₁ u'
      rwa [h1_zero, zero_mul] at h
    linarith
  · let H₂ := A₂ + lam • B₂ + mu • C₂
    have hH₂ := hRD.isHermitian_add_smul_right lam mu
    have hC₂_pos : 0 < v' ⬝ᵥ C₂ *ᵥ v' := by
      simpa only [star_trivial] using hRD.posDef_C₂.dotProduct_mulVec_pos hv'_ne
    have hq2_neg : quadForm H₂ v' < 0 := by
      have hd := congrArg (dotProduct v') h2v'
      simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
        dotProduct_zero] at hd
      have hq : quadForm H₂ v' = (mu - mu') * (v' ⬝ᵥ C₂ *ᵥ v') := by
        dsimp only [H₂]
        simp only [quadForm_apply, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
          smul_eq_mul]
        linarith
      rw [hq]
      exact mul_neg_of_neg_of_pos (sub_neg.mpr hgt) hC₂_pos
    have hnn : 0 ≤ quadForm H₂ v' := by
      have h := quadForm_ge_eigenvaluesInc_zero_mul_dotProduct hH₂ v'
      rwa [h2_zero, zero_mul] at h
    linarith

private lemma twoParamM₁_simple_iff_pencil_simple_of_zero
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    [Nonempty n] [Nonempty m]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂)
    {lam mu : ℝ} {u₀ : n → ℝ} {v₀ : m → ℝ}
    (hIdx : HasTwoParamIndex A₁ B₁ C₁ A₂ B₂ C₂ 0 0 lam mu)
    (hPair : IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam mu u₀ v₀) :
    LinearMap.ker (twoParamM₁Lin A₁ B₁ C₁ A₂ B₂ C₂ lam) =
        Submodule.span ℝ {vecMulVec u₀ v₀} ↔
      LinearMap.ker (A₁ + lam • B₁ + mu • C₁).toLin' = Submodule.span ℝ {u₀} ∧
        LinearMap.ker (A₂ + lam • B₂ + mu • C₂).toLin' = Submodule.span ℝ {v₀} := by
  obtain ⟨hu₀, hv₀, h1u₀, h2v₀⟩ := isTwoParamEigenpair_real_iff.mp hPair
  constructor
  · intro hkerM
    refine ⟨?_, ?_⟩
    · ext u
      rw [LinearMap.mem_ker, toLin'_apply]
      constructor
      · intro hu
        by_cases hu_z : u = 0
        · simp [hu_z]
        · have hP : IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam mu u v₀ :=
            isTwoParamEigenpair_real_iff.mpr ⟨hu_z, hv₀, hu, h2v₀⟩
          have hmem : vecMulVec u v₀ ∈ LinearMap.ker (twoParamM₁Lin A₁ B₁ C₁ A₂ B₂ C₂ lam) :=
            (isTwoParamEigenpair_implies_twoParamM₁_twoParamM₂ hP).1
          rw [hkerM] at hmem
          exact (mem_span_factors_of_vecMulVec_mem_span hu₀ hv₀ hu_z hv₀ hmem).1
      · intro hspan
        rw [Submodule.mem_span_singleton] at hspan
        obtain ⟨c, rfl⟩ := hspan
        rw [mulVec_smul, h1u₀, smul_zero]
    · ext v
      rw [LinearMap.mem_ker, toLin'_apply]
      constructor
      · intro hv
        by_cases hv_z : v = 0
        · simp [hv_z]
        · have hP : IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam mu u₀ v :=
            isTwoParamEigenpair_real_iff.mpr ⟨hu₀, hv_z, h1u₀, hv⟩
          have hmem : vecMulVec u₀ v ∈ LinearMap.ker (twoParamM₁Lin A₁ B₁ C₁ A₂ B₂ C₂ lam) :=
            (isTwoParamEigenpair_implies_twoParamM₁_twoParamM₂ hP).1
          rw [hkerM] at hmem
          exact (mem_span_factors_of_vecMulVec_mem_span hu₀ hv₀ hu₀ hv_z hmem).2
      · intro hspan
        rw [Submodule.mem_span_singleton] at hspan
        obtain ⟨c, rfl⟩ := hspan
        rw [mulVec_smul, h2v₀, smul_zero]
  · rintro ⟨hker₁, hker₂⟩
    ext X
    rw [LinearMap.mem_ker, twoParamM₁Lin_apply]
    constructor
    · intro hX
      obtain ⟨s, c, mu_p, u_p, v_p, hs, rfl⟩ :=
        exists_rankOne_sum_of_twoParamM₁_add_smul_twoParamM₀_eq_zero hRD lam X hX
      refine Submodule.sum_mem _ fun p hp ↦ Submodule.smul_mem _ (c p) ?_
      have hp_pair := (hs p hp).2.2.1
      have hmu_eq : mu_p p = mu := mu_eq_of_extremal_eigenpair_zero hRD hIdx hp_pair
      rw [hmu_eq] at hp_pair
      obtain ⟨_, _, h1p, h2p⟩ := isTwoParamEigenpair_real_iff.mp hp_pair
      have hu_mem : u_p p ∈ Submodule.span ℝ {u₀} := by
        rw [← hker₁, LinearMap.mem_ker, toLin'_apply]; exact h1p
      have hv_mem : v_p p ∈ Submodule.span ℝ {v₀} := by
        rw [← hker₂, LinearMap.mem_ker, toLin'_apply]; exact h2p
      exact vecMulVec_mem_span_singleton_of_mem_span hu_mem hv_mem
    · intro hspan
      rw [Submodule.mem_span_singleton] at hspan
      obtain ⟨c, rfl⟩ := hspan
      rw [twoParamM₁_smul, twoParamM₀_smul, smul_comm lam c, ← smul_add,
        (isTwoParamEigenpair_implies_twoParamM₁_twoParamM₂ hPair).1, smul_zero]

/-- **Extremal simplicity equivalence**: for an eigenpair `(lam, mu, u₀, v₀)` at an extremal index
`(i, j) = (0, 0)` or `(i, j) = ((0 : Fin _).rev, (0 : Fin _).rev)`, the generalized tensor pencil
`twoParamM₁Lin A₁ B₁ C₁ A₂ B₂ C₂ lam` has 1D kernel spanned by `vecMulVec u₀ v₀` if and only if
both `A₁ + lam • B₁ + mu • C₁` and `A₂ + lam • B₂ + mu • C₂` have 1D kernels. -/
theorem twoParamM₁_simple_iff_pencil_simple_of_extremal
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    [Nonempty n] [Nonempty m]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂)
    {i : Fin (Fintype.card n)} {j : Fin (Fintype.card m)}
    (hext : (i = 0 ∧ j = 0) ∨
      (i = (0 : Fin (Fintype.card n)).rev ∧ j = (0 : Fin (Fintype.card m)).rev))
    {lam mu : ℝ} {u₀ : n → ℝ} {v₀ : m → ℝ}
    (hIdx : HasTwoParamIndex A₁ B₁ C₁ A₂ B₂ C₂ i j lam mu)
    (hPair : IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam mu u₀ v₀) :
    LinearMap.ker (twoParamM₁Lin A₁ B₁ C₁ A₂ B₂ C₂ lam) =
        Submodule.span ℝ {vecMulVec u₀ v₀} ↔
      LinearMap.ker (A₁ + lam • B₁ + mu • C₁).toLin' = Submodule.span ℝ {u₀} ∧
        LinearMap.ker (A₂ + lam • B₂ + mu • C₂).toLin' = Submodule.span ℝ {v₀} := by
  rcases hext with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact twoParamM₁_simple_iff_pencil_simple_of_zero hRD hIdx hPair
  · have hRD' := isRightDefinite_neg_A hRD
    have hIdx' : HasTwoParamIndex (-A₁) B₁ C₁ (-A₂) B₂ C₂ 0 0 (-lam) (-mu) := by
      have h := (hasTwoParamIndex_neg_A_iff hRD
        (i := (0 : Fin (Fintype.card n)).rev) (j := (0 : Fin (Fintype.card m)).rev)
        (lam := lam) (mu := mu)).mpr hIdx
      simpa only [Fin.rev_rev] using h
    have hPair' : IsTwoParamEigenpair (-A₁) B₁ C₁ (-A₂) B₂ C₂ (-lam) (-mu) u₀ v₀ :=
      isTwoParamEigenpair_neg_A_iff.mpr hPair
    have hker1 : LinearMap.ker (-A₁ + (-lam) • B₁ + (-mu) • C₁).toLin' =
        LinearMap.ker (A₁ + lam • B₁ + mu • C₁).toLin' := by
      ext w
      simp only [LinearMap.mem_ker, toLin'_apply]
      have heq : (-A₁ + (-lam) • B₁ + (-mu) • C₁) = -(A₁ + lam • B₁ + mu • C₁) := by
        simp only [neg_smul]; abel
      rw [heq, neg_mulVec, neg_eq_zero]
    have hker2 : LinearMap.ker (-A₂ + (-lam) • B₂ + (-mu) • C₂).toLin' =
        LinearMap.ker (A₂ + lam • B₂ + mu • C₂).toLin' := by
      ext w
      simp only [LinearMap.mem_ker, toLin'_apply]
      have heq : (-A₂ + (-lam) • B₂ + (-mu) • C₂) = -(A₂ + lam • B₂ + mu • C₂) := by
        simp only [neg_smul]; abel
      rw [heq, neg_mulVec, neg_eq_zero]
    rw [← twoParamM₁Lin_neg_A_ker, ← hker1, ← hker2]
    exact twoParamM₁_simple_iff_pencil_simple_of_zero hRD' hIdx' hPair'

end ExtremalSimplicity

end Papers.arxiv_2008_03385
