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
public import Papers.arxiv_2008_03385.DescentLemma

import PaperLib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Frobenius Gradient of the Two-Parameter Rayleigh Quotient and Congruence Normalization

Formalization of the Rayleigh-quotient calculus, rank-one manifold tangent geometry, half-step
subspace orthogonality (`main.tex:552-593`), and congruence/diagonalization reductions
(`main.tex:553, 893`) of *Solving two-parameter eigenvalue problems using an alternating method*
(`arXiv:2008.03385v2`):

1. **Smoothness and Frobenius gradient of `\mathfrak{R}`**: `twoParamRayleigh` is `C^∞` on
   `{X : Matrix n m ℝ | X ≠ 0}` with Frobenius gradient
   `(-2 / ⟪X, M₀(X)⟫_ℝ) • (M₁(X) + R(X) • M₀(X))`, and vanishing gradient is equivalent to the
   generalized tensor eigenvalue equation `M₁(X) + R(X) • M₀(X) = 0`.
2. **Rank-one tangent space and half-step collapse (`C₁ = -1, C₂ = 1`)**: Evaluates
   `gradient (twoParamRayleigh ...) (vecMulVec u v)`, shows membership in
   `rankOneTangentSubspace u v`, and proves that after a right (resp. left) subproblem step the
   gradient collapses to `vecMulVec w v` with `u ⬝ᵥ w = 0` (resp. `vecMulVec u z` with
   `v ⬝ᵥ z = 0`) and is orthogonal to `{vecMulVec u y | y}` (resp. `{vecMulVec x v | x}`).
3. **Congruence reduction to `C₁ = -1, C₂ = 1` and simultaneous diagonalization of `(B₁, B₂)`**:
   Reduces any `IsRightDefinite` problem via `(-C₁)^{-1/2}` and `C₂^{-1/2}` to `C₁ = -1, C₂ = 1`
   preserving `IsRightDefinite`, `IsTwoParamEigenpair`, `HasTwoParamIndex`, and `IsAlternatingSeq`,
   and further diagonalizes `B₁` and `B₂` orthogonally (`main.tex:893`).

## Main declarations

* `contDiffOn_twoParamRayleigh`, `hasGradientAt_twoParamRayleigh`, `gradient_twoParamRayleigh`,
  `gradient_twoParamRayleigh_eq_zero_iff`: `C^∞` regularity and Frobenius gradient formula for
  `twoParamRayleigh`.
* `rankOneTangentSubspace`, `gradient_twoParamRayleigh_vecMulVec_normalized`,
  `gradient_twoParamRayleigh_mem_rankOneTangentSubspace`,
  `twoParamRayleigh_vecMulVec_unit_normalized`,
  `gradient_twoParamRayleigh_right_step_eq_vecMulVec`,
  `inner_gradient_twoParamRayleigh_vecMulVec_right_eq_zero`,
  `gradient_twoParamRayleigh_left_step_eq_vecMulVec`,
  `inner_gradient_twoParamRayleigh_vecMulVec_left_eq_zero`: rank-one tangent structure and
  half-step gradient collapse/orthogonality.
* `exists_congr_normalized_of_isRightDefinite`, `exists_congr_diagonal_B_of_isRightDefinite`:
  congruence reduction to `C₁ = -1, C₂ = 1` (`main.tex:553`) and orthogonal diagonalization of
  `B₁, B₂` (`main.tex:893`).

## Source correspondence

Corresponds to `arXiv:2008.03385v2` (`main.tex`) Section 2.4 (`main.tex:552-593`) and
Section 4 (`main.tex:893`).

## Formalization notes

In `main.tex:572`, the intermediate display writes `\mathfrak{R}(u \otimes v) =
\frac{a_1(u)+a_2(v)}{b_1(u)+b_2(v)}` for unit vectors under `C₁ = -I_n, C₂ = I_m`, omitting the
overall minus sign (`-(a_1(u)+a_2(v))/(b_1(u)+b_2(v))`); the subsequent equations `main.tex:576-590`
use the exact sign `(a_1(u) I_m + A_2) v = -\lambda (b_1(u) I_m + B_2) v`.
-/

public section

namespace Papers.arxiv_2008_03385

open Filter InnerProductSpace Matrix Topology
open scoped ContDiff Kronecker Matrix.Norms.Frobenius MatrixOrder

/-! ### 1. Smoothness and Frobenius gradient of `twoParamRayleigh` -/

section GradientFormula

variable {n m : Type*} [Fintype n] [Fintype m]

private lemma contDiff_entry (i : n) (j : m) :
    ContDiff ℝ ∞ (fun X : Matrix n m ℝ ↦ X i j) := by
  let L : Matrix n m ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun X ↦ X i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact L.toContinuousLinearMap.contDiff

private lemma contDiff_mul_mul_transpose_entry
    (M₁ : Matrix n n ℝ) (M₂ : Matrix m m ℝ) (i : n) (j : m) :
    ContDiff ℝ ∞ (fun X : Matrix n m ℝ ↦ (M₁ * X * M₂ᵀ) i j) := by
  have heq : (fun X : Matrix n m ℝ ↦ (M₁ * X * M₂ᵀ) i j) =
      fun X ↦ ∑ l : m, ∑ k : n, M₁ i k * X k l * M₂ j l := by
    ext X
    simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul]
  rw [heq]
  exact ContDiff.sum fun l _ ↦ ContDiff.sum fun k _ ↦
    (contDiff_const.mul (contDiff_entry k l)).mul contDiff_const

private lemma contDiff_inner_two_sided_diff
    (M₁ N₁ : Matrix n n ℝ) (M₂ N₂ : Matrix m m ℝ) :
    ContDiff ℝ ∞ (fun X : Matrix n m ℝ ↦ ⟪X, M₁ * X * N₂ᵀ - N₁ * X * M₂ᵀ⟫_ℝ) := by
  have heq : (fun X : Matrix n m ℝ ↦ ⟪X, M₁ * X * N₂ᵀ - N₁ * X * M₂ᵀ⟫_ℝ) =
      fun X ↦ ∑ i : n, ∑ j : m, X i j * ((M₁ * X * N₂ᵀ) i j - (N₁ * X * M₂ᵀ) i j) := by
    ext X
    rw [frobenius_real_inner_eq_sum_mul]
    rfl
  rw [heq]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    (contDiff_entry i j).mul
      ((contDiff_mul_mul_transpose_entry M₁ N₂ i j).sub
        (contDiff_mul_mul_transpose_entry N₁ M₂ i j))

/-- Under `(C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂).PosDef`, the generalized Rayleigh quotient `twoParamRayleigh` is
`C^∞` on the open punctured matrix space `{X : Matrix n m ℝ | X ≠ 0}`. -/
theorem contDiffOn_twoParamRayleigh
    (A₁ : Matrix n n ℝ) {B₁ C₁ : Matrix n n ℝ} (A₂ : Matrix m m ℝ) {B₂ C₂ : Matrix m m ℝ}
    (hK : (C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂).PosDef) :
    ContDiffOn ℝ ∞ (twoParamRayleigh A₁ B₁ C₁ A₂ B₂ C₂) {X : Matrix n m ℝ | X ≠ 0} := by
  have hnum : ContDiff ℝ ∞ (fun X : Matrix n m ℝ ↦ ⟪X, twoParamM₁ A₁ C₁ A₂ C₂ X⟫_ℝ) :=
    contDiff_inner_two_sided_diff A₁ C₁ A₂ C₂
  have hden : ContDiff ℝ ∞ (fun X : Matrix n m ℝ ↦ -⟪X, twoParamM₀ B₁ C₁ B₂ C₂ X⟫_ℝ) :=
    (contDiff_inner_two_sided_diff B₁ C₁ B₂ C₂).neg
  exact hnum.contDiffOn.div hden.contDiffOn fun X hX ↦
    (neg_frobenius_inner_twoParamM₀_pos hK hX).ne'

private lemma frobenius_norm_sq_eq_sum (H : Matrix n m ℝ) :
    ‖H‖ ^ 2 = ∑ i : n, ∑ j : m, (H i j) ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real, frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma frobenius_entry_abs_le_norm (H : Matrix n m ℝ) (k : n) (l : m) :
    |H k l| ≤ ‖H‖ := by
  have hsq : (H k l) ^ 2 ≤ ‖H‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum]
    have hkl : (H k l) ^ 2 ≤ ∑ j : m, (H k j) ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ l)
    exact hkl.trans (Finset.single_le_sum (fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (Finset.mem_univ k))
  simpa only [Real.sqrt_sq_eq_abs, abs_norm] using Real.sqrt_le_sqrt hsq

private lemma frobenius_mul_mul_transpose_bound (M₁ : Matrix n n ℝ) (M₂ : Matrix m m ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : Matrix n m ℝ, ‖M₁ * H * M₂ᵀ‖ ≤ C * ‖H‖ := by
  let S : n → m → ℝ := fun i j ↦ ∑ l : m, ∑ k : n, |M₁ i k| * |M₂ j l|
  let C : ℝ := Real.sqrt (∑ i : n, ∑ j : m, (S i j) ^ 2)
  refine ⟨C, Real.sqrt_nonneg _, fun H ↦ ?_⟩
  have hentry : ∀ (i : n) (j : m), |(M₁ * H * M₂ᵀ) i j| ≤ S i j * ‖H‖ := fun i j ↦ by
    have heq : (M₁ * H * M₂ᵀ) i j = ∑ l : m, ∑ k : n, M₁ i k * H k l * M₂ j l := by
      simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul]
    rw [heq]
    calc |∑ l : m, ∑ k : n, M₁ i k * H k l * M₂ j l|
        ≤ ∑ l : m, |∑ k : n, M₁ i k * H k l * M₂ j l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l : m, ∑ k : n, |M₁ i k * H k l * M₂ j l| :=
          Finset.sum_le_sum fun l _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l : m, ∑ k : n, |M₁ i k| * |M₂ j l| * ‖H‖ := by
          refine Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul, abs_mul]
          calc |M₁ i k| * |H k l| * |M₂ j l|
              = |M₁ i k| * |M₂ j l| * |H k l| := by ring
            _ ≤ |M₁ i k| * |M₂ j l| * ‖H‖ :=
                mul_le_mul_of_nonneg_left (frobenius_entry_abs_le_norm H k l) (by positivity)
      _ = S i j * ‖H‖ := by
          dsimp only [S]
          simp only [Finset.sum_mul]
  have hnorm_sq : ‖M₁ * H * M₂ᵀ‖ ^ 2 ≤ (C * ‖H‖) ^ 2 := by
    rw [frobenius_norm_sq_eq_sum]
    have hC_sq : (C * ‖H‖) ^ 2 = ∑ i : n, ∑ j : m, (S i j * ‖H‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ sq_nonneg _)]
      simp only [mul_pow, Finset.sum_mul]
    rw [hC_sq]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    rw [← sq_abs ((M₁ * H * M₂ᵀ) i j)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hentry i j) 2
  have hnonneg : 0 ≤ C * ‖H‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg H)
  have hsqrt := Real.sqrt_le_sqrt hnorm_sq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hnonneg] at hsqrt

private lemma opNorm_two_sided_diff_bound
    (M₁ N₁ : Matrix n n ℝ) (M₂ N₂ : Matrix m m ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : Matrix n m ℝ, ‖M₁ * H * N₂ᵀ - N₁ * H * M₂ᵀ‖ ≤ C * ‖H‖ := by
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := frobenius_mul_mul_transpose_bound M₁ N₂
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := frobenius_mul_mul_transpose_bound N₁ M₂
  refine ⟨C₁ + C₂, add_nonneg hC₁_nn hC₂_nn, fun H ↦ ?_⟩
  calc ‖M₁ * H * N₂ᵀ - N₁ * H * M₂ᵀ‖
      ≤ ‖M₁ * H * N₂ᵀ‖ + ‖N₁ * H * M₂ᵀ‖ := norm_sub_le _ _
    _ ≤ C₁ * ‖H‖ + C₂ * ‖H‖ := add_le_add (hC₁ H) (hC₂ H)
    _ = (C₁ + C₂) * ‖H‖ := by ring

/-- **Frobenius gradient of `twoParamRayleigh` (`HasGradientAt`)**: for symmetric matrices
`A₁, B₁, C₁, A₂, B₂, C₂` with `(C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂).PosDef` and any `X ≠ 0`, `twoParamRayleigh`
has Frobenius gradient `(-2 / ⟪X, M₀(X)⟫_ℝ) • (M₁(X) + R(X) • M₀(X))` at `X`. -/
theorem hasGradientAt_twoParamRayleigh
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hA₁ : A₁.IsHermitian) (hB₁ : B₁.IsHermitian) (hC₁ : C₁.IsHermitian)
    (hA₂ : A₂.IsHermitian) (hB₂ : B₂.IsHermitian) (hC₂ : C₂.IsHermitian)
    (hK : (C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂).PosDef)
    {X : Matrix n m ℝ} (hX : X ≠ 0) :
    HasGradientAt (twoParamRayleigh A₁ B₁ C₁ A₂ B₂ C₂)
      ((-2 / ⟪X, twoParamM₀ B₁ C₁ B₂ C₂ X⟫_ℝ) •
        (twoParamM₁ A₁ C₁ A₂ C₂ X +
          twoParamRayleigh A₁ B₁ C₁ A₂ B₂ C₂ X • twoParamM₀ B₁ C₁ B₂ C₂ X)) X := by
  let M₁ := twoParamM₁ A₁ C₁ A₂ C₂
  let M₀ := twoParamM₀ B₁ C₁ B₂ C₂
  let R := twoParamRayleigh A₁ B₁ C₁ A₂ B₂ C₂
  let a : ℝ := ⟪X, M₁ X⟫_ℝ
  let b : ℝ := -⟪X, M₀ X⟫_ℝ
  let r : ℝ := R X
  have hb_pos : 0 < b := neg_frobenius_inner_twoParamM₀_pos hK hX
  have hb_ne : b ≠ 0 := hb_pos.ne'
  have hM₀_ne : ⟪X, M₀ X⟫_ℝ ≠ 0 := by linarith
  have hr_eq : r = a / b := rfl
  let g : Matrix n m ℝ := (-2 / ⟪X, M₀ X⟫_ℝ) • (M₁ X + r • M₀ X)
  have hg_inner : ∀ H : Matrix n m ℝ, ⟪g, H⟫_ℝ = (2 / b) * (⟪M₁ X, H⟫_ℝ + r * ⟪M₀ X, H⟫_ℝ) := by
    intro H
    have hcoeff : -2 / ⟪X, M₀ X⟫_ℝ = 2 / b := by
      dsimp only [b]; rw [div_neg, neg_div]
    dsimp only [g]
    rw [frobenius_inner_smul_left, RCLike.conj_to_real, hcoeff, inner_add_left,
      frobenius_inner_smul_left, RCLike.conj_to_real]
  have hM₁_exp : ∀ H : Matrix n m ℝ,
      ⟪X + H, M₁ (X + H)⟫_ℝ = a + 2 * ⟪M₁ X, H⟫_ℝ + ⟪H, M₁ H⟫_ℝ := fun H ↦ by
    have h1 : M₁ (X + H) = M₁ X + M₁ H := twoParamM₁_add A₁ C₁ A₂ C₂ X H
    rw [h1, inner_add_left, inner_add_right, inner_add_right,
      frobenius_inner_twoParamM₁ hA₁ hC₁ hA₂ hC₂ X H, real_inner_comm H (M₁ X)]
    dsimp only [a]; ring
  have hM₀_exp : ∀ H : Matrix n m ℝ,
      -⟪X + H, M₀ (X + H)⟫_ℝ = b - 2 * ⟪M₀ X, H⟫_ℝ - ⟪H, M₀ H⟫_ℝ := fun H ↦ by
    have h0 : M₀ (X + H) = M₀ X + M₀ H := twoParamM₀_add B₁ C₁ B₂ C₂ X H
    rw [h0, inner_add_left, inner_add_right, inner_add_right,
      frobenius_inner_twoParamM₀ hB₁ hC₁ hB₂ hC₂ X H, real_inner_comm H (M₀ X)]
    dsimp only [b]; ring
  obtain ⟨K₁, hK₁_nonneg, hK₁⟩ := opNorm_two_sided_diff_bound A₁ C₁ A₂ C₂
  obtain ⟨K₀, hK₀_nonneg, hK₀⟩ := opNorm_two_sided_diff_bound B₁ C₁ B₂ C₂
  have hlin_bound : ∀ H : Matrix n m ℝ,
      |2 * ⟪M₀ X, H⟫_ℝ + ⟪H, M₀ H⟫_ℝ| ≤ (2 * ‖M₀ X‖ + K₀ * ‖H‖) * ‖H‖ := fun H ↦ by
    have h1 : |⟪M₀ X, H⟫_ℝ| ≤ ‖M₀ X‖ * ‖H‖ := abs_real_inner_le_norm (M₀ X) H
    have h2 : |⟪H, M₀ H⟫_ℝ| ≤ K₀ * ‖H‖ * ‖H‖ := by
      calc |⟪H, M₀ H⟫_ℝ| ≤ ‖H‖ * ‖M₀ H‖ := abs_real_inner_le_norm H (M₀ H)
        _ ≤ ‖H‖ * (K₀ * ‖H‖) := mul_le_mul_of_nonneg_left (hK₀ H) (norm_nonneg H)
        _ = K₀ * ‖H‖ * ‖H‖ := by ring
    calc |2 * ⟪M₀ X, H⟫_ℝ + ⟪H, M₀ H⟫_ℝ|
        ≤ |2 * ⟪M₀ X, H⟫_ℝ| + |⟪H, M₀ H⟫_ℝ| := abs_add_le _ _
      _ = 2 * |⟪M₀ X, H⟫_ℝ| + |⟪H, M₀ H⟫_ℝ| := by rw [abs_mul, abs_of_nonneg (by norm_num)]
      _ ≤ 2 * (‖M₀ X‖ * ‖H‖) + K₀ * ‖H‖ * ‖H‖ := by linarith
      _ = (2 * ‖M₀ X‖ + K₀ * ‖H‖) * ‖H‖ := by ring
  rw [hasGradientAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let M_d : ℝ := 2 * ‖M₀ X‖ + K₀ + 1
  have hMd_pos : 0 < M_d := by positivity
  let M_n : ℝ := K₁ + |r| * K₀ + (2 / b) * (‖M₁ X‖ + |r| * ‖M₀ X‖) * M_d + 1
  have hMn_pos : 0 < M_n := by positivity
  let δ : ℝ := min (min 1 (b / (2 * M_d))) (ε * (b / 2) / M_n)
  have hδ_pos : 0 < δ := by
    refine lt_min (lt_min one_pos (div_pos hb_pos (by positivity)))
      (div_pos (mul_pos hε (half_pos hb_pos)) hMn_pos)
  filter_upwards [Metric.ball_mem_nhds (0 : Matrix n m ℝ) hδ_pos] with H hH
  rw [Metric.mem_ball, dist_zero_right] at hH
  have hH_le1 : ‖H‖ ≤ 1 := hH.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hH_leb : ‖H‖ ≤ b / (2 * M_d) := hH.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hH_leε : ‖H‖ ≤ ε * (b / 2) / M_n := hH.le.trans (min_le_right _ _)
  let dH : ℝ := 2 * ⟪M₀ X, H⟫_ℝ + ⟪H, M₀ H⟫_ℝ
  have hdH_le : |dH| ≤ M_d * ‖H‖ := by
    have h1 := hlin_bound H
    have h2 : 2 * ‖M₀ X‖ + K₀ * ‖H‖ ≤ M_d := by
      dsimp only [M_d]; nlinarith [hK₀_nonneg, hH_le1]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg H))
  have hdH_half : |dH| ≤ b / 2 := by
    calc |dH| ≤ M_d * ‖H‖ := hdH_le
      _ ≤ M_d * (b / (2 * M_d)) := mul_le_mul_of_nonneg_left hH_leb hMd_pos.le
      _ = b / 2 := by field_simp [hMd_pos.ne']
  have hden_ge : b / 2 ≤ b - dH := by linarith [(abs_le.mp hdH_half).2]
  have hden_pos : 0 < b - dH := by linarith [half_pos hb_pos]
  have hden_eq : -⟪X + H, M₀ (X + H)⟫_ℝ = b - dH := by
    rw [hM₀_exp H]; dsimp only [dH]; ring
  have hdiff_eq : R (X + H) - R X - ⟪g, H⟫_ℝ =
      (⟪H, M₁ H⟫_ℝ + r * ⟪H, M₀ H⟫_ℝ + ⟪g, H⟫_ℝ * dH) / (b - dH) := by
    have hR_XH : R (X + H) = (a + 2 * ⟪M₁ X, H⟫_ℝ + ⟪H, M₁ H⟫_ℝ) / (b - dH) := by
      dsimp only [R]; rw [twoParamRayleigh_apply, hM₁_exp H, hden_eq]
    rw [hR_XH, show R X = r from rfl, hg_inner H]
    have ha_eq : a = r * b := by rw [hr_eq, div_mul_cancel₀ a hb_ne]
    rw [ha_eq]
    field_simp [hden_pos.ne', hb_ne]
    ring
  have hgH_le : |⟪g, H⟫_ℝ| ≤ (2 / b) * (‖M₁ X‖ + |r| * ‖M₀ X‖) * ‖H‖ := by
    rw [hg_inner H, abs_mul, abs_of_nonneg (div_nonneg (by norm_num) hb_pos.le)]
    have h1 : |⟪M₁ X, H⟫_ℝ| ≤ ‖M₁ X‖ * ‖H‖ := abs_real_inner_le_norm (M₁ X) H
    have h2 : |r * ⟪M₀ X, H⟫_ℝ| ≤ |r| * ‖M₀ X‖ * ‖H‖ := by
      rw [abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (M₀ X) H) (abs_nonneg r)
    have h3 : |⟪M₁ X, H⟫_ℝ + r * ⟪M₀ X, H⟫_ℝ| ≤ (‖M₁ X‖ + |r| * ‖M₀ X‖) * ‖H‖ := by
      calc |⟪M₁ X, H⟫_ℝ + r * ⟪M₀ X, H⟫_ℝ|
          ≤ |⟪M₁ X, H⟫_ℝ| + |r * ⟪M₀ X, H⟫_ℝ| := abs_add_le _ _
        _ ≤ ‖M₁ X‖ * ‖H‖ + |r| * ‖M₀ X‖ * ‖H‖ := add_le_add h1 h2
        _ = (‖M₁ X‖ + |r| * ‖M₀ X‖) * ‖H‖ := by ring
    calc (2 / b) * |⟪M₁ X, H⟫_ℝ + r * ⟪M₀ X, H⟫_ℝ|
        ≤ (2 / b) * ((‖M₁ X‖ + |r| * ‖M₀ X‖) * ‖H‖) :=
          mul_le_mul_of_nonneg_left h3 (div_nonneg (by norm_num) hb_pos.le)
      _ = (2 / b) * (‖M₁ X‖ + |r| * ‖M₀ X‖) * ‖H‖ := by ring
  have hnum_le : |⟪H, M₁ H⟫_ℝ + r * ⟪H, M₀ H⟫_ℝ + ⟪g, H⟫_ℝ * dH| ≤ M_n * (‖H‖ * ‖H‖) := by
    have h1 : |⟪H, M₁ H⟫_ℝ| ≤ K₁ * (‖H‖ * ‖H‖) := by
      calc |⟪H, M₁ H⟫_ℝ| ≤ ‖H‖ * ‖M₁ H‖ := abs_real_inner_le_norm H (M₁ H)
        _ ≤ ‖H‖ * (K₁ * ‖H‖) := mul_le_mul_of_nonneg_left (hK₁ H) (norm_nonneg H)
        _ = K₁ * (‖H‖ * ‖H‖) := by ring
    have h2 : |r * ⟪H, M₀ H⟫_ℝ| ≤ |r| * K₀ * (‖H‖ * ‖H‖) := by
      rw [abs_mul]
      calc |r| * |⟪H, M₀ H⟫_ℝ| ≤ |r| * (‖H‖ * ‖M₀ H‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm H (M₀ H)) (abs_nonneg r)
        _ ≤ |r| * (‖H‖ * (K₀ * ‖H‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hK₀ H) (norm_nonneg H))
              (abs_nonneg r)
        _ = |r| * K₀ * (‖H‖ * ‖H‖) := by ring
    have h3 : |⟪g, H⟫_ℝ * dH| ≤ (2 / b) * (‖M₁ X‖ + |r| * ‖M₀ X‖) * M_d * (‖H‖ * ‖H‖) := by
      rw [abs_mul]
      calc |⟪g, H⟫_ℝ| * |dH|
          ≤ ((2 / b) * (‖M₁ X‖ + |r| * ‖M₀ X‖) * ‖H‖) * (M_d * ‖H‖) :=
            mul_le_mul hgH_le hdH_le (abs_nonneg dH) (by positivity)
        _ = (2 / b) * (‖M₁ X‖ + |r| * ‖M₀ X‖) * M_d * (‖H‖ * ‖H‖) := by ring
    calc |⟪H, M₁ H⟫_ℝ + r * ⟪H, M₀ H⟫_ℝ + ⟪g, H⟫_ℝ * dH|
        ≤ |⟪H, M₁ H⟫_ℝ + r * ⟪H, M₀ H⟫_ℝ| + |⟪g, H⟫_ℝ * dH| := abs_add_le _ _
      _ ≤ |⟪H, M₁ H⟫_ℝ| + |r * ⟪H, M₀ H⟫_ℝ| + |⟪g, H⟫_ℝ * dH| := by
          linarith [abs_add_le (⟪H, M₁ H⟫_ℝ) (r * ⟪H, M₀ H⟫_ℝ)]
      _ ≤ K₁ * (‖H‖ * ‖H‖) + |r| * K₀ * (‖H‖ * ‖H‖) +
            (2 / b) * (‖M₁ X‖ + |r| * ‖M₀ X‖) * M_d * (‖H‖ * ‖H‖) := by linarith
      _ ≤ M_n * (‖H‖ * ‖H‖) := by
          dsimp only [M_n]; nlinarith [mul_self_nonneg ‖H‖]
  rw [Real.norm_eq_abs, hdiff_eq, abs_div, abs_of_pos hden_pos]
  calc |⟪H, M₁ H⟫_ℝ + r * ⟪H, M₀ H⟫_ℝ + ⟪g, H⟫_ℝ * dH| / (b - dH)
      ≤ (M_n * (‖H‖ * ‖H‖)) / (b / 2) :=
        div_le_div₀ (by positivity) hnum_le (half_pos hb_pos) hden_ge
    _ = (M_n * ‖H‖ / (b / 2)) * ‖H‖ := by ring
    _ ≤ ε * ‖H‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg H)
        rw [div_le_iff₀ (half_pos hb_pos)]
        calc M_n * ‖H‖ ≤ M_n * (ε * (b / 2) / M_n) :=
              mul_le_mul_of_nonneg_left hH_leε hMn_pos.le
          _ = ε * (b / 2) := mul_div_cancel₀ _ hMn_pos.ne'

/-- **Frobenius gradient formula for `twoParamRayleigh`**: under symmetry and
`(C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂).PosDef`, for every `X ≠ 0`,
`gradient (twoParamRayleigh A₁ B₁ C₁ A₂ B₂ C₂) X =
  (-2 / ⟪X, M₀(X)⟫_ℝ) • (M₁(X) + R(X) • M₀(X))`. -/
theorem gradient_twoParamRayleigh
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hA₁ : A₁.IsHermitian) (hB₁ : B₁.IsHermitian) (hC₁ : C₁.IsHermitian)
    (hA₂ : A₂.IsHermitian) (hB₂ : B₂.IsHermitian) (hC₂ : C₂.IsHermitian)
    (hK : (C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂).PosDef)
    {X : Matrix n m ℝ} (hX : X ≠ 0) :
    gradient (twoParamRayleigh A₁ B₁ C₁ A₂ B₂ C₂) X =
      (-2 / ⟪X, twoParamM₀ B₁ C₁ B₂ C₂ X⟫_ℝ) •
        (twoParamM₁ A₁ C₁ A₂ C₂ X +
          twoParamRayleigh A₁ B₁ C₁ A₂ B₂ C₂ X • twoParamM₀ B₁ C₁ B₂ C₂ X) :=
  (hasGradientAt_twoParamRayleigh hA₁ hB₁ hC₁ hA₂ hB₂ hC₂ hK hX).gradient

/-- At any nonzero matrix `X`, the Frobenius gradient of `twoParamRayleigh` vanishes if and only if
`X` is a generalized eigenvector of `M₁(X) + R(X) • M₀(X) = 0`. -/
theorem gradient_twoParamRayleigh_eq_zero_iff
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hA₁ : A₁.IsHermitian) (hB₁ : B₁.IsHermitian) (hC₁ : C₁.IsHermitian)
    (hA₂ : A₂.IsHermitian) (hB₂ : B₂.IsHermitian) (hC₂ : C₂.IsHermitian)
    (hK : (C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂).PosDef)
    {X : Matrix n m ℝ} (hX : X ≠ 0) :
    gradient (twoParamRayleigh A₁ B₁ C₁ A₂ B₂ C₂) X = 0 ↔
      twoParamM₁ A₁ C₁ A₂ C₂ X +
        twoParamRayleigh A₁ B₁ C₁ A₂ B₂ C₂ X • twoParamM₀ B₁ C₁ B₂ C₂ X = 0 := by
  rw [gradient_twoParamRayleigh hA₁ hB₁ hC₁ hA₂ hB₂ hC₂ hK hX, smul_eq_zero]
  have hden : ⟪X, twoParamM₀ B₁ C₁ B₂ C₂ X⟫_ℝ ≠ 0 := by
    have hpos := neg_frobenius_inner_twoParamM₀_pos hK hX
    linarith
  have hcoeff : -2 / ⟪X, twoParamM₀ B₁ C₁ B₂ C₂ X⟫_ℝ ≠ 0 :=
    div_ne_zero (by norm_num) hden
  exact ⟨fun h ↦ h.resolve_left hcoeff, fun h ↦ Or.inr h⟩

end GradientFormula

/-! ### 2. Rank-one tangent space and half-step orthogonality (`C₁ = -1, C₂ = 1`) -/

section RankOneTangent

variable {n m : Type*}

/-- Tangent subspace `{vecMulVec x v + vecMulVec u y | x : n → ℝ, y : m → ℝ}` of the rank-one
matrix manifold at `vecMulVec u v`. -/
def rankOneTangentSubspace (u : n → ℝ) (v : m → ℝ) : Submodule ℝ (Matrix n m ℝ) where
  carrier := {X | ∃ (x : n → ℝ) (y : m → ℝ), X = vecMulVec x v + vecMulVec u y}
  zero_mem' := ⟨0, 0, by ext i j; simp⟩
  add_mem' := by
    rintro _ _ ⟨x₁, y₁, rfl⟩ ⟨x₂, y₂, rfl⟩
    refine ⟨x₁ + x₂, y₁ + y₂, ?_⟩
    ext i j; simp [vecMulVec_apply]; ring
  smul_mem' := by
    rintro c _ ⟨x, y, rfl⟩
    refine ⟨c • x, c • y, ?_⟩
    ext i j; simp [vecMulVec_apply]; ring

/-- Unfolded carrier description of `rankOneTangentSubspace`. -/
theorem rankOneTangentSubspace_def (u : n → ℝ) (v : m → ℝ) :
    (rankOneTangentSubspace u v : Set (Matrix n m ℝ)) =
      {X | ∃ (x : n → ℝ) (y : m → ℝ), X = vecMulVec x v + vecMulVec u y} := by
  rfl

/-- Membership in `rankOneTangentSubspace u v`. -/
@[simp, grind =]
theorem mem_rankOneTangentSubspace_iff {u : n → ℝ} {v : m → ℝ} {X : Matrix n m ℝ} :
    X ∈ rankOneTangentSubspace u v ↔
      ∃ (x : n → ℝ) (y : m → ℝ), X = vecMulVec x v + vecMulVec u y := by
  rfl

private lemma vecMulVec_ne_zero_of_ne_zero {u : n → ℝ} {v : m → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    vecMulVec u v ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  exact fun h ↦ mul_ne_zero hi hj (by simpa [vecMulVec_apply] using congr_fun₂ h i j)

section NormalizedPencil

variable [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- **Normalized rank-one gradient formula**: when `C₁ = -1` and `C₂ = 1`, for any `u ≠ 0` and
`v ≠ 0` with `lam = twoParamRayleigh A₁ B₁ (-1) A₂ B₂ 1 (vecMulVec u v)`,
`gradient (twoParamRayleigh A₁ B₁ (-1) A₂ B₂ 1) (vecMulVec u v)` equals
`(-2 / ⟪u ⊗ v, M₀(u ⊗ v)⟫_ℝ) • (u ⊗ (A₂ + lam • B₂)v + (A₁ + lam • B₁)u ⊗ v)`. -/
theorem gradient_twoParamRayleigh_vecMulVec_normalized
    {A₁ B₁ : Matrix n n ℝ} {A₂ B₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ (-1) A₂ B₂ 1)
    {u : n → ℝ} {v : m → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    let lam := twoParamRayleigh A₁ B₁ (-1) A₂ B₂ 1 (vecMulVec u v)
    gradient (twoParamRayleigh A₁ B₁ (-1) A₂ B₂ 1) (vecMulVec u v) =
      (-2 / ⟪vecMulVec u v, twoParamM₀ B₁ (-1) B₂ 1 (vecMulVec u v)⟫_ℝ) •
        (vecMulVec u ((A₂ + lam • B₂) *ᵥ v) + vecMulVec ((A₁ + lam • B₁) *ᵥ u) v) := by
  intro lam
  have hX : vecMulVec u v ≠ 0 := vecMulVec_ne_zero_of_ne_zero hu hv
  rw [gradient_twoParamRayleigh hRD.isHermitian_A₁ hRD.isHermitian_B₁ hRD.isHermitian_C₁
    hRD.isHermitian_A₂ hRD.isHermitian_B₂ hRD.isHermitian_C₂ hRD.posDef_kronecker hX]
  congr 1
  rw [twoParamM₁_vecMulVec, twoParamM₀_vecMulVec]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply,
    neg_mulVec, one_mulVec, add_mulVec, smul_mulVec, Pi.neg_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  change (A₁ *ᵥ u) i * v j - -(u i) * (A₂ *ᵥ v) j +
      lam * ((B₁ *ᵥ u) i * v j - -(u i) * (B₂ *ᵥ v) j) =
    u i * ((A₂ *ᵥ v) j + lam * (B₂ *ᵥ v) j) + ((A₁ *ᵥ u) i + lam * (B₁ *ᵥ u) i) * v j
  ring

/-- **Tangent space membership**: for `C₁ = -1` and `C₂ = 1`, the Frobenius gradient of
`twoParamRayleigh` at `vecMulVec u v` (`u ≠ 0`, `v ≠ 0`) lies in `rankOneTangentSubspace u v`. -/
theorem gradient_twoParamRayleigh_mem_rankOneTangentSubspace
    {A₁ B₁ : Matrix n n ℝ} {A₂ B₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ (-1) A₂ B₂ 1)
    {u : n → ℝ} {v : m → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    gradient (twoParamRayleigh A₁ B₁ (-1) A₂ B₂ 1) (vecMulVec u v) ∈
      rankOneTangentSubspace u v := by
  rw [gradient_twoParamRayleigh_vecMulVec_normalized hRD hu hv]
  refine Submodule.smul_mem _ _ ?_
  rw [mem_rankOneTangentSubspace_iff]
  exact ⟨_, _, add_comm _ _⟩

/-- **Unit-vector Rayleigh formula**: when `C₁ = -1`, `C₂ = 1`, `u ⬝ᵥ u = 1`, and `v ⬝ᵥ v = 1`,
`twoParamRayleigh A₁ B₁ (-1) A₂ B₂ 1 (vecMulVec u v) =
  -(quadForm A₁ u + quadForm A₂ v) / (quadForm B₁ u + quadForm B₂ v)`. -/
theorem twoParamRayleigh_vecMulVec_unit_normalized
    (A₁ B₁ : Matrix n n ℝ) (A₂ B₂ : Matrix m m ℝ)
    {u : n → ℝ} {v : m → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) :
    twoParamRayleigh A₁ B₁ (-1) A₂ B₂ 1 (vecMulVec u v) =
      -(quadForm A₁ u + quadForm A₂ v) / (quadForm B₁ u + quadForm B₂ v) := by
  rw [twoParamRayleigh_apply, twoParamM₁_vecMulVec, twoParamM₀_vecMulVec,
    inner_sub_right, inner_sub_right,
    frobenius_real_inner_vecMulVec, frobenius_real_inner_vecMulVec,
    frobenius_real_inner_vecMulVec, frobenius_real_inner_vecMulVec]
  simp only [quadForm_apply, neg_mulVec, one_mulVec, dotProduct_neg, hu, hv, mul_one,
    neg_one_mul, sub_neg_eq_add]
  rw [div_neg, neg_div]

/-- **Half-step collapse after right subproblem**: if `u ⬝ᵥ u = 1` and `(lam, v)` is an eigenpair
of `(subprobRightMat A₁ (-1) A₂ 1 u, subprobRightMetric B₁ (-1) B₂ 1 u)`, then
`lam = twoParamRayleigh A₁ B₁ (-1) A₂ B₂ 1 (vecMulVec u v)` and there exists `w : n → ℝ` with
`u ⬝ᵥ w = 0` and `gradient (twoParamRayleigh A₁ B₁ (-1) A₂ B₂ 1) (vecMulVec u v) = vecMulVec w v`.
-/
theorem gradient_twoParamRayleigh_right_step_eq_vecMulVec
    {A₁ B₁ : Matrix n n ℝ} {A₂ B₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ (-1) A₂ B₂ 1)
    {u : n → ℝ} {v : m → ℝ} {lam : ℝ}
    (hu_unit : u ⬝ᵥ u = 1)
    (hR : IsPencilEigenpair (subprobRightMat A₁ (-1) A₂ 1 u)
      (subprobRightMetric B₁ (-1) B₂ 1 u) lam v) :
    lam = twoParamRayleigh A₁ B₁ (-1) A₂ B₂ 1 (vecMulVec u v) ∧
      ∃ w : n → ℝ, u ⬝ᵥ w = 0 ∧
        gradient (twoParamRayleigh A₁ B₁ (-1) A₂ B₂ 1) (vecMulVec u v) = vecMulVec w v := by
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_unit
  have hv_ne : v ≠ 0 := hR.ne_zero
  have hQ₂ : (subprobRightMetric B₁ (-1) B₂ 1 u).PosDef :=
    subprobRightMetric_posDef hRD.isHermitian_B₂ hRD.isHermitian_C₂ hRD.posDef_kronecker hu_ne
  have hlam : lam = twoParamRayleigh A₁ B₁ (-1) A₂ B₂ 1 (vecMulVec u v) := by
    rw [twoParamRayleigh_vecMulVec_right]
    simpa only [quadForm_apply, star_trivial] using hR.eq_rayleigh_div_of_posDef hQ₂
  have h_eig : (A₂ + lam • B₂) *ᵥ v = -(quadForm A₁ u + lam * quadForm B₁ u) • v := by
    have heq := hR.mulVec_eq
    simp only [subprobRightMat_apply, subprobRightMetric_apply, quadForm_apply,
      neg_mulVec, one_mulVec, dotProduct_neg, hu_unit, sub_mulVec, smul_mulVec] at heq
    ext j
    have hj := congrFun heq j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hj
    simp only [add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, quadForm_apply, smul_eq_mul]
    linarith
  let c : ℝ := -2 / ⟪vecMulVec u v, twoParamM₀ B₁ (-1) B₂ 1 (vecMulVec u v)⟫_ℝ
  let w : n → ℝ := c • ((A₁ + lam • B₁) *ᵥ u - (quadForm A₁ u + lam * quadForm B₁ u) • u)
  refine ⟨hlam, w, ?_, ?_⟩
  · simp only [w, dotProduct_smul, dotProduct_sub, add_mulVec, smul_mulVec, dotProduct_add,
      hu_unit, quadForm_apply, smul_eq_mul]
    ring
  · rw [gradient_twoParamRayleigh_vecMulVec_normalized hRD hu_ne hv_ne, ← hlam, h_eig]
    ext i j
    simp only [w, Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul]
    ring

/-- **Subspace orthogonality after right subproblem**: under the hypotheses of
`gradient_twoParamRayleigh_right_step_eq_vecMulVec`, the gradient at `vecMulVec u v` is orthogonal
in the Frobenius inner product to `vecMulVec u y` for every `y : m → ℝ`. -/
theorem inner_gradient_twoParamRayleigh_vecMulVec_right_eq_zero
    {A₁ B₁ : Matrix n n ℝ} {A₂ B₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ (-1) A₂ B₂ 1)
    {u : n → ℝ} {v : m → ℝ} {lam : ℝ}
    (hu_unit : u ⬝ᵥ u = 1)
    (hR : IsPencilEigenpair (subprobRightMat A₁ (-1) A₂ 1 u)
      (subprobRightMetric B₁ (-1) B₂ 1 u) lam v)
    (y : m → ℝ) :
    ⟪gradient (twoParamRayleigh A₁ B₁ (-1) A₂ B₂ 1) (vecMulVec u v), vecMulVec u y⟫_ℝ = 0 := by
  obtain ⟨-, w, huw, hgrad⟩ := gradient_twoParamRayleigh_right_step_eq_vecMulVec hRD hu_unit hR
  rw [hgrad, frobenius_real_inner_vecMulVec, dotProduct_comm w u, huw, zero_mul]

/-- **Half-step collapse after left subproblem**: if `v ⬝ᵥ v = 1` and `(lam, u)` is an eigenpair of
`(subprobLeftMat A₁ (-1) A₂ 1 v, subprobLeftMetric B₁ (-1) B₂ 1 v)`, then
`lam = twoParamRayleigh A₁ B₁ (-1) A₂ B₂ 1 (vecMulVec u v)` and there exists `z : m → ℝ` with
`v ⬝ᵥ z = 0` and `gradient (twoParamRayleigh A₁ B₁ (-1) A₂ B₂ 1) (vecMulVec u v) = vecMulVec u z`.
-/
theorem gradient_twoParamRayleigh_left_step_eq_vecMulVec
    {A₁ B₁ : Matrix n n ℝ} {A₂ B₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ (-1) A₂ B₂ 1)
    {u : n → ℝ} {v : m → ℝ} {lam : ℝ}
    (hv_unit : v ⬝ᵥ v = 1)
    (hL : IsPencilEigenpair (subprobLeftMat A₁ (-1) A₂ 1 v)
      (subprobLeftMetric B₁ (-1) B₂ 1 v) lam u) :
    lam = twoParamRayleigh A₁ B₁ (-1) A₂ B₂ 1 (vecMulVec u v) ∧
      ∃ z : m → ℝ, v ⬝ᵥ z = 0 ∧
        gradient (twoParamRayleigh A₁ B₁ (-1) A₂ B₂ 1) (vecMulVec u v) = vecMulVec u z := by
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv_unit
  have hu_ne : u ≠ 0 := hL.ne_zero
  have hQ₁ : (subprobLeftMetric B₁ (-1) B₂ 1 v).PosDef :=
    subprobLeftMetric_posDef hRD.isHermitian_B₁ hRD.isHermitian_C₁ hRD.posDef_kronecker hv_ne
  have hlam : lam = twoParamRayleigh A₁ B₁ (-1) A₂ B₂ 1 (vecMulVec u v) := by
    rw [twoParamRayleigh_vecMulVec_left]
    simpa only [quadForm_apply, star_trivial] using hL.eq_rayleigh_div_of_posDef hQ₁
  have h_eig : (A₁ + lam • B₁) *ᵥ u = -(quadForm A₂ v + lam * quadForm B₂ v) • u := by
    have heq := hL.mulVec_eq
    simp only [subprobLeftMat_apply, subprobLeftMetric_apply, quadForm_apply,
      neg_mulVec, one_mulVec, hv_unit, one_smul, smul_neg, sub_neg_eq_add,
      add_mulVec, sub_mulVec, smul_mulVec] at heq
    ext i
    have hi := congrFun heq i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hi
    simp only [add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, quadForm_apply, smul_eq_mul]
    linarith
  let c : ℝ := -2 / ⟪vecMulVec u v, twoParamM₀ B₁ (-1) B₂ 1 (vecMulVec u v)⟫_ℝ
  let z : m → ℝ := c • ((A₂ + lam • B₂) *ᵥ v - (quadForm A₂ v + lam * quadForm B₂ v) • v)
  refine ⟨hlam, z, ?_, ?_⟩
  · simp only [z, dotProduct_smul, dotProduct_sub, add_mulVec, smul_mulVec, dotProduct_add,
      hv_unit, quadForm_apply, smul_eq_mul]
    ring
  · rw [gradient_twoParamRayleigh_vecMulVec_normalized hRD hu_ne hv_ne, ← hlam, h_eig]
    ext i j
    simp only [z, Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul]
    ring

/-- **Subspace orthogonality after left subproblem**: under the hypotheses of
`gradient_twoParamRayleigh_left_step_eq_vecMulVec`, the gradient at `vecMulVec u v` is orthogonal
in the Frobenius inner product to `vecMulVec x v` for every `x : n → ℝ`. -/
theorem inner_gradient_twoParamRayleigh_vecMulVec_left_eq_zero
    {A₁ B₁ : Matrix n n ℝ} {A₂ B₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ (-1) A₂ B₂ 1)
    {u : n → ℝ} {v : m → ℝ} {lam : ℝ}
    (hv_unit : v ⬝ᵥ v = 1)
    (hL : IsPencilEigenpair (subprobLeftMat A₁ (-1) A₂ 1 v)
      (subprobLeftMetric B₁ (-1) B₂ 1 v) lam u)
    (x : n → ℝ) :
    ⟪gradient (twoParamRayleigh A₁ B₁ (-1) A₂ B₂ 1) (vecMulVec u v), vecMulVec x v⟫_ℝ = 0 := by
  obtain ⟨-, z, hvz, hgrad⟩ := gradient_twoParamRayleigh_left_step_eq_vecMulVec hRD hv_unit hL
  rw [hgrad, frobenius_real_inner_vecMulVec, dotProduct_comm z v, hvz, mul_zero]

end NormalizedPencil

end RankOneTangent

/-! ### 3. Congruence reduction to `C₁ = -1, C₂ = 1` and simultaneous diagonalization -/

section CongruenceReduction

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

private lemma isHermitian_congr_transpose {p : Type*} [Fintype p]
    {M P : Matrix p p ℝ} (hM : M.IsHermitian) :
    (Pᵀ * M * P).IsHermitian :=
  isHermitian_transpose_mul_mul P hM

private lemma posDef_congr_transpose {p : Type*} [Fintype p] [DecidableEq p]
    {M P Q : Matrix p p ℝ} (hM : M.PosDef) (hQP : Q * P = 1) :
    (Pᵀ * M * P).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_transpose_mul_mul P hM.isHermitian)
    fun x hx ↦ ?_
  have hPx : P *ᵥ x ≠ 0 := fun h0 ↦ hx (by
    have := congrArg (Q *ᵥ ·) h0
    rwa [mulVec_mulVec, hQP, one_mulVec, mulVec_zero] at this)
  have hpos := hM.dotProduct_mulVec_pos hPx
  have heq : star x ⬝ᵥ ((Pᵀ * M * P) *ᵥ x) = star (P *ᵥ x) ⬝ᵥ (M *ᵥ (P *ᵥ x)) := by
    calc star x ⬝ᵥ ((Pᵀ * M * P) *ᵥ x)
        = x ⬝ᵥ (Pᵀ *ᵥ (M *ᵥ (P *ᵥ x))) := by
          simp only [star_trivial, mulVec_mulVec, Matrix.mul_assoc]
      _ = (P *ᵥ x) ⬝ᵥ (M *ᵥ (P *ᵥ x)) := by rw [dotProduct_mulVec, vecMul_transpose]
      _ = star (P *ᵥ x) ⬝ᵥ (M *ᵥ (P *ᵥ x)) := by simp only [star_trivial]
  rwa [heq]

private lemma quadForm_congr_transpose {p : Type*} [Fintype p] [DecidableEq p]
    (M R S : Matrix p p ℝ) (hRS : R * S = 1) (w : p → ℝ) :
    quadForm (Rᵀ * M * R) (S *ᵥ w) = quadForm M w := by
  have hRSw : R *ᵥ (S *ᵥ w) = w := by rw [mulVec_mulVec, hRS, one_mulVec]
  calc quadForm (Rᵀ * M * R) (S *ᵥ w)
      = (S *ᵥ w) ⬝ᵥ (Rᵀ *ᵥ (M *ᵥ (R *ᵥ (S *ᵥ w)))) := by
          simp only [quadForm_apply, mulVec_mulVec, Matrix.mul_assoc]
    _ = (S *ᵥ w) ⬝ᵥ (Rᵀ *ᵥ (M *ᵥ w)) := by rw [hRSw]
    _ = (R *ᵥ (S *ᵥ w)) ⬝ᵥ (M *ᵥ w) := by rw [dotProduct_mulVec, vecMul_transpose]
    _ = quadForm M w := by rw [hRSw, quadForm_apply]

private lemma isPencilEigenpair_congr_transpose_iff {p : Type*} [Fintype p] [DecidableEq p]
    {P Q R S : Matrix p p ℝ} (hRS : R * S = 1)
    {lam : ℝ} {w : p → ℝ} :
    IsPencilEigenpair (Rᵀ * P * R) (Rᵀ * Q * R) lam (S *ᵥ w) ↔
      IsPencilEigenpair P Q lam w := by
  have hRSw : R *ᵥ (S *ᵥ w) = w := by rw [mulVec_mulVec, hRS, one_mulVec]
  have hStRt : Sᵀ * Rᵀ = 1 := by
    simpa only [transpose_mul, transpose_one] using congrArg transpose hRS
  rw [isPencilEigenpair_iff, isPencilEigenpair_iff]
  constructor
  · rintro ⟨hSw, heq⟩
    have hw : w ≠ 0 := fun h0 ↦ hSw (by simp [h0])
    refine ⟨hw, ?_⟩
    have hS := congrArg (Sᵀ *ᵥ ·) heq
    have hL : Sᵀ *ᵥ ((Rᵀ * P * R) *ᵥ (S *ᵥ w)) = P *ᵥ w := by
      calc Sᵀ *ᵥ ((Rᵀ * P * R) *ᵥ (S *ᵥ w))
          = (Sᵀ * Rᵀ) *ᵥ (P *ᵥ (R *ᵥ (S *ᵥ w))) := by
              simp only [mulVec_mulVec, Matrix.mul_assoc]
        _ = P *ᵥ w := by rw [hStRt, hRSw, one_mulVec]
    have hR : Sᵀ *ᵥ (lam • ((Rᵀ * Q * R) *ᵥ (S *ᵥ w))) = lam • (Q *ᵥ w) := by
      calc Sᵀ *ᵥ (lam • ((Rᵀ * Q * R) *ᵥ (S *ᵥ w)))
          = lam • ((Sᵀ * Rᵀ) *ᵥ (Q *ᵥ (R *ᵥ (S *ᵥ w)))) := by
              rw [mulVec_smul]; simp only [mulVec_mulVec, Matrix.mul_assoc]
        _ = lam • (Q *ᵥ w) := by rw [hStRt, hRSw, one_mulVec]
    rwa [hL, hR] at hS
  · rintro ⟨hw, heq⟩
    have hSw : S *ᵥ w ≠ 0 := fun h0 ↦ hw (by
      have := congrArg (R *ᵥ ·) h0
      rwa [mulVec_mulVec, hRS, one_mulVec, mulVec_zero] at this)
    refine ⟨hSw, ?_⟩
    have hRHS : (Rᵀ * Q * R) *ᵥ (S *ᵥ w) = Rᵀ *ᵥ (Q *ᵥ w) := by
      calc (Rᵀ * Q * R) *ᵥ (S *ᵥ w) = Rᵀ *ᵥ (Q *ᵥ (R *ᵥ (S *ᵥ w))) := by
            simp only [mulVec_mulVec, Matrix.mul_assoc]
        _ = Rᵀ *ᵥ (Q *ᵥ w) := by rw [hRSw]
    calc (Rᵀ * P * R) *ᵥ (S *ᵥ w) = Rᵀ *ᵥ (P *ᵥ (R *ᵥ (S *ᵥ w))) := by
          simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = Rᵀ *ᵥ (lam • (Q *ᵥ w)) := by rw [hRSw, heq]
      _ = lam • ((Rᵀ * Q * R) *ᵥ (S *ᵥ w)) := by rw [mulVec_smul, hRHS]

private lemma isUnit_det_of_mul_eq_one {p : Type*} [Fintype p] [DecidableEq p]
    {R S : Matrix p p ℝ} (hRS : R * S = 1) : IsUnit R.det :=
  isUnit_iff_ne_zero.mpr fun h0 ↦ by
    have h1 : R.det * S.det = 1 := by rw [← det_mul, hRS, det_one]
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1

private lemma pencilNormalized_eigenvaluesInc_congr_transpose
    {p : Type*} [Fintype p] [DecidableEq p]
    {P Q R S : Matrix p p ℝ} (hP : P.IsHermitian) (hQ : Q.PosDef)
    (hSR : S * R = 1) (hRS : R * S = 1) (k : Fin (Fintype.card p)) :
    (isHermitian_pencilNormalized (isHermitian_transpose_mul_mul R hP)
      (Rᵀ * Q * R) (1 : Matrix p p ℝ)).eigenvaluesInc k =
      (isHermitian_pencilNormalized hP Q (1 : Matrix p p ℝ)).eigenvaluesInc k := by
  let lam := (isHermitian_pencilNormalized hP Q (1 : Matrix p p ℝ)).eigenvaluesInc k
  have hQR : (Rᵀ * Q * R).PosDef := posDef_congr_transpose hQ hSR
  have hPR : (Rᵀ * P * R).IsHermitian := isHermitian_transpose_mul_mul R hP
  have hunitR : IsUnit R.det := isUnit_det_of_mul_eq_one hRS
  rw [pencilNormalized_eigenvaluesInc_eq_iff_sub_smul_eigenvaluesInc_eq_zero hPR hQR lam k]
  have hsub : Rᵀ * P * R - lam • (Rᵀ * Q * R) = Rᵀ * (P - lam • Q) * R := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hM : (P - lam • Q).IsHermitian := hP.sub (hQ.isHermitian.smul (IsSelfAdjoint.all lam))
  rw [IsHermitian.eigenvaluesInc_congr hsub _ (isHermitian_transpose_mul_mul R hM),
    eigenvaluesInc_transpose_mul_mul_eq_zero_iff hM hunitR k]
  exact (pencilNormalized_eigenvaluesInc_eq_iff_sub_smul_eigenvaluesInc_eq_zero hP hQ lam k).mp rfl

/-- Invertible congruence `(M₁ ↦ R₁ᵀ * M₁ * R₁, M₂ ↦ R₂ᵀ * M₂ * R₂)` preserves
`IsRightDefinite`. -/
theorem isRightDefinite_congr_transpose
    {A₁ B₁ C₁ R₁ S₁ : Matrix n n ℝ} {A₂ B₂ C₂ R₂ S₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂)
    (hS₁R₁ : S₁ * R₁ = 1) (hS₂R₂ : S₂ * R₂ = 1) :
    IsRightDefinite (R₁ᵀ * A₁ * R₁) (R₁ᵀ * B₁ * R₁) (R₁ᵀ * C₁ * R₁)
      (R₂ᵀ * A₂ * R₂) (R₂ᵀ * B₂ * R₂) (R₂ᵀ * C₂ * R₂) := by
  have hnegC₁ : (-(R₁ᵀ * C₁ * R₁)).PosDef := by
    rw [show -(R₁ᵀ * C₁ * R₁) = R₁ᵀ * (-C₁) * R₁ by simp]
    exact posDef_congr_transpose hRD.posDef_neg_C₁ hS₁R₁
  have hC₂ : (R₂ᵀ * C₂ * R₂).PosDef := posDef_congr_transpose hRD.posDef_C₂ hS₂R₂
  have hK_eq : (R₁ᵀ * C₁ * R₁) ⊗ₖ (R₂ᵀ * B₂ * R₂) - (R₁ᵀ * B₁ * R₁) ⊗ₖ (R₂ᵀ * C₂ * R₂) =
      (R₁ ⊗ₖ R₂)ᵀ * (C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂) * (R₁ ⊗ₖ R₂) := by
    rw [← kroneckerMap_transpose, mul_kronecker_mul, mul_kronecker_mul,
      Matrix.mul_sub, Matrix.sub_mul, mul_kronecker_mul, mul_kronecker_mul]
  have hSR_kron : (S₁ ⊗ₖ S₂) * (R₁ ⊗ₖ R₂) = 1 := by
    rw [← mul_kronecker_mul, hS₁R₁, hS₂R₂, one_kronecker_one]
  refine ⟨isHermitian_transpose_mul_mul R₁ hRD.isHermitian_A₁,
    isHermitian_transpose_mul_mul R₁ hRD.isHermitian_B₁,
    isHermitian_transpose_mul_mul R₂ hRD.isHermitian_A₂,
    isHermitian_transpose_mul_mul R₂ hRD.isHermitian_B₂,
    hnegC₁, hC₂, ?_⟩
  rw [hK_eq]
  exact posDef_congr_transpose hRD.posDef_kronecker hSR_kron

/-- Invertible congruence preserves real two-parameter eigenpairs via `u ↦ S₁ *ᵥ u`,
`v ↦ S₂ *ᵥ v`. -/
theorem isTwoParamEigenpair_congr_transpose_iff
    {A₁ B₁ C₁ R₁ S₁ : Matrix n n ℝ} {A₂ B₂ C₂ R₂ S₂ : Matrix m m ℝ}
    (hR₁S₁ : R₁ * S₁ = 1) (hR₂S₂ : R₂ * S₂ = 1)
    {lam mu : ℝ} {u : n → ℝ} {v : m → ℝ} :
    IsTwoParamEigenpair (R₁ᵀ * A₁ * R₁) (R₁ᵀ * B₁ * R₁) (R₁ᵀ * C₁ * R₁)
      (R₂ᵀ * A₂ * R₂) (R₂ᵀ * B₂ * R₂) (R₂ᵀ * C₂ * R₂) lam mu (S₁ *ᵥ u) (S₂ *ᵥ v) ↔
      IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam mu u v := by
  have hRSw₁ : R₁ *ᵥ (S₁ *ᵥ u) = u := by rw [mulVec_mulVec, hR₁S₁, one_mulVec]
  have hRSw₂ : R₂ *ᵥ (S₂ *ᵥ v) = v := by rw [mulVec_mulVec, hR₂S₂, one_mulVec]
  have hStRt₁ : S₁ᵀ * R₁ᵀ = 1 := by
    simpa only [transpose_mul, transpose_one] using congrArg transpose hR₁S₁
  have hStRt₂ : S₂ᵀ * R₂ᵀ = 1 := by
    simpa only [transpose_mul, transpose_one] using congrArg transpose hR₂S₂
  have hcomb₁ : R₁ᵀ * A₁ * R₁ + lam • (R₁ᵀ * B₁ * R₁) + mu • (R₁ᵀ * C₁ * R₁) =
      R₁ᵀ * (A₁ + lam • B₁ + mu • C₁) * R₁ := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hcomb₂ : R₂ᵀ * A₂ * R₂ + lam • (R₂ᵀ * B₂ * R₂) + mu • (R₂ᵀ * C₂ * R₂) =
      R₂ᵀ * (A₂ + lam • B₂ + mu • C₂) * R₂ := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [isTwoParamEigenpair_real_iff, isTwoParamEigenpair_real_iff, hcomb₁, hcomb₂]
  constructor
  · rintro ⟨hSu, hSv, heq₁, heq₂⟩
    refine ⟨fun h0 ↦ hSu (by simp [h0]), fun h0 ↦ hSv (by simp [h0]), ?_, ?_⟩
    · have h := congrArg (S₁ᵀ *ᵥ ·) heq₁
      calc (A₁ + lam • B₁ + mu • C₁) *ᵥ u
          = (S₁ᵀ * R₁ᵀ) *ᵥ ((A₁ + lam • B₁ + mu • C₁) *ᵥ (R₁ *ᵥ (S₁ *ᵥ u))) := by
              rw [hStRt₁, hRSw₁, one_mulVec]
        _ = S₁ᵀ *ᵥ ((R₁ᵀ * (A₁ + lam • B₁ + mu • C₁) * R₁) *ᵥ (S₁ *ᵥ u)) := by
              simp only [mulVec_mulVec, Matrix.mul_assoc]
        _ = 0 := by rw [h, mulVec_zero]
    · have h := congrArg (S₂ᵀ *ᵥ ·) heq₂
      calc (A₂ + lam • B₂ + mu • C₂) *ᵥ v
          = (S₂ᵀ * R₂ᵀ) *ᵥ ((A₂ + lam • B₂ + mu • C₂) *ᵥ (R₂ *ᵥ (S₂ *ᵥ v))) := by
              rw [hStRt₂, hRSw₂, one_mulVec]
        _ = S₂ᵀ *ᵥ ((R₂ᵀ * (A₂ + lam • B₂ + mu • C₂) * R₂) *ᵥ (S₂ *ᵥ v)) := by
              simp only [mulVec_mulVec, Matrix.mul_assoc]
        _ = 0 := by rw [h, mulVec_zero]
  · rintro ⟨hu, hv, heq₁, heq₂⟩
    refine ⟨fun h0 ↦ hu (by have := congrArg (R₁ *ᵥ ·) h0
                            rwa [mulVec_mulVec, hR₁S₁, one_mulVec, mulVec_zero] at this),
      fun h0 ↦ hv (by have := congrArg (R₂ *ᵥ ·) h0
                      rwa [mulVec_mulVec, hR₂S₂, one_mulVec, mulVec_zero] at this), ?_, ?_⟩
    · calc (R₁ᵀ * (A₁ + lam • B₁ + mu • C₁) * R₁) *ᵥ (S₁ *ᵥ u)
          = R₁ᵀ *ᵥ ((A₁ + lam • B₁ + mu • C₁) *ᵥ (R₁ *ᵥ (S₁ *ᵥ u))) := by
              simp only [mulVec_mulVec, Matrix.mul_assoc]
        _ = 0 := by rw [hRSw₁, heq₁, mulVec_zero]
    · calc (R₂ᵀ * (A₂ + lam • B₂ + mu • C₂) * R₂) *ᵥ (S₂ *ᵥ v)
          = R₂ᵀ *ᵥ ((A₂ + lam • B₂ + mu • C₂) *ᵥ (R₂ *ᵥ (S₂ *ᵥ v))) := by
              simp only [mulVec_mulVec, Matrix.mul_assoc]
        _ = 0 := by rw [hRSw₂, heq₂, mulVec_zero]

/-- Invertible congruence preserves `HasTwoParamIndex`. -/
theorem hasTwoParamIndex_congr_transpose_iff
    {A₁ B₁ C₁ R₁ S₁ : Matrix n n ℝ} {A₂ B₂ C₂ R₂ S₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂)
    (hR₁S₁ : R₁ * S₁ = 1) (hR₂S₂ : R₂ * S₂ = 1)
    {i : Fin (Fintype.card n)} {j : Fin (Fintype.card m)} {lam mu : ℝ} :
    HasTwoParamIndex (R₁ᵀ * A₁ * R₁) (R₁ᵀ * B₁ * R₁) (R₁ᵀ * C₁ * R₁)
      (R₂ᵀ * A₂ * R₂) (R₂ᵀ * B₂ * R₂) (R₂ᵀ * C₂ * R₂) i j lam mu ↔
      HasTwoParamIndex A₁ B₁ C₁ A₂ B₂ C₂ i j lam mu := by
  have hunit₁ : IsUnit R₁.det := isUnit_det_of_mul_eq_one hR₁S₁
  have hunit₂ : IsUnit R₂.det := isUnit_det_of_mul_eq_one hR₂S₂
  have hM₁ : (A₁ + lam • B₁ + mu • C₁).IsHermitian :=
    (hRD.isHermitian_A₁.add (hRD.isHermitian_B₁.smul (IsSelfAdjoint.all lam))).add
      (hRD.isHermitian_C₁.smul (IsSelfAdjoint.all mu))
  have hM₂ : (A₂ + lam • B₂ + mu • C₂).IsHermitian :=
    (hRD.isHermitian_A₂.add (hRD.isHermitian_B₂.smul (IsSelfAdjoint.all lam))).add
      (hRD.isHermitian_C₂.smul (IsSelfAdjoint.all mu))
  have hcomb₁ : R₁ᵀ * A₁ * R₁ + lam • (R₁ᵀ * B₁ * R₁) + mu • (R₁ᵀ * C₁ * R₁) =
      R₁ᵀ * (A₁ + lam • B₁ + mu • C₁) * R₁ := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hcomb₂ : R₂ᵀ * A₂ * R₂ + lam • (R₂ᵀ * B₂ * R₂) + mu • (R₂ᵀ * C₂ * R₂) =
      R₂ᵀ * (A₂ + lam • B₂ + mu • C₂) * R₂ := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hM₁' : (R₁ᵀ * A₁ * R₁ + lam • (R₁ᵀ * B₁ * R₁) + mu • (R₁ᵀ * C₁ * R₁)).IsHermitian :=
    hcomb₁ ▸ isHermitian_transpose_mul_mul R₁ hM₁
  have hM₂' : (R₂ᵀ * A₂ * R₂ + lam • (R₂ᵀ * B₂ * R₂) + mu • (R₂ᵀ * C₂ * R₂)).IsHermitian :=
    hcomb₂ ▸ isHermitian_transpose_mul_mul R₂ hM₂
  rw [hasTwoParamIndex_iff, hasTwoParamIndex_iff]
  constructor
  · rintro ⟨h₁, h₂, hi, hj⟩
    rw [IsHermitian.eigenvaluesInc_congr hcomb₁ h₁ (isHermitian_transpose_mul_mul R₁ hM₁),
      eigenvaluesInc_transpose_mul_mul_eq_zero_iff hM₁ hunit₁ i] at hi
    rw [IsHermitian.eigenvaluesInc_congr hcomb₂ h₂ (isHermitian_transpose_mul_mul R₂ hM₂),
      eigenvaluesInc_transpose_mul_mul_eq_zero_iff hM₂ hunit₂ j] at hj
    exact ⟨hM₁, hM₂, hi, hj⟩
  · rintro ⟨h₁, h₂, hi, hj⟩
    refine ⟨hM₁', hM₂', ?_, ?_⟩
    · rw [IsHermitian.eigenvaluesInc_congr hcomb₁ hM₁' (isHermitian_transpose_mul_mul R₁ hM₁),
        eigenvaluesInc_transpose_mul_mul_eq_zero_iff hM₁ hunit₁ i]
      simpa only [IsHermitian.eigenvaluesInc_congr rfl hM₁ h₁] using hi
    · rw [IsHermitian.eigenvaluesInc_congr hcomb₂ hM₂' (isHermitian_transpose_mul_mul R₂ hM₂),
        eigenvaluesInc_transpose_mul_mul_eq_zero_iff hM₂ hunit₂ j]
      simpa only [IsHermitian.eigenvaluesInc_congr rfl hM₂ h₂] using hj

/-- Invertible congruence preserves `IsAlternatingSeq` via `u k ↦ S₁ *ᵥ u k`,
`v k ↦ S₂ *ᵥ v k`. -/
theorem isAlternatingSeq_congr_transpose_iff
    {A₁ B₁ C₁ R₁ S₁ : Matrix n n ℝ} {A₂ B₂ C₂ R₂ S₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂)
    (hS₁R₁ : S₁ * R₁ = 1) (hR₁S₁ : R₁ * S₁ = 1)
    (hS₂R₂ : S₂ * R₂ = 1) (hR₂S₂ : R₂ * S₂ = 1)
    {i : Fin (Fintype.card n)} {j : Fin (Fintype.card m)}
    {u : ℕ → n → ℝ} {v : ℕ → m → ℝ} {lam : ℕ → ℝ} :
    IsAlternatingSeq (R₁ᵀ * A₁ * R₁) (R₁ᵀ * B₁ * R₁) (R₁ᵀ * C₁ * R₁)
      (R₂ᵀ * A₂ * R₂) (R₂ᵀ * B₂ * R₂) (R₂ᵀ * C₂ * R₂)
      i j (fun k ↦ S₁ *ᵥ u k) (fun k ↦ S₂ *ᵥ v k) lam ↔
      IsAlternatingSeq A₁ B₁ C₁ A₂ B₂ C₂ i j u v lam := by
  have hRD' := isRightDefinite_congr_transpose hRD hS₁R₁ hS₂R₂
  rw [hRD'.isAlternatingSeq_iff, hRD.isAlternatingSeq_iff]
  have hu0_iff : S₁ *ᵥ u 0 ≠ 0 ↔ u 0 ≠ 0 :=
    ⟨fun h h0 ↦ h (by simp [h0]),
      fun h h0 ↦ h (by have := congrArg (R₁ *ᵥ ·) h0
                       rwa [mulVec_mulVec, hR₁S₁, one_mulVec, mulVec_zero] at this)⟩
  have hPL : ∀ w : m → ℝ,
      subprobLeftMat (R₁ᵀ * A₁ * R₁) (R₁ᵀ * C₁ * R₁) (R₂ᵀ * A₂ * R₂) (R₂ᵀ * C₂ * R₂) (S₂ *ᵥ w) =
        R₁ᵀ * subprobLeftMat A₁ C₁ A₂ C₂ w * R₁ := fun w ↦ by
    simp only [subprobLeftMat_apply, quadForm_congr_transpose _ _ _ hR₂S₂,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hQL : ∀ w : m → ℝ,
      subprobLeftMetric (R₁ᵀ * B₁ * R₁) (R₁ᵀ * C₁ * R₁) (R₂ᵀ * B₂ * R₂) (R₂ᵀ * C₂ * R₂) (S₂ *ᵥ w) =
        R₁ᵀ * subprobLeftMetric B₁ C₁ B₂ C₂ w * R₁ := fun w ↦ by
    simp only [subprobLeftMetric_apply, quadForm_congr_transpose _ _ _ hR₂S₂,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hPR : ∀ w : n → ℝ,
      subprobRightMat (R₁ᵀ * A₁ * R₁) (R₁ᵀ * C₁ * R₁) (R₂ᵀ * A₂ * R₂) (R₂ᵀ * C₂ * R₂) (S₁ *ᵥ w) =
        R₂ᵀ * subprobRightMat A₁ C₁ A₂ C₂ w * R₂ := fun w ↦ by
    simp only [subprobRightMat_apply, quadForm_congr_transpose _ _ _ hR₁S₁,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hQR : ∀ w : n → ℝ,
      subprobRightMetric (R₁ᵀ * B₁ * R₁) (R₁ᵀ * C₁ * R₁) (R₂ᵀ * B₂ * R₂) (R₂ᵀ * C₂ * R₂) (S₁ *ᵥ w) =
        R₂ᵀ * subprobRightMetric B₁ C₁ B₂ C₂ w * R₂ := fun w ↦ by
    simp only [subprobRightMetric_apply, quadForm_congr_transpose _ _ _ hR₁S₁,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  constructor
  · rintro ⟨hu₀', hstep⟩
    have hu₀ : u 0 ≠ 0 := hu0_iff.mp hu₀'
    have hu_ne : ∀ k : ℕ, u k ≠ 0 := fun k ↦ by
      induction k with
      | zero => exact hu₀
      | succ k _ =>
        have hL := (hstep k).2.1
        rw [hPL, hQL, isPencilEigenpair_congr_transpose_iff hR₁S₁] at hL
        exact hL.ne_zero
    refine ⟨hu₀, fun k ↦ ?_⟩
    obtain ⟨⟨lamR, hR_pair, hR_idx⟩, hL_pair, hL_idx⟩ := hstep k
    rw [hPR, hQR, isPencilEigenpair_congr_transpose_iff hR₂S₂] at hR_pair
    rw [hPL, hQL, isPencilEigenpair_congr_transpose_iff hR₁S₁] at hL_pair
    have hQ₂_pd := subprobRightMetric_posDef hRD.isHermitian_B₂ hRD.isHermitian_C₂
      hRD.posDef_kronecker (hu_ne k)
    have hQ₁_pd := subprobLeftMetric_posDef hRD.isHermitian_B₁ hRD.isHermitian_C₁
      hRD.posDef_kronecker hR_pair.ne_zero
    have hP₂_h := isHermitian_subprobRightMat A₁ C₁ hRD.isHermitian_A₂ hRD.isHermitian_C₂ (u k)
    have hP₁_h := isHermitian_subprobLeftMat A₂ C₂ hRD.isHermitian_A₁ hRD.isHermitian_C₁ (v (k + 1))
    have hR_eq : (isHermitian_pencilNormalized hP₂_h
        (subprobRightMetric B₁ C₁ B₂ C₂ (u k)) 1).eigenvaluesInc j = lamR := by
      rw [← pencilNormalized_eigenvaluesInc_congr_transpose hP₂_h hQ₂_pd hS₂R₂ hR₂S₂ j]
      have hcongr : pencilNormalized
          (subprobRightMat (R₁ᵀ * A₁ * R₁) (R₁ᵀ * C₁ * R₁) (R₂ᵀ * A₂ * R₂)
            (R₂ᵀ * C₂ * R₂) (S₁ *ᵥ u k))
          (subprobRightMetric (R₁ᵀ * B₁ * R₁) (R₁ᵀ * C₁ * R₁) (R₂ᵀ * B₂ * R₂)
            (R₂ᵀ * C₂ * R₂) (S₁ *ᵥ u k)) (1 : Matrix m m ℝ) =
          pencilNormalized (R₂ᵀ * subprobRightMat A₁ C₁ A₂ C₂ (u k) * R₂)
            (R₂ᵀ * subprobRightMetric B₁ C₁ B₂ C₂ (u k) * R₂) (1 : Matrix m m ℝ) := by
        rw [hPR, hQR]
      rw [IsHermitian.eigenvaluesInc_congr hcongr.symm _
        (isHermitian_pencilNormalized
          (isHermitian_subprobRightMat _ _ hRD'.isHermitian_A₂ hRD'.isHermitian_C₂ (S₁ *ᵥ u k))
          _ 1)]
      exact hR_idx
    have hL_eq : (isHermitian_pencilNormalized hP₁_h
        (subprobLeftMetric B₁ C₁ B₂ C₂ (v (k + 1))) 1).eigenvaluesInc i = lam (k + 1) := by
      rw [← pencilNormalized_eigenvaluesInc_congr_transpose hP₁_h hQ₁_pd hS₁R₁ hR₁S₁ i]
      have hcongr : pencilNormalized
          (subprobLeftMat (R₁ᵀ * A₁ * R₁) (R₁ᵀ * C₁ * R₁) (R₂ᵀ * A₂ * R₂)
            (R₂ᵀ * C₂ * R₂) (S₂ *ᵥ v (k + 1)))
          (subprobLeftMetric (R₁ᵀ * B₁ * R₁) (R₁ᵀ * C₁ * R₁) (R₂ᵀ * B₂ * R₂)
            (R₂ᵀ * C₂ * R₂) (S₂ *ᵥ v (k + 1))) (1 : Matrix n n ℝ) =
          pencilNormalized (R₁ᵀ * subprobLeftMat A₁ C₁ A₂ C₂ (v (k + 1)) * R₁)
            (R₁ᵀ * subprobLeftMetric B₁ C₁ B₂ C₂ (v (k + 1)) * R₁) (1 : Matrix n n ℝ) := by
        rw [hPL, hQL]
      rw [IsHermitian.eigenvaluesInc_congr hcongr.symm _
        (isHermitian_pencilNormalized
          (isHermitian_subprobLeftMat _ _ hRD'.isHermitian_A₁ hRD'.isHermitian_C₁ (S₂ *ᵥ v (k + 1)))
          _ 1)]
      exact hL_idx
    exact ⟨⟨lamR, hR_pair, hR_eq⟩, hL_pair, hL_eq⟩
  · rintro ⟨hu₀, hstep⟩
    have hu_ne : ∀ k : ℕ, u k ≠ 0 := fun k ↦ by
      induction k with | zero => exact hu₀ | succ k _ => exact (hstep k).2.1.ne_zero
    refine ⟨hu0_iff.mpr hu₀, fun k ↦ ?_⟩
    obtain ⟨⟨lamR, hR_pair, hR_idx⟩, hL_pair, hL_idx⟩ := hstep k
    have hQ₂_pd := subprobRightMetric_posDef hRD.isHermitian_B₂ hRD.isHermitian_C₂
      hRD.posDef_kronecker (hu_ne k)
    have hQ₁_pd := subprobLeftMetric_posDef hRD.isHermitian_B₁ hRD.isHermitian_C₁
      hRD.posDef_kronecker hR_pair.ne_zero
    have hP₂_h := isHermitian_subprobRightMat A₁ C₁ hRD.isHermitian_A₂ hRD.isHermitian_C₂ (u k)
    have hP₁_h := isHermitian_subprobLeftMat A₂ C₂ hRD.isHermitian_A₁ hRD.isHermitian_C₁ (v (k + 1))
    have hR_pair' : IsPencilEigenpair
        (subprobRightMat (R₁ᵀ * A₁ * R₁) (R₁ᵀ * C₁ * R₁) (R₂ᵀ * A₂ * R₂)
          (R₂ᵀ * C₂ * R₂) (S₁ *ᵥ u k))
        (subprobRightMetric (R₁ᵀ * B₁ * R₁) (R₁ᵀ * C₁ * R₁) (R₂ᵀ * B₂ * R₂)
          (R₂ᵀ * C₂ * R₂) (S₁ *ᵥ u k)) lamR (S₂ *ᵥ v (k + 1)) := by
      rw [hPR, hQR, isPencilEigenpair_congr_transpose_iff hR₂S₂]
      exact hR_pair
    have hL_pair' : IsPencilEigenpair
        (subprobLeftMat (R₁ᵀ * A₁ * R₁) (R₁ᵀ * C₁ * R₁) (R₂ᵀ * A₂ * R₂)
          (R₂ᵀ * C₂ * R₂) (S₂ *ᵥ v (k + 1)))
        (subprobLeftMetric (R₁ᵀ * B₁ * R₁) (R₁ᵀ * C₁ * R₁) (R₂ᵀ * B₂ * R₂)
          (R₂ᵀ * C₂ * R₂) (S₂ *ᵥ v (k + 1))) (lam (k + 1)) (S₁ *ᵥ u (k + 1)) := by
      rw [hPL, hQL, isPencilEigenpair_congr_transpose_iff hR₁S₁]
      exact hL_pair
    have hR_idx' : (isHermitian_pencilNormalized
        (isHermitian_subprobRightMat (R₁ᵀ * A₁ * R₁) (R₁ᵀ * C₁ * R₁)
          hRD'.isHermitian_A₂ hRD'.isHermitian_C₂ (S₁ *ᵥ u k))
        (subprobRightMetric (R₁ᵀ * B₁ * R₁) (R₁ᵀ * C₁ * R₁) (R₂ᵀ * B₂ * R₂)
          (R₂ᵀ * C₂ * R₂) (S₁ *ᵥ u k)) 1).eigenvaluesInc j = lamR := by
      have hcongr : pencilNormalized
          (subprobRightMat (R₁ᵀ * A₁ * R₁) (R₁ᵀ * C₁ * R₁) (R₂ᵀ * A₂ * R₂)
            (R₂ᵀ * C₂ * R₂) (S₁ *ᵥ u k))
          (subprobRightMetric (R₁ᵀ * B₁ * R₁) (R₁ᵀ * C₁ * R₁) (R₂ᵀ * B₂ * R₂)
            (R₂ᵀ * C₂ * R₂) (S₁ *ᵥ u k)) (1 : Matrix m m ℝ) =
          pencilNormalized (R₂ᵀ * subprobRightMat A₁ C₁ A₂ C₂ (u k) * R₂)
            (R₂ᵀ * subprobRightMetric B₁ C₁ B₂ C₂ (u k) * R₂) (1 : Matrix m m ℝ) := by
        rw [hPR, hQR]
      rw [IsHermitian.eigenvaluesInc_congr hcongr _
          (isHermitian_pencilNormalized (isHermitian_transpose_mul_mul R₂ hP₂_h) _ 1),
        pencilNormalized_eigenvaluesInc_congr_transpose hP₂_h hQ₂_pd hS₂R₂ hR₂S₂ j]
      exact hR_idx
    have hL_idx' : (isHermitian_pencilNormalized
        (isHermitian_subprobLeftMat (R₂ᵀ * A₂ * R₂) (R₂ᵀ * C₂ * R₂)
          hRD'.isHermitian_A₁ hRD'.isHermitian_C₁ (S₂ *ᵥ v (k + 1)))
        (subprobLeftMetric (R₁ᵀ * B₁ * R₁) (R₁ᵀ * C₁ * R₁) (R₂ᵀ * B₂ * R₂)
          (R₂ᵀ * C₂ * R₂) (S₂ *ᵥ v (k + 1))) 1).eigenvaluesInc i = lam (k + 1) := by
      have hcongr : pencilNormalized
          (subprobLeftMat (R₁ᵀ * A₁ * R₁) (R₁ᵀ * C₁ * R₁) (R₂ᵀ * A₂ * R₂)
            (R₂ᵀ * C₂ * R₂) (S₂ *ᵥ v (k + 1)))
          (subprobLeftMetric (R₁ᵀ * B₁ * R₁) (R₁ᵀ * C₁ * R₁) (R₂ᵀ * B₂ * R₂)
            (R₂ᵀ * C₂ * R₂) (S₂ *ᵥ v (k + 1))) (1 : Matrix n n ℝ) =
          pencilNormalized (R₁ᵀ * subprobLeftMat A₁ C₁ A₂ C₂ (v (k + 1)) * R₁)
            (R₁ᵀ * subprobLeftMetric B₁ C₁ B₂ C₂ (v (k + 1)) * R₁) (1 : Matrix n n ℝ) := by
        rw [hPL, hQL]
      rw [IsHermitian.eigenvaluesInc_congr hcongr _
          (isHermitian_pencilNormalized (isHermitian_transpose_mul_mul R₁ hP₁_h) _ 1),
        pencilNormalized_eigenvaluesInc_congr_transpose hP₁_h hQ₁_pd hS₁R₁ hR₁S₁ i]
      exact hL_idx
    exact ⟨⟨lamR, hR_pair', hR_idx'⟩, hL_pair', hL_idx'⟩

private lemma exists_symm_sqrt_inv {p : Type*} [Fintype p] [DecidableEq p]
    {M : Matrix p p ℝ} (hM : M.PosDef) :
    ∃ S R : Matrix p p ℝ, Sᵀ = S ∧ Rᵀ = R ∧ S * S = M ∧ S * R = 1 ∧ R * S = 1 := by
  let S : Matrix p p ℝ := CFC.sqrt M
  obtain ⟨hS_pd, hS_det⟩ := hM.posDef_cfcSqrt
  let R : Matrix p p ℝ := S⁻¹
  have hSR : S * R = 1 := Matrix.mul_nonsing_inv S hS_det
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
  exact ⟨S, R, hS_tr, hR_tr, CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg, hSR, hRS⟩

private lemma exists_orthog_diagonalize {p : Type*} [Fintype p] [DecidableEq p]
    {M : Matrix p p ℝ} (hM : M.IsHermitian) :
    ∃ (U : Matrix p p ℝ) (d : p → ℝ),
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ Uᵀ * M * U = diagonal d := by
  let b := hM.eigenvectorBasis
  let U : Matrix p p ℝ := Matrix.of fun i j ↦ b j i
  have horth : ∀ j₁ j₂ : p, (fun i ↦ b j₁ i) ⬝ᵥ (fun i ↦ b j₂ i) = if j₁ = j₂ then 1 else 0 := by
    intro j₁ j₂
    have h := orthonormal_iff_ite.mp b.orthonormal j₁ j₂
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] using h
  have hUtU : Uᵀ * U = 1 := by
    ext j₁ j₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa only [transpose_apply, U, of_apply, dotProduct] using horth j₁ j₂
  have hUUt : U * Uᵀ = 1 := mul_eq_one_comm.mp hUtU
  have hMU : M * U = U * diagonal hM.eigenvalues := by
    ext i j
    rw [Matrix.mul_apply, mul_diagonal]
    have heig := congrFun (hM.mulVec_eigenvectorBasis j) i
    simpa only [mulVec, dotProduct, U, of_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using heig
  have hdiag : Uᵀ * M * U = diagonal hM.eigenvalues := by
    calc Uᵀ * M * U = Uᵀ * (M * U) := Matrix.mul_assoc _ _ _
      _ = (Uᵀ * U) * diagonal hM.eigenvalues := by rw [hMU, Matrix.mul_assoc]
      _ = diagonal hM.eigenvalues := by rw [hUtU, Matrix.one_mul]
  exact ⟨U, hM.eigenvalues, hUtU, hUUt, hdiag⟩

/-- **Congruence reduction to `C₁ = -1, C₂ = 1`**: for any right-definite two-parameter eigenvalue
problem, congruence by `R₁ = (CFC.sqrt (-C₁))⁻¹` and `R₂ = (CFC.sqrt C₂)⁻¹` transforms `(C₁, C₂)`
to `(-1, 1)` while preserving `IsRightDefinite`, `IsTwoParamEigenpair`, `HasTwoParamIndex`, and
`IsAlternatingSeq`. -/
theorem exists_congr_normalized_of_isRightDefinite
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂) :
    ∃ (S₁ R₁ : Matrix n n ℝ) (S₂ R₂ : Matrix m m ℝ),
      S₁ᵀ = S₁ ∧ R₁ᵀ = R₁ ∧ S₂ᵀ = S₂ ∧ R₂ᵀ = R₂ ∧
      S₁ * S₁ = -C₁ ∧ S₂ * S₂ = C₂ ∧
      S₁ * R₁ = 1 ∧ R₁ * S₁ = 1 ∧ S₂ * R₂ = 1 ∧ R₂ * S₂ = 1 ∧
      R₁ᵀ * C₁ * R₁ = -1 ∧ R₂ᵀ * C₂ * R₂ = 1 ∧
      IsRightDefinite (R₁ᵀ * A₁ * R₁) (R₁ᵀ * B₁ * R₁) (-1)
        (R₂ᵀ * A₂ * R₂) (R₂ᵀ * B₂ * R₂) 1 ∧
      (∀ (lam mu : ℝ) (u : n → ℝ) (v : m → ℝ),
        IsTwoParamEigenpair (R₁ᵀ * A₁ * R₁) (R₁ᵀ * B₁ * R₁) (-1)
          (R₂ᵀ * A₂ * R₂) (R₂ᵀ * B₂ * R₂) 1 lam mu (S₁ *ᵥ u) (S₂ *ᵥ v) ↔
          IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam mu u v) ∧
      (∀ (i : Fin (Fintype.card n)) (j : Fin (Fintype.card m)) (lam mu : ℝ),
        HasTwoParamIndex (R₁ᵀ * A₁ * R₁) (R₁ᵀ * B₁ * R₁) (-1)
          (R₂ᵀ * A₂ * R₂) (R₂ᵀ * B₂ * R₂) 1 i j lam mu ↔
          HasTwoParamIndex A₁ B₁ C₁ A₂ B₂ C₂ i j lam mu) ∧
      (∀ (i : Fin (Fintype.card n)) (j : Fin (Fintype.card m))
          (u : ℕ → n → ℝ) (v : ℕ → m → ℝ) (lam : ℕ → ℝ),
        IsAlternatingSeq (R₁ᵀ * A₁ * R₁) (R₁ᵀ * B₁ * R₁) (-1)
          (R₂ᵀ * A₂ * R₂) (R₂ᵀ * B₂ * R₂) 1 i j
          (fun k ↦ S₁ *ᵥ u k) (fun k ↦ S₂ *ᵥ v k) lam ↔
          IsAlternatingSeq A₁ B₁ C₁ A₂ B₂ C₂ i j u v lam) := by
  obtain ⟨S₁, R₁, hS₁_tr, hR₁_tr, hS₁_sq, hS₁R₁, hR₁S₁⟩ :=
    exists_symm_sqrt_inv hRD.posDef_neg_C₁
  obtain ⟨S₂, R₂, hS₂_tr, hR₂_tr, hS₂_sq, hS₂R₂, hR₂S₂⟩ :=
    exists_symm_sqrt_inv hRD.posDef_C₂
  have hC₁_norm : R₁ᵀ * C₁ * R₁ = -1 := by
    have hC₁_eq : C₁ = -(S₁ * S₁) := by rw [hS₁_sq, neg_neg]
    calc R₁ᵀ * C₁ * R₁ = -(R₁ * (S₁ * S₁) * R₁) := by
          rw [hR₁_tr, hC₁_eq, Matrix.mul_neg, Matrix.neg_mul]
      _ = -((R₁ * S₁) * (S₁ * R₁)) := by simp only [Matrix.mul_assoc]
      _ = -1 := by rw [hR₁S₁, hS₁R₁, Matrix.mul_one]
  have hC₂_norm : R₂ᵀ * C₂ * R₂ = 1 := by
    calc R₂ᵀ * C₂ * R₂ = R₂ * (S₂ * S₂) * R₂ := by rw [hR₂_tr, ← hS₂_sq]
      _ = (R₂ * S₂) * (S₂ * R₂) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hR₂S₂, hS₂R₂, Matrix.mul_one]
  refine ⟨S₁, R₁, S₂, R₂, hS₁_tr, hR₁_tr, hS₂_tr, hR₂_tr, hS₁_sq, hS₂_sq,
    hS₁R₁, hR₁S₁, hS₂R₂, hR₂S₂, hC₁_norm, hC₂_norm, ?_, ?_, ?_, ?_⟩
  · simpa only [hC₁_norm, hC₂_norm] using isRightDefinite_congr_transpose hRD hS₁R₁ hS₂R₂
  · intro lam mu u v
    simpa only [hC₁_norm, hC₂_norm] using
      isTwoParamEigenpair_congr_transpose_iff (A₁ := A₁) (B₁ := B₁) (C₁ := C₁)
        (A₂ := A₂) (B₂ := B₂) (C₂ := C₂) hR₁S₁ hR₂S₂ (lam := lam) (mu := mu) (u := u) (v := v)
  · intro i j lam mu
    simpa only [hC₁_norm, hC₂_norm] using
      hasTwoParamIndex_congr_transpose_iff hRD hR₁S₁ hR₂S₂
        (i := i) (j := j) (lam := lam) (mu := mu)
  · intro i j u v lam
    simpa only [hC₁_norm, hC₂_norm] using
      isAlternatingSeq_congr_transpose_iff hRD hS₁R₁ hR₁S₁ hS₂R₂ hR₂S₂
        (i := i) (j := j) (u := u) (v := v) (lam := lam)

/-- **Simultaneous diagonalization of `(B₁, C₁)` and `(B₂, C₂)`**: composing the square-root
normalization `(-C₁)^{-1/2}`, `C₂^{-1/2}` with orthogonal diagonalization of the resulting
symmetric matrices transforms `(B₁, C₁, B₂, C₂)` to `(diagonal d₁, -1, diagonal d₂, 1)` while
preserving `IsRightDefinite`, `IsTwoParamEigenpair`, `HasTwoParamIndex`, and `IsAlternatingSeq`. -/
theorem exists_congr_diagonal_B_of_isRightDefinite
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂) :
    ∃ (P₁ Q₁ : Matrix n n ℝ) (P₂ Q₂ : Matrix m m ℝ) (d₁ : n → ℝ) (d₂ : m → ℝ),
      Q₁ * P₁ = 1 ∧ P₁ * Q₁ = 1 ∧ Q₂ * P₂ = 1 ∧ P₂ * Q₂ = 1 ∧
      P₁ᵀ * C₁ * P₁ = -1 ∧ P₂ᵀ * C₂ * P₂ = 1 ∧
      P₁ᵀ * B₁ * P₁ = diagonal d₁ ∧ P₂ᵀ * B₂ * P₂ = diagonal d₂ ∧
      IsRightDefinite (P₁ᵀ * A₁ * P₁) (diagonal d₁) (-1)
        (P₂ᵀ * A₂ * P₂) (diagonal d₂) 1 ∧
      (∀ (lam mu : ℝ) (u : n → ℝ) (v : m → ℝ),
        IsTwoParamEigenpair (P₁ᵀ * A₁ * P₁) (diagonal d₁) (-1)
          (P₂ᵀ * A₂ * P₂) (diagonal d₂) 1 lam mu (Q₁ *ᵥ u) (Q₂ *ᵥ v) ↔
          IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam mu u v) ∧
      (∀ (i : Fin (Fintype.card n)) (j : Fin (Fintype.card m)) (lam mu : ℝ),
        HasTwoParamIndex (P₁ᵀ * A₁ * P₁) (diagonal d₁) (-1)
          (P₂ᵀ * A₂ * P₂) (diagonal d₂) 1 i j lam mu ↔
          HasTwoParamIndex A₁ B₁ C₁ A₂ B₂ C₂ i j lam mu) ∧
      (∀ (i : Fin (Fintype.card n)) (j : Fin (Fintype.card m))
          (u : ℕ → n → ℝ) (v : ℕ → m → ℝ) (lam : ℕ → ℝ),
        IsAlternatingSeq (P₁ᵀ * A₁ * P₁) (diagonal d₁) (-1)
          (P₂ᵀ * A₂ * P₂) (diagonal d₂) 1 i j
          (fun k ↦ Q₁ *ᵥ u k) (fun k ↦ Q₂ *ᵥ v k) lam ↔
          IsAlternatingSeq A₁ B₁ C₁ A₂ B₂ C₂ i j u v lam) := by
  obtain ⟨S₁, R₁, S₂, R₂, _, _, _, _, _, _, hS₁R₁, hR₁S₁, hS₂R₂, hR₂S₂,
    hC₁_norm, hC₂_norm, hRD_norm, _, _, _⟩ := exists_congr_normalized_of_isRightDefinite hRD
  obtain ⟨U₁, d₁, hU₁_left, hU₁_right, hdiag₁⟩ := exists_orthog_diagonalize hRD_norm.isHermitian_B₁
  obtain ⟨U₂, d₂, hU₂_left, hU₂_right, hdiag₂⟩ := exists_orthog_diagonalize hRD_norm.isHermitian_B₂
  let P₁ := R₁ * U₁; let Q₁ := U₁ᵀ * S₁
  let P₂ := R₂ * U₂; let Q₂ := U₂ᵀ * S₂
  have hQ₁P₁ : Q₁ * P₁ = 1 := by
    calc Q₁ * P₁ = U₁ᵀ * (S₁ * R₁) * U₁ := by simp only [P₁, Q₁, Matrix.mul_assoc]
      _ = 1 := by rw [hS₁R₁, Matrix.mul_one, hU₁_left]
  have hP₁Q₁ : P₁ * Q₁ = 1 := by
    calc P₁ * Q₁ = R₁ * (U₁ * U₁ᵀ) * S₁ := by simp only [P₁, Q₁, Matrix.mul_assoc]
      _ = 1 := by rw [hU₁_right, Matrix.mul_one, hR₁S₁]
  have hQ₂P₂ : Q₂ * P₂ = 1 := by
    calc Q₂ * P₂ = U₂ᵀ * (S₂ * R₂) * U₂ := by simp only [P₂, Q₂, Matrix.mul_assoc]
      _ = 1 := by rw [hS₂R₂, Matrix.mul_one, hU₂_left]
  have hP₂Q₂ : P₂ * Q₂ = 1 := by
    calc P₂ * Q₂ = R₂ * (U₂ * U₂ᵀ) * S₂ := by simp only [P₂, Q₂, Matrix.mul_assoc]
      _ = 1 := by rw [hU₂_right, Matrix.mul_one, hR₂S₂]
  have hP₁_C₁ : P₁ᵀ * C₁ * P₁ = -1 := by
    calc P₁ᵀ * C₁ * P₁ = U₁ᵀ * (R₁ᵀ * C₁ * R₁) * U₁ := by
          simp only [P₁, transpose_mul, Matrix.mul_assoc]
      _ = -1 := by rw [hC₁_norm, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, hU₁_left]
  have hP₂_C₂ : P₂ᵀ * C₂ * P₂ = 1 := by
    calc P₂ᵀ * C₂ * P₂ = U₂ᵀ * (R₂ᵀ * C₂ * R₂) * U₂ := by
          simp only [P₂, transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hC₂_norm, Matrix.mul_one, hU₂_left]
  have hP₁_B₁ : P₁ᵀ * B₁ * P₁ = diagonal d₁ := by
    calc P₁ᵀ * B₁ * P₁ = U₁ᵀ * (R₁ᵀ * B₁ * R₁) * U₁ := by
          simp only [P₁, transpose_mul, Matrix.mul_assoc]
      _ = diagonal d₁ := hdiag₁
  have hP₂_B₂ : P₂ᵀ * B₂ * P₂ = diagonal d₂ := by
    calc P₂ᵀ * B₂ * P₂ = U₂ᵀ * (R₂ᵀ * B₂ * R₂) * U₂ := by
          simp only [P₂, transpose_mul, Matrix.mul_assoc]
      _ = diagonal d₂ := hdiag₂
  refine ⟨P₁, Q₁, P₂, Q₂, d₁, d₂,
    hQ₁P₁, hP₁Q₁, hQ₂P₂, hP₂Q₂, hP₁_C₁, hP₂_C₂, hP₁_B₁, hP₂_B₂, ?_, ?_, ?_, ?_⟩
  · simpa only [hP₁_C₁, hP₂_C₂, hP₁_B₁, hP₂_B₂] using
      isRightDefinite_congr_transpose hRD hQ₁P₁ hQ₂P₂
  · intro lam mu u v
    simpa only [hP₁_C₁, hP₂_C₂, hP₁_B₁, hP₂_B₂] using
      isTwoParamEigenpair_congr_transpose_iff (A₁ := A₁) (B₁ := B₁) (C₁ := C₁)
        (A₂ := A₂) (B₂ := B₂) (C₂ := C₂) hP₁Q₁ hP₂Q₂ (lam := lam) (mu := mu) (u := u) (v := v)
  · intro i j lam mu
    simpa only [hP₁_C₁, hP₂_C₂, hP₁_B₁, hP₂_B₂] using
      hasTwoParamIndex_congr_transpose_iff hRD hP₁Q₁ hP₂Q₂
        (i := i) (j := j) (lam := lam) (mu := mu)
  · intro i j u v lam
    simpa only [hP₁_C₁, hP₂_C₂, hP₁_B₁, hP₂_B₂] using
      isAlternatingSeq_congr_transpose_iff hRD hQ₁P₁ hP₁Q₁ hQ₂P₂ hP₂Q₂
        (i := i) (j := j) (u := u) (v := v) (lam := lam)

end CongruenceReduction

end Papers.arxiv_2008_03385
