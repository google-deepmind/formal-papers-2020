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

public import Papers.arxiv_2008_03385.Setting

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Reality of Two-Parameter Eigenvalues and Sylvester Orthonormal Rank-One Bases

Formalization of the first half of Lemma 3 (`main.tex:191-207`) of *Solving
two-parameter eigenvalue problems using an alternating method* (`arXiv:2008.03385v2`):

1. **Reality of generalized eigenvalues**: Under `IsRightDefinite`, any complex generalized
   eigenvalue `lam : ℂ` of `M₁(X) + lam • M₀(X) = 0` or `M₂(X) + mu • M₀(X) = 0` (and hence any
   complex two-parameter eigenvalue `(lam, mu)`) is real (`lam.im = 0`, `mu.im = 0`), and the real
   and imaginary parts of `X` solve the corresponding real problem.
2. **Rank-one characterization and Sylvester orthonormal rank-one basis**: Characterizes rank-one
   matrices via `Matrix.vecMulVec`, constructs an explicit Frobenius-orthonormal rank-one basis
   diagonalizing the symmetric Sylvester operator `Y ↦ K₁ * Y + Y * K₂`, and reduces
   `M₁(X) + lam • M₀(X) = 0` via `CFC.sqrt (-C₁)` and `CFC.sqrt C₂` congruence to Sylvester form.

## Main declarations

* `twoParamM₁_twoParamM₀_eigenvalue_im_eq_zero`, `twoParamM₁_twoParamM₀_re_im_eq_zero`,
  `twoParamM₂_twoParamM₀_eigenvalue_im_eq_zero`, `twoParamM₂_twoParamM₀_re_im_eq_zero`,
  `isTwoParamEigenvalue_im_eq_zero`: reality of complex eigenvalues and reduction to real
  eigenvector components.
* `rank_vecMulVec_eq_one_iff`, `rank_eq_one_iff_exists_vecMulVec`: rank-one characterization via
  `Matrix.vecMulVec`.
* `exists_orthonormal_rankOne_of_isHermitian_sylvester`,
  `exists_sylvester_congr_of_isRightDefinite`: Frobenius-orthonormal rank-one Sylvester eigenbasis
  and `(-C₁, C₂)` square-root congruence.

## Source correspondence

Corresponds to `arXiv:2008.03385v2` (`main.tex`) Section 2.1 (Lemma 3, `main.tex:195-207`).
-/

@[expose] public section

namespace Papers.arxiv_2008_03385

open Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace Kronecker MatrixOrder

/-! ### 1. Reality of complex eigenvalues -/

section ComplexElementary

variable {n m : Type*}

private lemma map_re_smul (lam : ℂ) (Z : Matrix n m ℂ) :
    (lam • Z).map Complex.re = lam.re • Z.map Complex.re - lam.im • Z.map Complex.im := by
  ext i j; simp [Complex.mul_re]

private lemma map_im_smul (lam : ℂ) (Z : Matrix n m ℂ) :
    (lam • Z).map Complex.im = lam.re • Z.map Complex.im + lam.im • Z.map Complex.re := by
  ext i j; simp [Complex.mul_im]

private lemma vecMulVec_ne_zero_rect {R : Type*} [MulZeroClass R] [NoZeroDivisors R]
    {u : n → R} {v : m → R} (hu : u ≠ 0) (hv : v ≠ 0) :
    vecMulVec u v ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  exact fun h ↦ mul_ne_zero hi hj (by simpa [vecMulVec_apply] using congrFun (congrFun h i) j)

private lemma matrix_re_or_im_ne_zero {X : Matrix n m ℂ} (hX : X ≠ 0) :
    X.map Complex.re ≠ 0 ∨ X.map Complex.im ≠ 0 := by
  by_contra hboth
  push Not at hboth
  apply hX
  ext i j
  exact Complex.ext
    (by simpa using congrFun (congrFun hboth.1 i) j)
    (by simpa using congrFun (congrFun hboth.2 i) j)

end ComplexElementary

section ComplexEigenvalueReality

variable {n m : Type*} [Fintype n] [Fintype m]

private lemma map_re_mul_mul_transpose (P : Matrix n n ℝ) (Q : Matrix m m ℝ)
    (X : Matrix n m ℂ) :
    (P.map (algebraMap ℝ ℂ) * X * (Q.map (algebraMap ℝ ℂ))ᵀ).map Complex.re =
      P * X.map Complex.re * Qᵀ := by
  ext i k
  simp only [Matrix.map_apply, Matrix.mul_apply, transpose_apply, Complex.coe_algebraMap,
    Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, zero_mul]

private lemma map_im_mul_mul_transpose (P : Matrix n n ℝ) (Q : Matrix m m ℝ)
    (X : Matrix n m ℂ) :
    (P.map (algebraMap ℝ ℂ) * X * (Q.map (algebraMap ℝ ℂ))ᵀ).map Complex.im =
      P * X.map Complex.im * Qᵀ := by
  ext i k
  simp only [Matrix.map_apply, Matrix.mul_apply, transpose_apply, Complex.coe_algebraMap,
    Complex.re_sum, Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, add_zero, zero_add, zero_mul]

private lemma map_re_two_sided_diff (M₁ N₁ : Matrix n n ℝ) (M₂ N₂ : Matrix m m ℝ)
    (X : Matrix n m ℂ) :
    (M₁.map (algebraMap ℝ ℂ) * X * (N₂.map (algebraMap ℝ ℂ))ᵀ -
        N₁.map (algebraMap ℝ ℂ) * X * (M₂.map (algebraMap ℝ ℂ))ᵀ).map Complex.re =
      M₁ * X.map Complex.re * N₂ᵀ - N₁ * X.map Complex.re * M₂ᵀ := by
  ext i j
  simp only [Matrix.map_apply, Matrix.sub_apply, Complex.sub_re]
  rw [← Matrix.map_apply (f := Complex.re), ← Matrix.map_apply (f := Complex.re),
    map_re_mul_mul_transpose, map_re_mul_mul_transpose]

private lemma map_im_two_sided_diff (M₁ N₁ : Matrix n n ℝ) (M₂ N₂ : Matrix m m ℝ)
    (X : Matrix n m ℂ) :
    (M₁.map (algebraMap ℝ ℂ) * X * (N₂.map (algebraMap ℝ ℂ))ᵀ -
        N₁.map (algebraMap ℝ ℂ) * X * (M₂.map (algebraMap ℝ ℂ))ᵀ).map Complex.im =
      M₁ * X.map Complex.im * N₂ᵀ - N₁ * X.map Complex.im * M₂ᵀ := by
  ext i j
  simp only [Matrix.map_apply, Matrix.sub_apply, Complex.sub_im]
  rw [← Matrix.map_apply (f := Complex.im), ← Matrix.map_apply (f := Complex.im),
    map_im_mul_mul_transpose, map_im_mul_mul_transpose]

private lemma complex_re_im_split {B₁ C₁ M₁ N₁ : Matrix n n ℝ} {B₂ C₂ M₂ N₂ : Matrix m m ℝ}
    {lam : ℂ} {X : Matrix n m ℂ}
    (heq : (M₁.map (algebraMap ℝ ℂ) * X * (N₂.map (algebraMap ℝ ℂ))ᵀ -
        N₁.map (algebraMap ℝ ℂ) * X * (M₂.map (algebraMap ℝ ℂ))ᵀ) +
        lam • (B₁.map (algebraMap ℝ ℂ) * X * (C₂.map (algebraMap ℝ ℂ))ᵀ -
          C₁.map (algebraMap ℝ ℂ) * X * (B₂.map (algebraMap ℝ ℂ))ᵀ) = 0) :
    ((M₁ * X.map Complex.re * N₂ᵀ - N₁ * X.map Complex.re * M₂ᵀ) +
        (lam.re • twoParamM₀ B₁ C₁ B₂ C₂ (X.map Complex.re) -
          lam.im • twoParamM₀ B₁ C₁ B₂ C₂ (X.map Complex.im)) = 0) ∧
      ((M₁ * X.map Complex.im * N₂ᵀ - N₁ * X.map Complex.im * M₂ᵀ) +
        (lam.re • twoParamM₀ B₁ C₁ B₂ C₂ (X.map Complex.im) +
          lam.im • twoParamM₀ B₁ C₁ B₂ C₂ (X.map Complex.re)) = 0) := by
  have hsub₀_re : ((B₁.map (algebraMap ℝ ℂ) * X * (C₂.map (algebraMap ℝ ℂ))ᵀ -
      C₁.map (algebraMap ℝ ℂ) * X * (B₂.map (algebraMap ℝ ℂ))ᵀ)).map Complex.re =
      twoParamM₀ B₁ C₁ B₂ C₂ (X.map Complex.re) := by
    rw [map_re_two_sided_diff, twoParamM₀_apply]
  have hsub₀_im : ((B₁.map (algebraMap ℝ ℂ) * X * (C₂.map (algebraMap ℝ ℂ))ᵀ -
      C₁.map (algebraMap ℝ ℂ) * X * (B₂.map (algebraMap ℝ ℂ))ᵀ)).map Complex.im =
      twoParamM₀ B₁ C₁ B₂ C₂ (X.map Complex.im) := by
    rw [map_im_two_sided_diff, twoParamM₀_apply]
  refine ⟨?_, ?_⟩
  · have h := congrArg (Matrix.map · Complex.re) heq
    ext i j
    have hij := congrFun (congrFun h i) j
    simp only [Matrix.map_apply, Matrix.add_apply, Complex.add_re, Matrix.zero_apply,
      Complex.zero_re] at hij
    have hsm : ((lam • (B₁.map (algebraMap ℝ ℂ) * X * (C₂.map (algebraMap ℝ ℂ))ᵀ -
        C₁.map (algebraMap ℝ ℂ) * X * (B₂.map (algebraMap ℝ ℂ))ᵀ)).map Complex.re) i j =
        (lam.re • twoParamM₀ B₁ C₁ B₂ C₂ (X.map Complex.re) -
          lam.im • twoParamM₀ B₁ C₁ B₂ C₂ (X.map Complex.im)) i j := by
      rw [map_re_smul, hsub₀_re, hsub₀_im]
    rw [← Matrix.map_apply (f := Complex.re), map_re_two_sided_diff,
      ← Matrix.map_apply (f := Complex.re), hsm] at hij
    exact hij
  · have h := congrArg (Matrix.map · Complex.im) heq
    ext i j
    have hij := congrFun (congrFun h i) j
    simp only [Matrix.map_apply, Matrix.add_apply, Complex.add_im, Matrix.zero_apply,
      Complex.zero_im] at hij
    have hsm : ((lam • (B₁.map (algebraMap ℝ ℂ) * X * (C₂.map (algebraMap ℝ ℂ))ᵀ -
        C₁.map (algebraMap ℝ ℂ) * X * (B₂.map (algebraMap ℝ ℂ))ᵀ)).map Complex.im) i j =
        (lam.re • twoParamM₀ B₁ C₁ B₂ C₂ (X.map Complex.im) +
          lam.im • twoParamM₀ B₁ C₁ B₂ C₂ (X.map Complex.re)) i j := by
      rw [map_im_smul, hsub₀_re, hsub₀_im]
    rw [← Matrix.map_apply (f := Complex.im), map_im_two_sided_diff,
      ← Matrix.map_apply (f := Complex.im), hsm] at hij
    exact hij

private lemma frobenius_real_inner_smul_right (c : ℝ) (X Y : Matrix n m ℝ) :
    ⟪X, c • Y⟫_ℝ = c * ⟪X, Y⟫_ℝ := by
  rw [real_inner_comm, frobenius_inner_smul_left, conj_trivial, real_inner_comm]

private lemma complex_eigenvalue_im_eq_zero_of_symm
    {B₁ C₁ : Matrix n n ℝ} {B₂ C₂ : Matrix m m ℝ}
    (hB₁ : B₁.IsHermitian) (hC₁ : C₁.IsHermitian)
    (hB₂ : B₂.IsHermitian) (hC₂ : C₂.IsHermitian)
    (hK : (C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂).PosDef)
    (L : Matrix n m ℝ → Matrix n m ℝ)
    (hL_symm : ∀ U V : Matrix n m ℝ, ⟪U, L V⟫_ℝ = ⟪L U, V⟫_ℝ)
    {M₁ N₁ : Matrix n n ℝ} {M₂ N₂ : Matrix m m ℝ}
    (hL_eq : ∀ Y : Matrix n m ℝ, L Y = M₁ * Y * N₂ᵀ - N₁ * Y * M₂ᵀ)
    {lam : ℂ} {X : Matrix n m ℂ} (hX : X ≠ 0)
    (heq : (M₁.map (algebraMap ℝ ℂ) * X * (N₂.map (algebraMap ℝ ℂ))ᵀ -
        N₁.map (algebraMap ℝ ℂ) * X * (M₂.map (algebraMap ℝ ℂ))ᵀ) +
        lam • (B₁.map (algebraMap ℝ ℂ) * X * (C₂.map (algebraMap ℝ ℂ))ᵀ -
          C₁.map (algebraMap ℝ ℂ) * X * (B₂.map (algebraMap ℝ ℂ))ᵀ) = 0) :
    lam.im = 0 := by
  let Xr : Matrix n m ℝ := X.map Complex.re
  let Xi : Matrix n m ℝ := X.map Complex.im
  have hXr_or_Xi : Xr ≠ 0 ∨ Xi ≠ 0 := matrix_re_or_im_ne_zero hX
  obtain ⟨hre0, him0⟩ := complex_re_im_split heq
  change (M₁ * Xr * N₂ᵀ - N₁ * Xr * M₂ᵀ) +
      (lam.re • twoParamM₀ B₁ C₁ B₂ C₂ Xr - lam.im • twoParamM₀ B₁ C₁ B₂ C₂ Xi) = 0 at hre0
  change (M₁ * Xi * N₂ᵀ - N₁ * Xi * M₂ᵀ) +
      (lam.re • twoParamM₀ B₁ C₁ B₂ C₂ Xi + lam.im • twoParamM₀ B₁ C₁ B₂ C₂ Xr) = 0 at him0
  rw [← hL_eq Xr] at hre0
  rw [← hL_eq Xi] at him0
  have h1 := congrArg (inner ℝ Xi) hre0
  have h2 := congrArg (inner ℝ Xr) him0
  simp only [inner_add_right, inner_sub_right, frobenius_real_inner_smul_right,
    inner_zero_right] at h1 h2
  have hL_cross : ⟪Xr, L Xi⟫_ℝ = ⟪Xi, L Xr⟫_ℝ := by rw [hL_symm Xr Xi, real_inner_comm]
  have hM0_cross : ⟪Xr, twoParamM₀ B₁ C₁ B₂ C₂ Xi⟫_ℝ = ⟪Xi, twoParamM₀ B₁ C₁ B₂ C₂ Xr⟫_ℝ := by
    rw [frobenius_inner_twoParamM₀ hB₁ hC₁ hB₂ hC₂ Xr Xi, real_inner_comm]
  have hprod : lam.im * (-⟪Xr, twoParamM₀ B₁ C₁ B₂ C₂ Xr⟫_ℝ +
      (-⟪Xi, twoParamM₀ B₁ C₁ B₂ C₂ Xi⟫_ℝ)) = 0 := by
    rw [hL_cross, hM0_cross] at h2
    linear_combination h1 - h2
  have hnonneg : ∀ Y : Matrix n m ℝ, 0 ≤ -⟪Y, twoParamM₀ B₁ C₁ B₂ C₂ Y⟫_ℝ := fun Y ↦ by
    by_cases hY : Y = 0
    · subst hY; simp [twoParamM₀_apply]
    · exact (neg_frobenius_inner_twoParamM₀_pos hK hY).le
  have hpos_sum : 0 < -⟪Xr, twoParamM₀ B₁ C₁ B₂ C₂ Xr⟫_ℝ +
      (-⟪Xi, twoParamM₀ B₁ C₁ B₂ C₂ Xi⟫_ℝ) := by
    rcases hXr_or_Xi with hXr | hXi
    · exact add_pos_of_pos_of_nonneg (neg_frobenius_inner_twoParamM₀_pos hK hXr) (hnonneg Xi)
    · exact add_pos_of_nonneg_of_pos (hnonneg Xr) (neg_frobenius_inner_twoParamM₀_pos hK hXi)
  exact (mul_eq_zero.mp hprod).resolve_right hpos_sum.ne'

/-- Under right-definiteness (`IsRightDefinite`), every complex generalized eigenvalue `lam : ℂ`
of the matrix pencil `M₁(X) + lam • M₀(X) = 0` is real (`lam.im = 0`). -/
theorem twoParamM₁_twoParamM₀_eigenvalue_im_eq_zero
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂)
    {lam : ℂ} {X : Matrix n m ℂ} (hX : X ≠ 0)
    (heq : A₁.map (algebraMap ℝ ℂ) * X * (C₂.map (algebraMap ℝ ℂ))ᵀ -
        C₁.map (algebraMap ℝ ℂ) * X * (A₂.map (algebraMap ℝ ℂ))ᵀ +
        lam • (B₁.map (algebraMap ℝ ℂ) * X * (C₂.map (algebraMap ℝ ℂ))ᵀ -
          C₁.map (algebraMap ℝ ℂ) * X * (B₂.map (algebraMap ℝ ℂ))ᵀ) = 0) :
    lam.im = 0 :=
  complex_eigenvalue_im_eq_zero_of_symm hRD.isHermitian_B₁ hRD.isHermitian_C₁
    hRD.isHermitian_B₂ hRD.isHermitian_C₂ hRD.posDef_kronecker
    (twoParamM₁ A₁ C₁ A₂ C₂)
    (frobenius_inner_twoParamM₁ hRD.isHermitian_A₁ hRD.isHermitian_C₁
      hRD.isHermitian_A₂ hRD.isHermitian_C₂)
    (twoParamM₁_apply A₁ C₁ A₂ C₂) hX heq

/-- If `X : Matrix n m ℂ` is nonzero and solves the complex generalized eigenvalue equation
`M₁(X) + lam • M₀(X) = 0` under right-definiteness, then `lam.im = 0` and both `X.map Complex.re`
and `X.map Complex.im` solve the real generalized eigenvalue equation with parameter `lam.re` (with
at least one nonzero). -/
theorem twoParamM₁_twoParamM₀_re_im_eq_zero
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂)
    {lam : ℂ} {X : Matrix n m ℂ} (hX : X ≠ 0)
    (heq : A₁.map (algebraMap ℝ ℂ) * X * (C₂.map (algebraMap ℝ ℂ))ᵀ -
        C₁.map (algebraMap ℝ ℂ) * X * (A₂.map (algebraMap ℝ ℂ))ᵀ +
        lam • (B₁.map (algebraMap ℝ ℂ) * X * (C₂.map (algebraMap ℝ ℂ))ᵀ -
          C₁.map (algebraMap ℝ ℂ) * X * (B₂.map (algebraMap ℝ ℂ))ᵀ) = 0) :
    lam.im = 0 ∧
      (X.map Complex.re ≠ 0 ∨ X.map Complex.im ≠ 0) ∧
      twoParamM₁ A₁ C₁ A₂ C₂ (X.map Complex.re) +
        lam.re • twoParamM₀ B₁ C₁ B₂ C₂ (X.map Complex.re) = 0 ∧
      twoParamM₁ A₁ C₁ A₂ C₂ (X.map Complex.im) +
        lam.re • twoParamM₀ B₁ C₁ B₂ C₂ (X.map Complex.im) = 0 := by
  have him : lam.im = 0 := twoParamM₁_twoParamM₀_eigenvalue_im_eq_zero hRD hX heq
  obtain ⟨hre0, him0⟩ := complex_re_im_split heq
  rw [him, zero_smul, sub_zero, ← twoParamM₁_apply A₁ C₁ A₂ C₂] at hre0
  rw [him, zero_smul, add_zero, ← twoParamM₁_apply A₁ C₁ A₂ C₂] at him0
  exact ⟨him, matrix_re_or_im_ne_zero hX, hre0, him0⟩

/-- Under right-definiteness (`IsRightDefinite`), every complex generalized eigenvalue `mu : ℂ`
of the matrix pencil `M₂(X) + mu • M₀(X) = 0` is real (`mu.im = 0`). -/
theorem twoParamM₂_twoParamM₀_eigenvalue_im_eq_zero
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂)
    {mu : ℂ} {X : Matrix n m ℂ} (hX : X ≠ 0)
    (heq : B₁.map (algebraMap ℝ ℂ) * X * (A₂.map (algebraMap ℝ ℂ))ᵀ -
        A₁.map (algebraMap ℝ ℂ) * X * (B₂.map (algebraMap ℝ ℂ))ᵀ +
        mu • (B₁.map (algebraMap ℝ ℂ) * X * (C₂.map (algebraMap ℝ ℂ))ᵀ -
          C₁.map (algebraMap ℝ ℂ) * X * (B₂.map (algebraMap ℝ ℂ))ᵀ) = 0) :
    mu.im = 0 :=
  complex_eigenvalue_im_eq_zero_of_symm hRD.isHermitian_B₁ hRD.isHermitian_C₁
    hRD.isHermitian_B₂ hRD.isHermitian_C₂ hRD.posDef_kronecker
    (twoParamM₂ B₁ A₁ B₂ A₂)
    (frobenius_inner_twoParamM₂ hRD.isHermitian_B₁ hRD.isHermitian_A₁
      hRD.isHermitian_B₂ hRD.isHermitian_A₂)
    (twoParamM₂_apply B₁ A₁ B₂ A₂) hX heq

/-- If `X : Matrix n m ℂ` is nonzero and solves the complex generalized eigenvalue equation
`M₂(X) + mu • M₀(X) = 0` under right-definiteness, then `mu.im = 0` and both `X.map Complex.re`
and `X.map Complex.im` solve the real generalized eigenvalue equation with parameter `mu.re` (with
at least one nonzero). -/
theorem twoParamM₂_twoParamM₀_re_im_eq_zero
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂)
    {mu : ℂ} {X : Matrix n m ℂ} (hX : X ≠ 0)
    (heq : B₁.map (algebraMap ℝ ℂ) * X * (A₂.map (algebraMap ℝ ℂ))ᵀ -
        A₁.map (algebraMap ℝ ℂ) * X * (B₂.map (algebraMap ℝ ℂ))ᵀ +
        mu • (B₁.map (algebraMap ℝ ℂ) * X * (C₂.map (algebraMap ℝ ℂ))ᵀ -
          C₁.map (algebraMap ℝ ℂ) * X * (B₂.map (algebraMap ℝ ℂ))ᵀ) = 0) :
    mu.im = 0 ∧
      (X.map Complex.re ≠ 0 ∨ X.map Complex.im ≠ 0) ∧
      twoParamM₂ B₁ A₁ B₂ A₂ (X.map Complex.re) +
        mu.re • twoParamM₀ B₁ C₁ B₂ C₂ (X.map Complex.re) = 0 ∧
      twoParamM₂ B₁ A₁ B₂ A₂ (X.map Complex.im) +
        mu.re • twoParamM₀ B₁ C₁ B₂ C₂ (X.map Complex.im) = 0 := by
  have him : mu.im = 0 := twoParamM₂_twoParamM₀_eigenvalue_im_eq_zero hRD hX heq
  obtain ⟨hre0, him0⟩ := complex_re_im_split heq
  rw [him, zero_smul, sub_zero, ← twoParamM₂_apply B₁ A₁ B₂ A₂] at hre0
  rw [him, zero_smul, add_zero, ← twoParamM₂_apply B₁ A₁ B₂ A₂] at him0
  exact ⟨him, matrix_re_or_im_ne_zero hX, hre0, him0⟩

private lemma mul_vecMulVec_mul_transpose_comm {R : Type*} [CommRing R]
    (P : Matrix n n R) (Q : Matrix m m R) (u : n → R) (v : m → R) :
    P * vecMulVec u v * Qᵀ = vecMulVec (P *ᵥ u) (Q *ᵥ v) := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, transpose_apply, mulVec, dotProduct,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  ring

private lemma twoParam_complex_equations_of_eigenpair
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    {lam mu : ℂ} {u : n → ℂ} {v : m → ℂ}
    (h : IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam mu u v) :
    (A₁.map (algebraMap ℝ ℂ) * vecMulVec u v * (C₂.map (algebraMap ℝ ℂ))ᵀ -
        C₁.map (algebraMap ℝ ℂ) * vecMulVec u v * (A₂.map (algebraMap ℝ ℂ))ᵀ +
        lam • (B₁.map (algebraMap ℝ ℂ) * vecMulVec u v * (C₂.map (algebraMap ℝ ℂ))ᵀ -
          C₁.map (algebraMap ℝ ℂ) * vecMulVec u v * (B₂.map (algebraMap ℝ ℂ))ᵀ) = 0) ∧
      (B₁.map (algebraMap ℝ ℂ) * vecMulVec u v * (A₂.map (algebraMap ℝ ℂ))ᵀ -
        A₁.map (algebraMap ℝ ℂ) * vecMulVec u v * (B₂.map (algebraMap ℝ ℂ))ᵀ +
        mu • (B₁.map (algebraMap ℝ ℂ) * vecMulVec u v * (C₂.map (algebraMap ℝ ℂ))ᵀ -
          C₁.map (algebraMap ℝ ℂ) * vecMulVec u v * (B₂.map (algebraMap ℝ ℂ))ᵀ) = 0) := by
  have hu := h.eq_zero_left
  have hv := h.eq_zero_right
  simp only [add_mulVec, smul_mulVec] at hu hv
  have h1 : A₁.map (algebraMap ℝ ℂ) *ᵥ u + lam • (B₁.map (algebraMap ℝ ℂ) *ᵥ u) =
      -(mu • (C₁.map (algebraMap ℝ ℂ) *ᵥ u)) := eq_neg_of_add_eq_zero_left hu
  have h2 : A₂.map (algebraMap ℝ ℂ) *ᵥ v + lam • (B₂.map (algebraMap ℝ ℂ) *ᵥ v) =
      -(mu • (C₂.map (algebraMap ℝ ℂ) *ᵥ v)) := eq_neg_of_add_eq_zero_left hv
  have h1' : A₁.map (algebraMap ℝ ℂ) *ᵥ u + mu • (C₁.map (algebraMap ℝ ℂ) *ᵥ u) =
      -(lam • (B₁.map (algebraMap ℝ ℂ) *ᵥ u)) :=
    eq_neg_iff_add_eq_zero.mpr (by linear_combination hu)
  have h2' : A₂.map (algebraMap ℝ ℂ) *ᵥ v + mu • (C₂.map (algebraMap ℝ ℂ) *ᵥ v) =
      -(lam • (B₂.map (algebraMap ℝ ℂ) *ᵥ v)) :=
    eq_neg_iff_add_eq_zero.mpr (by linear_combination hv)
  refine ⟨?_, ?_⟩
  · ext i j
    have hi := congrFun h1 i
    have hj := congrFun h2 j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hi hj
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      mul_vecMulVec_mul_transpose_comm, vecMulVec_apply, Matrix.zero_apply]
    linear_combination hi * (C₂.map (algebraMap ℝ ℂ) *ᵥ v) j -
      hj * (C₁.map (algebraMap ℝ ℂ) *ᵥ u) i
  · ext i j
    have hi := congrFun h1' i
    have hj := congrFun h2' j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hi hj
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      mul_vecMulVec_mul_transpose_comm, vecMulVec_apply, Matrix.zero_apply]
    linear_combination hj * (B₁.map (algebraMap ℝ ℂ) *ᵥ u) i -
      hi * (B₂.map (algebraMap ℝ ℂ) *ᵥ v) j

/-- Under right-definiteness (`IsRightDefinite`), every complex two-parameter eigenvalue
`(lam, mu)` is real (`lam.im = 0 ∧ mu.im = 0`). -/
theorem isTwoParamEigenvalue_im_eq_zero
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂)
    {lam mu : ℂ} (h : IsTwoParamEigenvalue A₁ B₁ C₁ A₂ B₂ C₂ lam mu) :
    lam.im = 0 ∧ mu.im = 0 := by
  obtain ⟨u, v, huv⟩ := isTwoParamEigenvalue_iff.mp h
  have hX : vecMulVec u v ≠ 0 := vecMulVec_ne_zero_rect huv.ne_zero_left huv.ne_zero_right
  have heqs := twoParam_complex_equations_of_eigenpair huv
  exact ⟨twoParamM₁_twoParamM₀_eigenvalue_im_eq_zero hRD hX heqs.1,
    twoParamM₂_twoParamM₀_eigenvalue_im_eq_zero hRD hX heqs.2⟩

end ComplexEigenvalueReality

/-! ### 2. Rank-one matrices, Sylvester eigenbasis, and congruence reduction -/

section RankOneAndSylvester

/-- An outer product `Matrix.vecMulVec u v` over a field has rank `1` if and only if both `u` and
`v` are nonzero. -/
theorem rank_vecMulVec_eq_one_iff {K m n : Type*} [Field K] [Fintype n]
    (u : m → K) (v : n → K) :
    (vecMulVec u v).rank = 1 ↔ u ≠ 0 ∧ v ≠ 0 := by
  classical
  constructor
  · intro hr
    refine ⟨fun hu ↦ ?_, fun hv ↦ ?_⟩
    · simp [hu] at hr
    · have h0 : vecMulVec u v = 0 := by ext i j; simp [hv, vecMulVec_apply]
      simp [h0] at hr
  · rintro ⟨hu, hv⟩
    refine le_antisymm (rank_vecMulVec_le u v) ?_
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
    have hi' : u i ≠ 0 := hi
    have hj' : v j ≠ 0 := hj
    have hne : (vecMulVec u v).mulVecLin (Pi.single j 1) ≠ 0 := by
      intro hz
      have h0 : ((vecMulVec u v).mulVecLin (Pi.single j 1)) i = 0 := congrFun hz i
      simp only [mulVecLin_apply, mulVec, dotProduct, vecMulVec_apply, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
      exact mul_ne_zero hi' hj' h0
    have : Module.Finite K (LinearMap.range (vecMulVec u v).mulVecLin) :=
      Module.Finite.range _
    exact Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨(vecMulVec u v).mulVecLin (Pi.single j 1), LinearMap.mem_range_self _ _⟩,
        fun h0 ↦ hne (congrArg Subtype.val h0)⟩

/-- A matrix over a field has rank `1` if and only if it equals `Matrix.vecMulVec u v` for some
nonzero vectors `u` and `v`. -/
theorem rank_eq_one_iff_exists_vecMulVec {K m n : Type*} [Field K] [Fintype n]
    (A : Matrix m n K) :
    A.rank = 1 ↔ ∃ (u : m → K) (v : n → K), u ≠ 0 ∧ v ≠ 0 ∧ A = vecMulVec u v := by
  constructor
  · intro hr
    have : Module.Finite K (Submodule.span K (Set.range A.col)) :=
      Module.Finite.span_of_finite K (Set.finite_range A.col)
    have hle : Module.finrank K (Submodule.span K (Set.range A.col)) ≤ 1 := by
      rw [← Matrix.rank_eq_finrank_span_cols]
      exact hr.le
    obtain ⟨⟨u, _⟩, hu_span⟩ := finrank_le_one_iff.mp hle
    have hcol : ∀ j : n, ∃ c : K, c • u = A.col j := fun j ↦ by
      obtain ⟨c, hc⟩ := hu_span ⟨A.col j, Submodule.subset_span ⟨j, rfl⟩⟩
      exact ⟨c, congrArg Subtype.val hc⟩
    choose v hv using hcol
    have hA : A = vecMulVec u v := by
      ext i j
      have hij := congrFun (hv j) i
      simp only [Pi.smul_apply, smul_eq_mul, col_apply] at hij
      rw [vecMulVec_apply, ← hij, mul_comm]
    have hne : u ≠ 0 ∧ v ≠ 0 := (rank_vecMulVec_eq_one_iff u v).mp (hA ▸ hr)
    exact ⟨u, v, hne.1, hne.2, hA⟩
  · rintro ⟨u, v, hu, hv, rfl⟩
    exact (rank_vecMulVec_eq_one_iff u v).mpr ⟨hu, hv⟩

section SylvesterBasis

variable {n m : Type*} [Fintype n] [Fintype m]

private lemma orthonormalBasis_coord_repr {p : Type*} [Fintype p] [DecidableEq p]
    (b : OrthonormalBasis p ℝ (EuclideanSpace ℝ p)) (a k : p) :
    (Pi.single (M := fun _ ↦ ℝ) a 1) k = ∑ i : p, (b i) a * (b i) k := by
  let e : p → ℝ := Pi.single a 1
  have h := congrArg (PiLp.projₗ (p := 2) (𝕜 := ℝ) (β := fun _ : p ↦ ℝ) k)
    (b.sum_repr' (WithLp.toLp 2 e))
  have hcoord : (∑ i : p, (⇑(b i) ⬝ᵥ e) * (b i) k) = e k := by
    simpa only [map_sum, map_smul, PiLp.projₗ_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct_comm, smul_eq_mul] using h
  refine hcoord.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  simp [e, dotProduct, Pi.single_apply]

private lemma orthonormalBasis_rankOne_expand
    (b₁ : OrthonormalBasis n ℝ (EuclideanSpace ℝ n))
    (b₂ : OrthonormalBasis m ℝ (EuclideanSpace ℝ m)) (Y : Matrix n m ℝ) :
    Y = ∑ p : n × m,
      ⟪vecMulVec (⇑(b₁ p.1)) (⇑(b₂ p.2)), Y⟫_ℝ • vecMulVec (⇑(b₁ p.1)) (⇑(b₂ p.2)) := by
  classical
  ext a b
  have hYab : Y a b = ∑ k : n, ∑ l : m,
      (Pi.single (M := fun _ ↦ ℝ) a 1) k * Y k l * (Pi.single (M := fun _ ↦ ℝ) b 1) l := by
    simp [Pi.single_apply]
  rw [hYab]
  simp only [orthonormalBasis_coord_repr b₁ a, orthonormalBasis_coord_repr b₂ b,
    Fintype.sum_prod_type, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply,
    frobenius_real_inner_vecMulVec_left, dotProduct, mulVec]
  calc
    ∑ k : n, ∑ l : m, (∑ i : n, (b₁ i) a * (b₁ i) k) * Y k l *
        (∑ j : m, (b₂ j) b * (b₂ j) l) =
        ∑ k : n, ∑ l : m, ∑ i : n, ∑ j : m,
          ((b₁ i) k * Y k l * (b₂ j) l) * ((b₁ i) a * (b₂ j) b) := by
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ k : n, ∑ i : n, ∑ l : m, ∑ j : m,
          ((b₁ i) k * Y k l * (b₂ j) l) * ((b₁ i) a * (b₂ j) b) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i : n, ∑ k : n, ∑ j : m, ∑ l : m,
          ((b₁ i) k * Y k l * (b₂ j) l) * ((b₁ i) a * (b₂ j) b) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i : n, ∑ j : m, ∑ k : n, ∑ l : m,
          ((b₁ i) k * Y k l * (b₂ j) l) * ((b₁ i) a * (b₂ j) b) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i : n, ∑ j : m,
          (∑ k : n, (b₁ i) k * ∑ l : m, Y k l * (b₂ j) l) * ((b₁ i) a * (b₂ j) b) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]

/-- For real symmetric matrices `K₁` and `K₂`, there exists an explicit Frobenius-orthonormal
rank-one basis `E (i, j) = vecMulVec (w₁ i) (w₂ j)` of `Matrix n m ℝ` diagonalizing the
Sylvester operator `Y ↦ K₁ * Y + Y * K₂`, so that `Y` lies in the kernel if and only if all
coordinates with `d₁ i + d₂ j ≠ 0` vanish. -/
theorem exists_orthonormal_rankOne_of_isHermitian_sylvester
    {K₁ : Matrix n n ℝ} {K₂ : Matrix m m ℝ}
    (hK₁ : K₁.IsHermitian) (hK₂ : K₂.IsHermitian) :
    ∃ (w₁ : n → n → ℝ) (w₂ : m → m → ℝ) (d₁ : n → ℝ) (d₂ : m → ℝ),
      (∀ i, w₁ i ≠ 0 ∧ K₁ *ᵥ w₁ i = d₁ i • w₁ i) ∧
      (∀ j, w₂ j ≠ 0 ∧ K₂ *ᵥ w₂ j = d₂ j • w₂ j) ∧
      Orthonormal ℝ (fun p : n × m ↦ vecMulVec (w₁ p.1) (w₂ p.2)) ∧
      (∀ i j, K₁ * vecMulVec (w₁ i) (w₂ j) + vecMulVec (w₁ i) (w₂ j) * K₂ =
        (d₁ i + d₂ j) • vecMulVec (w₁ i) (w₂ j)) ∧
      (∀ Y : Matrix n m ℝ,
        Y = ∑ p : n × m, ⟪vecMulVec (w₁ p.1) (w₂ p.2), Y⟫_ℝ • vecMulVec (w₁ p.1) (w₂ p.2)) ∧
      (∀ Y : Matrix n m ℝ, K₁ * Y + Y * K₂ = 0 ↔
        ∀ p : n × m, d₁ p.1 + d₂ p.2 ≠ 0 → ⟪vecMulVec (w₁ p.1) (w₂ p.2), Y⟫_ℝ = 0) := by
  classical
  let b₁ := hK₁.eigenvectorBasis
  let b₂ := hK₂.eigenvectorBasis
  let w₁ : n → n → ℝ := fun i ↦ ⇑(b₁ i)
  let w₂ : m → m → ℝ := fun j ↦ ⇑(b₂ j)
  let d₁ : n → ℝ := hK₁.eigenvalues
  let d₂ : m → ℝ := hK₂.eigenvalues
  have hw₁_orth : ∀ i i', w₁ i ⬝ᵥ w₁ i' = if i = i' then 1 else 0 := fun i i' ↦ by
    have h := orthonormal_iff_ite.mp b₁.orthonormal i i'
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] using h
  have hw₂_orth : ∀ j j', w₂ j ⬝ᵥ w₂ j' = if j = j' then 1 else 0 := fun j j' ↦ by
    have h := orthonormal_iff_ite.mp b₂.orthonormal j j'
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] using h
  have hw₁_ne : ∀ i, w₁ i ≠ 0 := fun i h0 ↦ by have h1 := hw₁_orth i i; simp [h0] at h1
  have hw₂_ne : ∀ j, w₂ j ≠ 0 := fun j h0 ↦ by have h1 := hw₂_orth j j; simp [h0] at h1
  have hK₁_eig : ∀ i, K₁ *ᵥ w₁ i = d₁ i • w₁ i := hK₁.mulVec_eigenvectorBasis
  have hK₂_eig : ∀ j, K₂ *ᵥ w₂ j = d₂ j • w₂ j := hK₂.mulVec_eigenvectorBasis
  have hK₂_tr : K₂ᵀ = K₂ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hK₂.eq
  have hK₁_tr : K₁ᵀ = K₁ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hK₁.eq
  have h_orth : Orthonormal ℝ (fun p : n × m ↦ vecMulVec (w₁ p.1) (w₂ p.2)) := by
    rw [orthonormal_iff_ite]
    intro p q
    rw [frobenius_real_inner_vecMulVec, hw₁_orth p.1 q.1, hw₂_orth p.2 q.2]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp only [hpq, ↓reduceIte]
      by_cases h1 : p.1 = q.1
      · have h2 : p.2 ≠ q.2 := fun h ↦ hpq (Prod.ext h1 h)
        simp [h1, h2]
      · simp [h1]
  have h_eigMat : ∀ i j, K₁ * vecMulVec (w₁ i) (w₂ j) + vecMulVec (w₁ i) (w₂ j) * K₂ =
      (d₁ i + d₂ j) • vecMulVec (w₁ i) (w₂ j) := fun i j ↦ by
    have hL : K₁ * vecMulVec (w₁ i) (w₂ j) = d₁ i • vecMulVec (w₁ i) (w₂ j) := by
      calc
        K₁ * vecMulVec (w₁ i) (w₂ j) = K₁ * vecMulVec (w₁ i) (w₂ j) * (1 : Matrix m m ℝ)ᵀ := by
          rw [transpose_one, Matrix.mul_one]
        _ = vecMulVec (K₁ *ᵥ w₁ i) ((1 : Matrix m m ℝ) *ᵥ w₂ j) :=
          mul_vecMulVec_mul_transpose K₁ 1 (w₁ i) (w₂ j)
        _ = d₁ i • vecMulVec (w₁ i) (w₂ j) := by
          rw [hK₁_eig i, one_mulVec]; ext a b; simp [vecMulVec_apply, mul_assoc]
    have hR : vecMulVec (w₁ i) (w₂ j) * K₂ = d₂ j • vecMulVec (w₁ i) (w₂ j) := by
      calc
        vecMulVec (w₁ i) (w₂ j) * K₂ = (1 : Matrix n n ℝ) * vecMulVec (w₁ i) (w₂ j) * K₂ᵀ := by
          rw [Matrix.one_mul, hK₂_tr]
        _ = vecMulVec ((1 : Matrix n n ℝ) *ᵥ w₁ i) (K₂ *ᵥ w₂ j) :=
          mul_vecMulVec_mul_transpose 1 K₂ (w₁ i) (w₂ j)
        _ = d₂ j • vecMulVec (w₁ i) (w₂ j) := by
          rw [one_mulVec, hK₂_eig j]; ext a b; simp [vecMulVec_apply, mul_left_comm]
    rw [hL, hR, ← add_smul]
  have h_expand : ∀ Y : Matrix n m ℝ,
      Y = ∑ p : n × m, ⟪vecMulVec (w₁ p.1) (w₂ p.2), Y⟫_ℝ • vecMulVec (w₁ p.1) (w₂ p.2) :=
    orthonormalBasis_rankOne_expand b₁ b₂
  have h_ker_iff : ∀ Y : Matrix n m ℝ, K₁ * Y + Y * K₂ = 0 ↔
      ∀ p : n × m, d₁ p.1 + d₂ p.2 ≠ 0 → ⟪vecMulVec (w₁ p.1) (w₂ p.2), Y⟫_ℝ = 0 := by
    intro Y
    constructor
    · intro hY p hp
      have hdot : w₁ p.1 ⬝ᵥ (K₁ * Y + Y * K₂) *ᵥ w₂ p.2 = 0 := by
        rw [hY, zero_mulVec, dotProduct_zero]
      have h1 : w₁ p.1 ⬝ᵥ (K₁ * Y) *ᵥ w₂ p.2 =
          d₁ p.1 * ⟪vecMulVec (w₁ p.1) (w₂ p.2), Y⟫_ℝ := by
        rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hK₁_tr, hK₁_eig p.1,
          smul_dotProduct, smul_eq_mul, frobenius_real_inner_vecMulVec_left]
      have h2 : w₁ p.1 ⬝ᵥ (Y * K₂) *ᵥ w₂ p.2 =
          d₂ p.2 * ⟪vecMulVec (w₁ p.1) (w₂ p.2), Y⟫_ℝ := by
        rw [← mulVec_mulVec, hK₂_eig p.2, mulVec_smul, dotProduct_smul, smul_eq_mul,
          frobenius_real_inner_vecMulVec_left]
      rw [add_mulVec, dotProduct_add, h1, h2, ← add_mul] at hdot
      exact (mul_eq_zero.mp hdot).resolve_left hp
    · intro hcoords
      conv_lhs => rw [h_expand Y]
      rw [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
      by_cases hp : d₁ p.1 + d₂ p.2 = 0
      · rw [h_eigMat p.1 p.2, hp, zero_smul, smul_zero]
      · rw [hcoords p hp, zero_smul]
  exact ⟨w₁, w₂, d₁, d₂, fun i ↦ ⟨hw₁_ne i, hK₁_eig i⟩, fun j ↦ ⟨hw₂_ne j, hK₂_eig j⟩,
    h_orth, h_eigMat, h_expand, h_ker_iff⟩

private lemma exists_symm_mul_self_eq_of_posDef {p : Type*} [Fintype p] [DecidableEq p]
    {M : Matrix p p ℝ} (hM : M.PosDef) :
    ∃ S R : Matrix p p ℝ, Sᵀ = S ∧ Rᵀ = R ∧ S * S = M ∧ S * R = 1 ∧ R * S = 1 := by
  let S : Matrix p p ℝ := CFC.sqrt M
  have hS_unit : IsUnit S := hM.isStrictlyPositive.isUnit_cfcSqrt M
  obtain ⟨uS, huS⟩ := hS_unit
  let R : Matrix p p ℝ := ↑uS⁻¹
  have hSR : S * R = 1 := by rw [← huS]; exact Units.mul_inv uS
  have hRS : R * S = 1 := by rw [← huS]; exact Units.inv_mul uS
  have hS_tr : Sᵀ = S := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq
  have hR_tr : Rᵀ = R := by
    have hSRt : S * Rᵀ = 1 := by
      calc
        S * Rᵀ = Sᵀ * Rᵀ := by rw [hS_tr]
        _ = (R * S)ᵀ := (transpose_mul R S).symm
        _ = 1 := by rw [hRS, transpose_one]
    calc
      Rᵀ = (R * S) * Rᵀ := by rw [hRS, Matrix.one_mul]
      _ = R * (S * Rᵀ) := Matrix.mul_assoc R S Rᵀ
      _ = R := by rw [hSRt, Matrix.mul_one]
  exact ⟨S, R, hS_tr, hR_tr, CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg, hSR, hRS⟩

private lemma isHermitian_congr_symm {p : Type*} [Fintype p]
    {M P : Matrix p p ℝ} (hM : M.IsHermitian) (hP : Pᵀ = P) :
    (P * M * P).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul, hP,
    show Mᵀ = M by simpa only [conjTranspose_eq_transpose_of_trivial] using hM.eq,
    Matrix.mul_assoc]

private lemma congr_twoParam_eq_sylvester [DecidableEq n] [DecidableEq m]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hA₂_symm : A₂.IsHermitian)
    (hB₂_symm : B₂.IsHermitian) (hC₂_symm : C₂.IsHermitian)
    {S₁ R₁ : Matrix n n ℝ} {S₂ R₂ : Matrix m m ℝ}
    (hS₁_sq : S₁ * S₁ = -C₁) (hS₁R₁ : S₁ * R₁ = 1) (hR₁S₁ : R₁ * S₁ = 1)
    (hS₂_sq : S₂ * S₂ = C₂) (hS₂R₂ : S₂ * R₂ = 1) (hR₂S₂ : R₂ * S₂ = 1)
    (lam : ℝ) (Y : Matrix n m ℝ) :
    let K₁ := R₁ * (A₁ + lam • B₁) * R₁
    let K₂ := R₂ * (A₂ + lam • B₂) * R₂
    R₁ * (twoParamM₁ A₁ C₁ A₂ C₂ (R₁ * Y * R₂) +
      lam • twoParamM₀ B₁ C₁ B₂ C₂ (R₁ * Y * R₂)) * R₂ = K₁ * Y + Y * K₂ := by
  intro K₁ K₂
  have hC₁_eq : C₁ = -(S₁ * S₁) := by rw [hS₁_sq, neg_neg]
  have hC₂_tr : C₂ᵀ = S₂ * S₂ := by
    rw [show C₂ᵀ = C₂ by simpa only [conjTranspose_eq_transpose_of_trivial] using hC₂_symm.eq,
      hS₂_sq]
  have hA₂_tr : A₂ᵀ = A₂ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hA₂_symm.eq
  have hB₂_tr : B₂ᵀ = B₂ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hB₂_symm.eq
  have hC₁_tr_left : R₁ * C₁ * R₁ = -1 := by
    calc
      R₁ * C₁ * R₁ = -(R₁ * (S₁ * S₁) * R₁) := by rw [hC₁_eq, Matrix.mul_neg, Matrix.neg_mul]
      _ = -((R₁ * S₁) * (S₁ * R₁)) := by simp only [Matrix.mul_assoc]
      _ = -1 := by rw [hR₁S₁, hS₁R₁, Matrix.mul_one]
  have hC₂_right : R₂ * C₂ᵀ * R₂ = 1 := by
    calc
      R₂ * C₂ᵀ * R₂ = R₂ * (S₂ * S₂) * R₂ := by rw [hC₂_tr]
      _ = (R₂ * S₂) * (S₂ * R₂) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hR₂S₂, hS₂R₂, Matrix.mul_one]
  have hdiff : ∀ (M₁ : Matrix n n ℝ) (M₂ : Matrix m m ℝ), M₂ᵀ = M₂ →
      R₁ * (M₁ * (R₁ * Y * R₂) * C₂ᵀ - C₁ * (R₁ * Y * R₂) * M₂ᵀ) * R₂ =
        (R₁ * M₁ * R₁) * Y + Y * (R₂ * M₂ * R₂) := by
    intro M₁ M₂ hM₂
    rw [hM₂, Matrix.mul_sub, Matrix.sub_mul]
    have h1 : R₁ * (M₁ * (R₁ * Y * R₂) * C₂ᵀ) * R₂ = (R₁ * M₁ * R₁) * Y := by
      calc
        R₁ * (M₁ * (R₁ * Y * R₂) * C₂ᵀ) * R₂ =
            (R₁ * M₁ * R₁) * Y * (R₂ * C₂ᵀ * R₂) := by simp only [Matrix.mul_assoc]
        _ = (R₁ * M₁ * R₁) * Y := by rw [hC₂_right, Matrix.mul_one]
    have h2 : R₁ * (C₁ * (R₁ * Y * R₂) * M₂) * R₂ = -(Y * (R₂ * M₂ * R₂)) := by
      calc
        R₁ * (C₁ * (R₁ * Y * R₂) * M₂) * R₂ =
            (R₁ * C₁ * R₁) * Y * (R₂ * M₂ * R₂) := by simp only [Matrix.mul_assoc]
        _ = (-1 : Matrix n n ℝ) * Y * (R₂ * M₂ * R₂) := by rw [hC₁_tr_left]
        _ = -(Y * (R₂ * M₂ * R₂)) := by simp only [Matrix.neg_mul, Matrix.one_mul]
    rw [h1, h2, sub_neg_eq_add]
  rw [twoParamM₁_apply, twoParamM₀_apply, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, hdiff A₁ A₂ hA₂_tr, hdiff B₁ B₂ hB₂_tr]
  simp only [K₁, K₂, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    _root_.smul_add]
  abel_nf

/-- Under `IsRightDefinite`, congruence by symmetric square-root factors `S₁, S₂` (`S₁ * S₁ = -C₁`,
`S₂ * S₂ = C₂`) and their symmetric inverses `R₁, R₂` transforms `M₁(X) + lam • M₀(X) = 0` into
the real symmetric Sylvester equation `K₁ * (S₁ * X * S₂) + (S₁ * X * S₂) * K₂ = 0`, where
`K₁ = R₁ * (A₁ + lam • B₁) * R₁` and `K₂ = R₂ * (A₂ + lam • B₂) * R₂`. -/
theorem exists_sylvester_congr_of_isRightDefinite
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂) (lam : ℝ) :
    ∃ (S₁ R₁ : Matrix n n ℝ) (S₂ R₂ : Matrix m m ℝ),
      S₁ᵀ = S₁ ∧ R₁ᵀ = R₁ ∧ S₂ᵀ = S₂ ∧ R₂ᵀ = R₂ ∧
      S₁ * S₁ = -C₁ ∧ S₂ * S₂ = C₂ ∧
      (∀ Y : Matrix n m ℝ, S₁ * (R₁ * Y * R₂) * S₂ = Y) ∧
      (∀ X : Matrix n m ℝ, R₁ * (S₁ * X * S₂) * R₂ = X) ∧
      (∀ w : n → ℝ, w ≠ 0 → R₁ *ᵥ w ≠ 0) ∧
      (∀ w : m → ℝ, w ≠ 0 → R₂ *ᵥ w ≠ 0) ∧
      (∀ w : n → ℝ, S₁ *ᵥ (R₁ *ᵥ w) = w) ∧
      (∀ w : m → ℝ, S₂ *ᵥ (R₂ *ᵥ w) = w) ∧
      (R₁ * (A₁ + lam • B₁) * R₁).IsHermitian ∧
      (R₂ * (A₂ + lam • B₂) * R₂).IsHermitian ∧
      (∀ Y : Matrix n m ℝ,
        R₁ * (twoParamM₁ A₁ C₁ A₂ C₂ (R₁ * Y * R₂) +
          lam • twoParamM₀ B₁ C₁ B₂ C₂ (R₁ * Y * R₂)) * R₂ =
          (R₁ * (A₁ + lam • B₁) * R₁) * Y + Y * (R₂ * (A₂ + lam • B₂) * R₂)) ∧
      (∀ X : Matrix n m ℝ,
        twoParamM₁ A₁ C₁ A₂ C₂ X + lam • twoParamM₀ B₁ C₁ B₂ C₂ X = 0 ↔
          (R₁ * (A₁ + lam • B₁) * R₁) * (S₁ * X * S₂) +
            (S₁ * X * S₂) * (R₂ * (A₂ + lam • B₂) * R₂) = 0) := by
  classical
  obtain ⟨S₁, R₁, hS₁_tr, hR₁_tr, hS₁_sq, hS₁R₁, hR₁S₁⟩ :=
    exists_symm_mul_self_eq_of_posDef hRD.posDef_neg_C₁
  obtain ⟨S₂, R₂, hS₂_tr, hR₂_tr, hS₂_sq, hS₂R₂, hR₂S₂⟩ :=
    exists_symm_mul_self_eq_of_posDef hRD.posDef_C₂
  let K₁ : Matrix n n ℝ := R₁ * (A₁ + lam • B₁) * R₁
  let K₂ : Matrix m m ℝ := R₂ * (A₂ + lam • B₂) * R₂
  have hSRY : ∀ Y : Matrix n m ℝ, S₁ * (R₁ * Y * R₂) * S₂ = Y := fun Y ↦ by
    calc
      S₁ * (R₁ * Y * R₂) * S₂ = (S₁ * R₁) * Y * (R₂ * S₂) := by simp only [Matrix.mul_assoc]
      _ = Y := by rw [hS₁R₁, hR₂S₂, Matrix.one_mul, Matrix.mul_one]
  have hRSX : ∀ X : Matrix n m ℝ, R₁ * (S₁ * X * S₂) * R₂ = X := fun X ↦ by
    calc
      R₁ * (S₁ * X * S₂) * R₂ = (R₁ * S₁) * X * (S₂ * R₂) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [hR₁S₁, hS₂R₂, Matrix.one_mul, Matrix.mul_one]
  have hSRw₁ : ∀ w : n → ℝ, S₁ *ᵥ (R₁ *ᵥ w) = w := fun w ↦ by
    rw [mulVec_mulVec, hS₁R₁, one_mulVec]
  have hSRw₂ : ∀ w : m → ℝ, S₂ *ᵥ (R₂ *ᵥ w) = w := fun w ↦ by
    rw [mulVec_mulVec, hS₂R₂, one_mulVec]
  have hK₁_herm : K₁.IsHermitian :=
    isHermitian_congr_symm
      (hRD.isHermitian_A₁.add (hRD.isHermitian_B₁.smul (IsSelfAdjoint.all lam))) hR₁_tr
  have hK₂_herm : K₂.IsHermitian :=
    isHermitian_congr_symm
      (hRD.isHermitian_A₂.add (hRD.isHermitian_B₂.smul (IsSelfAdjoint.all lam))) hR₂_tr
  have hcongr : ∀ Y : Matrix n m ℝ,
      R₁ * (twoParamM₁ A₁ C₁ A₂ C₂ (R₁ * Y * R₂) +
        lam • twoParamM₀ B₁ C₁ B₂ C₂ (R₁ * Y * R₂)) * R₂ = K₁ * Y + Y * K₂ :=
    fun Y ↦ congr_twoParam_eq_sylvester hRD.isHermitian_A₂
      hRD.isHermitian_B₂ hRD.isHermitian_C₂ hS₁_sq hS₁R₁ hR₁S₁ hS₂_sq hS₂R₂ hR₂S₂ lam Y
  refine ⟨S₁, R₁, S₂, R₂, hS₁_tr, hR₁_tr, hS₂_tr, hR₂_tr, hS₁_sq, hS₂_sq, hSRY, hRSX,
    fun w hw h0 ↦ hw (by simpa [h0] using (hSRw₁ w).symm),
    fun w hw h0 ↦ hw (by simpa [h0] using (hSRw₂ w).symm),
    hSRw₁, hSRw₂, hK₁_herm, hK₂_herm, hcongr, fun X ↦ ?_⟩
  constructor
  · intro hX
    have h := hcongr (S₁ * X * S₂)
    rw [hRSX X, hX, Matrix.mul_zero, Matrix.zero_mul] at h
    exact h.symm
  · intro hY
    have h0 := hcongr (S₁ * X * S₂)
    rw [hRSX X, show K₁ * (S₁ * X * S₂) + (S₁ * X * S₂) * K₂ = 0 from hY] at h0
    calc
      twoParamM₁ A₁ C₁ A₂ C₂ X + lam • twoParamM₀ B₁ C₁ B₂ C₂ X =
          S₁ * (R₁ * (twoParamM₁ A₁ C₁ A₂ C₂ X +
            lam • twoParamM₀ B₁ C₁ B₂ C₂ X) * R₂) * S₂ := (hSRY _).symm
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]

end SylvesterBasis

end RankOneAndSylvester

end Papers.arxiv_2008_03385
