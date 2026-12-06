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

public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.LinearAlgebra.Matrix.Kronecker
import TauCeti.Analysis.Matrix.PosDef

/-!
# Two-Parameter Eigenvalue Setting, Right-Definiteness, and Tensor Rayleigh Quotients

Formalization of Section 1 and Section 2.1 (tensor, operator, and Rayleigh quotient setup) of
*Solving two-parameter eigenvalue problems using an alternating method* (`arXiv:2008.03385v2`).

## Main declarations

* `IsTwoParamEigenpair`, `IsTwoParamEigenvalue`: two-parameter eigenvalue problem
  `(A₁ + λ B₁ + μ C₁) u = 0`, `(A₂ + λ B₂ + μ C₂) v = 0` over any `ℝ`-algebra `K`.
* `IsRightDefinite`: right-definiteness assumptions (symmetry of all six matrices,
  positive definiteness of `-C₁`, `C₂`, and `C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂`).
* `isTwoParamEigenpair_affine_iff`, `isTwoParamEigenvalue_affine_iff`,
  `exists_affine_transform_isRightDefinite`: affine transformations preserving eigenpairs
  and achieving right-definiteness from definiteness of `±(C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂)`.
* `twoParamM₀`, `twoParamM₀_def`, `twoParamM₁`, `twoParamM₁_def`,
  `twoParamM₂`, `twoParamM₂_def`, `frobenius_inner_twoParamM₀`,
  `frobenius_inner_twoParamM₁`, `frobenius_inner_twoParamM₂`,
  `neg_frobenius_inner_twoParamM₀_pos`: matrix operators `M₀, M₁, M₂` on `Matrix n m ℝ`,
  Frobenius symmetry, and definiteness.
* `rowVecEquiv`, `rowVecEquiv_vecMulVec`, `rowVecEquiv_mul_mul_transpose`,
  `dotProduct_rowVecEquiv`, `neg_frobenius_inner_twoParamM₀_eq_dotProduct_kronecker`:
  row-stacking vectorization bridging `Matrix n m ℝ` and `Matrix (n × m) (n × m) ℝ`.
* `quadForm`, `subprobLeftMat`, `subprobLeftMetric`,
  `subprobRightMat`, `subprobRightMetric`, `subprobLeftMetric_posDef`,
  `subprobRightMetric_posDef`: induced subproblem matrix pencils and positive-definite
  metrics.
* `mul_vecMulVec_mul_transpose`, `frobenius_real_inner_vecMulVec_left`,
  `frobenius_real_inner_vecMulVec`, `twoParamM₀_vecMulVec`,
  `twoParamM₁_vecMulVec`, `twoParamM₂_vecMulVec`: rank-one tensor actions and
  Frobenius inner products.
* `twoParamRayleigh`, `twoParamRayleigh_smul`, `twoParamRayleigh_neg`,
  `twoParamRayleigh_vecMulVec_left`, `twoParamRayleigh_vecMulVec_right`,
  `isTwoParamEigenpair_implies_twoParamM₁_twoParamM₂`,
  `isTwoParamEigenpair_eq_twoParamRayleigh`: generalized tensor Rayleigh quotient and
  compatibility with two-parameter eigenpairs.

## Source correspondence

Corresponds to `arXiv:2008.03385v2` (`main.tex`):
* Section 1, Eq. (1): `IsTwoParamEigenpair`, `IsTwoParamEigenvalue`.
* Assumptions A.1–A.2, Remark 1: `IsRightDefinite`,
  `kronecker_sub_kronecker_quadForm`, `IsRightDefinite.kronecker_quadForm_pos`.
* Remark 2: `isTwoParamEigenpair_affine_iff`, `isTwoParamEigenvalue_affine_iff`,
  `exists_affine_transform_isRightDefinite`.
* Section 2.1, Eqs. (3)–(4): `twoParamM₀`, `twoParamM₀_def`,
  `twoParamM₁`, `twoParamM₁_def`, `twoParamM₂`, `twoParamM₂_def`,
  `rowVecEquiv`, `isTwoParamEigenpair_implies_twoParamM₁_twoParamM₂`.
* Eqs. (6)–(8): `quadForm`, `subprobLeftMat`, `subprobLeftMetric`, `subprobRightMat`,
  `subprobRightMetric`, `twoParamRayleigh`,
  `twoParamRayleigh_vecMulVec_left`, `twoParamRayleigh_vecMulVec_right`,
  `isTwoParamEigenpair_eq_twoParamRayleigh`.
-/

@[expose] public section

namespace Papers.arxiv_2008_03385

open Matrix
open scoped Kronecker Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Two-parameter eigenvalue problem -/

section TwoParamEigenpair

variable {n m K : Type*} [Fintype n] [Fintype m]

/-- `IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam mu u v` holds when `u` and `v` are nonzero vectors
over an `ℝ`-algebra `K` satisfying the coupled system
`(A₁ + lam B₁ + mu C₁) u = 0` and `(A₂ + lam B₂ + mu C₂) v = 0`. -/
def IsTwoParamEigenpair [CommRing K] [Algebra ℝ K]
    (A₁ B₁ C₁ : Matrix n n ℝ) (A₂ B₂ C₂ : Matrix m m ℝ)
    (lam mu : K) (u : n → K) (v : m → K) : Prop :=
  u ≠ 0 ∧ v ≠ 0 ∧
    (A₁.map (algebraMap ℝ K) + lam • B₁.map (algebraMap ℝ K) +
      mu • C₁.map (algebraMap ℝ K)) *ᵥ u = 0 ∧
    (A₂.map (algebraMap ℝ K) + lam • B₂.map (algebraMap ℝ K) +
      mu • C₂.map (algebraMap ℝ K)) *ᵥ v = 0

/-- Unfolded definition of `IsTwoParamEigenpair`. -/
theorem isTwoParamEigenpair_def [CommRing K] [Algebra ℝ K]
    (A₁ B₁ C₁ : Matrix n n ℝ) (A₂ B₂ C₂ : Matrix m m ℝ)
    (lam mu : K) (u : n → K) (v : m → K) :
    IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam mu u v =
      (u ≠ 0 ∧ v ≠ 0 ∧
        (A₁.map (algebraMap ℝ K) + lam • B₁.map (algebraMap ℝ K) +
          mu • C₁.map (algebraMap ℝ K)) *ᵥ u = 0 ∧
        (A₂.map (algebraMap ℝ K) + lam • B₂.map (algebraMap ℝ K) +
          mu • C₂.map (algebraMap ℝ K)) *ᵥ v = 0) := by rfl

/-- Characterization of `IsTwoParamEigenpair`. -/
@[simp, grind =]
theorem isTwoParamEigenpair_iff [CommRing K] [Algebra ℝ K]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    {lam mu : K} {u : n → K} {v : m → K} :
    IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam mu u v ↔
      u ≠ 0 ∧ v ≠ 0 ∧
        (A₁.map (algebraMap ℝ K) + lam • B₁.map (algebraMap ℝ K) +
          mu • C₁.map (algebraMap ℝ K)) *ᵥ u = 0 ∧
        (A₂.map (algebraMap ℝ K) + lam • B₂.map (algebraMap ℝ K) +
          mu • C₂.map (algebraMap ℝ K)) *ᵥ v = 0 := by rfl

/-- Nonzero left eigenvector projection of `IsTwoParamEigenpair`. -/
theorem IsTwoParamEigenpair.ne_zero_left [CommRing K] [Algebra ℝ K]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    {lam mu : K} {u : n → K} {v : m → K}
    (h : IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam mu u v) : u ≠ 0 := h.1

/-- Nonzero right eigenvector projection of `IsTwoParamEigenpair`. -/
theorem IsTwoParamEigenpair.ne_zero_right [CommRing K] [Algebra ℝ K]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    {lam mu : K} {u : n → K} {v : m → K}
    (h : IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam mu u v) : v ≠ 0 := h.2.1

/-- Left linear equation projection of `IsTwoParamEigenpair`. -/
theorem IsTwoParamEigenpair.eq_zero_left [CommRing K] [Algebra ℝ K]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    {lam mu : K} {u : n → K} {v : m → K}
    (h : IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam mu u v) :
    (A₁.map (algebraMap ℝ K) + lam • B₁.map (algebraMap ℝ K) +
      mu • C₁.map (algebraMap ℝ K)) *ᵥ u = 0 := h.2.2.1

/-- Right linear equation projection of `IsTwoParamEigenpair`. -/
theorem IsTwoParamEigenpair.eq_zero_right [CommRing K] [Algebra ℝ K]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    {lam mu : K} {u : n → K} {v : m → K}
    (h : IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam mu u v) :
    (A₂.map (algebraMap ℝ K) + lam • B₂.map (algebraMap ℝ K) +
      mu • C₂.map (algebraMap ℝ K)) *ᵥ v = 0 := h.2.2.2

/-- Real specialization of `IsTwoParamEigenpair`, removing `algebraMap ℝ ℝ`. -/
theorem isTwoParamEigenpair_real_iff
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    {lam mu : ℝ} {u : n → ℝ} {v : m → ℝ} :
    IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam mu u v ↔
      u ≠ 0 ∧ v ≠ 0 ∧
        (A₁ + lam • B₁ + mu • C₁) *ᵥ u = 0 ∧
        (A₂ + lam • B₂ + mu • C₂) *ᵥ v = 0 := by
  simp [Matrix.map_id]

private lemma map_ofReal_mulVec_comp {p : Type*} [Fintype p]
    (M : Matrix p p ℝ) (w : p → ℝ) :
    M.map (algebraMap ℝ ℂ) *ᵥ (Complex.ofReal ∘ w) = Complex.ofReal ∘ (M *ᵥ w) := by
  ext i
  simp [mulVec, dotProduct]

/-- A real tuple `(lam, mu, u, v)` satisfies `IsTwoParamEigenpair` over `ℂ` after
coercing into `ℂ` if and only if it satisfies `IsTwoParamEigenpair` over `ℝ`. -/
theorem isTwoParamEigenpair_ofReal_iff
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    {lam mu : ℝ} {u : n → ℝ} {v : m → ℝ} :
    IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ (lam : ℂ) (mu : ℂ)
        (Complex.ofReal ∘ u) (Complex.ofReal ∘ v) ↔
      IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam mu u v := by
  have hmap₁ : (A₁.map (algebraMap ℝ ℂ) + (lam : ℂ) • B₁.map (algebraMap ℝ ℂ) +
      (mu : ℂ) • C₁.map (algebraMap ℝ ℂ)) *ᵥ (Complex.ofReal ∘ u) =
      Complex.ofReal ∘ ((A₁ + lam • B₁ + mu • C₁) *ᵥ u) := by
    rw [← map_ofReal_mulVec_comp (A₁ + lam • B₁ + mu • C₁) u]
    simp [Matrix.map_add, Matrix.map_smul]
  have hmap₂ : (A₂.map (algebraMap ℝ ℂ) + (lam : ℂ) • B₂.map (algebraMap ℝ ℂ) +
      (mu : ℂ) • C₂.map (algebraMap ℝ ℂ)) *ᵥ (Complex.ofReal ∘ v) =
      Complex.ofReal ∘ ((A₂ + lam • B₂ + mu • C₂) *ᵥ v) := by
    rw [← map_ofReal_mulVec_comp (A₂ + lam • B₂ + mu • C₂) v]
    simp [Matrix.map_add, Matrix.map_smul]
  rw [isTwoParamEigenpair_iff, isTwoParamEigenpair_real_iff, hmap₁, hmap₂]
  simp only [ne_eq]
  have h1 : (Complex.ofReal ∘ u = 0) ↔ (u = 0) := by simp [funext_iff]
  have h2 : (Complex.ofReal ∘ v = 0) ↔ (v = 0) := by simp [funext_iff]
  have h3 : (Complex.ofReal ∘ ((A₁ + lam • B₁ + mu • C₁) *ᵥ u) = 0) ↔
      ((A₁ + lam • B₁ + mu • C₁) *ᵥ u = 0) := by simp [funext_iff]
  have h4 : (Complex.ofReal ∘ ((A₂ + lam • B₂ + mu • C₂) *ᵥ v) = 0) ↔
      ((A₂ + lam • B₂ + mu • C₂) *ᵥ v = 0) := by simp [funext_iff]
  rw [h1, h2, h3, h4]

/-- Scaling the left and right eigenvectors by nonzero elements of a domain preserves
`IsTwoParamEigenpair`. -/
theorem IsTwoParamEigenpair.smul_vecs [CommRing K] [IsDomain K] [Algebra ℝ K]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    {lam mu : K} {u : n → K} {v : m → K}
    (h : IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam mu u v)
    {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0) :
    IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam mu (α • u) (β • v) := by
  refine ⟨smul_ne_zero hα h.ne_zero_left, smul_ne_zero hβ h.ne_zero_right, ?_, ?_⟩
  · rw [mulVec_smul, h.eq_zero_left, smul_zero]
  · rw [mulVec_smul, h.eq_zero_right, smul_zero]

/-- `IsTwoParamEigenvalue A₁ B₁ C₁ A₂ B₂ C₂ lam mu` asserts that `(lam, mu)` is a two-parameter
eigenvalue, i.e., there exist nonzero vectors `u` and `v` solving the coupled system. -/
def IsTwoParamEigenvalue [CommRing K] [Algebra ℝ K]
    (A₁ B₁ C₁ : Matrix n n ℝ) (A₂ B₂ C₂ : Matrix m m ℝ) (lam mu : K) : Prop :=
  ∃ (u : n → K) (v : m → K), IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam mu u v

/-- Unfolded definition of `IsTwoParamEigenvalue`. -/
theorem isTwoParamEigenvalue_def [CommRing K] [Algebra ℝ K]
    (A₁ B₁ C₁ : Matrix n n ℝ) (A₂ B₂ C₂ : Matrix m m ℝ) (lam mu : K) :
    IsTwoParamEigenvalue A₁ B₁ C₁ A₂ B₂ C₂ lam mu =
      ∃ (u : n → K) (v : m → K), IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam mu u v := by rfl

/-- Characterization of `IsTwoParamEigenvalue`. -/
@[simp, grind =]
theorem isTwoParamEigenvalue_iff [CommRing K] [Algebra ℝ K]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ} {lam mu : K} :
    IsTwoParamEigenvalue A₁ B₁ C₁ A₂ B₂ C₂ lam mu ↔
      ∃ (u : n → K) (v : m → K), IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam mu u v := by rfl

/-- Any two-parameter eigenpair witnesses a two-parameter eigenvalue. -/
theorem IsTwoParamEigenvalue.of_eigenpair [CommRing K] [Algebra ℝ K]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    {lam mu : K} {u : n → K} {v : m → K}
    (h : IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam mu u v) :
    IsTwoParamEigenvalue A₁ B₁ C₁ A₂ B₂ C₂ lam mu := ⟨u, v, h⟩

end TwoParamEigenpair

/-! ### 2. Right-definiteness assumptions -/

section RightDefinite

variable {n m : Type*}

/-- Right-definiteness hypotheses for the real two-parameter eigenvalue problem: all six matrices
are symmetric (`IsHermitian`), `-C₁` and `C₂` are positive definite, and `C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂`
is positive definite. -/
class IsRightDefinite (A₁ B₁ C₁ : Matrix n n ℝ) (A₂ B₂ C₂ : Matrix m m ℝ) : Prop where
  /-- Symmetry of `A₁`. -/
  isHermitian_A₁ : A₁.IsHermitian
  /-- Symmetry of `B₁`. -/
  isHermitian_B₁ : B₁.IsHermitian
  /-- Symmetry of `A₂`. -/
  isHermitian_A₂ : A₂.IsHermitian
  /-- Symmetry of `B₂`. -/
  isHermitian_B₂ : B₂.IsHermitian
  /-- Negative definiteness of `C₁`. -/
  posDef_neg_C₁ : (-C₁).PosDef
  /-- Positive definiteness of `C₂`. -/
  posDef_C₂ : C₂.PosDef
  /-- Positive definiteness of the operator determinant `C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂`. -/
  posDef_kronecker : (C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂).PosDef

/-- Symmetry of `C₁` deduced from `(-C₁).PosDef`. -/
theorem IsRightDefinite.isHermitian_C₁
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (h : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂) : C₁.IsHermitian := by
  simpa using h.posDef_neg_C₁.isHermitian.neg

/-- Symmetry of `C₂` deduced from `C₂.PosDef`. -/
theorem IsRightDefinite.isHermitian_C₂
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (h : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂) : C₂.IsHermitian :=
  h.posDef_C₂.isHermitian

/-- Expanded characterization of `IsRightDefinite`. -/
theorem isRightDefinite_iff {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ} :
    IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂ ↔
      A₁.IsHermitian ∧ B₁.IsHermitian ∧ A₂.IsHermitian ∧ B₂.IsHermitian ∧
        (-C₁).PosDef ∧ C₂.PosDef ∧ (C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂).PosDef :=
  ⟨fun h ↦ ⟨h.isHermitian_A₁, h.isHermitian_B₁, h.isHermitian_A₂, h.isHermitian_B₂,
      h.posDef_neg_C₁, h.posDef_C₂, h.posDef_kronecker⟩,
    fun ⟨hA₁, hB₁, hA₂, hB₂, hC₁, hC₂, hK⟩ ↦ ⟨hA₁, hB₁, hA₂, hB₂, hC₁, hC₂, hK⟩⟩

/-- Strict positivity of `u ⬝ᵥ (-C₁) *ᵥ u` for nonzero `u` under right-definiteness. -/
theorem IsRightDefinite.neg_C₁_dotProduct_mulVec_pos [Fintype n]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (h : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂) {u : n → ℝ} (hu : u ≠ 0) :
    0 < u ⬝ᵥ (-C₁) *ᵥ u := by
  simpa only [star_trivial] using h.posDef_neg_C₁.dotProduct_mulVec_pos hu

/-- Strict positivity of `v ⬝ᵥ C₂ *ᵥ v` for nonzero `v` under right-definiteness. -/
theorem IsRightDefinite.C₂_dotProduct_mulVec_pos [Fintype m]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (h : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂) {v : m → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ C₂ *ᵥ v := by
  simpa only [star_trivial] using h.posDef_C₂.dotProduct_mulVec_pos hv

private lemma kronecker_quadForm_mul [Fintype n] [Fintype m] {R : Type*} [CommRing R]
    (A : Matrix n n R) (B : Matrix m m R) (u : n → R) (v : m → R) :
    (fun ij : n × m ↦ u ij.1 * v ij.2) ⬝ᵥ (A ⊗ₖ B) *ᵥ (fun ij : n × m ↦ u ij.1 * v ij.2) =
      (u ⬝ᵥ A *ᵥ u) * (v ⬝ᵥ B *ᵥ v) := by
  rw [kronecker_mulVec_mul]
  simp only [dotProduct, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    mul_mul_mul_comm (u i) (v j) ((A *ᵥ u) i) ((B *ᵥ v) j)

/-- Quadratic form of `C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂` on a rank-one product vector `u ⊗ v`. -/
theorem kronecker_sub_kronecker_quadForm [Fintype n] [Fintype m] {R : Type*} [CommRing R]
    (B₁ C₁ : Matrix n n R) (B₂ C₂ : Matrix m m R) (u : n → R) (v : m → R) :
    (fun ij : n × m ↦ u ij.1 * v ij.2) ⬝ᵥ
        (C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂) *ᵥ (fun ij : n × m ↦ u ij.1 * v ij.2) =
      (u ⬝ᵥ C₁ *ᵥ u) * (v ⬝ᵥ B₂ *ᵥ v) - (u ⬝ᵥ B₁ *ᵥ u) * (v ⬝ᵥ C₂ *ᵥ v) := by
  rw [sub_mulVec, dotProduct_sub, kronecker_quadForm_mul, kronecker_quadForm_mul]

private lemma prod_mul_ne_zero {R : Type*} [MulZeroClass R] [NoZeroDivisors R]
    {u : n → R} {v : m → R} (hu : u ≠ 0) (hv : v ≠ 0) :
    (fun ij : n × m ↦ u ij.1 * v ij.2) ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  exact Function.ne_iff.mpr ⟨(i, j), mul_ne_zero hi hj⟩

/-- Strict positivity of `(u ⬝ᵥ C₁ *ᵥ u) * (v ⬝ᵥ B₂ *ᵥ v) - (u ⬝ᵥ B₁ *ᵥ u) * (v ⬝ᵥ C₂ *ᵥ v)`
for all nonzero `u` and `v` under `IsRightDefinite`. -/
theorem IsRightDefinite.kronecker_quadForm_pos [Fintype n] [Fintype m]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (h : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂) {u : n → ℝ} {v : m → ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    0 < (u ⬝ᵥ C₁ *ᵥ u) * (v ⬝ᵥ B₂ *ᵥ v) - (u ⬝ᵥ B₁ *ᵥ u) * (v ⬝ᵥ C₂ *ᵥ v) := by
  rw [← kronecker_sub_kronecker_quadForm]
  simpa only [star_trivial] using h.posDef_kronecker.dotProduct_mulVec_pos (prod_mul_ne_zero hu hv)

end RightDefinite

/-! ### 3. Affine parameter transformations -/

section AffineTransform

variable {n m : Type*}

private lemma map_affine_comb {p K : Type*} [CommRing K] [Algebra ℝ K]
    (A B C : Matrix p p ℝ) (b₁ b₂ c₁ c₂ : ℝ) (lamTilde muTilde : K) :
    A.map (algebraMap ℝ K) +
        lamTilde • (b₁ • B + b₂ • C).map (algebraMap ℝ K) +
        muTilde • (c₁ • B + c₂ • C).map (algebraMap ℝ K) =
      A.map (algebraMap ℝ K) +
        (b₁ • lamTilde + c₁ • muTilde) • B.map (algebraMap ℝ K) +
        (b₂ • lamTilde + c₂ • muTilde) • C.map (algebraMap ℝ K) := by
  ext i j
  simp only [Matrix.add_apply, map_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul,
    Algebra.smul_def]
  ring

/-- Eigenpair equivalence under an affine parameter change `(B, C) ↦ (b₁ B + b₂ C, c₁ B + c₂ C)`
over any commutative `ℝ`-algebra `K`. -/
theorem isTwoParamEigenpair_affine_iff [Fintype n] [Fintype m] {K : Type*} [CommRing K]
    [Algebra ℝ K] {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (b₁ b₂ c₁ c₂ : ℝ) {lamTilde muTilde : K} {u : n → K} {v : m → K} :
    IsTwoParamEigenpair A₁ (b₁ • B₁ + b₂ • C₁) (c₁ • B₁ + c₂ • C₁)
        A₂ (b₁ • B₂ + b₂ • C₂) (c₁ • B₂ + c₂ • C₂) lamTilde muTilde u v ↔
      IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂
        (b₁ • lamTilde + c₁ • muTilde) (b₂ • lamTilde + c₂ • muTilde) u v := by
  rw [isTwoParamEigenpair_iff, isTwoParamEigenpair_iff,
    map_affine_comb A₁ B₁ C₁ b₁ b₂ c₁ c₂ lamTilde muTilde,
    map_affine_comb A₂ B₂ C₂ b₁ b₂ c₁ c₂ lamTilde muTilde]

/-- Invertible affine parameter change `(B, C) ↦ (b₁ B + b₂ C, c₁ B + c₂ C)` preserves
two-parameter eigenvalues via the inverse linear transformation on `(lam, mu)`. -/
theorem isTwoParamEigenvalue_affine_iff [Fintype n] [Fintype m] {K : Type*} [Field K] [Algebra ℝ K]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    {b₁ b₂ c₁ c₂ : ℝ} (hdet : b₁ * c₂ - b₂ * c₁ ≠ 0) {lam mu : K} :
    IsTwoParamEigenvalue A₁ B₁ C₁ A₂ B₂ C₂ lam mu ↔
      IsTwoParamEigenvalue A₁ (b₁ • B₁ + b₂ • C₁) (c₁ • B₁ + c₂ • C₁)
        A₂ (b₁ • B₂ + b₂ • C₂) (c₁ • B₂ + c₂ • C₂)
        ((b₁ * c₂ - b₂ * c₁)⁻¹ • (c₂ • lam - c₁ • mu))
        ((b₁ * c₂ - b₂ * c₁)⁻¹ • (-b₂ • lam + b₁ • mu)) := by
  set d := b₁ * c₂ - b₂ * c₁
  have hd : algebraMap ℝ K d ≠ 0 := by
    simpa only [map_zero] using (algebraMap ℝ K).injective.ne hdet
  have hd_eq : algebraMap ℝ K d =
      algebraMap ℝ K b₁ * algebraMap ℝ K c₂ - algebraMap ℝ K b₂ * algebraMap ℝ K c₁ := by
    simp [d]
  have hlam : b₁ • (d⁻¹ • (c₂ • lam - c₁ • mu)) + c₁ • (d⁻¹ • (-b₂ • lam + b₁ • mu)) = lam := by
    simp only [Algebra.smul_def, map_inv₀, map_neg]
    field_simp
    rw [hd_eq]
    ring
  have hmu : b₂ • (d⁻¹ • (c₂ • lam - c₁ • mu)) + c₂ • (d⁻¹ • (-b₂ • lam + b₁ • mu)) = mu := by
    simp only [Algebra.smul_def, map_inv₀, map_neg]
    field_simp
    rw [hd_eq]
    ring
  simp_rw [isTwoParamEigenvalue_iff, isTwoParamEigenpair_affine_iff, hlam, hmu]

private lemma kronecker_affine_transform
    (B₁ C₁ : Matrix n n ℝ) (B₂ C₂ : Matrix m m ℝ) (b₁ b₂ c₁ c₂ : ℝ) :
    (c₁ • B₁ + c₂ • C₁) ⊗ₖ (b₁ • B₂ + b₂ • C₂) -
        (b₁ • B₁ + b₂ • C₁) ⊗ₖ (c₁ • B₂ + c₂ • C₂) =
      (b₁ * c₂ - b₂ * c₁) • (C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.sub_apply, kroneckerMap_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma isHermitian_linear_comb {p : Type*}
    {M N : Matrix p p ℝ} (hM : M.IsHermitian) (hN : N.IsHermitian) (a b : ℝ) :
    (a • M + b • N).IsHermitian :=
  (IsSelfAdjoint.smul (IsSelfAdjoint.all a) hM).add
    (IsSelfAdjoint.smul (IsSelfAdjoint.all b) hN)

private lemma exists_affine_transform_isRightDefinite_of_pos
    [Finite n] [Fintype m] [Nonempty n]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hA₁ : A₁.IsHermitian) (hB₁ : B₁.IsHermitian) (hC₁ : C₁.IsHermitian)
    (hA₂ : A₂.IsHermitian) (hB₂ : B₂.IsHermitian) (hC₂ : C₂.IsHermitian)
    (hK : (C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂).PosDef)
    (hv₀ : ∃ v₀ : m → ℝ, 0 < v₀ ⬝ᵥ C₂ *ᵥ v₀) :
    ∃ b₁ b₂ c₁ c₂ : ℝ, b₁ * c₂ - b₂ * c₁ ≠ 0 ∧
      IsRightDefinite A₁ (b₁ • B₁ + b₂ • C₁) (c₁ • B₁ + c₂ • C₁)
        A₂ (b₁ • B₂ + b₂ • C₂) (c₁ • B₂ + c₂ • C₂) := by
  have := Fintype.ofFinite n
  obtain ⟨v₀, hv₀_pos⟩ := hv₀
  have hv₀_ne : v₀ ≠ 0 := by
    rintro rfl
    simp at hv₀_pos
  -- Step 1: shift `Bᵢ ↦ Bᵢ - α Cᵢ` so that `-B₁'` is positive definite.
  set α : ℝ := (v₀ ⬝ᵥ B₂ *ᵥ v₀) / (v₀ ⬝ᵥ C₂ *ᵥ v₀)
  let B₁' := B₁ - α • C₁
  let B₂' := B₂ - α • C₂
  have hB₁'_herm : B₁'.IsHermitian := by
    simpa [B₁', sub_eq_add_neg, neg_smul] using isHermitian_linear_comb hB₁ hC₁ 1 (-α)
  have hB₂'_herm : B₂'.IsHermitian := by
    simpa [B₂', sub_eq_add_neg, neg_smul] using isHermitian_linear_comb hB₂ hC₂ 1 (-α)
  have hK' : (C₁ ⊗ₖ B₂' - B₁' ⊗ₖ C₂).PosDef := by
    have heq : C₁ ⊗ₖ B₂' - B₁' ⊗ₖ C₂ = C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂ := by
      simpa [B₁', B₂', sub_eq_add_neg, neg_smul] using
        kronecker_affine_transform B₁ C₁ B₂ C₂ 1 (-α) 0 1
    rwa [heq]
  have hnegB₁'_pos : (-B₁').PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos hB₁'_herm.neg fun u hu ↦ ?_
    have hk : 0 < (u ⬝ᵥ C₁ *ᵥ u) * (v₀ ⬝ᵥ B₂ *ᵥ v₀) - (u ⬝ᵥ B₁ *ᵥ u) * (v₀ ⬝ᵥ C₂ *ᵥ v₀) := by
      rw [← kronecker_sub_kronecker_quadForm]
      simpa only [star_trivial] using hK.dotProduct_mulVec_pos (prod_mul_ne_zero hu hv₀_ne)
    have hscaled : (v₀ ⬝ᵥ C₂ *ᵥ v₀) * (u ⬝ᵥ (-B₁') *ᵥ u) =
        (u ⬝ᵥ C₁ *ᵥ u) * (v₀ ⬝ᵥ B₂ *ᵥ v₀) - (u ⬝ᵥ B₁ *ᵥ u) * (v₀ ⬝ᵥ C₂ *ᵥ v₀) := by
      simp only [B₁', neg_sub, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, α]
      field_simp [hv₀_pos.ne']
    simpa only [star_trivial] using (mul_pos_iff_of_pos_left hv₀_pos).mp (hscaled ▸ hk)
  -- Step 2: minimize `(u ⬝ᵥ C₁ u) / (u ⬝ᵥ B₁' u)` on the unit sphere in `n → ℝ`.
  let S : Set (n → ℝ) := Metric.sphere 0 1
  have hw_ne : (fun _ : n ↦ (1 : ℝ)) ≠ 0 :=
    Function.ne_iff.mpr ⟨Classical.arbitrary n, one_ne_zero⟩
  have hw_norm : (0 : ℝ) < ‖fun _ : n ↦ (1 : ℝ)‖ := norm_pos_iff.mpr hw_ne
  have hS_ne : S.Nonempty := ⟨‖fun _ : n ↦ (1 : ℝ)‖⁻¹ • (fun _ ↦ 1), by simp [S]⟩
  have hS_comp : IsCompact S := isCompact_sphere 0 1
  let f : (n → ℝ) → ℝ := fun u ↦ (u ⬝ᵥ C₁ *ᵥ u) / (u ⬝ᵥ B₁' *ᵥ u)
  have hf_den_neg : ∀ u ∈ S, u ⬝ᵥ B₁' *ᵥ u < 0 := by
    intro u hu
    have hu_ne : u ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨u, hu⟩
    have hpos : 0 < u ⬝ᵥ (-B₁') *ᵥ u := by
      simpa only [star_trivial] using hnegB₁'_pos.dotProduct_mulVec_pos hu_ne
    simpa [neg_mulVec, dotProduct_neg] using hpos
  have hf_cont : ContinuousOn f S := by
    refine Continuous.continuousOn ?_ |>.div (Continuous.continuousOn ?_) fun u hu ↦
      (hf_den_neg u hu).ne
    · fun_prop
    · fun_prop
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := hS_comp.exists_isMinOn hS_ne hf_cont
  have hu₀_ne : u₀ ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨u₀, hu₀_mem⟩
  have hu₀_B_neg : u₀ ⬝ᵥ B₁' *ᵥ u₀ < 0 := hf_den_neg u₀ hu₀_mem
  set β₀ : ℝ := f u₀
  have hC₂_base_pos : (C₂ - β₀ • B₂').PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos
      (by simpa [sub_eq_add_neg, neg_smul] using isHermitian_linear_comb hC₂ hB₂'_herm 1 (-β₀))
      fun v hv ↦ ?_
    have hk' : 0 < (u₀ ⬝ᵥ C₁ *ᵥ u₀) * (v ⬝ᵥ B₂' *ᵥ v) - (u₀ ⬝ᵥ B₁' *ᵥ u₀) * (v ⬝ᵥ C₂ *ᵥ v) := by
      rw [← kronecker_sub_kronecker_quadForm]
      simpa only [star_trivial] using hK'.dotProduct_mulVec_pos (prod_mul_ne_zero hu₀_ne hv)
    have hscaled : -(u₀ ⬝ᵥ B₁' *ᵥ u₀) * (v ⬝ᵥ (C₂ - β₀ • B₂') *ᵥ v) =
        (u₀ ⬝ᵥ C₁ *ᵥ u₀) * (v ⬝ᵥ B₂' *ᵥ v) - (u₀ ⬝ᵥ B₁' *ᵥ u₀) * (v ⬝ᵥ C₂ *ᵥ v) := by
      simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, β₀, f]
      field_simp [hu₀_B_neg.ne]
      ring
    have hpos_mul : 0 < -(u₀ ⬝ᵥ B₁' *ᵥ u₀) := neg_pos.mpr hu₀_B_neg
    simpa only [star_trivial] using (mul_pos_iff_of_pos_left hpos_mul).mp (hscaled ▸ hk')
  -- Step 3: perturb `β₀` to `β₀ - ε` with `ε > 0` small enough to preserve positivity of `C₂''`.
  have hopen : IsOpen {M : Matrix m m ℝ | ∀ y : m → ℝ, y ≠ 0 → 0 < y ⬝ᵥ M *ᵥ y} := by
    simpa only [star_trivial, RCLike.re_to_real] using
      (TauCeti.isOpen_setOfPred_re_dotProduct_pos (ι := m) (𝕜 := ℝ))
  have hcont_shift : Continuous fun ε : ℝ ↦ C₂ - (β₀ - ε) • B₂' := by fun_prop
  have hmem_zero : (C₂ - (β₀ - 0) • B₂') ∈
      {M : Matrix m m ℝ | ∀ y : m → ℝ, y ≠ 0 → 0 < y ⬝ᵥ M *ᵥ y} := by
    intro y hy
    simpa only [sub_zero, star_trivial] using hC₂_base_pos.dotProduct_mulVec_pos hy
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hmem_zero)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont_shift.continuousAt (x := 0)) r hr_pos
  set ε : ℝ := δ / 2
  have hε_pos : 0 < ε := half_pos hδ_pos
  have hε_dist : dist ε 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    exact half_lt_self hδ_pos
  set β : ℝ := β₀ - ε
  have hC₂''_pos : (C₂ - β • B₂').PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos
      (by simpa [sub_eq_add_neg, neg_smul] using isHermitian_linear_comb hC₂ hB₂'_herm 1 (-β))
      fun y hy ↦ ?_
    simpa only [star_trivial] using hr_sub (hδ hε_dist) y hy
  have hnegC₁''_pos : (-(C₁ - β • B₁')).PosDef := by
    have h_herm : (-(C₁ - β • B₁')).IsHermitian := by
      simpa [sub_eq_add_neg, neg_smul] using (isHermitian_linear_comb hC₁ hB₁'_herm 1 (-β)).neg
    refine PosDef.of_dotProduct_mulVec_pos h_herm fun x hx ↦ ?_
    have hx_norm : 0 < ‖x‖ := norm_pos_iff.mpr hx
    set y : n → ℝ := ‖x‖⁻¹ • x
    have hy_mem : y ∈ S := by simp [S, y, norm_smul, hx_norm.ne']
    have hy_min : β₀ ≤ f y := hu₀_min hy_mem
    have hy_lt : β < f y := lt_of_lt_of_le (sub_lt_self β₀ hε_pos) hy_min
    have hy_B_neg : y ⬝ᵥ B₁' *ᵥ y < 0 := hf_den_neg y hy_mem
    have hy_ineq : y ⬝ᵥ C₁ *ᵥ y < β * (y ⬝ᵥ B₁' *ᵥ y) := (lt_div_iff_of_neg hy_B_neg).mp hy_lt
    have hy_pos : 0 < y ⬝ᵥ (-(C₁ - β • B₁')) *ᵥ y := by
      simp only [neg_sub, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      linarith
    have hx_scale : x ⬝ᵥ (-(C₁ - β • B₁')) *ᵥ x =
        ‖x‖ ^ 2 * (y ⬝ᵥ (-(C₁ - β • B₁')) *ᵥ y) := by
      have hx_eq : x = ‖x‖ • y := by simp [y, smul_smul, hx_norm.ne']
      conv_lhs => rw [hx_eq]
      simp [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    simpa only [star_trivial, hx_scale] using mul_pos (sq_pos_of_pos hx_norm) hy_pos
  have hK'' : ((C₁ - β • B₁') ⊗ₖ B₂' - B₁' ⊗ₖ (C₂ - β • B₂')).PosDef := by
    have heq : (C₁ - β • B₁') ⊗ₖ B₂' - B₁' ⊗ₖ (C₂ - β • B₂') = C₁ ⊗ₖ B₂' - B₁' ⊗ₖ C₂ := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      simp only [Matrix.sub_apply, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rwa [heq]
  -- Step 4: compose the two shifts `(B, C) ↦ (B - α C, C)` and `(B', C') ↦ (B', C' - β B')`.
  refine ⟨1, -α, -β, 1 + α * β, by ring_nf; norm_num, ?_⟩
  have h1B : (1 : ℝ) • B₁ + (-α) • C₁ = B₁' := by
    ext i j
    simp only [B₁', Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have h1C : (-β) • B₁ + (1 + α * β) • C₁ = C₁ - β • B₁' := by
    ext i j
    simp only [B₁', Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have h2B : (1 : ℝ) • B₂ + (-α) • C₂ = B₂' := by
    ext i j
    simp only [B₂', Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have h2C : (-β) • B₂ + (1 + α * β) • C₂ = C₂ - β • B₂' := by
    ext i j
    simp only [B₂', Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hRD : IsRightDefinite A₁ B₁' (C₁ - β • B₁') A₂ B₂' (C₂ - β • B₂') :=
    ⟨hA₁, hB₁'_herm, hA₂, hB₂'_herm, hnegC₁''_pos, hC₂''_pos, hK''⟩
  rwa [← h1C, ← h2C, ← h1B, ← h2B] at hRD

private lemma exists_affine_transform_isRightDefinite_of_kronecker_posDef
    [Finite n] [Finite m] [Nonempty n] [Nonempty m]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hA₁ : A₁.IsHermitian) (hB₁ : B₁.IsHermitian) (hC₁ : C₁.IsHermitian)
    (hA₂ : A₂.IsHermitian) (hB₂ : B₂.IsHermitian) (hC₂ : C₂.IsHermitian)
    (hK : (C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂).PosDef) :
    ∃ b₁ b₂ c₁ c₂ : ℝ, b₁ * c₂ - b₂ * c₁ ≠ 0 ∧
      IsRightDefinite A₁ (b₁ • B₁ + b₂ • C₁) (c₁ • B₁ + c₂ • C₁)
        A₂ (b₁ • B₂ + b₂ • C₂) (c₁ • B₂ + c₂ • C₂) := by
  have := Fintype.ofFinite n
  have := Fintype.ofFinite m
  by_cases hpos : ∃ v₀ : m → ℝ, 0 < v₀ ⬝ᵥ C₂ *ᵥ v₀
  · exact exists_affine_transform_isRightDefinite_of_pos hA₁ hB₁ hC₁ hA₂ hB₂ hC₂ hK hpos
  by_cases hneg : ∃ v₀ : m → ℝ, v₀ ⬝ᵥ C₂ *ᵥ v₀ < 0
  · obtain ⟨v₀, hv₀⟩ := hneg
    have hK' : ((-C₁) ⊗ₖ (-B₂) - (-B₁) ⊗ₖ (-C₂)).PosDef := by
      have heq : (-C₁) ⊗ₖ (-B₂) - (-B₁) ⊗ₖ (-C₂) = C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂ := by
        ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
        simp only [Matrix.sub_apply, kroneckerMap_apply, Matrix.neg_apply]
        ring
      rwa [heq]
    obtain ⟨b₁, b₂, c₁, c₂, hdet, hRD⟩ := exists_affine_transform_isRightDefinite_of_pos
      hA₁ hB₁.neg hC₁.neg hA₂ hB₂.neg hC₂.neg hK'
      ⟨v₀, by rw [neg_mulVec, dotProduct_neg]; exact neg_pos.mpr hv₀⟩
    refine ⟨-b₁, -b₂, -c₁, -c₂, ?_, ?_⟩
    · simpa [mul_neg, neg_mul] using hdet
    · simpa [smul_neg, neg_smul] using hRD
  -- Otherwise `v ⬝ᵥ C₂ *ᵥ v = 0` everywhere; swap `(B, C) ↦ (C, -B)` or `(-C, B)`.
  have hzero : ∀ v : m → ℝ, v ⬝ᵥ C₂ *ᵥ v = 0 := fun v ↦
    le_antisymm (not_lt.mp fun h ↦ hpos ⟨v, h⟩) (not_lt.mp fun h ↦ hneg ⟨v, h⟩)
  let u₀ : n → ℝ := fun _ ↦ 1
  let v₀ : m → ℝ := fun _ ↦ 1
  have hu₀ : u₀ ≠ 0 := Function.ne_iff.mpr ⟨Classical.arbitrary n, one_ne_zero⟩
  have hv₀ : v₀ ≠ 0 := Function.ne_iff.mpr ⟨Classical.arbitrary m, one_ne_zero⟩
  have hkr : 0 < (u₀ ⬝ᵥ C₁ *ᵥ u₀) * (v₀ ⬝ᵥ B₂ *ᵥ v₀) := by
    have hk : 0 < (u₀ ⬝ᵥ C₁ *ᵥ u₀) * (v₀ ⬝ᵥ B₂ *ᵥ v₀) -
        (u₀ ⬝ᵥ B₁ *ᵥ u₀) * (v₀ ⬝ᵥ C₂ *ᵥ v₀) := by
      rw [← kronecker_sub_kronecker_quadForm]
      simpa only [star_trivial] using hK.dotProduct_mulVec_pos (prod_mul_ne_zero hu₀ hv₀)
    simpa [hzero v₀] using hk
  have hB₂_ne : v₀ ⬝ᵥ B₂ *ᵥ v₀ ≠ 0 := right_ne_zero_of_mul hkr.ne'
  rcases hB₂_ne.lt_or_gt with hlt | hgt
  · have hK' : ((-B₁) ⊗ₖ C₂ - C₁ ⊗ₖ (-B₂)).PosDef := by
      have heq : (-B₁) ⊗ₖ C₂ - C₁ ⊗ₖ (-B₂) = C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂ := by
        ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
        simp only [Matrix.sub_apply, kroneckerMap_apply, Matrix.neg_apply]
        ring
      rwa [heq]
    obtain ⟨b₁, b₂, c₁, c₂, hdet, hRD⟩ := exists_affine_transform_isRightDefinite_of_pos
      hA₁ hC₁ hB₁.neg hA₂ hC₂ hB₂.neg hK'
      ⟨v₀, by rw [neg_mulVec, dotProduct_neg]; exact neg_pos.mpr hlt⟩
    refine ⟨-b₂, b₁, -c₂, c₁, ?_, ?_⟩
    · exact fun h ↦ hdet (by linear_combination h)
    · rw [add_comm ((-b₂) • B₁), add_comm ((-c₂) • B₁), add_comm ((-b₂) • B₂),
        add_comm ((-c₂) • B₂)]
      simpa [neg_smul, smul_neg] using hRD
  · have hK' : (B₁ ⊗ₖ (-C₂) - (-C₁) ⊗ₖ B₂).PosDef := by
      have heq : B₁ ⊗ₖ (-C₂) - (-C₁) ⊗ₖ B₂ = C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂ := by
        ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
        simp only [Matrix.sub_apply, kroneckerMap_apply, Matrix.neg_apply]
        ring
      rwa [heq]
    obtain ⟨b₁, b₂, c₁, c₂, hdet, hRD⟩ := exists_affine_transform_isRightDefinite_of_pos
      hA₁ hC₁.neg hB₁ hA₂ hC₂.neg hB₂ hK' ⟨v₀, hgt⟩
    refine ⟨b₂, -b₁, c₂, -c₁, ?_, ?_⟩
    · exact fun h ↦ hdet (by linear_combination h)
    · rw [add_comm (b₂ • B₁), add_comm (c₂ • B₁), add_comm (b₂ • B₂), add_comm (c₂ • B₂)]
      simpa [neg_smul, smul_neg] using hRD

/-- For nonempty dimensions and six real symmetric matrices, if `C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂` is either
positive definite or negative definite, then there exists an invertible affine transformation of
`(B, C)` satisfying `IsRightDefinite`. -/
theorem exists_affine_transform_isRightDefinite
    [Finite n] [Finite m] [Nonempty n] [Nonempty m]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hA₁ : A₁.IsHermitian) (hB₁ : B₁.IsHermitian) (hC₁ : C₁.IsHermitian)
    (hA₂ : A₂.IsHermitian) (hB₂ : B₂.IsHermitian) (hC₂ : C₂.IsHermitian)
    (hK : (C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂).PosDef ∨ (-(C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂)).PosDef) :
    ∃ b₁ b₂ c₁ c₂ : ℝ, b₁ * c₂ - b₂ * c₁ ≠ 0 ∧
      IsRightDefinite A₁ (b₁ • B₁ + b₂ • C₁) (c₁ • B₁ + c₂ • C₁)
        A₂ (b₁ • B₂ + b₂ • C₂) (c₁ • B₂ + c₂ • C₂) := by
  rcases hK with hKpos | hKneg
  · exact exists_affine_transform_isRightDefinite_of_kronecker_posDef
      hA₁ hB₁ hC₁ hA₂ hB₂ hC₂ hKpos
  · have hK' : ((-C₁) ⊗ₖ B₂ - B₁ ⊗ₖ (-C₂)).PosDef := by
      have heq : (-C₁) ⊗ₖ B₂ - B₁ ⊗ₖ (-C₂) = -(C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂) := by
        ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
        simp only [Matrix.sub_apply, kroneckerMap_apply, Matrix.neg_apply]
        ring
      rwa [heq]
    obtain ⟨b₁, b₂, c₁, c₂, hdet, hRD⟩ :=
      exists_affine_transform_isRightDefinite_of_kronecker_posDef
        hA₁ hB₁ hC₁.neg hA₂ hB₂ hC₂.neg hK'
    refine ⟨b₁, -b₂, c₁, -c₂, ?_, ?_⟩
    · exact fun h ↦ hdet (by linear_combination -h)
    · simpa [smul_neg, neg_smul] using hRD

end AffineTransform

/-! ### 4. Section 2.1 tensor operators, vectorization, subproblem pencils, and Rayleigh quotient -/

section TensorOperators

variable {n m : Type*} [Fintype n] [Fintype m]

/-- The matrix operator `M₀(X) = B₁ X C₂ᵀ - C₁ X B₂ᵀ` on `Matrix n m ℝ`. -/
def twoParamM₀ (B₁ C₁ : Matrix n n ℝ) (B₂ C₂ : Matrix m m ℝ) (X : Matrix n m ℝ) :
    Matrix n m ℝ :=
  B₁ * X * C₂ᵀ - C₁ * X * B₂ᵀ

/-- Unfolded definition of `twoParamM₀`. -/
theorem twoParamM₀_def (B₁ C₁ : Matrix n n ℝ) (B₂ C₂ : Matrix m m ℝ) :
    twoParamM₀ B₁ C₁ B₂ C₂ = fun X ↦ B₁ * X * C₂ᵀ - C₁ * X * B₂ᵀ := by rfl

/-- Evaluation of `twoParamM₀` at a matrix `X`. -/
@[simp, grind =]
theorem twoParamM₀_apply (B₁ C₁ : Matrix n n ℝ) (B₂ C₂ : Matrix m m ℝ) (X : Matrix n m ℝ) :
    twoParamM₀ B₁ C₁ B₂ C₂ X = B₁ * X * C₂ᵀ - C₁ * X * B₂ᵀ := by rfl

/-- The matrix operator `M₁(X) = A₁ X C₂ᵀ - C₁ X A₂ᵀ` on `Matrix n m ℝ`. -/
def twoParamM₁ (A₁ C₁ : Matrix n n ℝ) (A₂ C₂ : Matrix m m ℝ) (X : Matrix n m ℝ) :
    Matrix n m ℝ :=
  A₁ * X * C₂ᵀ - C₁ * X * A₂ᵀ

/-- Unfolded definition of `twoParamM₁`. -/
theorem twoParamM₁_def (A₁ C₁ : Matrix n n ℝ) (A₂ C₂ : Matrix m m ℝ) :
    twoParamM₁ A₁ C₁ A₂ C₂ = fun X ↦ A₁ * X * C₂ᵀ - C₁ * X * A₂ᵀ := by rfl

/-- Evaluation of `twoParamM₁` at a matrix `X`. -/
@[simp, grind =]
theorem twoParamM₁_apply (A₁ C₁ : Matrix n n ℝ) (A₂ C₂ : Matrix m m ℝ) (X : Matrix n m ℝ) :
    twoParamM₁ A₁ C₁ A₂ C₂ X = A₁ * X * C₂ᵀ - C₁ * X * A₂ᵀ := by rfl

/-- The matrix operator `M₂(X) = B₁ X A₂ᵀ - A₁ X B₂ᵀ` on `Matrix n m ℝ`. -/
def twoParamM₂ (B₁ A₁ : Matrix n n ℝ) (B₂ A₂ : Matrix m m ℝ) (X : Matrix n m ℝ) :
    Matrix n m ℝ :=
  B₁ * X * A₂ᵀ - A₁ * X * B₂ᵀ

/-- Unfolded definition of `twoParamM₂`. -/
theorem twoParamM₂_def (B₁ A₁ : Matrix n n ℝ) (B₂ A₂ : Matrix m m ℝ) :
    twoParamM₂ B₁ A₁ B₂ A₂ = fun X ↦ B₁ * X * A₂ᵀ - A₁ * X * B₂ᵀ := by rfl

/-- Evaluation of `twoParamM₂` at a matrix `X`. -/
@[simp, grind =]
theorem twoParamM₂_apply (B₁ A₁ : Matrix n n ℝ) (B₂ A₂ : Matrix m m ℝ) (X : Matrix n m ℝ) :
    twoParamM₂ B₁ A₁ B₂ A₂ X = B₁ * X * A₂ᵀ - A₁ * X * B₂ᵀ := by rfl

private lemma two_sided_diff_smul (M₁ N₁ : Matrix n n ℝ) (M₂ N₂ : Matrix m m ℝ)
    (c : ℝ) (X : Matrix n m ℝ) :
    M₁ * (c • X) * N₂ᵀ - N₁ * (c • X) * M₂ᵀ = c • (M₁ * X * N₂ᵀ - N₁ * X * M₂ᵀ) := by
  simp [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

private lemma two_sided_diff_add (M₁ N₁ : Matrix n n ℝ) (M₂ N₂ : Matrix m m ℝ)
    (X Y : Matrix n m ℝ) :
    M₁ * (X + Y) * N₂ᵀ - N₁ * (X + Y) * M₂ᵀ =
      (M₁ * X * N₂ᵀ - N₁ * X * M₂ᵀ) + (M₁ * Y * N₂ᵀ - N₁ * Y * M₂ᵀ) := by
  simp only [Matrix.mul_add, Matrix.add_mul]
  abel

/-- Scalar homogeneity of `twoParamM₀`. -/
theorem twoParamM₀_smul (B₁ C₁ : Matrix n n ℝ) (B₂ C₂ : Matrix m m ℝ)
    (c : ℝ) (X : Matrix n m ℝ) :
    twoParamM₀ B₁ C₁ B₂ C₂ (c • X) = c • twoParamM₀ B₁ C₁ B₂ C₂ X :=
  two_sided_diff_smul B₁ C₁ B₂ C₂ c X

/-- Scalar homogeneity of `twoParamM₁`. -/
theorem twoParamM₁_smul (A₁ C₁ : Matrix n n ℝ) (A₂ C₂ : Matrix m m ℝ)
    (c : ℝ) (X : Matrix n m ℝ) :
    twoParamM₁ A₁ C₁ A₂ C₂ (c • X) = c • twoParamM₁ A₁ C₁ A₂ C₂ X :=
  two_sided_diff_smul A₁ C₁ A₂ C₂ c X

/-- Scalar homogeneity of `twoParamM₂`. -/
theorem twoParamM₂_smul (B₁ A₁ : Matrix n n ℝ) (B₂ A₂ : Matrix m m ℝ)
    (c : ℝ) (X : Matrix n m ℝ) :
    twoParamM₂ B₁ A₁ B₂ A₂ (c • X) = c • twoParamM₂ B₁ A₁ B₂ A₂ X :=
  two_sided_diff_smul B₁ A₁ B₂ A₂ c X

/-- Additivity of `twoParamM₀`. -/
theorem twoParamM₀_add (B₁ C₁ : Matrix n n ℝ) (B₂ C₂ : Matrix m m ℝ) (X Y : Matrix n m ℝ) :
    twoParamM₀ B₁ C₁ B₂ C₂ (X + Y) = twoParamM₀ B₁ C₁ B₂ C₂ X + twoParamM₀ B₁ C₁ B₂ C₂ Y :=
  two_sided_diff_add B₁ C₁ B₂ C₂ X Y

/-- Additivity of `twoParamM₁`. -/
theorem twoParamM₁_add (A₁ C₁ : Matrix n n ℝ) (A₂ C₂ : Matrix m m ℝ) (X Y : Matrix n m ℝ) :
    twoParamM₁ A₁ C₁ A₂ C₂ (X + Y) = twoParamM₁ A₁ C₁ A₂ C₂ X + twoParamM₁ A₁ C₁ A₂ C₂ Y :=
  two_sided_diff_add A₁ C₁ A₂ C₂ X Y

/-- Additivity of `twoParamM₂`. -/
theorem twoParamM₂_add (B₁ A₁ : Matrix n n ℝ) (B₂ A₂ : Matrix m m ℝ) (X Y : Matrix n m ℝ) :
    twoParamM₂ B₁ A₁ B₂ A₂ (X + Y) = twoParamM₂ B₁ A₁ B₂ A₂ X + twoParamM₂ B₁ A₁ B₂ A₂ Y :=
  two_sided_diff_add B₁ A₁ B₂ A₂ X Y

private lemma frobenius_inner_mul_mul_transpose
    {M₁ : Matrix n n ℝ} {M₂ : Matrix m m ℝ}
    (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian) (X Y : Matrix n m ℝ) :
    ⟪X, M₁ * Y * M₂ᵀ⟫_ℝ = ⟪M₁ * X * M₂ᵀ, Y⟫_ℝ := by
  have h1 : M₁ᵀ = M₁ := hM₁.eq
  have h2 : M₂ᵀ = M₂ := hM₂.eq
  have hM₁_symm : ∀ i k, M₁ i k = M₁ k i := fun i k ↦ by
    conv_lhs => rw [← h1]
    rfl
  have hM₂_symm : ∀ j l, M₂ j l = M₂ l j := fun j l ↦ by
    conv_lhs => rw [← h2]
    rfl
  simp only [frobenius_real_inner_eq_sum_mul, Matrix.mul_apply, h2,
    Finset.mul_sum, Finset.sum_mul]
  conv_lhs => enter [2, i, 2, j]; rw [Finset.sum_comm]
  conv_lhs => enter [2, i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs => enter [2, k, 2, i]; rw [Finset.sum_comm]
  conv_lhs => enter [2, k]; rw [Finset.sum_comm]
  conv_rhs => enter [2, k, 2, l]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [hM₁_symm i k, hM₂_symm l j]
  ring

private lemma frobenius_inner_two_sided_diff
    {M₁ N₁ : Matrix n n ℝ} {M₂ N₂ : Matrix m m ℝ}
    (hM₁ : M₁.IsHermitian) (hN₁ : N₁.IsHermitian)
    (hM₂ : M₂.IsHermitian) (hN₂ : N₂.IsHermitian) (X Y : Matrix n m ℝ) :
    ⟪X, M₁ * Y * N₂ᵀ - N₁ * Y * M₂ᵀ⟫_ℝ = ⟪M₁ * X * N₂ᵀ - N₁ * X * M₂ᵀ, Y⟫_ℝ := by
  rw [inner_sub_right, inner_sub_left, frobenius_inner_mul_mul_transpose hM₁ hN₂,
    frobenius_inner_mul_mul_transpose hN₁ hM₂]

/-- Frobenius inner product symmetry of `twoParamM₀` for symmetric matrices. -/
theorem frobenius_inner_twoParamM₀
    {B₁ C₁ : Matrix n n ℝ} {B₂ C₂ : Matrix m m ℝ}
    (hB₁ : B₁.IsHermitian) (hC₁ : C₁.IsHermitian)
    (hB₂ : B₂.IsHermitian) (hC₂ : C₂.IsHermitian) (X Y : Matrix n m ℝ) :
    ⟪X, twoParamM₀ B₁ C₁ B₂ C₂ Y⟫_ℝ = ⟪twoParamM₀ B₁ C₁ B₂ C₂ X, Y⟫_ℝ :=
  frobenius_inner_two_sided_diff hB₁ hC₁ hB₂ hC₂ X Y

/-- Frobenius inner product symmetry of `twoParamM₁` for symmetric matrices. -/
theorem frobenius_inner_twoParamM₁
    {A₁ C₁ : Matrix n n ℝ} {A₂ C₂ : Matrix m m ℝ}
    (hA₁ : A₁.IsHermitian) (hC₁ : C₁.IsHermitian)
    (hA₂ : A₂.IsHermitian) (hC₂ : C₂.IsHermitian) (X Y : Matrix n m ℝ) :
    ⟪X, twoParamM₁ A₁ C₁ A₂ C₂ Y⟫_ℝ = ⟪twoParamM₁ A₁ C₁ A₂ C₂ X, Y⟫_ℝ :=
  frobenius_inner_two_sided_diff hA₁ hC₁ hA₂ hC₂ X Y

/-- Frobenius inner product symmetry of `twoParamM₂` for symmetric matrices. -/
theorem frobenius_inner_twoParamM₂
    {B₁ A₁ : Matrix n n ℝ} {B₂ A₂ : Matrix m m ℝ}
    (hB₁ : B₁.IsHermitian) (hA₁ : A₁.IsHermitian)
    (hB₂ : B₂.IsHermitian) (hA₂ : A₂.IsHermitian) (X Y : Matrix n m ℝ) :
    ⟪X, twoParamM₂ B₁ A₁ B₂ A₂ Y⟫_ℝ = ⟪twoParamM₂ B₁ A₁ B₂ A₂ X, Y⟫_ℝ :=
  frobenius_inner_two_sided_diff hB₁ hA₁ hB₂ hA₂ X Y

end TensorOperators

section RowVecEquiv

/-- Row-stacking vectorization linear equivalence `Matrix n m R ≃ₗ[R] (n × m → R)` sending
`X` to `fun ij ↦ X ij.1 ij.2`. -/
def rowVecEquiv (n m R : Type*) [Semiring R] : Matrix n m R ≃ₗ[R] (n × m → R) where
  toFun X ij := X ij.1 ij.2
  invFun v := Matrix.of fun i j ↦ v (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional expansion of `rowVecEquiv`. -/
theorem rowVecEquiv_def (n m R : Type*) [Semiring R] :
    rowVecEquiv n m R =
      { toFun := fun X ij ↦ X ij.1 ij.2
        invFun := fun v ↦ Matrix.of fun i j ↦ v (i, j)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } := by rfl

/-- Evaluation of `rowVecEquiv n m R X` at `(i, j)` returns `X i j`. -/
@[simp, grind =]
theorem rowVecEquiv_apply {n m R : Type*} [Semiring R] (X : Matrix n m R) (ij : n × m) :
    rowVecEquiv n m R X ij = X ij.1 ij.2 := by rfl

/-- Evaluation of `(Matrix.rowVecEquiv n m R).symm v` at `(i, j)` returns `v (i, j)`. -/
@[simp, grind =]
theorem rowVecEquiv_symm_apply {n m R : Type*} [Semiring R]
    (v : n × m → R) (i : n) (j : m) :
    (rowVecEquiv n m R).symm v i j = v (i, j) := by rfl

/-- Row-stacking a rank-one outer product `vecMulVec u v` produces `fun ij ↦ u ij.1 * v ij.2`. -/
theorem rowVecEquiv_vecMulVec {n m R : Type*} [Semiring R] (u : n → R) (v : m → R) :
    rowVecEquiv n m R (vecMulVec u v) = fun ij ↦ u ij.1 * v ij.2 := by
  rfl

/-- Row-stacking intertwines `X ↦ A * X * Bᵀ` with Kronecker multiplication `(A ⊗ₖ B) *ᵥ _`. -/
theorem rowVecEquiv_mul_mul_transpose {l n m p R : Type*} [CommSemiring R]
    [Fintype n] [Fintype m] (A : Matrix l n R) (X : Matrix n m R) (B : Matrix p m R) :
    rowVecEquiv l p R (A * X * Bᵀ) = (A ⊗ₖ B) *ᵥ rowVecEquiv n m R X := by
  ext ⟨i, k⟩
  simp only [rowVecEquiv_apply, Matrix.mul_apply, transpose_apply, mulVec, dotProduct,
    kronecker_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

/-- The Euclidean dot product of row-stacked real matrices equals their Frobenius inner product. -/
theorem dotProduct_rowVecEquiv {n m : Type*} [Fintype n] [Fintype m] (X Y : Matrix n m ℝ) :
    rowVecEquiv n m ℝ X ⬝ᵥ rowVecEquiv n m ℝ Y = ⟪X, Y⟫_ℝ := by
  rw [frobenius_real_inner_eq_sum_mul]
  simp [dotProduct, Fintype.sum_prod_type]

/-- Under row-vectorization, `-⟪X, twoParamM₀ B₁ C₁ B₂ C₂ X⟫_ℝ` equals the quadratic form of
`C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂`. -/
theorem neg_frobenius_inner_twoParamM₀_eq_dotProduct_kronecker
    {n m : Type*} [Fintype n] [Fintype m]
    (B₁ C₁ : Matrix n n ℝ) (B₂ C₂ : Matrix m m ℝ) (X : Matrix n m ℝ) :
    -⟪X, twoParamM₀ B₁ C₁ B₂ C₂ X⟫_ℝ =
      rowVecEquiv n m ℝ X ⬝ᵥ (C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂) *ᵥ rowVecEquiv n m ℝ X := by
  have hvec : rowVecEquiv n m ℝ (-twoParamM₀ B₁ C₁ B₂ C₂ X) =
      (C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂) *ᵥ rowVecEquiv n m ℝ X := by
    rw [sub_mulVec, ← rowVecEquiv_mul_mul_transpose, ← rowVecEquiv_mul_mul_transpose, ← map_sub]
    congr 1
    rw [twoParamM₀_apply, neg_sub]
  rw [← hvec, dotProduct_rowVecEquiv, inner_neg_right]

/-- Negative definiteness of `twoParamM₀`: for any nonzero `X : Matrix n m ℝ`,
`0 < -⟪X, twoParamM₀ B₁ C₁ B₂ C₂ X⟫_ℝ` whenever `(C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂).PosDef`. -/
theorem neg_frobenius_inner_twoParamM₀_pos
    {n m : Type*} [Fintype n] [Fintype m]
    {B₁ C₁ : Matrix n n ℝ} {B₂ C₂ : Matrix m m ℝ}
    (hK : (C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂).PosDef) {X : Matrix n m ℝ} (hX : X ≠ 0) :
    0 < -⟪X, twoParamM₀ B₁ C₁ B₂ C₂ X⟫_ℝ := by
  rw [neg_frobenius_inner_twoParamM₀_eq_dotProduct_kronecker]
  have hv : rowVecEquiv n m ℝ X ≠ 0 := (LinearEquiv.map_ne_zero_iff (rowVecEquiv n m ℝ)).mpr hX
  simpa only [star_trivial] using hK.dotProduct_mulVec_pos hv

end RowVecEquiv

section QuadFormAndSubproblems

variable {n m : Type*}

/-- Quadratic form `u ⬝ᵥ A *ᵥ u` of a square real matrix `A` evaluated at `u : n → ℝ`. -/
def quadForm [Fintype n] (A : Matrix n n ℝ) (u : n → ℝ) : ℝ := u ⬝ᵥ A *ᵥ u

/-- Unfolded definition of `quadForm`. -/
theorem quadForm_def [Fintype n] (A : Matrix n n ℝ) : quadForm A = fun u ↦ u ⬝ᵥ A *ᵥ u := by rfl

/-- Evaluation of `quadForm A` at `u`. -/
@[simp, grind =]
theorem quadForm_apply [Fintype n] (A : Matrix n n ℝ) (u : n → ℝ) :
    quadForm A u = u ⬝ᵥ A *ᵥ u := by rfl

/-- Quadratic scaling of `quadForm`: `quadForm A (c • u) = c ^ 2 * quadForm A u`. -/
theorem quadForm_smul [Fintype n] (A : Matrix n n ℝ) (c : ℝ) (u : n → ℝ) :
    quadForm A (c • u) = c ^ 2 * quadForm A u := by
  simp only [quadForm_apply, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- Sign invariance of `quadForm` in the vector argument. -/
theorem quadForm_neg [Fintype n] (A : Matrix n n ℝ) (u : n → ℝ) :
    quadForm A (-u) = quadForm A u := by
  simp only [quadForm_apply, mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]

/-- Expansion of `quadForm A (u + w)` in the vector argument. -/
theorem quadForm_add_right [Fintype n] (A : Matrix n n ℝ) (u w : n → ℝ) :
    quadForm A (u + w) = quadForm A u + u ⬝ᵥ A *ᵥ w + w ⬝ᵥ A *ᵥ u + quadForm A w := by
  simp only [quadForm_apply, mulVec_add, add_dotProduct, dotProduct_add]
  ring

/-- Expansion of `quadForm A (u - w)` in the vector argument. -/
theorem quadForm_sub_right [Fintype n] (A : Matrix n n ℝ) (u w : n → ℝ) :
    quadForm A (u - w) = quadForm A u - u ⬝ᵥ A *ᵥ w - w ⬝ᵥ A *ᵥ u + quadForm A w := by
  simp only [quadForm_apply, mulVec_sub, sub_dotProduct, dotProduct_sub]
  ring

/-- Left subproblem operator `c₂(v) A₁ - a₂(v) C₁` from fixing `v`. -/
def subprobLeftMat [Fintype m] (A₁ C₁ : Matrix n n ℝ) (A₂ C₂ : Matrix m m ℝ) (v : m → ℝ) :
    Matrix n n ℝ :=
  quadForm C₂ v • A₁ - quadForm A₂ v • C₁

/-- Unfolded definition of `subprobLeftMat`. -/
theorem subprobLeftMat_def [Fintype m] (A₁ C₁ : Matrix n n ℝ) (A₂ C₂ : Matrix m m ℝ) :
    subprobLeftMat A₁ C₁ A₂ C₂ = fun v ↦ quadForm C₂ v • A₁ - quadForm A₂ v • C₁ := by rfl

/-- Evaluation of `subprobLeftMat` at `v`. -/
@[simp, grind =]
theorem subprobLeftMat_apply [Fintype m] (A₁ C₁ : Matrix n n ℝ) (A₂ C₂ : Matrix m m ℝ)
    (v : m → ℝ) :
    subprobLeftMat A₁ C₁ A₂ C₂ v = quadForm C₂ v • A₁ - quadForm A₂ v • C₁ := by rfl

/-- Left subproblem metric `b₂(v) C₁ - c₂(v) B₁` from fixing `v`. -/
def subprobLeftMetric [Fintype m] (B₁ C₁ : Matrix n n ℝ) (B₂ C₂ : Matrix m m ℝ) (v : m → ℝ) :
    Matrix n n ℝ :=
  quadForm B₂ v • C₁ - quadForm C₂ v • B₁

/-- Unfolded definition of `subprobLeftMetric`. -/
theorem subprobLeftMetric_def [Fintype m] (B₁ C₁ : Matrix n n ℝ) (B₂ C₂ : Matrix m m ℝ) :
    subprobLeftMetric B₁ C₁ B₂ C₂ = fun v ↦ quadForm B₂ v • C₁ - quadForm C₂ v • B₁ := by rfl

/-- Evaluation of `subprobLeftMetric` at `v`. -/
@[simp, grind =]
theorem subprobLeftMetric_apply [Fintype m] (B₁ C₁ : Matrix n n ℝ) (B₂ C₂ : Matrix m m ℝ)
    (v : m → ℝ) :
    subprobLeftMetric B₁ C₁ B₂ C₂ v = quadForm B₂ v • C₁ - quadForm C₂ v • B₁ := by rfl

/-- Right subproblem operator `a₁(u) C₂ - c₁(u) A₂` from fixing `u`. -/
def subprobRightMat [Fintype n] (A₁ C₁ : Matrix n n ℝ) (A₂ C₂ : Matrix m m ℝ) (u : n → ℝ) :
    Matrix m m ℝ :=
  quadForm A₁ u • C₂ - quadForm C₁ u • A₂

/-- Unfolded definition of `subprobRightMat`. -/
theorem subprobRightMat_def [Fintype n] (A₁ C₁ : Matrix n n ℝ) (A₂ C₂ : Matrix m m ℝ) :
    subprobRightMat A₁ C₁ A₂ C₂ = fun u ↦ quadForm A₁ u • C₂ - quadForm C₁ u • A₂ := by rfl

/-- Evaluation of `subprobRightMat` at `u`. -/
@[simp, grind =]
theorem subprobRightMat_apply [Fintype n] (A₁ C₁ : Matrix n n ℝ) (A₂ C₂ : Matrix m m ℝ)
    (u : n → ℝ) :
    subprobRightMat A₁ C₁ A₂ C₂ u = quadForm A₁ u • C₂ - quadForm C₁ u • A₂ := by rfl

/-- Right subproblem metric `c₁(u) B₂ - b₁(u) C₂` from fixing `u`. -/
def subprobRightMetric [Fintype n] (B₁ C₁ : Matrix n n ℝ) (B₂ C₂ : Matrix m m ℝ) (u : n → ℝ) :
    Matrix m m ℝ :=
  quadForm C₁ u • B₂ - quadForm B₁ u • C₂

/-- Unfolded definition of `subprobRightMetric`. -/
theorem subprobRightMetric_def [Fintype n] (B₁ C₁ : Matrix n n ℝ) (B₂ C₂ : Matrix m m ℝ) :
    subprobRightMetric B₁ C₁ B₂ C₂ = fun u ↦ quadForm C₁ u • B₂ - quadForm B₁ u • C₂ := by rfl

/-- Evaluation of `subprobRightMetric` at `u`. -/
@[simp, grind =]
theorem subprobRightMetric_apply [Fintype n] (B₁ C₁ : Matrix n n ℝ) (B₂ C₂ : Matrix m m ℝ)
    (u : n → ℝ) :
    subprobRightMetric B₁ C₁ B₂ C₂ u = quadForm C₁ u • B₂ - quadForm B₁ u • C₂ := by rfl

private lemma isHermitian_smul_sub_smul {p : Type*}
    {M N : Matrix p p ℝ} (hM : M.IsHermitian) (hN : N.IsHermitian) (a b : ℝ) :
    (a • M - b • N).IsHermitian := by
  simpa [sub_eq_add_neg, neg_smul] using isHermitian_linear_comb hM hN a (-b)

/-- Symmetry of `subprobLeftMat` when `A₁` and `C₁` are symmetric. -/
theorem isHermitian_subprobLeftMat [Fintype m] {A₁ C₁ : Matrix n n ℝ} (A₂ C₂ : Matrix m m ℝ)
    (hA₁ : A₁.IsHermitian) (hC₁ : C₁.IsHermitian) (v : m → ℝ) :
    (subprobLeftMat A₁ C₁ A₂ C₂ v).IsHermitian :=
  isHermitian_smul_sub_smul hA₁ hC₁ _ _

/-- Symmetry of `subprobLeftMetric` when `B₁` and `C₁` are symmetric. -/
theorem isHermitian_subprobLeftMetric [Fintype m] {B₁ C₁ : Matrix n n ℝ} (B₂ C₂ : Matrix m m ℝ)
    (hB₁ : B₁.IsHermitian) (hC₁ : C₁.IsHermitian) (v : m → ℝ) :
    (subprobLeftMetric B₁ C₁ B₂ C₂ v).IsHermitian :=
  isHermitian_smul_sub_smul hC₁ hB₁ _ _

/-- Symmetry of `subprobRightMat` when `A₂` and `C₂` are symmetric. -/
theorem isHermitian_subprobRightMat [Fintype n] (A₁ C₁ : Matrix n n ℝ) {A₂ C₂ : Matrix m m ℝ}
    (hA₂ : A₂.IsHermitian) (hC₂ : C₂.IsHermitian) (u : n → ℝ) :
    (subprobRightMat A₁ C₁ A₂ C₂ u).IsHermitian :=
  isHermitian_smul_sub_smul hC₂ hA₂ _ _

/-- Symmetry of `subprobRightMetric` when `B₂` and `C₂` are symmetric. -/
theorem isHermitian_subprobRightMetric [Fintype n] (B₁ C₁ : Matrix n n ℝ) {B₂ C₂ : Matrix m m ℝ}
    (hB₂ : B₂.IsHermitian) (hC₂ : C₂.IsHermitian) (u : n → ℝ) :
    (subprobRightMetric B₁ C₁ B₂ C₂ u).IsHermitian :=
  isHermitian_smul_sub_smul hB₂ hC₂ _ _

/-- Positive definiteness of `subprobLeftMetric` for any nonzero `v : m → ℝ`. -/
theorem subprobLeftMetric_posDef [Finite n] [Fintype m]
    {B₁ C₁ : Matrix n n ℝ} {B₂ C₂ : Matrix m m ℝ}
    (hB₁ : B₁.IsHermitian) (hC₁ : C₁.IsHermitian)
    (hK : (C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂).PosDef) {v : m → ℝ} (hv : v ≠ 0) :
    (subprobLeftMetric B₁ C₁ B₂ C₂ v).PosDef := by
  have := Fintype.ofFinite n
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_subprobLeftMetric B₂ C₂ hB₁ hC₁ v)
    fun u hu ↦ ?_
  have hk : 0 < (u ⬝ᵥ C₁ *ᵥ u) * (v ⬝ᵥ B₂ *ᵥ v) - (u ⬝ᵥ B₁ *ᵥ u) * (v ⬝ᵥ C₂ *ᵥ v) := by
    rw [← kronecker_sub_kronecker_quadForm]
    simpa only [star_trivial] using hK.dotProduct_mulVec_pos (prod_mul_ne_zero hu hv)
  simpa [subprobLeftMetric_apply, quadForm_apply, sub_mulVec, smul_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, mul_comm] using hk

/-- Positive definiteness of `subprobRightMetric` for any nonzero `u : n → ℝ`. -/
theorem subprobRightMetric_posDef [Fintype n] [Finite m]
    {B₁ C₁ : Matrix n n ℝ} {B₂ C₂ : Matrix m m ℝ}
    (hB₂ : B₂.IsHermitian) (hC₂ : C₂.IsHermitian)
    (hK : (C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂).PosDef) {u : n → ℝ} (hu : u ≠ 0) :
    (subprobRightMetric B₁ C₁ B₂ C₂ u).PosDef := by
  have := Fintype.ofFinite m
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_subprobRightMetric B₁ C₁ hB₂ hC₂ u)
    fun v hv ↦ ?_
  have hk : 0 < (u ⬝ᵥ C₁ *ᵥ u) * (v ⬝ᵥ B₂ *ᵥ v) - (u ⬝ᵥ B₁ *ᵥ u) * (v ⬝ᵥ C₂ *ᵥ v) := by
    rw [← kronecker_sub_kronecker_quadForm]
    simpa only [star_trivial] using hK.dotProduct_mulVec_pos (prod_mul_ne_zero hu hv)
  simpa [subprobRightMetric_apply, quadForm_apply, sub_mulVec, smul_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] using hk

/-- Action of the two-sided operator `X ↦ A * X * Bᵀ` on a rank-one outer product `vecMulVec u v`.
-/
theorem mul_vecMulVec_mul_transpose [Fintype n] [Fintype m] {l p R : Type*} [CommSemiring R]
    (A : Matrix l n R) (B : Matrix p m R) (u : n → R) (v : m → R) :
    A * vecMulVec u v * Bᵀ = vecMulVec (A *ᵥ u) (B *ᵥ v) := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, transpose_apply, mulVec, dotProduct,
    Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro r _
  ring

/-- Frobenius inner product of a rank-one matrix `vecMulVec u v` with `X : Matrix n m ℝ`. -/
theorem frobenius_real_inner_vecMulVec_left [Fintype n] [Fintype m]
    (u : n → ℝ) (v : m → ℝ) (X : Matrix n m ℝ) :
    ⟪vecMulVec u v, X⟫_ℝ = u ⬝ᵥ X *ᵥ v := by
  rw [frobenius_real_inner_eq_sum_mul]
  simp only [vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

/-- Frobenius inner product of two rank-one matrices `vecMulVec u₁ v₁` and `vecMulVec u₂ v₂`. -/
theorem frobenius_real_inner_vecMulVec [Fintype n] [Fintype m]
    (u₁ u₂ : n → ℝ) (v₁ v₂ : m → ℝ) :
    ⟪vecMulVec u₁ v₁, vecMulVec u₂ v₂⟫_ℝ = (u₁ ⬝ᵥ u₂) * (v₁ ⬝ᵥ v₂) := by
  simp only [frobenius_real_inner_eq_sum_mul, vecMulVec_apply, dotProduct,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro i _
  ring

/-- Action of `twoParamM₀` on a rank-one matrix `vecMulVec u v`. -/
theorem twoParamM₀_vecMulVec [Fintype n] [Fintype m]
    (B₁ C₁ : Matrix n n ℝ) (B₂ C₂ : Matrix m m ℝ) (u : n → ℝ) (v : m → ℝ) :
    twoParamM₀ B₁ C₁ B₂ C₂ (vecMulVec u v) =
      vecMulVec (B₁ *ᵥ u) (C₂ *ᵥ v) - vecMulVec (C₁ *ᵥ u) (B₂ *ᵥ v) := by
  rw [twoParamM₀_apply, mul_vecMulVec_mul_transpose, mul_vecMulVec_mul_transpose]

/-- Action of `twoParamM₁` on a rank-one matrix `vecMulVec u v`. -/
theorem twoParamM₁_vecMulVec [Fintype n] [Fintype m]
    (A₁ C₁ : Matrix n n ℝ) (A₂ C₂ : Matrix m m ℝ) (u : n → ℝ) (v : m → ℝ) :
    twoParamM₁ A₁ C₁ A₂ C₂ (vecMulVec u v) =
      vecMulVec (A₁ *ᵥ u) (C₂ *ᵥ v) - vecMulVec (C₁ *ᵥ u) (A₂ *ᵥ v) := by
  rw [twoParamM₁_apply, mul_vecMulVec_mul_transpose, mul_vecMulVec_mul_transpose]

/-- Action of `twoParamM₂` on a rank-one matrix `vecMulVec u v`. -/
theorem twoParamM₂_vecMulVec [Fintype n] [Fintype m]
    (B₁ A₁ : Matrix n n ℝ) (B₂ A₂ : Matrix m m ℝ) (u : n → ℝ) (v : m → ℝ) :
    twoParamM₂ B₁ A₁ B₂ A₂ (vecMulVec u v) =
      vecMulVec (B₁ *ᵥ u) (A₂ *ᵥ v) - vecMulVec (A₁ *ᵥ u) (B₂ *ᵥ v) := by
  rw [twoParamM₂_apply, mul_vecMulVec_mul_transpose, mul_vecMulVec_mul_transpose]

private lemma vecMulVec_add_left {R : Type*} [Semiring R] (u₁ u₂ : n → R) (v : m → R) :
    vecMulVec (u₁ + u₂) v = vecMulVec u₁ v + vecMulVec u₂ v := by
  ext i j; simp [vecMulVec_apply, add_mul]

private lemma vecMulVec_add_right {R : Type*} [Semiring R] (u : n → R) (v₁ v₂ : m → R) :
    vecMulVec u (v₁ + v₂) = vecMulVec u v₁ + vecMulVec u v₂ := by
  ext i j; simp [vecMulVec_apply, mul_add]

private lemma vecMulVec_smul_left {R : Type*} [CommSemiring R] (c : R) (u : n → R) (v : m → R) :
    vecMulVec (c • u) v = c • vecMulVec u v := by
  ext i j; simp [vecMulVec_apply, mul_assoc]

private lemma vecMulVec_smul_right {R : Type*} [CommSemiring R] (c : R) (u : n → R) (v : m → R) :
    vecMulVec u (c • v) = c • vecMulVec u v := by
  ext i j; simp [vecMulVec_apply, mul_left_comm]

end QuadFormAndSubproblems

section Rayleigh

variable {n m : Type*} [Fintype n] [Fintype m]

private lemma frobenius_real_inner_smul_right (c : ℝ) (X Y : Matrix n m ℝ) :
    ⟪X, c • Y⟫_ℝ = c * ⟪X, Y⟫_ℝ := by
  rw [real_inner_comm, frobenius_inner_smul_left, conj_trivial, real_inner_comm]

/-- Generalized Rayleigh quotient `⟪X, M₁(X)⟫_ℝ / (-⟪X, M₀(X)⟫_ℝ)` on `Matrix n m ℝ`. -/
noncomputable def twoParamRayleigh (A₁ B₁ C₁ : Matrix n n ℝ) (A₂ B₂ C₂ : Matrix m m ℝ)
    (X : Matrix n m ℝ) : ℝ :=
  ⟪X, twoParamM₁ A₁ C₁ A₂ C₂ X⟫_ℝ / (-⟪X, twoParamM₀ B₁ C₁ B₂ C₂ X⟫_ℝ)

/-- Unfolded definition of `twoParamRayleigh`. -/
theorem twoParamRayleigh_def (A₁ B₁ C₁ : Matrix n n ℝ) (A₂ B₂ C₂ : Matrix m m ℝ) :
    twoParamRayleigh A₁ B₁ C₁ A₂ B₂ C₂ =
      fun X ↦ ⟪X, twoParamM₁ A₁ C₁ A₂ C₂ X⟫_ℝ / (-⟪X, twoParamM₀ B₁ C₁ B₂ C₂ X⟫_ℝ) := by rfl

/-- Evaluation of `twoParamRayleigh` at `X`. -/
@[simp, grind =]
theorem twoParamRayleigh_apply (A₁ B₁ C₁ : Matrix n n ℝ) (A₂ B₂ C₂ : Matrix m m ℝ)
    (X : Matrix n m ℝ) :
    twoParamRayleigh A₁ B₁ C₁ A₂ B₂ C₂ X =
      ⟪X, twoParamM₁ A₁ C₁ A₂ C₂ X⟫_ℝ / (-⟪X, twoParamM₀ B₁ C₁ B₂ C₂ X⟫_ℝ) := by rfl

/-- Scale invariance of `twoParamRayleigh` under nonzero scalar multiplication. -/
theorem twoParamRayleigh_smul (A₁ B₁ C₁ : Matrix n n ℝ) (A₂ B₂ C₂ : Matrix m m ℝ)
    {c : ℝ} (hc : c ≠ 0) (X : Matrix n m ℝ) :
    twoParamRayleigh A₁ B₁ C₁ A₂ B₂ C₂ (c • X) = twoParamRayleigh A₁ B₁ C₁ A₂ B₂ C₂ X := by
  have hc2 : c * c ≠ 0 := mul_ne_zero hc hc
  rw [twoParamRayleigh_apply, twoParamRayleigh_apply, twoParamM₁_smul, twoParamM₀_smul,
    frobenius_inner_smul_left, frobenius_inner_smul_left, conj_trivial,
    frobenius_real_inner_smul_right, frobenius_real_inner_smul_right]
  rw [show c * (c * ⟪X, twoParamM₁ A₁ C₁ A₂ C₂ X⟫_ℝ) =
      (c * c) * ⟪X, twoParamM₁ A₁ C₁ A₂ C₂ X⟫_ℝ by ring]
  rw [show -(c * (c * ⟪X, twoParamM₀ B₁ C₁ B₂ C₂ X⟫_ℝ)) =
      (c * c) * (-⟪X, twoParamM₀ B₁ C₁ B₂ C₂ X⟫_ℝ) by ring]
  exact mul_div_mul_left _ _ hc2

/-- Sign invariance of `twoParamRayleigh`. -/
theorem twoParamRayleigh_neg (A₁ B₁ C₁ : Matrix n n ℝ) (A₂ B₂ C₂ : Matrix m m ℝ)
    (X : Matrix n m ℝ) :
    twoParamRayleigh A₁ B₁ C₁ A₂ B₂ C₂ (-X) = twoParamRayleigh A₁ B₁ C₁ A₂ B₂ C₂ X := by
  simpa using twoParamRayleigh_smul A₁ B₁ C₁ A₂ B₂ C₂ (c := -1) (by norm_num) X

/-- Fixing `v`, `twoParamRayleigh` on `vecMulVec u v` equals the generalized Rayleigh quotient of
`(subprobLeftMat A₁ C₁ A₂ C₂ v, subprobLeftMetric B₁ C₁ B₂ C₂ v)` at `u`. -/
theorem twoParamRayleigh_vecMulVec_left (A₁ B₁ C₁ : Matrix n n ℝ) (A₂ B₂ C₂ : Matrix m m ℝ)
    (u : n → ℝ) (v : m → ℝ) :
    twoParamRayleigh A₁ B₁ C₁ A₂ B₂ C₂ (vecMulVec u v) =
      quadForm (subprobLeftMat A₁ C₁ A₂ C₂ v) u /
        quadForm (subprobLeftMetric B₁ C₁ B₂ C₂ v) u := by
  rw [twoParamRayleigh_apply, twoParamM₁_vecMulVec, twoParamM₀_vecMulVec,
    inner_sub_right, inner_sub_right,
    frobenius_real_inner_vecMulVec, frobenius_real_inner_vecMulVec,
    frobenius_real_inner_vecMulVec, frobenius_real_inner_vecMulVec]
  simp only [subprobLeftMat_apply, subprobLeftMetric_apply, quadForm_apply,
    sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  congr 1 <;> ring

/-- Fixing `u`, `twoParamRayleigh` on `vecMulVec u v` equals the generalized Rayleigh quotient of
`(subprobRightMat A₁ C₁ A₂ C₂ u, subprobRightMetric B₁ C₁ B₂ C₂ u)` at `v`. -/
theorem twoParamRayleigh_vecMulVec_right (A₁ B₁ C₁ : Matrix n n ℝ) (A₂ B₂ C₂ : Matrix m m ℝ)
    (u : n → ℝ) (v : m → ℝ) :
    twoParamRayleigh A₁ B₁ C₁ A₂ B₂ C₂ (vecMulVec u v) =
      quadForm (subprobRightMat A₁ C₁ A₂ C₂ u) v /
        quadForm (subprobRightMetric B₁ C₁ B₂ C₂ u) v := by
  rw [twoParamRayleigh_apply, twoParamM₁_vecMulVec, twoParamM₀_vecMulVec,
    inner_sub_right, inner_sub_right,
    frobenius_real_inner_vecMulVec, frobenius_real_inner_vecMulVec,
    frobenius_real_inner_vecMulVec, frobenius_real_inner_vecMulVec]
  simp only [subprobRightMat_apply, subprobRightMetric_apply, quadForm_apply,
    sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  congr 1
  ring

/-- A real two-parameter eigenpair `(lam, mu, u, v)` yields a rank-one joint solution
`vecMulVec u v` to both tensor generalized eigenvalue equations
`M₁(X) + lam M₀(X) = 0` and `M₂(X) + mu M₀(X) = 0`. -/
theorem isTwoParamEigenpair_implies_twoParamM₁_twoParamM₂
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    {lam mu : ℝ} {u : n → ℝ} {v : m → ℝ}
    (h : IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam mu u v) :
    twoParamM₁ A₁ C₁ A₂ C₂ (vecMulVec u v) +
        lam • twoParamM₀ B₁ C₁ B₂ C₂ (vecMulVec u v) = 0 ∧
      twoParamM₂ B₁ A₁ B₂ A₂ (vecMulVec u v) +
        mu • twoParamM₀ B₁ C₁ B₂ C₂ (vecMulVec u v) = 0 := by
  rw [isTwoParamEigenpair_real_iff] at h
  rcases h with ⟨-, -, h1, h2⟩
  have h1' : A₁ *ᵥ u + lam • (B₁ *ᵥ u) = -(mu • (C₁ *ᵥ u)) := by
    rw [add_mulVec, add_mulVec, smul_mulVec, smul_mulVec] at h1
    exact eq_neg_of_add_eq_zero_left h1
  have h2' : A₂ *ᵥ v + lam • (B₂ *ᵥ v) = -(mu • (C₂ *ᵥ v)) := by
    rw [add_mulVec, add_mulVec, smul_mulVec, smul_mulVec] at h2
    exact eq_neg_of_add_eq_zero_left h2
  have h1'' : A₁ *ᵥ u + mu • (C₁ *ᵥ u) = -(lam • (B₁ *ᵥ u)) := by
    rw [add_mulVec, add_mulVec, smul_mulVec, smul_mulVec] at h1
    exact eq_neg_iff_add_eq_zero.mpr (by linear_combination h1)
  have h2'' : A₂ *ᵥ v + mu • (C₂ *ᵥ v) = -(lam • (B₂ *ᵥ v)) := by
    rw [add_mulVec, add_mulVec, smul_mulVec, smul_mulVec] at h2
    exact eq_neg_iff_add_eq_zero.mpr (by linear_combination h2)
  refine ⟨?_, ?_⟩
  · rw [twoParamM₁_vecMulVec, twoParamM₀_vecMulVec, smul_sub, ← vecMulVec_smul_left,
      ← vecMulVec_smul_right,
      show (vecMulVec (A₁ *ᵥ u) (C₂ *ᵥ v) - vecMulVec (C₁ *ᵥ u) (A₂ *ᵥ v)) +
          (vecMulVec (lam • (B₁ *ᵥ u)) (C₂ *ᵥ v) - vecMulVec (C₁ *ᵥ u) (lam • (B₂ *ᵥ v))) =
        (vecMulVec (A₁ *ᵥ u) (C₂ *ᵥ v) + vecMulVec (lam • (B₁ *ᵥ u)) (C₂ *ᵥ v)) -
          (vecMulVec (C₁ *ᵥ u) (A₂ *ᵥ v) + vecMulVec (C₁ *ᵥ u) (lam • (B₂ *ᵥ v))) by abel,
      ← vecMulVec_add_left, ← vecMulVec_add_right, h1', h2']
    ext i j; simp [vecMulVec_apply]
  · rw [twoParamM₂_vecMulVec, twoParamM₀_vecMulVec, smul_sub, ← vecMulVec_smul_right,
      ← vecMulVec_smul_left,
      show (vecMulVec (B₁ *ᵥ u) (A₂ *ᵥ v) - vecMulVec (A₁ *ᵥ u) (B₂ *ᵥ v)) +
          (vecMulVec (B₁ *ᵥ u) (mu • (C₂ *ᵥ v)) - vecMulVec (mu • (C₁ *ᵥ u)) (B₂ *ᵥ v)) =
        (vecMulVec (B₁ *ᵥ u) (A₂ *ᵥ v) + vecMulVec (B₁ *ᵥ u) (mu • (C₂ *ᵥ v))) -
          (vecMulVec (A₁ *ᵥ u) (B₂ *ᵥ v) + vecMulVec (mu • (C₁ *ᵥ u)) (B₂ *ᵥ v)) by abel,
      ← vecMulVec_add_right, ← vecMulVec_add_left, h2'', h1'']
    ext i j; simp [vecMulVec_apply]

/-- For a real two-parameter eigenpair `(lam, mu, u, v)` under `(C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂).PosDef`,
`lam` equals the tensor Rayleigh quotient `twoParamRayleigh A₁ B₁ C₁ A₂ B₂ C₂ (vecMulVec u v)`. -/
theorem isTwoParamEigenpair_eq_twoParamRayleigh
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    {lam mu : ℝ} {u : n → ℝ} {v : m → ℝ}
    (hK : (C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂).PosDef)
    (h : IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam mu u v) :
    lam = twoParamRayleigh A₁ B₁ C₁ A₂ B₂ C₂ (vecMulVec u v) := by
  let X := vecMulVec u v
  have hX : X ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h.ne_zero_left
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h.ne_zero_right
    exact fun hx ↦ mul_ne_zero hi hj (by simpa [X, vecMulVec_apply] using congr_fun₂ hx i j)
  have hden : -⟪X, twoParamM₀ B₁ C₁ B₂ C₂ X⟫_ℝ ≠ 0 :=
    (neg_frobenius_inner_twoParamM₀_pos hK hX).ne'
  have heq := congrArg (inner ℝ X) (isTwoParamEigenpair_implies_twoParamM₁_twoParamM₂ h).1
  rw [inner_add_right, frobenius_real_inner_smul_right, inner_zero_right] at heq
  rw [twoParamRayleigh_apply]
  have hnum : ⟪X, twoParamM₁ A₁ C₁ A₂ C₂ X⟫_ℝ = lam * (-⟪X, twoParamM₀ B₁ C₁ B₂ C₂ X⟫_ℝ) := by
    linarith
  rw [hnum, mul_div_cancel_right₀ _ hden]

end Rayleigh

end Papers.arxiv_2008_03385
