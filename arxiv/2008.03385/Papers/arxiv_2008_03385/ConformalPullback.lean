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

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Planar Conformal Metrics, Divergence Form, Laplacian Pullback, and Separation of Variables

This module develops the planar conformal differential calculus on `EuclideanSpace ℝ (Fin 2)`
underlying Section 3 (`main.tex:606-633`) of *Solving two-parameter eigenvalue problems using an
alternating method* (`arXiv:2008.03385v2`):

1. **Conformal metric, divergence form, and Laplacian pullback**:
   Defines `jacobianFinTwo`, `pullbackMetricFinTwo`, and `euclideanDivFinTwo`, proves the
   `2 × 2` conformal matrix algebra (`Jᵀ * J = c • 1` implies `J * Jᵀ = c • 1`,
   `√(det g) • g⁻¹ = 1`, and the Cauchy–Riemann / anti-Cauchy–Riemann dichotomy), establishes the
   divergence identity `(√det g)⁻¹ div(√det g · g⁻¹ ∇f) = (α p)⁻¹ Δf`, deduces automatic
   harmonicity `Δ φ p = 0` and the conformal Laplacian pullback `Δ (u ∘ φ) p = α p • Δ u (φ p)`,
   and derives the Helmholtz equivalence `Δ u (φ p) + lam * u (φ p) = 0 ↔
   Δ (u ∘ φ) p + lam * (g₁ (p 0) + g₂ (p 1)) * u (φ p) = 0`.
2. **Separation of variables and Dirichlet boundary vanishing**:
   Proves the separated product Laplacian formula
   `Δ (v ⊗ w) p = v'' (p 0) w (p 1) + v (p 0) w'' (p 1)`
   and the two-parameter separated Helmholtz identity (Eqs. (11)–(12)), together with boundary
   vanishing on `frontier (openRectFinTwo a b c d)` and boundary transport to `frontier Ω` under
   both ambient homeomorphisms and compact-closure continuous parameterizations.

## Main declarations

* `jacobianFinTwo`, `pullbackMetricFinTwo`, `euclideanDivFinTwo`: planar Jacobian, pullback
  Gram metric, and coordinate divergence on `EuclideanSpace ℝ (Fin 2)`.
* `jacobianFinTwo_apply_eq_fderiv_proj`, `toEuclideanLin_jacobianFinTwo`,
  `continuousAt_jacobianFinTwo`, `isSymm_pullbackMetricFinTwo`,
  `pullbackMetricFinTwo_apply_eq_inner`, `continuousAt_pullbackMetricFinTwo`: Jacobian and metric
  calculus API.
* `conformal_det_sq_eq`, `conformal_mul_transpose_eq_smul_one`, `conformal_metric_inv_eq`,
  `conformal_metric_sqrt_det_smul_inv_eq`, `conformal_cauchyRiemann_or_antiCauchyRiemann`: `2 × 2`
  conformal matrix algebra and Cauchy–Riemann / anti-Cauchy–Riemann dichotomy.
* `euclideanDivFinTwo_gradient_eq_laplacian`, `conformal_div_inv_metric_gradient_eq_laplacian`,
  `laplacian_eq_zero_of_conformal`, `laplacian_comp_of_conformal`,
  `laplacian_comp_of_conformal_real`, `conformal_laplacian_divergence_eq`,
  `helmholtz_pullback_iff`: conformal divergence identity, Laplacian pullback, and Helmholtz
  pullback.
* `laplacian_prod_mul`, `separated_helmholtz_eq_zero`, `separated_helmholtz_pullback_eq_zero`:
  separation of variables (Eqs. (11)–(12)) and physical-domain Helmholtz pullback.
* `openRectFinTwo`, `isOpen_openRectFinTwo`, `isCompact_closure_openRectFinTwo`,
  `mem_frontier_openRectFinTwo`, `prod_mul_eq_zero_on_frontier_openRectFinTwo`,
  `eq_zero_on_frontier_image_of_homeomorph`, `eq_zero_on_frontier_image_of_continuousOn`:
  open rectangle topology and Dirichlet boundary vanishing transfer.

## Source correspondence

Corresponds to `arXiv:2008.03385v2` (`main.tex`):
* `main.tex:606-622`: `jacobianFinTwo`, `pullbackMetricFinTwo`,
  `conformal_mul_transpose_eq_smul_one`, `conformal_metric_sqrt_det_smul_inv_eq`,
  `conformal_div_inv_metric_gradient_eq_laplacian`, `laplacian_comp_of_conformal`,
  `conformal_laplacian_divergence_eq`, `helmholtz_pullback_iff`.
* `main.tex:623-633` (Eqs. (11)–(12)): `laplacian_prod_mul`, `separated_helmholtz_eq_zero`,
  `separated_helmholtz_pullback_eq_zero`, `prod_mul_eq_zero_on_frontier_openRectFinTwo`,
  `eq_zero_on_frontier_image_of_homeomorph`, `eq_zero_on_frontier_image_of_continuousOn`.

## Formalization notes

See `Papers.arxiv_2008_03385.SeparatedPDE` for the disproof and sharp repair of `main.tex:612`.
-/

@[expose] public section

namespace Papers.arxiv_2008_03385

noncomputable section

open Filter InnerProductSpace Matrix Metric Set Topology
open scoped ContDiff Gradient

/-! ### 1. Conformal Metric, Divergence Form, and Laplacian Pullback -/

section ConformalMetricAndLaplacian

/-- Jacobian matrix of a planar map `φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)` at
`p` in the standard orthonormal basis `(e₀, e₁)`, with `(i, j)`-entry `∂φᵢ / ∂xⱼ (p)`. -/
def jacobianFinTwo (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ φ p (EuclideanSpace.single j 1) i

/-- Definitional expansion of `jacobianFinTwo`. -/
theorem jacobianFinTwo_def (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) :
    jacobianFinTwo φ p = Matrix.of fun i j ↦ fderiv ℝ φ p (EuclideanSpace.single j 1) i :=
  rfl

/-- Entry formula for `jacobianFinTwo φ p`. -/
@[simp, grind =]
theorem jacobianFinTwo_apply (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    jacobianFinTwo φ p i j = fderiv ℝ φ p (EuclideanSpace.single j 1) i :=
  rfl

/-- When `φ` is differentiable at `p`, `(jacobianFinTwo φ p) i j` equals the partial derivative of
the `i`-th coordinate function `q ↦ φ q i` along `eⱼ`. -/
theorem jacobianFinTwo_apply_eq_fderiv_proj
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (hφ : DifferentiableAt ℝ φ p) (i j : Fin 2) :
    jacobianFinTwo φ p i j = fderiv ℝ (fun q ↦ φ q i) p (EuclideanSpace.single j 1) := by
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp p hφ.hasFDerivAt
  have heq : fderiv ℝ (fun q ↦ φ q i) p =
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ φ p) := hproj.fderiv
  rw [jacobianFinTwo_apply, heq, ContinuousLinearMap.comp_apply]
  rfl

/-- Action of `jacobianFinTwo φ p` on a Euclidean vector `v` recovers `fderiv ℝ φ p v`. -/
theorem toEuclideanLin_jacobianFinTwo
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (p v : EuclideanSpace ℝ (Fin 2)) :
    (jacobianFinTwo φ p).toEuclideanLin v = fderiv ℝ φ p v := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hv : v = ∑ j : Fin 2, v j • EuclideanSpace.single j (1 : ℝ) := by
    simpa [b, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (b.sum_repr v).symm
  ext i
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, map_smul, PiLp.smul_apply, smul_eq_mul,
    mul_comm]

/-- Continuity of `jacobianFinTwo φ` at `p` for `C²` maps. -/
theorem continuousAt_jacobianFinTwo
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (hφ : ContDiffAt ℝ 2 φ p) (i j : Fin 2) :
    ContinuousAt (fun q ↦ jacobianFinTwo φ q i j) p := by
  have hfc : ContinuousAt (fderiv ℝ φ) p :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).continuousAt
  let ev : (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single j 1))
  exact ev.continuous.continuousAt.comp hfc

/-- Pullback metric (first fundamental form Gram matrix) `(Dφ p)ᵀ * Dφ p` of a planar map `φ`. -/
def pullbackMetricFinTwo (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  (jacobianFinTwo φ p)ᵀ * jacobianFinTwo φ p

/-- Definitional expansion of `pullbackMetricFinTwo`. -/
theorem pullbackMetricFinTwo_def (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) :
    pullbackMetricFinTwo φ p = (jacobianFinTwo φ p)ᵀ * jacobianFinTwo φ p :=
  rfl

/-- Entry formula for `pullbackMetricFinTwo φ p`. -/
@[simp, grind =]
theorem pullbackMetricFinTwo_apply (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    pullbackMetricFinTwo φ p i j =
      ∑ k : Fin 2, jacobianFinTwo φ p k i * jacobianFinTwo φ p k j := by
  simp [pullbackMetricFinTwo_def, Matrix.mul_apply]

/-- Symmetry of the pullback metric matrix `pullbackMetricFinTwo φ p`. -/
theorem isSymm_pullbackMetricFinTwo (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) : (pullbackMetricFinTwo φ p).IsSymm := by
  rw [pullbackMetricFinTwo_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Inner-product expression for entries of `pullbackMetricFinTwo φ p`:
`pullbackMetricFinTwo φ p i j = ⟪Dφ(p) eᵢ, Dφ(p) eⱼ⟫_ℝ`. -/
theorem pullbackMetricFinTwo_apply_eq_inner
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    pullbackMetricFinTwo φ p i j =
      ⟪fderiv ℝ φ p (EuclideanSpace.single i 1),
        fderiv ℝ φ p (EuclideanSpace.single j 1)⟫_ℝ := by
  simp only [pullbackMetricFinTwo_apply, jacobianFinTwo_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  ring

/-- Continuity of `pullbackMetricFinTwo φ` at `p` for `C²` maps. -/
theorem continuousAt_pullbackMetricFinTwo
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (hφ : ContDiffAt ℝ 2 φ p) (i j : Fin 2) :
    ContinuousAt (fun q ↦ pullbackMetricFinTwo φ q i j) p := by
  simp_rw [pullbackMetricFinTwo_apply, Fin.sum_univ_two]
  exact ((continuousAt_jacobianFinTwo hφ 0 i).mul (continuousAt_jacobianFinTwo hφ 0 j)).add
    ((continuousAt_jacobianFinTwo hφ 1 i).mul (continuousAt_jacobianFinTwo hφ 1 j))

/-- If a `2 × 2` real matrix `J` satisfies `Jᵀ * J = c • 1`, then `(det J) ^ 2 = c ^ 2`. -/
theorem conformal_det_sq_eq {J : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ}
    (hJ : Jᵀ * J = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) : J.det ^ 2 = c ^ 2 := by
  have h := congrArg Matrix.det hJ
  rw [Matrix.det_mul, Matrix.det_transpose, ← sq, Matrix.det_smul, Fintype.card_fin,
    Matrix.det_one, mul_one] at h
  exact h

/-- If a `2 × 2` real matrix `J` satisfies `Jᵀ * J = c • 1` with `c ≠ 0`, then `J * Jᵀ = c • 1`. -/
theorem conformal_mul_transpose_eq_smul_one {J : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ}
    (hJ : Jᵀ * J = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (hc : c ≠ 0) :
    J * Jᵀ = c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hdet_sq : J.det ^ 2 = c ^ 2 := conformal_det_sq_eq hJ
  have hdet_ne : J.det ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hdet_sq
    exact hc (sq_eq_zero_iff.mp hdet_sq.symm)
  have hunit : IsUnit J.det := isUnit_iff_ne_zero.mpr hdet_ne
  calc
    J * Jᵀ = J * Jᵀ * (J * J⁻¹) := by rw [Matrix.mul_nonsing_inv J hunit, Matrix.mul_one]
    _ = J * (Jᵀ * J) * J⁻¹ := by simp only [Matrix.mul_assoc]
    _ = J * (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * J⁻¹ := by rw [hJ]
    _ = c • (J * J⁻¹) := by simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    _ = c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rw [Matrix.mul_nonsing_inv J hunit]

private lemma conformal_metric_det_eq {g : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ}
    (hg : g = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) : g.det = c ^ 2 := by
  rw [hg, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]

private lemma conformal_metric_sqrt_det_eq {g : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ}
    (hg : g = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (hc : 0 ≤ c) : Real.sqrt g.det = c := by
  rw [conformal_metric_det_eq hg, Real.sqrt_sq hc]

/-- Matrix inverse of `g = c • 1` equals `c⁻¹ • 1` whenever `c ≠ 0`. -/
theorem conformal_metric_inv_eq {g : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ}
    (hg : g = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (hc : c ≠ 0) :
    g⁻¹ = c⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [hg]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- For `g = c • 1` with `0 < c`, `√(det g) • g⁻¹ = 1`, showing the conformal divergence operator
collapses to the unweighted Laplacian divided by `c`. -/
theorem conformal_metric_sqrt_det_smul_inv_eq {g : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ}
    (hg : g = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (hc : 0 < c) :
    Real.sqrt g.det • g⁻¹ = 1 := by
  rw [conformal_metric_sqrt_det_eq hg hc.le, conformal_metric_inv_eq hg hc.ne', smul_smul,
    mul_inv_cancel₀ hc.ne', one_smul]

/-- Any `2 × 2` conformal matrix `J` satisfying `Jᵀ * J = c • 1` (`c ≠ 0`) satisfies either the
Cauchy–Riemann equations (`det J = c`) or the anti-Cauchy–Riemann equations (`det J = -c`). -/
theorem conformal_cauchyRiemann_or_antiCauchyRiemann {J : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ}
    (hJ : Jᵀ * J = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (hc : c ≠ 0) :
    (J.det = c ∧ J 0 0 = J 1 1 ∧ J 0 1 = -J 1 0) ∨
      (J.det = -c ∧ J 0 0 = -J 1 1 ∧ J 0 1 = J 1 0) := by
  have hJT := conformal_mul_transpose_eq_smul_one hJ hc
  have h00 : J 0 0 ^ 2 + J 0 1 ^ 2 = c := by
    have := congrFun (congrFun hJT 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using this
  have h11 : J 1 0 ^ 2 + J 1 1 ^ 2 = c := by
    have := congrFun (congrFun hJT 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using this
  have hdet_eq : J.det = J 0 0 * J 1 1 - J 0 1 * J 1 0 := Matrix.det_fin_two J
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (conformal_det_sq_eq hJ) with hpos | hneg
  · left
    have hsq : (J 0 0 - J 1 1) ^ 2 + (J 0 1 + J 1 0) ^ 2 = 0 := by linarith
    have ha : J 0 0 - J 1 1 = 0 := by nlinarith [sq_nonneg (J 0 1 + J 1 0)]
    have hb : J 0 1 + J 1 0 = 0 := by nlinarith [sq_nonneg (J 0 0 - J 1 1)]
    exact ⟨hpos, sub_eq_zero.mp ha, eq_neg_of_add_eq_zero_left hb⟩
  · right
    have hsq : (J 0 0 + J 1 1) ^ 2 + (J 0 1 - J 1 0) ^ 2 = 0 := by linarith
    have ha : J 0 0 + J 1 1 = 0 := by nlinarith [sq_nonneg (J 0 1 - J 1 0)]
    have hb : J 0 1 - J 1 0 = 0 := by nlinarith [sq_nonneg (J 0 0 + J 1 1)]
    exact ⟨hneg, eq_neg_of_add_eq_zero_left ha, sub_eq_zero.mp hb⟩

/-- Coordinate divergence `∑ i, ∂_i (v_i) p` of a planar vector field
`v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)`. -/
def euclideanDivFinTwo (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin 2, fderiv ℝ (fun q ↦ v q i) p (EuclideanSpace.single i 1)

/-- Definitional expansion of `euclideanDivFinTwo`. -/
theorem euclideanDivFinTwo_def (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) :
    euclideanDivFinTwo v p =
      ∑ i : Fin 2, fderiv ℝ (fun q ↦ v q i) p (EuclideanSpace.single i 1) :=
  rfl

/-- Evaluation of `euclideanDivFinTwo` at `v, p`. -/
@[simp, grind =]
theorem euclideanDivFinTwo_apply (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) :
    euclideanDivFinTwo v p =
      ∑ i : Fin 2, fderiv ℝ (fun q ↦ v q i) p (EuclideanSpace.single i 1) :=
  rfl

/-- The coordinate divergence of the gradient of a `C²` scalar function equals its Laplacian. -/
theorem euclideanDivFinTwo_gradient_eq_laplacian {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f p) :
    euclideanDivFinTwo (gradient f) p = Laplacian.laplacian f p := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) p :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hdiff,
    euclideanDivFinTwo_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hgrad : ∀ q : EuclideanSpace ℝ (Fin 2),
      gradient f q i = fderiv ℝ f q (EuclideanSpace.single i 1) := fun q ↦ by
    have hinner := inner_gradient_left (f := f) (x := q) (y := EuclideanSpace.single i (1 : ℝ))
    rw [EuclideanSpace.inner_single_right] at hinner
    simpa using hinner
  simp only [EuclideanSpace.basisFun_apply, hgrad]

/-- Divergence form of the conformal inverse-metric operator: if `g q = α q • 1` with `0 < α q`
near `p` and `f` is `C²` at `p`, then `(√det g)⁻¹ div(√det g · g⁻¹ ∇f) = (α p)⁻¹ Δf` at `p`. -/
theorem conformal_div_inv_metric_gradient_eq_laplacian
    {g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {α : EuclideanSpace ℝ (Fin 2) → ℝ} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)}
    (hg : ∀ᶠ q in 𝓝 p, g q = α q • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (hα : ∀ᶠ q in 𝓝 p, 0 < α q) (hf : ContDiffAt ℝ 2 f p) :
    (Real.sqrt (g p).det)⁻¹ *
        euclideanDivFinTwo
          (fun q ↦ (Real.sqrt (g q).det • (g q)⁻¹).toEuclideanLin (gradient f q)) p =
      (α p)⁻¹ * Laplacian.laplacian f p := by
  have hp_g : g p = α p • (1 : Matrix (Fin 2) (Fin 2) ℝ) := hg.self_of_nhds
  have hp_α : 0 < α p := hα.self_of_nhds
  rw [conformal_metric_sqrt_det_eq hp_g hp_α.le]
  congr 1
  rw [← euclideanDivFinTwo_gradient_eq_laplacian hf, euclideanDivFinTwo_apply,
    euclideanDivFinTwo_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hev : (fun q ↦ ((Real.sqrt (g q).det • (g q)⁻¹).toEuclideanLin (gradient f q)) i) =ᶠ[𝓝 p]
      fun q ↦ gradient f q i := by
    filter_upwards [hg, hα] with q hgq hαq
    rw [conformal_metric_sqrt_det_smul_inv_eq hgq hαq, Matrix.toLpLin_one, LinearMap.id_apply]
  rw [hev.fderiv_eq]

private lemma fderiv_comp_single_eq_second
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiffAt ℝ 2 f p) (i j : Fin 2) :
    fderiv ℝ (fun q ↦ fderiv ℝ f q (EuclideanSpace.single j 1)) p (EuclideanSpace.single i 1) =
      fderiv ℝ (fderiv ℝ f) p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  rw [(hf.hasFDerivAt_fderiv_apply (by norm_num) (EuclideanSpace.single j 1)).fderiv,
    ContinuousLinearMap.flip_apply]

/-- A `C²` planar conformal map `φ` with `pullbackMetricFinTwo φ q = α q • 1` near `p` and
`0 < α p` is harmonic at `p`: `Δ φ p = 0`. -/
theorem laplacian_eq_zero_of_conformal
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {α : EuclideanSpace ℝ (Fin 2) → ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hφ : ContDiffAt ℝ 2 φ p)
    (hconf : ∀ᶠ q in 𝓝 p, pullbackMetricFinTwo φ q = α q • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (hαp : 0 < α p) :
    Laplacian.laplacian φ p = 0 := by
  have hcomp : ∀ i : Fin 2, ContDiffAt ℝ 2 (fun q ↦ φ q i) p := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp p hφ
  have hdiff_ev : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ φ q := by
    filter_upwards [hφ.eventually (by simp)] with q hq
    exact hq.differentiableAt (by norm_num)
  have hdet_cont : ContinuousAt (fun q ↦ (jacobianFinTwo φ q).det) p := by
    simp_rw [Matrix.det_fin_two]
    exact ((continuousAt_jacobianFinTwo hφ 0 0).mul (continuousAt_jacobianFinTwo hφ 1 1)).sub
      ((continuousAt_jacobianFinTwo hφ 0 1).mul (continuousAt_jacobianFinTwo hφ 1 0))
  have hα_ev : ∀ᶠ q in 𝓝 p, pullbackMetricFinTwo φ q 0 0 = α q := by
    filter_upwards [hconf] with q hq
    simpa using congrFun (congrFun hq 0) 0
  have hα_pos : ∀ᶠ q in 𝓝 p, 0 < α q :=
    ((continuousAt_pullbackMetricFinTwo hφ 0 0).congr hα_ev).eventually (Ioi_mem_nhds hαp)
  have hcr_cases :
      (∀ᶠ q in 𝓝 p, jacobianFinTwo φ q 0 0 = jacobianFinTwo φ q 1 1 ∧
          jacobianFinTwo φ q 0 1 = -jacobianFinTwo φ q 1 0) ∨
        (∀ᶠ q in 𝓝 p, jacobianFinTwo φ q 0 0 = -jacobianFinTwo φ q 1 1 ∧
          jacobianFinTwo φ q 0 1 = jacobianFinTwo φ q 1 0) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (conformal_det_sq_eq hconf.self_of_nhds) with hpos | hneg
    · left
      have hdet_pos : ∀ᶠ q in 𝓝 p, 0 < (jacobianFinTwo φ q).det :=
        hdet_cont.eventually (Ioi_mem_nhds (by linarith))
      filter_upwards [hconf, hα_pos, hdet_pos] with q hq hαq hdq
      rcases conformal_cauchyRiemann_or_antiCauchyRiemann hq hαq.ne' with
        ⟨_, h00, h01⟩ | ⟨hd_neg, _, _⟩
      · exact ⟨h00, h01⟩
      · linarith
    · right
      have hdet_neg : ∀ᶠ q in 𝓝 p, (jacobianFinTwo φ q).det < 0 :=
        hdet_cont.eventually (Iio_mem_nhds (by linarith))
      filter_upwards [hconf, hα_pos, hdet_neg] with q hq hαq hdq
      rcases conformal_cauchyRiemann_or_antiCauchyRiemann hq hαq.ne' with
        ⟨hd_pos, _, _⟩ | ⟨_, h00, h01⟩
      · linarith
      · exact ⟨h00, h01⟩
  have hlap_eq : ∀ i : Fin 2, Laplacian.laplacian (fun q ↦ φ q i) p =
      fderiv ℝ (fun q ↦ fderiv ℝ (fun r ↦ φ r i) q (EuclideanSpace.single 0 1)) p
          (EuclideanSpace.single 0 1) +
        fderiv ℝ (fun q ↦ fderiv ℝ (fun r ↦ φ r i) q (EuclideanSpace.single 1 1)) p
          (EuclideanSpace.single 1 1) := fun i ↦ by
    have hd := ((hcomp i).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hd,
      Fin.sum_univ_two]
    simp [EuclideanSpace.basisFun_apply]
  have hcomm : ∀ i : Fin 2,
      fderiv ℝ (fun q ↦ fderiv ℝ (fun r ↦ φ r i) q (EuclideanSpace.single 1 1)) p
          (EuclideanSpace.single 0 1) =
        fderiv ℝ (fun q ↦ fderiv ℝ (fun r ↦ φ r i) q (EuclideanSpace.single 0 1)) p
          (EuclideanSpace.single 1 1) := fun i ↦ by
    rw [fderiv_comp_single_eq_second (hcomp i) 0 1,
      fderiv_comp_single_eq_second (hcomp i) 1 0,
      ((hcomp i).isSymmSndFDerivAt (by simp)).eq]
  have hev00 : ∀ a b c d : Fin 2,
      (∀ᶠ q in 𝓝 p, jacobianFinTwo φ q a b = jacobianFinTwo φ q c d) →
      fderiv ℝ (fun q ↦ fderiv ℝ (fun r ↦ φ r a) q (EuclideanSpace.single b 1)) p =
        fderiv ℝ (fun q ↦ fderiv ℝ (fun r ↦ φ r c) q (EuclideanSpace.single d 1)) p :=
    fun a b c d h ↦ Filter.EventuallyEq.fderiv_eq <| by
      filter_upwards [h, hdiff_ev] with q hq hqd
      simpa only [jacobianFinTwo_apply_eq_fderiv_proj hqd] using hq
  have hev00_neg : ∀ a b c d : Fin 2,
      (∀ᶠ q in 𝓝 p, jacobianFinTwo φ q a b = -jacobianFinTwo φ q c d) →
      fderiv ℝ (fun q ↦ fderiv ℝ (fun r ↦ φ r a) q (EuclideanSpace.single b 1)) p =
        -fderiv ℝ (fun q ↦ fderiv ℝ (fun r ↦ φ r c) q (EuclideanSpace.single d 1)) p :=
    fun a b c d h ↦ by
      have heq : (fun q ↦ fderiv ℝ (fun r ↦ φ r a) q (EuclideanSpace.single b 1)) =ᶠ[𝓝 p]
          -(fun q ↦ fderiv ℝ (fun r ↦ φ r c) q (EuclideanSpace.single d 1)) := by
        filter_upwards [h, hdiff_ev] with q hq hqd
        simpa only [Pi.neg_apply, jacobianFinTwo_apply_eq_fderiv_proj hqd] using hq
      rw [heq.fderiv_eq, fderiv_neg]
  have hlap_comp : ∀ i : Fin 2, Laplacian.laplacian (fun q ↦ φ q i) p = 0 := by
    rcases hcr_cases with hcr | hacr
    · have h1 := hev00 0 0 1 1 (hcr.mono fun _ h ↦ h.1)
      have h2 := hev00_neg 0 1 1 0 (hcr.mono fun _ h ↦ h.2)
      have h3 := hev00 1 1 0 0 (hcr.mono fun _ h ↦ h.1.symm)
      have h4 := hev00_neg 1 0 0 1 (hcr.mono fun _ h ↦ by linarith [h.2])
      intro i
      fin_cases i <;> dsimp
      · rw [hlap_eq 0, h1, h2, neg_apply, hcomm 1]; ring
      · rw [hlap_eq 1, h4, h3, neg_apply, hcomm 0]; ring
    · have h1 := hev00_neg 0 0 1 1 (hacr.mono fun _ h ↦ h.1)
      have h2 := hev00 0 1 1 0 (hacr.mono fun _ h ↦ h.2)
      have h3 := hev00_neg 1 1 0 0 (hacr.mono fun _ h ↦ by linarith [h.1])
      have h4 := hev00 1 0 0 1 (hacr.mono fun _ h ↦ h.2.symm)
      intro i
      fin_cases i <;> dsimp
      · rw [hlap_eq 0, h1, h2, neg_apply, hcomm 1]; ring
      · rw [hlap_eq 1, h4, h3, neg_apply, hcomm 0]; ring
  ext i
  have hproj : (Laplacian.laplacian φ p) i = Laplacian.laplacian (fun q ↦ φ q i) p :=
    (hφ.laplacian_CLM_comp_left (l := EuclideanSpace.proj (𝕜 := ℝ) i)).symm
  rw [hproj, hlap_comp i, PiLp.zero_apply]

/-- **Conformal Laplacian pullback** for vector-valued `C²` maps on `EuclideanSpace ℝ (Fin 2)`:
if `φ` is `C²` at `p`, `u` is `C²` at `φ p`, `pullbackMetricFinTwo φ q = α q • 1` near `p`, and
`0 < α p`, then `Δ (u ∘ φ) p = α p • Δ u (φ p)`. -/
theorem laplacian_comp_of_conformal {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {u : EuclideanSpace ℝ (Fin 2) → F} {α : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)}
    (hφ : ContDiffAt ℝ 2 φ p) (hu : ContDiffAt ℝ 2 u (φ p))
    (hconf : ∀ᶠ q in 𝓝 p, pullbackMetricFinTwo φ q = α q • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (hαp : 0 < α p) :
    Laplacian.laplacian (u ∘ φ) p = α p • Laplacian.laplacian u (φ p) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let J := jacobianFinTwo φ p
  have hJ_JT : J * Jᵀ = α p • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    conformal_mul_transpose_eq_smul_one hconf.self_of_nhds hαp.ne'
  have hlap_comp :
      Laplacian.laplacian (u ∘ φ) p =
        ∑ k : Fin 2, fderiv ℝ (fderiv ℝ (u ∘ φ)) p (b k) (b k) := by
    rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (u ∘ φ) b) p]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iteratedFDeriv_two_apply]
    rfl
  have hlap_u :
      Laplacian.laplacian u (φ p) =
        ∑ i : Fin 2, fderiv ℝ (fderiv ℝ u) (φ p) (b i) (b i) := by
    rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u b) (φ p)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [iteratedFDeriv_two_apply]
    rfl
  have hlap_φ :
      (∑ k : Fin 2, fderiv ℝ (fderiv ℝ φ) p (b k) (b k)) = 0 := by
    have h0 := laplacian_eq_zero_of_conformal hφ hconf hαp
    rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ b) p] at h0
    simpa [iteratedFDeriv_two_apply] using h0
  have hchain : ∀ k : Fin 2,
      fderiv ℝ (fderiv ℝ (u ∘ φ)) p (b k) (b k) =
        fderiv ℝ (fderiv ℝ u) (φ p) (fderiv ℝ φ p (b k)) (fderiv ℝ φ p (b k)) +
          fderiv ℝ u (φ p) (fderiv ℝ (fderiv ℝ φ) p (b k) (b k)) :=
    fun k ↦ TauCeti.fderiv_fderiv_comp_apply hu hφ (b k) (b k)
  rw [hlap_comp]
  simp_rw [hchain, Finset.sum_add_distrib, ← map_sum, hlap_φ, map_zero, add_zero]
  have hcol : ∀ k : Fin 2, fderiv ℝ φ p (b k) = ∑ i : Fin 2, J i k • b i := fun k ↦ by
    ext i
    simp only [b, J, Fin.sum_univ_two, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, EuclideanSpace.basisFun_apply, jacobianFinTwo_apply]
    fin_cases i <;> simp
  have hquad : ∀ k : Fin 2,
      fderiv ℝ (fderiv ℝ u) (φ p) (fderiv ℝ φ p (b k)) (fderiv ℝ φ p (b k)) =
        ∑ i : Fin 2, ∑ j : Fin 2,
          (J i k * J j k) • fderiv ℝ (fderiv ℝ u) (φ p) (b i) (b j) := fun k ↦ by
    let H := fderiv ℝ (fderiv ℝ u) (φ p)
    rw [hcol k]
    calc
      H (∑ i : Fin 2, J i k • b i) (∑ j : Fin 2, J j k • b j)
        = ∑ j : Fin 2, J j k • H (∑ i : Fin 2, J i k • b i) (b j) := by
          simp only [H, map_sum, map_smul]
      _ = ∑ j : Fin 2, ∑ i : Fin 2, (J i k * J j k) • H (b i) (b j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [H, map_sum, map_smul, sum_apply, smul_apply, Finset.smul_sum, smul_smul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_comm (J j k) (J i k)]
      _ = ∑ i : Fin 2, ∑ j : Fin 2, (J i k * J j k) • H (b i) (b j) := Finset.sum_comm
  simp_rw [hquad]
  rw [Finset.sum_comm]
  have hswap :
      (∑ i : Fin 2, ∑ k : Fin 2, ∑ j : Fin 2,
          (J i k * J j k) • fderiv ℝ (fderiv ℝ u) (φ p) (b i) (b j)) =
        ∑ i : Fin 2, ∑ j : Fin 2,
          (J * Jᵀ) i j • fderiv ℝ (fderiv ℝ u) (φ p) (b i) (b j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_smul, Matrix.mul_apply]
    simp [Matrix.transpose_apply]
  rw [hswap, hJ_JT, hlap_u, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Scalar specialization of `laplacian_comp_of_conformal`: `Δ (u ∘ φ) p = α p * Δ u (φ p)`. -/
theorem laplacian_comp_of_conformal_real
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {α : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)}
    (hφ : ContDiffAt ℝ 2 φ p) (hu : ContDiffAt ℝ 2 u (φ p))
    (hconf : ∀ᶠ q in 𝓝 p, pullbackMetricFinTwo φ q = α q • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (hαp : 0 < α p) :
    Laplacian.laplacian (u ∘ φ) p = α p * Laplacian.laplacian u (φ p) :=
  laplacian_comp_of_conformal hφ hu hconf hαp

/-- **Conformal pullback divergence identity**: for a `C²` conformal map `φ` with
`pullbackMetricFinTwo φ q = α q • 1` near `p` and `0 < α p`, and `u` `C²` at `φ p`,
`Δ u (φ p) = (√det g)⁻¹ div(√det g · g⁻¹ ∇(u ∘ φ)) = (α p)⁻¹ * Δ (u ∘ φ) p`. -/
theorem conformal_laplacian_divergence_eq
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {α : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)}
    (hφ : ContDiffAt ℝ 2 φ p) (hu : ContDiffAt ℝ 2 u (φ p))
    (hconf : ∀ᶠ q in 𝓝 p, pullbackMetricFinTwo φ q = α q • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (hαp : 0 < α p) :
    Laplacian.laplacian u (φ p) =
        (Real.sqrt (pullbackMetricFinTwo φ p).det)⁻¹ *
          euclideanDivFinTwo
            (fun q ↦ (Real.sqrt (pullbackMetricFinTwo φ q).det •
              (pullbackMetricFinTwo φ q)⁻¹).toEuclideanLin (gradient (u ∘ φ) q)) p ∧
      Laplacian.laplacian u (φ p) = (α p)⁻¹ * Laplacian.laplacian (u ∘ φ) p := by
  have hα_ev : ∀ᶠ q in 𝓝 p, pullbackMetricFinTwo φ q 0 0 = α q := by
    filter_upwards [hconf] with q hq
    simpa using congrFun (congrFun hq 0) 0
  have hα_pos : ∀ᶠ q in 𝓝 p, 0 < α q :=
    ((continuousAt_pullbackMetricFinTwo hφ 0 0).congr hα_ev).eventually (Ioi_mem_nhds hαp)
  have hdiv := conformal_div_inv_metric_gradient_eq_laplacian hconf hα_pos (hu.comp p hφ)
  have hcomp := laplacian_comp_of_conformal_real hφ hu hconf hαp
  have hinv : Laplacian.laplacian u (φ p) = (α p)⁻¹ * Laplacian.laplacian (u ∘ φ) p := by
    rw [hcomp, ← mul_assoc, inv_mul_cancel₀ hαp.ne', one_mul]
  exact ⟨hinv.trans hdiv.symm, hinv⟩

/-- **Conformal Helmholtz pullback**: under conformal metric `(g₁ (q 0) + g₂ (q 1)) • 1` near `p`
with `0 < g₁ (p 0) + g₂ (p 1)`, the Helmholtz equation `Δ u + lam * u = 0` at `φ p` is equivalent
to `Δ (u ∘ φ) + lam * (g₁ + g₂) * (u ∘ φ) = 0` at `p`. -/
theorem helmholtz_pullback_iff
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {g₁ g₂ : ℝ → ℝ} {lam : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)}
    (hφ : ContDiffAt ℝ 2 φ p) (hu : ContDiffAt ℝ 2 u (φ p))
    (hconf : ∀ᶠ q in 𝓝 p,
      pullbackMetricFinTwo φ q = (g₁ (q 0) + g₂ (q 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (hpos : 0 < g₁ (p 0) + g₂ (p 1)) :
    Laplacian.laplacian u (φ p) + lam * u (φ p) = 0 ↔
      Laplacian.laplacian (u ∘ φ) p + lam * (g₁ (p 0) + g₂ (p 1)) * u (φ p) = 0 := by
  have hlap := laplacian_comp_of_conformal_real hφ hu hconf hpos
  have hfac : Laplacian.laplacian (u ∘ φ) p + lam * (g₁ (p 0) + g₂ (p 1)) * u (φ p) =
      (g₁ (p 0) + g₂ (p 1)) * (Laplacian.laplacian u (φ p) + lam * u (φ p)) := by
    rw [hlap]; ring
  rw [hfac, mul_eq_zero]
  exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left hpos.ne'⟩

end ConformalMetricAndLaplacian

/-! ### 2. Separation of Variables and Dirichlet Boundary Vanishing -/

section SeparationAndBoundary

private lemma contDiffAt_comp_proj {v : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 2)} (i : Fin 2)
    (hv : ContDiffAt ℝ 2 v (p i)) :
    ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin 2) ↦ v (q i)) p :=
  hv.comp p (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt

private lemma fderiv_comp_proj_eq {v : ℝ → ℝ} {q : EuclideanSpace ℝ (Fin 2)} (i : Fin 2)
    (hv : DifferentiableAt ℝ v (q i)) :
    fderiv ℝ (fun r : EuclideanSpace ℝ (Fin 2) ↦ v (r i)) q =
      deriv v (q i) • EuclideanSpace.proj (𝕜 := ℝ) i := by
  have h := (hv.hasDerivAt.comp_hasFDerivAt q (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt).fderiv
  change fderiv ℝ (v ∘ ⇑(EuclideanSpace.proj (𝕜 := ℝ) i)) q = _
  rw [h]

private lemma gradient_comp_proj_eq {v : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 2)} (i : Fin 2)
    (hv : DifferentiableAt ℝ v (p i)) :
    gradient (fun q : EuclideanSpace ℝ (Fin 2) ↦ v (q i)) p =
      deriv v (p i) • EuclideanSpace.single i 1 := by
  ext j
  have hinner := inner_gradient_left (f := fun q : EuclideanSpace ℝ (Fin 2) ↦ v (q i)) (x := p)
    (y := EuclideanSpace.single j (1 : ℝ))
  have hfd : fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ v (q i)) p (EuclideanSpace.single j 1) =
      deriv v (p i) * (if i = j then 1 else 0) := by
    rw [fderiv_comp_proj_eq i hv, smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hleft : ⟪gradient (fun q : EuclideanSpace ℝ (Fin 2) ↦ v (q i)) p,
      EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
      gradient (fun q : EuclideanSpace ℝ (Fin 2) ↦ v (q i)) p j := by
    rw [EuclideanSpace.inner_single_right]
    simp
  rw [← hleft, hinner, hfd, PiLp.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

private lemma laplacian_comp_proj_eq {v : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 2)} (i : Fin 2)
    (hv : ContDiffAt ℝ 2 v (p i)) :
    Laplacian.laplacian (fun q : EuclideanSpace ℝ (Fin 2) ↦ v (q i)) p =
      deriv (deriv v) (p i) := by
  have hcd := contDiffAt_comp_proj i hv
  have hd : DifferentiableAt ℝ (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ v (q i))) p :=
    (hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hd]
  have hv_ev : ∀ᶠ x in 𝓝 (p i), DifferentiableAt ℝ v x := by
    filter_upwards [hv.eventually (by simp)] with x hx
    exact hx.differentiableAt (by norm_num)
  have hproj_ev : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ v (q i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.eventually hv_ev
  have hderiv_diff : DifferentiableAt ℝ (deriv v) (p i) := by
    have hfd : DifferentiableAt ℝ (fderiv ℝ v) (p i) :=
      (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have heq : (fun x ↦ fderiv ℝ v x (1 : ℝ)) = deriv v := funext fun x ↦ by simp
    rw [← heq]
    exact hfd.clm_apply (differentiableAt_const (1 : ℝ))
  have hterm : ∀ j : Fin 2,
      fderiv ℝ (fun q ↦ fderiv ℝ (fun r : EuclideanSpace ℝ (Fin 2) ↦ v (r i)) q
          (EuclideanSpace.single j 1)) p (EuclideanSpace.single j 1) =
        if j = i then deriv (deriv v) (p i) else 0 := fun j ↦ by
    by_cases hji : j = i
    · subst hji
      have hev : (fun q : EuclideanSpace ℝ (Fin 2) ↦
            fderiv ℝ (fun r ↦ v (r j)) q (EuclideanSpace.single j 1)) =ᶠ[𝓝 p]
          fun q ↦ deriv v (q j) := by
        filter_upwards [hproj_ev] with q hq
        rw [fderiv_comp_proj_eq j hq]
        simp
      rw [hev.fderiv_eq]
      have hf := (hderiv_diff.hasDerivAt.comp_hasFDerivAt p
        (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt).fderiv
      change fderiv ℝ (deriv v ∘ ⇑(EuclideanSpace.proj (𝕜 := ℝ) j)) p _ = _
      rw [hf]
      simp
    · have hev : (fun q : EuclideanSpace ℝ (Fin 2) ↦
            fderiv ℝ (fun r ↦ v (r i)) q (EuclideanSpace.single j 1)) =ᶠ[𝓝 p]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [hproj_ev] with q hq
        rw [fderiv_comp_proj_eq i hq]
        simp [hji]
      rw [hev.fderiv_eq]
      simp [hji]
  rw [Finset.sum_congr rfl fun j _ ↦ by
    simpa only [EuclideanSpace.basisFun_apply] using hterm j]
  simp

/-- Laplacian of a separated product `p ↦ v (p 0) * w (p 1)` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem laplacian_prod_mul {v w : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hv : ContDiffAt ℝ 2 v (p 0)) (hw : ContDiffAt ℝ 2 w (p 1)) :
    Laplacian.laplacian (fun q : EuclideanSpace ℝ (Fin 2) ↦ v (q 0) * w (q 1)) p =
      deriv (deriv v) (p 0) * w (p 1) + v (p 0) * deriv (deriv w) (p 1) := by
  have h0 := contDiffAt_comp_proj 0 hv
  have h1 := contDiffAt_comp_proj 1 hw
  rw [h0.laplacian_fun_mul h1, laplacian_comp_proj_eq 0 hv, laplacian_comp_proj_eq 1 hw,
    gradient_comp_proj_eq 0 (hv.differentiableAt (by norm_num)),
    gradient_comp_proj_eq 1 (hw.differentiableAt (by norm_num)),
    inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_right]
  simp only [PiLp.single_apply, Fin.isValue, one_ne_zero, ↓reduceIte, map_zero, mul_zero]
  ring

/-- **Separated two-parameter Helmholtz identity**: if `v, w` are `C²` at `p 0` and `p 1` and
satisfy `v'' + (lam * g₁ + mu) * v = 0` and `w'' + (lam * g₂ - mu) * w = 0`, then
`uHat q := v (q 0) * w (q 1)` solves `Δ uHat p + lam * (g₁ (p 0) + g₂ (p 1)) * uHat p = 0`. -/
theorem separated_helmholtz_eq_zero {v w g₁ g₂ : ℝ → ℝ} {lam mu : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)}
    (hv : ContDiffAt ℝ 2 v (p 0)) (hw : ContDiffAt ℝ 2 w (p 1))
    (hode1 : deriv (deriv v) (p 0) + (lam * g₁ (p 0) + mu) * v (p 0) = 0)
    (hode2 : deriv (deriv w) (p 1) + (lam * g₂ (p 1) - mu) * w (p 1) = 0) :
    Laplacian.laplacian (fun q : EuclideanSpace ℝ (Fin 2) ↦ v (q 0) * w (q 1)) p +
      lam * (g₁ (p 0) + g₂ (p 1)) * (v (p 0) * w (p 1)) = 0 := by
  rw [laplacian_prod_mul hv hw]
  calc
    deriv (deriv v) (p 0) * w (p 1) + v (p 0) * deriv (deriv w) (p 1) +
        lam * (g₁ (p 0) + g₂ (p 1)) * (v (p 0) * w (p 1))
      = (deriv (deriv v) (p 0) + (lam * g₁ (p 0) + mu) * v (p 0)) * w (p 1) +
          v (p 0) * (deriv (deriv w) (p 1) + (lam * g₂ (p 1) - mu) * w (p 1)) := by ring
    _ = 0 * w (p 1) + v (p 0) * 0 := by rw [hode1, hode2]
    _ = 0 := by ring

/-- Conformal pullback of separated two-parameter ODE solutions yields a physical-domain
Helmholtz solution `Δ u (φ p) + lam * u (φ p) = 0`. -/
theorem separated_helmholtz_pullback_eq_zero
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {v w g₁ g₂ : ℝ → ℝ} {lam mu : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)}
    (hφ : ContDiffAt ℝ 2 φ p) (hu : ContDiffAt ℝ 2 u (φ p))
    (huv : ∀ᶠ q in 𝓝 p, u (φ q) = v (q 0) * w (q 1))
    (hconf : ∀ᶠ q in 𝓝 p,
      pullbackMetricFinTwo φ q = (g₁ (q 0) + g₂ (q 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (hpos : 0 < g₁ (p 0) + g₂ (p 1))
    (hv : ContDiffAt ℝ 2 v (p 0)) (hw : ContDiffAt ℝ 2 w (p 1))
    (hode1 : deriv (deriv v) (p 0) + (lam * g₁ (p 0) + mu) * v (p 0) = 0)
    (hode2 : deriv (deriv w) (p 1) + (lam * g₂ (p 1) - mu) * w (p 1) = 0) :
    Laplacian.laplacian u (φ p) + lam * u (φ p) = 0 := by
  rw [helmholtz_pullback_iff hφ hu hconf hpos]
  have hcongr : Laplacian.laplacian (u ∘ φ) p =
      Laplacian.laplacian (fun q : EuclideanSpace ℝ (Fin 2) ↦ v (q 0) * w (q 1)) p :=
    (InnerProductSpace.laplacian_congr_nhds huv).self_of_nhds
  rw [hcongr, huv.self_of_nhds]
  exact separated_helmholtz_eq_zero hv hw hode1 hode2

/-- The open coordinate rectangle `(a, b) × (c, d)` in `EuclideanSpace ℝ (Fin 2)`. -/
def openRectFinTwo (a b c d : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Ioo a b ∧ p 1 ∈ Set.Ioo c d}

/-- Definitional expansion of `openRectFinTwo`. -/
theorem openRectFinTwo_def (a b c d : ℝ) :
    openRectFinTwo a b c d = {p | p 0 ∈ Set.Ioo a b ∧ p 1 ∈ Set.Ioo c d} :=
  rfl

/-- Membership characterization for `openRectFinTwo a b c d`. -/
@[simp, grind =]
theorem mem_openRectFinTwo_iff (a b c d : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ openRectFinTwo a b c d ↔ p 0 ∈ Set.Ioo a b ∧ p 1 ∈ Set.Ioo c d :=
  Iff.rfl

/-- Every `openRectFinTwo a b c d` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_openRectFinTwo (a b c d : ℝ) : IsOpen (openRectFinTwo a b c d) :=
  (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous)

private def euclideanFinTwoHomeomorphProd : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ where
  toFun p := (p 0, p 1)
  invFun xy := !₂[xy.1, xy.2]
  left_inv p := by ext i; fin_cases i <;> rfl
  right_inv xy := by ext <;> rfl
  continuous_toFun :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
  continuous_invFun := by
    have hinv : (fun xy : ℝ × ℝ ↦ !₂[xy.1, xy.2]) =
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ∘
          fun xy : ℝ × ℝ ↦ ![xy.1, xy.2] := rfl
    rw [hinv]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd

/-- The closure of `openRectFinTwo a b c d` is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_closure_openRectFinTwo (a b c d : ℝ) :
    IsCompact (closure (openRectFinTwo a b c d)) := by
  have hsub : openRectFinTwo a b c d ⊆
      euclideanFinTwoHomeomorphProd ⁻¹' (Set.Icc a b ×ˢ Set.Icc c d) := fun p hp ↦
    ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
  have hclosed : IsClosed (euclideanFinTwoHomeomorphProd ⁻¹' (Set.Icc a b ×ˢ Set.Icc c d)) :=
    (isClosed_Icc.prod isClosed_Icc).preimage euclideanFinTwoHomeomorphProd.continuous
  have hcomp : IsCompact (euclideanFinTwoHomeomorphProd ⁻¹' (Set.Icc a b ×ˢ Set.Icc c d)) :=
    euclideanFinTwoHomeomorphProd.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)
  exact hcomp.of_isClosed_subset isClosed_closure (closure_minimal hsub hclosed)

/-- Any point on the topological frontier of `openRectFinTwo a b c d` lies on one of the four
sides `p 0 = a`, `p 0 = b`, `p 1 = c`, or `p 1 = d`. -/
theorem mem_frontier_openRectFinTwo {a b c d : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ frontier (openRectFinTwo a b c d)) :
    p 0 = a ∨ p 0 = b ∨ p 1 = c ∨ p 1 = d := by
  have hpre : openRectFinTwo a b c d =
      euclideanFinTwoHomeomorphProd ⁻¹' (Set.Ioo a b ×ˢ Set.Ioo c d) := rfl
  rw [hpre, ← Homeomorph.preimage_frontier, Set.mem_preimage, frontier_prod_eq] at hp
  by_cases hab : a < b
  · by_cases hcd : c < d
    · rcases hp with ⟨hp0, hp1⟩ | ⟨hp0, hp1⟩
      · rw [frontier_Ioo hcd] at hp1
        rcases hp1 with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      · rw [frontier_Ioo hab] at hp0
        rcases hp0 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    · have hempty : Set.Ioo c d = ∅ := Set.Ioo_eq_empty hcd
      simp [hempty] at hp
  · have hempty : Set.Ioo a b = ∅ := Set.Ioo_eq_empty hab
    simp [hempty] at hp

/-- Separated products vanish on `frontier (openRectFinTwo a b c d)` whenever `v a = v b = 0` and
`w c = w d = 0`. -/
theorem prod_mul_eq_zero_on_frontier_openRectFinTwo {a b c d : ℝ} {v w : ℝ → ℝ}
    (hva : v a = 0) (hvb : v b = 0) (hwc : w c = 0) (hwd : w d = 0) :
    ∀ p ∈ frontier (openRectFinTwo a b c d), v (p 0) * w (p 1) = 0 := by
  intro p hp
  rcases mem_frontier_openRectFinTwo hp with h | h | h | h
  · rw [h, hva, zero_mul]
  · rw [h, hvb, zero_mul]
  · rw [h, hwc, mul_zero]
  · rw [h, hwd, mul_zero]

/-- Transport of Dirichlet boundary vanishing from `openRectFinTwo a b c d` to `e '' R` under an
ambient homeomorphism `e`. -/
theorem eq_zero_on_frontier_image_of_homeomorph
    (e : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2))
    {a b c d : ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ} {v w : ℝ → ℝ}
    (huv : ∀ p ∈ frontier (openRectFinTwo a b c d), u (e p) = v (p 0) * w (p 1))
    (hva : v a = 0) (hvb : v b = 0) (hwc : w c = 0) (hwd : w d = 0) :
    ∀ y ∈ frontier (e '' openRectFinTwo a b c d), u y = 0 := by
  intro y hy
  rw [← Homeomorph.image_frontier] at hy
  rcases hy with ⟨p, hp, rfl⟩
  rw [huv p hp]
  exact prod_mul_eq_zero_on_frontier_openRectFinTwo hva hvb hwc hwd p hp

/-- Transport of Dirichlet boundary vanishing to an open image `Ω = φ '' openRectFinTwo a b c d`
for maps `φ` continuous on `closure (openRectFinTwo a b c d)` (without assuming boundary
injectivity of `φ`). -/
theorem eq_zero_on_frontier_image_of_continuousOn
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {a b c d : ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ} {v w : ℝ → ℝ}
    (hΩ : IsOpen (φ '' openRectFinTwo a b c d))
    (hφ : ContinuousOn φ (closure (openRectFinTwo a b c d)))
    (hu : ContinuousOn u (closure (φ '' openRectFinTwo a b c d)))
    (hv : ContinuousOn v (Set.Icc a b)) (hw : ContinuousOn w (Set.Icc c d))
    (huv : ∀ p ∈ openRectFinTwo a b c d, u (φ p) = v (p 0) * w (p 1))
    (hva : v a = 0) (hvb : v b = 0) (hwc : w c = 0) (hwd : w d = 0) :
    ∀ y ∈ frontier (φ '' openRectFinTwo a b c d), u y = 0 := by
  let R := openRectFinTwo a b c d
  let Ω := φ '' R
  have hK_img : IsCompact (φ '' closure R) :=
    (isCompact_closure_openRectFinTwo a b c d).image_of_continuousOn hφ
  have hcl_sub : closure Ω ⊆ φ '' closure R :=
    closure_minimal (image_mono subset_closure) hK_img.isClosed
  have hsub_icc : closure R ⊆
      {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc a b ∧ p 1 ∈ Set.Icc c d} :=
    closure_minimal (fun p hp ↦ ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩)
      ((isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).inter
        (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous))
  have hcomp_cont : ContinuousOn (fun p ↦ u (φ p)) (closure R) :=
    hu.comp hφ (fun p hp ↦ hφ.image_closure (mem_image_of_mem φ hp))
  have hprod_cont :
      ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ v (p 0) * w (p 1)) (closure R) :=
    (hv.comp (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.continuousOn
      fun p hp ↦ (hsub_icc hp).1).mul
      (hw.comp (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.continuousOn
        fun p hp ↦ (hsub_icc hp).2)
  have heq_cl : ∀ p ∈ closure R, u (φ p) = v (p 0) * w (p 1) := fun p hp ↦ by
    by_contra hneq
    let ε := dist (u (φ p)) (v (p 0) * w (p 1)) / 2
    have hε : 0 < ε := half_pos (dist_pos.mpr hneq)
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousWithinAt_iff.mp (hcomp_cont p hp) ε hε
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousWithinAt_iff.mp (hprod_cont p hp) ε hε
    obtain ⟨q, hqR, hq_dist⟩ := Metric.mem_closure_iff.mp hp (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
    have hq_cl : q ∈ closure R := subset_closure hqR
    have hq_d : dist q p < min δ₁ δ₂ := by simpa [dist_comm] using hq_dist
    have hd1 := h1 hq_cl (lt_of_lt_of_le hq_d (min_le_left _ _))
    have hd2 := h2 hq_cl (lt_of_lt_of_le hq_d (min_le_right _ _))
    have hq_eq : u (φ q) = v (q 0) * w (q 1) := huv q hqR
    rw [hq_eq] at hd1
    have htri := dist_triangle (u (φ p)) (u (φ q)) (v (p 0) * w (p 1))
    rw [dist_comm (u (φ p)) (u (φ q)), hq_eq] at htri
    dsimp [ε] at hd1 hd2
    linarith
  intro y hy
  have hy_cl : y ∈ closure Ω := frontier_subset_closure hy
  have hy_not_Ω : y ∉ Ω := by
    rw [hΩ.frontier_eq] at hy
    exact hy.2
  rcases hcl_sub hy_cl with ⟨p, hp_cl, rfl⟩
  have hp_not_R : p ∉ R := fun hpR ↦ hy_not_Ω ⟨p, hpR, rfl⟩
  have hp_fr : p ∈ frontier R := by
    rw [(isOpen_openRectFinTwo a b c d).frontier_eq]
    exact ⟨hp_cl, hp_not_R⟩
  rw [heq_cl p hp_cl]
  exact prod_mul_eq_zero_on_frontier_openRectFinTwo hva hvb hwc hwd p hp_fr

end SeparationAndBoundary

end

end Papers.arxiv_2008_03385
