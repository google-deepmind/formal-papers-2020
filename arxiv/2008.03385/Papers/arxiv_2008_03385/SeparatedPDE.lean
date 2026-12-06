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

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Papers.arxiv_2008_03385.ConformalPullback
public import Papers.arxiv_2008_03385.Setting

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Conformal Coordinate Examples, Elliptic Helmholtz Solutions, and Finite-Difference Discretization

Building on `Papers.arxiv_2008_03385.ConformalPullback`, this module formalizes the conformal
examples (Examples 14–16, `main.tex:634-654`), the scaled elliptic coordinate example (Eq. (2),
`main.tex:102-121`), the weight-splitting repair for `main.tex:612`, and the finite-difference
right-definite two-parameter eigenvalue discretization (`main.tex:121, 633`) of
*Solving two-parameter eigenvalue problems using an alternating method* (`arXiv:2008.03385v2`):

1. **Conformal examples and half-ellipse Helmholtz solutions**:
   Bridges `EuclideanSpace ℝ (Fin 2)` to `ℂ` (`euclideanFinTwoEquivComplex`), formalizes
   Example 14 (`z ↦ z ^ 2`), Example 15 (`z ↦ exp z` mapping rectangles into open annuli),
   Example 16 (`z ↦ cosh z`), and scaled elliptic coordinates `ellipticCoordMap c`, proves
   `Set.BijOn` onto the open upper half-ellipse `halfEllipseFinTwo`, and establishes both pullback
   and constructive existence of `C²` Dirichlet Helmholtz eigenfunctions on `halfEllipseFinTwo`.
2. **Weight-splitting disproofs and sharp repair (`main.tex:612`)**:
   Disproves `main.tex:612` via Example 14 (`g₁ x = 4 * x ^ 2`, `g₂ y = 4 * y ^ 2` on
   `(-1, 1) × (0, 1)`) in both constant-shift and arbitrary-splitting forms, and proves the sharp
   repaired shift theorem under a uniform positive lower bound `0 < δ ≤ g₁ x + g₂ y`.
3. **Finite-difference discretization and right-definiteness**:
   Equates the discretized separated ODEs (Eqs. (11)–(12)) with two-parameter pencil equations
   for `Matrix.dirichletLaplacian1D`, proves `finiteDiff_helmholtz_isRightDefinite` under
   `∀ i j, 0 < g₁ i + g₂ j`, specializes to discretized elliptic coordinates
   (`ellipticFiniteDiff_isRightDefinite`), and gives explicit non-diagonal `Fin 2 × Fin 2`
   right-definite eigenpair witnesses.

## Main declarations

* `euclideanFinTwoEquivComplex`: real-linear isometric equivalence
  `EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ`.
* `exampleOneMap`, `exampleTwoMap`, `exampleThreeMap`, `ellipticCoordMap`, `halfEllipseFinTwo`:
  planar conformal coordinate maps (Examples 14–16) and the open upper half-ellipse domain.
* `bijOn_ellipticCoordMap_openRectFinTwo`, `elliptic_separated_helmholtz_solution`,
  `exists_elliptic_separated_helmholtz_solution`: global bijectivity of elliptic coordinates onto
  the upper half-ellipse and existence of Dirichlet Helmholtz solutions from separated 1D ODEs.
* `exampleOne_pos_on_rect`, `not_exists_shift_pos_exampleOne`,
  `not_exists_pos_splitting_exampleOne`, `exists_shift_pos_of_uniform_pos`: weight-splitting
  disproofs for `main.tex:612` and sharp repaired shift theorem.
* `finiteDiff_left_mulVec_eq_zero_iff`, `finiteDiff_right_mulVec_eq_zero_iff`,
  `finiteDiff_kronecker_metric_eq`, `finiteDiff_helmholtz_isRightDefinite`,
  `finiteDiff_helmholtz_posDef_and_isRightDefinite`, `ellipticFiniteDiff_isRightDefinite`:
  finite-difference two-parameter matrix pencil and right-definiteness theorems.
* `ellipticFiniteDiff_fin_two_witness`, `finiteDiff_shiftedWeight_fin_two_witness`: concrete
  non-diagonal `Fin 2 × Fin 2` witnesses for discretized elliptic coordinates and signed weights.

## Source correspondence

Corresponds to `arXiv:2008.03385v2` (`main.tex`):
* `main.tex:634-654` (Examples 14–16) and `main.tex:102-119` (Eq. (2)):
  `exampleOneMap`, `exampleTwoMap`, `exampleThreeMap`, `ellipticCoordMap`, `halfEllipseFinTwo`,
  `bijOn_ellipticCoordMap_openRectFinTwo`, `elliptic_separated_helmholtz_solution`,
  `exists_elliptic_separated_helmholtz_solution`.
* `main.tex:612` (weight-splitting remark): `exampleOne_pos_on_rect`,
  `not_exists_shift_pos_exampleOne`, `not_exists_pos_splitting_exampleOne`,
  `exists_shift_pos_of_uniform_pos`.
* `main.tex:121, 633`: `finiteDiff_left_mulVec_eq_zero_iff`, `finiteDiff_right_mulVec_eq_zero_iff`,
  `finiteDiff_kronecker_metric_eq`, `finiteDiff_helmholtz_isRightDefinite`,
  `finiteDiff_helmholtz_posDef_and_isRightDefinite`, `ellipticFiniteDiff_isRightDefinite`,
  `ellipticFiniteDiff_fin_two_witness`, `finiteDiff_shiftedWeight_fin_two_witness`.

## Formalization notes

* `main.tex:612` claims that whenever `g₁(x) + g₂(y) > 0` on `(a, b) × (c, d)`, one can choose
  `g₁, g₂ > 0`. On `(-1, 1) × (0, 1)`, Example 14 gives `g₁(x) = 4x²` and `g₂(y) = 4y²`, which
  satisfy `g₁(x) + g₂(y) > 0` everywhere on `(-1, 1) × (0, 1)`, yet neither a constant shift
  `(g₁ + c, g₂ - c)` nor any arbitrary splitting `h₁(x) + h₂(y) = 4x² + 4y²` makes both factors
  positive (`not_exists_shift_pos_exampleOne`, `not_exists_pos_splitting_exampleOne`). The sharp
  repaired statement requires a uniform lower bound `0 < δ ≤ g₁(x) + g₂(y)`
  (`exists_shift_pos_of_uniform_pos`). Note also that `main.tex:626` swaps `g₁(x)` and `g₂(y)` in
  the intermediate prose expansion before displaying the correct separated equations at
  `main.tex:630-631` (Eqs. (11)–(12)).
-/

@[expose] public section

namespace Papers.arxiv_2008_03385

noncomputable section

open Filter Matrix Metric Set Topology
open scoped ContDiff Kronecker

/-! ### 1. Conformal Examples and Half-Ellipse Helmholtz Solutions -/

section ConformalExamples

private abbrev coordProj (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) i

/-- Canonical real-linear isometric equivalence between `EuclideanSpace ℝ (Fin 2)` and `ℂ`. -/
def euclideanFinTwoEquivComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun p := ⟨p 0, p 1⟩
  invFun z := !₂[z.re, z.im]
  map_add' _ _ := by apply Complex.ext <;> simp
  map_smul' _ _ := by apply Complex.ext <;> simp
  left_inv p := by ext i; fin_cases i <;> rfl
  right_inv z := by apply Complex.ext <;> rfl
  norm_map' p := by
    rw [EuclideanSpace.norm_eq, Complex.norm_def, Complex.normSq_apply]
    simp [Fin.sum_univ_two, sq]

/-- Definitional expansion of `euclideanFinTwoEquivComplex`. -/
theorem euclideanFinTwoEquivComplex_def (p : EuclideanSpace ℝ (Fin 2)) :
    euclideanFinTwoEquivComplex p = ⟨p 0, p 1⟩ :=
  rfl

/-- Evaluation of `euclideanFinTwoEquivComplex` at `p`. -/
@[simp, grind =]
theorem euclideanFinTwoEquivComplex_apply (p : EuclideanSpace ℝ (Fin 2)) :
    euclideanFinTwoEquivComplex p = ⟨p 0, p 1⟩ :=
  rfl

/-- Inverse evaluation of `euclideanFinTwoEquivComplex` at `z`. -/
@[simp, grind =]
theorem euclideanFinTwoEquivComplex_symm_apply (z : ℂ) :
    euclideanFinTwoEquivComplex.symm z = !₂[z.re, z.im] :=
  rfl

private lemma jacobianFinTwo_eq_of_hasFDerivAt
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} (a b c d : ℝ)
    (h0 : HasFDerivAt (fun q ↦ φ q 0) (a • coordProj 0 + b • coordProj 1) p)
    (h1 : HasFDerivAt (fun q ↦ φ q 1) (c • coordProj 0 + d • coordProj 1) p) :
    jacobianFinTwo φ p =
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d) := by
  have hφ : DifferentiableAt ℝ φ p := by
    have hpi : DifferentiableAt ℝ (fun q (i : Fin 2) ↦ φ q i) p :=
      differentiableAt_pi.mpr fun i ↦ by
        fin_cases i
        · exact h0.differentiableAt
        · exact h1.differentiableAt
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.differentiableAt.comp p hpi
  ext i j
  rw [jacobianFinTwo_apply_eq_fderiv_proj hφ i j]
  fin_cases i <;> fin_cases j <;> simp [h0.fderiv, h1.fderiv, coordProj]

private lemma euclideanFinTwo_contDiff_of_coords
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {n : WithTop ℕ∞}
    (h0 : ContDiff ℝ n (fun q ↦ φ q 0)) (h1 : ContDiff ℝ n (fun q ↦ φ q 1)) :
    ContDiff ℝ n φ := by
  have hφ : φ = (EuclideanSpace.equiv (Fin 2) ℝ).symm ∘ fun q ↦ ![φ q 0, φ q 1] := by
    ext q i
    fin_cases i <;> rfl
  rw [hφ]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.2 fun i ↦ ?_)
  fin_cases i
  · exact h0
  · exact h1

/-- Planar conformal squaring map `(x, y) ↦ (x ^ 2 - y ^ 2, 2 * x * y)` corresponding to
`z ↦ z ^ 2`. -/
def exampleOneMap (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[p 0 ^ 2 - p 1 ^ 2, 2 * p 0 * p 1]

/-- Definitional expansion of `exampleOneMap`. -/
theorem exampleOneMap_def (p : EuclideanSpace ℝ (Fin 2)) :
    exampleOneMap p = !₂[p 0 ^ 2 - p 1 ^ 2, 2 * p 0 * p 1] :=
  rfl

/-- Coordinate evaluation of `exampleOneMap`. -/
@[simp, grind =]
theorem exampleOneMap_apply (p : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    exampleOneMap p i = ![p 0 ^ 2 - p 1 ^ 2, 2 * p 0 * p 1] i :=
  rfl

/-- `exampleOneMap` corresponds to `z ↦ z ^ 2` under `euclideanFinTwoEquivComplex`. -/
theorem euclideanFinTwoEquivComplex_exampleOneMap (p : EuclideanSpace ℝ (Fin 2)) :
    euclideanFinTwoEquivComplex (exampleOneMap p) = (euclideanFinTwoEquivComplex p) ^ 2 := by
  apply Complex.ext
  · simp [sq]
  · simp [sq]; ring

/-- `exampleOneMap` is `C^∞`. -/
theorem contDiff_exampleOneMap {n : WithTop ℕ∞} : ContDiff ℝ n exampleOneMap :=
  euclideanFinTwo_contDiff_of_coords
    (((coordProj 0).contDiff.pow 2).sub ((coordProj 1).contDiff.pow 2))
    (((contDiff_const.mul (coordProj 0).contDiff).mul (coordProj 1).contDiff))

/-- Jacobian matrix of `exampleOneMap`. -/
theorem jacobianFinTwo_exampleOneMap (p : EuclideanSpace ℝ (Fin 2)) :
    jacobianFinTwo exampleOneMap p =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 2 * p 0 else -2 * p 1)
        else (if j = 0 then 2 * p 1 else 2 * p 0) := by
  have hp0 := (coordProj 0).hasFDerivAt (x := p)
  have hp1 := (coordProj 1).hasFDerivAt (x := p)
  have h0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0 ^ 2 - q 1 ^ 2)
      ((2 * p 0) • coordProj 0 + (-2 * p 1) • coordProj 1) p :=
    (((hp0.fun_mul hp0).fun_sub (hp1.fun_mul hp1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ by simp [sq])).congr_fderiv
      (by ext v; simp [coordProj]; ring)
  have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ 2 * q 0 * q 1)
      ((2 * p 1) • coordProj 0 + (2 * p 0) • coordProj 1) p :=
    ((hp0.const_mul 2).fun_mul hp1).congr_fderiv
      (by ext v; simp [coordProj]; ring)
  exact jacobianFinTwo_eq_of_hasFDerivAt (2 * p 0) (-2 * p 1) (2 * p 1) (2 * p 0) h0 h1

/-- Pullback metric of `exampleOneMap`: `4 * (x ^ 2 + y ^ 2) • 1`. -/
theorem pullbackMetricFinTwo_exampleOneMap (p : EuclideanSpace ℝ (Fin 2)) :
    pullbackMetricFinTwo exampleOneMap p =
      (4 * (p 0 ^ 2 + p 1 ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  rw [pullbackMetricFinTwo_apply, Fin.sum_univ_two, jacobianFinTwo_exampleOneMap]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Planar exponential conformal map `(x, y) ↦ (exp x * cos y, exp x * sin y)` corresponding to
`z ↦ exp z`. -/
def exampleTwoMap (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.exp (p 0) * Real.cos (p 1), Real.exp (p 0) * Real.sin (p 1)]

/-- Definitional expansion of `exampleTwoMap`. -/
theorem exampleTwoMap_def (p : EuclideanSpace ℝ (Fin 2)) :
    exampleTwoMap p = !₂[Real.exp (p 0) * Real.cos (p 1), Real.exp (p 0) * Real.sin (p 1)] :=
  rfl

/-- Coordinate evaluation of `exampleTwoMap`. -/
@[simp, grind =]
theorem exampleTwoMap_apply (p : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    exampleTwoMap p i = ![Real.exp (p 0) * Real.cos (p 1), Real.exp (p 0) * Real.sin (p 1)] i :=
  rfl

/-- `exampleTwoMap` corresponds to `Complex.exp` under `euclideanFinTwoEquivComplex`. -/
theorem euclideanFinTwoEquivComplex_exampleTwoMap (p : EuclideanSpace ℝ (Fin 2)) :
    euclideanFinTwoEquivComplex (exampleTwoMap p) =
      Complex.exp (euclideanFinTwoEquivComplex p) := by
  apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im]

/-- Euclidean norm of `exampleTwoMap p` is `Real.exp (p 0)`. -/
theorem norm_exampleTwoMap (p : EuclideanSpace ℝ (Fin 2)) :
    ‖exampleTwoMap p‖ = Real.exp (p 0) := by
  rw [← euclideanFinTwoEquivComplex.norm_map, euclideanFinTwoEquivComplex_exampleTwoMap,
    Complex.norm_exp]
  rfl

/-- `exampleTwoMap` maps any open rectangle `openRectFinTwo a b c d` into the open annulus
`{q | Real.exp a < ‖q‖ ∧ ‖q‖ < Real.exp b}`. -/
theorem exampleTwoMap_mapsTo_annulus (a b c d : ℝ) :
    MapsTo exampleTwoMap (openRectFinTwo a b c d)
      {q : EuclideanSpace ℝ (Fin 2) | Real.exp a < ‖q‖ ∧ ‖q‖ < Real.exp b} := fun p hp ↦ by
  rw [mem_openRectFinTwo_iff] at hp
  change Real.exp a < ‖exampleTwoMap p‖ ∧ ‖exampleTwoMap p‖ < Real.exp b
  rw [norm_exampleTwoMap]
  exact ⟨Real.exp_lt_exp.mpr hp.1.1, Real.exp_lt_exp.mpr hp.1.2⟩

/-- `exampleTwoMap` is `C^∞`. -/
theorem contDiff_exampleTwoMap {n : WithTop ℕ∞} : ContDiff ℝ n exampleTwoMap :=
  euclideanFinTwo_contDiff_of_coords
    ((Real.contDiff_exp.comp (coordProj 0).contDiff).mul
      (Real.contDiff_cos.comp (coordProj 1).contDiff))
    ((Real.contDiff_exp.comp (coordProj 0).contDiff).mul
      (Real.contDiff_sin.comp (coordProj 1).contDiff))

/-- Jacobian matrix of `exampleTwoMap`. -/
theorem jacobianFinTwo_exampleTwoMap (p : EuclideanSpace ℝ (Fin 2)) :
    jacobianFinTwo exampleTwoMap p =
      Matrix.of fun i j ↦
        if i = 0 then
          (if j = 0 then Real.exp (p 0) * Real.cos (p 1) else -Real.exp (p 0) * Real.sin (p 1))
        else
          (if j = 0 then Real.exp (p 0) * Real.sin (p 1) else Real.exp (p 0) * Real.cos (p 1)) := by
  have hp0 := (coordProj 0).hasFDerivAt (x := p)
  have hp1 := (coordProj 1).hasFDerivAt (x := p)
  have hexp := (Real.hasDerivAt_exp (p 0)).comp_hasFDerivAt p hp0
  have hcos := (Real.hasDerivAt_cos (p 1)).comp_hasFDerivAt p hp1
  have hsin := (Real.hasDerivAt_sin (p 1)).comp_hasFDerivAt p hp1
  have h0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (q 0) * Real.cos (q 1))
      ((Real.exp (p 0) * Real.cos (p 1)) • coordProj 0 +
        (-Real.exp (p 0) * Real.sin (p 1)) • coordProj 1) p :=
    (hexp.fun_mul hcos).congr_fderiv (by ext v; simp [coordProj]; ring)
  have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (q 0) * Real.sin (q 1))
      ((Real.exp (p 0) * Real.sin (p 1)) • coordProj 0 +
        (Real.exp (p 0) * Real.cos (p 1)) • coordProj 1) p :=
    (hexp.fun_mul hsin).congr_fderiv (by ext v; simp [coordProj]; ring)
  exact jacobianFinTwo_eq_of_hasFDerivAt (Real.exp (p 0) * Real.cos (p 1))
    (-Real.exp (p 0) * Real.sin (p 1)) (Real.exp (p 0) * Real.sin (p 1))
    (Real.exp (p 0) * Real.cos (p 1)) h0 h1

/-- Pullback metric of `exampleTwoMap`: `Real.exp (2 * x) • 1`. -/
theorem pullbackMetricFinTwo_exampleTwoMap (p : EuclideanSpace ℝ (Fin 2)) :
    pullbackMetricFinTwo exampleTwoMap p =
      Real.exp (2 * p 0) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  rw [pullbackMetricFinTwo_apply, Fin.sum_univ_two, jacobianFinTwo_exampleTwoMap]
  have hsq : Real.exp (p 0) * Real.exp (p 0) = Real.exp (2 * p 0) := by
    rw [← Real.exp_add, two_mul]
  have hcs := Real.cos_sq_add_sin_sq (p 1)
  have hdiag :
      Real.exp (p 0) * Real.cos (p 1) * (Real.exp (p 0) * Real.cos (p 1)) +
          Real.exp (p 0) * Real.sin (p 1) * (Real.exp (p 0) * Real.sin (p 1)) =
        Real.exp (2 * p 0) := by
    calc
      Real.exp (p 0) * Real.cos (p 1) * (Real.exp (p 0) * Real.cos (p 1)) +
          Real.exp (p 0) * Real.sin (p 1) * (Real.exp (p 0) * Real.sin (p 1))
        = (Real.exp (p 0) * Real.exp (p 0)) * (Real.cos (p 1) ^ 2 + Real.sin (p 1) ^ 2) := by
          ring
      _ = Real.exp (2 * p 0) := by rw [hsq, hcs, mul_one]
  fin_cases i <;> fin_cases j
  · simpa [Fin.zero_eta] using hdiag
  · simp; ring
  · simp; ring
  · rw [add_comm] at hdiag
    simpa [Fin.mk_one] using hdiag

/-- Planar elliptic conformal map `(r, θ) ↦ (cosh r * cos θ, sinh r * sin θ)` corresponding to
`z ↦ cosh z`. -/
def exampleThreeMap (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cosh (p 0) * Real.cos (p 1), Real.sinh (p 0) * Real.sin (p 1)]

/-- Definitional expansion of `exampleThreeMap`. -/
theorem exampleThreeMap_def (p : EuclideanSpace ℝ (Fin 2)) :
    exampleThreeMap p =
      !₂[Real.cosh (p 0) * Real.cos (p 1), Real.sinh (p 0) * Real.sin (p 1)] :=
  rfl

/-- Coordinate evaluation of `exampleThreeMap`. -/
@[simp, grind =]
theorem exampleThreeMap_apply (p : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    exampleThreeMap p i =
      ![Real.cosh (p 0) * Real.cos (p 1), Real.sinh (p 0) * Real.sin (p 1)] i :=
  rfl

/-- `exampleThreeMap` corresponds to `Complex.cosh` under `euclideanFinTwoEquivComplex`. -/
theorem euclideanFinTwoEquivComplex_exampleThreeMap (p : EuclideanSpace ℝ (Fin 2)) :
    euclideanFinTwoEquivComplex (exampleThreeMap p) =
      Complex.cosh (euclideanFinTwoEquivComplex p) := by
  have hz : euclideanFinTwoEquivComplex p = (p 0 : ℂ) + (p 1 : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have hneg : -euclideanFinTwoEquivComplex p = (-p 0 : ℂ) + (-p 1 : ℂ) * Complex.I := by
    rw [hz]; push_cast; ring
  have hcosh_def : Complex.cosh (euclideanFinTwoEquivComplex p) =
      (Complex.exp (euclideanFinTwoEquivComplex p) +
        Complex.exp (-euclideanFinTwoEquivComplex p)) / 2 := rfl
  rw [hcosh_def]
  apply Complex.ext
  · simp [euclideanFinTwoEquivComplex_apply, exampleThreeMap_apply, hz, Complex.exp_re,
      Real.cosh_eq]
    ring
  · simp [euclideanFinTwoEquivComplex_apply, exampleThreeMap_apply, hz, Complex.exp_im,
      Real.sinh_eq]
    ring

/-- Scaled elliptic coordinate map `φ(r, θ) = (c * cosh r * cos θ, c * sinh r * sin θ)`. -/
def ellipticCoordMap (c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[c * Real.cosh (p 0) * Real.cos (p 1), c * Real.sinh (p 0) * Real.sin (p 1)]

/-- Definitional expansion of `ellipticCoordMap`. -/
theorem ellipticCoordMap_def (c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ellipticCoordMap c p =
      !₂[c * Real.cosh (p 0) * Real.cos (p 1), c * Real.sinh (p 0) * Real.sin (p 1)] :=
  rfl

/-- Coordinate evaluation of `ellipticCoordMap`. -/
@[simp, grind =]
theorem ellipticCoordMap_apply (c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    ellipticCoordMap c p i =
      ![c * Real.cosh (p 0) * Real.cos (p 1), c * Real.sinh (p 0) * Real.sin (p 1)] i :=
  rfl

/-- `ellipticCoordMap 1` coincides with `exampleThreeMap`. -/
theorem ellipticCoordMap_one_eq_exampleThreeMap : ellipticCoordMap 1 = exampleThreeMap := by
  ext p i; fin_cases i <;> simp

/-- `ellipticCoordMap c` is `C^∞` for every `c : ℝ`. -/
theorem contDiff_ellipticCoordMap (c : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (ellipticCoordMap c) :=
  euclideanFinTwo_contDiff_of_coords
    ((contDiff_const.mul (Real.contDiff_cosh.comp (coordProj 0).contDiff)).mul
      (Real.contDiff_cos.comp (coordProj 1).contDiff))
    ((contDiff_const.mul (Real.contDiff_sinh.comp (coordProj 0).contDiff)).mul
      (Real.contDiff_sin.comp (coordProj 1).contDiff))

/-- `exampleThreeMap` is `C^∞`. -/
theorem contDiff_exampleThreeMap {n : WithTop ℕ∞} : ContDiff ℝ n exampleThreeMap := by
  rw [← ellipticCoordMap_one_eq_exampleThreeMap]
  exact contDiff_ellipticCoordMap 1

/-- Jacobian matrix of `ellipticCoordMap c`. -/
theorem jacobianFinTwo_ellipticCoordMap (c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    jacobianFinTwo (ellipticCoordMap c) p =
      Matrix.of fun i j ↦
        if i = 0 then
          (if j = 0 then c * Real.sinh (p 0) * Real.cos (p 1)
            else -c * Real.cosh (p 0) * Real.sin (p 1))
        else
          (if j = 0 then c * Real.cosh (p 0) * Real.sin (p 1)
            else c * Real.sinh (p 0) * Real.cos (p 1)) := by
  have hp0 := (coordProj 0).hasFDerivAt (x := p)
  have hp1 := (coordProj 1).hasFDerivAt (x := p)
  have hcosh := (Real.hasDerivAt_cosh (p 0)).comp_hasFDerivAt p hp0
  have hsinh := (Real.hasDerivAt_sinh (p 0)).comp_hasFDerivAt p hp0
  have hcos := (Real.hasDerivAt_cos (p 1)).comp_hasFDerivAt p hp1
  have hsin := (Real.hasDerivAt_sin (p 1)).comp_hasFDerivAt p hp1
  have h0 : HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin 2) ↦ c * Real.cosh (q 0) * Real.cos (q 1))
      ((c * Real.sinh (p 0) * Real.cos (p 1)) • coordProj 0 +
        (-c * Real.cosh (p 0) * Real.sin (p 1)) • coordProj 1) p :=
    ((hcosh.const_mul c).fun_mul hcos).congr_fderiv (by ext v; simp [coordProj]; ring)
  have h1 : HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin 2) ↦ c * Real.sinh (q 0) * Real.sin (q 1))
      ((c * Real.cosh (p 0) * Real.sin (p 1)) • coordProj 0 +
        (c * Real.sinh (p 0) * Real.cos (p 1)) • coordProj 1) p :=
    ((hsinh.const_mul c).fun_mul hsin).congr_fderiv (by ext v; simp [coordProj]; ring)
  exact jacobianFinTwo_eq_of_hasFDerivAt (c * Real.sinh (p 0) * Real.cos (p 1))
    (-c * Real.cosh (p 0) * Real.sin (p 1)) (c * Real.cosh (p 0) * Real.sin (p 1))
    (c * Real.sinh (p 0) * Real.cos (p 1)) h0 h1

/-- Jacobian matrix of `exampleThreeMap`. -/
theorem jacobianFinTwo_exampleThreeMap (p : EuclideanSpace ℝ (Fin 2)) :
    jacobianFinTwo exampleThreeMap p =
      Matrix.of fun i j ↦
        if i = 0 then
          (if j = 0 then Real.sinh (p 0) * Real.cos (p 1) else -Real.cosh (p 0) * Real.sin (p 1))
        else
          (if j = 0 then Real.cosh (p 0) * Real.sin (p 1)
            else Real.sinh (p 0) * Real.cos (p 1)) := by
  rw [← ellipticCoordMap_one_eq_exampleThreeMap, jacobianFinTwo_ellipticCoordMap 1]
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma elliptic_trig_identity (r θ : ℝ) :
    Real.sinh r ^ 2 * Real.cos θ ^ 2 + Real.cosh r ^ 2 * Real.sin θ ^ 2 =
      Real.sinh r ^ 2 + Real.sin θ ^ 2 := by
  have h1 := Real.cos_sq_add_sin_sq θ
  have h2 := Real.cosh_sq_sub_sinh_sq r
  nlinarith

/-- Pullback metric of `ellipticCoordMap c`: `c ^ 2 * (sinh r ^ 2 + sin θ ^ 2) • 1`. -/
theorem pullbackMetricFinTwo_ellipticCoordMap (c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    pullbackMetricFinTwo (ellipticCoordMap c) p =
      (c ^ 2 * (Real.sinh (p 0) ^ 2 + Real.sin (p 1) ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  rw [pullbackMetricFinTwo_apply, Fin.sum_univ_two, jacobianFinTwo_ellipticCoordMap]
  have htrig := elliptic_trig_identity (p 0) (p 1)
  have hdiag :
      (c * Real.sinh (p 0) * Real.cos (p 1)) * (c * Real.sinh (p 0) * Real.cos (p 1)) +
          (c * Real.cosh (p 0) * Real.sin (p 1)) * (c * Real.cosh (p 0) * Real.sin (p 1)) =
        c ^ 2 * (Real.sinh (p 0) ^ 2 + Real.sin (p 1) ^ 2) := by
    calc
      (c * Real.sinh (p 0) * Real.cos (p 1)) * (c * Real.sinh (p 0) * Real.cos (p 1)) +
          (c * Real.cosh (p 0) * Real.sin (p 1)) * (c * Real.cosh (p 0) * Real.sin (p 1))
        = c ^ 2 * (Real.sinh (p 0) ^ 2 * Real.cos (p 1) ^ 2 +
            Real.cosh (p 0) ^ 2 * Real.sin (p 1) ^ 2) := by ring
      _ = c ^ 2 * (Real.sinh (p 0) ^ 2 + Real.sin (p 1) ^ 2) := by rw [htrig]
  fin_cases i <;> fin_cases j
  · simpa [Fin.zero_eta] using hdiag
  · simp; ring
  · simp; ring
  · rw [add_comm] at hdiag
    simpa [Fin.mk_one] using hdiag

/-- Pullback metric of `exampleThreeMap`: `(sinh r ^ 2 + sin θ ^ 2) • 1`. -/
theorem pullbackMetricFinTwo_exampleThreeMap (p : EuclideanSpace ℝ (Fin 2)) :
    pullbackMetricFinTwo exampleThreeMap p =
      (Real.sinh (p 0) ^ 2 + Real.sin (p 1) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [← ellipticCoordMap_one_eq_exampleThreeMap, pullbackMetricFinTwo_ellipticCoordMap 1, one_pow,
    one_mul]

/-- Determinant of `jacobianFinTwo (ellipticCoordMap c) p` equals
`c ^ 2 * (sinh r ^ 2 + sin θ ^ 2)`. -/
theorem det_jacobianFinTwo_ellipticCoordMap (c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    (jacobianFinTwo (ellipticCoordMap c) p).det =
      c ^ 2 * (Real.sinh (p 0) ^ 2 + Real.sin (p 1) ^ 2) := by
  rw [Matrix.det_fin_two, jacobianFinTwo_ellipticCoordMap]
  have htrig := elliptic_trig_identity (p 0) (p 1)
  simp only [Fin.isValue, Matrix.of_apply, ↓reduceIte, one_ne_zero]
  calc
    c * Real.sinh (p 0) * Real.cos (p 1) * (c * Real.sinh (p 0) * Real.cos (p 1)) -
        (-c * Real.cosh (p 0) * Real.sin (p 1)) * (c * Real.cosh (p 0) * Real.sin (p 1))
      = c ^ 2 * (Real.sinh (p 0) ^ 2 * Real.cos (p 1) ^ 2 +
          Real.cosh (p 0) ^ 2 * Real.sin (p 1) ^ 2) := by ring
    _ = c ^ 2 * (Real.sinh (p 0) ^ 2 + Real.sin (p 1) ^ 2) := by rw [htrig]

/-- Open upper half-ellipse `{q | (q 0 / a) ^ 2 + (q 1 / b) ^ 2 < 1 ∧ 0 < q 1}` in
`EuclideanSpace ℝ (Fin 2)`. -/
def halfEllipseFinTwo (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | (q 0 / a) ^ 2 + (q 1 / b) ^ 2 < 1 ∧ 0 < q 1}

/-- Definitional expansion of `halfEllipseFinTwo`. -/
theorem halfEllipseFinTwo_def (a b : ℝ) :
    halfEllipseFinTwo a b = {q | (q 0 / a) ^ 2 + (q 1 / b) ^ 2 < 1 ∧ 0 < q 1} :=
  rfl

/-- Membership characterization for `halfEllipseFinTwo a b`. -/
@[simp, grind =]
theorem mem_halfEllipseFinTwo_iff (a b : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    q ∈ halfEllipseFinTwo a b ↔ (q 0 / a) ^ 2 + (q 1 / b) ^ 2 < 1 ∧ 0 < q 1 :=
  Iff.rfl

/-- `halfEllipseFinTwo a b` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_halfEllipseFinTwo (a b : ℝ) : IsOpen (halfEllipseFinTwo a b) := by
  have hp0 : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) := (coordProj 0).continuous
  have hp1 : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) := (coordProj 1).continuous
  exact (isOpen_lt (((hp0.div_const a).pow 2).add ((hp1.div_const b).pow 2)) continuous_const).inter
    (isOpen_lt continuous_const hp1)

private lemma elliptic_r_lt_absurd {c r₁ r₂ θ₁ θ₂ : ℝ} (hc : 0 < c) (hr₁ : 0 < r₁)
    (hlt : r₁ < r₂) (hθ₁ : θ₁ ∈ Set.Ioo 0 Real.pi)
    (hx : c * Real.cosh r₁ * Real.cos θ₁ = c * Real.cosh r₂ * Real.cos θ₂)
    (hy : c * Real.sinh r₁ * Real.sin θ₁ = c * Real.sinh r₂ * Real.sin θ₂) : False := by
  have hr₂ : 0 < r₂ := hr₁.trans hlt
  have hc1 : Real.cosh r₁ < Real.cosh r₂ :=
    Real.cosh_lt_cosh.mpr (by rw [abs_of_pos hr₁, abs_of_pos hr₂]; exact hlt)
  have hs1 : Real.sinh r₁ < Real.sinh r₂ := Real.sinh_lt_sinh.mpr hlt
  have hsin1 : 0 < Real.sin θ₁ := Real.sin_pos_of_pos_of_lt_pi hθ₁.1 hθ₁.2
  have hcsh₂_pos : 0 < c * Real.cosh r₂ := mul_pos hc (Real.cosh_pos r₂)
  have hssh₂_pos : 0 < c * Real.sinh r₂ := mul_pos hc (Real.sinh_pos_iff.mpr hr₂)
  have h_c1 : (c * Real.cosh r₁ * Real.cos θ₁) ^ 2 / (c * Real.cosh r₂) ^ 2 ≤
      Real.cos θ₁ ^ 2 := by
    rw [div_le_iff₀ (pow_pos hcsh₂_pos 2)]
    have hle : (c * Real.cosh r₁) ^ 2 ≤ (c * Real.cosh r₂) ^ 2 :=
      pow_le_pow_left₀ (mul_pos hc (Real.cosh_pos r₁)).le (mul_le_mul_of_nonneg_left hc1.le hc.le) 2
    nlinarith [sq_nonneg (Real.cos θ₁)]
  have h_s1 : (c * Real.sinh r₁ * Real.sin θ₁) ^ 2 / (c * Real.sinh r₂) ^ 2 <
      Real.sin θ₁ ^ 2 := by
    rw [div_lt_iff₀ (pow_pos hssh₂_pos 2)]
    have hlt_mul : (c * Real.sinh r₁) ^ 2 < (c * Real.sinh r₂) ^ 2 :=
      pow_lt_pow_left₀ (mul_lt_mul_of_pos_left hs1 hc)
        (mul_pos hc (Real.sinh_pos_iff.mpr hr₁)).le two_ne_zero
    nlinarith [pow_pos hsin1 2]
  have hsum1 : (c * Real.cosh r₂ * Real.cos θ₂) ^ 2 / (c * Real.cosh r₂) ^ 2 +
      (c * Real.sinh r₂ * Real.sin θ₂) ^ 2 / (c * Real.sinh r₂) ^ 2 < 1 := by
    rw [← hx, ← hy]
    linarith [Real.cos_sq_add_sin_sq θ₁]
  have hsum2 : (c * Real.cosh r₂ * Real.cos θ₂) ^ 2 / (c * Real.cosh r₂) ^ 2 +
      (c * Real.sinh r₂ * Real.sin θ₂) ^ 2 / (c * Real.sinh r₂) ^ 2 = 1 := by
    field_simp [hc.ne', (Real.cosh_pos r₂).ne', (Real.sinh_pos_iff.mpr hr₂).ne']
    rw [← Real.cos_sq_add_sin_sq θ₂]
  linarith

/-- `ellipticCoordMap c` maps `openRectFinTwo 0 R 0 Real.pi` bijectively onto the open upper
half-ellipse `halfEllipseFinTwo (c * Real.cosh R) (c * Real.sinh R)` for `0 < c` and `0 < R`. -/
theorem bijOn_ellipticCoordMap_openRectFinTwo {c R : ℝ} (hc : 0 < c) (hR : 0 < R) :
    Set.BijOn (ellipticCoordMap c) (openRectFinTwo 0 R 0 Real.pi)
      (halfEllipseFinTwo (c * Real.cosh R) (c * Real.sinh R)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rw [mem_openRectFinTwo_iff] at hp
    rcases hp with ⟨⟨hr0, hrR⟩, ⟨hθ0, hθπ⟩⟩
    have hcosh_lt : Real.cosh (p 0) < Real.cosh R :=
      Real.cosh_lt_cosh.mpr (by rw [abs_of_pos hr0, abs_of_pos hR]; exact hrR)
    have hsinh_pos : 0 < Real.sinh (p 0) := Real.sinh_pos_iff.mpr hr0
    have hsinh_lt : Real.sinh (p 0) < Real.sinh R := Real.sinh_lt_sinh.mpr hrR
    have hsin_pos : 0 < Real.sin (p 1) := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
    have hcosh_ratio : (Real.cosh (p 0) / Real.cosh R) ^ 2 < 1 := by
      rw [div_pow, div_lt_one (pow_pos (Real.cosh_pos R) 2)]
      exact pow_lt_pow_left₀ hcosh_lt (Real.cosh_pos (p 0)).le two_ne_zero
    have hsinh_ratio : (Real.sinh (p 0) / Real.sinh R) ^ 2 < 1 := by
      rw [div_pow, div_lt_one (pow_pos (Real.sinh_pos_iff.mpr hR) 2)]
      exact pow_lt_pow_left₀ hsinh_lt hsinh_pos.le two_ne_zero
    rw [mem_halfEllipseFinTwo_iff]
    refine ⟨?_, by simp [mul_pos (mul_pos hc hsinh_pos) hsin_pos]⟩
    have hc_ne : c ≠ 0 := hc.ne'
    have h0 : ellipticCoordMap c p 0 / (c * Real.cosh R) =
        (Real.cosh (p 0) / Real.cosh R) * Real.cos (p 1) := by
      simp [ellipticCoordMap_apply]; field_simp [hc_ne]
    have h1 : ellipticCoordMap c p 1 / (c * Real.sinh R) =
        (Real.sinh (p 0) / Real.sinh R) * Real.sin (p 1) := by
      simp [ellipticCoordMap_apply]; field_simp [hc_ne]
    rw [h0, h1, mul_pow, mul_pow]
    have htrig := Real.cos_sq_add_sin_sq (p 1)
    by_cases hcos : Real.cos (p 1) = 0
    · simp only [hcos, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_add] at htrig ⊢
      rw [htrig, mul_one]
      exact hsinh_ratio
    · have hcos_pos : 0 < Real.cos (p 1) ^ 2 := sq_pos_of_ne_zero hcos
      have hterm1 : (Real.cosh (p 0) / Real.cosh R) ^ 2 * Real.cos (p 1) ^ 2 <
          Real.cos (p 1) ^ 2 := by nlinarith
      have hterm2 : (Real.sinh (p 0) / Real.sinh R) ^ 2 * Real.sin (p 1) ^ 2 ≤
          Real.sin (p 1) ^ 2 :=
        mul_le_of_le_one_left (sq_nonneg _) hsinh_ratio.le
      linarith
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [mem_openRectFinTwo_iff] at hp₁ hp₂
    have hx : c * Real.cosh (p₁ 0) * Real.cos (p₁ 1) = c * Real.cosh (p₂ 0) * Real.cos (p₂ 1) := by
      simpa [ellipticCoordMap_apply] using congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) heq
    have hy : c * Real.sinh (p₁ 0) * Real.sin (p₁ 1) = c * Real.sinh (p₂ 0) * Real.sin (p₂ 1) := by
      simpa [ellipticCoordMap_apply] using congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) heq
    have hr_eq : p₁ 0 = p₂ 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact elliptic_r_lt_absurd hc hp₁.1.1 hlt hp₁.2 hx hy
      · exact elliptic_r_lt_absurd hc hp₂.1.1 hlt hp₂.2 hx.symm hy.symm
    have hcos_eq : Real.cos (p₁ 1) = Real.cos (p₂ 1) := by
      have hne : c * Real.cosh (p₁ 0) ≠ 0 := (mul_pos hc (Real.cosh_pos _)).ne'
      rw [← hr_eq] at hx
      exact mul_left_cancel₀ hne (by linarith)
    have hθ_eq : p₁ 1 = p₂ 1 := Real.injOn_cos (Ioo_subset_Icc_self hp₁.2)
      (Ioo_subset_Icc_self hp₂.2) hcos_eq
    ext i
    fin_cases i
    · exact hr_eq
    · exact hθ_eq
  · intro q hq
    rw [mem_halfEllipseFinTwo_iff] at hq
    rcases hq with ⟨hq_ell, hq_pos⟩
    let x := q 0
    let y := q 1
    let r₀ := min (R / 2) (Real.arsinh (y / (2 * c)))
    have hr₀_pos : 0 < r₀ :=
      lt_min (half_pos hR) (Real.arsinh_pos_iff.mpr (div_pos hq_pos (by positivity)))
    have hr₀_lt_R : r₀ < R := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hR)
    let F : ℝ → ℝ := fun r ↦ (x / (c * Real.cosh r)) ^ 2 + (y / (c * Real.sinh r)) ^ 2
    have hF_cont : ContinuousOn F (Set.Icc r₀ R) := by
      refine ContinuousOn.add ?_ ?_
      · exact (ContinuousOn.div continuousOn_const
          (continuousOn_const.mul Real.continuous_cosh.continuousOn) fun r _ ↦
          (mul_pos hc (Real.cosh_pos r)).ne').pow 2
      · exact (ContinuousOn.div continuousOn_const
          (continuousOn_const.mul Real.continuous_sinh.continuousOn)
          fun (r : ℝ) (hr : r ∈ Set.Icc r₀ R) ↦
          (mul_pos hc (Real.sinh_pos_iff.mpr (lt_of_lt_of_le hr₀_pos hr.1))).ne').pow 2
    have hFr₀_gt : 1 < F r₀ := by
      have hsinh_le : Real.sinh r₀ ≤ y / (2 * c) := by
        have hmono :=
          Real.sinh_strictMono.monotone (min_le_right (R / 2) (Real.arsinh (y / (2 * c))))
        rwa [Real.sinh_arsinh] at hmono
      have hcsh_pos : 0 < c * Real.sinh r₀ := mul_pos hc (Real.sinh_pos_iff.mpr hr₀_pos)
      have hratio : 2 ≤ y / (c * Real.sinh r₀) := by
        rw [le_div_iff₀ hcsh_pos]
        have : c * Real.sinh r₀ ≤ c * (y / (2 * c)) := mul_le_mul_of_nonneg_left hsinh_le hc.le
        have heq : c * (y / (2 * c)) = y / 2 := by field_simp [hc.ne']
        linarith
      have hsq : 4 ≤ (y / (c * Real.sinh r₀)) ^ 2 := by nlinarith
      have hxsq : 0 ≤ (x / (c * Real.cosh r₀)) ^ 2 := sq_nonneg _
      dsimp [F]; linarith
    obtain ⟨r, hr_icc, hr_eq⟩ :=
      intermediate_value_Icc' hr₀_lt_R.le hF_cont ⟨hq_ell.le, hFr₀_gt.le⟩
    have hr_pos : 0 < r := lt_of_lt_of_le hr₀_pos hr_icc.1
    have hr_lt_R : r < R := by
      refine lt_of_le_of_ne hr_icc.2 fun h ↦ ?_
      rw [h] at hr_eq
      linarith
    have hcsh_r_pos : 0 < c * Real.cosh r := mul_pos hc (Real.cosh_pos r)
    have hssh_r_pos : 0 < c * Real.sinh r := mul_pos hc (Real.sinh_pos_iff.mpr hr_pos)
    have hy_div_pos : 0 < y / (c * Real.sinh r) := div_pos hq_pos hssh_r_pos
    have hx_abs_lt : |x / (c * Real.cosh r)| < 1 := by
      rw [← sq_lt_one_iff_abs_lt_one]
      have hy_sq_pos : 0 < (y / (c * Real.sinh r)) ^ 2 := pow_pos hy_div_pos 2
      dsimp [F] at hr_eq
      linarith
    have hx_bounds := abs_lt.mp hx_abs_lt
    let θ := Real.arccos (x / (c * Real.cosh r))
    have hθ_mem : θ ∈ Set.Ioo 0 Real.pi :=
      ⟨Real.arccos_pos.mpr hx_bounds.2, Real.arccos_lt_pi.mpr hx_bounds.1⟩
    have hcos_θ : Real.cos θ = x / (c * Real.cosh r) :=
      Real.cos_arccos hx_bounds.1.le hx_bounds.2.le
    have hsin_θ : Real.sin θ = y / (c * Real.sinh r) := by
      rw [Real.sin_arccos]
      have hsq_eq : 1 - (x / (c * Real.cosh r)) ^ 2 = (y / (c * Real.sinh r)) ^ 2 := by
        dsimp [F] at hr_eq; linarith
      rw [hsq_eq, Real.sqrt_sq hy_div_pos.le]
    refine ⟨!₂[r, θ], ?_, ?_⟩
    · rw [mem_openRectFinTwo_iff]
      exact ⟨⟨hr_pos, hr_lt_R⟩, hθ_mem⟩
    · ext i
      fin_cases i
      · simp [ellipticCoordMap_apply, hcos_θ]; field_simp [hcsh_r_pos.ne']; ring
      · simp [ellipticCoordMap_apply, hsin_θ]; field_simp [hssh_r_pos.ne']; ring

/-- **Half-ellipse separated Helmholtz solutions**: any `C²` function `u` on
`Ω = halfEllipseFinTwo (c * cosh R) (c * sinh R)` continuous on `closure Ω` whose pullback along
`ellipticCoordMap c` is a separated solution `v (r) * w (θ)` to
`v'' + (lam * c^2 * sinh^2 r + mu) v = 0`, `w'' + (lam * c^2 * sin^2 θ - mu) w = 0` with
`v 0 = v R = w 0 = w π = 0` solves the Dirichlet Helmholtz boundary value problem on `Ω`. -/
theorem elliptic_separated_helmholtz_solution
    {c R lam mu : ℝ} (hc : 0 < c) (hR : 0 < R)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {v w : ℝ → ℝ}
    (hu_cd : ContDiffOn ℝ 2 u (halfEllipseFinTwo (c * Real.cosh R) (c * Real.sinh R)))
    (hu_cont : ContinuousOn u (closure (halfEllipseFinTwo (c * Real.cosh R) (c * Real.sinh R))))
    (hv_cd : ContDiffOn ℝ 2 v (Set.Ioo 0 R)) (hv_cont : ContinuousOn v (Set.Icc 0 R))
    (hw_cd : ContDiffOn ℝ 2 w (Set.Ioo 0 Real.pi)) (hw_cont : ContinuousOn w (Set.Icc 0 Real.pi))
    (hode1 : ∀ r ∈ Set.Ioo 0 R,
      deriv (deriv v) r + (lam * c ^ 2 * Real.sinh r ^ 2 + mu) * v r = 0)
    (hode2 : ∀ θ ∈ Set.Ioo 0 Real.pi,
      deriv (deriv w) θ + (lam * c ^ 2 * Real.sin θ ^ 2 - mu) * w θ = 0)
    (hv0 : v 0 = 0) (hvR : v R = 0) (hw0 : w 0 = 0) (hwπ : w Real.pi = 0)
    (huv : ∀ p ∈ openRectFinTwo 0 R 0 Real.pi, u (ellipticCoordMap c p) = v (p 0) * w (p 1)) :
    (∀ x ∈ halfEllipseFinTwo (c * Real.cosh R) (c * Real.sinh R),
        Laplacian.laplacian u x + lam * u x = 0) ∧
      (∀ y ∈ frontier (halfEllipseFinTwo (c * Real.cosh R) (c * Real.sinh R)), u y = 0) := by
  let Ω := halfEllipseFinTwo (c * Real.cosh R) (c * Real.sinh R)
  have hbij := bijOn_ellipticCoordMap_openRectFinTwo hc hR
  have hΩ_eq : ellipticCoordMap c '' openRectFinTwo 0 R 0 Real.pi = Ω := hbij.image_eq
  have hΩ_open : IsOpen Ω := isOpen_halfEllipseFinTwo _ _
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := hbij.surjOn hx
    have hp_mem := (mem_openRectFinTwo_iff 0 R 0 Real.pi p).mp hp
    have hφ_cd : ContDiffAt ℝ 2 (ellipticCoordMap c) p := (contDiff_ellipticCoordMap c).contDiffAt
    have hu_at : ContDiffAt ℝ 2 u (ellipticCoordMap c p) := hu_cd.contDiffAt (hΩ_open.mem_nhds hx)
    have huv_nhds : ∀ᶠ q in 𝓝 p, u (ellipticCoordMap c q) = v (q 0) * w (q 1) :=
      Filter.eventually_of_mem ((isOpen_openRectFinTwo 0 R 0 Real.pi).mem_nhds hp) huv
    have hconf : ∀ᶠ q in 𝓝 p, pullbackMetricFinTwo (ellipticCoordMap c) q =
        (c ^ 2 * Real.sinh (q 0) ^ 2 + c ^ 2 * Real.sin (q 1) ^ 2) •
          (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
      Filter.Eventually.of_forall fun q ↦ by rw [pullbackMetricFinTwo_ellipticCoordMap, mul_add]
    have hpos : 0 < c ^ 2 * Real.sinh (p 0) ^ 2 + c ^ 2 * Real.sin (p 1) ^ 2 := by
      have hs : 0 < Real.sinh (p 0) := Real.sinh_pos_iff.mpr hp_mem.1.1
      have hsn : 0 < Real.sin (p 1) := Real.sin_pos_of_pos_of_lt_pi hp_mem.2.1 hp_mem.2.2
      positivity
    have hv_at : ContDiffAt ℝ 2 v (p 0) := hv_cd.contDiffAt (isOpen_Ioo.mem_nhds hp_mem.1)
    have hw_at : ContDiffAt ℝ 2 w (p 1) := hw_cd.contDiffAt (isOpen_Ioo.mem_nhds hp_mem.2)
    have h1 : deriv (deriv v) (p 0) + (lam * (c ^ 2 * Real.sinh (p 0) ^ 2) + mu) * v (p 0) = 0 := by
      simpa [mul_assoc] using hode1 (p 0) hp_mem.1
    have h2 : deriv (deriv w) (p 1) + (lam * (c ^ 2 * Real.sin (p 1) ^ 2) - mu) * w (p 1) = 0 := by
      simpa [mul_assoc] using hode2 (p 1) hp_mem.2
    exact separated_helmholtz_pullback_eq_zero
      (g₁ := fun r ↦ c ^ 2 * Real.sinh r ^ 2) (g₂ := fun θ ↦ c ^ 2 * Real.sin θ ^ 2) (mu := mu)
      hφ_cd hu_at huv_nhds hconf hpos hv_at hw_at h1 h2
  · have hΩ_img : ellipticCoordMap c '' openRectFinTwo 0 R 0 Real.pi =
        halfEllipseFinTwo (c * Real.cosh R) (c * Real.sinh R) := hbij.image_eq
    change ∀ y ∈ frontier (halfEllipseFinTwo (c * Real.cosh R) (c * Real.sinh R)), u y = 0
    rw [← hΩ_img] at hu_cont ⊢
    exact eq_zero_on_frontier_image_of_continuousOn
      (by rw [hΩ_img]; exact isOpen_halfEllipseFinTwo _ _)
      (contDiff_ellipticCoordMap c (n := 1)).continuous.continuousOn hu_cont hv_cont hw_cont huv
      hv0 hvR hw0 hwπ

/-- **Constructive existence of half-ellipse Helmholtz solutions**: given separated `C²` ODE
solutions `v, w` on `(0, R)` and `(0, π)` continuous up to the endpoints with
`v 0 = v R = w 0 = w π = 0`, there exists a `C²` function `u` on the open upper half-ellipse `Ω`,
continuous on `closure Ω`, satisfying `Δ u + lam * u = 0` on `Ω` and `u = 0` on `frontier Ω`. -/
theorem exists_elliptic_separated_helmholtz_solution
    {c R lam mu : ℝ} (hc : 0 < c) (hR : 0 < R)
    {v w : ℝ → ℝ}
    (hv_cd : ContDiffOn ℝ 2 v (Set.Ioo 0 R)) (hv_cont : ContinuousOn v (Set.Icc 0 R))
    (hw_cd : ContDiffOn ℝ 2 w (Set.Ioo 0 Real.pi)) (hw_cont : ContinuousOn w (Set.Icc 0 Real.pi))
    (hode1 : ∀ r ∈ Set.Ioo 0 R,
      deriv (deriv v) r + (lam * c ^ 2 * Real.sinh r ^ 2 + mu) * v r = 0)
    (hode2 : ∀ θ ∈ Set.Ioo 0 Real.pi,
      deriv (deriv w) θ + (lam * c ^ 2 * Real.sin θ ^ 2 - mu) * w θ = 0)
    (hv0 : v 0 = 0) (hvR : v R = 0) (hw0 : w 0 = 0) (hwπ : w Real.pi = 0) :
    ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiffOn ℝ 2 u (halfEllipseFinTwo (c * Real.cosh R) (c * Real.sinh R)) ∧
      ContinuousOn u (closure (halfEllipseFinTwo (c * Real.cosh R) (c * Real.sinh R))) ∧
      (∀ p ∈ openRectFinTwo 0 R 0 Real.pi, u (ellipticCoordMap c p) = v (p 0) * w (p 1)) ∧
      (∀ x ∈ halfEllipseFinTwo (c * Real.cosh R) (c * Real.sinh R),
        Laplacian.laplacian u x + lam * u x = 0) ∧
      (∀ y ∈ frontier (halfEllipseFinTwo (c * Real.cosh R) (c * Real.sinh R)), u y = 0) := by
  classical
  let Rset := openRectFinTwo 0 R 0 Real.pi
  let Ω := halfEllipseFinTwo (c * Real.cosh R) (c * Real.sinh R)
  have hbij := bijOn_ellipticCoordMap_openRectFinTwo hc hR
  have hΩ_open : IsOpen Ω := isOpen_halfEllipseFinTwo _ _
  let inv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ if hx : x ∈ Ω then Classical.choose (hbij.surjOn hx) else 0
  have hinv_mem : ∀ x ∈ Ω, inv x ∈ Rset := fun x hx ↦ by
    dsimp only [inv]; split_ifs
    exact (Classical.choose_spec (hbij.surjOn hx)).1
  have hinv_eq : ∀ x ∈ Ω, ellipticCoordMap c (inv x) = x := fun x hx ↦ by
    dsimp only [inv]; split_ifs
    exact (Classical.choose_spec (hbij.surjOn hx)).2
  have hinv_left : ∀ p ∈ Rset, inv (ellipticCoordMap c p) = p := fun p hp ↦
    hbij.injOn (hinv_mem _ (hbij.mapsTo hp)) hp (hinv_eq _ (hbij.mapsTo hp))
  let u : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ if x ∈ Ω then v (inv x 0) * w (inv x 1) else 0
  have huv : ∀ p ∈ Rset, u (ellipticCoordMap c p) = v (p 0) * w (p 1) := fun p hp ↦ by
    dsimp only [u]; split_ifs
    · rw [hinv_left p hp]
    · exact absurd (hbij.mapsTo hp) (by assumption)
  have hu_cd : ContDiffOn ℝ 2 u Ω := by
    intro x hx
    let p := inv x
    have hp : p ∈ Rset := hinv_mem x hx
    have hp_mem := (mem_openRectFinTwo_iff 0 R 0 Real.pi p).mp hp
    have hpx : ellipticCoordMap c p = x := hinv_eq x hx
    let J := jacobianFinTwo (ellipticCoordMap c) p
    have hJdet_pos : 0 < J.det := by
      rw [det_jacobianFinTwo_ellipticCoordMap]
      have hs : 0 < Real.sinh (p 0) := Real.sinh_pos_iff.mpr hp_mem.1.1
      have hsn : 0 < Real.sin (p 1) := Real.sin_pos_of_pos_of_lt_pi hp_mem.2.1 hp_mem.2.2
      positivity
    have hJunit : IsUnit J.det := isUnit_iff_ne_zero.mpr hJdet_pos.ne'
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fderiv ℝ (ellipticCoordMap c) p
    let M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (J⁻¹).toEuclideanLin.toContinuousLinearMap
    have hL_eq : ∀ z, L z = J.toEuclideanLin z := fun z ↦
      (toEuclideanLin_jacobianFinTwo (ellipticCoordMap c) p z).symm
    let e' : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearEquiv.equivOfInverse L M
        (fun z ↦ by
          rw [hL_eq]
          simp only [M, LinearMap.coe_toContinuousLinearMap',
            ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
            Matrix.nonsing_inv_mul J hJunit, Matrix.toLpLin_one, LinearMap.id_apply])
        (fun z ↦ by
          rw [hL_eq]
          simp only [M, LinearMap.coe_toContinuousLinearMap',
            ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
            Matrix.mul_nonsing_inv J hJunit, Matrix.toLpLin_one, LinearMap.id_apply])
    have hφ_cd : ContDiffAt ℝ 2 (ellipticCoordMap c) p := (contDiff_ellipticCoordMap c).contDiffAt
    have he'_fderiv : HasFDerivAt (ellipticCoordMap c) (e' : _ →L[ℝ] _) p :=
      (hφ_cd.differentiableAt (by norm_num)).hasFDerivAt
    have hstrict : HasStrictFDerivAt (ellipticCoordMap c) (e' : _ →L[ℝ] _) p :=
      hφ_cd.hasStrictFDerivAt he'_fderiv (by norm_num)
    let ψ := hφ_cd.toOpenPartialHomeomorph (ellipticCoordMap c) he'_fderiv (by norm_num)
    have hψ_tgt : x ∈ ψ.target := by
      rw [← hpx]
      exact hφ_cd.image_mem_toOpenPartialHomeomorph_target he'_fderiv (by norm_num)
    have hψ_symm : ψ.symm x = p := by
      rw [← hpx]
      exact hφ_cd.localInverse_apply_image he'_fderiv (by norm_num)
    have hψ_cd : ContDiffAt ℝ 2 ψ.symm x := by
      rw [← hpx]
      exact hφ_cd.to_localInverse he'_fderiv (by norm_num)
    have hprod_at : ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin 2) ↦ v (q 0) * w (q 1)) p :=
      ((hv_cd.contDiffAt (isOpen_Ioo.mem_nhds hp_mem.1)).comp p
          (coordProj 0).contDiff.contDiffAt).mul
        ((hw_cd.contDiffAt (isOpen_Ioo.mem_nhds hp_mem.2)).comp p
          (coordProj 1).contDiff.contDiffAt)
    have hcomp_at : ContDiffAt ℝ 2 (fun y ↦ v ((ψ.symm y) 0) * w ((ψ.symm y) 1)) x := by
      rw [← hψ_symm] at hprod_at
      exact hprod_at.comp x hψ_cd
    have hev_eq : u =ᶠ[𝓝 x] fun y ↦ v ((ψ.symm y) 0) * w ((ψ.symm y) 1) := by
      have hsrc_mem : ψ.symm ⁻¹' Rset ∈ 𝓝 x :=
        (ψ.continuousOn_symm.continuousAt (ψ.open_target.mem_nhds hψ_tgt)).preimage_mem_nhds
          (by rw [hψ_symm]; exact (isOpen_openRectFinTwo 0 R 0 Real.pi).mem_nhds hp)
      have htgt_mem : ψ.target ∈ 𝓝 x := ψ.open_target.mem_nhds hψ_tgt
      have hΩ_mem : Ω ∈ 𝓝 x := hΩ_open.mem_nhds hx
      filter_upwards [hsrc_mem, htgt_mem, hΩ_mem] with y hyR hyT hyΩ
      have hy_right : ellipticCoordMap c (ψ.symm y) = y := ψ.right_inv hyT
      have hinv_y : inv y = ψ.symm y := by
        simpa [hinv_left (ψ.symm y) hyR] using congrArg inv hy_right.symm
      simp only [u, hyΩ, ↓reduceIte, hinv_y]
    exact (hcomp_at.congr_of_eventuallyEq hev_eq).contDiffWithinAt
  have hu_cont : ContinuousOn u (closure Ω) := by
    intro y hy
    by_cases hyΩ : y ∈ Ω
    · exact ((hu_cd.contDiffAt (hΩ_open.mem_nhds hyΩ)).continuousAt).continuousWithinAt
    · have hy_u : u y = 0 := by simp [u, hyΩ]
      have hK := isCompact_closure_openRectFinTwo 0 R 0 Real.pi
      have hsub_icc : closure Rset ⊆
          {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc 0 R ∧ p 1 ∈ Set.Icc 0 Real.pi} :=
        closure_minimal
          (fun p hp ↦
            ⟨Ioo_subset_Icc_self ((mem_openRectFinTwo_iff 0 R 0 Real.pi p).mp hp).1,
              Ioo_subset_Icc_self ((mem_openRectFinTwo_iff 0 R 0 Real.pi p).mp hp).2⟩)
          ((isClosed_Icc.preimage (coordProj 0).continuous).inter
            (isClosed_Icc.preimage (coordProj 1).continuous))
      have hprod_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ v (p 0) * w (p 1))
          (closure Rset) :=
        (hv_cont.comp (coordProj 0).continuous.continuousOn fun p hp ↦ (hsub_icc hp).1).mul
          (hw_cont.comp (coordProj 1).continuous.continuousOn fun p hp ↦ (hsub_icc hp).2)
      rw [ContinuousWithinAt, hy_u, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have hK_zero : ∀ p ∈ frontier Rset, v (p 0) * w (p 1) = 0 :=
        prod_mul_eq_zero_on_frontier_openRectFinTwo hv0 hvR hw0 hwπ
      have hopen_pre : ∃ δ > 0, ∀ z ∈ closure Rset, dist (ellipticCoordMap c z) y < δ →
          |v (z 0) * w (z 1)| < ε := by
        by_contra hno
        push Not at hno
        have hseq : ∀ n : ℕ, ∃ z ∈ closure Rset,
            dist (ellipticCoordMap c z) y < 1 / ((n : ℝ) + 1) ∧ ε ≤ |v (z 0) * w (z 1)| :=
          fun n ↦ hno (1 / ((n : ℝ) + 1)) (by positivity)
        choose z hz_cl hz_dist hz_ge using hseq
        obtain ⟨q, hq_cl, φ_sub, hφ_strict, hz_tend⟩ := hK.tendsto_subseq hz_cl
        have hφ_lim : Tendsto (fun k ↦ ellipticCoordMap c (z (φ_sub k))) atTop (𝓝 y) := by
          rw [Metric.tendsto_nhds]
          intro η hη
          obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
          filter_upwards [Filter.eventually_ge_atTop N] with k hk
          have hle : (N : ℝ) + 1 ≤ (φ_sub k : ℝ) + 1 := by
            exact_mod_cast Nat.succ_le_succ (hk.trans (hφ_strict.id_le k))
          have hdiv : 1 / ((φ_sub k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) hle
          exact (hz_dist (φ_sub k)).trans (hdiv.trans_lt hN)
        have hφ_cont : Tendsto (fun k ↦ ellipticCoordMap c (z (φ_sub k))) atTop
            (𝓝 (ellipticCoordMap c q)) :=
          ((contDiff_ellipticCoordMap c (n := 1)).continuous.continuousAt).tendsto.comp hz_tend
        have hqy : ellipticCoordMap c q = y := tendsto_nhds_unique hφ_cont hφ_lim
        have hq_not_R : q ∉ Rset := fun hqR ↦ hyΩ (hqy ▸ hbij.mapsTo hqR)
        have hq_fr : q ∈ frontier Rset := by
          rw [(isOpen_openRectFinTwo 0 R 0 Real.pi).frontier_eq]
          exact ⟨hq_cl, hq_not_R⟩
        have hval0 : v (q 0) * w (q 1) = 0 := hK_zero q hq_fr
        have hprod_lim : Tendsto (fun k ↦ |v ((z (φ_sub k)) 0) * w ((z (φ_sub k)) 1)|) atTop
            (𝓝 |v (q 0) * w (q 1)|) :=
          ((hprod_cont q hq_cl).abs).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz_tend
              (Filter.Eventually.of_forall fun k ↦ hz_cl (φ_sub k)))
        rw [hval0, abs_zero] at hprod_lim
        have hge_lim : ε ≤ 0 :=
          ge_of_tendsto hprod_lim (Filter.Eventually.of_forall fun k ↦ hz_ge _)
        linarith
      obtain ⟨δ, hδ, hδ_prop⟩ := hopen_pre
      refine ⟨δ, hδ, fun x _ hx_dist ↦ ?_⟩
      by_cases hxΩ : x ∈ Ω
      · have hx_eq : u x = v (inv x 0) * w (inv x 1) := by simp [u, hxΩ]
        rw [Real.dist_eq, sub_zero, hx_eq]
        refine hδ_prop (inv x) (subset_closure (hinv_mem x hxΩ)) ?_
        simpa [hinv_eq x hxΩ] using hx_dist
      · simp [u, hxΩ, hε]
  obtain ⟨hsol, hbd⟩ := elliptic_separated_helmholtz_solution hc hR hu_cd hu_cont hv_cd hv_cont
    hw_cd hw_cont hode1 hode2 hv0 hvR hw0 hwπ huv
  exact ⟨u, hu_cd, hu_cont, huv, hsol, hbd⟩

end ConformalExamples

/-! ### 2. Weight-Splitting Disproofs and Sharp Repair (`main.tex:612`) -/

section WeightSplittingRepair

/-- On `(-1, 1) × (0, 1)`, the conformal metric terms `g₁ x = 4 * x ^ 2` and `g₂ y = 4 * y ^ 2` of
`exampleOneMap` satisfy `0 < g₁ x + g₂ y` everywhere. -/
theorem exampleOne_pos_on_rect :
    ∀ x ∈ Set.Ioo (-1 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1, 0 < 4 * x ^ 2 + 4 * y ^ 2 := by
  intro x _ y hy
  have hy_pos : 0 < y := hy.1
  have hx_nonneg : 0 ≤ 4 * x ^ 2 := by positivity
  have hy_sq_pos : 0 < 4 * y ^ 2 := by positivity
  linarith

/-- `exampleOneMap` is injective on the open rectangle `openRectFinTwo (-1) 1 0 1`. -/
theorem injOn_exampleOneMap_openRectFinTwo :
    Set.InjOn exampleOneMap (openRectFinTwo (-1) 1 0 1) := by
  intro p hp q hq heq
  have hp1 : 0 < p 1 := ((mem_openRectFinTwo_iff (-1) 1 0 1 p).mp hp).2.1
  have hq1 : 0 < q 1 := ((mem_openRectFinTwo_iff (-1) 1 0 1 q).mp hq).2.1
  have hsq : (euclideanFinTwoEquivComplex p) ^ 2 = (euclideanFinTwoEquivComplex q) ^ 2 := by
    rw [← euclideanFinTwoEquivComplex_exampleOneMap,
      ← euclideanFinTwoEquivComplex_exampleOneMap, heq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact euclideanFinTwoEquivComplex.injective h
  · exfalso
    have him : (euclideanFinTwoEquivComplex p).im = (-(euclideanFinTwoEquivComplex q)).im :=
      congrArg Complex.im h
    simp only [euclideanFinTwoEquivComplex_apply, Complex.neg_im] at him
    linarith

/-- On `openRectFinTwo (-1) 1 0 1`, `exampleOneMap` has strictly positive Jacobian determinant
`4 * (p 0 ^ 2 + p 1 ^ 2) > 0` at every point. -/
theorem det_jacobianFinTwo_exampleOneMap_pos {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ openRectFinTwo (-1) 1 0 1) :
    0 < (jacobianFinTwo exampleOneMap p).det := by
  have hp_mem := (mem_openRectFinTwo_iff (-1) 1 0 1 p).mp hp
  rw [jacobianFinTwo_exampleOneMap, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.isValue]
  norm_num
  nlinarith [exampleOne_pos_on_rect (p 0) hp_mem.1 (p 1) hp_mem.2]

/-- On `R = openRectFinTwo (-1) 1 0 1`, `exampleOneMap` is a `C^∞` diffeomorphism onto an open
planar domain `U ⊆ EuclideanSpace ℝ (Fin 2)` with smooth inverse `ψ` on `U`. -/
theorem exampleOneMap_diffeo_on_openRectFinTwo :
    let R := openRectFinTwo (-1) 1 0 1
    let U := exampleOneMap '' R
    IsOpen U ∧ Set.BijOn exampleOneMap R U ∧ ContDiffOn ℝ ∞ exampleOneMap R ∧
      ∃ ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
        ContDiffOn ℝ ∞ ψ U ∧ (∀ p ∈ R, ψ (exampleOneMap p) = p) ∧
          (∀ q ∈ U, ψ q ∈ R ∧ exampleOneMap (ψ q) = q) := by
  classical
  intro R U
  have hbij : Set.BijOn exampleOneMap R U := injOn_exampleOneMap_openRectFinTwo.bijOn_image
  have hlocal : ∀ p ∈ R, ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)), p ∈ φ.source ∧ exampleOneMap p ∈ φ.target ∧
        (∀ x, φ x = exampleOneMap x) ∧ ContDiffAt ℝ ∞ φ.symm (exampleOneMap p) := by
    intro p hp
    let J := jacobianFinTwo exampleOneMap p
    have hJunit : IsUnit J.det :=
      isUnit_iff_ne_zero.mpr (det_jacobianFinTwo_exampleOneMap_pos hp).ne'
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fderiv ℝ exampleOneMap p
    let M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (J⁻¹).toEuclideanLin.toContinuousLinearMap
    have hL_eq : ∀ z, L z = J.toEuclideanLin z := fun z ↦
      (toEuclideanLin_jacobianFinTwo exampleOneMap p z).symm
    let e' : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearEquiv.equivOfInverse L M
        (fun z ↦ by
          rw [hL_eq]
          simp only [M, LinearMap.coe_toContinuousLinearMap', ← LinearMap.comp_apply,
            ← Matrix.toLpLin_mul_same, Matrix.nonsing_inv_mul J hJunit, Matrix.toLpLin_one,
            LinearMap.id_apply])
        (fun z ↦ by
          rw [hL_eq]
          simp only [M, LinearMap.coe_toContinuousLinearMap', ← LinearMap.comp_apply,
            ← Matrix.toLpLin_mul_same, Matrix.mul_nonsing_inv J hJunit, Matrix.toLpLin_one,
            LinearMap.id_apply])
    have hcd : ContDiffAt ℝ ∞ exampleOneMap p := contDiff_exampleOneMap.contDiffAt
    have hfderiv : HasFDerivAt exampleOneMap (e' : _ →L[ℝ] _) p :=
      (hcd.differentiableAt (by simp)).hasFDerivAt
    let φ := hcd.toOpenPartialHomeomorph exampleOneMap hfderiv (by simp)
    exact ⟨φ, hcd.mem_toOpenPartialHomeomorph_source hfderiv (by simp),
      hcd.image_mem_toOpenPartialHomeomorph_target hfderiv (by simp),
      fun x ↦ rfl, hcd.to_localInverse hfderiv (by simp)⟩
  have hU_open : IsOpen U := isOpen_iff_mem_nhds.mpr fun q hq ↦ by
    obtain ⟨p, hp, rfl⟩ := hq
    obtain ⟨φ, hp_src, hp_tgt, hφ_eq, _⟩ := hlocal p hp
    have hsrc_mem : φ.symm ⁻¹' (R ∩ φ.source) ∈ 𝓝 (exampleOneMap p) :=
      (φ.continuousOn_symm.continuousAt (φ.open_target.mem_nhds hp_tgt)).preimage_mem_nhds
        (by
          have hsymm_p : φ.symm (exampleOneMap p) = p := by
            rw [← hφ_eq p]; exact φ.left_inv hp_src
          rw [hsymm_p]
          exact ((isOpen_openRectFinTwo (-1) 1 0 1).inter φ.open_source).mem_nhds ⟨hp, hp_src⟩)
    filter_upwards [hsrc_mem, φ.open_target.mem_nhds hp_tgt] with y hyR hyT
    refine ⟨φ.symm y, hyR.1, ?_⟩
    simpa only [hφ_eq] using φ.right_inv hyT
  let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun q ↦ if hq : q ∈ U then Classical.choose (hbij.surjOn hq) else 0
  have hψ_mem : ∀ q ∈ U, ψ q ∈ R ∧ exampleOneMap (ψ q) = q := fun q hq ↦ by
    dsimp only [ψ]; split_ifs
    exact Classical.choose_spec (hbij.surjOn hq)
  have hψ_left : ∀ p ∈ R, ψ (exampleOneMap p) = p := fun p hp ↦
    hbij.injOn (hψ_mem _ (hbij.mapsTo hp)).1 hp (hψ_mem _ (hbij.mapsTo hp)).2
  have hψ_cd : ContDiffOn ℝ ∞ ψ U := fun q hq ↦ by
    let p := ψ q
    have hp : p ∈ R := (hψ_mem q hq).1
    have hpq : exampleOneMap p = q := (hψ_mem q hq).2
    obtain ⟨φ, hp_src, hp_tgt, hφ_eq, hφ_cd⟩ := hlocal p hp
    rw [hpq] at hp_tgt hφ_cd
    have hsrc_mem : φ.symm ⁻¹' R ∈ 𝓝 q :=
      (φ.continuousOn_symm.continuousAt (φ.open_target.mem_nhds hp_tgt)).preimage_mem_nhds
        (by
          have hsymm_p : φ.symm q = p := by
            rw [← hpq, ← hφ_eq p]; exact φ.left_inv hp_src
          rw [hsymm_p]; exact (isOpen_openRectFinTwo (-1) 1 0 1).mem_nhds hp)
    have hev : ψ =ᶠ[𝓝 q] φ.symm := by
      filter_upwards [hsrc_mem, φ.open_target.mem_nhds hp_tgt] with y hyR hyT
      have hy_eq : exampleOneMap (φ.symm y) = y := by simpa only [hφ_eq] using φ.right_inv hyT
      rw [← hy_eq, hψ_left (φ.symm y) hyR, hy_eq]
    exact (hφ_cd.congr_of_eventuallyEq hev).contDiffWithinAt
  exact ⟨hU_open, hbij, contDiff_exampleOneMap.contDiffOn, ψ, hψ_cd, hψ_left, hψ_mem⟩

/-- **Non-existence of a positive constant shift on `(-1, 1) × (0, 1)`**: even though
`4 * x ^ 2 + 4 * y ^ 2 > 0` on `(-1, 1) × (0, 1)`, no constant shift `c : ℝ` makes
`4 * x ^ 2 + c > 0` on `(-1, 1)` and `4 * y ^ 2 - c > 0` on `(0, 1)`. -/
theorem not_exists_shift_pos_exampleOne :
    ¬ ∃ c : ℝ,
      (∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < 4 * x ^ 2 + c) ∧
      (∀ y ∈ Set.Ioo (0 : ℝ) 1, 0 < 4 * y ^ 2 - c) := by
  rintro ⟨c, hc1, hc2⟩
  have hc_pos : 0 < c := by
    have h0 := hc1 0 (by constructor <;> norm_num)
    simpa using h0
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / Real.sqrt c + 1)
  have hN_pos : (0 : ℝ) < N := by
    have : 0 ≤ 2 / Real.sqrt c := by positivity
    linarith
  have hN_gt_one : (1 : ℝ) < N := by
    have : 0 ≤ 2 / Real.sqrt c := by positivity
    linarith
  let y : ℝ := 1 / (N : ℝ)
  have hy_mem : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨by positivity, (div_lt_one hN_pos).mpr hN_gt_one⟩
  have hsqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
  have h_le : y < Real.sqrt c / 2 := by
    dsimp [y]
    rw [div_lt_div_iff₀ hN_pos two_pos]
    have h1 : 2 / Real.sqrt c < N := by linarith
    rw [div_lt_iff₀ hsqrt_pos] at h1
    linarith
  have hy_sq : 4 * y ^ 2 < c := by
    have hpow : y ^ 2 < (Real.sqrt c / 2) ^ 2 := pow_lt_pow_left₀ h_le (by positivity) two_ne_zero
    rw [div_pow, div_pow, Real.sq_sqrt hc_pos.le] at hpow
    have hy_eq : y ^ 2 = 1 ^ 2 / (N : ℝ) ^ 2 := by dsimp [y]; rw [div_pow]
    linarith
  have hneg := hc2 y hy_mem
  linarith

/-- **Non-existence of any positive additive splitting on `(-1, 1) × (0, 1)`**: no functions
`h₁, h₂` with `h₁ x + h₂ y = 4 * x ^ 2 + 4 * y ^ 2` on `(-1, 1) × (0, 1)` can satisfy `h₁ > 0` on
`(-1, 1)` and `h₂ > 0` on `(0, 1)`. -/
theorem not_exists_pos_splitting_exampleOne :
    ¬ ∃ h₁ h₂ : ℝ → ℝ,
      (∀ x ∈ Set.Ioo (-1 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1,
        h₁ x + h₂ y = 4 * x ^ 2 + 4 * y ^ 2) ∧
      (∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < h₁ x) ∧
      (∀ y ∈ Set.Ioo (0 : ℝ) 1, 0 < h₂ y) := by
  rintro ⟨h₁, h₂, hsum, hh1, hh2⟩
  apply not_exists_shift_pos_exampleOne
  have hy0 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hx0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  let c : ℝ := 4 * (1 / 2 : ℝ) ^ 2 - h₂ (1 / 2)
  refine ⟨c, ?_, ?_⟩
  · intro x hx
    have h := hsum x hx (1 / 2) hy0
    have hval : 4 * x ^ 2 + c = h₁ x := by dsimp [c]; linarith
    rw [hval]
    exact hh1 x hx
  · intro y hy
    have hxy := hsum 0 hx0 y hy
    have h0y0 := hsum 0 hx0 (1 / 2) hy0
    have hval : 4 * y ^ 2 - c = h₂ y := by dsimp [c]; linarith
    rw [hval]
    exact hh2 y hy

/-- **Positive additive shift under uniform positivity**: if `g₁ x + g₂ y ≥ δ > 0` uniformly on
`S₁ × S₂`, `S₁` is nonempty, and `g₁ '' S₁` is bounded below, then there exists a constant shift
`c : ℝ` making both `g₁ x + c ≥ δ / 2 > 0` on `S₁` and `g₂ y - c ≥ δ / 2 > 0` on `S₂`. -/
theorem exists_shift_pos_of_uniform_pos {S₁ S₂ : Set ℝ} {g₁ g₂ : ℝ → ℝ} {δ : ℝ}
    (hS₁ : S₁.Nonempty) (hbdd : BddBelow (g₁ '' S₁)) (hδ : 0 < δ)
    (hsum : ∀ x ∈ S₁, ∀ y ∈ S₂, δ ≤ g₁ x + g₂ y) :
    ∃ c : ℝ,
      (∀ x ∈ S₁, δ / 2 ≤ g₁ x + c ∧ 0 < g₁ x + c) ∧
      (∀ y ∈ S₂, δ / 2 ≤ g₂ y - c ∧ 0 < g₂ y - c) := by
  let m₁ := sInf (g₁ '' S₁)
  have hhalf : 0 < δ / 2 := half_pos hδ
  refine ⟨δ / 2 - m₁, ?_, ?_⟩
  · intro x hx
    have hm : m₁ ≤ g₁ x := csInf_le hbdd (mem_image_of_mem g₁ hx)
    exact ⟨by linarith, by linarith⟩
  · intro y hy
    have hlb : δ - g₂ y ≤ m₁ := by
      refine le_csInf (hS₁.image g₁) ?_
      rintro _ ⟨x, hx, rfl⟩
      linarith [hsum x hx y hy]
    exact ⟨by linarith, by linarith⟩

end WeightSplittingRepair

/-! ### 3. Finite-Difference Discretization and Right-Definiteness -/

section FiniteDifferenceDiscretization

/-- Algebraic equivalence between the first two-parameter pencil equation
`(D₁ + lam • (-diagonal g₁) + mu • (-1)) *ᵥ v = 0` and the discretized separated ODE
`-(D₁ *ᵥ v) i + (lam * g₁ i + mu) * v i = 0`. -/
theorem finiteDiff_left_mulVec_eq_zero_iff (n : ℕ) (hx : ℝ) (g₁ : Fin n → ℝ)
    (lam mu : ℝ) (v : Fin n → ℝ) :
    (dirichletLaplacian1D n hx + lam • (-diagonal g₁) + mu • (-1)) *ᵥ v = 0 ↔
      ∀ i : Fin n, -(dirichletLaplacian1D n hx *ᵥ v) i + (lam * g₁ i + mu) * v i = 0 := by
  simp only [funext_iff, Pi.zero_apply, add_mulVec, smul_mulVec, neg_mulVec, one_mulVec,
    Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, mulVec_diagonal]
  refine forall_congr' fun i ↦ ?_
  constructor <;> intro h <;> linarith

/-- Algebraic equivalence between the second two-parameter pencil equation
`(D₂ + lam • (-diagonal g₂) + mu • 1) *ᵥ w = 0` and the discretized separated ODE
`-(D₂ *ᵥ w) j + (lam * g₂ j - mu) * w j = 0`. -/
theorem finiteDiff_right_mulVec_eq_zero_iff (m : ℕ) (hy : ℝ) (g₂ : Fin m → ℝ)
    (lam mu : ℝ) (w : Fin m → ℝ) :
    (dirichletLaplacian1D m hy + lam • (-diagonal g₂) + mu • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ w =
        0 ↔
      ∀ j : Fin m, -(dirichletLaplacian1D m hy *ᵥ w) j + (lam * g₂ j - mu) * w j = 0 := by
  simp only [funext_iff, Pi.zero_apply, add_mulVec, smul_mulVec, neg_mulVec, one_mulVec,
    Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, mulVec_diagonal]
  refine forall_congr' fun j ↦ ?_
  constructor <;> intro h <;> linarith

/-- Exact Kronecker determinant metric identity for the finite-difference Helmholtz pencil:
`(-1) ⊗ₖ (-diagonal g₂) - (-diagonal g₁) ⊗ₖ 1 = diagonal (fun ij ↦ g₁ ij.1 + g₂ ij.2)`. -/
theorem finiteDiff_kronecker_metric_eq (n m : ℕ) (g₁ : Fin n → ℝ) (g₂ : Fin m → ℝ) :
    (-1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ (-diagonal g₂) -
        (-diagonal g₁) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ) =
      diagonal (fun ij : Fin n × Fin m ↦ g₁ ij.1 + g₂ ij.2) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2]; ring

/-- **Right-definiteness of the finite-difference separated Helmholtz problem**: for any mesh
spacings `hx, hy` and weights `g₁, g₂` satisfying `∀ i j, 0 < g₁ i + g₂ j`, the finite-difference
two-parameter matrix tuple is right definite. -/
theorem finiteDiff_helmholtz_isRightDefinite (n m : ℕ) (hx hy : ℝ)
    {g₁ : Fin n → ℝ} {g₂ : Fin m → ℝ} (hpos : ∀ i j, 0 < g₁ i + g₂ j) :
    IsRightDefinite
      (dirichletLaplacian1D n hx) (-diagonal g₁) (-1)
      (dirichletLaplacian1D m hy) (-diagonal g₂) 1 :=
  { isHermitian_A₁ := isHermitian_iff_isSymm.mpr (isSymm_dirichletLaplacian1D n hx)
    isHermitian_B₁ := isHermitian_iff_isSymm.mpr (isSymm_diagonal g₁).neg
    isHermitian_A₂ := isHermitian_iff_isSymm.mpr (isSymm_dirichletLaplacian1D m hy)
    isHermitian_B₂ := isHermitian_iff_isSymm.mpr (isSymm_diagonal g₂).neg
    posDef_neg_C₁ := by simpa only [neg_neg] using (Matrix.PosDef.one (n := Fin n) (R := ℝ))
    posDef_C₂ := Matrix.PosDef.one (n := Fin m) (R := ℝ)
    posDef_kronecker := by
      rw [finiteDiff_kronecker_metric_eq]
      exact Matrix.PosDef.diagonal fun ij ↦ hpos ij.1 ij.2 }

/-- Combined positive-definiteness of the 1D Dirichlet Laplacians and right-definiteness of the
two-parameter finite-difference Helmholtz pencil whenever `hx ≠ 0`, `hy ≠ 0`, and
`∀ i j, 0 < g₁ i + g₂ j`. -/
theorem finiteDiff_helmholtz_posDef_and_isRightDefinite (n m : ℕ) {hx hy : ℝ}
    (hhx : hx ≠ 0) (hhy : hy ≠ 0) {g₁ : Fin n → ℝ} {g₂ : Fin m → ℝ}
    (hpos : ∀ i j, 0 < g₁ i + g₂ j) :
    (dirichletLaplacian1D n hx).PosDef ∧
      (dirichletLaplacian1D m hy).PosDef ∧
      IsRightDefinite
        (dirichletLaplacian1D n hx) (-diagonal g₁) (-1)
        (dirichletLaplacian1D m hy) (-diagonal g₂) 1 :=
  ⟨posDef_dirichletLaplacian1D n hhx, posDef_dirichletLaplacian1D m hhy,
    finiteDiff_helmholtz_isRightDefinite n m hx hy hpos⟩

/-- Interior radial grid coordinate `(i + 1) * R / (n + 1)` for `i : Fin n`. -/
def ellipticGridRadial (n : ℕ) (R : ℝ) (i : Fin n) : ℝ :=
  ((i.1 : ℝ) + 1) * (R / ((n : ℝ) + 1))

/-- Definitional expansion of `ellipticGridRadial`. -/
theorem ellipticGridRadial_def (n : ℕ) (R : ℝ) (i : Fin n) :
    ellipticGridRadial n R i = ((i.1 : ℝ) + 1) * (R / ((n : ℝ) + 1)) :=
  rfl

/-- Evaluation of `ellipticGridRadial`. -/
@[simp, grind =]
theorem ellipticGridRadial_apply (n : ℕ) (R : ℝ) (i : Fin n) :
    ellipticGridRadial n R i = ((i.1 : ℝ) + 1) * (R / ((n : ℝ) + 1)) :=
  rfl

/-- Interior angular grid coordinate `(j + 1) * π / (m + 1)` for `j : Fin m`. -/
def ellipticGridAngle (m : ℕ) (j : Fin m) : ℝ :=
  ((j.1 : ℝ) + 1) * (Real.pi / ((m : ℝ) + 1))

/-- Definitional expansion of `ellipticGridAngle`. -/
theorem ellipticGridAngle_def (m : ℕ) (j : Fin m) :
    ellipticGridAngle m j = ((j.1 : ℝ) + 1) * (Real.pi / ((m : ℝ) + 1)) :=
  rfl

/-- Evaluation of `ellipticGridAngle`. -/
@[simp, grind =]
theorem ellipticGridAngle_apply (m : ℕ) (j : Fin m) :
    ellipticGridAngle m j = ((j.1 : ℝ) + 1) * (Real.pi / ((m : ℝ) + 1)) :=
  rfl

/-- **Right-definiteness of discretized elliptic coordinates**: on every interior finite-difference
grid `(n, m)` with `0 < c`, `0 < R`, `hx ≠ 0`, `hy ≠ 0`, the discretized elliptic weights
`c^2 sinh^2(rᵢ)` and `c^2 sin^2(θⱼ)` yield positive-definite Dirichlet Laplacians and a
right-definite two-parameter eigenvalue problem. -/
theorem ellipticFiniteDiff_isRightDefinite (n m : ℕ) {c R hx hy : ℝ}
    (hc : 0 < c) (hR : 0 < R) (hhx : hx ≠ 0) (hhy : hy ≠ 0) :
    let g₁ : Fin n → ℝ := fun i ↦ c ^ 2 * Real.sinh (ellipticGridRadial n R i) ^ 2
    let g₂ : Fin m → ℝ := fun j ↦ c ^ 2 * Real.sin (ellipticGridAngle m j) ^ 2
    (dirichletLaplacian1D n hx).PosDef ∧
      (dirichletLaplacian1D m hy).PosDef ∧
      IsRightDefinite
        (dirichletLaplacian1D n hx) (-diagonal g₁) (-1)
        (dirichletLaplacian1D m hy) (-diagonal g₂) 1 := by
  intro g₁ g₂
  refine finiteDiff_helmholtz_posDef_and_isRightDefinite n m hhx hhy fun i j ↦ ?_
  have hr_pos : 0 < ellipticGridRadial n R i := by
    rw [ellipticGridRadial_apply]; positivity
  have hθ_pos : 0 < ellipticGridAngle m j := by
    rw [ellipticGridAngle_apply]; positivity
  have hθ_lt : ellipticGridAngle m j < Real.pi := by
    rw [ellipticGridAngle_apply, mul_div_assoc', div_lt_iff₀ (by positivity)]
    have hj : (j.1 : ℝ) + 1 < (m : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ j.isLt
    nlinarith [Real.pi_pos]
  have hsinh_pos : 0 < Real.sinh (ellipticGridRadial n R i) := Real.sinh_pos_iff.mpr hr_pos
  have hsin_pos : 0 < Real.sin (ellipticGridAngle m j) :=
    Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  dsimp [g₁, g₂]
  positivity

private lemma dirichletLaplacian1D_two_one_mulVec (x : Fin 2 → ℝ) :
    dirichletLaplacian1D 2 1 *ᵥ x = ![2 * x 0 - x 1, -x 0 + 2 * x 1] := by
  ext i
  rw [dirichletLaplacian1D_def, smul_mulVec]
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, poissonTridiag_apply]; ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, poissonTridiag_apply]

/-- Concrete non-diagonal `Fin 2 × Fin 2` witness for the discretized elliptic-coordinate
Helmholtz problem (`c = 1`, `R = 3 * arsinh (1 / 2)`), exhibiting both `IsRightDefinite`
and an explicit `IsTwoParamEigenpair` with non-constant radial weights `[1/4, 5/4]`. -/
theorem ellipticFiniteDiff_fin_two_witness :
    let c : ℝ := 1
    let R : ℝ := 3 * Real.arsinh (1 / 2)
    let g₁ : Fin 2 → ℝ := fun i ↦ c ^ 2 * Real.sinh (ellipticGridRadial 2 R i) ^ 2
    let g₂ : Fin 2 → ℝ := fun j ↦ c ^ 2 * Real.sin (ellipticGridAngle 2 j) ^ 2
    let lam : ℝ := (9 - Real.sqrt 17) / 4
    let mu : ℝ := 3 / 4 * lam - 1
    let v : Fin 2 → ℝ := ![1, 3 - lam]
    let w : Fin 2 → ℝ := ![1, 1]
    IsRightDefinite
        (dirichletLaplacian1D 2 1) (-diagonal g₁) (-1)
        (dirichletLaplacian1D 2 1) (-diagonal g₂) 1 ∧
      IsTwoParamEigenpair
        (dirichletLaplacian1D 2 1) (-diagonal g₁) (-1)
        (dirichletLaplacian1D 2 1) (-diagonal g₂) 1 lam mu v w := by
  intro c R g₁ g₂ lam mu v w
  have hR : 0 < R := mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr (by norm_num))
  refine ⟨(ellipticFiniteDiff_isRightDefinite 2 2 one_pos hR one_ne_zero one_ne_zero).2.2, ?_⟩
  have hsinh0 : Real.sinh (Real.arsinh (1 / 2 : ℝ)) = 1 / 2 := Real.sinh_arsinh (1 / 2)
  have hcosh_sq : Real.cosh (Real.arsinh (1 / 2 : ℝ)) ^ 2 = 5 / 4 := by
    have := Real.cosh_sq_sub_sinh_sq (Real.arsinh (1 / 2 : ℝ))
    rw [hsinh0] at this
    linarith
  have hg₁0 : g₁ 0 = 1 / 4 := by
    have hr0 : ellipticGridRadial 2 R 0 = Real.arsinh (1 / 2) := by
      rw [ellipticGridRadial_apply]; dsimp [R]; norm_num
    change (1 : ℝ) ^ 2 * Real.sinh (ellipticGridRadial 2 R 0) ^ 2 = 1 / 4
    rw [hr0, hsinh0]; norm_num
  have hg₁1 : g₁ 1 = 5 / 4 := by
    have hr1 : ellipticGridRadial 2 R 1 = 2 * Real.arsinh (1 / 2) := by
      rw [ellipticGridRadial_apply]; dsimp [R]; norm_num
    change (1 : ℝ) ^ 2 * Real.sinh (ellipticGridRadial 2 R 1) ^ 2 = 5 / 4
    rw [hr1, Real.sinh_two_mul, mul_pow, mul_pow, hsinh0, hcosh_sq]; norm_num
  have hg₂0 : g₂ 0 = 3 / 4 := by
    have hθ0 : ellipticGridAngle 2 0 = Real.pi / 3 := by
      rw [ellipticGridAngle_apply]; norm_num
    change (1 : ℝ) ^ 2 * Real.sin (ellipticGridAngle 2 0) ^ 2 = 3 / 4
    rw [hθ0, Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hg₂1 : g₂ 1 = 3 / 4 := by
    have hθ1 : ellipticGridAngle 2 1 = Real.pi - Real.pi / 3 := by
      rw [ellipticGridAngle_apply]; norm_num; ring
    change (1 : ℝ) ^ 2 * Real.sin (ellipticGridAngle 2 1) ^ 2 = 3 / 4
    rw [hθ1, Real.sin_pi_sub, Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hv_ne : v ≠ 0 := by intro h; have := congrFun h 0; simp [v] at this
  have hw_ne : w ≠ 0 := by intro h; have := congrFun h 0; simp [w] at this
  have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  rw [isTwoParamEigenpair_real_iff]
  refine ⟨hv_ne, hw_ne, ?_, ?_⟩
  · rw [finiteDiff_left_mulVec_eq_zero_iff]
    intro i
    rw [dirichletLaplacian1D_two_one_mulVec]
    fin_cases i
    · dsimp [v, mu]; rw [hg₁0]; norm_num; ring
    · dsimp [v, mu, lam]; rw [hg₁1]; norm_num; nlinarith
  · rw [finiteDiff_right_mulVec_eq_zero_iff]
    intro j
    rw [dirichletLaplacian1D_two_one_mulVec]
    fin_cases j
    · dsimp [w, mu]; rw [hg₂0]; norm_num; ring
    · dsimp [w, mu]; rw [hg₂1]; norm_num; ring

/-- Rational `Fin 2 × Fin 2` witness with a negative first weight `g₁ 0 = -1/2 < 0` yet
`∀ i j, 0 < g₁ i + g₂ j`, confirming `finiteDiff_helmholtz_isRightDefinite` does not require
individual positivity of `g₁` and `g₂`. -/
theorem finiteDiff_shiftedWeight_fin_two_witness :
    let g₁ : Fin 2 → ℝ := ![-1 / 2, 1]
    let g₂ : Fin 2 → ℝ := ![3 / 2, 3 / 2]
    let v : Fin 2 → ℝ := ![1, 2]
    let w : Fin 2 → ℝ := ![1, 1]
    g₁ 0 < 0 ∧
      IsRightDefinite
        (dirichletLaplacian1D 2 1) (-diagonal g₁) (-1)
        (dirichletLaplacian1D 2 1) (-diagonal g₂) 1 ∧
      IsTwoParamEigenpair
        (dirichletLaplacian1D 2 1) (-diagonal g₁) (-1)
        (dirichletLaplacian1D 2 1) (-diagonal g₂) 1 1 (1 / 2) v w := by
  intro g₁ g₂ v w
  refine ⟨by norm_num [g₁], finiteDiff_helmholtz_isRightDefinite 2 2 1 1 ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [g₁, g₂]
  · have hv_ne : v ≠ 0 := by intro h; have := congrFun h 0; simp [v] at this
    have hw_ne : w ≠ 0 := by intro h; have := congrFun h 0; simp [w] at this
    rw [isTwoParamEigenpair_real_iff]
    refine ⟨hv_ne, hw_ne, ?_, ?_⟩
    · rw [finiteDiff_left_mulVec_eq_zero_iff]
      intro i
      rw [dirichletLaplacian1D_two_one_mulVec]
      fin_cases i <;> simp [g₁, v] <;> norm_num
    · rw [finiteDiff_right_mulVec_eq_zero_iff]
      intro j
      rw [dirichletLaplacian1D_two_one_mulVec]
      fin_cases j <;> simp [g₂, w] <;> norm_num

end FiniteDifferenceDiscretization

end

end Papers.arxiv_2008_03385
