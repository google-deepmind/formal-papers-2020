/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hailiang Liu, Xuping Tian, "AEGD: Adaptive
   Gradient Descent with Energy", arXiv:2010.05109, https://arxiv.org/abs/2010.05109. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Element-Wise AEGD Scheme, Energy Stability, and Gradient Bounds

Core scheme definitions, unconditional coordinate energy stability, limiting energies, stationary
gradient bounds, and convergence rate constants for element-wise AEGD from `arXiv:2010.05109`
(`AEGD_article_revised.tex`). Re-exported by `Papers.arxiv_2010_05109.ElementwiseAEGD`. All
results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2010_05109.elemAEGDObjectiveRoot`,
  `Papers.arxiv_2010_05109.elemAEGDState`, `Papers.arxiv_2010_05109.elemAEGDIter`,
  `Papers.arxiv_2010_05109.elemAEGDEnergy`, `Papers.arxiv_2010_05109.elemAEGDStepSize`:
  transformed root energy `g(θ) = \sqrt{f(θ) + c}`, state recursion, iterates `θ_k`,
  coordinate energies `r_{k,i}`, and effective coordinate step sizes `η_{ij}`.
* `Papers.arxiv_2010_05109.elemAEGDEnergy_sq_succ`,
  `Papers.arxiv_2010_05109.elemAEGDEnergy_antitone`,
  `Papers.arxiv_2010_05109.elemAEGDEnergy_succ_lt_iff`,
  `Papers.arxiv_2010_05109.elemAEGDEnergyLim`,
  `Papers.arxiv_2010_05109.elemAEGD_tsum_norm_diff_sq_le`,
  `Papers.arxiv_2010_05109.elemAEGD_tendsto_norm_diff_zero`: unconditional coordinate energy
  stability, monotonicity, strictness characterization, limiting energies `r_i^*`, and square
  summability of step displacements.
* `Papers.arxiv_2010_05109.elemAEGD_avg_grad_root_sq_le`,
  `Papers.arxiv_2010_05109.elemAEGD_avg_grad_sq_le`,
  `Papers.arxiv_2010_05109.elemAEGDMinEnergy`, `Papers.arxiv_2010_05109.elemAEGDC0`,
  `Papers.arxiv_2010_05109.elemAEGDC1`, `Papers.arxiv_2010_05109.elemAEGDC2`:
  unconditional stationary gradient bounds, minimum coordinate energy, and rate constants.

## Source correspondence

From `AEGD_article_revised.tex`:

* , ,  (Section 2, Section 3.4):
  `elemAEGDObjectiveRoot`, `elemAEGDState`, `elemAEGDIter`, `elemAEGDEnergy`,
  `elemAEGDEnergy_sub_eq`, `elemAEGDStepSize`,
  `elemAEGDIter_succ_apply_eq_sub_stepSize_mul_grad`.
* (ii), ,  (Section 3.1):
  `elemAEGDEnergy_sq_succ`, `elemAEGDEnergy_antitone`, `elemAEGDEnergy_succ_lt_iff`,
  `elemAEGDEnergy_succ_lt_iff_grad_ne_zero`, `elemAEGDEnergyLim`, `elemAEGDEnergy_tendsto_lim`,
  `elemAEGDEnergyLim_lt_iff`, `elemAEGD_summable_norm_diff_sq`, `elemAEGD_tsum_norm_diff_sq_le`,
  `elemAEGD_tendsto_norm_diff_zero`.
*  header and Remark 3.10 (Section 3.4):
  `elemAEGD_inf_grad_root_sq_le`, `elemAEGD_avg_grad_root_sq_le`, `elemAEGD_inf_grad_sq_le`,
  `elemAEGD_avg_grad_sq_le`, `elemAEGDMinEnergy`, `elemAEGDC0`, `elemAEGDC1`, `elemAEGDC2`.

## Formalization Notes

* **Non-strict monotonicity of `r_{k,i}` upon zero coordinate gradient ((ii),
  Section 3.1)**: Theorem 3.1(ii) asserts that `r_{k,i}` is strictly decreasing, whereas whenever
  `\partial_i f(\theta_k) = 0` at step `k`, `r_{k+1,i} = r_{k,i}` (which can occur after one step
  from a non-stationary initial point; see `cosineBenchmark_elemAEGD_stationary_hit` in
  `Benchmarks.lean`). Formalized sharply via `Antitone` (`elemAEGDEnergy_antitone`) and the exact
  characterizations `elemAEGDEnergy_succ_lt_iff` and `elemAEGDEnergy_succ_lt_iff_grad_ne_zero`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2010_05109

/-! ### Element-wise AEGD objective root and update scheme -/

section Scheme

variable {n : ℕ}

/-- Transformed square-root objective `g(θ) = \sqrt{f(θ) + c}` used in element-wise AEGD. -/
def elemAEGDObjectiveRoot (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (f θ + c)

/-- Definitional formula for `elemAEGDObjectiveRoot`. -/
theorem elemAEGDObjectiveRoot_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    elemAEGDObjectiveRoot f c θ = Real.sqrt (f θ + c) := rfl

/-- Nonnegativity of `elemAEGDObjectiveRoot`. -/
theorem elemAEGDObjectiveRoot_nonneg (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : 0 ≤ elemAEGDObjectiveRoot f c θ :=
  Real.sqrt_nonneg _

/-- Positivity of `elemAEGDObjectiveRoot` whenever `0 < f θ + c`. -/
theorem elemAEGDObjectiveRoot_pos {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} (hpos : 0 < f θ + c) :
    0 < elemAEGDObjectiveRoot f c θ :=
  Real.sqrt_pos.2 hpos

/-- Squaring `elemAEGDObjectiveRoot` recovers `f θ + c` whenever `0 ≤ f θ + c`. -/
theorem sq_elemAEGDObjectiveRoot {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} (hnn : 0 ≤ f θ + c) :
    elemAEGDObjectiveRoot f c θ ^ 2 = f θ + c :=
  Real.sq_sqrt hnn

/-- Chain rule for `elemAEGDObjectiveRoot`: when `f` has gradient `gθ` at `θ` and `0 < f θ + c`,
`elemAEGDObjectiveRoot f c` has gradient `(1 / (2 * elemAEGDObjectiveRoot f c θ)) • gθ` at `θ`. -/
theorem hasGradientAt_elemAEGDObjectiveRoot {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    {θ gθ : EuclideanSpace ℝ (Fin n)} (hf : HasGradientAt f gθ θ) (hpos : 0 < f θ + c) :
    HasGradientAt (elemAEGDObjectiveRoot f c)
      ((1 / (2 * elemAEGDObjectiveRoot f c θ)) • gθ) θ := by
  have hfc : HasFDerivAt (fun x ↦ f x + c) (InnerProductSpace.toDual ℝ _ gθ) θ :=
    hf.hasFDerivAt.add_const c
  have hsq : HasFDerivAt (elemAEGDObjectiveRoot f c)
      ((1 / (2 * Real.sqrt (f θ + c))) • InnerProductSpace.toDual ℝ _ gθ) θ :=
    hfc.sqrt hpos.ne'
  rw [← map_smul] at hsq
  simpa [elemAEGDObjectiveRoot_def] using hsq.hasGradientAt

/-- Gradient formula for `elemAEGDObjectiveRoot` at a differentiable point where `0 < f θ + c`. -/
theorem gradient_elemAEGDObjectiveRoot {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f θ) (hpos : 0 < f θ + c) :
    gradient (elemAEGDObjectiveRoot f c) θ =
      (1 / (2 * elemAEGDObjectiveRoot f c θ)) • gradient f θ :=
  (hasGradientAt_elemAEGDObjectiveRoot hf.hasGradientAt hpos).gradient

/-- Coordinatewise partial derivative formula for `elemAEGDObjectiveRoot`. -/
theorem gradient_elemAEGDObjectiveRoot_apply {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f θ) (hpos : 0 < f θ + c)
    (i : Fin n) :
    gradient (elemAEGDObjectiveRoot f c) θ i =
      gradient f θ i / (2 * elemAEGDObjectiveRoot f c θ) := by
  rw [gradient_elemAEGDObjectiveRoot hf hpos, PiLp.smul_apply, smul_eq_mul, one_div,
    inv_mul_eq_div]

/-- Squared partial derivative formula `(∂_i g(θ))^2 = (∂_i f(θ))^2 / (4 * (f θ + c))`. -/
theorem sq_gradient_elemAEGDObjectiveRoot_apply {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f θ) (hpos : 0 < f θ + c)
    (i : Fin n) :
    gradient (elemAEGDObjectiveRoot f c) θ i ^ 2 =
      gradient f θ i ^ 2 / (4 * (f θ + c)) := by
  rw [gradient_elemAEGDObjectiveRoot_apply hf hpos i, div_pow, mul_pow,
    sq_elemAEGDObjectiveRoot hpos.le]
  ring

/-- Gradient norm squared identity `‖∇g(θ)‖^2 = ‖∇f(θ)‖^2 / (4 * (f θ + c))`. -/
theorem norm_sq_gradient_elemAEGDObjectiveRoot {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f θ) (hpos : 0 < f θ + c) :
    ‖gradient (elemAEGDObjectiveRoot f c) θ‖ ^ 2 =
      ‖gradient f θ‖ ^ 2 / (4 * (f θ + c)) := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact sq_gradient_elemAEGDObjectiveRoot_apply hf hpos i

/-- Coupled state recursion `(θ_k, r_k)` for element-wise AEGD. -/
def elemAEGDState (f : EuclideanSpace ℝ (Fin n) → ℝ) (c η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n) × (Fin n → ℝ)
  | 0 => (θ₀, fun _ ↦ elemAEGDObjectiveRoot f c θ₀)
  | k + 1 =>
    let prev := elemAEGDState f c η θ₀ k
    let g := elemAEGDObjectiveRoot f c
    let r' : Fin n → ℝ := fun i ↦ prev.2 i / (1 + 2 * η * (gradient g prev.1 i) ^ 2)
    (WithLp.toLp 2 (fun i ↦ prev.1 i - 2 * η * r' i * gradient g prev.1 i), r')

/-- Parameter iterate `θ_k` of element-wise AEGD. -/
def elemAEGDIter (f : EuclideanSpace ℝ (Fin n) → ℝ) (c η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (elemAEGDState f c η θ₀ k).1

/-- Coordinate energy vector `r_k : Fin n → ℝ` of element-wise AEGD. -/
def elemAEGDEnergy (f : EuclideanSpace ℝ (Fin n) → ℝ) (c η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : Fin n → ℝ :=
  (elemAEGDState f c η θ₀ k).2

/-- Definitional formula for `elemAEGDState`. -/
theorem elemAEGDState_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (c η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    elemAEGDState f c η θ₀ k =
      Nat.casesOn k (θ₀, fun _ ↦ elemAEGDObjectiveRoot f c θ₀) fun m ↦
        let prev := elemAEGDState f c η θ₀ m
        let g := elemAEGDObjectiveRoot f c
        let r' : Fin n → ℝ := fun i ↦ prev.2 i / (1 + 2 * η * (gradient g prev.1 i) ^ 2)
        (WithLp.toLp 2 (fun i ↦ prev.1 i - 2 * η * r' i * gradient g prev.1 i), r') := by
  cases k <;> rfl

/-- Definitional formula for `elemAEGDIter`. -/
theorem elemAEGDIter_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (c η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    elemAEGDIter f c η θ₀ k = (elemAEGDState f c η θ₀ k).1 := rfl

/-- Definitional formula for `elemAEGDEnergy`. -/
theorem elemAEGDEnergy_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (c η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    elemAEGDEnergy f c η θ₀ k = (elemAEGDState f c η θ₀ k).2 := rfl

/-- Initial iterate `elemAEGDIter f c η θ₀ 0 = θ₀`. -/
@[simp, grind =]
theorem elemAEGDIter_zero (f : EuclideanSpace ℝ (Fin n) → ℝ) (c η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) :
    elemAEGDIter f c η θ₀ 0 = θ₀ := rfl

/-- Initial coordinate energy `elemAEGDEnergy f c η θ₀ 0 i = elemAEGDObjectiveRoot f c θ₀`. -/
@[simp, grind =]
theorem elemAEGDEnergy_zero (f : EuclideanSpace ℝ (Fin n) → ℝ) (c η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    elemAEGDEnergy f c η θ₀ 0 i = elemAEGDObjectiveRoot f c θ₀ := rfl

/-- One-step coordinate energy update for element-wise AEGD. -/
@[simp, grind =]
theorem elemAEGDEnergy_succ (f : EuclideanSpace ℝ (Fin n) → ℝ) (c η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) (i : Fin n) :
    elemAEGDEnergy f c η θ₀ (k + 1) i =
      elemAEGDEnergy f c η θ₀ k i /
        (1 + 2 * η * (gradient (elemAEGDObjectiveRoot f c) (elemAEGDIter f c η θ₀ k) i) ^ 2) :=
  rfl

/-- One-step parameter update for element-wise AEGD in vector form. -/
@[simp, grind =]
theorem elemAEGDIter_succ (f : EuclideanSpace ℝ (Fin n) → ℝ) (c η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    elemAEGDIter f c η θ₀ (k + 1) =
      WithLp.toLp 2 (fun i ↦ elemAEGDIter f c η θ₀ k i -
        2 * η * elemAEGDEnergy f c η θ₀ (k + 1) i *
          gradient (elemAEGDObjectiveRoot f c) (elemAEGDIter f c η θ₀ k) i) :=
  rfl

/-- Coordinatewise one-step parameter update for element-wise AEGD. -/
@[simp, grind =]
theorem elemAEGDIter_succ_apply (f : EuclideanSpace ℝ (Fin n) → ℝ) (c η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) (i : Fin n) :
    elemAEGDIter f c η θ₀ (k + 1) i =
      elemAEGDIter f c η θ₀ k i -
        2 * η * elemAEGDEnergy f c η θ₀ (k + 1) i *
          gradient (elemAEGDObjectiveRoot f c) (elemAEGDIter f c η θ₀ k) i :=
  rfl

/-- Nonnegativity of all coordinate energies `elemAEGDEnergy` for `0 ≤ η`. -/
theorem elemAEGDEnergy_nonneg (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) {η : ℝ}
    (hη : 0 ≤ η) (θ₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) (i : Fin n) :
    0 ≤ elemAEGDEnergy f c η θ₀ k i := by
  induction k with
  | zero => exact elemAEGDObjectiveRoot_nonneg f c θ₀
  | succ k ih =>
    rw [elemAEGDEnergy_succ]
    refine div_nonneg ih (by positivity)

/-- Strict positivity of all coordinate energies when `0 < f θ₀ + c` and `0 ≤ η`. -/
theorem elemAEGDEnergy_pos {f : EuclideanSpace ℝ (Fin n) → ℝ} {c η : ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin n)} (hpos : 0 < f θ₀ + c) (hη : 0 ≤ η)
    (k : ℕ) (i : Fin n) : 0 < elemAEGDEnergy f c η θ₀ k i := by
  induction k with
  | zero => exact elemAEGDObjectiveRoot_pos hpos
  | succ k ih =>
    rw [elemAEGDEnergy_succ]
    refine div_pos ih (by positivity)

/-- Implicit-explicit energy difference relation
`r_{k+1,i} - r_{k,i} = ∂_i g(θ_k) (θ_{k+1,i} - θ_{k,i})`. -/
theorem elemAEGDEnergy_sub_eq (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) {η : ℝ}
    (hη : 0 ≤ η) (θ₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) (i : Fin n) :
    elemAEGDEnergy f c η θ₀ (k + 1) i - elemAEGDEnergy f c η θ₀ k i =
      gradient (elemAEGDObjectiveRoot f c) (elemAEGDIter f c η θ₀ k) i *
        (elemAEGDIter f c η θ₀ (k + 1) i - elemAEGDIter f c η θ₀ k i) := by
  set r := elemAEGDEnergy f c η θ₀ k i
  set d := gradient (elemAEGDObjectiveRoot f c) (elemAEGDIter f c η θ₀ k) i
  have hden : 0 < 1 + 2 * η * d ^ 2 := by positivity
  rw [elemAEGDIter_succ_apply, elemAEGDEnergy_succ]
  change r / (1 + 2 * η * d ^ 2) - r = d * (elemAEGDIter f c η θ₀ k i -
    2 * η * (r / (1 + 2 * η * d ^ 2)) * d - elemAEGDIter f c η θ₀ k i)
  have hne : 1 + 2 * η * d ^ 2 ≠ 0 := hden.ne'
  field_simp
  ring

/-- Effective coordinatewise GD step size `η_{ij} = η * r_{j+1,i} / g(θ_j)`. -/
def elemAEGDStepSize (f : EuclideanSpace ℝ (Fin n) → ℝ) (c η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (j : ℕ) (i : Fin n) : ℝ :=
  η * elemAEGDEnergy f c η θ₀ (j + 1) i / elemAEGDObjectiveRoot f c (elemAEGDIter f c η θ₀ j)

/-- Definitional formula for `elemAEGDStepSize`. -/
theorem elemAEGDStepSize_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (c η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (j : ℕ) (i : Fin n) :
    elemAEGDStepSize f c η θ₀ j i =
      η * elemAEGDEnergy f c η θ₀ (j + 1) i /
        elemAEGDObjectiveRoot f c (elemAEGDIter f c η θ₀ j) := rfl

/-- Nonnegativity of `elemAEGDStepSize` for `0 ≤ η`. -/
theorem elemAEGDStepSize_nonneg (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) {η : ℝ}
    (hη : 0 ≤ η) (θ₀ : EuclideanSpace ℝ (Fin n)) (j : ℕ) (i : Fin n) :
    0 ≤ elemAEGDStepSize f c η θ₀ j i := by
  rw [elemAEGDStepSize_def]
  exact div_nonneg (mul_nonneg hη (elemAEGDEnergy_nonneg f c hη θ₀ (j + 1) i))
    (elemAEGDObjectiveRoot_nonneg f c _)

/-- Strict positivity of `elemAEGDStepSize` when `0 < η`, `0 < f θ₀ + c`, and
`0 < f (θ_j) + c`. -/
theorem elemAEGDStepSize_pos {f : EuclideanSpace ℝ (Fin n) → ℝ} {c η : ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin n)} (hη : 0 < η) (h0 : 0 < f θ₀ + c) {j : ℕ}
    (hj : 0 < f (elemAEGDIter f c η θ₀ j) + c) (i : Fin n) :
    0 < elemAEGDStepSize f c η θ₀ j i := by
  rw [elemAEGDStepSize_def]
  exact div_pos (mul_pos hη (elemAEGDEnergy_pos h0 hη.le (j + 1) i))
    (elemAEGDObjectiveRoot_pos hj)

/-- Effective coordinatewise GD reformulation
`θ_{k+1,i} = θ_{k,i} - η_{ik} * ∂_i f(θ_k)`. -/
theorem elemAEGDIter_succ_apply_eq_sub_stepSize_mul_grad
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ} (η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) {k : ℕ}
    (hf : DifferentiableAt ℝ f (elemAEGDIter f c η θ₀ k))
    (hk : 0 < f (elemAEGDIter f c η θ₀ k) + c) (i : Fin n) :
    elemAEGDIter f c η θ₀ (k + 1) i =
      elemAEGDIter f c η θ₀ k i -
        elemAEGDStepSize f c η θ₀ k i * gradient f (elemAEGDIter f c η θ₀ k) i := by
  rw [elemAEGDIter_succ_apply, elemAEGDStepSize_def,
    gradient_elemAEGDObjectiveRoot_apply hf hk i]
  have hg : elemAEGDObjectiveRoot f c (elemAEGDIter f c η θ₀ k) ≠ 0 :=
    (elemAEGDObjectiveRoot_pos hk).ne'
  field_simp

end Scheme

/-! ### Unconditional coordinate energy stability -/

section EnergyStability

variable {n : ℕ}

/-- Coordinate energy identity `r_{k+1,i}^2 = r_{k,i}^2 - (r_{k+1,i} - r_{k,i})^2 -
η⁻¹ (θ_{k+1,i} - θ_{k,i})^2` for any `0 < η`. -/
theorem elemAEGDEnergy_sq_succ (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) {η : ℝ}
    (hη : 0 < η) (θ₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) (i : Fin n) :
    elemAEGDEnergy f c η θ₀ (k + 1) i ^ 2 =
      elemAEGDEnergy f c η θ₀ k i ^ 2 -
        (elemAEGDEnergy f c η θ₀ (k + 1) i - elemAEGDEnergy f c η θ₀ k i) ^ 2 -
        η⁻¹ * (elemAEGDIter f c η θ₀ (k + 1) i - elemAEGDIter f c η θ₀ k i) ^ 2 := by
  have hsub := elemAEGDEnergy_sub_eq f c hη.le θ₀ k i
  have hiter : elemAEGDIter f c η θ₀ (k + 1) i - elemAEGDIter f c η θ₀ k i =
      -2 * η * elemAEGDEnergy f c η θ₀ (k + 1) i *
        gradient (elemAEGDObjectiveRoot f c) (elemAEGDIter f c η θ₀ k) i := by
    rw [elemAEGDIter_succ_apply]
    ring
  have h1 : 2 * elemAEGDEnergy f c η θ₀ (k + 1) i *
      (elemAEGDEnergy f c η θ₀ (k + 1) i - elemAEGDEnergy f c η θ₀ k i) =
      -η⁻¹ * (elemAEGDIter f c η θ₀ (k + 1) i - elemAEGDIter f c η θ₀ k i) ^ 2 := by
    rw [hsub, hiter]
    have hη0 : η ≠ 0 := hη.ne'
    field_simp
  linarith [show (elemAEGDEnergy f c η θ₀ (k + 1) i) ^ 2 -
      elemAEGDEnergy f c η θ₀ k i ^ 2 +
      (elemAEGDEnergy f c η θ₀ (k + 1) i - elemAEGDEnergy f c η θ₀ k i) ^ 2 =
      2 * elemAEGDEnergy f c η θ₀ (k + 1) i *
        (elemAEGDEnergy f c η θ₀ (k + 1) i - elemAEGDEnergy f c η θ₀ k i) by ring]

/-- Coordinate energy is non-increasing at each step for `0 ≤ η`. -/
theorem elemAEGDEnergy_succ_le (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) {η : ℝ}
    (hη : 0 ≤ η) (θ₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) (i : Fin n) :
    elemAEGDEnergy f c η θ₀ (k + 1) i ≤ elemAEGDEnergy f c η θ₀ k i := by
  rw [elemAEGDEnergy_succ]
  exact div_le_self (elemAEGDEnergy_nonneg f c hη θ₀ k i) (by linarith [show 0 ≤
    2 * η * (gradient (elemAEGDObjectiveRoot f c) (elemAEGDIter f c η θ₀ k) i) ^ 2 by positivity])

/-- Coordinate energy sequence `k ↦ elemAEGDEnergy f c η θ₀ k i` is antitone for `0 ≤ η`. -/
theorem elemAEGDEnergy_antitone (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) {η : ℝ}
    (hη : 0 ≤ η) (θ₀ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    Antitone (fun k ↦ elemAEGDEnergy f c η θ₀ k i) :=
  antitone_nat_of_succ_le fun k ↦ elemAEGDEnergy_succ_le f c hη θ₀ k i

/-- Strictness characterization for one-step coordinate energy decrease:
`r_{k+1,i} < r_{k,i} ↔ ∂_i g(θ_k) ≠ 0`. -/
theorem elemAEGDEnergy_succ_lt_iff {f : EuclideanSpace ℝ (Fin n) → ℝ} {c η : ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin n)} (hη : 0 < η) (h0 : 0 < f θ₀ + c) (k : ℕ) (i : Fin n) :
    elemAEGDEnergy f c η θ₀ (k + 1) i < elemAEGDEnergy f c η θ₀ k i ↔
      gradient (elemAEGDObjectiveRoot f c) (elemAEGDIter f c η θ₀ k) i ≠ 0 := by
  have hrpos : 0 < elemAEGDEnergy f c η θ₀ k i := elemAEGDEnergy_pos h0 hη.le k i
  rw [elemAEGDEnergy_succ, div_lt_iff₀ (by positivity)]
  constructor
  · intro hlt hzero
    rw [hzero, sq, mul_zero, mul_zero, add_zero, mul_one] at hlt
    exact lt_irrefl _ hlt
  · intro hne
    have hgt : 1 < 1 + 2 * η *
        (gradient (elemAEGDObjectiveRoot f c) (elemAEGDIter f c η θ₀ k) i) ^ 2 := by
      linarith [mul_pos (mul_pos two_pos hη) (sq_pos_of_ne_zero hne)]
    exact lt_mul_of_one_lt_right hrpos hgt

/-- Strictness characterization in terms of `∂_i f(θ_k) ≠ 0` when `f` is differentiable at `θ_k`
with `0 < f (θ_k) + c`. -/
theorem elemAEGDEnergy_succ_lt_iff_grad_ne_zero {f : EuclideanSpace ℝ (Fin n) → ℝ} {c η : ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin n)} (hη : 0 < η) (h0 : 0 < f θ₀ + c) {k : ℕ}
    (hf : DifferentiableAt ℝ f (elemAEGDIter f c η θ₀ k))
    (hk : 0 < f (elemAEGDIter f c η θ₀ k) + c) (i : Fin n) :
    elemAEGDEnergy f c η θ₀ (k + 1) i < elemAEGDEnergy f c η θ₀ k i ↔
      gradient f (elemAEGDIter f c η θ₀ k) i ≠ 0 := by
  rw [elemAEGDEnergy_succ_lt_iff hη h0 k i, gradient_elemAEGDObjectiveRoot_apply hf hk i,
    div_ne_zero_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (mul_pos two_pos (elemAEGDObjectiveRoot_pos hk)).ne'⟩⟩

/-- Limiting coordinate energy `r_i^* = \inf_k r_{k,i}`. -/
def elemAEGDEnergyLim (f : EuclideanSpace ℝ (Fin n) → ℝ) (c η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℝ :=
  ⨅ k, elemAEGDEnergy f c η θ₀ k i

/-- Definitional formula for `elemAEGDEnergyLim`. -/
theorem elemAEGDEnergyLim_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (c η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    elemAEGDEnergyLim f c η θ₀ i = ⨅ k, elemAEGDEnergy f c η θ₀ k i := rfl

private lemma elemAEGDEnergy_bddBelow (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) {η : ℝ}
    (hη : 0 ≤ η) (θ₀ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    BddBelow (Set.range fun k ↦ elemAEGDEnergy f c η θ₀ k i) :=
  ⟨0, by rintro _ ⟨k, rfl⟩; exact elemAEGDEnergy_nonneg f c hη θ₀ k i⟩

/-- Convergence `r_{k,i} → r_i^*` as `k → ∞` for any `0 ≤ η`. -/
theorem elemAEGDEnergy_tendsto_lim (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) {η : ℝ}
    (hη : 0 ≤ η) (θ₀ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    Tendsto (fun k ↦ elemAEGDEnergy f c η θ₀ k i) atTop (𝓝 (elemAEGDEnergyLim f c η θ₀ i)) :=
  tendsto_atTop_ciInf (elemAEGDEnergy_antitone f c hη θ₀ i)
    (elemAEGDEnergy_bddBelow f c hη θ₀ i)

/-- Nonnegativity of the limiting coordinate energy `r_i^* ≥ 0`. -/
theorem elemAEGDEnergyLim_nonneg (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) {η : ℝ}
    (hη : 0 ≤ η) (θ₀ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    0 ≤ elemAEGDEnergyLim f c η θ₀ i :=
  le_ciInf fun k ↦ elemAEGDEnergy_nonneg f c hη θ₀ k i

/-- Monotone bound `r_i^* ≤ r_{k,i}` for all `k : ℕ`. -/
theorem elemAEGDEnergyLim_le (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) {η : ℝ}
    (hη : 0 ≤ η) (θ₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) (i : Fin n) :
    elemAEGDEnergyLim f c η θ₀ i ≤ elemAEGDEnergy f c η θ₀ k i :=
  ciInf_le (elemAEGDEnergy_bddBelow f c hη θ₀ i) k

/-- Strictness characterization for the limit gap: `r_i^* < r_{k,i}` iff there is a step `m ≥ k`
where `∂_i g(θ_m) ≠ 0`. -/
theorem elemAEGDEnergyLim_lt_iff {f : EuclideanSpace ℝ (Fin n) → ℝ} {c η : ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin n)} (hη : 0 < η) (h0 : 0 < f θ₀ + c) (k : ℕ) (i : Fin n) :
    elemAEGDEnergyLim f c η θ₀ i < elemAEGDEnergy f c η θ₀ k i ↔
      ∃ m ≥ k, gradient (elemAEGDObjectiveRoot f c) (elemAEGDIter f c η θ₀ m) i ≠ 0 := by
  constructor
  · intro hlt
    by_contra hnone
    push Not at hnone
    have hconst : ∀ m ≥ k, elemAEGDEnergy f c η θ₀ m i = elemAEGDEnergy f c η θ₀ k i := by
      intro m hm
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
      induction t with
      | zero => rfl
      | succ t ih =>
        have hzero : gradient (elemAEGDObjectiveRoot f c) (elemAEGDIter f c η θ₀ (k + t)) i = 0 :=
          hnone (k + t) (Nat.le_add_right k t)
        rw [← add_assoc, elemAEGDEnergy_succ, hzero, sq, mul_zero, mul_zero, add_zero, div_one,
          ih (Nat.le_add_right k t)]
    have hle : elemAEGDEnergy f c η θ₀ k i ≤ elemAEGDEnergyLim f c η θ₀ i := by
      refine ge_of_tendsto (elemAEGDEnergy_tendsto_lim f c hη.le θ₀ i) ?_
      filter_upwards [eventually_ge_atTop k] with m hm
      exact (hconst m hm).ge
    exact hlt.not_ge hle
  · rintro ⟨m, hm, hne⟩
    have h1 : elemAEGDEnergyLim f c η θ₀ i ≤ elemAEGDEnergy f c η θ₀ (m + 1) i :=
      elemAEGDEnergyLim_le f c hη.le θ₀ (m + 1) i
    have h2 : elemAEGDEnergy f c η θ₀ (m + 1) i < elemAEGDEnergy f c η θ₀ m i :=
      (elemAEGDEnergy_succ_lt_iff hη h0 m i).2 hne
    have h3 : elemAEGDEnergy f c η θ₀ m i ≤ elemAEGDEnergy f c η θ₀ k i :=
      elemAEGDEnergy_antitone f c hη.le θ₀ i hm
    exact h1.trans_lt (h2.trans_le h3)

private lemma elemAEGD_sum_coord_diff_sq_le (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) {η : ℝ}
    (hη : 0 < η) (θ₀ : EuclideanSpace ℝ (Fin n)) (K : ℕ) (i : Fin n) :
    ∑ j ∈ Finset.range K,
        (elemAEGDIter f c η θ₀ (j + 1) i - elemAEGDIter f c η θ₀ j i) ^ 2 ≤
      η * (elemAEGDEnergy f c η θ₀ 0 i ^ 2 - elemAEGDEnergy f c η θ₀ K i ^ 2) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have hstep := elemAEGDEnergy_sq_succ f c hη θ₀ K i
    have hmul : (elemAEGDIter f c η θ₀ (K + 1) i - elemAEGDIter f c η θ₀ K i) ^ 2 ≤
        η * (elemAEGDEnergy f c η θ₀ K i ^ 2 - elemAEGDEnergy f c η θ₀ (K + 1) i ^ 2) := by
      have h0 : 0 ≤ (elemAEGDEnergy f c η θ₀ (K + 1) i - elemAEGDEnergy f c η θ₀ K i) ^ 2 :=
        sq_nonneg _
      have hηinv : η⁻¹ * (elemAEGDIter f c η θ₀ (K + 1) i - elemAEGDIter f c η θ₀ K i) ^ 2 ≤
          elemAEGDEnergy f c η θ₀ K i ^ 2 - elemAEGDEnergy f c η θ₀ (K + 1) i ^ 2 := by
        linarith
      have hmul' := mul_le_mul_of_nonneg_left hηinv hη.le
      rwa [← mul_assoc, mul_inv_cancel₀ hη.ne', one_mul] at hmul'
    linarith

private lemma elemAEGD_sum_norm_diff_sq_le (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) {η : ℝ}
    (hη : 0 < η) (θ₀ : EuclideanSpace ℝ (Fin n)) (K : ℕ) :
    ∑ j ∈ Finset.range K, ‖elemAEGDIter f c η θ₀ (j + 1) - elemAEGDIter f c η θ₀ j‖ ^ 2 ≤
      η * ∑ i : Fin n, (elemAEGDEnergy f c η θ₀ 0 i ^ 2 - elemAEGDEnergyLim f c η θ₀ i ^ 2) := by
  have hnorm : ∀ j, ‖elemAEGDIter f c η θ₀ (j + 1) - elemAEGDIter f c η θ₀ j‖ ^ 2 =
      ∑ i : Fin n, (elemAEGDIter f c η θ₀ (j + 1) i - elemAEGDIter f c η θ₀ j i) ^ 2 := by
    intro j
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  simp_rw [hnorm]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcoord := elemAEGD_sum_coord_diff_sq_le f c hη θ₀ K i
  have hlim : elemAEGDEnergyLim f c η θ₀ i ^ 2 ≤ elemAEGDEnergy f c η θ₀ K i ^ 2 := by
    have h1 := elemAEGDEnergyLim_nonneg f c hη.le θ₀ i
    have h2 := elemAEGDEnergyLim_le f c hη.le θ₀ K i
    nlinarith
  nlinarith

/-- Square summability of step displacements `∑_j ‖θ_{j+1} - θ_j‖^2` for any `0 < η`. -/
theorem elemAEGD_summable_norm_diff_sq (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) {η : ℝ}
    (hη : 0 < η) (θ₀ : EuclideanSpace ℝ (Fin n)) :
    Summable fun j ↦ ‖elemAEGDIter f c η θ₀ (j + 1) - elemAEGDIter f c η θ₀ j‖ ^ 2 :=
  summable_of_sum_range_le (fun _ ↦ sq_nonneg _)
    (elemAEGD_sum_norm_diff_sq_le f c hη θ₀)

/-- Total squared displacement bound `∑' j, ‖θ_{j+1} - θ_j‖^2 ≤ η ∑_i (r_{0,i}^2 - (r_i^*)^2)`. -/
theorem elemAEGD_tsum_norm_diff_sq_le (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) {η : ℝ}
    (hη : 0 < η) (θ₀ : EuclideanSpace ℝ (Fin n)) :
    ∑' j, ‖elemAEGDIter f c η θ₀ (j + 1) - elemAEGDIter f c η θ₀ j‖ ^ 2 ≤
      η * ∑ i : Fin n, (elemAEGDEnergy f c η θ₀ 0 i ^ 2 - elemAEGDEnergyLim f c η θ₀ i ^ 2) :=
  (elemAEGD_summable_norm_diff_sq f c hη θ₀).tsum_le_of_sum_range_le
    (elemAEGD_sum_norm_diff_sq_le f c hη θ₀)

/-- Convergence of consecutive step displacements `‖θ_{k+1} - θ_k‖ → 0` as `k → ∞`. -/
theorem elemAEGD_tendsto_norm_diff_zero (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) {η : ℝ}
    (hη : 0 < η) (θ₀ : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun k ↦ ‖elemAEGDIter f c η θ₀ (k + 1) - elemAEGDIter f c η θ₀ k‖)
      atTop (𝓝 0) := by
  have hsq : Tendsto (fun k ↦ ‖elemAEGDIter f c η θ₀ (k + 1) - elemAEGDIter f c η θ₀ k‖ ^ 2)
      atTop (𝓝 0) :=
    (elemAEGD_summable_norm_diff_sq f c hη θ₀).tendsto_atTop_zero
  have hsqrt : Tendsto (fun k ↦ ‖elemAEGDIter f c η θ₀ (k + 1) - elemAEGDIter f c η θ₀ k‖)
      atTop (𝓝 (Real.sqrt 0)) :=
    hsq.sqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  simpa [Real.sqrt_zero] using hsqrt

end EnergyStability

/-! ### Unconditional stationary gradient bounds and convergence constants -/

section GradientBounds

variable {n : ℕ}

/-- Unconditional coordinate gradient average bound for the root energy:
`k⁻¹ ∑_{j < k} (∂_i g(θ_j))^2 ≤ \sqrt{f(θ_0) + c} / (2 η k r_{k,i})`. -/
theorem elemAEGD_avg_grad_root_sq_le (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) {η : ℝ}
    (hη : 0 < η) (θ₀ : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : 0 < k)
    (h0 : 0 < f θ₀ + c) (i : Fin n) :
    (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k,
        gradient (elemAEGDObjectiveRoot f c) (elemAEGDIter f c η θ₀ j) i ^ 2 ≤
      Real.sqrt (f θ₀ + c) / (2 * η * k * elemAEGDEnergy f c η θ₀ k i) := by
  have hrpos : 0 < elemAEGDEnergy f c η θ₀ k i := elemAEGDEnergy_pos h0 hη.le k i
  have hstep : ∀ j, elemAEGDEnergy f c η θ₀ j i - elemAEGDEnergy f c η θ₀ (j + 1) i =
      2 * η * elemAEGDEnergy f c η θ₀ (j + 1) i *
        gradient (elemAEGDObjectiveRoot f c) (elemAEGDIter f c η θ₀ j) i ^ 2 := by
    intro j
    have hsub := elemAEGDEnergy_sub_eq f c hη.le θ₀ j i
    rw [elemAEGDIter_succ_apply] at hsub
    linarith
  have htel : ∀ m : ℕ, elemAEGDEnergy f c η θ₀ 0 i - elemAEGDEnergy f c η θ₀ m i =
      ∑ j ∈ Finset.range m,
        (elemAEGDEnergy f c η θ₀ j i - elemAEGDEnergy f c η θ₀ (j + 1) i) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ← ih]; ring
  have hsum_ge : 2 * η * elemAEGDEnergy f c η θ₀ k i *
      ∑ j ∈ Finset.range k,
        gradient (elemAEGDObjectiveRoot f c) (elemAEGDIter f c η θ₀ j) i ^ 2 ≤
      Real.sqrt (f θ₀ + c) := by
    have h1 : 2 * η * elemAEGDEnergy f c η θ₀ k i *
        ∑ j ∈ Finset.range k,
          gradient (elemAEGDObjectiveRoot f c) (elemAEGDIter f c η θ₀ j) i ^ 2 ≤
        elemAEGDEnergy f c η θ₀ 0 i - elemAEGDEnergy f c η θ₀ k i := by
      rw [htel k, Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [hstep j]
      have hmono := elemAEGDEnergy_antitone f c hη.le θ₀ i
        (Nat.succ_le_of_lt (Finset.mem_range.1 hj))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono (by positivity))
        (sq_nonneg _)
    rw [elemAEGDEnergy_zero, elemAEGDObjectiveRoot_def] at h1
    linarith
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  rw [← div_eq_inv_mul, div_le_div_iff₀ hkpos (by positivity)]
  nlinarith

/-- Unconditional minimum-over-window bound for `(∂_i g(θ_j))^2` against the running average. -/
theorem elemAEGD_inf_grad_root_sq_le (f : EuclideanSpace ℝ (Fin n) → ℝ) (c η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : 0 < k) (i : Fin n) :
    (Finset.range k).inf' (Finset.nonempty_range_iff.2 hk.ne')
        (fun j ↦ gradient (elemAEGDObjectiveRoot f c) (elemAEGDIter f c η θ₀ j) i ^ 2) ≤
      (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k,
        gradient (elemAEGDObjectiveRoot f c) (elemAEGDIter f c η θ₀ j) i ^ 2 := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  rw [← div_eq_inv_mul, le_div_iff₀ hkpos]
  calc
    (Finset.range k).inf' (Finset.nonempty_range_iff.2 hk.ne')
        (fun j ↦ gradient (elemAEGDObjectiveRoot f c) (elemAEGDIter f c η θ₀ j) i ^ 2) * k
        = ∑ _j ∈ Finset.range k,
            (Finset.range k).inf' (Finset.nonempty_range_iff.2 hk.ne')
              (fun j ↦ gradient (elemAEGDObjectiveRoot f c) (elemAEGDIter f c η θ₀ j) i ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ j ∈ Finset.range k,
          gradient (elemAEGDObjectiveRoot f c) (elemAEGDIter f c η θ₀ j) i ^ 2 :=
        Finset.sum_le_sum fun j hj ↦ Finset.inf'_le _ hj

/-- Unconditional coordinate gradient average bound for `(∂_i f(θ_j))^2`. -/
theorem elemAEGD_avg_grad_sq_le {f : EuclideanSpace ℝ (Fin n) → ℝ} {c η : ℝ}
    (hf : Differentiable ℝ f) (hpos : ∀ θ, 0 < f θ + c) (hη : 0 < η)
    (θ₀ : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : 0 < k) (i : Fin n) :
    (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, gradient f (elemAEGDIter f c η θ₀ j) i ^ 2 ≤
      2 * Real.sqrt (f θ₀ + c) *
          ((Finset.range k).sup' (Finset.nonempty_range_iff.2 hk.ne')
            (fun j ↦ f (elemAEGDIter f c η θ₀ j)) + c) /
        (η * k * elemAEGDEnergy f c η θ₀ k i) := by
  set Fk : ℝ := (Finset.range k).sup' (Finset.nonempty_range_iff.2 hk.ne')
    (fun j ↦ f (elemAEGDIter f c η θ₀ j))
  have hFkpos : 0 < Fk + c := (hpos (elemAEGDIter f c η θ₀ 0)).trans_le
    (add_le_add (Finset.le_sup' (fun m ↦ f (elemAEGDIter f c η θ₀ m))
      (Finset.mem_range.2 hk)) le_rfl)
  have hcoord : ∀ j ∈ Finset.range k, gradient f (elemAEGDIter f c η θ₀ j) i ^ 2 ≤
      4 * (Fk + c) * gradient (elemAEGDObjectiveRoot f c) (elemAEGDIter f c η θ₀ j) i ^ 2 := by
    intro j hj
    have hsq := sq_gradient_elemAEGDObjectiveRoot_apply (hf (elemAEGDIter f c η θ₀ j))
      (hpos (elemAEGDIter f c η θ₀ j)) i
    have hle : f (elemAEGDIter f c η θ₀ j) + c ≤ Fk + c :=
      add_le_add (Finset.le_sup' (fun m ↦ f (elemAEGDIter f c η θ₀ m)) hj) le_rfl
    have hdiv : 4 * (f (elemAEGDIter f c η θ₀ j) + c) *
          gradient (elemAEGDObjectiveRoot f c) (elemAEGDIter f c η θ₀ j) i ^ 2 ≤
        4 * (Fk + c) *
          gradient (elemAEGDObjectiveRoot f c) (elemAEGDIter f c η θ₀ j) i ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by norm_num)) (sq_nonneg _)
    have hne : 4 * (f (elemAEGDIter f c η θ₀ j) + c) ≠ 0 := by
      linarith [hpos (elemAEGDIter f c η θ₀ j)]
    rw [hsq, mul_div_cancel₀ _ hne] at hdiv
    rwa [hsq]
  have hsum : (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, gradient f (elemAEGDIter f c η θ₀ j) i ^ 2 ≤
      4 * (Fk + c) * ((k : ℝ)⁻¹ * ∑ j ∈ Finset.range k,
        gradient (elemAEGDObjectiveRoot f c) (elemAEGDIter f c η θ₀ j) i ^ 2) := by
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hcoord
  have havg := elemAEGD_avg_grad_root_sq_le f c hη θ₀ hk (hpos θ₀) i
  have hrpos : 0 < elemAEGDEnergy f c η θ₀ k i := elemAEGDEnergy_pos (hpos θ₀) hη.le k i
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  calc
    (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, gradient f (elemAEGDIter f c η θ₀ j) i ^ 2
        ≤ 4 * (Fk + c) *
            (Real.sqrt (f θ₀ + c) / (2 * η * k * elemAEGDEnergy f c η θ₀ k i)) :=
          hsum.trans (mul_le_mul_of_nonneg_left havg (by positivity))
    _ = 2 * Real.sqrt (f θ₀ + c) * (Fk + c) / (η * k * elemAEGDEnergy f c η θ₀ k i) := by
        have hne : η * k * elemAEGDEnergy f c η θ₀ k i ≠ 0 := by positivity
        field_simp; ring

/-- Unconditional minimum-over-window bound for `(∂_i f(θ_j))^2` against the running average. -/
theorem elemAEGD_inf_grad_sq_le (f : EuclideanSpace ℝ (Fin n) → ℝ) (c η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : 0 < k) (i : Fin n) :
    (Finset.range k).inf' (Finset.nonempty_range_iff.2 hk.ne')
        (fun j ↦ gradient f (elemAEGDIter f c η θ₀ j) i ^ 2) ≤
      (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, gradient f (elemAEGDIter f c η θ₀ j) i ^ 2 := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  rw [← div_eq_inv_mul, le_div_iff₀ hkpos]
  calc
    (Finset.range k).inf' (Finset.nonempty_range_iff.2 hk.ne')
        (fun j ↦ gradient f (elemAEGDIter f c η θ₀ j) i ^ 2) * k
        = ∑ _j ∈ Finset.range k,
            (Finset.range k).inf' (Finset.nonempty_range_iff.2 hk.ne')
              (fun j ↦ gradient f (elemAEGDIter f c η θ₀ j) i ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ j ∈ Finset.range k, gradient f (elemAEGDIter f c η θ₀ j) i ^ 2 :=
        Finset.sum_le_sum fun j hj ↦ Finset.inf'_le _ hj

/-- Minimum coordinate energy `\min_i r_{k,i}` across coordinates (requires `[NeZero n]`). -/
def elemAEGDMinEnergy [NeZero n] (f : EuclideanSpace ℝ (Fin n) → ℝ) (c η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (elemAEGDEnergy f c η θ₀ k)

/-- Definitional formula for `elemAEGDMinEnergy`. -/
theorem elemAEGDMinEnergy_def [NeZero n] (f : EuclideanSpace ℝ (Fin n) → ℝ) (c η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    elemAEGDMinEnergy f c η θ₀ k =
      Finset.univ.inf' Finset.univ_nonempty (elemAEGDEnergy f c η θ₀ k) := rfl

/-- Positivity of `elemAEGDMinEnergy` when `0 < f θ₀ + c` and `0 ≤ η`. -/
theorem elemAEGDMinEnergy_pos [NeZero n] {f : EuclideanSpace ℝ (Fin n) → ℝ} {c η : ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin n)} (hpos : 0 < f θ₀ + c) (hη : 0 ≤ η) (k : ℕ) :
    0 < elemAEGDMinEnergy f c η θ₀ k := by
  rw [elemAEGDMinEnergy_def, Finset.lt_inf'_iff]
  exact fun i _ ↦ elemAEGDEnergy_pos hpos hη k i

/-- Upper bound `elemAEGDMinEnergy f c η θ₀ k ≤ elemAEGDEnergy f c η θ₀ k i`. -/
theorem elemAEGDMinEnergy_le [NeZero n] (f : EuclideanSpace ℝ (Fin n) → ℝ) (c η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) (i : Fin n) :
    elemAEGDMinEnergy f c η θ₀ k ≤ elemAEGDEnergy f c η θ₀ k i :=
  Finset.inf'_le _ (Finset.mem_univ i)

/-- Rate constant `c_0 = μ η / \sqrt{f(θ_{k_0}) + c}` for element-wise AEGD under PL. -/
def elemAEGDC0 (μ η : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    (θk₀ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  μ * η / elemAEGDObjectiveRoot f c θk₀

/-- Definitional formula for `elemAEGDC0`. -/
theorem elemAEGDC0_def (μ η : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    (θk₀ : EuclideanSpace ℝ (Fin n)) :
    elemAEGDC0 μ η f c θk₀ = μ * η / elemAEGDObjectiveRoot f c θk₀ := rfl

/-- Rate constant `c_1 = \sqrt{f(θ_{k_0}) + c} / η` for element-wise AEGD on convex problems. -/
def elemAEGDC1 (η : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    (θk₀ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  elemAEGDObjectiveRoot f c θk₀ / η

/-- Definitional formula for `elemAEGDC1`. -/
theorem elemAEGDC1_def (η : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    (θk₀ : EuclideanSpace ℝ (Fin n)) :
    elemAEGDC1 η f c θk₀ = elemAEGDObjectiveRoot f c θk₀ / η := rfl

/-- Rate constant `c_2 = α η / \sqrt{f(θ_{k_0}) + c}` for strongly convex objectives. -/
def elemAEGDC2 (α η : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    (θk₀ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  α * η / elemAEGDObjectiveRoot f c θk₀

/-- Definitional formula for `elemAEGDC2`. -/
theorem elemAEGDC2_def (α η : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    (θk₀ : EuclideanSpace ℝ (Fin n)) :
    elemAEGDC2 α η f c θk₀ = α * η / elemAEGDObjectiveRoot f c θk₀ := rfl

end GradientBounds

end Papers.arxiv_2010_05109

end
