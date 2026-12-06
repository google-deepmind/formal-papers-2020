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

public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Global Adaptive Gradient Descent with Energy (AEGD)

Formalization of the global (scalar-energy) AEGD method on a real Hilbert space `E` (including
`EuclideanSpace ℝ (Fin n)`), covering the energy square root `energyRoot`, continuous invariant
energy quadratization (IEQ) ODE laws, explicit/implicit AEGD equivalences, unconditional energy
stability, gradient and objective convergence rates (nonconvex, Polyak–Łojasiewicz, convex, and
strongly convex), and sufficient energy-positivity thresholds, proved under standard Lean axioms.

## Main declarations

* Section 2 (energy root, continuous IEQ flow, and global AEGD): `energyRoot`,
  `hasGradientAt_energyRoot`, `gradient_energyRoot_eq`, `gradient_eq_two_energyRoot_smul_gradient`,
  `hasDerivAt_sq_of_ieqFlow`, `hasDerivAt_sub_energyRoot_of_ieqFlow`, `eq_energyRoot_of_ieqFlow`,
  `deriv_eq_neg_gradient_of_ieqFlow`, `one_div_sub_one_eq_one_iff`, `globalAEGDState`,
  `globalAEGDIter`, `globalAEGDEnergy`, `globalAEGDStepSize`, `globalAEGDEnergy_succ_sub`,
  `globalAEGD_eq_explicit_of_implicit`, `globalAEGDIter_succ_eq_sub_stepSize_smul`.
* Section 3.1 (unconditional energy stability): `globalAEGDEnergy_sq_succ`,
  `globalAEGDEnergy_antitone`, `globalAEGDEnergy_succ_lt_iff`, `globalAEGDEnergyLim`,
  `tendsto_globalAEGDEnergyLim`, `globalAEGDEnergyLim_lt_iff`,
  `hasSum_energy_diff_sq_add_norm_step_sq`, `summable_norm_globalAEGDIter_succ_sub_sq`,
  `tsum_norm_globalAEGDIter_succ_sub_sq_le`, `tendsto_norm_globalAEGDIter_succ_sub`,
  `exists_norm_globalAEGDIter_succ_sub_le`.
* Section 3.2 (convergence and rates): `globalAEGDC0`, `globalAEGDC1`, `globalAEGDC2`,
  `mean_sq_gradient_energyRoot_le`, `mean_sq_gradient_le`, `sub_le_exp_of_isPolyakLojasiewicz`,
  `sum_norm_globalAEGDIter_sub_le_of_isPolyakLojasiewicz`,
  `summable_norm_globalAEGDIter_sub_of_isPolyakLojasiewicz`,
  `tsum_norm_globalAEGDIter_sub_le_of_isPolyakLojasiewicz`,
  `tendsto_globalAEGDIter_of_isPolyakLojasiewicz`, `sub_le_of_convexOn_of_hasLipschitzGrad`,
  `norm_sub_le_exp_of_strongConvexOn_of_hasLipschitzGrad`, and `*_energyLim_*` corollaries.
* Section 3.3 (energy behavior & thresholds): `energySmoothConst`, `globalAEGDTau`,
  `globalAEGDTauFrom`, `hasLipschitzGrad_energyRoot`, `energyLim_quadratic_ineq`,
  `globalAEGDTau_lt_energyLim`, `energyLim_pos_of_le_globalAEGDTau`,
  `energyLim_pos_of_le_globalAEGDTauFrom`, and `globalAEGDEnergy_not_strictAnti_example`.

## Source correspondence

From `AEGD_article_revised.tex` (`arXiv:2010.05109`):
Section 2 (, , , Remark 2.1), Section 3.1 ((i),
, , Remark 3.2), Section 3.2 (, ,
, , Remarks 3.4 & 3.5(2)), and Section 3.3 (,
, Lemma 3.7, Remark 3.8 ).

## Formalization Notes

* Non-strict energy decrease ((i) and  in
  `AEGD_article_revised.tex`): the source states that `r_k` is
  strictly decreasing (`r_k > r^*`). When an iterate lands on a stationary point
  (`gradient f (θ k) = 0`), the explicit update leaves `r_{k+1} = r_k = r^*` (even from a
  non-stationary start `θ₀ = 1` on `f(x) = x^2 / 2`, `c = 1/2`, `η = 2`, hitting `θ₁ = 0` in one
  step; proved in `globalAEGDEnergy_not_strictAnti_example`). Thus `r_k` is `Antitone`, with
  `r_{k+1} < r_k ↔ gradient f (θ k) ≠ 0` and `r^* < r_k ↔ ∃ m ≥ k, gradient f (θ m) ≠ 0`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2010_05109

/-! ### Section 2: Energy Root Function, Continuous IEQ Flow, and Global AEGD -/

section EnergyRoot

variable {E : Type*}

/-- Energy square root `g(θ) = \sqrt{f(θ) + c}` for the AEGD invariant energy quadratization. -/
def energyRoot (f : E → ℝ) (c : ℝ) (θ : E) : ℝ :=
  Real.sqrt (f θ + c)

/-- Definitional formula for `energyRoot`. -/
theorem energyRoot_def (f : E → ℝ) (c : ℝ) (θ : E) :
    energyRoot f c θ = Real.sqrt (f θ + c) := rfl

/-- `energyRoot` is always nonnegative. -/
theorem energyRoot_nonneg (f : E → ℝ) (c : ℝ) (θ : E) : 0 ≤ energyRoot f c θ :=
  Real.sqrt_nonneg _

/-- `energyRoot` is strictly positive whenever `0 < f θ + c`. -/
theorem energyRoot_pos {f : E → ℝ} {c : ℝ} {θ : E} (hf : 0 < f θ + c) : 0 < energyRoot f c θ :=
  Real.sqrt_pos.mpr hf

/-- Squaring `energyRoot f c θ` recovers `f θ + c` when `0 ≤ f θ + c`. -/
@[simp, grind =]
theorem sq_energyRoot {f : E → ℝ} {c : ℝ} {θ : E} (hf : 0 ≤ f θ + c) :
    energyRoot f c θ ^ 2 = f θ + c := Real.sq_sqrt hf

end EnergyRoot

section EnergyRootGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Chain-rule gradient of `energyRoot f c` at `θ` when `f` is differentiable at `θ` and
`0 < f θ + c`. -/
theorem hasGradientAt_energyRoot {f : E → ℝ} {c : ℝ} {θ : E}
    (hf : DifferentiableAt ℝ f θ) (hpos : 0 < f θ + c) :
    HasGradientAt (energyRoot f c) ((2 * energyRoot f c θ)⁻¹ • gradient f θ) θ := by
  have hcomp := (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt θ
    (hf.hasGradientAt.hasFDerivAt.add_const c)
  rw [one_div, ← map_smul] at hcomp; exact hasGradientAt_iff_hasFDerivAt.mpr hcomp

/-- Exact gradient formula `∇(energyRoot f c) θ = (2 * energyRoot f c θ)⁻¹ • ∇f θ`. -/
theorem gradient_energyRoot_eq {f : E → ℝ} {c : ℝ} {θ : E}
    (hf : DifferentiableAt ℝ f θ) (hpos : 0 < f θ + c) :
    gradient (energyRoot f c) θ = (2 * energyRoot f c θ)⁻¹ • gradient f θ :=
  (hasGradientAt_energyRoot hf hpos).gradient

/-- Recovery of `∇f θ` as `(2 * energyRoot f c θ) • ∇(energyRoot f c) θ`. -/
theorem gradient_eq_two_energyRoot_smul_gradient {f : E → ℝ} {c : ℝ} {θ : E}
    (hf : DifferentiableAt ℝ f θ) (hpos : 0 < f θ + c) :
    gradient f θ = (2 * energyRoot f c θ) • gradient (energyRoot f c) θ := by
  rw [gradient_energyRoot_eq hf hpos, smul_inv_smul₀ (mul_pos two_pos (energyRoot_pos hpos)).ne']

end EnergyRootGradient

section ContinuousIEQ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Quadratic energy dissipation `\frac{d}{dt}(r^2) = -‖\dot{θ}‖^2` along the continuous IEQ
flow `\dot{θ} = -2 r ∇g(θ)`, `\dot{r} = ⟪∇g(θ), \dot{θ}⟫`. -/
theorem hasDerivAt_sq_of_ieqFlow {f : E → ℝ} {c : ℝ} {θ : ℝ → E} {r : ℝ → ℝ} {t : ℝ}
    (hθ : HasDerivAt θ (-((2 * r t) • gradient (energyRoot f c) (θ t))) t)
    (hr : HasDerivAt r ⟪gradient (energyRoot f c) (θ t), deriv θ t⟫_ℝ t) :
    HasDerivAt (fun s ↦ r s ^ 2) (-‖deriv θ t‖ ^ 2) t := by
  have hsq : HasDerivAt (fun s ↦ r s ^ 2)
      (2 * r t * ⟪gradient (energyRoot f c) (θ t), deriv θ t⟫_ℝ) t := by
    simpa [pow_one, mul_assoc] using hr.fun_pow 2
  have hrhs : 2 * r t * ⟪gradient (energyRoot f c) (θ t), deriv θ t⟫_ℝ = -‖deriv θ t‖ ^ 2 := by
    rw [hθ.deriv, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  rwa [hrhs] at hsq

/-- Along a differentiable IEQ flow with `0 < f (θ t) + c`, the difference `r(t) - g(θ(t))` has
zero time derivative. -/
theorem hasDerivAt_sub_energyRoot_of_ieqFlow {f : E → ℝ} {c : ℝ} {θ : ℝ → E} {r : ℝ → ℝ} {t : ℝ}
    (hθ : HasDerivAt θ (-((2 * r t) • gradient (energyRoot f c) (θ t))) t)
    (hr : HasDerivAt r ⟪gradient (energyRoot f c) (θ t), deriv θ t⟫_ℝ t)
    (hfθ : DifferentiableAt ℝ f (θ t)) (hpos : 0 < f (θ t) + c) :
    HasDerivAt (fun s ↦ r s - energyRoot f c (θ s)) 0 t := by
  have hcomp := (PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL.mp
    (hasGradientAt_energyRoot hfθ hpos)).comp_hasDerivAt t hθ
  simp only [Function.comp_def, innerSL_apply_apply] at hcomp
  rw [← gradient_energyRoot_eq hfθ hpos, ← hθ.deriv] at hcomp
  simpa using hr.fun_sub hcomp

/-- Level-set invariance `r(t) = g(θ(t))` for the continuous IEQ system whenever `r(0) = g(θ(0))`.
-/
theorem eq_energyRoot_of_ieqFlow {f : E → ℝ} {c : ℝ} {θ : ℝ → E} {r : ℝ → ℝ}
    (hθ : ∀ t, HasDerivAt θ (-((2 * r t) • gradient (energyRoot f c) (θ t))) t)
    (hr : ∀ t, HasDerivAt r ⟪gradient (energyRoot f c) (θ t), deriv θ t⟫_ℝ t)
    (hf : ∀ t, DifferentiableAt ℝ f (θ t)) (hpos : ∀ t, 0 < f (θ t) + c)
    (h0 : r 0 = energyRoot f c (θ 0)) (t : ℝ) :
    r t = energyRoot f c (θ t) := by
  have hconst := is_const_of_deriv_eq_zero
    (fun s ↦ (hasDerivAt_sub_energyRoot_of_ieqFlow (hθ s) (hr s) (hf s) (hpos s)).differentiableAt)
    (fun s ↦ (hasDerivAt_sub_energyRoot_of_ieqFlow (hθ s) (hr s) (hf s) (hpos s)).deriv) t 0
  linarith

/-- On the invariant manifold `r(t) = g(θ(t))`, the IEQ velocity recovers the first-order gradient
flow `\dot{θ}(t) = -∇f(θ(t))`. -/
theorem deriv_eq_neg_gradient_of_ieqFlow {f : E → ℝ} {c : ℝ} {θ : ℝ → E} {r : ℝ → ℝ} {t : ℝ}
    (hθ : HasDerivAt θ (-((2 * r t) • gradient (energyRoot f c) (θ t))) t)
    (hrg : r t = energyRoot f c (θ t))
    (hfθ : DifferentiableAt ℝ f (θ t)) (hpos : 0 < f (θ t) + c) :
    deriv θ t = -gradient f (θ t) := by
  rw [hθ.deriv, hrg, ← gradient_eq_two_energyRoot_smul_gradient hfθ hpos]

end ContinuousIEQ

/-- For `α ∈ (0, 1)`, the IEQ power exponent `1 / α - 1` equals `1` (yielding a linear energy
update) if and only if `α = 1 / 2`. -/
theorem one_div_sub_one_eq_one_iff {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    1 / α - 1 = 1 ↔ α = 1 / 2 := by
  have hα0 : α ≠ 0 := hα.1.ne'
  exact ⟨fun h ↦ by
    have h2 : α * (1 / α) = α * 2 := congrArg (α * ·) (by linarith : 1 / α = 2)
    rw [mul_one_div_cancel hα0] at h2; linarith, by rintro rfl; norm_num⟩

section GlobalAEGDDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- State `(θ_k, r_k)` of the explicit global AEGD scheme starting from `(θ₀, \sqrt{f(θ₀)+c})`.
-/
def globalAEGDState (f : E → ℝ) (c η : ℝ) (θ₀ : E) : ℕ → E × ℝ
  | 0 => (θ₀, energyRoot f c θ₀)
  | k + 1 =>
    let (θ, r) := globalAEGDState f c η θ₀ k
    let gGrad := gradient (energyRoot f c) θ
    let r' := r / (1 + 2 * η * ‖gGrad‖ ^ 2)
    (θ - (2 * η * r') • gGrad, r')

/-- Parameter iterate `θ_k` of global AEGD. -/
def globalAEGDIter (f : E → ℝ) (c η : ℝ) (θ₀ : E) (k : ℕ) : E := (globalAEGDState f c η θ₀ k).1

/-- Energy iterate `r_k` of global AEGD. -/
def globalAEGDEnergy (f : E → ℝ) (c η : ℝ) (θ₀ : E) (k : ℕ) : ℝ := (globalAEGDState f c η θ₀ k).2

/-- Definitional formula for `globalAEGDIter`. -/
theorem globalAEGDIter_def (f : E → ℝ) (c η : ℝ) (θ₀ : E) (k : ℕ) :
    globalAEGDIter f c η θ₀ k = (globalAEGDState f c η θ₀ k).1 := rfl

/-- Definitional formula for `globalAEGDEnergy`. -/
theorem globalAEGDEnergy_def (f : E → ℝ) (c η : ℝ) (θ₀ : E) (k : ℕ) :
    globalAEGDEnergy f c η θ₀ k = (globalAEGDState f c η θ₀ k).2 := rfl

/-- Initial parameter iterate `θ_0 = θ₀`. -/
@[simp, grind =] theorem globalAEGDIter_zero (f : E → ℝ) (c η : ℝ) (θ₀ : E) :
    globalAEGDIter f c η θ₀ 0 = θ₀ := rfl

/-- Initial energy iterate `r_0 = energyRoot f c θ₀`. -/
@[simp, grind =] theorem globalAEGDEnergy_zero (f : E → ℝ) (c η : ℝ) (θ₀ : E) :
    globalAEGDEnergy f c η θ₀ 0 = energyRoot f c θ₀ := rfl

/-- Explicit successor relation for the global AEGD energy `r_{k+1}`. -/
@[simp, grind =] theorem globalAEGDEnergy_succ (f : E → ℝ) (c η : ℝ) (θ₀ : E) (k : ℕ) :
    globalAEGDEnergy f c η θ₀ (k + 1) = globalAEGDEnergy f c η θ₀ k /
      (1 + 2 * η * ‖gradient (energyRoot f c) (globalAEGDIter f c η θ₀ k)‖ ^ 2) := rfl

/-- Explicit successor relation for the global AEGD parameter `θ_{k+1}`. -/
@[simp, grind =] theorem globalAEGDIter_succ (f : E → ℝ) (c η : ℝ) (θ₀ : E) (k : ℕ) :
    globalAEGDIter f c η θ₀ (k + 1) = globalAEGDIter f c η θ₀ k -
      (2 * η * globalAEGDEnergy f c η θ₀ (k + 1)) •
        gradient (energyRoot f c) (globalAEGDIter f c η θ₀ k) := rfl

/-- Nonnegativity of `globalAEGDEnergy` for `0 ≤ η`. -/
theorem globalAEGDEnergy_nonneg (f : E → ℝ) (c : ℝ) {η : ℝ} (hη : 0 ≤ η) (θ₀ : E) (k : ℕ) :
    0 ≤ globalAEGDEnergy f c η θ₀ k := by
  induction k with | zero => exact energyRoot_nonneg f c θ₀ | succ k ih =>
    rw [globalAEGDEnergy_succ]; exact div_nonneg ih (by positivity)

/-- Strict positivity of `globalAEGDEnergy` for `0 ≤ η` when `0 < f θ₀ + c`. -/
theorem globalAEGDEnergy_pos {f : E → ℝ} {c η : ℝ} {θ₀ : E}
    (hf0 : 0 < f θ₀ + c) (hη : 0 ≤ η) (k : ℕ) : 0 < globalAEGDEnergy f c η θ₀ k := by
  induction k with | zero => exact energyRoot_pos hf0 | succ k ih =>
    rw [globalAEGDEnergy_succ]; exact div_pos ih (by positivity)

/-- Implicit-linear energy equation `r_{k+1} - r_k = ⟪∇g(θ_k), θ_{k+1} - θ_k⟫` satisfied by
explicit global AEGD iterates whenever `0 ≤ η`. -/
theorem globalAEGDEnergy_succ_sub (f : E → ℝ) (c : ℝ) {η : ℝ} (hη : 0 ≤ η) (θ₀ : E) (k : ℕ) :
    globalAEGDEnergy f c η θ₀ (k + 1) - globalAEGDEnergy f c η θ₀ k =
      ⟪gradient (energyRoot f c) (globalAEGDIter f c η θ₀ k),
        globalAEGDIter f c η θ₀ (k + 1) - globalAEGDIter f c η θ₀ k⟫_ℝ := by
  set gGrad := gradient (energyRoot f c) (globalAEGDIter f c η θ₀ k)
  have hden_ne : 1 + 2 * η * ‖gGrad‖ ^ 2 ≠ 0 := (by positivity : 0 < 1 + 2 * η * ‖gGrad‖ ^ 2).ne'
  rw [show globalAEGDIter f c η θ₀ (k + 1) - globalAEGDIter f c η θ₀ k =
      -((2 * η * globalAEGDEnergy f c η θ₀ (k + 1)) • gGrad) by rw [globalAEGDIter_succ]; abel,
    inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, globalAEGDEnergy_succ]
  field_simp; ring

/-- Converse equivalence: any `(θ', r')` solving the implicit-linear global AEGD equations with
`0 ≤ η` equals the explicit global AEGD update. -/
theorem globalAEGD_eq_explicit_of_implicit {f : E → ℝ} {c η : ℝ} (hη : 0 ≤ η)
    {θ θ' : E} {r r' : ℝ}
    (hθ : θ' = θ - (2 * η * r') • gradient (energyRoot f c) θ)
    (hr : r' - r = ⟪gradient (energyRoot f c) θ, θ' - θ⟫_ℝ) :
    r' = r / (1 + 2 * η * ‖gradient (energyRoot f c) θ‖ ^ 2) ∧
      θ' = θ - (2 * η * r') • gradient (energyRoot f c) θ := by
  set gGrad := gradient (energyRoot f c) θ
  have hden_pos : 0 < 1 + 2 * η * ‖gGrad‖ ^ 2 := by positivity
  rw [show θ' - θ = -((2 * η * r') • gGrad) by rw [hθ]; abel, inner_neg_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq] at hr
  exact ⟨eq_div_of_mul_eq hden_pos.ne' (by linarith), hθ⟩

/-- Effective learning rate `η_k = η * r_{k+1} / g(θ_k)` of global AEGD. -/
def globalAEGDStepSize (f : E → ℝ) (c η : ℝ) (θ₀ : E) (k : ℕ) : ℝ :=
  η * globalAEGDEnergy f c η θ₀ (k + 1) / energyRoot f c (globalAEGDIter f c η θ₀ k)

/-- Definitional formula for `globalAEGDStepSize`. -/
theorem globalAEGDStepSize_def (f : E → ℝ) (c η : ℝ) (θ₀ : E) (k : ℕ) :
    globalAEGDStepSize f c η θ₀ k =
      η * globalAEGDEnergy f c η θ₀ (k + 1) / energyRoot f c (globalAEGDIter f c η θ₀ k) := rfl

/-- Nonnegativity of `globalAEGDStepSize` when `0 ≤ η`. -/
theorem globalAEGDStepSize_nonneg (f : E → ℝ) (c : ℝ) {η : ℝ} (hη : 0 ≤ η) (θ₀ : E) (k : ℕ) :
    0 ≤ globalAEGDStepSize f c η θ₀ k :=
  div_nonneg (mul_nonneg hη (globalAEGDEnergy_nonneg f c hη θ₀ (k + 1))) (energyRoot_nonneg f c _)

/-- Strict positivity of `globalAEGDStepSize` when `0 < η`, `0 < f θ₀ + c`, and
`0 < f (θ k) + c`. -/
theorem globalAEGDStepSize_pos {f : E → ℝ} {c η : ℝ} (hη : 0 < η) {θ₀ : E}
    (hf0 : 0 < f θ₀ + c) {k : ℕ} (hfk : 0 < f (globalAEGDIter f c η θ₀ k) + c) :
    0 < globalAEGDStepSize f c η θ₀ k :=
  div_pos (mul_pos hη (globalAEGDEnergy_pos hf0 hη.le (k + 1))) (energyRoot_pos hfk)

/-- Variable-stepsize gradient-descent reformulation at step `k` assuming differentiability and
energy positivity at `θ k`. -/
theorem globalAEGDIter_succ_eq_sub_stepSize_smul_at {f : E → ℝ} {c η : ℝ} {θ₀ : E} {k : ℕ}
    (hf : DifferentiableAt ℝ f (globalAEGDIter f c η θ₀ k))
    (hpos : 0 < f (globalAEGDIter f c η θ₀ k) + c) :
    globalAEGDIter f c η θ₀ (k + 1) =
      globalAEGDIter f c η θ₀ k -
        globalAEGDStepSize f c η θ₀ k • gradient f (globalAEGDIter f c η θ₀ k) := by
  rw [globalAEGDIter_succ, globalAEGDStepSize_def, gradient_energyRoot_eq hf hpos, smul_smul]
  have hgpos : energyRoot f c (globalAEGDIter f c η θ₀ k) ≠ 0 := (energyRoot_pos hpos).ne'
  congr 2; field_simp

/-- Variable-stepsize gradient-descent reformulation `θ_{k+1} = θ_k - η_k ∇f(θ_k)`. -/
theorem globalAEGDIter_succ_eq_sub_stepSize_smul {f : E → ℝ} {c : ℝ}
    (hf : Differentiable ℝ f) (hpos : ∀ θ : E, 0 < f θ + c) (η : ℝ) (θ₀ : E) (k : ℕ) :
    globalAEGDIter f c η θ₀ (k + 1) =
      globalAEGDIter f c η θ₀ k -
        globalAEGDStepSize f c η θ₀ k • gradient f (globalAEGDIter f c η θ₀ k) :=
  globalAEGDIter_succ_eq_sub_stepSize_smul_at (hf _) (hpos _)

end GlobalAEGDDefs

/-! ### Section 3.1: Unconditional Energy Stability -/

section EnergyStability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Exact discrete energy identity `r_{k+1}^2 = r_k^2 - (r_{k+1} - r_k)^2 - η⁻¹ ‖θ_{k+1} - θ_k‖^2`
valid unconditionally for any `0 < η`. -/
theorem globalAEGDEnergy_sq_succ (f : E → ℝ) (c : ℝ) {η : ℝ} (hη : 0 < η) (θ₀ : E) (k : ℕ) :
    globalAEGDEnergy f c η θ₀ (k + 1) ^ 2 =
      globalAEGDEnergy f c η θ₀ k ^ 2 -
        (globalAEGDEnergy f c η θ₀ (k + 1) - globalAEGDEnergy f c η θ₀ k) ^ 2 -
        η⁻¹ * ‖globalAEGDIter f c η θ₀ (k + 1) - globalAEGDIter f c η θ₀ k‖ ^ 2 := by
  set θ := globalAEGDIter f c η θ₀ k; set θ' := globalAEGDIter f c η θ₀ (k + 1)
  set r := globalAEGDEnergy f c η θ₀ k; set r' := globalAEGDEnergy f c η θ₀ (k + 1)
  set gGrad := gradient (energyRoot f c) θ
  have h1 : r' - r = ⟪gGrad, θ' - θ⟫_ℝ := globalAEGDEnergy_succ_sub f c hη.le θ₀ k
  have hdiff : θ' - θ = -((2 * η * r') • gGrad) := by
    dsimp only [θ', θ, r', gGrad]; rw [globalAEGDIter_succ]; abel
  have hnorm : ‖θ' - θ‖ ^ 2 = (2 * η * r') ^ 2 * ‖gGrad‖ ^ 2 := by
    rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hinner : 2 * r' * (r' - r) = -η⁻¹ * ‖θ' - θ‖ ^ 2 := by
    rw [hnorm, h1, hdiff, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hη0 := hη.ne'; field_simp
  linarith

/-- Energy sequence `k ↦ globalAEGDEnergy f c η θ₀ k` is antitone for any `0 ≤ η`. -/
theorem globalAEGDEnergy_antitone (f : E → ℝ) (c : ℝ) {η : ℝ} (hη : 0 ≤ η) (θ₀ : E) :
    Antitone (globalAEGDEnergy f c η θ₀) :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [globalAEGDEnergy_succ]
    exact div_le_self (globalAEGDEnergy_nonneg f c hη θ₀ k) (le_add_of_nonneg_right (by positivity))

/-- Exact strict-decrease characterization for `r_k` in terms of `∇g(θ_k)`:
`r_{k+1} < r_k ↔ gradient (energyRoot f c) (θ_k) ≠ 0`. -/
theorem globalAEGDEnergy_succ_lt_iff {f : E → ℝ} {c η : ℝ} (hη : 0 < η) {θ₀ : E}
    (hf0 : 0 < f θ₀ + c) (k : ℕ) :
    globalAEGDEnergy f c η θ₀ (k + 1) < globalAEGDEnergy f c η θ₀ k ↔
      gradient (energyRoot f c) (globalAEGDIter f c η θ₀ k) ≠ 0 := by
  have hrk := globalAEGDEnergy_pos hf0 hη.le k
  rw [globalAEGDEnergy_succ, div_lt_iff₀ (by positivity)]
  refine ⟨fun hlt h0 ↦ by simp [h0] at hlt, fun hne ↦ ?_⟩
  have hpos_term : 0 < 2 * η * ‖gradient (energyRoot f c) (globalAEGDIter f c η θ₀ k)‖ ^ 2 :=
    mul_pos (mul_pos two_pos hη) (sq_pos_of_pos (norm_pos_iff.mpr hne))
  nlinarith

/-- Exact strict-decrease characterization for `r_k` in terms of `∇f(θ_k)`. -/
theorem globalAEGDEnergy_succ_lt_iff_gradient_ne_zero {f : E → ℝ} {c η : ℝ} (hη : 0 < η) {θ₀ : E}
    (hf0 : 0 < f θ₀ + c) {k : ℕ} (hfk_diff : DifferentiableAt ℝ f (globalAEGDIter f c η θ₀ k))
    (hfk_pos : 0 < f (globalAEGDIter f c η θ₀ k) + c) :
    globalAEGDEnergy f c η θ₀ (k + 1) < globalAEGDEnergy f c η θ₀ k ↔
      gradient f (globalAEGDIter f c η θ₀ k) ≠ 0 := by
  rw [globalAEGDEnergy_succ_lt_iff hη hf0 k, gradient_energyRoot_eq hfk_diff hfk_pos, ne_eq,
    smul_eq_zero, inv_eq_zero, or_iff_right (mul_pos two_pos (energyRoot_pos hfk_pos)).ne']

/-- Canonical limit `r^* = \inf_k r_k` of the global AEGD energy sequence. -/
def globalAEGDEnergyLim (f : E → ℝ) (c η : ℝ) (θ₀ : E) : ℝ :=
  ⨅ k : ℕ, globalAEGDEnergy f c η θ₀ k

/-- Definitional formula for `globalAEGDEnergyLim`. -/
theorem globalAEGDEnergyLim_def (f : E → ℝ) (c η : ℝ) (θ₀ : E) :
    globalAEGDEnergyLim f c η θ₀ = ⨅ k : ℕ, globalAEGDEnergy f c η θ₀ k := rfl

private lemma bddBelow_range_globalAEGDEnergy (f : E → ℝ) (c : ℝ) {η : ℝ} (hη : 0 ≤ η) (θ₀ : E) :
    BddBelow (Set.range (globalAEGDEnergy f c η θ₀)) :=
  ⟨0, by rintro _ ⟨k, rfl⟩; exact globalAEGDEnergy_nonneg f c hη θ₀ k⟩

/-- Convergence `r_k → r^*` as `k → ∞` for any `0 ≤ η`. -/
theorem tendsto_globalAEGDEnergyLim (f : E → ℝ) (c : ℝ) {η : ℝ} (hη : 0 ≤ η) (θ₀ : E) :
    Tendsto (globalAEGDEnergy f c η θ₀) atTop (𝓝 (globalAEGDEnergyLim f c η θ₀)) :=
  tendsto_atTop_ciInf (globalAEGDEnergy_antitone f c hη θ₀)
    (bddBelow_range_globalAEGDEnergy f c hη θ₀)

/-- Nonnegativity `0 ≤ r^*` of the limiting energy for `0 ≤ η`. -/
theorem globalAEGDEnergyLim_nonneg (f : E → ℝ) (c : ℝ) {η : ℝ} (hη : 0 ≤ η) (θ₀ : E) :
    0 ≤ globalAEGDEnergyLim f c η θ₀ := le_ciInf fun k ↦ globalAEGDEnergy_nonneg f c hη θ₀ k

/-- Every energy iterate dominates the limit: `r^* ≤ r_k` for `0 ≤ η`. -/
theorem globalAEGDEnergyLim_le (f : E → ℝ) (c : ℝ) {η : ℝ} (hη : 0 ≤ η) (θ₀ : E) (k : ℕ) :
    globalAEGDEnergyLim f c η θ₀ ≤ globalAEGDEnergy f c η θ₀ k :=
  ciInf_le (bddBelow_range_globalAEGDEnergy f c hη θ₀) k

/-- Strict inequality `r^* < r_k` holds if and only if some step `m ≥ k` has `∇f(θ_m) ≠ 0`. -/
theorem globalAEGDEnergyLim_lt_iff {f : E → ℝ} {c η : ℝ} (hη : 0 < η)
    (hf : Differentiable ℝ f) (hpos : ∀ θ : E, 0 < f θ + c) (θ₀ : E) (k : ℕ) :
    globalAEGDEnergyLim f c η θ₀ < globalAEGDEnergy f c η θ₀ k ↔
      ∃ m ≥ k, gradient f (globalAEGDIter f c η θ₀ m) ≠ 0 := by
  constructor
  · intro hlt; by_contra! hzero
    have hconst : ∀ m ≥ k, globalAEGDEnergy f c η θ₀ m = globalAEGDEnergy f c η θ₀ k := by
      intro m hm; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
      induction d with
      | zero => rfl
      | succ d ih =>
        rw [← add_assoc, globalAEGDEnergy_succ, gradient_energyRoot_eq (hf _) (hpos _),
          hzero (k + d) (Nat.le_add_right k d), smul_zero, norm_zero, zero_pow two_ne_zero,
          mul_zero, add_zero, div_one]
        exact ih (Nat.le_add_right k d)
    have hlim_ge : globalAEGDEnergy f c η θ₀ k ≤ globalAEGDEnergyLim f c η θ₀ :=
      ge_of_tendsto (tendsto_globalAEGDEnergyLim f c hη.le θ₀)
        (eventually_ge_atTop k |>.mono fun m hm ↦ (hconst m hm).ge)
    linarith
  · rintro ⟨m, hm, hgrad⟩
    have hlt :=
      (globalAEGDEnergy_succ_lt_iff_gradient_ne_zero hη (hpos θ₀) (hf _) (hpos _)).mpr hgrad
    linarith [globalAEGDEnergyLim_le f c hη.le θ₀ (m + 1),
      globalAEGDEnergy_antitone f c hη.le θ₀ hm]

private lemma sum_range_energy_diff_sq_add_norm_step_sq (f : E → ℝ) (c : ℝ) {η : ℝ} (hη : 0 < η)
    (θ₀ : E) (k : ℕ) :
    ∑ j ∈ Finset.range k,
      ((globalAEGDEnergy f c η θ₀ (j + 1) - globalAEGDEnergy f c η θ₀ j) ^ 2 +
        η⁻¹ * ‖globalAEGDIter f c η θ₀ (j + 1) - globalAEGDIter f c η θ₀ j‖ ^ 2) =
      globalAEGDEnergy f c η θ₀ 0 ^ 2 - globalAEGDEnergy f c η θ₀ k ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; linarith [globalAEGDEnergy_sq_succ f c hη θ₀ k]

/-- Exact telescoping infinite sum `\sum_{j=0}^\infty ((r_{j+1} - r_j)^2 + η⁻¹ ‖θ_{j+1}-θ_j‖^2) =
r_0^2 - (r^*)^2`. -/
theorem hasSum_energy_diff_sq_add_norm_step_sq (f : E → ℝ) (c : ℝ) {η : ℝ} (hη : 0 < η)
    (θ₀ : E) :
    HasSum
      (fun j ↦ (globalAEGDEnergy f c η θ₀ (j + 1) - globalAEGDEnergy f c η θ₀ j) ^ 2 +
        η⁻¹ * ‖globalAEGDIter f c η θ₀ (j + 1) - globalAEGDIter f c η θ₀ j‖ ^ 2)
      (globalAEGDEnergy f c η θ₀ 0 ^ 2 - globalAEGDEnergyLim f c η θ₀ ^ 2) := by
  set dE : ℕ → ℝ := fun j ↦
    (globalAEGDEnergy f c η θ₀ (j + 1) - globalAEGDEnergy f c η θ₀ j) ^ 2 +
      η⁻¹ * ‖globalAEGDIter f c η θ₀ (j + 1) - globalAEGDIter f c η θ₀ j‖ ^ 2
  have hsum : Summable dE := summable_of_sum_range_le (c := globalAEGDEnergy f c η θ₀ 0 ^ 2)
      (fun _ ↦ by positivity) fun k ↦ by
    rw [sum_range_energy_diff_sq_add_norm_step_sq f c hη θ₀ k]
    linarith [sq_nonneg (globalAEGDEnergy f c η θ₀ k)]
  have htend_partial : Tendsto (fun k ↦ ∑ j ∈ Finset.range k, dE j) atTop
      (𝓝 (globalAEGDEnergy f c η θ₀ 0 ^ 2 - globalAEGDEnergyLim f c η θ₀ ^ 2)) := by
    rw [show (fun k ↦ ∑ j ∈ Finset.range k, dE j) =
        (fun k ↦ globalAEGDEnergy f c η θ₀ 0 ^ 2 - globalAEGDEnergy f c η θ₀ k ^ 2) from
      funext fun k ↦ sum_range_energy_diff_sq_add_norm_step_sq f c hη θ₀ k]
    exact tendsto_const_nhds.sub ((tendsto_globalAEGDEnergyLim f c hη.le θ₀).pow 2)
  rw [← tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat htend_partial]; exact hsum.hasSum

/-- Summability of squared energy differences `∑_j (r_{j+1} - r_j)^2`. -/
theorem summable_globalAEGDEnergy_succ_sub_sq (f : E → ℝ) (c : ℝ) {η : ℝ} (hη : 0 < η)
    (θ₀ : E) :
    Summable (fun j ↦ (globalAEGDEnergy f c η θ₀ (j + 1) - globalAEGDEnergy f c η θ₀ j) ^ 2) :=
  (hasSum_energy_diff_sq_add_norm_step_sq f c hη θ₀).summable.of_nonneg_of_le
    (fun _ ↦ sq_nonneg _) fun j ↦ by
      linarith [mul_nonneg (inv_nonneg.mpr hη.le)
        (sq_nonneg ‖globalAEGDIter f c η θ₀ (j + 1) - globalAEGDIter f c η θ₀ j‖)]

/-- Summability of squared parameter increments `∑_j ‖θ_{j+1} - θ_j‖^2` for any `0 < η`. -/
theorem summable_norm_globalAEGDIter_succ_sub_sq (f : E → ℝ) (c : ℝ) {η : ℝ} (hη : 0 < η)
    (θ₀ : E) :
    Summable (fun j ↦ ‖globalAEGDIter f c η θ₀ (j + 1) - globalAEGDIter f c η θ₀ j‖ ^ 2) := by
  have hinv : Summable
      (fun j ↦ η⁻¹ * ‖globalAEGDIter f c η θ₀ (j + 1) - globalAEGDIter f c η θ₀ j‖ ^ 2) :=
    (hasSum_energy_diff_sq_add_norm_step_sq f c hη θ₀).summable.of_nonneg_of_le
      (fun _ ↦ by positivity) fun j ↦ by
        linarith [sq_nonneg (globalAEGDEnergy f c η θ₀ (j + 1) - globalAEGDEnergy f c η θ₀ j)]
  simpa [hη.ne'] using hinv.mul_left η

/-- Energy-stability bound `\sum_{j=0}^\infty ‖θ_{j+1} - θ_j‖^2 ≤ η (r_0^2 - (r^*)^2)`. -/
theorem tsum_norm_globalAEGDIter_succ_sub_sq_le (f : E → ℝ) (c : ℝ) {η : ℝ} (hη : 0 < η)
    (θ₀ : E) :
    ∑' j, ‖globalAEGDIter f c η θ₀ (j + 1) - globalAEGDIter f c η θ₀ j‖ ^ 2 ≤
      η * (globalAEGDEnergy f c η θ₀ 0 ^ 2 - globalAEGDEnergyLim f c η θ₀ ^ 2) := by
  have hinv_sum : Summable
      (fun j ↦ η⁻¹ * ‖globalAEGDIter f c η θ₀ (j + 1) - globalAEGDIter f c η θ₀ j‖ ^ 2) := by
    simpa using (summable_norm_globalAEGDIter_succ_sub_sq f c hη θ₀).mul_left η⁻¹
  have htsum_le : ∑' j, η⁻¹ * ‖globalAEGDIter f c η θ₀ (j + 1) - globalAEGDIter f c η θ₀ j‖ ^ 2 ≤
      globalAEGDEnergy f c η θ₀ 0 ^ 2 - globalAEGDEnergyLim f c η θ₀ ^ 2 := by
    rw [← (hasSum_energy_diff_sq_add_norm_step_sq f c hη θ₀).tsum_eq]
    exact hinv_sum.tsum_le_tsum (fun j ↦ by
      linarith [sq_nonneg (globalAEGDEnergy f c η θ₀ (j + 1) - globalAEGDEnergy f c η θ₀ j)])
      (hasSum_energy_diff_sq_add_norm_step_sq f c hη θ₀).summable
  have hmul := mul_le_mul_of_nonneg_left htsum_le hη.le
  rw [← tsum_mul_left] at hmul; simpa [hη.ne'] using hmul

/-- Vanishing step displacements `\lim_{k \to \infty} ‖θ_{k+1} - θ_k‖ = 0` for any `0 < η`. -/
theorem tendsto_norm_globalAEGDIter_succ_sub (f : E → ℝ) (c : ℝ) {η : ℝ} (hη : 0 < η) (θ₀ : E) :
    Tendsto (fun k ↦ ‖globalAEGDIter f c η θ₀ (k + 1) - globalAEGDIter f c η θ₀ k‖)
      atTop (𝓝 0) := by
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp
    (summable_norm_globalAEGDIter_succ_sub_sq f c hη θ₀).tendsto_atTop_zero
  simp only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at hsqrt
  exact hsqrt

/-- Best-iterate `O(1/\sqrt{k})` displacement bound among the first `k` steps (`0 < k`). -/
theorem exists_norm_globalAEGDIter_succ_sub_le (f : E → ℝ) (c : ℝ) {η : ℝ} (hη : 0 < η)
    (θ₀ : E) {k : ℕ} (hk : 0 < k) :
    ∃ j < k, ‖globalAEGDIter f c η θ₀ (j + 1) - globalAEGDIter f c η θ₀ j‖ ≤
      Real.sqrt (η * (globalAEGDEnergy f c η θ₀ 0 ^ 2 - globalAEGDEnergyLim f c η θ₀ ^ 2)) /
        Real.sqrt k := by
  have hpart : ∑ j ∈ Finset.range k,
      ‖globalAEGDIter f c η θ₀ (j + 1) - globalAEGDIter f c η θ₀ j‖ ^ 2 ≤
      η * (globalAEGDEnergy f c η θ₀ 0 ^ 2 - globalAEGDEnergyLim f c η θ₀ ^ 2) :=
    ((summable_norm_globalAEGDIter_succ_sub_sq f c hη θ₀).sum_le_tsum
      (Finset.range k) (fun _ _ ↦ sq_nonneg _)).trans
      (tsum_norm_globalAEGDIter_succ_sub_sq_le f c hη θ₀)
  by_contra! hgt; have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hrhs_nn : 0 ≤ η * (globalAEGDEnergy f c η θ₀ 0 ^ 2 - globalAEGDEnergyLim f c η θ₀ ^ 2) := by
    have hlim := globalAEGDEnergyLim_le f c hη.le θ₀ 0
    have hlim0 := globalAEGDEnergyLim_nonneg f c hη.le θ₀; exact mul_nonneg hη.le (by nlinarith)
  have hsum_lt := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hk.ne')
    fun j hj ↦ by
      have hsq := (sq_lt_sq₀ (by positivity) (norm_nonneg _)).mpr (hgt j (Finset.mem_range.mp hj))
      rwa [div_pow, Real.sq_sqrt hrhs_nn, Real.sq_sqrt hk_pos.le] at hsq
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hk_pos.ne'] at hsum_lt
  linarith

end EnergyStability

/-! ### Section 3.2: Convergence and Convergence Rates -/

section ConvergenceRates

section RateConstants

variable {E : Type*}

/-- Rate constant `c_0 = μ * η / \sqrt{f(θ_{k_0}) + c}` for Polyak–Łojasiewicz AEGD. -/
def globalAEGDC0 (μ η : ℝ) (f : E → ℝ) (c : ℝ) (θ_k0 : E) : ℝ := μ * η / Real.sqrt (f θ_k0 + c)

/-- Definitional formula for `globalAEGDC0`. -/
theorem globalAEGDC0_def (μ η : ℝ) (f : E → ℝ) (c : ℝ) (θ_k0 : E) :
    globalAEGDC0 μ η f c θ_k0 = μ * η / Real.sqrt (f θ_k0 + c) := rfl

/-- Rate constant `c_1 = \sqrt{f(θ_{k_0}) + c} / η` for convex smooth AEGD. -/
def globalAEGDC1 (η : ℝ) (f : E → ℝ) (c : ℝ) (θ_k0 : E) : ℝ := Real.sqrt (f θ_k0 + c) / η

/-- Definitional formula for `globalAEGDC1`. -/
theorem globalAEGDC1_def (η : ℝ) (f : E → ℝ) (c : ℝ) (θ_k0 : E) :
    globalAEGDC1 η f c θ_k0 = Real.sqrt (f θ_k0 + c) / η := rfl

/-- Rate constant `c_2 = α * η / \sqrt{f(θ_{k_0}) + c}` for strongly convex AEGD. -/
def globalAEGDC2 (α η : ℝ) (f : E → ℝ) (c : ℝ) (θ_k0 : E) : ℝ := α * η / Real.sqrt (f θ_k0 + c)

/-- Definitional formula for `globalAEGDC2`. -/
theorem globalAEGDC2_def (α η : ℝ) (f : E → ℝ) (c : ℝ) (θ_k0 : E) :
    globalAEGDC2 α η f c θ_k0 = α * η / Real.sqrt (f θ_k0 + c) := rfl

end RateConstants

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Unconditional nonconvex mean-square bound for `‖∇g(θ_j)‖^2` over `0 ≤ j < k`. -/
theorem mean_sq_gradient_energyRoot_le (f : E → ℝ) (c : ℝ) {η : ℝ} (hη : 0 < η) (θ₀ : E)
    (hf0 : 0 < f θ₀ + c) {k : ℕ} (hk : 0 < k) :
    (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k,
        ‖gradient (energyRoot f c) (globalAEGDIter f c η θ₀ j)‖ ^ 2 ≤
      Real.sqrt (f θ₀ + c) / (2 * η * k * globalAEGDEnergy f c η θ₀ k) := by
  have hrk := globalAEGDEnergy_pos hf0 hη.le k
  have hstep : ∀ j ∈ Finset.range k,
      2 * η * globalAEGDEnergy f c η θ₀ k *
          ‖gradient (energyRoot f c) (globalAEGDIter f c η θ₀ j)‖ ^ 2 ≤
        globalAEGDEnergy f c η θ₀ j - globalAEGDEnergy f c η θ₀ (j + 1) := fun j hj ↦ by
    have hr_le :=
      globalAEGDEnergy_antitone f c hη.le θ₀ (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
    have heq : globalAEGDEnergy f c η θ₀ j - globalAEGDEnergy f c η θ₀ (j + 1) =
        2 * η * globalAEGDEnergy f c η θ₀ (j + 1) *
          ‖gradient (energyRoot f c) (globalAEGDIter f c η θ₀ j)‖ ^ 2 := by
      have hsub := globalAEGDEnergy_succ_sub f c hη.le θ₀ j
      rw [globalAEGDIter_succ, sub_sub_cancel_left, inner_neg_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq] at hsub; linarith
    rw [heq]; gcongr
  have hsum : 2 * η * globalAEGDEnergy f c η θ₀ k *
      ∑ j ∈ Finset.range k, ‖gradient (energyRoot f c) (globalAEGDIter f c η θ₀ j)‖ ^ 2 ≤
      Real.sqrt (f θ₀ + c) := by
    calc _ = ∑ j ∈ Finset.range k, 2 * η * globalAEGDEnergy f c η θ₀ k *
              ‖gradient (energyRoot f c) (globalAEGDIter f c η θ₀ j)‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ ∑ j ∈ Finset.range k,
            (globalAEGDEnergy f c η θ₀ j - globalAEGDEnergy f c η θ₀ (j + 1)) :=
          Finset.sum_le_sum hstep
      _ = globalAEGDEnergy f c η θ₀ 0 - globalAEGDEnergy f c η θ₀ k :=
          Finset.sum_range_sub' (globalAEGDEnergy f c η θ₀) k
      _ ≤ Real.sqrt (f θ₀ + c) := sub_le_self _ hrk.le
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk0 : (k : ℝ) ≠ 0 := hk_pos.ne'
  rw [le_div_iff₀ (by positivity)]
  calc (k : ℝ)⁻¹ * (∑ j ∈ Finset.range k,
        ‖gradient (energyRoot f c) (globalAEGDIter f c η θ₀ j)‖ ^ 2) *
        (2 * η * k * globalAEGDEnergy f c η θ₀ k)
      = 2 * η * globalAEGDEnergy f c η θ₀ k *
          ∑ j ∈ Finset.range k, ‖gradient (energyRoot f c) (globalAEGDIter f c η θ₀ j)‖ ^ 2 := by
        field_simp
    _ ≤ Real.sqrt (f θ₀ + c) := hsum

/-- Unconditional nonconvex mean-square gradient bound for `‖∇f(θ_j)‖^2` over `0 ≤ j < k`. -/
theorem mean_sq_gradient_le {f : E → ℝ} {c η : ℝ} (hf : Differentiable ℝ f)
    (hpos : ∀ θ : E, 0 < f θ + c) (hη : 0 < η) (θ₀ : E) {k : ℕ} (hk : 0 < k) :
    (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, ‖gradient f (globalAEGDIter f c η θ₀ j)‖ ^ 2 ≤
      2 * Real.sqrt (f θ₀ + c) *
        ((Finset.range k).sup' (Finset.nonempty_range_iff.mpr hk.ne')
          (fun j ↦ f (globalAEGDIter f c η θ₀ j)) + c) /
        (η * k * globalAEGDEnergy f c η θ₀ k) := by
  set Fk := (Finset.range k).sup' (Finset.nonempty_range_iff.mpr hk.ne')
    (fun j ↦ f (globalAEGDIter f c η θ₀ j))
  have hFk_pos : 0 < Fk + c := by
    have h0 := Finset.le_sup' (fun j ↦ f (globalAEGDIter f c η θ₀ j)) (Finset.mem_range.mpr hk)
    linarith [hpos (globalAEGDIter f c η θ₀ 0)]
  have hterm : ∀ j ∈ Finset.range k,
      ‖gradient f (globalAEGDIter f c η θ₀ j)‖ ^ 2 ≤
        4 * (Fk + c) * ‖gradient (energyRoot f c) (globalAEGDIter f c η θ₀ j)‖ ^ 2 := fun j hj ↦ by
    have hfj := Finset.le_sup' (fun i ↦ f (globalAEGDIter f c η θ₀ i)) hj
    rw [gradient_eq_two_energyRoot_smul_gradient (hf _) (hpos _), norm_smul,
      Real.norm_of_nonneg (mul_nonneg two_pos.le (energyRoot_nonneg _ _ _)), mul_pow, mul_pow,
      sq_energyRoot (hpos _).le]
    nlinarith [sq_nonneg ‖gradient (energyRoot f c) (globalAEGDIter f c η θ₀ j)‖]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hrk := globalAEGDEnergy_pos (hpos θ₀) hη.le k
  have hsum_le : (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, ‖gradient f (globalAEGDIter f c η θ₀ j)‖ ^ 2 ≤
      4 * (Fk + c) * ((k : ℝ)⁻¹ * ∑ j ∈ Finset.range k,
        ‖gradient (energyRoot f c) (globalAEGDIter f c η θ₀ j)‖ ^ 2) := by
    have h1 := Finset.sum_le_sum hterm; rw [← Finset.mul_sum] at h1
    linarith [mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hk_pos.le)]
  refine hsum_le.trans ((mul_le_mul_of_nonneg_left
    (mean_sq_gradient_energyRoot_le f c hη θ₀ (hpos θ₀) hk) (by positivity)).trans_eq ?_)
  have hk0 : (k : ℝ) ≠ 0 := hk_pos.ne'; have hη0 := hη.ne'; have hr0 := hrk.ne'; field_simp; ring

private lemma differentiable_of_hasLipschitzGrad {L : ℝ} {f : E → ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f)) : Differentiable ℝ f :=
  fun x ↦ (hsmooth.hasFDerivAt x).differentiableAt

private lemma sum_Ico_eq_sum_range_add {M : Type*} [AddCommMonoid M] (a : ℕ → M)
    {k₀ k : ℕ} (hk : k₀ ≤ k) :
    ∑ j ∈ Finset.Ico k₀ k, a j = ∑ m ∈ Finset.range (k - k₀), a (k₀ + m) := by
  have hIco : Finset.Ico k₀ k = (Finset.range (k - k₀)).map (addLeftEmbedding k₀) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨j - k₀, by omega, by omega⟩, fun ⟨m, _, _⟩ ↦ by omega⟩
  rw [hIco, Finset.sum_map]; simp only [addLeftEmbedding_apply]

private lemma sum_Ico_telescoping_sub (a : ℕ → ℝ) {k₀ k : ℕ} (hk : k₀ ≤ k) :
    ∑ j ∈ Finset.Ico k₀ k, (a j - a (j + 1)) = a k₀ - a k := by
  rw [sum_Ico_eq_sum_range_add (fun j ↦ a j - a (j + 1)) hk]
  simpa [add_zero, Nat.add_sub_cancel' hk, ← Nat.add_assoc] using
    Finset.sum_range_sub' (fun m ↦ a (k₀ + m)) (k - k₀)

private lemma globalAEGD_descent_step {L : ℝ} {f : E → ℝ} {c η : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f)) (hpos : ∀ θ : E, 0 < f θ + c)
    (hη : 0 < η) (θ₀ : E) (j : ℕ) :
    f (globalAEGDIter f c η θ₀ (j + 1)) - f (globalAEGDIter f c η θ₀ j) ≤
      -(globalAEGDStepSize f c η θ₀ j / 2) * (2 - L * globalAEGDStepSize f c η θ₀ j) *
        ‖gradient f (globalAEGDIter f c η θ₀ j)‖ ^ 2 := by
  set θj := globalAEGDIter f c η θ₀ j; set ηj := globalAEGDStepSize f c η θ₀ j
  have hsucc : globalAEGDIter f c η θ₀ (j + 1) = θj - ηj • gradient f θj :=
    globalAEGDIter_succ_eq_sub_stepSize_smul
      (differentiable_of_hasLipschitzGrad hsmooth) hpos η θ₀ j
  have hquad := hsmooth.apply_le_add_inner_add_div_norm_sq θj (globalAEGDIter f c η θ₀ (j + 1))
  have hηj_nn := globalAEGDStepSize_nonneg f c hη.le θ₀ j
  rw [hsucc, sub_sub_cancel_left, inner_neg_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_neg, norm_smul, Real.norm_of_nonneg hηj_nn, mul_pow,
    ← hsucc] at hquad
  linarith [show f θj + -(ηj * ‖gradient f θj‖ ^ 2) + L / 2 * (ηj ^ 2 * ‖gradient f θj‖ ^ 2) =
    f θj - ηj / 2 * (2 - L * ηj) * ‖gradient f θj‖ ^ 2 by ring]

private lemma globalAEGD_descent_one_div {L : ℝ} {f : E → ℝ} {c η : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f)) (hpos : ∀ θ : E, 0 < f θ + c)
    (hη : 0 < η) (θ₀ : E) {j : ℕ} (hj : globalAEGDStepSize f c η θ₀ j ≤ 1 / L) (hL : 0 < L) :
    f (globalAEGDIter f c η θ₀ (j + 1)) - f (globalAEGDIter f c η θ₀ j) ≤
      -(globalAEGDStepSize f c η θ₀ j / 2) * ‖gradient f (globalAEGDIter f c η θ₀ j)‖ ^ 2 := by
  have hLη : L * globalAEGDStepSize f c η θ₀ j ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hj hL.le; rwa [mul_one_div_cancel hL.ne'] at this
  have hη_nn := globalAEGDStepSize_nonneg f c hη.le θ₀ j
  exact (globalAEGD_descent_step hsmooth hpos hη θ₀ j).trans
    (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))

private lemma globalAEGD_antitone_on_Icc_of_step_le {L B : ℝ} {f : E → ℝ} {c η : ℝ}
    (hL : 0 < L) (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hpos : ∀ θ : E, 0 < f θ + c) (hη : 0 < η) (θ₀ : E) {k₀ k : ℕ} (hB : B ≤ 2 / L)
    (hstep : ∀ j, k₀ ≤ j → j < k → globalAEGDStepSize f c η θ₀ j ≤ B) :
    ∀ {i j}, k₀ ≤ i → i ≤ j → j ≤ k →
      f (globalAEGDIter f c η θ₀ j) ≤ f (globalAEGDIter f c η θ₀ i) := by
  intro i j hi hij hjk; induction hij with
  | refl => exact le_rfl
  | @step m him ih =>
    have hm_lt : m < k := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hjk
    have hLm : L * globalAEGDStepSize f c η θ₀ m ≤ 2 := by
      have := mul_le_mul_of_nonneg_left ((hstep m (hi.trans him) hm_lt).trans hB) hL.le
      rwa [mul_div_cancel₀ _ hL.ne'] at this
    have hdesc := globalAEGD_descent_step hsmooth hpos hη θ₀ m
    have hnonneg : 0 ≤ globalAEGDStepSize f c η θ₀ m / 2 *
        (2 - L * globalAEGDStepSize f c η θ₀ m) *
        ‖gradient f (globalAEGDIter f c η θ₀ m)‖ ^ 2 :=
      mul_nonneg (mul_nonneg (div_nonneg (globalAEGDStepSize_nonneg f c hη.le θ₀ m) two_pos.le)
        (by linarith)) (sq_nonneg _)
    exact (by linarith : f (globalAEGDIter f c η θ₀ (m + 1)) ≤ f _).trans (ih hm_lt.le)

private lemma globalAEGD_stepSize_ge_of_step_le {L B : ℝ} {f : E → ℝ} {c η : ℝ}
    (hL : 0 < L) (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hpos : ∀ θ : E, 0 < f θ + c) (hη : 0 < η) (θ₀ : E) {k₀ k : ℕ} (hB : B ≤ 2 / L)
    (hstep : ∀ j, k₀ ≤ j → j < k → globalAEGDStepSize f c η θ₀ j ≤ B)
    {j : ℕ} (hjk₀ : k₀ ≤ j) (hjk : j < k) :
    η * globalAEGDEnergy f c η θ₀ k / energyRoot f c (globalAEGDIter f c η θ₀ k₀) ≤
      globalAEGDStepSize f c η θ₀ j := by
  have hfj :=
    globalAEGD_antitone_on_Icc_of_step_le hL hsmooth hpos hη θ₀ hB hstep le_rfl hjk₀ hjk.le
  rw [globalAEGDStepSize_def]
  exact div_le_div₀ (mul_nonneg hη.le (globalAEGDEnergy_nonneg f c hη.le θ₀ (j + 1)))
    (mul_le_mul_of_nonneg_left (globalAEGDEnergy_antitone f c hη.le θ₀ hjk) hη.le)
    (energyRoot_pos (hpos (globalAEGDIter f c η θ₀ j))) (Real.sqrt_le_sqrt (by linarith))

private lemma exp_prod_Ico_bound (a η_seq : ℕ → ℝ) {α : ℝ} {k₀ k : ℕ} (hk : k₀ ≤ k)
    (hstep : ∀ j, k₀ ≤ j → j < k → a (j + 1) ≤ Real.exp (-α * η_seq j) * a j) :
    a k ≤ Real.exp (-α * ∑ j ∈ Finset.Ico k₀ k, η_seq j) * a k₀ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  suffices h : ∀ n ≤ m,
      a (k₀ + n) ≤ Real.exp (-α * ∑ j ∈ Finset.Ico k₀ (k₀ + n), η_seq j) * a k₀ from h m le_rfl
  intro n hn; induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc]
    refine (hstep (k₀ + n) (Nat.le_add_right k₀ n) (by omega)).trans
      ((mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hn)) (Real.exp_pos _).le).trans_eq ?_)
    rw [← mul_assoc, ← Real.exp_add, Finset.sum_Ico_succ_top (Nat.le_add_right k₀ n)]; ring_nf

private lemma sum_Ico_stepSize_ge {L B : ℝ} {f : E → ℝ} {c η : ℝ}
    (hL : 0 < L) (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hpos : ∀ θ : E, 0 < f θ + c) (hη : 0 < η) (θ₀ : E) {k₀ k : ℕ}
    (hB : B ≤ 2 / L) (hstep : ∀ j, k₀ ≤ j → j < k → globalAEGDStepSize f c η θ₀ j ≤ B) :
    ((k - k₀ : ℕ) : ℝ) *
        (η * globalAEGDEnergy f c η θ₀ k / Real.sqrt (f (globalAEGDIter f c η θ₀ k₀) + c)) ≤
      ∑ j ∈ Finset.Ico k₀ k, globalAEGDStepSize f c η θ₀ j := by
  calc _ = ∑ _j ∈ Finset.Ico k₀ k,
          η * globalAEGDEnergy f c η θ₀ k / Real.sqrt (f (globalAEGDIter f c η θ₀ k₀) + c) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ ∑ j ∈ Finset.Ico k₀ k, globalAEGDStepSize f c η θ₀ j := Finset.sum_le_sum fun j hj ↦ by
        rw [Finset.mem_Ico] at hj
        exact globalAEGD_stepSize_ge_of_step_le hL hsmooth hpos hη θ₀ hB hstep hj.1 hj.2

/-- Case (i) of the convergence-rate theorem: under the Polyak–Łojasiewicz inequality and
`L`-smoothness, when `η_j ≤ 1 / L` for `k₀ ≤ j < k`, the objective gap decays exponentially in
`(k - k₀) r_k`. -/
theorem sub_le_exp_of_isPolyakLojasiewicz {L μ : ℝ} {f : E → ℝ} {c η : ℝ}
    {θStar θ₀ : E} {k₀ k : ℕ}
    (hL : 0 < L) (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hpl : TauCeti.IsPolyakLojasiewicz μ (f θStar) f (gradient f))
    (hpos : ∀ θ : E, 0 < f θ + c) (hη : 0 < η) (hk : k₀ ≤ k)
    (hstep : ∀ j, k₀ ≤ j → j < k → globalAEGDStepSize f c η θ₀ j ≤ 1 / L) :
    f (globalAEGDIter f c η θ₀ k) - f θStar ≤
      Real.exp (-globalAEGDC0 μ η f c (globalAEGDIter f c η θ₀ k₀) *
          ((k - k₀ : ℕ) : ℝ) * globalAEGDEnergy f c η θ₀ k) *
        (f (globalAEGDIter f c η θ₀ k₀) - f θStar) := by
  have hB : 1 / L ≤ 2 / L := div_le_div_of_nonneg_right one_le_two hL.le
  have hfk_le :=
    globalAEGD_antitone_on_Icc_of_step_le hL hsmooth hpos hη θ₀ hB hstep le_rfl hk le_rfl
  rcases (hpl.sub_nonneg (globalAEGDIter f c η θ₀ k₀)).eq_or_lt with hw0 | hw_pos
  · rw [le_antisymm (by linarith) (hpl.sub_nonneg (globalAEGDIter f c η θ₀ k)), ← hw0, mul_zero]
  · have hprod := exp_prod_Ico_bound (fun j ↦ f (globalAEGDIter f c η θ₀ j) - f θStar)
        (globalAEGDStepSize f c η θ₀) hk fun j hj0 hjk ↦ by
      have hdesc := globalAEGD_descent_one_div hsmooth hpos hη θ₀ (hstep j hj0 hjk) hL
      have hplj := hpl.two_mul_sub_le_norm_sq (globalAEGDIter f c η θ₀ j)
      have hηj_nn := globalAEGDStepSize_nonneg f c hη.le θ₀ j
      have hw_next : f (globalAEGDIter f c η θ₀ (j + 1)) - f θStar ≤
          (1 - μ * globalAEGDStepSize f c η θ₀ j) * (f (globalAEGDIter f c η θ₀ j) - f θStar) := by
        linarith [mul_le_mul_of_nonneg_left hplj (div_nonneg hηj_nn two_pos.le)]
      exact hw_next.trans (mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (-μ * globalAEGDStepSize f c η θ₀ j)])
        (hpl.sub_nonneg _))
    have hsum_step := sum_Ico_stepSize_ge hL hsmooth hpos hη θ₀ hB hstep
    have hexp_le :
        Real.exp (-μ * ∑ j ∈ Finset.Ico k₀ k, globalAEGDStepSize f c η θ₀ j) ≤
          Real.exp (-globalAEGDC0 μ η f c (globalAEGDIter f c η θ₀ k₀) *
            ((k - k₀ : ℕ) : ℝ) * globalAEGDEnergy f c η θ₀ k) := by
      rw [Real.exp_le_exp, globalAEGDC0_def]
      have hmul := mul_le_mul_of_nonneg_left hsum_step hpl.pos.le
      linarith [show -(μ * (((k - k₀ : ℕ) : ℝ) * (η * globalAEGDEnergy f c η θ₀ k /
          Real.sqrt (f (globalAEGDIter f c η θ₀ k₀) + c)))) =
        -(μ * η / Real.sqrt (f (globalAEGDIter f c η θ₀ k₀) + c)) *
          ((k - k₀ : ℕ) : ℝ) * globalAEGDEnergy f c η θ₀ k by ring]
    exact hprod.trans (mul_le_mul_of_nonneg_right hexp_le hw_pos.le)

/-- Case (i) finite-horizon path-length bound `\sum_{j=k_0}^{k-1} ‖θ_{j+1} - θ_j‖ ≤
(4 / \sqrt{2 μ}) \sqrt{f(θ_{k_0}) - f(θ^*)}`. -/
theorem sum_norm_globalAEGDIter_sub_le_of_isPolyakLojasiewicz {L μ : ℝ} {f : E → ℝ} {c η : ℝ}
    {θStar θ₀ : E} {k₀ k : ℕ}
    (hL : 0 < L) (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hpl : TauCeti.IsPolyakLojasiewicz μ (f θStar) f (gradient f))
    (hpos : ∀ θ : E, 0 < f θ + c) (hη : 0 < η)
    (hstep : ∀ j, k₀ ≤ j → j < k → globalAEGDStepSize f c η θ₀ j ≤ 1 / L) :
    ∑ j ∈ Finset.Ico k₀ k,
        ‖globalAEGDIter f c η θ₀ (j + 1) - globalAEGDIter f c η θ₀ j‖ ≤
      4 / Real.sqrt (2 * μ) * Real.sqrt (f (globalAEGDIter f c η θ₀ k₀) - f θStar) := by
  by_cases hkk₀ : k ≤ k₀
  · rw [Finset.Ico_eq_empty_of_le hkk₀, Finset.sum_empty]; positivity
  · push Not at hkk₀
    set θ := globalAEGDIter f c η θ₀; set ηs := globalAEGDStepSize f c η θ₀
    set w : ℕ → ℝ := fun j ↦ f (θ j) - f θStar; set sμ := Real.sqrt (2 * μ)
    have hdiff := differentiable_of_hasLipschitzGrad hsmooth
    have hμ_nn : 0 ≤ 2 * μ := mul_nonneg two_pos.le hpl.pos.le
    have hstep_bound : ∀ j ∈ Finset.Ico k₀ k,
        ‖θ (j + 1) - θ j‖ ≤ 4 / sμ * (Real.sqrt (w j) - Real.sqrt (w (j + 1))) := fun j hj ↦ by
      rw [Finset.mem_Ico] at hj; set Δ := ‖θ (j + 1) - θ j‖
      have hdesc := globalAEGD_descent_one_div hsmooth hpos hη θ₀ (hstep j hj.1 hj.2) hL
      have hηj_pos := globalAEGDStepSize_pos hη (hpos θ₀) (hpos (θ j))
      have hηj_ne : ηs j ≠ 0 := hηj_pos.ne'
      have hdisp : θ (j + 1) - θ j = -(ηs j • gradient f (θ j)) := by
        dsimp only [θ, ηs]; rw [globalAEGDIter_succ_eq_sub_stepSize_smul hdiff hpos η θ₀ j]; abel
      have hnorm_disp : Δ = ηs j * ‖gradient f (θ j)‖ := by
        dsimp only [Δ]; rw [hdisp, norm_neg, norm_smul, Real.norm_of_nonneg hηj_pos.le]
      have hw_diff : 1 / (2 * ηs j) * Δ ^ 2 ≤ w j - w (j + 1) := by
        dsimp only [w]
        rw [hnorm_disp, show 1 / (2 * ηs j) * (ηs j * ‖gradient f (θ j)‖) ^ 2 =
          ηs j / 2 * ‖gradient f (θ j)‖ ^ 2 by field_simp]
        exact_mod_cast (by linarith : _)
      have hwj1_nn : 0 ≤ w (j + 1) := hpl.sub_nonneg _
      have hwj1_le : w (j + 1) ≤ w j := by linarith [show 0 ≤ 1 / (2 * ηs j) * Δ ^ 2 by positivity]
      rcases (hpl.sub_nonneg (θ j)).eq_or_lt with hwj0 | hwj_pos
      · have hwj0' : w j = 0 := hwj0.symm
        have hwj1_0 : w (j + 1) = 0 := le_antisymm (by linarith) hwj1_nn
        have hmul := mul_le_mul_of_nonneg_left hw_diff (by positivity : 0 ≤ 2 * ηs j)
        rw [show 2 * ηs j * (1 / (2 * ηs j) * Δ ^ 2) = Δ ^ 2 by field_simp, hwj0', hwj1_0,
          sub_zero, mul_zero] at hmul
        rw [sq_eq_zero_iff.mp (le_antisymm hmul (sq_nonneg _)), hwj0', hwj1_0, Real.sqrt_zero,
          sub_self, mul_zero]
      · have hsum_pos : 0 < Real.sqrt (w j) + Real.sqrt (w (j + 1)) := by
          linarith [Real.sqrt_pos.mpr hwj_pos, Real.sqrt_nonneg (w (j + 1))]
        have hdiff_sq : (Real.sqrt (w j) - Real.sqrt (w (j + 1))) *
            (Real.sqrt (w j) + Real.sqrt (w (j + 1))) = w j - w (j + 1) := by
          nlinarith [Real.sq_sqrt hwj_pos.le, Real.sq_sqrt hwj1_nn]
        have hpl_norm : sμ * Real.sqrt (w j) * ηs j ≤ Δ := by
          have hsqrt_pl : Real.sqrt (2 * μ * w j) ≤ ‖gradient f (θ j)‖ := by
            simpa [Real.sqrt_sq (norm_nonneg _)] using
              Real.sqrt_le_sqrt (hpl.two_mul_sub_le_norm_sq (θ j))
          rw [Real.sqrt_mul hμ_nn] at hsqrt_pl; rw [hnorm_disp]; nlinarith [hηj_pos.le]
        have hstep_sq : sμ / 2 * Real.sqrt (w j) * Δ ≤ w j - w (j + 1) := by
          have h1 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpl_norm (by positivity : 0 ≤ 1 / (2 * ηs j)))
            (norm_nonneg (θ (j + 1) - θ j))
          rw [show 1 / (2 * ηs j) * (sμ * Real.sqrt (w j) * ηs j) * Δ = sμ / 2 * Real.sqrt (w j) * Δ
              by field_simp,
            show 1 / (2 * ηs j) * Δ * Δ = 1 / (2 * ηs j) * Δ ^ 2 by ring] at h1
          exact h1.trans hw_diff
        have hmul_rel : sμ / 4 * Δ * (Real.sqrt (w j) + Real.sqrt (w (j + 1))) ≤
            (Real.sqrt (w j) - Real.sqrt (w (j + 1))) *
              (Real.sqrt (w j) + Real.sqrt (w (j + 1))) := by
          calc sμ / 4 * Δ * (Real.sqrt (w j) + Real.sqrt (w (j + 1)))
              ≤ sμ / 4 * Δ * (2 * Real.sqrt (w j)) := by
                gcongr; linarith [Real.sqrt_le_sqrt hwj1_le]
            _ = sμ / 2 * Real.sqrt (w j) * Δ := by ring
            _ ≤ w j - w (j + 1) := hstep_sq
            _ = _ := hdiff_sq.symm
        have hμ2 : sμ ≠ 0 := (Real.sqrt_pos.mpr (mul_pos two_pos hpl.pos)).ne'
        have hmul4 := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_right hmul_rel hsum_pos)
          (by positivity : 0 ≤ 4 / sμ)
        rwa [show 4 / sμ * (sμ / 4 * Δ) = Δ by field_simp] at hmul4
    calc ∑ j ∈ Finset.Ico k₀ k, ‖θ (j + 1) - θ j‖
        ≤ ∑ j ∈ Finset.Ico k₀ k, 4 / sμ * (Real.sqrt (w j) - Real.sqrt (w (j + 1))) :=
          Finset.sum_le_sum hstep_bound
      _ = 4 / sμ * (Real.sqrt (w k₀) - Real.sqrt (w k)) := by
          rw [← Finset.mul_sum, sum_Ico_telescoping_sub (fun j ↦ Real.sqrt (w j)) hkk₀.le]
      _ ≤ 4 / sμ * Real.sqrt (w k₀) := by gcongr; linarith [Real.sqrt_nonneg (w k)]

/-- Infinite-horizon summability of step lengths under PL and `L`-smoothness when
`η_j ≤ 1 / L` for all `j ≥ k₀`. -/
theorem summable_norm_globalAEGDIter_sub_of_isPolyakLojasiewicz {L μ : ℝ} {f : E → ℝ} {c η : ℝ}
    {θStar θ₀ : E} {k₀ : ℕ}
    (hL : 0 < L) (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hpl : TauCeti.IsPolyakLojasiewicz μ (f θStar) f (gradient f))
    (hpos : ∀ θ : E, 0 < f θ + c) (hη : 0 < η)
    (hstep : ∀ j, k₀ ≤ j → globalAEGDStepSize f c η θ₀ j ≤ 1 / L) :
    Summable (fun j ↦ ‖globalAEGDIter f c η θ₀ (j + 1) - globalAEGDIter f c η θ₀ j‖) := by
  have htail : Summable
      (fun j ↦ ‖globalAEGDIter f c η θ₀ (j + k₀ + 1) - globalAEGDIter f c η θ₀ (j + k₀)‖) := by
    refine summable_of_sum_range_le
      (c := 4 / Real.sqrt (2 * μ) * Real.sqrt (f (globalAEGDIter f c η θ₀ k₀) - f θStar))
      (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    have hsum := sum_norm_globalAEGDIter_sub_le_of_isPolyakLojasiewicz hL hsmooth hpl hpos hη
      (k := k₀ + m) (fun j hj _ ↦ hstep j hj)
    rw [sum_Ico_eq_sum_range_add _ (Nat.le_add_right k₀ m), Nat.add_sub_cancel_left] at hsum
    simpa [Nat.add_comm k₀, Nat.add_assoc] using hsum
  exact (summable_nat_add_iff k₀).mp (by simpa [Nat.add_assoc, Nat.add_comm 1 k₀] using htail)

/-- Infinite-horizon path-length bound `\sum_{j=0}^\infty ‖θ_{k_0+j+1} - θ_{k_0+j}‖ ≤
(4 / \sqrt{2 μ}) \sqrt{f(θ_{k_0}) - f(θ^*)}`. -/
theorem tsum_norm_globalAEGDIter_sub_le_of_isPolyakLojasiewicz {L μ : ℝ} {f : E → ℝ} {c η : ℝ}
    {θStar θ₀ : E} {k₀ : ℕ}
    (hL : 0 < L) (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hpl : TauCeti.IsPolyakLojasiewicz μ (f θStar) f (gradient f))
    (hpos : ∀ θ : E, 0 < f θ + c) (hη : 0 < η)
    (hstep : ∀ j, k₀ ≤ j → globalAEGDStepSize f c η θ₀ j ≤ 1 / L) :
    ∑' j, ‖globalAEGDIter f c η θ₀ (k₀ + j + 1) - globalAEGDIter f c η θ₀ (k₀ + j)‖ ≤
      4 / Real.sqrt (2 * μ) * Real.sqrt (f (globalAEGDIter f c η θ₀ k₀) - f θStar) := by
  have hsum : Summable
      (fun j ↦ ‖globalAEGDIter f c η θ₀ (k₀ + j + 1) - globalAEGDIter f c η θ₀ (k₀ + j)‖) := by
    simpa [Nat.add_comm _ k₀, Nat.add_assoc] using (summable_nat_add_iff k₀).mpr
      (summable_norm_globalAEGDIter_sub_of_isPolyakLojasiewicz hL hsmooth hpl hpos hη hstep)
  refine hsum.tsum_le_of_sum_range_le fun m ↦ ?_
  have hfin := sum_norm_globalAEGDIter_sub_le_of_isPolyakLojasiewicz hL hsmooth hpl hpos hη
    (k := k₀ + m) (fun j hj _ ↦ hstep j hj)
  rw [sum_Ico_eq_sum_range_add _ (Nat.le_add_right k₀ m), Nat.add_sub_cancel_left] at hfin
  simpa [Nat.add_assoc] using hfin

/-- Convergence of the parameter sequence `{θ_k}` under PL and `L`-smoothness when
`η_j ≤ 1 / L` for all `j ≥ k₀`. -/
theorem tendsto_globalAEGDIter_of_isPolyakLojasiewicz {L μ : ℝ} {f : E → ℝ} {c η : ℝ}
    {θStar θ₀ : E} {k₀ : ℕ}
    (hL : 0 < L) (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hpl : TauCeti.IsPolyakLojasiewicz μ (f θStar) f (gradient f))
    (hpos : ∀ θ : E, 0 < f θ + c) (hη : 0 < η)
    (hstep : ∀ j, k₀ ≤ j → globalAEGDStepSize f c η θ₀ j ≤ 1 / L) :
    ∃ θLim : E, Tendsto (globalAEGDIter f c η θ₀) atTop (𝓝 θLim) :=
  cauchySeq_tendsto_of_complete <| cauchySeq_of_summable_dist <| by
    simpa [dist_comm, dist_eq_norm] using
      summable_norm_globalAEGDIter_sub_of_isPolyakLojasiewicz hL hsmooth hpl hpos hη hstep

/-- Case (ii) of the convergence-rate theorem: for convex `L`-smooth `f` with global minimizer
`θStar`, when `η_j ≤ 1 / L` for `k₀ ≤ j < k`,
`f(θ_k) - f(θ^*) ≤ c_1 ‖θ_{k_0} - θ^*‖^2 / (2 (k - k_0) r_k)`. -/
theorem sub_le_of_convexOn_of_hasLipschitzGrad {L : ℝ} {f : E → ℝ} {c η : ℝ}
    {θStar θ₀ : E} {k₀ k : ℕ}
    (hconv : ConvexOn ℝ Set.univ f) (hL : 0 < L)
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hmin : IsMinOn f Set.univ θStar)
    (hpos : ∀ θ : E, 0 < f θ + c) (hη : 0 < η) (hk : k₀ < k)
    (hstep : ∀ j, k₀ ≤ j → j < k → globalAEGDStepSize f c η θ₀ j ≤ 1 / L) :
    f (globalAEGDIter f c η θ₀ k) - f θStar ≤
      globalAEGDC1 η f c (globalAEGDIter f c η θ₀ k₀) * ‖globalAEGDIter f c η θ₀ k₀ - θStar‖ ^ 2 /
        (2 * ((k - k₀ : ℕ) : ℝ) * globalAEGDEnergy f c η θ₀ k) := by
  have hB : 1 / L ≤ 2 / L := div_le_div_of_nonneg_right one_le_two hL.le
  have hdiff := differentiable_of_hasLipschitzGrad hsmooth
  set θ := globalAEGDIter f c η θ₀; set ηs := globalAEGDStepSize f c η θ₀
  set w : ℕ → ℝ := fun j ↦ f (θ j) - f θStar; set d : ℕ → ℝ := fun j ↦ ‖θ j - θStar‖
  have hone_step : ∀ j, k₀ ≤ j → j < k →
      2 * ηs j * w (j + 1) ≤ d j ^ 2 - d (j + 1) ^ 2 := fun j hj0 hjk ↦ by
    have hdesc := globalAEGD_descent_one_div hsmooth hpos hη θ₀ (hstep j hj0 hjk) hL
    have hconv_j := hconv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt (θ j)) θStar
    have hηj_pos := globalAEGDStepSize_pos hη (hpos θ₀) (hpos (θ j))
    have hdisp : θ (j + 1) - θ j = -(ηs j • gradient f (θ j)) := by
      dsimp only [θ, ηs]; rw [globalAEGDIter_succ_eq_sub_stepSize_smul hdiff hpos η θ₀ j]; abel
    have hnorm_disp : ‖θ (j + 1) - θ j‖ ^ 2 = ηs j ^ 2 * ‖gradient f (θ j)‖ ^ 2 := by
      rw [hdisp, norm_neg, norm_smul, Real.norm_of_nonneg hηj_pos.le, mul_pow]
    have hw_j1 : w (j + 1) ≤
        ⟪gradient f (θ j), θ j - θStar⟫_ℝ - ηs j / 2 * ‖gradient f (θ j)‖ ^ 2 := by
      rw [show θStar - θ j = -(θ j - θStar) by abel, inner_neg_right] at hconv_j
      dsimp only [w]; exact_mod_cast (by linarith : _)
    have hadd := norm_add_sq_real (θ (j + 1) - θ j) (θ j - θStar)
    rw [sub_add_sub_cancel] at hadd
    have hd_sq : d (j + 1) ^ 2 = d j ^ 2 +
        2 * ⟪θ (j + 1) - θ j, θ j - θStar⟫_ℝ + ‖θ (j + 1) - θ j‖ ^ 2 := by
      dsimp only [d]; linarith
    rw [hnorm_disp, hdisp, inner_neg_left, real_inner_smul_left] at hd_sq
    nlinarith [mul_le_mul_of_nonneg_left hw_j1 (by positivity : 0 ≤ 2 * ηs j)]
  have hsum_le : ∑ j ∈ Finset.Ico k₀ k, 2 * ηs j * w (j + 1) ≤ d k₀ ^ 2 - d k ^ 2 :=
    (Finset.sum_le_sum fun j hj ↦ hone_step j (Finset.mem_Ico.mp hj).1
      (Finset.mem_Ico.mp hj).2).trans_eq (sum_Ico_telescoping_sub (fun j ↦ d j ^ 2) hk.le)
  have hwk_nn : 0 ≤ w k := sub_nonneg.mpr (hmin (Set.mem_univ _))
  have hrk_pos := globalAEGDEnergy_pos (hpos θ₀) hη.le k
  have hgk0_pos : 0 < energyRoot f c (θ k₀) := energyRoot_pos (hpos _)
  have hlow : 2 * ((k - k₀ : ℕ) : ℝ) *
      (η * globalAEGDEnergy f c η θ₀ k / energyRoot f c (θ k₀)) * w k ≤
      ∑ j ∈ Finset.Ico k₀ k, 2 * ηs j * w (j + 1) := by
    calc _ = ∑ _j ∈ Finset.Ico k₀ k,
            2 * (η * globalAEGDEnergy f c η θ₀ k / energyRoot f c (θ k₀)) * w k := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
      _ ≤ ∑ j ∈ Finset.Ico k₀ k, 2 * ηs j * w (j + 1) := Finset.sum_le_sum fun j hj ↦ by
          rw [Finset.mem_Ico] at hj
          exact mul_le_mul (mul_le_mul_of_nonneg_left
              (globalAEGD_stepSize_ge_of_step_le hL hsmooth hpos hη θ₀ hB hstep hj.1 hj.2)
              two_pos.le)
            (sub_le_sub_right (globalAEGD_antitone_on_Icc_of_step_le hL hsmooth hpos hη θ₀ hB hstep
              (hj.1.trans (Nat.le_succ j)) hj.2 le_rfl) _)
            hwk_nn (mul_nonneg two_pos.le (globalAEGDStepSize_nonneg f c hη.le θ₀ j))
  have hk_sub_pos : (0 : ℝ) < ((k - k₀ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk)
  rw [le_div_iff₀ (mul_pos (mul_pos two_pos hk_sub_pos) hrk_pos), globalAEGDC1_def]
  rw [energyRoot_def] at hlow hgk0_pos
  have hgk0_ne := hgk0_pos.ne'; have hη_ne := hη.ne'
  have hmul := mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (d k)] :
    2 * ((k - k₀ : ℕ) : ℝ) * (η * globalAEGDEnergy f c η θ₀ k / Real.sqrt (f (θ k₀) + c)) * w k ≤
      d k₀ ^ 2) hgk0_pos.le
  rw [show Real.sqrt (f (θ k₀) + c) * (2 * ((k - k₀ : ℕ) : ℝ) *
      (η * globalAEGDEnergy f c η θ₀ k / Real.sqrt (f (θ k₀) + c)) * w k) =
    w k * (2 * ((k - k₀ : ℕ) : ℝ) * globalAEGDEnergy f c η θ₀ k) * η by field_simp] at hmul
  have hmul2 := mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hη.le)
  rwa [show w k * (2 * ((k - k₀ : ℕ) : ℝ) * globalAEGDEnergy f c η θ₀ k) * η * η⁻¹ =
      w k * (2 * ((k - k₀ : ℕ) : ℝ) * globalAEGDEnergy f c η θ₀ k) by field_simp,
    show Real.sqrt (f (θ k₀) + c) * d k₀ ^ 2 * η⁻¹ =
      Real.sqrt (f (θ k₀) + c) / η * d k₀ ^ 2 by ring] at hmul2

/-- Case (iii) of the convergence-rate theorem: for `α`-strongly convex and `L`-smooth `f` with
global minimizer `θStar`, when `η_j ≤ 2 / (α + L)` for `k₀ ≤ j < k`,
`‖θ_k - θ^*‖ ≤ exp(-c_2 (k - k_0) r_k) ‖θ_{k_0} - θ^*‖`. -/
theorem norm_sub_le_exp_of_strongConvexOn_of_hasLipschitzGrad {α L : ℝ} {f : E → ℝ} {c η : ℝ}
    {θStar θ₀ : E} {k₀ k : ℕ}
    (hα : 0 < α) (hL : 0 < L) (hstrong : StrongConvexOn Set.univ α f)
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hmin : IsMinOn f Set.univ θStar)
    (hpos : ∀ θ : E, 0 < f θ + c) (hη : 0 < η) (hk : k₀ ≤ k)
    (hstep : ∀ j, k₀ ≤ j → j < k → globalAEGDStepSize f c η θ₀ j ≤ 2 / (α + L)) :
    ‖globalAEGDIter f c η θ₀ k - θStar‖ ≤
      Real.exp (-globalAEGDC2 α η f c (globalAEGDIter f c η θ₀ k₀) *
          ((k - k₀ : ℕ) : ℝ) * globalAEGDEnergy f c η θ₀ k) *
        ‖globalAEGDIter f c η θ₀ k₀ - θStar‖ := by
  have hB : 2 / (α + L) ≤ 2 / L := div_le_div_of_nonneg_left two_pos.le hL (by linarith)
  have hdiff := differentiable_of_hasLipschitzGrad hsmooth
  have hgrad_star : gradient f θStar = 0 := hsmooth.grad_eq_zero_of_isMin hmin
  have hprod := exp_prod_Ico_bound (fun j ↦ ‖globalAEGDIter f c η θ₀ j - θStar‖)
      (globalAEGDStepSize f c η θ₀) hk fun j hj0 hjk ↦ by
    have hηj_pos := globalAEGDStepSize_pos hη (hpos θ₀) (hpos (globalAEGDIter f c η θ₀ j))
    have hsucc := globalAEGDIter_succ_eq_sub_stepSize_smul hdiff hpos η θ₀ j
    by_cases hθeq : globalAEGDIter f c η θ₀ j = θStar
    · rw [hsucc, hθeq, hgrad_star, smul_zero, sub_zero, sub_self, norm_zero, mul_zero]
    · have hnt : Nontrivial E := ⟨⟨globalAEGDIter f c η θ₀ j, θStar, hθeq⟩⟩
      have hαL := hstrong.le_of_hasLipschitzGrad hsmooth
      have hαη : α * globalAEGDStepSize f c η θ₀ j ≤ 1 := by
        have h1 := (le_div_iff₀ (add_pos hα hL)).mp (hstep j hj0 hjk); nlinarith
      have hcontr := TauCeti.norm_gradStep_sub_le_of_strongConvexOn_of_hasLipschitzGrad
        hα hL hstrong hsmooth hηj_pos.le (hstep j hj0 hjk) hαη (globalAEGDIter f c η θ₀ j) θStar
      rw [hgrad_star, smul_zero, sub_zero, ← hsucc] at hcontr
      exact hcontr.trans (mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (-α * globalAEGDStepSize f c η θ₀ j)]) (norm_nonneg _))
  have hsum_step := sum_Ico_stepSize_ge hL hsmooth hpos hη θ₀ hB hstep
  have hexp_le : Real.exp (-α * ∑ j ∈ Finset.Ico k₀ k, globalAEGDStepSize f c η θ₀ j) ≤
      Real.exp (-globalAEGDC2 α η f c (globalAEGDIter f c η θ₀ k₀) *
        ((k - k₀ : ℕ) : ℝ) * globalAEGDEnergy f c η θ₀ k) := by
    rw [Real.exp_le_exp, globalAEGDC2_def]
    have hmul := mul_le_mul_of_nonneg_left hsum_step hα.le
    linarith [show -(α * (((k - k₀ : ℕ) : ℝ) * (η * globalAEGDEnergy f c η θ₀ k /
          Real.sqrt (f (globalAEGDIter f c η θ₀ k₀) + c)))) =
        -(α * η / Real.sqrt (f (globalAEGDIter f c η θ₀ k₀) + c)) *
          ((k - k₀ : ℕ) : ℝ) * globalAEGDEnergy f c η θ₀ k by ring]
  exact hprod.trans (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _))

/-- Limiting-energy PL rate corollary: when `0 < r^*`, `r_k` in the exponential objective bound can
be replaced by `r^*`, yielding an explicit linear convergence rate `O(exp(-c_0 r^* (k - k_0)))`. -/
theorem sub_le_exp_energyLim_of_isPolyakLojasiewicz {L μ : ℝ} {f : E → ℝ} {c η : ℝ}
    {θStar θ₀ : E} {k₀ k : ℕ}
    (hL : 0 < L) (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hpl : TauCeti.IsPolyakLojasiewicz μ (f θStar) f (gradient f))
    (hpos : ∀ θ : E, 0 < f θ + c) (hη : 0 < η) (hk : k₀ ≤ k)
    (hstep : ∀ j, k₀ ≤ j → j < k → globalAEGDStepSize f c η θ₀ j ≤ 1 / L) :
    f (globalAEGDIter f c η θ₀ k) - f θStar ≤
      Real.exp (-globalAEGDC0 μ η f c (globalAEGDIter f c η θ₀ k₀) *
          ((k - k₀ : ℕ) : ℝ) * globalAEGDEnergyLim f c η θ₀) *
        (f (globalAEGDIter f c η θ₀ k₀) - f θStar) := by
  have hc0 : 0 ≤ globalAEGDC0 μ η f c (globalAEGDIter f c η θ₀ k₀) := by
    rw [globalAEGDC0_def]; exact div_nonneg (mul_nonneg hpl.pos.le hη.le) (Real.sqrt_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left (globalAEGDEnergyLim_le f c hη.le θ₀ k)
    (mul_nonneg hc0 (Nat.cast_nonneg (k - k₀)))
  exact (sub_le_exp_of_isPolyakLojasiewicz hL hsmooth hpl hpos hη hk hstep).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (hpl.sub_nonneg _))

/-- Limiting-energy convex rate corollary: when `0 < r^*`, `r_k` in the convex rate bound can be
replaced by `r^*`, yielding an explicit `O(1 / (k - k_0))` sublinear convergence rate. -/
theorem sub_le_energyLim_of_convexOn_of_hasLipschitzGrad {L : ℝ} {f : E → ℝ} {c η : ℝ}
    {θStar θ₀ : E} {k₀ k : ℕ}
    (hconv : ConvexOn ℝ Set.univ f) (hL : 0 < L)
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hmin : IsMinOn f Set.univ θStar)
    (hpos : ∀ θ : E, 0 < f θ + c) (hη : 0 < η)
    (hlim_pos : 0 < globalAEGDEnergyLim f c η θ₀) (hk : k₀ < k)
    (hstep : ∀ j, k₀ ≤ j → j < k → globalAEGDStepSize f c η θ₀ j ≤ 1 / L) :
    f (globalAEGDIter f c η θ₀ k) - f θStar ≤
      globalAEGDC1 η f c (globalAEGDIter f c η θ₀ k₀) * ‖globalAEGDIter f c η θ₀ k₀ - θStar‖ ^ 2 /
        (2 * ((k - k₀ : ℕ) : ℝ) * globalAEGDEnergyLim f c η θ₀) := by
  have hk_pos : (0 : ℝ) < ((k - k₀ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk)
  have hnum_nn : 0 ≤ globalAEGDC1 η f c (globalAEGDIter f c η θ₀ k₀) *
      ‖globalAEGDIter f c η θ₀ k₀ - θStar‖ ^ 2 := by rw [globalAEGDC1_def]; positivity
  exact (sub_le_of_convexOn_of_hasLipschitzGrad hconv hL hsmooth hmin hpos hη hk hstep).trans
    (div_le_div_of_nonneg_left hnum_nn (mul_pos (mul_pos two_pos hk_pos) hlim_pos)
      (mul_le_mul_of_nonneg_left (globalAEGDEnergyLim_le f c hη.le θ₀ k)
        (mul_pos two_pos hk_pos).le))

/-- Limiting-energy strongly convex rate corollary: when `0 < r^*`, `r_k` in the strongly convex
rate bound can be replaced by `r^*`, yielding an explicit linear rate `O(exp(-c_2 r^* (k - k_0)))`.
-/
theorem norm_sub_le_exp_energyLim_of_strongConvexOn_of_hasLipschitzGrad {α L : ℝ} {f : E → ℝ}
    {c η : ℝ} {θStar θ₀ : E} {k₀ k : ℕ}
    (hα : 0 < α) (hL : 0 < L) (hstrong : StrongConvexOn Set.univ α f)
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hmin : IsMinOn f Set.univ θStar)
    (hpos : ∀ θ : E, 0 < f θ + c) (hη : 0 < η) (hk : k₀ ≤ k)
    (hstep : ∀ j, k₀ ≤ j → j < k → globalAEGDStepSize f c η θ₀ j ≤ 2 / (α + L)) :
    ‖globalAEGDIter f c η θ₀ k - θStar‖ ≤
      Real.exp (-globalAEGDC2 α η f c (globalAEGDIter f c η θ₀ k₀) *
          ((k - k₀ : ℕ) : ℝ) * globalAEGDEnergyLim f c η θ₀) *
        ‖globalAEGDIter f c η θ₀ k₀ - θStar‖ := by
  have hc2 : 0 ≤ globalAEGDC2 α η f c (globalAEGDIter f c η θ₀ k₀) := by
    rw [globalAEGDC2_def]; positivity
  have hmul := mul_le_mul_of_nonneg_left (globalAEGDEnergyLim_le f c hη.le θ₀ k)
    (mul_nonneg hc2 (Nat.cast_nonneg (k - k₀)))
  exact (norm_sub_le_exp_of_strongConvexOn_of_hasLipschitzGrad
    hα hL hstrong hsmooth hmin hpos hη hk hstep).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (norm_nonneg _))

end ConvergenceRates

/-! ### Section 3.3: Energy Behavior and Sufficient Step-Size Thresholds -/

section EnergyBehavior

section SmoothnessThresholds

/-- Smoothness constant `L_g = (1 / (2 g^*)) (L + G_∞^2 / (2 (g^*)^2))` for `g = \sqrt{f + c}`.
-/
def energySmoothConst (L G_inf gStar : ℝ) : ℝ := 1 / (2 * gStar) * (L + G_inf ^ 2 / (2 * gStar ^ 2))

/-- Definitional formula for `energySmoothConst`. -/
theorem energySmoothConst_def (L G_inf gStar : ℝ) :
    energySmoothConst L G_inf gStar = 1 / (2 * gStar) * (L + G_inf ^ 2 / (2 * gStar ^ 2)) := rfl

/-- Nonnegativity of `energySmoothConst` when `0 ≤ L` and `0 < gStar`. -/
theorem energySmoothConst_nonneg {L : ℝ} (hL : 0 ≤ L) (G_inf : ℝ) {gStar : ℝ} (hg : 0 < gStar) :
    0 ≤ energySmoothConst L G_inf gStar := by rw [energySmoothConst_def]; positivity

/-- Strict positivity of `energySmoothConst` when `0 < gStar`, `0 ≤ L`, and `0 < L ∨ 0 < G_inf`.
-/
theorem energySmoothConst_pos {L G_inf gStar : ℝ} (hL : 0 ≤ L) (hg : 0 < gStar)
    (hpos : 0 < L ∨ 0 < G_inf) : 0 < energySmoothConst L G_inf gStar := by
  rw [energySmoothConst_def]
  rcases hpos with hL0 | hG0
  · exact mul_pos (by positivity) (add_pos_of_pos_of_nonneg hL0 (by positivity))
  · exact mul_pos (by positivity) (add_pos_of_nonneg_of_pos hL (by positivity))

/-- Step-size threshold `τ = 2 g^* / (L_g g(θ₀)^2)` ensuring `0 < r^*`. -/
def globalAEGDTau (L G_inf gStar g₀ : ℝ) : ℝ :=
  2 * gStar / (energySmoothConst L G_inf gStar * g₀ ^ 2)

/-- Definitional formula for `globalAEGDTau`. -/
theorem globalAEGDTau_def (L G_inf gStar g₀ : ℝ) :
    globalAEGDTau L G_inf gStar g₀ = 2 * gStar / (energySmoothConst L G_inf gStar * g₀ ^ 2) := rfl

/-- Strict positivity of `globalAEGDTau` when `0 < gStar`, `0 < g₀`, `0 ≤ L`, and
`0 < L ∨ 0 < G_inf`. -/
theorem globalAEGDTau_pos {L G_inf gStar g₀ : ℝ} (hL : 0 ≤ L) (hg : 0 < gStar) (hg₀ : 0 < g₀)
    (hpos : 0 < L ∨ 0 < G_inf) : 0 < globalAEGDTau L G_inf gStar g₀ := by
  rw [globalAEGDTau_def]
  exact div_pos (mul_pos two_pos hg)
    (mul_pos (energySmoothConst_pos hL hg hpos) (sq_pos_of_pos hg₀))

/-- Stage-dependent threshold `τ_1 = 2 (g^* + r_{k_0} - g(θ_{k_0})) / (L_g r_{k_0}^2)` starting
from iterate `k_0`. -/
def globalAEGDTauFrom (L G_inf gStar r_k0 g_k0 : ℝ) : ℝ :=
  2 * (gStar + r_k0 - g_k0) / (energySmoothConst L G_inf gStar * r_k0 ^ 2)

/-- Definitional formula for `globalAEGDTauFrom`. -/
theorem globalAEGDTauFrom_def (L G_inf gStar r_k0 g_k0 : ℝ) :
    globalAEGDTauFrom L G_inf gStar r_k0 g_k0 =
      2 * (gStar + r_k0 - g_k0) / (energySmoothConst L G_inf gStar * r_k0 ^ 2) := rfl

end SmoothnessThresholds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Global `L_g`-smoothness of `g = energyRoot f c` when `f` is `L`-smooth, bounded below by
`f θStar` with `0 < f θStar + c`, and has bounded gradient norm `‖∇f θ‖ ≤ G_inf`. -/
theorem hasLipschitzGrad_energyRoot {L G_inf : ℝ} {f : E → ℝ} {c : ℝ} {θStar : E}
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hmin : ∀ θ : E, f θStar ≤ f θ) (hpos : 0 < f θStar + c)
    (hG : ∀ θ : E, ‖gradient f θ‖ ≤ G_inf) :
    (∀ θ : E, energyRoot f c θStar ≤ energyRoot f c θ) ∧
      TauCeti.HasLipschitzGrad (energySmoothConst L G_inf (energyRoot f c θStar))
        (energyRoot f c) (gradient (energyRoot f c)) := by
  have hG0 : 0 ≤ G_inf := (norm_nonneg _).trans (hG θStar)
  set g := energyRoot f c; set gStar := g θStar
  have hgStar_pos : 0 < gStar := energyRoot_pos hpos
  have hge : ∀ θ : E, gStar ≤ g θ := fun θ ↦ Real.sqrt_le_sqrt (by linarith [hmin θ])
  have hf_pos : ∀ θ : E, 0 < f θ + c := fun θ ↦ lt_of_lt_of_le hpos (by linarith [hmin θ])
  have hf_diff := differentiable_of_hasLipschitzGrad hsmooth
  have hfd : ∀ θ : E, HasFDerivAt g (innerSL ℝ (gradient g θ)) θ := fun θ ↦ by
    have hgrad := hasGradientAt_energyRoot (hf_diff θ) (hf_pos θ)
    rw [← hgrad.gradient] at hgrad
    exact PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL.mp hgrad
  have hnorm_fd : ∀ θ : E, ‖innerSL ℝ (gradient g θ)‖ ≤ G_inf / (2 * gStar) := fun θ ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hG0 (by positivity)) fun v ↦ ?_
    rw [innerSL_apply_apply]
    have hgn : ‖gradient g θ‖ ≤ G_inf / (2 * gStar) := by
      have hgθ_pos : 0 < g θ := lt_of_lt_of_le hgStar_pos (hge θ); dsimp only [g]
      rw [gradient_energyRoot_eq (hf_diff θ) (hf_pos θ), norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)), inv_mul_eq_div]
      exact div_le_div₀ hG0 (hG θ) (by positivity) (mul_le_mul_of_nonneg_left (hge θ) two_pos.le)
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hgn (norm_nonneg v))
  have hglip : ∀ x y : E, ‖g y - g x‖ ≤ G_inf / (2 * gStar) * ‖y - x‖ := fun x y ↦
    convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ ↦ (hfd z).hasFDerivWithinAt) (fun z _ ↦ hnorm_fd z) trivial trivial
  refine ⟨hge, energySmoothConst_nonneg hsmooth.nonneg G_inf hgStar_pos, hfd, fun x y ↦ ?_⟩
  have hgx_pos : 0 < g x := lt_of_lt_of_le hgStar_pos (hge x)
  have hgy_pos : 0 < g y := lt_of_lt_of_le hgStar_pos (hge y)
  have hgx_ne := hgx_pos.ne'; have hgy_ne := hgy_pos.ne'; have hg0 := hgStar_pos.ne'
  have hid : gradient g x - gradient g y = ((g y - g x) / (2 * g x * g y)) • gradient f x +
      (1 / (2 * g y)) • (gradient f x - gradient f y) := by
    rw [gradient_energyRoot_eq (hf_diff x) (hf_pos x),
      gradient_energyRoot_eq (hf_diff y) (hf_pos y), smul_sub, one_div,
      show (g y - g x) / (2 * g x * g y) = (2 * g x)⁻¹ - (2 * g y)⁻¹ by field_simp,
      sub_smul, sub_add_sub_cancel]
  have hn1 : ‖((g y - g x) / (2 * g x * g y)) • gradient f x‖ ≤
      G_inf ^ 2 / (4 * gStar ^ 3) * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * g x * g y)]
    have hsub := hglip x y; rw [Real.norm_eq_abs] at hsub
    have h1 : |g y - g x| / (2 * g x * g y) ≤
        (G_inf / (2 * gStar) * ‖y - x‖) / (2 * gStar ^ 2) :=
      div_le_div₀ (by positivity) hsub (by positivity) (by nlinarith [hge x, hge y])
    have h2 := mul_le_mul h1 (hG x) (norm_nonneg _) (by positivity)
    rw [norm_sub_rev] at h2; refine h2.trans_eq ?_; field_simp; ring
  have hn2 : ‖(1 / (2 * g y)) • (gradient f x - gradient f y)‖ ≤ L / (2 * gStar) * ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : 1 / (2 * g y) ≤ 1 / (2 * gStar) :=
      div_le_div_of_nonneg_left one_pos.le (by positivity) (by linarith [hge y])
    exact (mul_le_mul h1 (hsmooth.lipschitz x y) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hsum := (norm_add_le _ _).trans (add_le_add hn1 hn2)
  rw [← hid] at hsum; refine hsum.trans_eq ?_; rw [energySmoothConst_def]; field_simp; ring

private lemma energyLim_quadratic_ineq_from {L G_inf : ℝ} {f : E → ℝ} {c η : ℝ} {θStar θ₀ : E}
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hmin : ∀ θ : E, f θStar ≤ f θ) (hpos : 0 < f θStar + c)
    (hG : ∀ θ : E, ‖gradient f θ‖ ≤ G_inf) (hη : 0 < η) (k₀ : ℕ) :
    let Lg := energySmoothConst L G_inf (energyRoot f c θStar)
    let r := globalAEGDEnergy f c η θ₀
    let rLim := globalAEGDEnergyLim f c η θ₀
    Lg * η / 2 * (∑' j, (r (k₀ + j + 1) - r (k₀ + j)) ^ 2) + Lg * η / 2 * rLim ^ 2 - rLim +
        (energyRoot f c θStar + r k₀ - energyRoot f c (globalAEGDIter f c η θ₀ k₀)) -
        Lg * η / 2 * r k₀ ^ 2 ≤ 0 := by
  intro Lg r rLim
  obtain ⟨hge, hgsmooth⟩ := hasLipschitzGrad_energyRoot hsmooth hmin hpos hG
  set g := energyRoot f c; set θ := globalAEGDIter f c η θ₀
  have hstep : ∀ j : ℕ, g (θ (j + 1)) - g (θ j) ≤ (r (j + 1) - r j) +
      Lg * η / 2 * (r j ^ 2 - r (j + 1) ^ 2 - (r (j + 1) - r j) ^ 2) := fun j ↦ by
    have hq := hgsmooth.apply_le_add_inner_add_div_norm_sq (θ j) (θ (j + 1))
    have hsub := globalAEGDEnergy_succ_sub f c hη.le θ₀ j
    have hsq := globalAEGDEnergy_sq_succ f c hη θ₀ j; have hη0 := hη.ne'
    have hnorm : ‖θ (j + 1) - θ j‖ ^ 2 = η * (r j ^ 2 - r (j + 1) ^ 2 - (r (j + 1) - r j) ^ 2) := by
      have h1 : η⁻¹ * ‖θ (j + 1) - θ j‖ ^ 2 = r j ^ 2 - r (j + 1) ^ 2 - (r (j + 1) - r j) ^ 2 := by
        dsimp only [θ, r]; linarith
      calc ‖θ (j + 1) - θ j‖ ^ 2 = η * (η⁻¹ * ‖θ (j + 1) - θ j‖ ^ 2) := by field_simp
        _ = η * (r j ^ 2 - r (j + 1) ^ 2 - (r (j + 1) - r j) ^ 2) := by rw [h1]
    dsimp only [g, θ, r] at hq hsub hnorm ⊢; rw [← hsub, hnorm] at hq
    linarith [show Lg / 2 * (η * (r j ^ 2 - r (j + 1) ^ 2 - (r (j + 1) - r j) ^ 2)) =
      Lg * η / 2 * (r j ^ 2 - r (j + 1) ^ 2 - (r (j + 1) - r j) ^ 2) by ring]
  have hfin : ∀ m : ℕ, Lg * η / 2 * (∑ j ∈ Finset.range m, (r (k₀ + j + 1) - r (k₀ + j)) ^ 2) +
        Lg * η / 2 * r (k₀ + m) ^ 2 - r (k₀ + m) + (g θStar + r k₀ - g (θ k₀)) -
        Lg * η / 2 * r k₀ ^ 2 ≤ 0 := fun m ↦ by
    have hsum_step := Finset.sum_le_sum fun j (_ : j ∈ Finset.range m) ↦ hstep (k₀ + j)
    have htg : ∑ j ∈ Finset.range m, (g (θ (k₀ + j + 1)) - g (θ (k₀ + j))) =
        g (θ (k₀ + m)) - g (θ k₀) := by
      simpa [Nat.add_assoc] using Finset.sum_range_sub (fun j ↦ g (θ (k₀ + j))) m
    have htr : ∑ j ∈ Finset.range m, (r (k₀ + j + 1) - r (k₀ + j)) = r (k₀ + m) - r k₀ := by
      simpa [Nat.add_assoc] using Finset.sum_range_sub (fun j ↦ r (k₀ + j)) m
    have htr2 : ∑ j ∈ Finset.range m, (r (k₀ + j) ^ 2 - r (k₀ + j + 1) ^ 2) =
        r k₀ ^ 2 - r (k₀ + m) ^ 2 := by
      simpa [Nat.add_assoc] using Finset.sum_range_sub' (fun j ↦ r (k₀ + j) ^ 2) m
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, htg, htr, htr2]
      at hsum_step; linarith [hge (θ (k₀ + m))]
  have hsum_tail : Summable (fun j ↦ (r (k₀ + j + 1) - r (k₀ + j)) ^ 2) := by
    simpa [Nat.add_comm _ k₀, Nat.add_assoc] using
      (summable_nat_add_iff k₀).mpr (summable_globalAEGDEnergy_succ_sub_sq f c hη θ₀)
  have htend_r : Tendsto (fun m ↦ r (k₀ + m)) atTop (𝓝 rLim) := by
    convert (tendsto_globalAEGDEnergyLim f c hη.le θ₀).comp (tendsto_add_atTop_nat k₀) using 1
    ext m; simp [r, Nat.add_comm]
  exact le_of_tendsto (((((tendsto_const_nhds.mul hsum_tail.hasSum.tendsto_sum_nat).add
    (tendsto_const_nhds.mul (htend_r.pow 2))).sub htend_r).add tendsto_const_nhds).sub
    tendsto_const_nhds) (Eventually.of_forall hfin)

private lemma sum_energy_diff_sq_add_energyLim_sq_pos {f : E → ℝ} {c η : ℝ} {θ₀ : E}
    (hf0 : 0 < f θ₀ + c) (hη : 0 < η) (k₀ : ℕ) :
    0 < (∑' j, (globalAEGDEnergy f c η θ₀ (k₀ + j + 1) - globalAEGDEnergy f c η θ₀ (k₀ + j)) ^ 2) +
      globalAEGDEnergyLim f c η θ₀ ^ 2 := by
  set r := globalAEGDEnergy f c η θ₀
  have hsum_tail : Summable (fun j ↦ (r (k₀ + j + 1) - r (k₀ + j)) ^ 2) := by
    simpa [Nat.add_comm _ k₀, Nat.add_assoc] using
      (summable_nat_add_iff k₀).mpr (summable_globalAEGDEnergy_succ_sub_sq f c hη θ₀)
  have hts_nn : 0 ≤ ∑' j, (r (k₀ + j + 1) - r (k₀ + j)) ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
  refine lt_of_le_of_ne (add_nonneg hts_nn (sq_nonneg _)) fun heq ↦ ?_
  have hsum0 : ∑' j, (r (k₀ + j + 1) - r (k₀ + j)) ^ 2 = 0 :=
    le_antisymm (by linarith [sq_nonneg (globalAEGDEnergyLim f c η θ₀)]) hts_nn
  have hlim0 : globalAEGDEnergyLim f c η θ₀ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
  have hconst : ∀ m : ℕ, r (k₀ + m) = r k₀ := fun m ↦ by
    induction m with | zero => rfl | succ m ih =>
      have hj : (r (k₀ + m + 1) - r (k₀ + m)) ^ 2 ≤ 0 := hsum0 ▸
        (Finset.single_le_sum (f := fun j ↦ (r (k₀ + j + 1) - r (k₀ + j)) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans
          (hsum_tail.sum_le_tsum (Finset.range (m + 1)) fun _ _ ↦ sq_nonneg _)
      have h0 := sq_eq_zero_iff.mp (le_antisymm hj (sq_nonneg _))
      simpa [Nat.add_assoc] using (sub_eq_zero.mp h0).trans ih
  have htend : Tendsto (fun m ↦ r (k₀ + m)) atTop (𝓝 0) := by
    convert (tendsto_globalAEGDEnergyLim f c hη.le θ₀).comp (tendsto_add_atTop_nat k₀) using 1
    · ext m; simp [r, Nat.add_comm]
    · simp [hlim0]
  exact (globalAEGDEnergy_pos hf0 hη.le k₀).ne' (tendsto_const_nhds_iff.mp (htend.congr hconst))

private lemma energyLim_eq_energyRoot_of_const_zero {L G_inf : ℝ} {f : E → ℝ} {c η : ℝ}
    {θStar θ₀ : E} (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hmin : ∀ θ : E, f θStar ≤ f θ) (hpos : 0 < f θStar + c)
    (hG : ∀ θ : E, ‖gradient f θ‖ ≤ G_inf) (hη : 0 < η)
    (hLg0 : energySmoothConst L G_inf (energyRoot f c θStar) = 0) :
    energyRoot f c θ₀ = energyRoot f c θStar ∧
      globalAEGDEnergyLim f c η θ₀ = energyRoot f c θStar := by
  have hgStar_pos := energyRoot_pos hpos
  rw [energySmoothConst_def, mul_eq_zero, one_div, inv_eq_zero] at hLg0
  have hsum0 : L + G_inf ^ 2 / (2 * energyRoot f c θStar ^ 2) = 0 :=
    hLg0.resolve_left (mul_pos two_pos hgStar_pos).ne'
  have hG0' : G_inf = 0 := sq_eq_zero_iff.mp ((div_eq_zero_iff.mp
    ((add_eq_zero_iff_of_nonneg hsmooth.nonneg (by positivity)).mp hsum0).2).resolve_right
    (by positivity))
  have hf_diff := differentiable_of_hasLipschitzGrad hsmooth
  have hf_pos : ∀ θ : E, 0 < f θ + c := fun θ ↦ lt_of_lt_of_le hpos (by linarith [hmin θ])
  have hgrad_g : ∀ θ : E, gradient (energyRoot f c) θ = 0 := fun θ ↦ by
    have hgf : gradient f θ = 0 := norm_le_zero_iff.mp (by linarith [hG θ])
    rw [gradient_energyRoot_eq (hf_diff θ) (hf_pos θ), hgf, smul_zero]
  have hgsmooth := (hasLipschitzGrad_energyRoot hsmooth hmin hpos hG).2
  have hg0_eq : energyRoot f c θ₀ = energyRoot f c θStar := by
    have hlip := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := energyRoot f c) (f' := fun _ ↦ (0 : E →L[ℝ] ℝ)) (C := 0)
      (fun z _ ↦ by
        have h := (hgsmooth.hasFDerivAt z).hasFDerivWithinAt (s := Set.univ)
        rwa [hgrad_g z, map_zero] at h)
      (fun _ _ ↦ by simp) (x := θ₀) (y := θStar) trivial trivial
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hlip; exact hlip.symm
  have hr_const : ∀ j : ℕ, globalAEGDEnergy f c η θ₀ j = energyRoot f c θStar := fun j ↦ by
    induction j with | zero => exact hg0_eq | succ j ih => simp [globalAEGDEnergy_succ, hgrad_g, ih]
  exact ⟨hg0_eq, (tendsto_const_nhds_iff.mp
    ((tendsto_globalAEGDEnergyLim f c hη.le θ₀).congr hr_const)).symm⟩

/-- Quadratic limiting inequality for `r^*`:
`\frac{L_g \eta}{2}\sum_{j=0}^\infty(r_{j+1}-r_j)^2 + \frac{L_g \eta}{2}(r^*)^2 - r^* +
g(\theta^*)(1 - \eta/\tau) \le 0`. -/
theorem energyLim_quadratic_ineq {L G_inf : ℝ} {f : E → ℝ} {c η : ℝ} {θStar θ₀ : E}
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hmin : ∀ θ : E, f θStar ≤ f θ) (hpos : 0 < f θStar + c)
    (hG : ∀ θ : E, ‖gradient f θ‖ ≤ G_inf) (hη : 0 < η) :
    let Lg := energySmoothConst L G_inf (energyRoot f c θStar)
    let τ := globalAEGDTau L G_inf (energyRoot f c θStar) (energyRoot f c θ₀)
    let r := globalAEGDEnergy f c η θ₀
    let rLim := globalAEGDEnergyLim f c η θ₀
    Lg * η / 2 * (∑' j, (r (j + 1) - r j) ^ 2) + Lg * η / 2 * rLim ^ 2 - rLim +
        energyRoot f c θStar * (1 - η / τ) ≤ 0 := by
  intro Lg τ r rLim; by_cases hLg0 : Lg = 0
  · obtain ⟨_, hlim⟩ :=
      energyLim_eq_energyRoot_of_const_zero (θ₀ := θ₀) hsmooth hmin hpos hG hη hLg0
    have hτ0 : τ = 0 := by
      dsimp only [τ]; rw [globalAEGDTau_def]
      rw [show energySmoothConst L G_inf (energyRoot f c θStar) = 0 from hLg0, zero_mul, div_zero]
    dsimp only [Lg] at hLg0; dsimp only [Lg, rLim]; rw [hLg0, hτ0, hlim]; norm_num
  · have hineq := energyLim_quadratic_ineq_from (θ₀ := θ₀) hsmooth hmin hpos hG hη 0
    dsimp only [Lg, r, rLim] at hineq ⊢
    simp only [Nat.zero_add, globalAEGDEnergy_zero, globalAEGDIter_zero, add_sub_cancel_right]
      at hineq
    have hg0_ne : energyRoot f c θ₀ ≠ 0 :=
      (energyRoot_pos (f := f) (c := c) (lt_of_lt_of_le hpos (by linarith [hmin θ₀]))).ne'
    have hgStar_ne : energyRoot f c θStar ≠ 0 := (energyRoot_pos hpos).ne'
    have hτ : energyRoot f c θStar * (1 - η / τ) = energyRoot f c θStar -
        energySmoothConst L G_inf (energyRoot f c θStar) * η / 2 * energyRoot f c θ₀ ^ 2 := by
      dsimp only [τ]; rw [globalAEGDTau_def]; field_simp
    linarith [hineq, hτ]

/-- Strict lower bound `g(\theta^*) (1 - \eta / \tau) < r^*` whenever `0 < L` or `0 < G_\infty`. -/
theorem globalAEGDTau_lt_energyLim {L G_inf : ℝ} {f : E → ℝ} {c η : ℝ} {θStar θ₀ : E}
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f)) (hmin : ∀ θ : E, f θStar ≤ f θ)
    (hpos : 0 < f θStar + c) (hG : ∀ θ : E, ‖gradient f θ‖ ≤ G_inf)
    (hLg : 0 < L ∨ 0 < G_inf) (hη : 0 < η) :
    energyRoot f c θStar *
        (1 - η / globalAEGDTau L G_inf (energyRoot f c θStar) (energyRoot f c θ₀)) <
      globalAEGDEnergyLim f c η θ₀ := by
  have hineq := energyLim_quadratic_ineq (θ₀ := θ₀) hsmooth hmin hpos hG hη; dsimp only at hineq
  have hLg_pos := energySmoothConst_pos hsmooth.nonneg (energyRoot_pos hpos) hLg
  have hpos_sum := sum_energy_diff_sq_add_energyLim_sq_pos
    (f := f) (c := c) (θ₀ := θ₀) (lt_of_lt_of_le hpos (by linarith [hmin θ₀])) hη 0
  simp only [Nat.zero_add] at hpos_sum
  have hstrict : 0 < energySmoothConst L G_inf (energyRoot f c θStar) * η / 2 *
      ((∑' j, (globalAEGDEnergy f c η θ₀ (j + 1) - globalAEGDEnergy f c η θ₀ j) ^ 2) +
        globalAEGDEnergyLim f c η θ₀ ^ 2) := mul_pos (by positivity) hpos_sum
  linarith

/-- Energy-positivity threshold corollary: if `0 < η ≤ τ`, then `0 < r^*`. -/
theorem energyLim_pos_of_le_globalAEGDTau {L G_inf : ℝ} {f : E → ℝ} {c η : ℝ} {θStar θ₀ : E}
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hmin : ∀ θ : E, f θStar ≤ f θ) (hpos : 0 < f θStar + c)
    (hG : ∀ θ : E, ‖gradient f θ‖ ≤ G_inf) (hη : 0 < η)
    (hητ : η ≤ globalAEGDTau L G_inf (energyRoot f c θStar) (energyRoot f c θ₀)) :
    0 < globalAEGDEnergyLim f c η θ₀ := by
  by_cases hLg : 0 < L ∨ 0 < G_inf
  · have hτ := globalAEGDTau_pos hsmooth.nonneg (energyRoot_pos hpos)
      (energyRoot_pos (f := f) (c := c) (θ := θ₀) (lt_of_lt_of_le hpos (by linarith [hmin θ₀]))) hLg
    exact (mul_nonneg (energyRoot_nonneg _ _ _) (sub_nonneg.mpr ((div_le_one hτ).mpr hητ))).trans_lt
      (globalAEGDTau_lt_energyLim hsmooth hmin hpos hG hLg hη)
  · push Not at hLg
    have hG0 : 0 ≤ G_inf := (norm_nonneg _).trans (hG θStar)
    rw [globalAEGDTau_def, energySmoothConst_def, le_antisymm hLg.1 hsmooth.nonneg,
      le_antisymm hLg.2 hG0] at hητ
    simp only [sq, zero_mul, zero_div, add_zero, mul_zero, div_zero] at hητ; linarith

/-- Stage-dependent energy-positivity criterion from iterate `k_0`: if `0 < η ≤ τ_1(k_0)`, then
`0 < r^*`. -/
theorem energyLim_pos_of_le_globalAEGDTauFrom {L G_inf : ℝ} {f : E → ℝ} {c η : ℝ}
    {θStar θ₀ : E} (k₀ : ℕ)
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hmin : ∀ θ : E, f θStar ≤ f θ) (hpos : 0 < f θStar + c)
    (hG : ∀ θ : E, ‖gradient f θ‖ ≤ G_inf) (hη : 0 < η)
    (hητ : η ≤ globalAEGDTauFrom L G_inf (energyRoot f c θStar)
      (globalAEGDEnergy f c η θ₀ k₀) (energyRoot f c (globalAEGDIter f c η θ₀ k₀))) :
    0 < globalAEGDEnergyLim f c η θ₀ := by
  set Lg := energySmoothConst L G_inf (energyRoot f c θStar)
  have hLg_nn := energySmoothConst_nonneg hsmooth.nonneg G_inf (energyRoot_pos hpos)
  by_cases hLg0 : Lg = 0
  · rw [globalAEGDTauFrom_def] at hητ
    simp only [show energySmoothConst L G_inf (energyRoot f c θStar) = 0 from hLg0,
      zero_mul, div_zero] at hητ; linarith
  · have hLg_pos : 0 < Lg := lt_of_le_of_ne hLg_nn (Ne.symm hLg0)
    have hf0 : 0 < f θ₀ + c := lt_of_lt_of_le hpos (by linarith [hmin θ₀])
    rw [globalAEGDTauFrom_def, le_div_iff₀ (mul_pos hLg_pos
      (sq_pos_of_pos (globalAEGDEnergy_pos hf0 hη.le k₀)))] at hητ
    have hineq := energyLim_quadratic_ineq_from (θ₀ := θ₀) hsmooth hmin hpos hG hη k₀
    dsimp only at hineq
    have hstrict : 0 < Lg * η / 2 * ((∑' j, (globalAEGDEnergy f c η θ₀ (k₀ + j + 1) -
          globalAEGDEnergy f c η θ₀ (k₀ + j)) ^ 2) + globalAEGDEnergyLim f c η θ₀ ^ 2) :=
      mul_pos (by positivity) (sum_energy_diff_sq_add_energyLim_sq_pos hf0 hη k₀)
    linarith

end EnergyBehavior

/-! ### Source Discrepancy Witness: Non-Strict Energy Monotonicity -/

/-- Counterexample showing that global AEGD energy `r_k` need not be strictly decreasing even from
a non-stationary initial point `θ₀ = 1` on `f(x) = x^2 / 2`: with `c = 1 / 2` and `η = 2`, the
first step reaches `θ₁ = 0` (`∇f(θ₁) = 0`), after which `r_k = r^* = 1 / 2` for all `k ≥ 1`. -/
theorem globalAEGDEnergy_not_strictAnti_example :
    let f : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    gradient f (1 : ℝ) ≠ 0 ∧
      globalAEGDIter f (1 / 2) 2 (1 : ℝ) 1 = 0 ∧
        globalAEGDEnergy f (1 / 2) 2 (1 : ℝ) 2 = globalAEGDEnergy f (1 / 2) 2 (1 : ℝ) 1 ∧
          globalAEGDEnergyLim f (1 / 2) 2 (1 : ℝ) = globalAEGDEnergy f (1 / 2) 2 (1 : ℝ) 1 := by
  intro f
  have hgrad_f : ∀ x : ℝ, gradient f x = x := fun x ↦ by
    have hd : HasDerivAt f x x := by simpa using (hasDerivAt_pow 2 x).div_const 2
    have heq : innerSL ℝ x = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) x := by ext; simp
    exact (PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL.mpr
      (heq ▸ hd.hasFDerivAt)).gradient
  have hf_diff : Differentiable ℝ f := fun x ↦ (hasDerivAt_pow 2 x |>.div_const 2).differentiableAt
  have hf_pos : ∀ x : ℝ, 0 < f x + 1 / 2 := fun x ↦ by dsimp only [f]; positivity
  have hg1 : energyRoot f (1 / 2) 1 = 1 := by norm_num [energyRoot_def, f]
  have hgrad_g1 : gradient (energyRoot f (1 / 2)) 1 = 1 / 2 := by
    rw [gradient_energyRoot_eq (hf_diff 1) (hf_pos 1), hgrad_f 1, hg1]; norm_num
  have hgrad_g0 : gradient (energyRoot f (1 / 2)) 0 = 0 := by
    rw [gradient_energyRoot_eq (hf_diff 0) (hf_pos 0), hgrad_f 0, smul_zero]
  have hr1 : globalAEGDEnergy f (1 / 2) 2 (1 : ℝ) 1 = 1 / 2 := by
    rw [globalAEGDEnergy_succ, globalAEGDEnergy_zero, globalAEGDIter_zero, hg1, hgrad_g1]; norm_num
  have hθ1 : globalAEGDIter f (1 / 2) 2 (1 : ℝ) 1 = 0 := by
    rw [globalAEGDIter_succ, globalAEGDIter_zero, hr1, hgrad_g1]; norm_num
  have htail : ∀ m : ℕ, globalAEGDIter f (1 / 2) 2 (1 : ℝ) (1 + m) = 0 ∧
      globalAEGDEnergy f (1 / 2) 2 (1 : ℝ) (1 + m) = 1 / 2 := fun m ↦ by
    induction m with | zero => exact ⟨hθ1, hr1⟩ | succ m ih =>
      refine ⟨?_, ?_⟩
      · rw [← Nat.add_assoc, globalAEGDIter_succ, ih.1, hgrad_g0, smul_zero, sub_zero]
      · rw [← Nat.add_assoc, globalAEGDEnergy_succ, ih.1, hgrad_g0, ih.2]; norm_num
  have hlim : globalAEGDEnergyLim f (1 / 2) 2 (1 : ℝ) = 1 / 2 := by
    have ht0 : Tendsto (fun m ↦ globalAEGDEnergy f (1 / 2) 2 (1 : ℝ) (1 + m)) atTop
        (𝓝 (globalAEGDEnergyLim f (1 / 2) 2 (1 : ℝ))) := by
      convert (tendsto_globalAEGDEnergyLim f (1 / 2) (by norm_num : (0 : ℝ) ≤ 2) (1 : ℝ)).comp
        (tendsto_add_atTop_nat 1) using 1
      ext m; simp [Nat.add_comm]
    exact (tendsto_const_nhds_iff.mp (ht0.congr (fun m ↦ (htail m).2))).symm
  exact ⟨by rw [hgrad_f 1]; norm_num, hθ1, (htail 1).2.trans hr1.symm, hlim.trans hr1.symm⟩

end Papers.arxiv_2010_05109

end
