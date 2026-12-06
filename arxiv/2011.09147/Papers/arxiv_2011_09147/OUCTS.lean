module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Cufaro Petroni, Piergiacomo Sabino,
   "Tempered stable distributions and finite variation Ornstein-Uhlenbeck processes",
   arXiv:2011.09147v1, https://arxiv.org/abs/2011.09147. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_09147.ClassicalTemperedStable
public import Papers.arxiv_2011_09147.OUPreliminaries
public import Papers.arxiv_2011_09147.Simulation
public import TauCeti.Probability.Distributions.Gamma.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Measure.Mixture.Basic
import TauCeti.Probability.Distributions.Gamma.Measurability

/-!
# Finite-Variation OU-CTS Transition Decomposition (`arXiv:2011.09147v1`, Section 5)

Formalization of Proposition `prop:ou:ts` (`eq:prop:outs_1`, `eq:outs:intensity`,
`eq:outs:jumps`, `fJint`, `Figure 1`, `rem:ou:cts:mixture`, `eq:prop:outs`) from Section 5 of
Nicola Cufaro Petroni and Piergiacomo Sabino, *Tempered stable distributions and finite variation
Ornstein-Uhlenbeck processes* (`arXiv:2011.09147v1`):

1. **OU-CTS compound Poisson intensity and jump PDF**: `ouCtsRemIntensity`, `ouCtsJumpPDF`,
   `ouCtsJumpPDFInt`, `ouCtsJumpLaw`, and `ouCtsInnovationMeasure`.
2. **Jump density identities & asymptotics**: integration-by-parts identification
   `ouCtsJumpPDFInt_eq_ouCtsJumpPDF`, closed-form upper incomplete Gamma formula
   `ouCtsJumpPDF_eq_upperIncompleteGamma`, small-$x$ bound $f_J(x) = O(x^{-\alpha})$
   (`ouCtsJumpPDF_isBigO_rpow_neg`, Figure 1), and Gamma rate-mixture representation
   `ouCtsJumpLaw_eq_bind_gammaMeasure`.
3. **Transition decomposition** (`prop:ou:ts`, `eq:prop:outs`):
   `ouTransitionLevyDensity_ctsLevyDensity_eq` and `prop_ou_ts`.

## Main declarations

* `Papers.arxiv_2011_09147.ouCtsRemIntensity`,
  `Papers.arxiv_2011_09147.ouCtsJumpPDF`,
  `Papers.arxiv_2011_09147.ouCtsJumpPDFInt`,
  `Papers.arxiv_2011_09147.ouCtsJumpLaw`,
  `Papers.arxiv_2011_09147.ouCtsInnovationMeasure`.
* `Papers.arxiv_2011_09147.ouCtsJumpPDFInt_eq_ouCtsJumpPDF`,
  `Papers.arxiv_2011_09147.ouCtsJumpPDF_eq_upperIncompleteGamma`,
  `Papers.arxiv_2011_09147.ouCtsJumpPDF_isBigO_rpow_neg`,
  `Papers.arxiv_2011_09147.ouCtsJumpLaw_eq_bind_gammaMeasure`,
  `Papers.arxiv_2011_09147.isProbabilityMeasure_ouCtsJumpLaw`.
* `Papers.arxiv_2011_09147.ouTransitionLevyDensity_ctsLevyDensity_eq`,
  `Papers.arxiv_2011_09147.prop_ou_ts`.

## Source correspondence

* `Cufaro_Sabino_CTSOUCTS.tex`: Section 5 (`\label{prop:ou:ts}`,
  `\label{eq:prop:outs_1}`, `\label{eq:outs:intensity}`, `\label{eq:outs:jumps}`,
  `\label{fJint}`, `\label{fJ}`, `\label{eq:prop:outs}`).

## Formalization notes

* In `prop:ou:ts` proof (`Cufaro_Sabino_CTSOUCTS.tex` line 1193), the Fubini inner lower limit is
  printed as $\int_1^w$ rather than $\int_1^v$; our `ouCtsJumpPDFInt_eq_ouCtsJumpPDF` avoids this
  via direct integration by parts. The $\alpha = 0$ case and Remark 2 limits are in
  `OUCTSGammaAndBilateral.lean`.
-/

@[expose] public section
noncomputable section

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2011_09147

section TransitionDecomposition

/-- Compound Poisson intensity $\Lambda_a$ of the finite-variation OU-CTS transition law
(`eq:outs:intensity`). -/
def ouCtsRemIntensity (T b c α β a : ℝ) : ℝ :=
  (c * β ^ α * Real.Gamma (1 - α) / (T * b * α ^ 2 * a ^ α)) *
    (1 - a ^ α + a ^ α * Real.log (a ^ α))

/-- Definitional unfolding of `ouCtsRemIntensity`. -/
theorem ouCtsRemIntensity_def (T b c α β a : ℝ) : ouCtsRemIntensity T b c α β a =
    (c * β ^ α * Real.Gamma (1 - α) / (T * b * α ^ 2 * a ^ α)) *
      (1 - a ^ α + a ^ α * Real.log (a ^ α)) := rfl

/-- Nonnegativity of `ouCtsRemIntensity`. -/
theorem ouCtsRemIntensity_nonneg {T b c α β a : ℝ} (hT : 0 < T) (hb : 0 < b) (hc : 0 ≤ c)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (ha0 : 0 < a) (ha1 : a < 1) :
    0 ≤ ouCtsRemIntensity T b c α β a := by
  have := Real.Gamma_pos_of_pos (by linarith : 0 < 1 - α)
  have := ouCtsMixRateDenom_pos ha0 ha1 hα0; rw [ouCtsRemIntensity_def]; positivity

/-- Jump PDF $f_J(x)$ of the OU-CTS compound Poisson component via the Gamma rate mixture
(`eq:outs:jumps`). -/
def ouCtsJumpPDF (α β a x : ℝ) : ℝ :=
  if 0 < x then
    (α * a ^ α / (1 - a ^ α + a ^ α * Real.log (a ^ α))) *
      ∫ v in (1 : ℝ)..(1 / a),
        ((x ^ (-α) * (β * v) ^ (1 - α) * Real.exp (-(β * v * x))) / Real.Gamma (1 - α)) *
          ((v ^ α - 1) / v)
  else 0

/-- Definitional unfolding of `ouCtsJumpPDF`. -/
theorem ouCtsJumpPDF_def (α β a x : ℝ) : ouCtsJumpPDF α β a x =
    if 0 < x then (α * a ^ α / (1 - a ^ α + a ^ α * Real.log (a ^ α))) *
      ∫ v in (1 : ℝ)..(1 / a),
        ((x ^ (-α) * (β * v) ^ (1 - α) * Real.exp (-(β * v * x))) / Real.Gamma (1 - α)) *
          ((v ^ α - 1) / v)
    else 0 := rfl

/-- Evaluation of `ouCtsJumpPDF` on $(0, \infty)$. -/
@[simp, grind =] theorem ouCtsJumpPDF_of_pos (α β a : ℝ) {x : ℝ} (hx : 0 < x) :
    ouCtsJumpPDF α β a x = (α * a ^ α / (1 - a ^ α + a ^ α * Real.log (a ^ α))) *
      ∫ v in (1 : ℝ)..(1 / a),
        ((x ^ (-α) * (β * v) ^ (1 - α) * Real.exp (-(β * v * x))) / Real.Gamma (1 - α)) *
          ((v ^ α - 1) / v) := ite_eq_left hx

/-- Vanishing of `ouCtsJumpPDF` on $(-\infty, 0]$. -/
@[simp, grind =] theorem ouCtsJumpPDF_of_nonpos (α β a : ℝ) {x : ℝ} (hx : x ≤ 0) :
    ouCtsJumpPDF α β a x = 0 := ite_eq_right (not_lt.mpr hx)

/-- Direct Lévy-difference integral representation `fJint` of the OU-CTS jump PDF (Section 5). -/
def ouCtsJumpPDFInt (α β a x : ℝ) : ℝ :=
  if 0 < x then
    (α ^ 2 * a ^ α / ((1 - a ^ α + a ^ α * Real.log (a ^ α)) * β ^ α * Real.Gamma (1 - α))) *
      ∫ w in (1 : ℝ)..(1 / a),
        (Real.exp (-(β * w * x)) - Real.exp (-(β * x / a))) / (x ^ (1 + α) * w ^ (1 + α))
  else 0

/-- Definitional unfolding of `ouCtsJumpPDFInt`. -/
theorem ouCtsJumpPDFInt_def (α β a x : ℝ) : ouCtsJumpPDFInt α β a x =
    if 0 < x then
      (α ^ 2 * a ^ α / ((1 - a ^ α + a ^ α * Real.log (a ^ α)) * β ^ α * Real.Gamma (1 - α))) *
        ∫ w in (1 : ℝ)..(1 / a),
          (Real.exp (-(β * w * x)) - Real.exp (-(β * x / a))) / (x ^ (1 + α) * w ^ (1 + α))
    else 0 := rfl

/-- Jump probability measure on $\mathbb{R}$ with density `ouCtsJumpPDF` (`prop:ou:ts`). -/
def ouCtsJumpLaw (α β a : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (ouCtsJumpPDF α β a x)

/-- Definitional unfolding of `ouCtsJumpLaw`. -/
theorem ouCtsJumpLaw_def (α β a : ℝ) :
    ouCtsJumpLaw α β a = volume.withDensity fun x ↦ ENNReal.ofReal (ouCtsJumpPDF α β a x) := rfl

/-- Pure-jump $a$-remainder innovation law $Z(t)$ of an OU-CTS process (`eq:sol:OU`). -/
def ouCtsInnovationMeasure (T b α β c t : ℝ) : Measure ℝ :=
  if h : α < 1 ∧ 0 < β ∧ 0 ≤ c ∧ 0 < T ∧ 0 < b ∧ 0 ≤ t then
    pureJumpLevyMeasure 0 (volume.withDensity fun x ↦
      ENNReal.ofReal (ouTransitionLevyDensity (ctsLevyDensity α β c) T b t x))
      (isSubordinatorLevyMeasure_iff_finiteVariation.mp
        (isSubordinatorLevyMeasure_ouTransitionLevyDensity (measurable_ctsLevyDensity α β c)
          (ctsLevyDensity_nonneg α β h.2.2.1) (fun _ ↦ ctsLevyDensity_of_nonpos α β c)
          (ctsLevyMeasure_def α β c ▸ isSubordinatorLevyMeasure_ctsLevyMeasure h.1 h.2.1 h.2.2.1)
          h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)).2
  else Measure.dirac 0

/-- Definitional unfolding of `ouCtsInnovationMeasure` on the valid parameter domain. -/
theorem ouCtsInnovationMeasure_eq_pureJumpLevyMeasure {T b α β c t : ℝ} (hα1 : α < 1)
    (hβ : 0 < β) (hc : 0 ≤ c) (hT : 0 < T) (hb : 0 < b) (ht : 0 ≤ t) :
    ouCtsInnovationMeasure T b α β c t = pureJumpLevyMeasure 0 (volume.withDensity fun x ↦
      ENNReal.ofReal (ouTransitionLevyDensity (ctsLevyDensity α β c) T b t x))
      (isSubordinatorLevyMeasure_iff_finiteVariation.mp
        (isSubordinatorLevyMeasure_ouTransitionLevyDensity (measurable_ctsLevyDensity α β c)
          (ctsLevyDensity_nonneg α β hc) (fun _ ↦ ctsLevyDensity_of_nonpos α β c)
          (ctsLevyMeasure_def α β c ▸ isSubordinatorLevyMeasure_ctsLevyMeasure hα1 hβ hc)
          hT hb ht)).2 := by
  rw [ouCtsInnovationMeasure, dite_eq_left ⟨hα1, hβ, hc, hT, hb, ht⟩]

/-- `ouCtsInnovationMeasure` is always a probability measure. -/
instance instIsProbabilityMeasureOuCtsInnovationMeasure (T b α β c t : ℝ) :
    IsProbabilityMeasure (ouCtsInnovationMeasure T b α β c t) := by
  by_cases h : α < 1 ∧ 0 < β ∧ 0 ≤ c ∧ 0 < T ∧ 0 < b ∧ 0 ≤ t
  · rw [ouCtsInnovationMeasure, dite_eq_left h]; infer_instance
  · rw [ouCtsInnovationMeasure, dite_eq_right h]; infer_instance

private lemma continuousOn_rpow_Icc {a p : ℝ} :
    ContinuousOn (fun w : ℝ ↦ w ^ p) (Icc 1 (1 / a)) :=
  ContinuousOn.rpow_const continuousOn_id fun _ hw ↦ Or.inl (zero_lt_one.trans_le hw.1).ne'

private lemma continuousOn_ouCtsMixRatePDF_Icc {a α : ℝ} :
    ContinuousOn (ouCtsMixRatePDF a α) (Icc 1 (1 / a)) :=
  (continuousOn_const.mul ((continuousOn_rpow_Icc.sub continuousOn_const).div
    continuousOn_id fun _ hv ↦ (zero_lt_one.trans_le hv.1).ne')).congr
      fun _ hv ↦ ouCtsMixRatePDF_of_mem hv

private lemma continuousOn_mixKernel_Icc {α β a x : ℝ} (hβ : 0 < β) (hx : 0 < x) :
    ContinuousOn (fun v : ℝ ↦ gammaPDFReal (1 - α) (β * v) x * ouCtsMixRatePDF a α v)
      (Icc 1 (1 / a)) :=
  (((ContinuousOn.rpow_const (continuousOn_const.mul continuousOn_id) fun _ (hv : _ ∈ Icc _ _) ↦
    Or.inl (mul_pos hβ (zero_lt_one.trans_le hv.1)).ne').div_const _ |>.mul
    continuousOn_const).mul (by fun_prop) |>.congr (f := fun v : ℝ ↦
      (β * v) ^ (1 - α) / Real.Gamma (1 - α) * x ^ (1 - α - 1) * Real.exp (-(β * v * x)))
    fun _ _ ↦ gammaPDFReal_of_nonneg hx.le).mul continuousOn_ouCtsMixRatePDF_Icc

/-- Integration-by-parts identity equating `fJint` (`ouCtsJumpPDFInt`) with the Gamma
rate-mixture density `eq:outs:jumps` (`ouCtsJumpPDF`). -/
theorem ouCtsJumpPDFInt_eq_ouCtsJumpPDF {α β a : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (ha0 : 0 < a) (ha1 : a < 1) (x : ℝ) : ouCtsJumpPDFInt α β a x = ouCtsJumpPDF α β a x := by
  by_cases hx : 0 < x
  · rw [ouCtsJumpPDFInt_def, ite_eq_left hx, ouCtsJumpPDF_of_pos _ _ _ hx]
    have hle : (1 : ℝ) ≤ 1 / a := (one_lt_one_div ha0 ha1).le
    let F : ℝ → ℝ := fun w ↦
      ((1 - w ^ (-α)) / α) * (Real.exp (-(β * w * x)) - Real.exp (-(β * x / a)))
    let g₁ : ℝ → ℝ := fun w ↦ w ^ (-(1 + α)) * (Real.exp (-(β * w * x)) - Real.exp (-(β * x / a)))
    let g₂ : ℝ → ℝ := fun w ↦ ((1 - w ^ (-α)) / α) * (β * x * Real.exp (-(β * w * x)))
    have hderiv : ∀ w ∈ uIcc (1 : ℝ) (1 / a), HasDerivAt F (g₁ w - g₂ w) w := fun w hw ↦ by
      rw [uIcc_of_le hle] at hw; have hw0 : 0 < w := zero_lt_one.trans_le hw.1
      have hd1 : HasDerivAt (fun u : ℝ ↦ (1 - u ^ (-α)) / α) (w ^ (-(1 + α))) w := by
        convert ((Real.hasDerivAt_rpow_const (p := -α) (Or.inl hw0.ne')).const_sub 1).div_const α
          using 1
        rw [show -α - 1 = -(1 + α) by ring]; field_simp [hα0.ne']
      have hd2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-(β * u * x)) - Real.exp (-(β * x / a)))
          (-(β * x * Real.exp (-(β * w * x)))) w := by
        have he : HasDerivAt (fun u : ℝ ↦ -(β * u * x)) (-(β * x)) w :=
          ((((hasDerivAt_id' w).const_mul β).mul_const x).fun_neg).congr_deriv (by ring)
        simpa [mul_comm, mul_left_comm, mul_assoc] using he.exp.sub_const (Real.exp (-(β * x / a)))
      convert hd1.mul hd2 using 1; dsimp [F, g₁, g₂]; ring
    have hg₁ : IntervalIntegrable g₁ volume 1 (1 / a) :=
      (continuousOn_rpow_Icc.mul (by fun_prop)).intervalIntegrable_of_Icc hle
    have hg₂ : IntervalIntegrable g₂ volume 1 (1 / a) :=
      (((continuousOn_const.sub continuousOn_rpow_Icc).div_const α).mul
        (by fun_prop)).intervalIntegrable_of_Icc hle
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg₁.sub hg₂)
    rw [show F 1 = 0 by simp [F], show F (1 / a) = 0 by
      dsimp [F]; rw [show -(β * (1 / a) * x) = -(β * x / a) by ring, sub_self, mul_zero],
      sub_zero, intervalIntegral.integral_sub hg₁ hg₂, sub_eq_zero] at hftc
    have hlhs : ∫ w in (1 : ℝ)..(1 / a),
        (Real.exp (-(β * w * x)) - Real.exp (-(β * x / a))) / (x ^ (1 + α) * w ^ (1 + α)) =
        x ^ (-(1 + α)) * ∫ w in (1 : ℝ)..(1 / a), g₁ w := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun w hw ↦ ?_; rw [uIcc_of_le hle] at hw
      dsimp [g₁]; rw [Real.rpow_neg hx.le, Real.rpow_neg (zero_lt_one.trans_le hw.1).le]; ring
    rw [hlhs, hftc, ← mul_assoc, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    have hΓ : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hden := (ouCtsMixRateDenom_pos ha0 ha1 hα0).ne'
    have hβ0 : β ^ α ≠ 0 := (Real.rpow_pos_of_pos hβ α).ne'
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le hle] at hv; have hv0 : 0 < v := zero_lt_one.trans_le hv.1; dsimp [g₂]
    have hx_p : x ^ (-(1 + α)) * x = x ^ (-α) := by
      rw [← Real.rpow_add_one hx.ne']; congr 1; ring
    have hv_p : 1 - v ^ (-α) = v ^ (-α) * (v ^ α - 1) := by
      rw [mul_sub, ← Real.rpow_add hv0, neg_add_cancel, Real.rpow_zero, mul_one]
    have hβv : (β * v) ^ (1 - α) = β * (1 / β ^ α) * v * v ^ (-α) := by
      rw [Real.mul_rpow hβ.le hv0.le, show (1 - α : ℝ) = 1 + (-α) by ring, Real.rpow_add hβ,
        Real.rpow_add hv0, Real.rpow_one, Real.rpow_one, Real.rpow_neg hβ.le, one_div]; ring
    rw [hv_p, hβv, ← hx_p]; field_simp [hα0.ne', hv0.ne', hβ0, hΓ, hden]
  · rw [ouCtsJumpPDFInt_def, ite_eq_right hx, ouCtsJumpPDF_of_nonpos _ _ _ (not_lt.mp hx)]

/-- Closed-form upper incomplete Gamma expression for `ouCtsJumpPDF` (Section 5,
Gradshteyn–Ryzhik 3.381.3). -/
theorem ouCtsJumpPDF_eq_upperIncompleteGamma {α β a x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (ha0 : 0 < a) (ha1 : a < 1) (hx : 0 < x) :
    ouCtsJumpPDF α β a x =
      (α ^ 2 * a ^ α / ((1 - a ^ α + a ^ α * Real.log (a ^ α)) * Real.Gamma (1 - α))) *
        ((Real.upperIncompleteGamma (-α) (β * x) -
            Real.upperIncompleteGamma (-α) (β * x / a)) / x -
          ((1 - a ^ α) / (α * β ^ α)) * (Real.exp (-(β * x / a)) / x ^ (1 + α))) := by
  rw [← ouCtsJumpPDFInt_eq_ouCtsJumpPDF hα0 hα1 hβ ha0 ha1 x, ouCtsJumpPDFInt_def, ite_eq_left hx]
  have hle : (1 : ℝ) ≤ 1 / a := (one_lt_one_div ha0 ha1).le; have hβx : 0 < β * x := mul_pos hβ hx
  let G : ℝ → ℝ := fun w ↦ -((β * x) ^ α * Real.upperIncompleteGamma (-α) (β * x * w)) +
    (w ^ (-α) / α) * Real.exp (-(β * x / a))
  let h : ℝ → ℝ := fun w ↦ (Real.exp (-(β * w * x)) - Real.exp (-(β * x / a))) / w ^ (1 + α)
  have hderiv : ∀ w ∈ uIcc (1 : ℝ) (1 / a), HasDerivAt G (h w) w := fun w hw ↦ by
    rw [uIcc_of_le hle] at hw; have hw0 : 0 < w := zero_lt_one.trans_le hw.1
    have hd1 : HasDerivAt (fun u : ℝ ↦ -((β * x) ^ α * Real.upperIncompleteGamma (-α) (β * x * u)))
        (Real.exp (-(β * w * x)) / w ^ (1 + α)) w := by
      have hlin : HasDerivAt (fun u : ℝ ↦ β * x * u) (β * x) w := by
        simpa using (hasDerivAt_id' w).const_mul (β * x)
      have hpow : (β * x) ^ α * ((β * x * w) ^ (-α - 1) * (β * x)) = 1 / w ^ (1 + α) := by
        rw [Real.mul_rpow hβx.le hw0.le,
          show (β * x) ^ α * ((β * x) ^ (-α - 1) * w ^ (-α - 1) * (β * x)) =
            ((β * x) ^ α * ((β * x) ^ (-α - 1) * (β * x))) * w ^ (-α - 1) by ring,
          ← Real.rpow_add_one hβx.ne', ← Real.rpow_add hβx, show α + (-α - 1 + 1) = 0 by ring,
          Real.rpow_zero, one_mul, show -α - 1 = -(1 + α) by ring, Real.rpow_neg hw0.le, one_div]
      refine (((Real.hasDerivAt_upperIncompleteGamma (-α) (mul_pos hβx hw0)).comp w
        hlin).const_mul ((β * x) ^ α)).fun_neg.congr_deriv ?_
      rw [show -(β * x * w) = -(β * w * x) by ring]
      linear_combination Real.exp (-(β * w * x)) * hpow
    have hd2 : HasDerivAt (fun u : ℝ ↦ (u ^ (-α) / α) * Real.exp (-(β * x / a)))
        (-(Real.exp (-(β * x / a)) / w ^ (1 + α))) w := by
      convert ((Real.hasDerivAt_rpow_const (p := -α) (Or.inl hw0.ne')).div_const α).mul_const
        (Real.exp (-(β * x / a))) using 1
      rw [show -α - 1 = -(1 + α) by ring, Real.rpow_neg hw0.le]; field_simp [hα0.ne']
    convert hd1.add hd2 using 1; dsimp [h]; ring
  have hh_ii : IntervalIntegrable h volume 1 (1 / a) :=
    ((ContinuousOn.sub (by fun_prop) continuousOn_const).div continuousOn_rpow_Icc fun _ hw ↦
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le hw.1) _).ne').intervalIntegrable_of_Icc hle
  have hpull : ∫ w in (1 : ℝ)..(1 / a),
      (Real.exp (-(β * w * x)) - Real.exp (-(β * x / a))) / (x ^ (1 + α) * w ^ (1 + α)) =
      (1 / x ^ (1 + α)) * ∫ w in (1 : ℝ)..(1 / a), h w := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp [h]; ring
  rw [hpull, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hh_ii]; dsimp [G]
  rw [mul_one, show β * x * (1 / a) = β * x / a by ring, Real.one_rpow, one_div a,
    Real.inv_rpow ha0.le, Real.rpow_neg ha0.le, inv_inv, Real.mul_rpow hβ.le hx.le,
    show x ^ (1 + α) = x * x ^ α by rw [add_comm 1 α, Real.rpow_add_one hx.ne']; ring]
  field_simp [(Real.rpow_pos_of_pos hβ α).ne', (Real.rpow_pos_of_pos hx α).ne', hx.ne', hα0.ne']
  ring

/-- Nonnegativity of `ouCtsJumpPDF`. -/
theorem ouCtsJumpPDF_nonneg {α β a : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (ha0 : 0 < a) (ha1 : a < 1) (x : ℝ) : 0 ≤ ouCtsJumpPDF α β a x := by
  by_cases hx : 0 < x
  · rw [ouCtsJumpPDF_of_pos _ _ _ hx]
    have := ouCtsMixRateDenom_pos ha0 ha1 hα0
    have := Real.Gamma_pos_of_pos (by linarith : 0 < 1 - α)
    refine mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (one_lt_one_div ha0 ha1).le fun v hv ↦ ?_)
    have := zero_lt_one.trans_le hv.1; have := sub_nonneg.mpr (Real.one_le_rpow hv.1 hα0.le)
    positivity
  · rw [ouCtsJumpPDF_of_nonpos _ _ _ (not_lt.mp hx)]

/-- Pointwise Gamma-mixture integrand form of `ouCtsJumpPDF` on $(0, \infty)$. -/
theorem ouCtsJumpPDF_eq_integral_gammaPDFReal {α β a x : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hx : 0 < x) : ouCtsJumpPDF α β a x =
      ∫ v in (1 : ℝ)..(1 / a), gammaPDFReal (1 - α) (β * v) x * ouCtsMixRatePDF a α v := by
  have hle : (1 : ℝ) ≤ 1 / a := (one_lt_one_div ha0 ha1).le
  rw [ouCtsJumpPDF_of_pos _ _ _ hx, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun v hv ↦ ?_; rw [uIcc_of_le hle] at hv
  rw [gammaPDFReal_of_nonneg hx.le, ouCtsMixRatePDF_of_mem hv, show (1 - α : ℝ) - 1 = -α by ring]
  ring

/-- Small-$x$ asymptotic bound (`Figure 1`, Section 5): $f_J(x) = O(x^{-\alpha})$ as
$x \to 0^+$. -/
theorem ouCtsJumpPDF_isBigO_rpow_neg {α β a : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (ha0 : 0 < a) (ha1 : a < 1) : ouCtsJumpPDF α β a =O[𝓝[>] 0] fun x ↦ x ^ (-α) := by
  let C : ℝ := (β / a) ^ (1 - α) / Real.Gamma (1 - α)
  refine IsBigO.of_bound C ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [Real.norm_of_nonneg (ouCtsJumpPDF_nonneg hα0 hα1 hβ ha0 ha1 x),
    Real.norm_of_nonneg (Real.rpow_nonneg hx.le _),
    ouCtsJumpPDF_eq_integral_gammaPDFReal ha0 ha1 hx]
  have hle : (1 : ℝ) ≤ 1 / a := (one_lt_one_div ha0 ha1).le
  have hΓ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hbd : ∫ v in (1 : ℝ)..(1 / a), gammaPDFReal (1 - α) (β * v) x * ouCtsMixRatePDF a α v ≤
      ∫ v in (1 : ℝ)..(1 / a), (C * x ^ (-α)) * ouCtsMixRatePDF a α v := by
    refine intervalIntegral.integral_mono_on hle
      ((continuousOn_mixKernel_Icc hβ hx).intervalIntegrable_of_Icc hle)
      ((continuousOn_ouCtsMixRatePDF_Icc.intervalIntegrable_of_Icc hle).const_mul _) fun v hv ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (ouCtsMixRatePDF_nonneg ha0 ha1 hα0 v)
    rw [gammaPDFReal_of_nonneg hx.le, show (1 - α : ℝ) - 1 = -α by ring]
    have hv0 : 0 < v := zero_lt_one.trans_le hv.1
    have hrate : (β * v) ^ (1 - α) ≤ (β / a) ^ (1 - α) :=
      Real.rpow_le_rpow (mul_nonneg hβ.le hv0.le)
        (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hv.2 hβ.le) (by linarith)
    have hexp : Real.exp (-(β * v * x)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    calc (β * v) ^ (1 - α) / Real.Gamma (1 - α) * x ^ (-α) * Real.exp (-(β * v * x))
        ≤ (β / a) ^ (1 - α) / Real.Gamma (1 - α) * x ^ (-α) * 1 := by gcongr
      _ = C * x ^ (-α) := by dsimp [C]; ring
  have hnorm : ∫ v in (1 : ℝ)..(1 / a), ouCtsMixRatePDF a α v = 1 := by
    rw [intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hv ↦ ouCtsMixRatePDF_of_notMem hv,
      integral_ouCtsMixRatePDF_eq_one ha0 ha1 hα0]
  exact hbd.trans_eq (by rw [intervalIntegral.integral_const_mul, hnorm, mul_one])

private lemma measurable_ouCtsJumpPDF_valid {α β a : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (ha0 : 0 < a) (ha1 : a < 1) : Measurable (ouCtsJumpPDF α β a) := by
  have hcont : ContinuousOn (ouCtsJumpPDF α β a) (Ioi 0) := by
    refine ContinuousOn.congr ?_ fun _ hx ↦
      ouCtsJumpPDF_eq_upperIncompleteGamma hα0 hα1 hβ ha0 ha1 hx
    have hu1 : ContinuousOn (fun x : ℝ ↦ Real.upperIncompleteGamma (-α) (β * x)) (Ioi 0) :=
      (Real.continuousOn_upperIncompleteGamma_Ioi (-α)).comp
        (continuousOn_const.mul continuousOn_id) fun _ (hx : 0 < _) ↦ mul_pos hβ hx
    have hu2 : ContinuousOn (fun x : ℝ ↦ Real.upperIncompleteGamma (-α) (β * x / a)) (Ioi 0) :=
      (Real.continuousOn_upperIncompleteGamma_Ioi (-α)).comp
        ((continuousOn_const.mul continuousOn_id).div_const a)
        fun _ (hx : 0 < _) ↦ div_pos (mul_pos hβ hx) ha0
    exact continuousOn_const.mul (((hu1.sub hu2).div continuousOn_id fun _ hx ↦ ne_of_gt hx).sub
      (continuousOn_const.mul ((ContinuousOn.div (by fun_prop)
        (ContinuousOn.rpow_const continuousOn_id fun _ hx ↦ Or.inl (ne_of_gt hx))
        fun _ hx ↦ (Real.rpow_pos_of_pos hx _).ne'))))
  refine measurable_of_Iio fun c ↦ ?_
  have hpre : ouCtsJumpPDF α β a ⁻¹' Iio c =
      (Ioi 0 ∩ {x : ℝ | x ∈ Ioi 0 ∧ ouCtsJumpPDF α β a x < c}) ∪
        (Iic 0 ∩ {x : ℝ | (0 : ℝ) < c}) := by
    ext x; simp only [mem_preimage, mem_Iio, mem_union, mem_inter_iff, mem_Ioi, mem_Iic,
      mem_ofPred_eq]
    by_cases hx : 0 < x <;> simp [hx, not_lt.mp, ouCtsJumpPDF_of_nonpos]
  rw [hpre]
  exact (measurableSet_Ioi.inter (hcont.isOpen_inter_preimage isOpen_Ioi isOpen_Iio).measurableSet
    ).union (measurableSet_Iic.inter (MeasurableSet.const _))

/-- Gamma rate-mixture representation (`rem:ou:cts:mixture` & `alg:ou`): `ouCtsJumpLaw α β a`
coincides with the mixture of `gammaMeasure (1 - α) (β * v)` over `v ~ ouCtsMixRateMeasure a α`. -/
theorem ouCtsJumpLaw_eq_bind_gammaMeasure {α β a : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (ha0 : 0 < a) (ha1 : a < 1) :
    ouCtsJumpLaw α β a = (ouCtsMixRateMeasure a α).bind fun v ↦ gammaMeasure (1 - α) (β * v) := by
  have := isProbabilityMeasure_ouCtsMixRateMeasure ha0 ha1 hα0
  have hle : (1 : ℝ) ≤ 1 / a := (one_lt_one_div ha0 ha1).le
  let f : ℝ → ℝ → ℝ≥0∞ := fun v x ↦ gammaPDF (1 - α) (β * v) x
  have hf_meas : Measurable f.uncurry :=
    measurable_uncurry_gammaPDF.comp
      ((measurable_const.prodMk (measurable_const.mul measurable_fst)).prodMk measurable_snd)
  have hbind := Measure.bind_withDensity (ouCtsMixRateMeasure a α) volume hf_meas
  have hK : (fun v ↦ volume.withDensity (f v)) = fun v ↦ gammaMeasure (1 - α) (β * v) := by
    ext v s _; rw [gammaMeasure_eq_withDensity_ofReal]; rfl
  rw [hK] at hbind; rw [hbind, ouCtsJumpLaw_def]
  refine withDensity_congr_ae ?_
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx_ne
  rcases lt_or_gt_of_ne hx_ne with hx_neg | hx_pos
  · rw [ouCtsJumpPDF_of_nonpos _ _ _ hx_neg.le, ENNReal.ofReal_zero]
    simp [f, gammaPDF_of_neg hx_neg]
  · have hfx : Measurable fun v ↦ f v x := hf_meas.comp (measurable_id.prodMk measurable_const)
    rw [ouCtsMixRateMeasure_def, lintegral_withDensity_eq_lintegral_mul _
      (measurable_ouCtsMixRatePDF a α).ennreal_ofReal hfx]
    let G : ℝ → ℝ := (Icc 1 (1 / a)).indicator fun v ↦
      gammaPDFReal (1 - α) (β * v) x * ouCtsMixRatePDF a α v
    have hG_int : Integrable G :=
      (continuousOn_mixKernel_Icc hβ hx_pos).integrableOn_Icc.integrable_indicator measurableSet_Icc
    have hG_nn : ∀ v, 0 ≤ G v := fun v ↦ by
      dsimp [G]; by_cases hv : v ∈ Icc 1 (1 / a)
      · rw [indicator_of_mem hv]
        exact mul_nonneg (gammaPDFReal_nonneg (by linarith)
          (mul_pos hβ (zero_lt_one.trans_le hv.1)) x) (ouCtsMixRatePDF_nonneg ha0 ha1 hα0 v)
      · rw [indicator_of_notMem hv]
    have hcongr : ∀ v, ENNReal.ofReal (ouCtsMixRatePDF a α v) * f v x = ENNReal.ofReal (G v) := by
      intro v; dsimp [f, G]; by_cases hv : v ∈ Icc 1 (1 / a)
      · rw [indicator_of_mem hv, gammaPDF,
          ← ENNReal.ofReal_mul (ouCtsMixRatePDF_nonneg ha0 ha1 hα0 v), mul_comm]
      · rw [ouCtsMixRatePDF_of_notMem hv, ENNReal.ofReal_zero, zero_mul,
          indicator_of_notMem hv, ENNReal.ofReal_zero]
    simp_rw [Pi.mul_apply, hcongr]
    rw [← ofReal_integral_eq_lintegral_ofReal hG_int (ae_of_all _ hG_nn),
      integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hle, ouCtsJumpPDF_eq_integral_gammaPDFReal ha0 ha1 hx_pos]

/-- `ouCtsJumpLaw α β a` is a probability measure. -/
theorem isProbabilityMeasure_ouCtsJumpLaw {α β a : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (ha0 : 0 < a) (ha1 : a < 1) : IsProbabilityMeasure (ouCtsJumpLaw α β a) := by
  have := isProbabilityMeasure_ouCtsMixRateMeasure ha0 ha1 hα0
  let f : ℝ → ℝ → ℝ≥0∞ := fun v x ↦ gammaPDF (1 - α) (β * v) x
  have hf_meas : Measurable f.uncurry :=
    measurable_uncurry_gammaPDF.comp
      ((measurable_const.prodMk (measurable_const.mul measurable_fst)).prodMk measurable_snd)
  have hbind := Measure.bind_withDensity (ouCtsMixRateMeasure a α) volume hf_meas
  have hK : (fun v ↦ volume.withDensity (f v)) = fun v ↦ gammaMeasure (1 - α) (β * v) := by
    ext v s _; rw [gammaMeasure_eq_withDensity_ofReal]; rfl
  rw [ouCtsJumpLaw_eq_bind_gammaMeasure hα0 hα1 hβ ha0 ha1, ← hK, hbind]
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← lintegral_lintegral_swap hf_meas.aemeasurable]
  have hae1 : ∀ᵐ v ∂ouCtsMixRateMeasure a α, (∫⁻ x, f v x) = 1 := by
    rw [ae_iff]
    refine measure_mono_null (t := (Icc 1 (1 / a))ᶜ) (fun v hv hv_mem ↦ hv ?_) ?_
    · have := isProbabilityMeasure_gammaMeasure (a := 1 - α) (r := β * v) (by linarith)
        (mul_pos hβ (zero_lt_one.trans_le hv_mem.1))
      have hm1 : gammaMeasure (1 - α) (β * v) univ = 1 := measure_univ
      rwa [← congrFun hK v, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hm1
    · rw [ouCtsMixRateMeasure_def, withDensity_apply _ measurableSet_Icc.compl,
        setLIntegral_congr_fun measurableSet_Icc.compl fun _ hv ↦ by
          rw [ouCtsMixRatePDF_of_notMem hv, ENNReal.ofReal_zero], lintegral_zero]
  rw [lintegral_congr_ae hae1, lintegral_const, one_mul, measure_univ]

/-- Pointwise Lévy density decomposition of the OU-CTS transition law (`prop:ou:ts`). -/
theorem ouTransitionLevyDensity_ctsLevyDensity_eq {T b c α β t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hT : 0 < T) (hb : 0 < b) (ht : 0 < t) (x : ℝ) :
    let a := Real.exp (-b * t)
    ouTransitionLevyDensity (ctsLevyDensity α β c) T b t x =
      ctsLevyDensity α (β / a) (c * (1 - a ^ α) / (T * α * b)) x +
        ouCtsRemIntensity T b c α β a * ouCtsJumpPDF α β a x := by
  intro a
  have ha0 : 0 < a := Real.exp_pos _; have ha1 : a < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hle : (1 : ℝ) ≤ 1 / a := (one_lt_one_div ha0 ha1).le
  by_cases hx : 0 < x
  · have hxa : x ≤ x / a := (le_div_iff₀ ha0).mpr (by nlinarith)
    rw [ouTransitionLevyDensity_of_pos _ _ _ _ hx, abs_of_pos hx, ctsLevyDensity_of_pos _ _ _ hx,
      ← ouCtsJumpPDFInt_eq_ouCtsJumpPDF hα0 hα1 hβ ha0 ha1 x, ouCtsJumpPDFInt_def, ite_eq_left hx,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hxa]
    have hcomp := intervalIntegral.integral_comp_mul_right (ctsLevyDensity α β c) hx.ne'
      (a := (1 : ℝ)) (b := 1 / a)
    simp only [one_mul, div_mul_eq_mul_div, smul_eq_mul] at hcomp
    have hint_sub : ∫ y in x..(x / a), ctsLevyDensity α β c y =
        x * ∫ w in (1 : ℝ)..(1 / a),
          c * Real.exp (-(β * w * x)) / (x ^ (1 + α) * w ^ (1 + α)) := by
      have h1 := congrArg (x * ·) hcomp; rw [← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul] at h1
      rw [← h1]; congr 1
      refine intervalIntegral.integral_congr fun w hw ↦ ?_; rw [uIcc_of_le hle] at hw
      have hw0 : 0 < w := zero_lt_one.trans_le hw.1
      rw [ctsLevyDensity_of_pos _ _ _ (mul_pos hw0 hx), Real.mul_rpow hw0.le hx.le,
        show β * (w * x) = β * w * x by ring, mul_comm (w ^ (1 + α))]
    rw [hint_sub]
    have hii_base : IntervalIntegrable (fun w : ℝ ↦ (1 : ℝ) / w ^ (1 + α)) volume 1 (1 / a) :=
      (continuousOn_const.div continuousOn_rpow_Icc fun _ hw ↦
        (Real.rpow_pos_of_pos (zero_lt_one.trans_le hw.1) _).ne').intervalIntegrable_of_Icc hle
    have hw_int : ∫ w in (1 : ℝ)..(1 / a), (1 : ℝ) / w ^ (1 + α) = (1 - a ^ α) / α := by
      have hd : ∀ w ∈ uIcc (1 : ℝ) (1 / a),
          HasDerivAt (fun u : ℝ ↦ -(u ^ (-α) / α)) (1 / w ^ (1 + α)) w := fun w hw ↦ by
        rw [uIcc_of_le hle] at hw; have hw0 : 0 < w := zero_lt_one.trans_le hw.1
        convert ((Real.hasDerivAt_rpow_const (p := -α) (Or.inl hw0.ne')).div_const α).fun_neg
          using 1
        rw [show -α - 1 = -(1 + α) by ring, Real.rpow_neg hw0.le]; field_simp [hα0.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hii_base, Real.one_rpow, one_div a,
        Real.inv_rpow ha0.le, Real.rpow_neg ha0.le, inv_inv]; ring
    have hii2 : IntervalIntegrable
        (fun w : ℝ ↦ c * ((Real.exp (-(β * w * x)) - Real.exp (-(β * x / a))) /
          (x ^ (1 + α) * w ^ (1 + α)))) volume 1 (1 / a) :=
      (((ContinuousOn.sub (by fun_prop) continuousOn_const).div
        (continuousOn_const.mul continuousOn_rpow_Icc) fun _ hw ↦
          mul_ne_zero (Real.rpow_pos_of_pos hx _).ne'
            (Real.rpow_pos_of_pos (zero_lt_one.trans_le hw.1) _).ne').intervalIntegrable_of_Icc
        hle).const_mul c
    have hsplit : ∫ w in (1 : ℝ)..(1 / a),
        c * Real.exp (-(β * w * x)) / (x ^ (1 + α) * w ^ (1 + α)) =
        (c * Real.exp (-(β * x / a)) / x ^ (1 + α)) * ((1 - a ^ α) / α) +
          c * ∫ w in (1 : ℝ)..(1 / a),
            (Real.exp (-(β * w * x)) - Real.exp (-(β * x / a))) / (x ^ (1 + α) * w ^ (1 + α)) := by
      rw [← hw_int, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hii_base.const_mul _) hii2]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    have hΓ : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    rw [hsplit, ouCtsRemIntensity_def, show -(β / a * x) = -(β * x / a) by ring]
    field_simp [hT.ne', hb.ne', hx.ne', hα0.ne', hΓ, (ouCtsMixRateDenom_pos ha0 ha1 hα0).ne',
      (Real.rpow_pos_of_pos hβ α).ne', (Real.rpow_pos_of_pos ha0 α).ne',
      (Real.rpow_pos_of_pos hx _).ne']
  · rcases (not_lt.mp hx).eq_or_lt with rfl | hxn
    · simp
    · rw [ouTransitionLevyDensity_of_neg _ _ _ _ hxn,
        setIntegral_eq_zero_of_forall_eq_zero fun _ (hy : _ ∈ Icc _ _) ↦
          ctsLevyDensity_of_nonpos _ _ _ (hy.2.trans hxn.le), zero_div,
        ctsLevyDensity_of_nonpos _ _ _ hxn.le, ouCtsJumpPDF_of_nonpos _ _ _ hxn.le,
        mul_zero, add_zero]

/-- **Proposition `prop:ou:ts`** (`eq:prop:outs_1`, `eq:prop:outs`, Section 5): the OU-CTS
transition law decomposes as $\delta_{a x_0} \ast
\mathcal{CTS}(\alpha, \beta/a, c(1-a^\alpha)/(T\alpha b)) \ast \mathrm{CP}(\Lambda_a, f_J)$
($a = e^{-b t}$). -/
theorem prop_ou_ts {T b c α β t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hc : 0 ≤ c)
    (hT : 0 < T) (hb : 0 < b) (ht : 0 < t) (x₀ : ℝ) :
    let a := Real.exp (-b * t)
    ouTransitionMeasure (ouCtsInnovationMeasure T b α β c t) b t x₀ =
      Measure.dirac (a * x₀) ∗ ctsLaw α (β / a) (c * (1 - a ^ α) / (T * α * b)) ∗
        compoundPoissonMeasure (Real.toNNReal (ouCtsRemIntensity T b c α β a))
          (ouCtsJumpLaw α β a) := by
  intro a
  have ha0 : 0 < a := Real.exp_pos _; have ha1 : a < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hc1 : 0 ≤ c * (1 - a ^ α) / (T * α * b) :=
    div_nonneg (mul_nonneg hc (sub_nonneg.mpr (Real.rpow_le_one ha0.le ha1.le hα0.le)))
      (by positivity)
  have hΛ := ouCtsRemIntensity_nonneg hT hb hc hα0 hα1 hβ ha0 ha1
  have hprobJ := isProbabilityMeasure_ouCtsJumpLaw hα0 hα1 hβ ha0 ha1
  have hzeroJ : ouCtsJumpLaw α β a {0} = 0 := by
    rw [ouCtsJumpLaw_def, withDensity_apply _ (measurableSet_singleton 0)]; simp
  have hfv₁ := isFiniteVariationLevyMeasure_ctsLevyMeasure hα1 (div_pos hβ ha0) hc1
  have hfv₂ := isFiniteVariationLevyMeasure_smul (lam := ouCtsRemIntensity T b c α β a) hzeroJ
  have hmeasJ := measurable_ouCtsJumpPDF_valid hα0 hα1 hβ ha0 ha1
  have hsplit : (volume.withDensity fun x ↦
      ENNReal.ofReal (ouTransitionLevyDensity (ctsLevyDensity α β c) T b t x)) =
      ctsLevyMeasure α (β / a) (c * (1 - a ^ α) / (T * α * b)) +
        ENNReal.ofReal (ouCtsRemIntensity T b c α β a) • ouCtsJumpLaw α β a := by
    have hsmul : ENNReal.ofReal (ouCtsRemIntensity T b c α β a) • ouCtsJumpLaw α β a =
        volume.withDensity fun x ↦
          ENNReal.ofReal (ouCtsRemIntensity T b c α β a * ouCtsJumpPDF α β a x) := by
      ext s hs
      rw [smul_apply, smul_eq_mul, ouCtsJumpLaw_def, withDensity_apply _ hs, withDensity_apply _ hs,
        ← lintegral_const_mul _ hmeasJ.ennreal_ofReal]
      exact setLIntegral_congr_fun hs fun _ _ ↦ (ENNReal.ofReal_mul hΛ).symm
    rw [hsmul, ctsLevyMeasure_def,
      ← withDensity_add_left (measurable_ctsLevyDensity _ _ _).ennreal_ofReal]
    refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only [Pi.add_apply]
    rw [← ENNReal.ofReal_add (ctsLevyDensity_nonneg _ _ hc1 x)
      (mul_nonneg hΛ (ouCtsJumpPDF_nonneg hα0 hα1 hβ ha0 ha1 x)),
      ouTransitionLevyDensity_ctsLevyDensity_eq hα0 hα1 hβ hT hb ht x]
  have hZ_eq : ouCtsInnovationMeasure T b α β c t =
      ctsLaw α (β / a) (c * (1 - a ^ α) / (T * α * b)) ∗
        compoundPoissonMeasure (Real.toNNReal (ouCtsRemIntensity T b c α β a))
          (ouCtsJumpLaw α β a) := by
    rw [ouCtsInnovationMeasure_eq_pureJumpLevyMeasure hα1 hβ hc hT hb ht.le,
      ctsLaw_eq_pureJumpLevyMeasure hα1 (div_pos hβ ha0) hc1,
      ← pureJumpLevyMeasure_smul_eq_compoundPoisson hΛ _ hzeroJ,
      ← pureJumpLevyMeasure_add hfv₁ hfv₂]
    simp only [pureJumpLevyMeasure_def, add_zero, hsplit]
  rw [ouTransitionMeasure_def, hZ_eq, show x₀ * Real.exp (-b * t) = a * x₀ from mul_comm x₀ a]

end TransitionDecomposition

end Papers.arxiv_2011_09147

end
