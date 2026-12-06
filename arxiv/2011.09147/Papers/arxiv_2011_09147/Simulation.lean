module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nicola Cufaro Petroni and Piergiacomo Sabino, "Tempered stable distributions and finite variation
Ornstein-Uhlenbeck processes", arXiv:2011.09147v1, https://arxiv.org/abs/2011.09147. Original paper
copyright (c) 2020 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Probability.MonteCarlo.RejectionSampling

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Exact Rejection Sampling for OU-CTS Rate-Mixture Jump Laws (`arXiv:2011.09147v1`, Section 6.2)

Formalization of Section 6.2 and Remark `rem:ou:cts:mixture` of Nicola Cufaro Petroni and
Piergiacomo Sabino, *Tempered stable distributions and finite variation Ornstein-Uhlenbeck
processes* (`arXiv:2011.09147v1`): rate-mixture density `ouCtsMixRatePDF` on $[1, 1/a]$,
log-transformed density `ouCtsMixExpPDF` on $[0, 1]$, single linear envelope `ouCtsLinearEnv` with
boundary asymptotics, repaired piecewise-linear secant envelope `ouCtsSecantEnv` with exact von
Neumann rejection sampling, and counterexamples to printed discrepancies.

## Main declarations

* `Papers.arxiv_2011_09147.ouCtsMixRatePDF`, `Papers.arxiv_2011_09147.ouCtsMixRateMeasure`,
  `Papers.arxiv_2011_09147.ouCtsMixRateDenom_pos`,
  `Papers.arxiv_2011_09147.integral_ouCtsMixRatePDF_eq_one`,
  `Papers.arxiv_2011_09147.isProbabilityMeasure_ouCtsMixRateMeasure`.
* `Papers.arxiv_2011_09147.ouCtsMixExpPDF`, `Papers.arxiv_2011_09147.ouCtsMixExpMeasure`,
  `Papers.arxiv_2011_09147.ouCtsMixExp_rpow_eq_exp_form`,
  `Papers.arxiv_2011_09147.integral_ouCtsMixExpPDF_eq_one`,
  `Papers.arxiv_2011_09147.isProbabilityMeasure_ouCtsMixExpMeasure`,
  `Papers.arxiv_2011_09147.map_ouCtsMixExpMeasure_eq_ouCtsMixRateMeasure`,
  `Papers.arxiv_2011_09147.map_ouCtsMixRateMeasure_eq_ouCtsMixExpMeasure`,
  `Papers.arxiv_2011_09147.strictMonoOn_ouCtsMixExpPDF`,
  `Papers.arxiv_2011_09147.convexOn_ouCtsMixExpPDF`.
* `Papers.arxiv_2011_09147.ouCtsLinearEnvConst`, `Papers.arxiv_2011_09147.ouCtsLinearEnv`,
  `Papers.arxiv_2011_09147.one_lt_ouCtsLinearEnvConst`,
  `Papers.arxiv_2011_09147.ouCtsMixExpPDF_le_ouCtsLinearEnv`,
  `Papers.arxiv_2011_09147.integral_ouCtsLinearEnv`,
  `Papers.arxiv_2011_09147.tendsto_ouCtsLinearEnvConst_one_left`,
  `Papers.arxiv_2011_09147.tendsto_ouCtsLinearEnvConst_zero_right`.
* `Papers.arxiv_2011_09147.secantLine`, `Papers.arxiv_2011_09147.ouCtsGridInterval`,
  `Papers.arxiv_2011_09147.ouCtsSecantEnv`, `Papers.arxiv_2011_09147.ouCtsSecantArea`,
  `Papers.arxiv_2011_09147.ouCtsSecantProposal`, `Papers.arxiv_2011_09147.ouCtsAcceptRatio`,
  `Papers.arxiv_2011_09147.ouCtsMixExpPDF_le_ouCtsSecantEnv`,
  `Papers.arxiv_2011_09147.integral_ouCtsSecantEnv`,
  `Papers.arxiv_2011_09147.one_le_ouCtsSecantArea`,
  `Papers.arxiv_2011_09147.tendsto_ouCtsSecantArea_atTop`,
  `Papers.arxiv_2011_09147.isProbabilityMeasure_ouCtsSecantProposal`,
  `Papers.arxiv_2011_09147.isAERejectionEnvelope_ouCtsSecant`,
  `Papers.arxiv_2011_09147.rejectionAcceptProb_ouCtsSecant`,
  `Papers.arxiv_2011_09147.rejectionAcceptedLaw_ouCtsSecant`,
  `Papers.arxiv_2011_09147.map_rejectionAcceptedLaw_ouCtsSecant`.
* `Papers.arxiv_2011_09147.printedPiecewiseLin`, `Papers.arxiv_2011_09147.printedSecantEnv`,
  `Papers.arxiv_2011_09147.printedSecantArea`, `Papers.arxiv_2011_09147.printedSecantArea_eq`,
  `Papers.arxiv_2011_09147.printedSecantArea_ne_ouCtsSecantArea`,
  `Papers.arxiv_2011_09147.tendsto_printedSecantArea_atTop`,
  `Papers.arxiv_2011_09147.not_tendsto_printedSecantArea_one`,
  `Papers.arxiv_2011_09147.printedSecantArea_exp_neg_two_half_ge`,
  `Papers.arxiv_2011_09147.printedSecantArea_exp_neg_two_half_two_ne`,
  `Papers.arxiv_2011_09147.map_wrong_rpow_ouCtsMixExpMeasure_ne`,
  `Papers.arxiv_2011_09147.isAERejectionEnvelope_invertedAcceptRatio`,
  `Papers.arxiv_2011_09147.rejectionAcceptProb_inverted_eq`,
  `Papers.arxiv_2011_09147.tendsto_rejectionAcceptProb_inverted_atTop`,
  `Papers.arxiv_2011_09147.rejectionAcceptedLaw_inverted_ne`.

## Source correspondence

* `Cufaro_Sabino_CTSOUCTS.tex`:
  `\label{eq:ou:cts:mixture:rate}`, `\label{eq:jump:exp:mixture}`, Section 6.2,
  `\label{alg:mixture:rate}`.

## Formalization notes

1. Printed $g_\ell(w)$ omits $-w_{\ell-1}$, so its area converges to $f_W(1) > 2$ rather than $1$.
2. Algorithm 3 (`\label{alg:mixture:rate}`) line 2 writes `while u ≤ f_W(y) / g_L(y)` (inverted
   acceptance/rejection condition) instead of repeating while `u > f_W(y) / g_L(y)`.
3. Algorithm 3 (`\label{alg:mixture:rate}`) line 6 writes $v \leftarrow a^{-\alpha y}$ instead of
   $v \leftarrow a^{-y}$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2011_09147

section RateMixture

/-- Density $f_V(v)$ of the OU-CTS gamma-rate mixture on $[1, 1/a]$ (`eq:ou:cts:mixture:rate`). -/
def ouCtsMixRatePDF (a α v : ℝ) : ℝ := if 1 ≤ v ∧ v ≤ 1 / a then
  (α * a ^ α / (1 - a ^ α + a ^ α * Real.log (a ^ α))) * ((v ^ α - 1) / v) else 0

/-- Definitional unfolding of `ouCtsMixRatePDF`. -/
theorem ouCtsMixRatePDF_def (a α v : ℝ) : ouCtsMixRatePDF a α v = if 1 ≤ v ∧ v ≤ 1 / a then
    (α * a ^ α / (1 - a ^ α + a ^ α * Real.log (a ^ α))) * ((v ^ α - 1) / v) else 0 := rfl

/-- Evaluation of `ouCtsMixRatePDF` on $[1, 1/a]$. -/
theorem ouCtsMixRatePDF_of_mem {a α v : ℝ} (hv : v ∈ Icc 1 (1 / a)) : ouCtsMixRatePDF a α v =
    (α * a ^ α / (1 - a ^ α + a ^ α * Real.log (a ^ α))) * ((v ^ α - 1) / v) := by
  rw [ouCtsMixRatePDF_def, ite_eq_left ⟨hv.1, hv.2⟩]

/-- Vanishing of `ouCtsMixRatePDF` outside $[1, 1/a]$. -/
theorem ouCtsMixRatePDF_of_notMem {a α v : ℝ} (hv : v ∉ Icc 1 (1 / a)) :
    ouCtsMixRatePDF a α v = 0 := by
  rw [ouCtsMixRatePDF_def, ite_eq_right]; exact fun h ↦ hv ⟨h.1, h.2⟩

/-- Probability measure on $\mathbb{R}$ with density `ouCtsMixRatePDF`. -/
def ouCtsMixRateMeasure (a α : ℝ) : Measure ℝ :=
  volume.withDensity fun v ↦ ENNReal.ofReal (ouCtsMixRatePDF a α v)

/-- Definitional unfolding of `ouCtsMixRateMeasure`. -/
theorem ouCtsMixRateMeasure_def (a α : ℝ) : ouCtsMixRateMeasure a α =
    volume.withDensity fun v ↦ ENNReal.ofReal (ouCtsMixRatePDF a α v) := rfl

/-- Strict positivity $1 - a^\alpha + a^\alpha \log(a^\alpha) > 0$ for $0 < a < 1$ and
$\alpha > 0$. -/
theorem ouCtsMixRateDenom_pos {a α : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (hα₀ : 0 < α) :
    0 < 1 - a ^ α + a ^ α * Real.log (a ^ α) := by
  have haα : 0 < a ^ α := Real.rpow_pos_of_pos ha₀ α
  have hexp := Real.add_one_lt_exp (neg_pos.mpr (Real.log_neg haα
    (Real.rpow_lt_one ha₀.le ha₁ hα₀))).ne'
  rw [Real.exp_neg, Real.exp_log haα] at hexp
  have hmul : 0 < a ^ α * ((a ^ α)⁻¹ - 1 - (-Real.log (a ^ α))) := mul_pos haα (by linarith)
  rwa [mul_sub, mul_sub, mul_inv_cancel₀ haα.ne', mul_one, mul_neg, sub_neg_eq_add] at hmul

/-- Nonnegativity of `ouCtsMixRatePDF` for $0 < a < 1$ and $\alpha > 0$. -/
theorem ouCtsMixRatePDF_nonneg {a α : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (hα₀ : 0 < α)
    (v : ℝ) : 0 ≤ ouCtsMixRatePDF a α v := by
  by_cases hv : v ∈ Icc 1 (1 / a)
  · rw [ouCtsMixRatePDF_of_mem hv]
    exact mul_nonneg (div_nonneg (mul_nonneg hα₀.le (Real.rpow_nonneg ha₀.le α))
      (ouCtsMixRateDenom_pos ha₀ ha₁ hα₀).le)
      (div_nonneg (sub_nonneg.mpr (Real.one_le_rpow hv.1 hα₀.le)) (zero_le_one.trans hv.1))
  · rw [ouCtsMixRatePDF_of_notMem hv]

/-- Measurability of `ouCtsMixRatePDF`. -/
@[fun_prop]
theorem measurable_ouCtsMixRatePDF (a α : ℝ) : Measurable (ouCtsMixRatePDF a α) := by
  rw [show ouCtsMixRatePDF a α = fun v ↦ if 1 ≤ v ∧ v ≤ 1 / a then (α * a ^ α /
      (1 - a ^ α + a ^ α * Real.log (a ^ α))) * ((v ^ α - 1) / v) else 0
    from funext (ouCtsMixRatePDF_def a α)]
  exact Measurable.ite ((measurableSet_le measurable_const measurable_id).inter
    (measurableSet_le measurable_id measurable_const)) (by fun_prop) measurable_const

private lemma ouCtsMixRatePDF_eq_indicator (a α : ℝ) : ouCtsMixRatePDF a α =
    (Icc 1 (1 / a)).indicator fun v ↦ (α * a ^ α /
      (1 - a ^ α + a ^ α * Real.log (a ^ α))) * ((v ^ α - 1) / v) := by
  ext v; by_cases hv : v ∈ Icc 1 (1 / a)
  · rw [ouCtsMixRatePDF_of_mem hv, indicator_of_mem hv]
  · rw [ouCtsMixRatePDF_of_notMem hv, indicator_of_notMem hv]

private lemma continuousOn_ouCtsMixRate_body (a α : ℝ) : ContinuousOn (fun v : ℝ ↦
    (α * a ^ α / (1 - a ^ α + a ^ α * Real.log (a ^ α))) * ((v ^ α - 1) / v))
    (Icc 1 (1 / a)) := by
  have hrpow : ContinuousOn (fun v : ℝ ↦ v ^ α) (Icc 1 (1 / a)) :=
    ContinuousOn.rpow_const continuousOn_id fun _ hv ↦ Or.inl (zero_lt_one.trans_le hv.1).ne'
  exact continuousOn_const.mul ((hrpow.sub continuousOn_const).div continuousOn_id
    fun _ hv ↦ (zero_lt_one.trans_le hv.1).ne')

/-- Normalization $\int_{\mathbb{R}} f_V(v)\,\mathrm{d}v = 1$ for $0 < a < 1$ and $\alpha > 0$. -/
theorem integral_ouCtsMixRatePDF_eq_one {a α : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (hα₀ : 0 < α) :
    ∫ v : ℝ, ouCtsMixRatePDF a α v = 1 := by
  have hle : (1 : ℝ) ≤ 1 / a := (one_lt_one_div ha₀ ha₁).le
  have hden := ouCtsMixRateDenom_pos ha₀ ha₁ hα₀; rw [Real.log_rpow ha₀] at hden
  have haα : 0 < a ^ α := Real.rpow_pos_of_pos ha₀ α
  let C : ℝ := α * a ^ α / (1 - a ^ α + a ^ α * Real.log (a ^ α))
  let F : ℝ → ℝ := fun v ↦ C * (v ^ α / α - Real.log v)
  have hderiv : ∀ v ∈ uIcc (1 : ℝ) (1 / a), HasDerivAt F (C * ((v ^ α - 1) / v)) v := by
    intro v hv; rw [uIcc_of_le hle] at hv; have hv_pos : 0 < v := zero_lt_one.trans_le hv.1
    have hd1 := (Real.hasDerivAt_rpow_const (p := α) (Or.inl hv_pos.ne')).div_const α
    rw [mul_div_cancel_left₀ _ hα₀.ne'] at hd1
    convert (hd1.sub (Real.hasDerivAt_log hv_pos.ne')).const_mul C using 1
    rw [Real.rpow_sub hv_pos, Real.rpow_one]; field_simp [hv_pos.ne']
  rw [ouCtsMixRatePDF_eq_indicator, integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  change ∫ v in (1 : ℝ)..(1 / a), C * ((v ^ α - 1) / v) = 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr
      (continuousOn_ouCtsMixRate_body a α).integrableOn_Icc)]
  simp only [F, C, Real.one_rpow, Real.log_one, sub_zero, one_div, Real.inv_rpow ha₀.le,
    Real.log_inv, sub_neg_eq_add, Real.log_rpow ha₀]
  have hnum : (a ^ α)⁻¹ / α + Real.log a - α⁻¹ =
      (1 - a ^ α + a ^ α * (α * Real.log a)) / (α * a ^ α) := by
    field_simp [hα₀.ne', haα.ne']; ring
  rw [← mul_sub, hnum, div_mul_div_comm, mul_comm (α * a ^ α)]
  exact div_self (mul_ne_zero hden.ne' (mul_ne_zero hα₀.ne' haα.ne'))

/-- For $0 < a < 1$ and $\alpha > 0$, `ouCtsMixRateMeasure` is a probability measure. -/
theorem isProbabilityMeasure_ouCtsMixRateMeasure {a α : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1)
    (hα₀ : 0 < α) : IsProbabilityMeasure (ouCtsMixRateMeasure a α) := ⟨by
  have hint : Integrable (ouCtsMixRatePDF a α) volume := by
    rw [ouCtsMixRatePDF_eq_indicator]
    exact (continuousOn_ouCtsMixRate_body a α).integrableOn_Icc.integrable_indicator
      measurableSet_Icc
  rw [ouCtsMixRateMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ (ouCtsMixRatePDF_nonneg ha₀ ha₁ hα₀)),
    integral_ouCtsMixRatePDF_eq_one ha₀ ha₁ hα₀, ENNReal.ofReal_one]⟩

end RateMixture

section ExponentialMixture

/-- Log-transformed density $f_W(w)$ on $[0, 1]$ (`eq:jump:exp:mixture`). -/
def ouCtsMixExpPDF (a α w : ℝ) : ℝ := let θ := Real.log (a ^ (-α))
  if 0 ≤ w ∧ w ≤ 1 then (θ / (Real.exp θ - 1 - θ)) * (Real.exp (w * θ) - 1) else 0

/-- Definitional unfolding of `ouCtsMixExpPDF`. -/
theorem ouCtsMixExpPDF_def (a α w : ℝ) : ouCtsMixExpPDF a α w = let θ := Real.log (a ^ (-α))
    if 0 ≤ w ∧ w ≤ 1 then (θ / (Real.exp θ - 1 - θ)) * (Real.exp (w * θ) - 1) else 0 := rfl

/-- Evaluation of `ouCtsMixExpPDF` on $[0, 1]$. -/
@[simp, grind =]
theorem ouCtsMixExpPDF_of_mem {a α w : ℝ} (hw : w ∈ Icc 0 1) : ouCtsMixExpPDF a α w =
    (Real.log (a ^ (-α)) / (Real.exp (Real.log (a ^ (-α))) - 1 - Real.log (a ^ (-α)))) *
      (Real.exp (w * Real.log (a ^ (-α))) - 1) := by
  rw [ouCtsMixExpPDF_def, ite_eq_left ⟨hw.1, hw.2⟩]

/-- Vanishing of `ouCtsMixExpPDF` outside $[0, 1]$. -/
@[simp, grind =]
theorem ouCtsMixExpPDF_of_notMem {a α w : ℝ} (hw : w ∉ Icc 0 1) : ouCtsMixExpPDF a α w = 0 := by
  rw [ouCtsMixExpPDF_def, ite_eq_right]; exact fun h ↦ hw ⟨h.1, h.2⟩

/-- Probability measure on $\mathbb{R}$ with density `ouCtsMixExpPDF`. -/
def ouCtsMixExpMeasure (a α : ℝ) : Measure ℝ :=
  volume.withDensity fun w ↦ ENNReal.ofReal (ouCtsMixExpPDF a α w)

/-- Definitional unfolding of `ouCtsMixExpMeasure`. -/
theorem ouCtsMixExpMeasure_def (a α : ℝ) :
    ouCtsMixExpMeasure a α = volume.withDensity fun w ↦ ENNReal.ofReal (ouCtsMixExpPDF a α w) := rfl

private lemma ouCtsMixExpParam_pos {a α : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (hα₀ : 0 < α) :
    0 < Real.log (a ^ (-α)) := by
  rw [Real.log_rpow ha₀]; exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr hα₀) (Real.log_neg ha₀ ha₁)

private lemma ouCtsMixExpDenom_pos {a α : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (hα₀ : 0 < α) :
    0 < Real.exp (Real.log (a ^ (-α))) - 1 - Real.log (a ^ (-α)) := by
  linarith [Real.add_one_lt_exp (ouCtsMixExpParam_pos ha₀ ha₁ hα₀).ne']

/-- Algebraic equivalence between the two printed forms of `eq:jump:exp:mixture`. -/
theorem ouCtsMixExp_rpow_eq_exp_form {a α w : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (hα₀ : 0 < α) :
    (-a ^ α * Real.log (a ^ α) / (1 - a ^ α + a ^ α * Real.log (a ^ α))) * (a ^ (-α * w) - 1) =
      (Real.log (a ^ (-α)) / (a ^ (-α) - 1 - Real.log (a ^ (-α)))) *
        (Real.exp (w * Real.log (a ^ (-α))) - 1) := by
  have haα : 0 < a ^ α := Real.rpow_pos_of_pos ha₀ α
  have ha_neg : a ^ (-α) = (a ^ α)⁻¹ := Real.rpow_neg ha₀.le α
  have hlog_neg : Real.log (a ^ (-α)) = -Real.log (a ^ α) := by rw [ha_neg, Real.log_inv]
  have hexp_rpow : Real.exp (w * Real.log (a ^ (-α))) = a ^ (-α * w) := by
    rw [Real.log_rpow ha₀, Real.rpow_def_of_pos ha₀]; congr 1; ring
  have hden2 : (a ^ α)⁻¹ - 1 - (-Real.log (a ^ α)) ≠ 0 := by
    have h := ouCtsMixExpDenom_pos ha₀ ha₁ hα₀
    rw [Real.exp_log (Real.rpow_pos_of_pos ha₀ (-α)), hlog_neg, ha_neg] at h; exact h.ne'
  rw [hexp_rpow, hlog_neg, ha_neg]
  field_simp [haα.ne', (ouCtsMixRateDenom_pos ha₀ ha₁ hα₀).ne', hden2]; ring

/-- On $[0, 1]$, `ouCtsMixExpPDF` coincides with both printed expressions in
`eq:jump:exp:mixture`. -/
theorem ouCtsMixExpPDF_eq_rpow_form {a α w : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (hα₀ : 0 < α)
    (hw : w ∈ Icc 0 1) : ouCtsMixExpPDF a α w = (-a ^ α * Real.log (a ^ α) /
      (1 - a ^ α + a ^ α * Real.log (a ^ α))) * (a ^ (-α * w) - 1) := by
  rw [ouCtsMixExpPDF_of_mem hw, Real.exp_log (Real.rpow_pos_of_pos ha₀ (-α))]
  exact (ouCtsMixExp_rpow_eq_exp_form ha₀ ha₁ hα₀).symm

/-- Nonnegativity of `ouCtsMixExpPDF` for $0 < a < 1$ and $\alpha > 0$. -/
theorem ouCtsMixExpPDF_nonneg {a α : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (hα₀ : 0 < α)
    (w : ℝ) : 0 ≤ ouCtsMixExpPDF a α w := by
  by_cases hw : w ∈ Icc 0 1
  · rw [ouCtsMixExpPDF_of_mem hw]
    exact mul_nonneg (div_nonneg (ouCtsMixExpParam_pos ha₀ ha₁ hα₀).le
      (ouCtsMixExpDenom_pos ha₀ ha₁ hα₀).le)
      (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hw.1 (ouCtsMixExpParam_pos ha₀ ha₁ hα₀).le)))
  · rw [ouCtsMixExpPDF_of_notMem hw]

/-- Measurability of `ouCtsMixExpPDF`. -/
@[fun_prop]
theorem measurable_ouCtsMixExpPDF (a α : ℝ) : Measurable (ouCtsMixExpPDF a α) := by
  rw [show ouCtsMixExpPDF a α = fun w ↦ if 0 ≤ w ∧ w ≤ 1 then (Real.log (a ^ (-α)) /
      (Real.exp (Real.log (a ^ (-α))) - 1 - Real.log (a ^ (-α)))) *
        (Real.exp (w * Real.log (a ^ (-α))) - 1) else 0 from funext (ouCtsMixExpPDF_def a α)]
  exact Measurable.ite ((measurableSet_le measurable_const measurable_id).inter
    (measurableSet_le measurable_id measurable_const)) (by fun_prop) measurable_const

private lemma ouCtsMixExpPDF_eq_indicator (a α : ℝ) : ouCtsMixExpPDF a α =
    (Icc 0 1).indicator fun w ↦ (Real.log (a ^ (-α)) /
      (Real.exp (Real.log (a ^ (-α))) - 1 - Real.log (a ^ (-α)))) *
        (Real.exp (w * Real.log (a ^ (-α))) - 1) := by
  ext w; by_cases hw : w ∈ Icc 0 1 <;> simp [hw]

private lemma integrable_ouCtsMixExpPDF (a α : ℝ) : Integrable (ouCtsMixExpPDF a α) volume := by
  rw [ouCtsMixExpPDF_eq_indicator]
  exact ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc).integrable_indicator
    measurableSet_Icc

/-- Normalization $\int_{\mathbb{R}} f_W(w)\,\mathrm{d}w = 1$ for $0 < a < 1$ and $\alpha > 0$. -/
theorem integral_ouCtsMixExpPDF_eq_one {a α : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (hα₀ : 0 < α) :
    ∫ w : ℝ, ouCtsMixExpPDF a α w = 1 := by
  set θ := Real.log (a ^ (-α)); have hθ := ouCtsMixExpParam_pos ha₀ ha₁ hα₀
  have hden := ouCtsMixExpDenom_pos ha₀ ha₁ hα₀
  let C : ℝ := θ / (Real.exp θ - 1 - θ); let F : ℝ → ℝ := fun w ↦ C * (Real.exp (w * θ) / θ - w)
  have hderiv : ∀ w ∈ uIcc (0 : ℝ) 1, HasDerivAt F (C * (Real.exp (w * θ) - 1)) w := fun w _ ↦ by
    have hexp := (by simpa using (hasDerivAt_id w).mul_const θ :
      HasDerivAt (fun x ↦ x * θ) θ w).exp.div_const θ
    rw [mul_div_cancel_right₀ _ hθ.ne'] at hexp; exact (hexp.sub (hasDerivAt_id w)).const_mul C
  rw [ouCtsMixExpPDF_eq_indicator, integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  change ∫ w in (0 : ℝ)..1, C * (Real.exp (w * θ) - 1) = 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (by fun_prop :
    Continuous fun w : ℝ ↦ C * (Real.exp (w * θ) - 1)).continuousOn.intervalIntegrable]
  simp only [F, C, one_mul, zero_mul, Real.exp_zero, sub_zero]
  have hnum : (Real.exp θ - 1 - θ) / θ = Real.exp θ / θ - 1 - 1 / θ := by
    rw [sub_div, sub_div, div_self hθ.ne']; ring
  rw [← mul_sub, ← hnum, div_mul_div_comm, mul_comm (Real.exp θ - 1 - θ)]
  exact div_self (mul_ne_zero hθ.ne' hden.ne')

/-- For $0 < a < 1$ and $\alpha > 0$, `ouCtsMixExpMeasure` is a probability measure. -/
theorem isProbabilityMeasure_ouCtsMixExpMeasure {a α : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1)
    (hα₀ : 0 < α) : IsProbabilityMeasure (ouCtsMixExpMeasure a α) := ⟨by
  rw [ouCtsMixExpMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_ouCtsMixExpPDF a α)
      (ae_of_all _ (ouCtsMixExpPDF_nonneg ha₀ ha₁ hα₀)),
    integral_ouCtsMixExpPDF_eq_one ha₀ ha₁ hα₀, ENNReal.ofReal_one]⟩

/-- Exact pushforward: pushing `ouCtsMixExpMeasure` along $w \mapsto a^{-w}$ recovers
`ouCtsMixRateMeasure`. -/
theorem map_ouCtsMixExpMeasure_eq_ouCtsMixRateMeasure {a α : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1)
    (hα₀ : 0 < α) :
    (ouCtsMixExpMeasure a α).map (fun w ↦ a ^ (-w)) = ouCtsMixRateMeasure a α := by
  let φ : ℝ → ℝ := fun w ↦ a ^ (-w); let φ' : ℝ → ℝ := fun w ↦ -Real.log a * a ^ (-w)
  have hlog_neg : Real.log a < 0 := Real.log_neg ha₀ ha₁
  have hφ' : ∀ w ∈ (univ : Set ℝ), HasDerivWithinAt φ (φ' w) univ w := fun w _ ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (Real.log a * (-t)))
        (-Real.log a * Real.exp (Real.log a * (-w))) w := by
      simpa [mul_comm] using (by simpa using (hasDerivAt_id w).neg.const_mul (Real.log a) :
        HasDerivAt (fun t ↦ Real.log a * (-t)) (-Real.log a) w).exp
    rw [show (fun t : ℝ ↦ Real.exp (Real.log a * (-t))) = φ from
      funext fun t ↦ (Real.rpow_def_of_pos ha₀ (-t)).symm] at hd
    convert hd.hasDerivWithinAt using 1; simp [φ', Real.rpow_def_of_pos ha₀]
  have hinj : InjOn φ univ := fun w₁ _ w₂ _ h ↦ neg_inj.mp (mul_left_cancel₀ hlog_neg.ne
    (Real.exp_injective (by simpa [φ, Real.rpow_def_of_pos ha₀] using h)))
  have himg : φ '' univ = Ioi 0 := by
    ext v; simp only [mem_image, mem_univ, true_and, mem_Ioi, φ]
    exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ Real.rpow_pos_of_pos ha₀ (-w), fun hv ↦ ⟨-Real.log v / Real.log a,
      by rw [Real.rpow_def_of_pos ha₀, show Real.log a * -(-Real.log v / Real.log a) = Real.log v
        by field_simp [hlog_neg.ne], Real.exp_log hv]⟩⟩
  have hmap := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul
    (f := fun v ↦ ENNReal.ofReal (ouCtsMixRatePDF a α v)) MeasurableSet.univ hφ' hinj
  simp only [Measure.restrict_univ, himg] at hmap
  have hweight : (fun w ↦ ENNReal.ofReal |φ' w| * ENNReal.ofReal (ouCtsMixRatePDF a α (φ w))) =
      fun w ↦ ENNReal.ofReal (ouCtsMixExpPDF a α w) := by
    ext w; have hpos : 0 < -Real.log a * a ^ (-w) :=
      mul_pos (neg_pos.mpr hlog_neg) (Real.rpow_pos_of_pos ha₀ (-w))
    rw [abs_of_pos hpos, ← ENNReal.ofReal_mul hpos.le]; congr 1
    by_cases hw : w ∈ Icc 0 1
    · have hφ_mem : φ w ∈ Icc 1 (1 / a) := ⟨Real.rpow_zero a ▸
          Real.rpow_le_rpow_of_exponent_ge ha₀ ha₁.le (neg_nonpos.mpr hw.1),
        by rw [one_div, ← Real.rpow_neg_one a]
           exact Real.rpow_le_rpow_of_exponent_ge ha₀ ha₁.le (neg_le_neg hw.2)⟩
      rw [ouCtsMixRatePDF_of_mem hφ_mem, ouCtsMixExpPDF_eq_rpow_form ha₀ ha₁ hα₀ hw]
      dsimp [φ]; rw [← Real.rpow_mul ha₀.le, show -w * α = -α * w by ring, Real.log_rpow ha₀]
      field_simp [(Real.rpow_pos_of_pos ha₀ (-w)).ne']
    · have hφ_nmem : φ w ∉ Icc 1 (1 / a) := fun hmem ↦ hw ⟨by
          by_contra hlt; push Not at hlt; linarith [hmem.1, (show a ^ (-w) < 1 from
            Real.rpow_zero a ▸ Real.rpow_lt_rpow_of_exponent_gt ha₀ ha₁ (neg_pos.mpr hlt))],
        by by_contra hlt; push Not at hlt; linarith [hmem.2, (show 1 / a < a ^ (-w) by
             rw [one_div, ← Real.rpow_neg_one a]
             exact Real.rpow_lt_rpow_of_exponent_gt ha₀ ha₁ (neg_lt_neg hlt))]⟩
      rw [ouCtsMixRatePDF_of_notMem hφ_nmem, ouCtsMixExpPDF_of_notMem hw, mul_zero]
  have hind : (Ioi (0 : ℝ)).indicator (fun v ↦ ENNReal.ofReal (ouCtsMixRatePDF a α v)) =
      fun v ↦ ENNReal.ofReal (ouCtsMixRatePDF a α v) := by
    ext v; by_cases hv : v ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hv]
    · rw [indicator_of_notMem hv, ouCtsMixRatePDF_of_notMem (fun h ↦ hv (zero_lt_one.trans_le h.1)),
        ENNReal.ofReal_zero]
  rw [hweight] at hmap; rw [ouCtsMixExpMeasure_def, hmap,
    ← withDensity_indicator measurableSet_Ioi, hind, ouCtsMixRateMeasure_def]

/-- Exact inverse pushforward: pushing `ouCtsMixRateMeasure` along
$v \mapsto -\log v / \log a$ recovers `ouCtsMixExpMeasure`. -/
theorem map_ouCtsMixRateMeasure_eq_ouCtsMixExpMeasure {a α : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1)
    (hα₀ : 0 < α) :
    (ouCtsMixRateMeasure a α).map (fun v ↦ -Real.log v / Real.log a) = ouCtsMixExpMeasure a α := by
  rw [← map_ouCtsMixExpMeasure_eq_ouCtsMixRateMeasure ha₀ ha₁ hα₀,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rw [show (fun v ↦ -Real.log v / Real.log a) ∘ (fun w ↦ a ^ (-w)) = id from funext fun w ↦ by
    simp only [Function.comp_apply, id_eq, Real.log_rpow ha₀]
    field_simp [(Real.log_neg ha₀ ha₁).ne], Measure.map_id]

/-- Strict monotonicity of `ouCtsMixExpPDF` on $[0, 1]$ for $0 < a < 1$ and $\alpha > 0$. -/
theorem strictMonoOn_ouCtsMixExpPDF {a α : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (hα₀ : 0 < α) :
    StrictMonoOn (ouCtsMixExpPDF a α) (Icc 0 1) := by
  intro w₁ hw₁ w₂ hw₂ hlt; rw [ouCtsMixExpPDF_of_mem hw₁, ouCtsMixExpPDF_of_mem hw₂]
  have hθ := ouCtsMixExpParam_pos ha₀ ha₁ hα₀
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right
    (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hlt hθ)) 1)
    (div_pos hθ (ouCtsMixExpDenom_pos ha₀ ha₁ hα₀))

/-- Convexity of `ouCtsMixExpPDF` on $[0, 1]$ for $0 < a < 1$ and $\alpha > 0$. -/
theorem convexOn_ouCtsMixExpPDF {a α : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (hα₀ : 0 < α) :
    ConvexOn ℝ (Icc 0 1) (ouCtsMixExpPDF a α) := by
  set θ := Real.log (a ^ (-α)); let C : ℝ := θ / (Real.exp θ - 1 - θ)
  have hC : 0 ≤ C := (div_pos (ouCtsMixExpParam_pos ha₀ ha₁ hα₀)
    (ouCtsMixExpDenom_pos ha₀ ha₁ hα₀)).le
  refine ⟨convex_Icc 0 1, fun w₁ hw₁ w₂ hw₂ p q hp hq hpq ↦ ?_⟩
  rw [ouCtsMixExpPDF_of_mem hw₁, ouCtsMixExpPDF_of_mem hw₂,
    ouCtsMixExpPDF_of_mem (convex_Icc 0 1 hw₁ hw₂ hp hq hpq)]
  simp only [smul_eq_mul]
  have hexp := convexOn_exp.2 (mem_univ (w₁ * θ)) (mem_univ (w₂ * θ)) hp hq hpq
  simp only [smul_eq_mul] at hexp
  rw [show (p * w₁ + q * w₂) * θ = p * (w₁ * θ) + q * (w₂ * θ) by ring]
  calc C * (Real.exp (p * (w₁ * θ) + q * (w₂ * θ)) - 1)
      ≤ C * ((p * Real.exp (w₁ * θ) + q * Real.exp (w₂ * θ)) - (p + q)) :=
        mul_le_mul_of_nonneg_left (by linarith) hC
    _ = p * (C * (Real.exp (w₁ * θ) - 1)) + q * (C * (Real.exp (w₂ * θ) - 1)) := by ring
end ExponentialMixture

section LinearEnvelope

/-- Constant $G(a, \alpha)$ in the single linear dominating envelope (Section 6.2). -/
def ouCtsLinearEnvConst (a α : ℝ) : ℝ :=
  Real.log (a ^ (-α)) * (a ^ (-α) - 1) / (2 * (a ^ (-α) - 1 - Real.log (a ^ (-α))))

/-- Definitional unfolding of `ouCtsLinearEnvConst`. -/
theorem ouCtsLinearEnvConst_def (a α : ℝ) : ouCtsLinearEnvConst a α =
    Real.log (a ^ (-α)) * (a ^ (-α) - 1) / (2 * (a ^ (-α) - 1 - Real.log (a ^ (-α)))) := rfl

/-- Single linear dominating envelope $g(w) = G(a, \alpha) \cdot (2w)$ (Section 6.2). -/
def ouCtsLinearEnv (a α w : ℝ) : ℝ := ouCtsLinearEnvConst a α * (2 * w)

/-- Definitional unfolding of `ouCtsLinearEnv`. -/
@[simp, grind =]
theorem ouCtsLinearEnv_apply (a α w : ℝ) :
    ouCtsLinearEnv a α w = ouCtsLinearEnvConst a α * (2 * w) := rfl

private lemma ouCtsMixExpPDF_zero (a α : ℝ) : ouCtsMixExpPDF a α 0 = 0 := by
  rw [ouCtsMixExpPDF_of_mem ⟨le_rfl, zero_le_one⟩, zero_mul, Real.exp_zero, sub_self, mul_zero]

private lemma ouCtsMixExpPDF_one_eq {a α : ℝ} (ha₀ : 0 < a) :
    ouCtsMixExpPDF a α 1 = 2 * ouCtsLinearEnvConst a α := by
  rw [ouCtsMixExpPDF_of_mem ⟨zero_le_one, le_rfl⟩, one_mul,
    Real.exp_log (Real.rpow_pos_of_pos ha₀ (-α)), ouCtsLinearEnvConst_def]
  have h2 : (2 : ℝ) * 2⁻¹ = 1 := mul_inv_cancel₀ two_ne_zero
  simp only [div_eq_mul_inv, mul_inv]; rw [← one_mul (Real.log (a ^ (-α)) * _ * _), ← h2]; ring

/-- Strict lower bound $G(a, \alpha) > 1$ for $0 < a < 1$ and $\alpha > 0$. -/
theorem one_lt_ouCtsLinearEnvConst {a α : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (hα₀ : 0 < α) :
    1 < ouCtsLinearEnvConst a α := by
  have hθ := ouCtsMixExpParam_pos ha₀ ha₁ hα₀; have hden := ouCtsMixExpDenom_pos ha₀ ha₁ hα₀
  rw [Real.exp_log (Real.rpow_pos_of_pos ha₀ (-α))] at hden
  rw [ouCtsLinearEnvConst_def, one_lt_div (by positivity)]
  let φ : ℝ → ℝ := fun t ↦ (t - 2) * Real.exp t + t + 2
  let φ' : ℝ → ℝ := fun t ↦ (t - 1) * Real.exp t + 1
  have hmono' : StrictMonoOn φ' (Ici 0) := strictMonoOn_of_hasDerivWithinAt_pos
    (f' := fun t ↦ t * Real.exp t) (convex_Ici 0) (Continuous.continuousOn (by fun_prop))
    (fun t _ ↦ (((((hasDerivAt_id' t).sub_const 1).mul (Real.hasDerivAt_exp t)).add_const 1
      |>.congr_deriv (by ring)).hasDerivWithinAt))
    (fun t ht ↦ by rw [interior_Ici] at ht; exact mul_pos ht (Real.exp_pos t))
  have hmono : StrictMonoOn φ (Ici 0) := strictMonoOn_of_hasDerivWithinAt_pos (f' := φ')
    (convex_Ici 0) (Continuous.continuousOn (by fun_prop))
    (fun t _ ↦ ((((((hasDerivAt_id' t).sub_const 2).mul (Real.hasDerivAt_exp t)).add
      (hasDerivAt_id' t)).add_const 2 |>.congr_deriv (by ring)).hasDerivWithinAt))
    (fun t ht ↦ by
      rw [interior_Ici] at ht; simpa [φ'] using hmono' (mem_Ici.mpr le_rfl) (le_of_lt ht) ht)
  have hpos : 0 < φ (Real.log (a ^ (-α))) := by
    simpa [φ] using hmono (mem_Ici.mpr le_rfl) hθ.le hθ
  dsimp [φ] at hpos; rw [Real.exp_log (Real.rpow_pos_of_pos ha₀ (-α))] at hpos; linarith

/-- Single linear domination $f_W(w) \le G(a, \alpha) \cdot (2w)$ on $[0, 1]$. -/
theorem ouCtsMixExpPDF_le_ouCtsLinearEnv {a α w : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (hα₀ : 0 < α)
    (hw : w ∈ Icc 0 1) : ouCtsMixExpPDF a α w ≤ ouCtsLinearEnv a α w := by
  have hle := (convexOn_ouCtsMixExpPDF ha₀ ha₁ hα₀).2 (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) (sub_nonneg.mpr hw.2) hw.1 (sub_add_cancel 1 w)
  rw [show (1 - w) • (0 : ℝ) + w • 1 = w by simp, smul_eq_mul, smul_eq_mul,
    ouCtsMixExpPDF_zero, ouCtsMixExpPDF_one_eq ha₀] at hle
  rw [ouCtsLinearEnv_apply]; linarith

/-- Area under the linear envelope on $[0, 1]$ equals `ouCtsLinearEnvConst`. -/
theorem integral_ouCtsLinearEnv (a α : ℝ) :
    ∫ w in Icc (0 : ℝ) 1, ouCtsLinearEnv a α w = ouCtsLinearEnvConst a α := by
  simp_rw [ouCtsLinearEnv_apply]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id]; norm_num

private lemma tendsto_linearEnvFn_nhdsGT :
    Tendsto (fun θ : ℝ ↦ θ * (Real.exp θ - 1) / (2 * (Real.exp θ - 1 - θ))) (𝓝[>] 0) (𝓝 1) := by
  let R : ℝ → ℝ := fun θ ↦ Real.exp θ - (1 + θ + θ ^ 2 / 2)
  have hR_bound : ∀ θ ∈ Ioc (0 : ℝ) 1, |R θ| ≤ θ ^ 3 := fun θ hθ ↦ by
    have hsum : ∑ m ∈ Finset.range 3, θ ^ m / m.factorial = 1 + θ + θ ^ 2 / 2 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    have hb := Real.exp_bound (x := θ) (by rw [abs_of_pos hθ.1]; exact hθ.2) (n := 3)
      (by positivity)
    rw [hsum, abs_of_pos hθ.1] at hb; exact hb.trans (by nlinarith [pow_pos hθ.1 3])
  have hid : Tendsto (fun θ : ℝ ↦ θ) (𝓝[>] 0) (𝓝 0) :=
    continuousWithinAt_id (x := (0 : ℝ)) (s := Ioi 0)
  have hR1 : Tendsto (fun θ ↦ R θ / θ) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using ((continuous_pow 2).continuousAt
      (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with θ hθ
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hθ.1]
    exact (div_le_iff₀ hθ.1).mpr ((hR_bound θ hθ).trans_eq (by ring))
  have hR2 : Tendsto (fun θ ↦ R θ / θ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hid
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with θ hθ
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hθ.1 2)]
    exact (div_le_iff₀ (pow_pos hθ.1 2)).mpr ((hR_bound θ hθ).trans_eq (by ring))
  have hnum : Tendsto (fun θ : ℝ ↦ 1 + θ / 2 + R θ / θ) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds.add (hid.div_const 2)).add hR1
  have hden : Tendsto (fun θ : ℝ ↦ 1 + 2 * (R θ / θ ^ 2)) (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hR2)
  refine (by simpa [Pi.div_def] using hnum.div hden one_ne_zero :
    Tendsto (fun θ ↦ (1 + θ / 2 + R θ / θ) / (1 + 2 * (R θ / θ ^ 2))) (𝓝[>] 0) (𝓝 1)).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with θ hθ
  rw [show Real.exp θ = 1 + θ + θ ^ 2 / 2 + R θ by simp [R]]; field_simp [hθ.1.ne']; ring

/-- Left-limit asymptotic $G(a, \alpha) \to 1$ as $a \to 1^-$ for $\alpha > 0$. -/
theorem tendsto_ouCtsLinearEnvConst_one_left {α : ℝ} (hα₀ : 0 < α) :
    Tendsto (fun a ↦ ouCtsLinearEnvConst a α) (𝓝[<] 1) (𝓝 1) := by
  have hθ_tend : Tendsto (fun a : ℝ ↦ -α * Real.log a) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
    · convert (tendsto_const_nhds (x := -α)).mul ((Real.continuousAt_log
        one_ne_zero).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))) using 1
      simp [Real.log_one]
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with a ha
      exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr hα₀) (Real.log_neg ha.1 ha.2)
  refine (tendsto_linearEnvFn_nhdsGT.comp hθ_tend).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with a ha
  rw [Function.comp_apply, ouCtsLinearEnvConst_def, Real.log_rpow ha.1,
    show -α * Real.log a = Real.log (a ^ (-α)) by rw [Real.log_rpow ha.1],
    Real.exp_log (Real.rpow_pos_of_pos ha.1 (-α))]

/-- Right-limit divergence $G(a, \alpha) \to +\infty$ as $a \to 0^+$ for $\alpha > 0$. -/
theorem tendsto_ouCtsLinearEnvConst_zero_right {α : ℝ} (hα₀ : 0 < α) :
    Tendsto (fun a ↦ ouCtsLinearEnvConst a α) (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' _ ?_
    (Real.tendsto_log_nhdsGT_zero.const_mul_atBot_of_neg (by linarith : -α / 2 < 0))
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha
  have hθ := ouCtsMixExpParam_pos ha.1 ha.2 hα₀
  have hden : 0 < a ^ (-α) - 1 - Real.log (a ^ (-α)) := by
    have h := ouCtsMixExpDenom_pos ha.1 ha.2 hα₀
    rwa [Real.exp_log (Real.rpow_pos_of_pos ha.1 (-α))] at h
  have hmul := mul_le_mul_of_nonneg_left
    ((one_le_div hden).mpr (by linarith : a ^ (-α) - 1 - Real.log (a ^ (-α)) ≤ a ^ (-α) - 1))
    (half_pos hθ).le
  rw [mul_one, Real.log_rpow ha.1] at hmul; rw [ouCtsLinearEnvConst_def, Real.log_rpow ha.1]
  refine le_trans (le_of_eq (by ring)) (hmul.trans_eq ?_); simp only [div_eq_mul_inv, mul_inv]; ring

end LinearEnvelope

section PiecewiseSecantRejection

/-- Repaired secant line interpolating $f$ between $u$ and $v$:
$\frac{f(v) - f(u)}{v - u}(w - u) + f(u)$. -/
def secantLine (f : ℝ → ℝ) (u v w : ℝ) : ℝ := ((f v - f u) / (v - u)) * (w - u) + f u

/-- Definitional unfolding of `secantLine`. -/
theorem secantLine_def (f : ℝ → ℝ) (u v w : ℝ) :
    secantLine f u v w = ((f v - f u) / (v - u)) * (w - u) + f u := rfl

/-- Evaluation of `secantLine`. -/
@[simp, grind =]
theorem secantLine_apply (f : ℝ → ℝ) (u v w : ℝ) :
    secantLine f u v w = ((f v - f u) / (v - u)) * (w - u) + f u := rfl

/-- Uniform partition subinterval $\mathcal{I}_\ell$ of $[0, 1]$ into $L$ panels. -/
def ouCtsGridInterval (L ℓ : ℕ) : Set ℝ := if ℓ + 1 = L then
  Icc ((ℓ : ℝ) / L) (((ℓ : ℝ) + 1) / L) else Ico ((ℓ : ℝ) / L) (((ℓ : ℝ) + 1) / L)

/-- Definitional unfolding of `ouCtsGridInterval`. -/
theorem ouCtsGridInterval_def (L ℓ : ℕ) : ouCtsGridInterval L ℓ = if ℓ + 1 = L then
    Icc ((ℓ : ℝ) / L) (((ℓ : ℝ) + 1) / L) else Ico ((ℓ : ℝ) / L) (((ℓ : ℝ) + 1) / L) := rfl

private lemma continuous_secantLine (f : ℝ → ℝ) (u v : ℝ) : Continuous (secantLine f u v) := by
  rw [show secantLine f u v = fun w ↦ ((f v - f u) / (v - u)) * (w - u) + f u from
    funext (secantLine_def f u v)]; fun_prop

private lemma secantLine_eq_combo {f : ℝ → ℝ} {u v w : ℝ} (huv : u ≠ v) :
    secantLine f u v w = (1 - (w - u) / (v - u)) * f u + ((w - u) / (v - u)) * f v := by
  rw [secantLine_def]; field_simp [sub_ne_zero.mpr huv.symm]; ring

private lemma le_secantLine_of_convexOn {f : ℝ → ℝ} {s : Set ℝ} (hf : ConvexOn ℝ s f)
    {u v w : ℝ} (hu : u ∈ s) (hv : v ∈ s) (huv : u < v) (hw : w ∈ Icc u v) :
    f w ≤ secantLine f u v w := by
  let t : ℝ := (w - u) / (v - u); have hvu : 0 < v - u := sub_pos.mpr huv
  have hpt : (1 - t) • u + t • v = w := by simp only [smul_eq_mul, t]; field_simp [hvu.ne']; ring
  have hconv := hf.2 hu hv (sub_nonneg.mpr ((div_le_one hvu).mpr (sub_le_sub_right hw.2 u)))
    (div_nonneg (sub_nonneg.mpr hw.1) hvu.le) (sub_add_cancel 1 t)
  rw [hpt, smul_eq_mul, smul_eq_mul] at hconv; rwa [secantLine_eq_combo huv.ne]

private lemma intervalIntegral_secantLine (f : ℝ → ℝ) (u v : ℝ) :
    ∫ w in u..v, secantLine f u v w = ((f u + f v) / 2) * (v - u) := by
  by_cases huv : u = v
  · subst huv; simp
  let F : ℝ → ℝ := fun w ↦ ((f v - f u) / (v - u)) * ((w - u) ^ 2 / 2) + f u * w
  have hderiv : ∀ w ∈ uIcc u v, HasDerivAt F (secantLine f u v w) w := fun w _ ↦ by
    have hd1 : HasDerivAt (fun x : ℝ ↦ (x - u) ^ 2 / 2) (w - u) w := by
      simpa [mul_comm] using (((hasDerivAt_id w).sub_const u).pow 2).div_const 2
    have hlin : HasDerivAt (fun x : ℝ ↦ f u * x) (f u) w := by
      simpa using (hasDerivAt_id w).const_mul (f u)
    convert (hd1.const_mul ((f v - f u) / (v - u))).add hlin using 1; rw [secantLine_def]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (continuous_secantLine f u v).continuousOn.intervalIntegrable]
  simp only [F, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    mul_zero, zero_add]; field_simp [sub_ne_zero.mpr (Ne.symm huv)]; ring

private lemma measurableSet_ouCtsGridInterval (L ℓ : ℕ) :
    MeasurableSet (ouCtsGridInterval L ℓ) := by
  rw [ouCtsGridInterval_def]; split_ifs <;> measurability

private lemma ouCtsGridInterval_subset_Icc_sub {L ℓ : ℕ} :
    ouCtsGridInterval L ℓ ⊆ Icc ((ℓ : ℝ) / L) (((ℓ : ℝ) + 1) / L) := by
  rw [ouCtsGridInterval_def]; split_ifs <;> [exact Subset.rfl; exact Ico_subset_Icc_self]

private lemma ouCtsGridInterval_subset_Icc {L ℓ : ℕ} (hℓ : ℓ < L) :
    ouCtsGridInterval L ℓ ⊆ Icc (0 : ℝ) 1 := fun _ hw ↦
  ⟨le_trans (div_nonneg (Nat.cast_nonneg ℓ) (Nat.cast_nonneg L))
    (ouCtsGridInterval_subset_Icc_sub hw).1, le_trans (ouCtsGridInterval_subset_Icc_sub hw).2
      ((div_le_one (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hℓ))).mpr (by exact_mod_cast hℓ))⟩

private lemma exists_mem_ouCtsGridInterval {L : ℕ} (hL : 0 < L) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    ∃ ℓ ∈ Finset.range L, w ∈ ouCtsGridInterval L ℓ := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  rcases eq_or_lt_of_le hw.2 with rfl | hw_lt
  · refine ⟨L - 1, Finset.mem_range.mpr (Nat.sub_lt hL one_pos), ?_⟩
    rw [ouCtsGridInterval_def]; split_ifs with h
    · have hcast : ((L - 1 : ℕ) : ℝ) + 1 = L := by exact_mod_cast Nat.sub_add_cancel hL
      exact ⟨(div_le_one hL_pos).mpr (by exact_mod_cast Nat.sub_le L 1),
        by rw [hcast, div_self hL_pos.ne']⟩
    · exact absurd (Nat.sub_add_cancel hL) h
  · let ℓ : ℕ := Nat.floor (w * L); have hwL_nn : 0 ≤ w * L := mul_nonneg hw.1 hL_pos.le
    refine ⟨ℓ, Finset.mem_range.mpr ((Nat.floor_lt hwL_nn).mpr (by nlinarith)), ?_⟩
    rw [ouCtsGridInterval_def]; split_ifs <;> refine ⟨(div_le_iff₀ hL_pos).mpr
      (Nat.floor_le hwL_nn), ?_⟩
    · exact ((lt_div_iff₀ hL_pos).mpr (Nat.lt_floor_add_one (w * L))).le
    · exact (lt_div_iff₀ hL_pos).mpr (Nat.lt_floor_add_one (w * L))

private lemma integral_Icc_sum_ouCtsGridInterval (L : ℕ) (lineFn : ℕ → ℝ → ℝ)
    (hcont : ∀ ℓ, Continuous (lineFn ℓ)) :
    ∫ w in Icc (0 : ℝ) 1,
        (∑ ℓ ∈ Finset.range L, (ouCtsGridInterval L ℓ).indicator (lineFn ℓ) w) =
      ∑ ℓ ∈ Finset.range L, ∫ w in ((ℓ : ℝ) / L)..(((ℓ : ℝ) + 1) / L), lineFn ℓ w := by
  rw [integral_finsetSum _ fun ℓ _ ↦ ((hcont ℓ).continuousOn.integrableOn_Icc).indicator
    (measurableSet_ouCtsGridInterval L ℓ)]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hle : (ℓ : ℝ) / L ≤ ((ℓ : ℝ) + 1) / L := by
    rcases Nat.eq_zero_or_pos L with rfl | _ <;>
      [simp; exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg L)]
  rw [setIntegral_indicator (measurableSet_ouCtsGridInterval L ℓ),
    inter_eq_right.mpr (ouCtsGridInterval_subset_Icc (Finset.mem_range.mp hℓ)),
    ouCtsGridInterval_def]
  split_ifs <;> [rw [integral_Icc_eq_integral_Ioc]; rw [integral_Ico_eq_integral_Ioc]] <;>
    exact (intervalIntegral.integral_of_le hle).symm

/-- Repaired piecewise-linear secant envelope $g_L(w)$ on $L$ uniform subintervals of $[0, 1]$. -/
def ouCtsSecantEnv (a α : ℝ) (L : ℕ) (w : ℝ) : ℝ := ∑ ℓ ∈ Finset.range L,
  (ouCtsGridInterval L ℓ).indicator
    (secantLine (ouCtsMixExpPDF a α) ((ℓ : ℝ) / L) (((ℓ : ℝ) + 1) / L)) w

/-- Definitional unfolding of `ouCtsSecantEnv`. -/
theorem ouCtsSecantEnv_def (a α : ℝ) (L : ℕ) (w : ℝ) : ouCtsSecantEnv a α L w =
    ∑ ℓ ∈ Finset.range L, (ouCtsGridInterval L ℓ).indicator
      (secantLine (ouCtsMixExpPDF a α) ((ℓ : ℝ) / L) (((ℓ : ℝ) + 1) / L)) w := rfl

/-- Exact area $G_L(a, \alpha) = \int_0^1 g_L(w)\,\mathrm{d}w$ as the $L$-panel trapezoidal sum. -/
def ouCtsSecantArea (a α : ℝ) (L : ℕ) : ℝ := ∑ ℓ ∈ Finset.range L,
  ((ouCtsMixExpPDF a α ((ℓ : ℝ) / L) + ouCtsMixExpPDF a α (((ℓ : ℝ) + 1) / L)) / 2) *
    (1 / (L : ℝ))

/-- Definitional unfolding of `ouCtsSecantArea`. -/
theorem ouCtsSecantArea_def (a α : ℝ) (L : ℕ) : ouCtsSecantArea a α L = ∑ ℓ ∈ Finset.range L,
    ((ouCtsMixExpPDF a α ((ℓ : ℝ) / L) + ouCtsMixExpPDF a α (((ℓ : ℝ) + 1) / L)) / 2) *
      (1 / (L : ℝ)) := rfl

/-- Proposal probability measure proportional to `ouCtsSecantEnv`. -/
def ouCtsSecantProposal (a α : ℝ) (L : ℕ) : Measure ℝ :=
  volume.withDensity fun w ↦ ENNReal.ofReal (ouCtsSecantEnv a α L w / ouCtsSecantArea a α L)

/-- Definitional unfolding of `ouCtsSecantProposal`. -/
theorem ouCtsSecantProposal_def (a α : ℝ) (L : ℕ) : ouCtsSecantProposal a α L =
    volume.withDensity fun w ↦ ENNReal.ofReal (ouCtsSecantEnv a α L w / ouCtsSecantArea a α L) :=
  rfl

/-- Acceptance ratio $D_L(w) = f_W(w) / g_L(w)$ where $g_L(w) > 0$, and $0$ otherwise. -/
def ouCtsAcceptRatio (a α : ℝ) (L : ℕ) (w : ℝ) : ℝ :=
  if 0 < ouCtsSecantEnv a α L w then ouCtsMixExpPDF a α w / ouCtsSecantEnv a α L w else 0

/-- Definitional unfolding of `ouCtsAcceptRatio`. -/
theorem ouCtsAcceptRatio_def (a α : ℝ) (L : ℕ) (w : ℝ) : ouCtsAcceptRatio a α L w =
    if 0 < ouCtsSecantEnv a α L w then ouCtsMixExpPDF a α w / ouCtsSecantEnv a α L w else 0 := rfl

/-- Measurability of `ouCtsSecantEnv`. -/
@[fun_prop]
theorem measurable_ouCtsSecantEnv (a α : ℝ) (L : ℕ) : Measurable (ouCtsSecantEnv a α L) := by
  rw [show ouCtsSecantEnv a α L = fun w ↦ ∑ ℓ ∈ Finset.range L, (ouCtsGridInterval L ℓ).indicator
      (secantLine (ouCtsMixExpPDF a α) ((ℓ : ℝ) / L) (((ℓ : ℝ) + 1) / L)) w from
    funext (ouCtsSecantEnv_def a α L)]
  exact Finset.measurable_sum _ fun ℓ _ ↦ (continuous_secantLine _ _ _).measurable.indicator
    (measurableSet_ouCtsGridInterval L ℓ)

/-- Measurability of `ouCtsAcceptRatio`. -/
@[fun_prop]
theorem measurable_ouCtsAcceptRatio (a α : ℝ) (L : ℕ) : Measurable (ouCtsAcceptRatio a α L) := by
  rw [show ouCtsAcceptRatio a α L = fun w ↦ if 0 < ouCtsSecantEnv a α L w then
      ouCtsMixExpPDF a α w / ouCtsSecantEnv a α L w else 0 from funext (ouCtsAcceptRatio_def a α L)]
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_ouCtsSecantEnv a α L))
    ((measurable_ouCtsMixExpPDF a α).div (measurable_ouCtsSecantEnv a α L)) measurable_const

private lemma grid_mem_Icc {L ℓ : ℕ} (hL : 0 < L) (hℓ : ℓ ≤ L) : ((ℓ : ℝ) / L) ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (Nat.cast_nonneg ℓ) (Nat.cast_nonneg L),
    (div_le_one (Nat.cast_pos.mpr hL)).mpr (by exact_mod_cast hℓ)⟩

private lemma grid_succ_mem_Icc {L ℓ : ℕ} (hL : 0 < L) (hℓ : ℓ < L) :
    (((ℓ : ℝ) + 1) / L) ∈ Icc (0 : ℝ) 1 := by
  simpa [Nat.cast_add, Nat.cast_one] using grid_mem_Icc hL hℓ

private lemma ouCtsSecantEnv_of_mem_grid {a α : ℝ} {L ℓ : ℕ} (hℓ : ℓ < L) {w : ℝ}
    (hw : w ∈ ouCtsGridInterval L ℓ) : ouCtsSecantEnv a α L w =
    secantLine (ouCtsMixExpPDF a α) ((ℓ : ℝ) / L) (((ℓ : ℝ) + 1) / L) w := by
  rw [ouCtsSecantEnv_def, Finset.sum_eq_single ℓ]
  · rw [indicator_of_mem hw]
  · intro ℓ' hℓ' hne; refine indicator_of_notMem (f := _) (fun hw' ↦ ?_)
    have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hℓ)
    rw [Finset.mem_range] at hℓ'
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · rw [ouCtsGridInterval_def, ite_eq_right (by omega)] at hw'
      linarith [hw'.2, (ouCtsGridInterval_subset_Icc_sub hw).1,
        div_le_div_of_nonneg_right (by exact_mod_cast hlt : ((ℓ' : ℝ) + 1) ≤ ℓ) hL.le]
    · rw [ouCtsGridInterval_def, ite_eq_right (by omega)] at hw
      linarith [hw.2, (ouCtsGridInterval_subset_Icc_sub hw').1,
        div_le_div_of_nonneg_right (by exact_mod_cast hlt : ((ℓ : ℝ) + 1) ≤ ℓ') hL.le]
  · intro hmem; exact (hmem (Finset.mem_range.mpr hℓ)).elim

private lemma ouCtsSecantEnv_of_notMem {a α : ℝ} {L : ℕ} {w : ℝ} (hw : w ∉ Icc (0 : ℝ) 1) :
    ouCtsSecantEnv a α L w = 0 := by
  rw [ouCtsSecantEnv_def]; exact Finset.sum_eq_zero fun ℓ hℓ ↦ indicator_of_notMem (f := _)
    fun h ↦ hw (ouCtsGridInterval_subset_Icc (Finset.mem_range.mp hℓ) h)

private lemma ouCtsSecantEnv_nonneg {a α : ℝ} {L : ℕ} (ha₀ : 0 < a) (ha₁ : a < 1) (hα₀ : 0 < α)
    (hL : 0 < L) (w : ℝ) : 0 ≤ ouCtsSecantEnv a α L w := by
  by_cases hw : w ∈ Icc (0 : ℝ) 1
  · obtain ⟨ℓ, hℓ, hwℓ⟩ := exists_mem_ouCtsGridInterval hL hw
    rw [ouCtsSecantEnv_of_mem_grid (Finset.mem_range.mp hℓ) hwℓ]
    have huv : (ℓ : ℝ) / L < ((ℓ : ℝ) + 1) / L :=
      div_lt_div_of_pos_right (by linarith) (Nat.cast_pos.mpr hL)
    have hvu : 0 < ((ℓ : ℝ) + 1) / L - (ℓ : ℝ) / L := sub_pos.mpr huv
    have hsub := ouCtsGridInterval_subset_Icc_sub hwℓ; rw [secantLine_eq_combo huv.ne]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ((div_le_one hvu).mpr (sub_le_sub_right hsub.2 _)))
      (ouCtsMixExpPDF_nonneg ha₀ ha₁ hα₀ _)) (mul_nonneg (div_nonneg (sub_nonneg.mpr hsub.1)
        hvu.le) (ouCtsMixExpPDF_nonneg ha₀ ha₁ hα₀ _))
  · rw [ouCtsSecantEnv_of_notMem hw]

/-- Domination $f_W(w) \le g_L(w)$ on $[0, 1]$ by convexity of $f_W$. -/
theorem ouCtsMixExpPDF_le_ouCtsSecantEnv {a α w : ℝ} {L : ℕ} (ha₀ : 0 < a) (ha₁ : a < 1)
    (hα₀ : 0 < α) (hL : 0 < L) (hw : w ∈ Icc 0 1) :
    ouCtsMixExpPDF a α w ≤ ouCtsSecantEnv a α L w := by
  obtain ⟨ℓ, hℓ, hwℓ⟩ := exists_mem_ouCtsGridInterval hL hw
  rw [Finset.mem_range] at hℓ; rw [ouCtsSecantEnv_of_mem_grid hℓ hwℓ]
  exact le_secantLine_of_convexOn (convexOn_ouCtsMixExpPDF ha₀ ha₁ hα₀)
    (grid_mem_Icc hL hℓ.le) (grid_succ_mem_Icc hL hℓ)
    (div_lt_div_of_pos_right (by linarith) (Nat.cast_pos.mpr hL))
    (ouCtsGridInterval_subset_Icc_sub hwℓ)

private lemma ouCtsMixExpPDF_le_ouCtsSecantEnv_univ {a α : ℝ} {L : ℕ} (ha₀ : 0 < a) (ha₁ : a < 1)
    (hα₀ : 0 < α) (hL : 0 < L) (w : ℝ) :
    ouCtsMixExpPDF a α w ≤ ouCtsSecantEnv a α L w := by
  by_cases hw : w ∈ Icc (0 : ℝ) 1
  · exact ouCtsMixExpPDF_le_ouCtsSecantEnv ha₀ ha₁ hα₀ hL hw
  · rw [ouCtsMixExpPDF_of_notMem hw, ouCtsSecantEnv_of_notMem hw]

/-- Integrated area $\int_{[0, 1]} g_L(w)\,\mathrm{d}w = G_L(a, \alpha)$. -/
theorem integral_ouCtsSecantEnv (a α : ℝ) (L : ℕ) :
    ∫ w in Icc (0 : ℝ) 1, ouCtsSecantEnv a α L w = ouCtsSecantArea a α L := by
  simp_rw [ouCtsSecantEnv_def]
  rw [integral_Icc_sum_ouCtsGridInterval L _ (fun ℓ ↦ continuous_secantLine _ _ _),
    ouCtsSecantArea_def]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by
    rw [intervalIntegral_secantLine, show ((ℓ : ℝ) + 1) / L - (ℓ : ℝ) / L = 1 / (L : ℝ) by ring]

private lemma integrable_ouCtsSecantEnv (a α : ℝ) (L : ℕ) :
    Integrable (ouCtsSecantEnv a α L) volume := by
  rw [show ouCtsSecantEnv a α L = fun w ↦ ∑ ℓ ∈ Finset.range L, (ouCtsGridInterval L ℓ).indicator
      (secantLine (ouCtsMixExpPDF a α) ((ℓ : ℝ) / L) (((ℓ : ℝ) + 1) / L)) w from
    funext (ouCtsSecantEnv_def a α L)]
  exact integrable_finsetSum (Finset.range L) fun ℓ _ ↦
    ((continuous_secantLine _ _ _).continuousOn.integrableOn_Icc.mono_set
      ouCtsGridInterval_subset_Icc_sub).integrable_indicator (measurableSet_ouCtsGridInterval L ℓ)

private lemma integral_ouCtsSecantEnv_univ (a α : ℝ) (L : ℕ) :
    ∫ w : ℝ, ouCtsSecantEnv a α L w = ouCtsSecantArea a α L := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun w hw ↦ ouCtsSecantEnv_of_notMem hw), integral_ouCtsSecantEnv]

/-- Lower bound $1 \le G_L(a, \alpha)$ for all $L > 0$. -/
theorem one_le_ouCtsSecantArea {a α : ℝ} {L : ℕ} (ha₀ : 0 < a) (ha₁ : a < 1) (hα₀ : 0 < α)
    (hL : 0 < L) : 1 ≤ ouCtsSecantArea a α L := by
  rw [← integral_ouCtsMixExpPDF_eq_one ha₀ ha₁ hα₀, ← integral_ouCtsSecantEnv_univ]
  exact integral_mono (integrable_ouCtsMixExpPDF a α) (integrable_ouCtsSecantEnv a α L)
    (ouCtsMixExpPDF_le_ouCtsSecantEnv_univ ha₀ ha₁ hα₀ hL)

/-- Strict positivity $0 < G_L(a, \alpha)$ for all $L > 0$. -/
theorem ouCtsSecantArea_pos {a α : ℝ} {L : ℕ} (ha₀ : 0 < a) (ha₁ : a < 1) (hα₀ : 0 < α)
    (hL : 0 < L) : 0 < ouCtsSecantArea a α L :=
  zero_lt_one.trans_le (one_le_ouCtsSecantArea ha₀ ha₁ hα₀ hL)

/-- Convergence of the trapezoidal envelope area $G_L(a, \alpha) \to 1$ as $L \to \infty$. -/
theorem tendsto_ouCtsSecantArea_atTop {a α : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (hα₀ : 0 < α) :
    Tendsto (fun L : ℕ ↦ ouCtsSecantArea a α L) atTop (𝓝 1) := by
  have hupper : ∀ L : ℕ, 1 ≤ L →
      ouCtsSecantArea a α L ≤ 1 + ouCtsMixExpPDF a α 1 / (2 * (L : ℝ)) := by
    intro L hL; have hL0 : 0 < L := hL; have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL0
    let Lsum : ℝ := ∑ ℓ ∈ Finset.range L, ouCtsMixExpPDF a α ((ℓ : ℝ) / L) * (1 / (L : ℝ))
    let Rsum : ℝ := ∑ ℓ ∈ Finset.range L, ouCtsMixExpPDF a α (((ℓ : ℝ) + 1) / L) * (1 / (L : ℝ))
    have hLsum_le : Lsum ≤ 1 := by
      have hsum := intervalIntegral.sum_integral_adjacent_intervals (n := L)
        (a := fun k : ℕ ↦ (k : ℝ) / L)
        (fun _ _ ↦ (integrable_ouCtsMixExpPDF a α).intervalIntegrable)
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_div, div_self hL_pos.ne'] at hsum
      rw [← show ∑ ℓ ∈ Finset.range L, ∫ w in ((ℓ : ℝ) / L)..(((ℓ : ℝ) + 1) / L),
          ouCtsMixExpPDF a α w = 1 by
        rw [hsum, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
          setIntegral_eq_integral_of_forall_compl_eq_zero (fun w hw ↦ ouCtsMixExpPDF_of_notMem hw)]
        exact integral_ouCtsMixExpPDF_eq_one ha₀ ha₁ hα₀]
      refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_; rw [Finset.mem_range] at hℓ
      have hi := intervalIntegral.integral_mono_on
        (div_le_div_of_nonneg_right (by linarith) hL_pos.le)
        intervalIntegrable_const (integrable_ouCtsMixExpPDF a α).intervalIntegrable
        fun w hw ↦ (strictMonoOn_ouCtsMixExpPDF ha₀ ha₁ hα₀).monotoneOn
          (grid_mem_Icc hL0 hℓ.le)
          ⟨(grid_mem_Icc hL0 hℓ.le).1.trans hw.1, hw.2.trans (grid_succ_mem_Icc hL0 hℓ).2⟩ hw.1
      rwa [intervalIntegral.integral_const, smul_eq_mul,
        show ((ℓ : ℝ) + 1) / L - (ℓ : ℝ) / L = 1 / (L : ℝ) by ring, mul_comm] at hi
    have hfac : Rsum - Lsum = (∑ ℓ ∈ Finset.range L,
        (ouCtsMixExpPDF a α (((ℓ + 1 : ℕ) : ℝ) / L) - ouCtsMixExpPDF a α ((ℓ : ℝ) / L))) *
          (1 / (L : ℝ)) := by
      dsimp [Rsum, Lsum]; rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by simp only [Nat.cast_add, Nat.cast_one]; ring
    have htele : Rsum - Lsum = ouCtsMixExpPDF a α 1 / (L : ℝ) := by
      rw [hfac, Finset.sum_range_sub (fun ℓ : ℕ ↦ ouCtsMixExpPDF a α ((ℓ : ℝ) / L)) L,
        Nat.cast_zero, zero_div, div_self hL_pos.ne', ouCtsMixExpPDF_zero, sub_zero]; ring
    have harea : ouCtsSecantArea a α L = (Lsum + Rsum) / 2 := by
      rw [ouCtsSecantArea_def]; dsimp [Lsum, Rsum]; rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
    linarith [harea, hLsum_le, htele,
      show ouCtsMixExpPDF a α 1 / (L : ℝ) / 2 = ouCtsMixExpPDF a α 1 / (2 * (L : ℝ)) by ring]
  have hzero : Tendsto (fun L : ℕ ↦ ouCtsMixExpPDF a α 1 / (2 * (L : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.div_atTop
      (tendsto_const_nhds.pos_mul_atTop (zero_lt_two : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using tendsto_const_nhds.add hzero)
    (eventually_atTop.mpr ⟨1, fun _ hL ↦ one_le_ouCtsSecantArea ha₀ ha₁ hα₀ hL⟩)
    (eventually_atTop.mpr ⟨1, hupper⟩)

/-- For $0 < a < 1$, $\alpha > 0$, and $L > 0$, `ouCtsSecantProposal` is a probability measure. -/
theorem isProbabilityMeasure_ouCtsSecantProposal {a α : ℝ} {L : ℕ} (ha₀ : 0 < a) (ha₁ : a < 1)
    (hα₀ : 0 < α) (hL : 0 < L) : IsProbabilityMeasure (ouCtsSecantProposal a α L) := ⟨by
  have hG := ouCtsSecantArea_pos ha₀ ha₁ hα₀ hL
  rw [ouCtsSecantProposal_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((integrable_ouCtsSecantEnv a α L).div_const _)
      (ae_of_all _ fun w ↦ div_nonneg (ouCtsSecantEnv_nonneg ha₀ ha₁ hα₀ hL w) hG.le),
    integral_div, integral_ouCtsSecantEnv_univ, div_self hG.ne', ENNReal.ofReal_one]⟩

/-- Envelope validity: $M = 1$ is an a.e. envelope for `ouCtsAcceptRatio` under
`ouCtsSecantProposal`. -/
theorem isAERejectionEnvelope_ouCtsSecant {a α : ℝ} {L : ℕ} (ha₀ : 0 < a) (ha₁ : a < 1)
    (hα₀ : 0 < α) (hL : 0 < L) :
    IsAERejectionEnvelope (ouCtsSecantProposal a α L) (ouCtsAcceptRatio a α L) 1 := by
  refine ⟨zero_lt_one, ae_of_all _ fun w ↦ ?_⟩
  rw [ouCtsAcceptRatio_def]; split_ifs with hg
  · rw [abs_of_nonneg (div_nonneg (ouCtsMixExpPDF_nonneg ha₀ ha₁ hα₀ w) hg.le), div_le_one hg]
    exact ouCtsMixExpPDF_le_ouCtsSecantEnv_univ ha₀ ha₁ hα₀ hL w
  · simp

private lemma mul_ouCtsAcceptRatio_eq {a α : ℝ} {L : ℕ} (ha₀ : 0 < a) (ha₁ : a < 1)
    (hα₀ : 0 < α) (hL : 0 < L) (w : ℝ) :
    ouCtsSecantEnv a α L w * |ouCtsAcceptRatio a α L w| = ouCtsMixExpPDF a α w := by
  have hf0 := ouCtsMixExpPDF_nonneg ha₀ ha₁ hα₀ w
  have hg0 := ouCtsSecantEnv_nonneg ha₀ ha₁ hα₀ hL w
  have hfg := ouCtsMixExpPDF_le_ouCtsSecantEnv_univ ha₀ ha₁ hα₀ hL w
  rw [ouCtsAcceptRatio_def]; split_ifs with hg
  · rw [abs_of_nonneg (div_nonneg hf0 hg.le), mul_div_cancel₀ _ hg.ne']
  · have hgz : ouCtsSecantEnv a α L w = 0 := le_antisymm (not_lt.mp hg) hg0
    simp [hgz, le_antisymm (hfg.trans hgz.le) hf0]

/-- Exact acceptance probability $p_{\mathrm{acc}}(\nu_L, D_L, 1) = G_L(a, \alpha)^{-1}$. -/
theorem rejectionAcceptProb_ouCtsSecant {a α : ℝ} {L : ℕ} (ha₀ : 0 < a) (ha₁ : a < 1)
    (hα₀ : 0 < α) (hL : 0 < L) :
    rejectionAcceptProb (ouCtsSecantProposal a α L) (ouCtsAcceptRatio a α L) 1 =
      (ouCtsSecantArea a α L)⁻¹ := by
  have := isProbabilityMeasure_ouCtsSecantProposal ha₀ ha₁ hα₀ hL
  have hG := ouCtsSecantArea_pos ha₀ ha₁ hα₀ hL
  rw [rejectionAcceptProb_eq (measurable_ouCtsAcceptRatio a α L)
    (isAERejectionEnvelope_ouCtsSecant ha₀ ha₁ hα₀ hL), inv_one, one_mul,
    ouCtsSecantProposal_def, TauCeti.Probability.integral_withDensity_ofReal
      ((measurable_ouCtsSecantEnv a α L).div_const _).aemeasurable
      (ae_of_all _ fun w ↦ div_nonneg (ouCtsSecantEnv_nonneg ha₀ ha₁ hα₀ hL w) hG.le)]
  simp_rw [smul_eq_mul, div_mul_eq_mul_div, mul_ouCtsAcceptRatio_eq ha₀ ha₁ hα₀ hL,
    integral_div, integral_ouCtsMixExpPDF_eq_one ha₀ ha₁ hα₀, one_div]

/-- Exact von Neumann accepted law on $[0, 1]$:
$\mathcal{L}_{\mathrm{acc}}(\nu_L, D_L, 1) = \mathrm{ouCtsMixExpMeasure}(a, \alpha)$. -/
theorem rejectionAcceptedLaw_ouCtsSecant {a α : ℝ} {L : ℕ} (ha₀ : 0 < a) (ha₁ : a < 1)
    (hα₀ : 0 < α) (hL : 0 < L) :
    rejectionAcceptedLaw (ouCtsSecantProposal a α L) (ouCtsAcceptRatio a α L) 1 =
      ouCtsMixExpMeasure a α := by
  have hG := ouCtsSecantArea_pos ha₀ ha₁ hα₀ hL
  have hmeasD := measurable_ouCtsAcceptRatio a α L
  have hmeasP : Measurable fun w ↦
      ENNReal.ofReal (ouCtsSecantEnv a α L w / ouCtsSecantArea a α L) :=
    ((measurable_ouCtsSecantEnv a α L).div_const _).ennreal_ofReal
  have hmeasAbs : Measurable fun w ↦ ENNReal.ofReal |ouCtsAcceptRatio a α L w| :=
    (continuous_abs.measurable.comp hmeasD).ennreal_ofReal
  rw [rejectionAcceptedLaw_eq_rejectionTargetMeasure hmeasD
    (isAERejectionEnvelope_ouCtsSecant ha₀ ha₁ hα₀ hL)]
  have hset : ∀ {s : Set ℝ}, MeasurableSet s →
      ∫⁻ w in s, ENNReal.ofReal |ouCtsAcceptRatio a α L w| ∂(ouCtsSecantProposal a α L) =
        ENNReal.ofReal (ouCtsSecantArea a α L)⁻¹ * ouCtsMixExpMeasure a α s := fun {s} hs ↦ by
    rw [ouCtsSecantProposal_def, setLIntegral_withDensity_eq_setLIntegral_mul _ hmeasP hmeasAbs hs,
      ouCtsMixExpMeasure_def, withDensity_apply _ hs,
      ← lintegral_const_mul _ (measurable_ouCtsMixExpPDF a α).ennreal_ofReal]
    refine setLIntegral_congr_fun hs fun w _ ↦ ?_; simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (div_nonneg (ouCtsSecantEnv_nonneg ha₀ ha₁ hα₀ hL w) hG.le),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hG.le)]
    congr 1; rw [div_mul_eq_mul_div, mul_ouCtsAcceptRatio_eq ha₀ ha₁ hα₀ hL w, div_eq_inv_mul]
  have huniv : ∫⁻ w, ENNReal.ofReal |ouCtsAcceptRatio a α L w| ∂(ouCtsSecantProposal a α L) =
      ENNReal.ofReal (ouCtsSecantArea a α L)⁻¹ := by
    have := isProbabilityMeasure_ouCtsMixExpMeasure ha₀ ha₁ hα₀
    rw [← setLIntegral_univ, hset MeasurableSet.univ, measure_univ, mul_one]
  ext s hs
  rw [rejectionTargetMeasure_apply _ _ hs, huniv, hset hs, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (inv_pos.mpr hG)).ne' ENNReal.ofReal_ne_top,
    one_mul]

/-- Exact rate-mixture recovery: pushing $\mathcal{L}_{\mathrm{acc}}(\nu_L, D_L, 1)$ forward by
$w \mapsto a^{-w}$ yields `ouCtsMixRateMeasure`. -/
theorem map_rejectionAcceptedLaw_ouCtsSecant {a α : ℝ} {L : ℕ} (ha₀ : 0 < a) (ha₁ : a < 1)
    (hα₀ : 0 < α) (hL : 0 < L) :
    (rejectionAcceptedLaw (ouCtsSecantProposal a α L) (ouCtsAcceptRatio a α L) 1).map
        (fun w ↦ a ^ (-w)) = ouCtsMixRateMeasure a α := by
  rw [rejectionAcceptedLaw_ouCtsSecant ha₀ ha₁ hα₀ hL]
  exact map_ouCtsMixExpMeasure_eq_ouCtsMixRateMeasure ha₀ ha₁ hα₀

end PiecewiseSecantRejection

section DiscrepancyCounterexamples

/-- Printed piecewise-linear formula in Section 6.2 omitting $-u$:
$\frac{f(v) - f(u)}{v - u} w + f(u)$. -/
def printedPiecewiseLin (f : ℝ → ℝ) (u v w : ℝ) : ℝ := ((f v - f u) / (v - u)) * w + f u

/-- Definitional unfolding of `printedPiecewiseLin`. -/
theorem printedPiecewiseLin_def (f : ℝ → ℝ) (u v w : ℝ) :
    printedPiecewiseLin f u v w = ((f v - f u) / (v - u)) * w + f u := rfl

/-- Evaluation of `printedPiecewiseLin`. -/
@[simp, grind =]
theorem printedPiecewiseLin_apply (f : ℝ → ℝ) (u v w : ℝ) :
    printedPiecewiseLin f u v w = ((f v - f u) / (v - u)) * w + f u := rfl

/-- Printed piecewise-linear envelope formed from `printedPiecewiseLin`. -/
def printedSecantEnv (a α : ℝ) (L : ℕ) (w : ℝ) : ℝ := ∑ ℓ ∈ Finset.range L,
  (ouCtsGridInterval L ℓ).indicator
    (printedPiecewiseLin (ouCtsMixExpPDF a α) ((ℓ : ℝ) / L) (((ℓ : ℝ) + 1) / L)) w

/-- Definitional unfolding of `printedSecantEnv`. -/
theorem printedSecantEnv_def (a α : ℝ) (L : ℕ) (w : ℝ) : printedSecantEnv a α L w =
    ∑ ℓ ∈ Finset.range L, (ouCtsGridInterval L ℓ).indicator
      (printedPiecewiseLin (ouCtsMixExpPDF a α) ((ℓ : ℝ) / L) (((ℓ : ℝ) + 1) / L)) w := rfl

/-- Integrated area $G_L^{\mathrm{printed}}$ of the printed piecewise-linear envelope on
$[0, 1]$. -/
def printedSecantArea (a α : ℝ) (L : ℕ) : ℝ :=
  ∑ ℓ ∈ Finset.range L, ∫ w in ((ℓ : ℝ) / L)..(((ℓ : ℝ) + 1) / L),
    printedPiecewiseLin (ouCtsMixExpPDF a α) ((ℓ : ℝ) / L) (((ℓ : ℝ) + 1) / L) w

/-- Definitional unfolding of `printedSecantArea`. -/
theorem printedSecantArea_def (a α : ℝ) (L : ℕ) :
    printedSecantArea a α L = ∑ ℓ ∈ Finset.range L, ∫ w in ((ℓ : ℝ) / L)..(((ℓ : ℝ) + 1) / L),
      printedPiecewiseLin (ouCtsMixExpPDF a α) ((ℓ : ℝ) / L) (((ℓ : ℝ) + 1) / L) w := rfl

/-- Integral identity $\int_{[0, 1]} g_L^{\mathrm{printed}}(w)\,\mathrm{d}w =
G_L^{\mathrm{printed}}$. -/
theorem integral_printedSecantEnv (a α : ℝ) (L : ℕ) :
    ∫ w in Icc (0 : ℝ) 1, printedSecantEnv a α L w = printedSecantArea a α L := by
  have hcont : ∀ ℓ : ℕ, Continuous (printedPiecewiseLin (ouCtsMixExpPDF a α) ((ℓ : ℝ) / L)
      (((ℓ : ℝ) + 1) / L)) := fun ℓ ↦ by
    rw [show printedPiecewiseLin (ouCtsMixExpPDF a α) ((ℓ : ℝ) / L) (((ℓ : ℝ) + 1) / L) = fun w ↦
      ((ouCtsMixExpPDF a α (((ℓ : ℝ) + 1) / L) - ouCtsMixExpPDF a α ((ℓ : ℝ) / L)) /
        ((((ℓ : ℝ) + 1) / L) - ((ℓ : ℝ) / L))) * w + ouCtsMixExpPDF a α ((ℓ : ℝ) / L)
      from funext (printedPiecewiseLin_def _ _ _)]; fun_prop
  simp_rw [printedSecantEnv_def, printedSecantArea_def]
  exact integral_Icc_sum_ouCtsGridInterval L _ hcont

/-- Exact difference between `printedSecantArea` and `ouCtsSecantArea` for $L > 0$. -/
theorem printedSecantArea_eq_ouCtsSecantArea_add (a α : ℝ) {L : ℕ} (hL : 0 < L) :
    printedSecantArea a α L = ouCtsSecantArea a α L + ∑ ℓ ∈ Finset.range L,
      ((ℓ : ℝ) / L) * (ouCtsMixExpPDF a α (((ℓ : ℝ) + 1) / L) -
        ouCtsMixExpPDF a α ((ℓ : ℝ) / L)) := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  rw [printedSecantArea_def, ouCtsSecantArea_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  let u : ℝ := (ℓ : ℝ) / L; let v : ℝ := ((ℓ : ℝ) + 1) / L
  have hdiff : v - u = 1 / (L : ℝ) := by dsimp [u, v]; ring
  let c : ℝ := ((ouCtsMixExpPDF a α v - ouCtsMixExpPDF a α u) / (v - u)) * u
  have hfun : (fun w ↦ printedPiecewiseLin (ouCtsMixExpPDF a α) u v w) =
      fun w ↦ secantLine (ouCtsMixExpPDF a α) u v w + c := by
    ext w; simp only [printedPiecewiseLin_def, secantLine_def, c]; ring
  have hint1 : IntervalIntegrable (secantLine (ouCtsMixExpPDF a α) u v) volume u v :=
    (continuous_secantLine (ouCtsMixExpPDF a α) u v).continuousOn.intervalIntegrable
  have hint2 : IntervalIntegrable (fun _ : ℝ ↦ c) volume u v :=
    continuousOn_const.intervalIntegrable
  rw [hfun, intervalIntegral.integral_add hint1 hint2, intervalIntegral_secantLine,
    intervalIntegral.integral_const, smul_eq_mul, hdiff]
  dsimp [c, u, v]; rw [hdiff]; field_simp [hL_pos.ne']

/-- Closed form $G_L^{\mathrm{printed}} = f_W(1)\bigl(1 - \frac{1}{2L}\bigr)$ for all $L > 0$. -/
theorem printedSecantArea_eq (a α : ℝ) {L : ℕ} (hL : 0 < L) :
    printedSecantArea a α L = ouCtsMixExpPDF a α 1 * (1 - 1 / (2 * (L : ℝ))) := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  rw [printedSecantArea_eq_ouCtsSecantArea_add a α hL, ouCtsSecantArea_def]
  let f := fun k : ℕ ↦ ouCtsMixExpPDF a α ((k : ℝ) / L)
  have hfL : f L = ouCtsMixExpPDF a α 1 := by simp [f, div_self hL_pos.ne']
  have htele : ∑ ℓ ∈ Finset.range L, ((ℓ : ℝ) * (f (ℓ + 1) - f ℓ)) =
      (∑ ℓ ∈ Finset.range L, (((ℓ + 1 : ℕ) : ℝ) * f (ℓ + 1) - (ℓ : ℝ) * f ℓ)) -
        ∑ ℓ ∈ Finset.range L, f (ℓ + 1) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun ℓ _ ↦ by push_cast; ring
  have h1 : ∑ ℓ ∈ Finset.range L, ((ℓ : ℝ) / L) *
      (ouCtsMixExpPDF a α (((ℓ : ℝ) + 1) / L) - ouCtsMixExpPDF a α ((ℓ : ℝ) / L)) =
      (∑ ℓ ∈ Finset.range L, (ℓ : ℝ) * (f (ℓ + 1) - f ℓ)) / (L : ℝ) := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun ℓ _ ↦ by
      simp only [f, Nat.cast_add, Nat.cast_one]; ring
  rw [h1, htele, Finset.sum_range_sub (fun k : ℕ ↦ (k : ℝ) * f k) L, Nat.cast_zero, zero_mul,
    sub_zero, hfL, sub_div, mul_div_cancel_left₀ _ hL_pos.ne']
  have htrap : ∑ ℓ ∈ Finset.range L, ((ouCtsMixExpPDF a α ((ℓ : ℝ) / L) +
      ouCtsMixExpPDF a α (((ℓ : ℝ) + 1) / L)) / 2) * (1 / (L : ℝ)) =
      ((∑ ℓ ∈ Finset.range L, f ℓ) + (∑ ℓ ∈ Finset.range L, f (ℓ + 1))) / (2 * (L : ℝ)) := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by simp only [f, Nat.cast_add, Nat.cast_one]; ring
  have hsub_sum : (∑ ℓ ∈ Finset.range L, f (ℓ + 1)) - ∑ ℓ ∈ Finset.range L, f ℓ =
      ouCtsMixExpPDF a α 1 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_range_sub f L, hfL]; simp [f]
  rw [htrap, show ((∑ ℓ ∈ Finset.range L, f ℓ) + (∑ ℓ ∈ Finset.range L, f (ℓ + 1))) /
      (2 * (L : ℝ)) + (ouCtsMixExpPDF a α 1 - (∑ ℓ ∈ Finset.range L, f (ℓ + 1)) / (L : ℝ)) =
      ouCtsMixExpPDF a α 1 - ((∑ ℓ ∈ Finset.range L, f (ℓ + 1)) -
        ∑ ℓ ∈ Finset.range L, f ℓ) / (2 * (L : ℝ)) by field_simp [hL_pos.ne']; ring, hsub_sum]
  ring

/-- For every $0 < a < 1$, $\alpha > 0$, and $L \ge 2$, the printed area differs strictly from
`ouCtsSecantArea`. -/
theorem printedSecantArea_ne_ouCtsSecantArea {a α : ℝ} {L : ℕ} (ha₀ : 0 < a) (ha₁ : a < 1)
    (hα₀ : 0 < α) (hL : 2 ≤ L) :
    printedSecantArea a α L ≠ ouCtsSecantArea a α L := by
  have hL0 : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL0
  have hmono := strictMonoOn_ouCtsMixExpPDF ha₀ ha₁ hα₀
  have hpos_term : ∀ ℓ ∈ Finset.range L, 0 ≤ ((ℓ : ℝ) / L) *
      (ouCtsMixExpPDF a α (((ℓ : ℝ) + 1) / L) - ouCtsMixExpPDF a α ((ℓ : ℝ) / L)) := by
    intro ℓ hℓ; rw [Finset.mem_range] at hℓ
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg ℓ) hL_pos.le) (sub_nonneg.mpr
      (hmono (grid_mem_Icc hL0 hℓ.le) (grid_succ_mem_Icc hL0 hℓ)
        (div_lt_div_of_pos_right (by linarith) hL_pos)).le)
  have hterm1 : 0 < ((1 : ℝ) / L) * (ouCtsMixExpPDF a α (((1 : ℝ) + 1) / L) -
      ouCtsMixExpPDF a α ((1 : ℝ) / L)) := by
    refine mul_pos (div_pos one_pos hL_pos) (sub_pos.mpr ?_)
    have h1_lt : 1 < L := lt_of_lt_of_le (by norm_num) hL
    simpa only [Nat.cast_one] using hmono (grid_mem_Icc hL0 h1_lt.le)
      (grid_succ_mem_Icc hL0 h1_lt) (div_lt_div_of_pos_right (by linarith) hL_pos)
  have hsum_pos := Finset.sum_pos' hpos_term ⟨1, Finset.mem_range.mpr hL, by simpa using hterm1⟩
  rw [printedSecantArea_eq_ouCtsSecantArea_add a α hL0]; linarith

/-- Limit of the printed area $G_L^{\mathrm{printed}} \to f_W(1) > 2$ as $L \to \infty$. -/
theorem tendsto_printedSecantArea_atTop (a α : ℝ) :
    Tendsto (fun L : ℕ ↦ printedSecantArea a α L) atTop (𝓝 (ouCtsMixExpPDF a α 1)) := by
  have hzero : Tendsto (fun L : ℕ ↦ 1 / (2 * (L : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_const_nhds.pos_mul_atTop (zero_lt_two : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun L : ℕ ↦ ouCtsMixExpPDF a α 1 * (1 - 1 / (2 * (L : ℝ))))
      atTop (𝓝 (ouCtsMixExpPDF a α 1)) := by
    convert (tendsto_const_nhds (x := ouCtsMixExpPDF a α 1)).mul
      (tendsto_const_nhds.sub hzero) using 1; simp
  exact hlim.congr' (eventually_atTop.mpr ⟨1, fun _ hL ↦ (printedSecantArea_eq a α hL).symm⟩)

/-- Non-convergence counterexample: for every $0 < a < 1$ and $\alpha > 0$, the printed area
$G_L^{\mathrm{printed}}$ fails to converge to $1$ as $L \to \infty$. -/
theorem not_tendsto_printedSecantArea_one {a α : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (hα₀ : 0 < α) :
    ¬ Tendsto (fun L : ℕ ↦ printedSecantArea a α L) atTop (𝓝 1) := by
  intro h1; have heq := tendsto_nhds_unique (tendsto_printedSecantArea_atTop a α) h1
  have hgt : 2 < ouCtsMixExpPDF a α 1 := by
    rw [ouCtsMixExpPDF_one_eq ha₀]; linarith [one_lt_ouCtsLinearEnvConst ha₀ ha₁ hα₀]
  linarith

/-- Concrete printed discrepancy at $a = e^{-2}$, $\alpha = 1/2$: $G_L^{\mathrm{printed}} \ge 3/2$
for all $L \ge 2$. -/
theorem printedSecantArea_exp_neg_two_half_ge {L : ℕ} (hL : 2 ≤ L) :
    3 / 2 ≤ printedSecantArea (Real.exp (-2)) (1 / 2) L := by
  have ha₀ : 0 < Real.exp (-2) := Real.exp_pos (-2)
  have ha₁ : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hgt : 2 < ouCtsMixExpPDF (Real.exp (-2)) (1 / 2) 1 := by
    rw [ouCtsMixExpPDF_one_eq ha₀]
    linarith [one_lt_ouCtsLinearEnvConst (α := 1 / 2) ha₀ ha₁ (by norm_num)]
  have hL_ge : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hfac : (3 : ℝ) / 4 ≤ 1 - 1 / (2 * (L : ℝ)) := by
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) (by linarith : (4 : ℝ) ≤ 2 * L)]
  rw [printedSecantArea_eq _ _ (lt_of_lt_of_le (by norm_num) hL)]; nlinarith

/-- Concrete inequality $G_2^{\mathrm{printed}} \ne G_2$ at $a = e^{-2}$, $\alpha = 1/2$. -/
theorem printedSecantArea_exp_neg_two_half_two_ne :
    printedSecantArea (Real.exp (-2)) (1 / 2) 2 ≠ ouCtsSecantArea (Real.exp (-2)) (1 / 2) 2 :=
  printedSecantArea_ne_ouCtsSecantArea (Real.exp_pos (-2))
    (Real.exp_lt_one_iff.mpr (by norm_num)) (by norm_num) le_rfl

/-- Algorithm 3 line 6 discrepancy: pushing `ouCtsMixExpMeasure` forward along
$y \mapsto a^{-\alpha y}$ (instead of $y \mapsto a^{-y}$) does not recover
`ouCtsMixRateMeasure` for any $0 < a, \alpha < 1$. -/
theorem map_wrong_rpow_ouCtsMixExpMeasure_ne {a α : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1)
    (hα₀ : 0 < α) (hα₁ : α < 1) :
    (ouCtsMixExpMeasure a α).map (fun y ↦ a ^ (-α * y)) ≠ ouCtsMixRateMeasure a α := by
  intro heq; let S : Set ℝ := Ioc (a ^ (-α)) (1 / a)
  have hlt : a ^ (-α) < 1 / a := by
    rw [one_div, ← Real.rpow_neg_one a]
    exact Real.rpow_lt_rpow_of_exponent_gt ha₀ ha₁ (by linarith)
  have hge1 : 1 ≤ a ^ (-α) := by
    rw [← Real.rpow_zero a]; exact Real.rpow_le_rpow_of_exponent_ge ha₀ ha₁.le (by linarith)
  have h_lhs : ((ouCtsMixExpMeasure a α).map (fun y ↦ a ^ (-α * y))) S = 0 := by
    rw [Measure.map_apply (by fun_prop) measurableSet_Ioc, ouCtsMixExpMeasure_def,
      withDensity_apply _ (measurableSet_Ioc.preimage (by fun_prop))]
    have hzero : ∀ y ∈ (fun y ↦ a ^ (-α * y)) ⁻¹' S,
        ENNReal.ofReal (ouCtsMixExpPDF a α y) = 0 := fun y hy ↦ by
      have hy_nmem : y ∉ Icc (0 : ℝ) 1 := fun hyIcc ↦ not_lt_of_ge
        (Real.rpow_le_rpow_of_exponent_ge ha₀ ha₁.le (by nlinarith [hyIcc.2])) hy.1
      rw [ouCtsMixExpPDF_of_notMem hy_nmem, ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun (measurableSet_Ioc.preimage (by fun_prop)) hzero, lintegral_zero]
  have h_rhs : 0 < ouCtsMixRateMeasure a α S := by
    rw [ouCtsMixRateMeasure_def, withDensity_apply _ measurableSet_Ioc,
      setLIntegral_pos_iff (measurable_ouCtsMixRatePDF a α).ennreal_ofReal]
    have hsub : S ⊆ Function.support (fun v ↦ ENNReal.ofReal (ouCtsMixRatePDF a α v)) ∩ S := by
      intro v hv; refine ⟨?_, hv⟩; have hv_gt1 : 1 < v := hge1.trans_lt hv.1
      have hpos : 0 < ouCtsMixRatePDF a α v := by
        rw [ouCtsMixRatePDF_of_mem ⟨hge1.trans hv.1.le, hv.2⟩]
        exact mul_pos (div_pos (mul_pos hα₀ (Real.rpow_pos_of_pos ha₀ α))
          (ouCtsMixRateDenom_pos ha₀ ha₁ hα₀))
          (div_pos (sub_pos.mpr (Real.one_lt_rpow hv_gt1 hα₀)) (zero_lt_one.trans hv_gt1))
      exact (ENNReal.ofReal_pos.mpr hpos).ne'
    refine lt_of_lt_of_le ?_ (measure_mono hsub); rw [Real.volume_Ioc, ENNReal.ofReal_pos]; linarith
  have hcongr := congrArg (fun μ : Measure ℝ ↦ μ S) heq; rw [h_lhs] at hcongr; exact h_rhs.ne hcongr

private lemma ouCtsAcceptRatio_nonneg {a α : ℝ} {L : ℕ} (ha₀ : 0 < a) (ha₁ : a < 1)
    (hα₀ : 0 < α) (w : ℝ) : 0 ≤ ouCtsAcceptRatio a α L w := by
  rw [ouCtsAcceptRatio_def]; split_ifs with hg
  · exact div_nonneg (ouCtsMixExpPDF_nonneg ha₀ ha₁ hα₀ w) hg.le
  · exact le_rfl

private lemma ouCtsAcceptRatio_le_one {a α : ℝ} {L : ℕ} (ha₀ : 0 < a) (ha₁ : a < 1)
    (hα₀ : 0 < α) (hL : 0 < L) (w : ℝ) : ouCtsAcceptRatio a α L w ≤ 1 := by
  rw [ouCtsAcceptRatio_def]; split_ifs with hg
  · exact (div_le_one hg).mpr (ouCtsMixExpPDF_le_ouCtsSecantEnv_univ ha₀ ha₁ hα₀ hL w)
  · exact zero_le_one

/-- Envelope validity for the inverted `while` acceptance rule $1 - D_L(w)$ of Algorithm 3
(`alg:mixture:rate`). -/
theorem isAERejectionEnvelope_invertedAcceptRatio {a α : ℝ} {L : ℕ} (ha₀ : 0 < a) (ha₁ : a < 1)
    (hα₀ : 0 < α) (hL : 0 < L) :
    IsAERejectionEnvelope (ouCtsSecantProposal a α L) (fun w ↦ 1 - ouCtsAcceptRatio a α L w) 1 :=
  ⟨zero_lt_one, ae_of_all _ fun w ↦ by
    have h0 := ouCtsAcceptRatio_nonneg ha₀ ha₁ hα₀ (L := L) w
    have h1 := ouCtsAcceptRatio_le_one ha₀ ha₁ hα₀ hL w
    rw [abs_of_nonneg (sub_nonneg.mpr h1)]; linarith⟩

/-- Acceptance probability under the inverted `while` condition `u ≤ f_W(y)/g_L(y)` equals
$1 - G_L(a, \alpha)^{-1}$. -/
theorem rejectionAcceptProb_inverted_eq {a α : ℝ} {L : ℕ} (ha₀ : 0 < a) (ha₁ : a < 1)
    (hα₀ : 0 < α) (hL : 0 < L) :
    rejectionAcceptProb (ouCtsSecantProposal a α L)
        (fun w ↦ 1 - ouCtsAcceptRatio a α L w) 1 =
      1 - (ouCtsSecantArea a α L)⁻¹ := by
  have := isProbabilityMeasure_ouCtsSecantProposal ha₀ ha₁ hα₀ hL
  have hmeasD := measurable_ouCtsAcceptRatio a α L
  have hmeasInv : Measurable fun w ↦ 1 - ouCtsAcceptRatio a α L w := measurable_const.sub hmeasD
  have hEnv := isAERejectionEnvelope_ouCtsSecant ha₀ ha₁ hα₀ hL
  have hEnvInv := isAERejectionEnvelope_invertedAcceptRatio ha₀ ha₁ hα₀ hL
  have hintD : Integrable (ouCtsAcceptRatio a α L) (ouCtsSecantProposal a α L) :=
    integrable_of_isAERejectionEnvelope hmeasD hEnv
  rw [rejectionAcceptProb_eq hmeasInv hEnvInv, inv_one, one_mul]
  have habs_inv : (fun w ↦ |1 - ouCtsAcceptRatio a α L w|) =
      fun w ↦ 1 - ouCtsAcceptRatio a α L w :=
    funext fun w ↦ abs_of_nonneg (sub_nonneg.mpr (ouCtsAcceptRatio_le_one ha₀ ha₁ hα₀ hL w))
  have habs_D : (fun w ↦ |ouCtsAcceptRatio a α L w|) = ouCtsAcceptRatio a α L :=
    funext fun w ↦ abs_of_nonneg (ouCtsAcceptRatio_nonneg ha₀ ha₁ hα₀ w)
  rw [habs_inv, integral_sub (integrable_const (1 : ℝ)) hintD, integral_const, smul_eq_mul,
    probReal_univ, one_mul, ← habs_D,
    ← one_mul (∫ w, |ouCtsAcceptRatio a α L w| ∂(ouCtsSecantProposal a α L)), ← inv_one,
    ← rejectionAcceptProb_eq hmeasD hEnv, rejectionAcceptProb_ouCtsSecant ha₀ ha₁ hα₀ hL]

/-- Under the inverted `while` condition of Algorithm 3, the acceptance probability vanishes as
$L \to \infty$. -/
theorem tendsto_rejectionAcceptProb_inverted_atTop {a α : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1)
    (hα₀ : 0 < α) :
    Tendsto (fun L : ℕ ↦ rejectionAcceptProb (ouCtsSecantProposal a α L)
      (fun w ↦ 1 - ouCtsAcceptRatio a α L w) 1) atTop (𝓝 0) := by
  have hlim : Tendsto (fun L : ℕ ↦ 1 - (ouCtsSecantArea a α L)⁻¹) atTop (𝓝 0) := by
    convert tendsto_const_nhds.sub
      ((tendsto_ouCtsSecantArea_atTop ha₀ ha₁ hα₀).inv₀ one_ne_zero) using 1
    simp
  exact hlim.congr'
    (eventually_atTop.mpr ⟨1, fun _ hL ↦ (rejectionAcceptProb_inverted_eq ha₀ ha₁ hα₀ hL).symm⟩)

private lemma mul_invertedAcceptRatio_eq {a α : ℝ} {L : ℕ} (ha₀ : 0 < a) (ha₁ : a < 1)
    (hα₀ : 0 < α) (hL : 0 < L) (w : ℝ) :
    ouCtsSecantEnv a α L w * |1 - ouCtsAcceptRatio a α L w| =
      ouCtsSecantEnv a α L w - ouCtsMixExpPDF a α w := by
  have h0 := ouCtsAcceptRatio_nonneg ha₀ ha₁ hα₀ (L := L) w
  have h1 := ouCtsAcceptRatio_le_one ha₀ ha₁ hα₀ hL w
  have hmul : ouCtsSecantEnv a α L w * ouCtsAcceptRatio a α L w = ouCtsMixExpPDF a α w := by
    simpa [abs_of_nonneg h0] using mul_ouCtsAcceptRatio_eq ha₀ ha₁ hα₀ hL w
  rw [abs_of_nonneg (sub_nonneg.mpr h1), mul_sub, mul_one, hmul]

/-- Algorithm 3 line 2 discrepancy: the accepted law under the printed inverted `while` condition
`u ≤ f_W(y)/g_L(y)` never coincides with `ouCtsMixExpMeasure` for any $0 < a < 1$, $\alpha > 0$,
and $L > 0$. -/
theorem rejectionAcceptedLaw_inverted_ne {a α : ℝ} {L : ℕ} (ha₀ : 0 < a) (ha₁ : a < 1)
    (hα₀ : 0 < α) (hL : 0 < L) :
    rejectionAcceptedLaw (ouCtsSecantProposal a α L) (fun w ↦ 1 - ouCtsAcceptRatio a α L w) 1 ≠
      ouCtsMixExpMeasure a α := by
  have hG := ouCtsSecantArea_pos ha₀ ha₁ hα₀ hL
  have h1G := one_le_ouCtsSecantArea ha₀ ha₁ hα₀ hL
  have hmeasD := measurable_ouCtsAcceptRatio a α L
  have hmeasInv : Measurable fun w ↦ 1 - ouCtsAcceptRatio a α L w := measurable_const.sub hmeasD
  have hEnvInv := isAERejectionEnvelope_invertedAcceptRatio ha₀ ha₁ hα₀ hL
  have hmeasP : Measurable fun w ↦
      ENNReal.ofReal (ouCtsSecantEnv a α L w / ouCtsSecantArea a α L) :=
    ((measurable_ouCtsSecantEnv a α L).div_const _).ennreal_ofReal
  have hmeasAbs : Measurable fun w ↦ ENNReal.ofReal |1 - ouCtsAcceptRatio a α L w| :=
    (continuous_abs.measurable.comp (measurable_const.sub hmeasD)).ennreal_ofReal
  have hset : ∀ {s : Set ℝ}, MeasurableSet s →
      ∫⁻ w in s, ENNReal.ofReal |1 - ouCtsAcceptRatio a α L w| ∂(ouCtsSecantProposal a α L) =
        ENNReal.ofReal (ouCtsSecantArea a α L)⁻¹ *
          ENNReal.ofReal (∫ w in s, (ouCtsSecantEnv a α L w - ouCtsMixExpPDF a α w) ∂volume) :=
    fun {s} hs ↦ by
      have hint_sub : IntegrableOn (fun w ↦ ouCtsSecantEnv a α L w - ouCtsMixExpPDF a α w) s :=
        ((integrable_ouCtsSecantEnv a α L).sub (integrable_ouCtsMixExpPDF a α)).integrableOn
      have hnn : ∀ w, 0 ≤ ouCtsSecantEnv a α L w - ouCtsMixExpPDF a α w := fun w ↦
        sub_nonneg.mpr (ouCtsMixExpPDF_le_ouCtsSecantEnv_univ ha₀ ha₁ hα₀ hL w)
      rw [ouCtsSecantProposal_def,
        setLIntegral_withDensity_eq_setLIntegral_mul _ hmeasP hmeasAbs hs]
      trans ∫⁻ w in s,
          ENNReal.ofReal ((ouCtsSecantArea a α L)⁻¹ *
            (ouCtsSecantEnv a α L w - ouCtsMixExpPDF a α w))
      · refine setLIntegral_congr_fun hs fun w _ ↦ ?_; simp only [Pi.mul_apply]
        rw [← ENNReal.ofReal_mul (div_nonneg (ouCtsSecantEnv_nonneg ha₀ ha₁ hα₀ hL w) hG.le)]
        congr 1
        calc ouCtsSecantEnv a α L w / ouCtsSecantArea a α L * |1 - ouCtsAcceptRatio a α L w|
            = (ouCtsSecantArea a α L)⁻¹ *
                (ouCtsSecantEnv a α L w * |1 - ouCtsAcceptRatio a α L w|) := by ring
          _ = (ouCtsSecantArea a α L)⁻¹ * (ouCtsSecantEnv a α L w - ouCtsMixExpPDF a α w) := by
              rw [mul_invertedAcceptRatio_eq ha₀ ha₁ hα₀ hL w]
      · rw [← ofReal_integral_eq_lintegral_ofReal (hint_sub.const_mul _)
            (ae_of_all _ fun w ↦ mul_nonneg (inv_nonneg.mpr hG.le) (hnn w)),
          integral_const_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hG.le)]
  have huniv :
      ∫⁻ w, ENNReal.ofReal |1 - ouCtsAcceptRatio a α L w| ∂(ouCtsSecantProposal a α L) =
        ENNReal.ofReal (ouCtsSecantArea a α L)⁻¹ * ENNReal.ofReal (ouCtsSecantArea a α L - 1) := by
    rw [← setLIntegral_univ, hset MeasurableSet.univ, Measure.restrict_univ,
      integral_sub (integrable_ouCtsSecantEnv a α L) (integrable_ouCtsMixExpPDF a α),
      integral_ouCtsSecantEnv_univ, integral_ouCtsMixExpPDF_eq_one ha₀ ha₁ hα₀]
  intro heq
  rcases eq_or_lt_of_le h1G with hG_eq | hG_gt
  · have h_lhs : rejectionAcceptedLaw (ouCtsSecantProposal a α L)
        (fun w ↦ 1 - ouCtsAcceptRatio a α L w) 1 univ = 0 := by
      rw [rejectionAcceptedLaw_eq_rejectionTargetMeasure hmeasInv hEnvInv,
        rejectionTargetMeasure_apply _ _ MeasurableSet.univ, setLIntegral_univ, huniv, ← hG_eq,
        sub_self, ENNReal.ofReal_zero, mul_zero, ENNReal.inv_zero, mul_zero]
    have := isProbabilityMeasure_ouCtsMixExpMeasure ha₀ ha₁ hα₀
    have hcongr := congrArg (fun μ : Measure ℝ ↦ μ univ) heq
    rw [h_lhs, measure_univ] at hcongr; exact zero_ne_one hcongr
  · have hGsub : 0 < ouCtsSecantArea a α L - 1 := sub_pos.mpr hG_gt
    let θ := Real.log (a ^ (-α))
    let C : ℝ := θ / (Real.exp θ - 1 - θ)
    let fCont : ℝ → ℝ := fun w ↦ C * (Real.exp (w * θ) - 1)
    let u₀ : ℝ := ((L - 1 : ℕ) : ℝ) / L
    let H : ℝ → ℝ := fun w ↦ secantLine (ouCtsMixExpPDF a α) u₀ 1 w - fCont w
    have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
    have hu₀_lt : u₀ < 1 := by
      rw [div_lt_one hL_pos]; exact_mod_cast Nat.sub_lt hL one_pos
    have hf1_pos : 0 < fCont 1 := by
      have hθ := ouCtsMixExpParam_pos ha₀ ha₁ hα₀
      have hden := ouCtsMixExpDenom_pos ha₀ ha₁ hα₀
      exact mul_pos (div_pos hθ hden) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by simpa using hθ)))
    have hH1 : H 1 = 0 := by
      have hmem1 : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
      have hsec1 : secantLine (ouCtsMixExpPDF a α) u₀ 1 1 = ouCtsMixExpPDF a α 1 := by
        rw [secantLine_def, div_mul_cancel₀ _ (sub_ne_zero.mpr hu₀_lt.ne')]; ring
      dsimp only [H, fCont, C, θ]
      rw [hsec1, ouCtsMixExpPDF_of_mem hmem1, Real.exp_log (Real.rpow_pos_of_pos ha₀ (-α)),
        one_mul, sub_self]
    have hcontDiff : Continuous fun w ↦ ((ouCtsSecantArea a α L - 1) / 2) * fCont w - H w := by
      have hHcont : Continuous H :=
        (continuous_secantLine (ouCtsMixExpPDF a α) u₀ 1).sub (by dsimp [fCont]; fun_prop)
      exact (continuous_const.mul (by dsimp [fCont]; fun_prop)).sub hHcont
    have hpos1 : 0 < ((ouCtsSecantArea a α L - 1) / 2) * fCont 1 - H 1 := by
      rw [hH1, sub_zero]; exact mul_pos (half_pos hGsub) hf1_pos
    obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.continuousAt_iff.mp (hcontDiff.continuousAt (x := 1))
      (((ouCtsSecantArea a α L - 1) / 2) * fCont 1 - H 1) hpos1
    let r : ℝ := max (1 - min (δ / 2) (1 / 2)) (max (1 / 2) u₀)
    have hmin_pos : (0 : ℝ) < min (δ / 2) (1 / 2) := lt_min (half_pos hδ_pos) (by norm_num)
    have hr_lt1 : r < 1 := by
      simp only [r, max_lt_iff]; exact ⟨by linarith, by norm_num, hu₀_lt⟩
    have hr_ge_half : (1 / 2 : ℝ) ≤ r := le_trans (le_max_left _ _) (le_max_right _ _)
    have hr_ge_u₀ : u₀ ≤ r := le_trans (le_max_right _ _) (le_max_right _ _)
    have h_Ioc_sub : Ioc r 1 ⊆ Icc (0 : ℝ) 1 := fun w hw ↦
      ⟨le_trans (by linarith) (le_trans hr_ge_half hw.1.le), hw.2⟩
    have h_Ioc_bound : ∀ w ∈ Ioc r 1,
        ouCtsSecantEnv a α L w - ouCtsMixExpPDF a α w ≤
          ((ouCtsSecantArea a α L - 1) / 2) * ouCtsMixExpPDF a α w := fun w hw ↦ by
      have hw_grid : w ∈ ouCtsGridInterval L (L - 1) := by
        rw [ouCtsGridInterval_def, ite_eq_left (Nat.sub_add_cancel hL)]
        have hcast1 : (((L - 1 : ℕ) : ℝ) + 1) / L = 1 := by
          have : ((L - 1 : ℕ) : ℝ) + 1 = L := by exact_mod_cast Nat.sub_add_cancel hL
          rw [this, div_self hL_pos.ne']
        exact ⟨hr_ge_u₀.trans hw.1.le, by simpa only [hcast1] using hw.2⟩
      have hsec_eq : ouCtsSecantEnv a α L w = secantLine (ouCtsMixExpPDF a α) u₀ 1 w := by
        have hcast1 : (((L - 1 : ℕ) : ℝ) + 1) / L = 1 := by
          have : ((L - 1 : ℕ) : ℝ) + 1 = L := by exact_mod_cast Nat.sub_add_cancel hL
          rw [this, div_self hL_pos.ne']
        rw [ouCtsSecantEnv_of_mem_grid (Nat.sub_lt hL one_pos) hw_grid, hcast1]
      have hw_dist : dist w 1 < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hw.2), neg_sub]
        have hw_gt : 1 - min (δ / 2) (1 / 2) < w := (le_max_left _ _).trans_lt hw.1
        linarith [min_le_left (δ / 2) (1 / 2)]
      have hval := hδ_lt hw_dist
      rw [Real.dist_eq] at hval
      have hnonneg : 0 ≤ ((ouCtsSecantArea a α L - 1) / 2) * fCont w - H w := by
        linarith [(abs_lt.mp hval).1]
      have hf_eq : ouCtsMixExpPDF a α w = fCont w :=
        ouCtsMixExpPDF_of_mem (h_Ioc_sub hw)
      rw [hsec_eq, hf_eq]; dsimp only [H] at hnonneg; linarith
    have hf_pos_int : 0 < ∫ w in Ioc r 1, ouCtsMixExpPDF a α w := by
      have hf_half : 0 < ouCtsMixExpPDF a α (1 / 2) := by
        rw [ouCtsMixExpPDF_of_mem (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc 0 1)]
        have hθ := ouCtsMixExpParam_pos ha₀ ha₁ hα₀
        exact mul_pos (div_pos hθ (ouCtsMixExpDenom_pos ha₀ ha₁ hα₀))
          (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (by norm_num) hθ)))
      have hmono := (strictMonoOn_ouCtsMixExpPDF ha₀ ha₁ hα₀).monotoneOn
      have hint_f : IntegrableOn (ouCtsMixExpPDF a α) (Ioc r 1) volume :=
        (integrable_ouCtsMixExpPDF a α).integrableOn
      have hle_int := setIntegral_mono_on (integrableOn_const (hs := by simp)) hint_f
        measurableSet_Ioc fun w hw ↦ hmono ⟨by norm_num, by norm_num⟩ (h_Ioc_sub hw)
          (hr_ge_half.trans hw.1.le)
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hr_lt1.le] at hle_int
      exact (mul_pos (sub_pos.mpr hr_lt1) hf_half).trans_le hle_int
    have hint_diff : IntegrableOn (fun w ↦ ouCtsSecantEnv a α L w - ouCtsMixExpPDF a α w)
        (Ioc r 1) volume :=
      ((integrable_ouCtsSecantEnv a α L).sub (integrable_ouCtsMixExpPDF a α)).integrableOn
    have hint_rhs : IntegrableOn (fun w ↦ ((ouCtsSecantArea a α L - 1) / 2) *
        ouCtsMixExpPDF a α w) (Ioc r 1) volume :=
      ((integrable_ouCtsMixExpPDF a α).const_mul _).integrableOn
    have h_int_bound : ∫ w in Ioc r 1, (ouCtsSecantEnv a α L w - ouCtsMixExpPDF a α w) ≤
        ((ouCtsSecantArea a α L - 1) / 2) * ∫ w in Ioc r 1, ouCtsMixExpPDF a α w := by
      simpa only [integral_const_mul] using
        setIntegral_mono_on hint_diff hint_rhs measurableSet_Ioc h_Ioc_bound
    have h_lhs_le : rejectionAcceptedLaw (ouCtsSecantProposal a α L)
        (fun w ↦ 1 - ouCtsAcceptRatio a α L w) 1 (Ioc r 1) ≤
        ENNReal.ofReal ((1 / 2) * ∫ w in Ioc r 1, ouCtsMixExpPDF a α w) := by
      rw [rejectionAcceptedLaw_eq_rejectionTargetMeasure hmeasInv hEnvInv,
        rejectionTargetMeasure_apply _ _ measurableSet_Ioc, huniv, hset measurableSet_Ioc]
      have hGinv_pos : 0 < (ouCtsSecantArea a α L)⁻¹ := inv_pos.mpr hG
      have hprod_pos : 0 < (ouCtsSecantArea a α L)⁻¹ * (ouCtsSecantArea a α L - 1) :=
        mul_pos hGinv_pos hGsub
      have h_int_nn : 0 ≤ ∫ w in Ioc r 1, ouCtsSecantEnv a α L w - ouCtsMixExpPDF a α w :=
        setIntegral_nonneg measurableSet_Ioc fun w _ ↦
          sub_nonneg.mpr (ouCtsMixExpPDF_le_ouCtsSecantEnv_univ ha₀ ha₁ hα₀ hL w)
      rw [← ENNReal.ofReal_mul hGinv_pos.le, ← ENNReal.ofReal_mul hGinv_pos.le,
        ← ENNReal.ofReal_inv_of_pos hprod_pos,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hprod_pos.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ((ouCtsSecantArea a α L)⁻¹ * (ouCtsSecantArea a α L - 1))⁻¹ *
            ((ouCtsSecantArea a α L)⁻¹ *
              ∫ w in Ioc r 1, ouCtsSecantEnv a α L w - ouCtsMixExpPDF a α w)
          = (ouCtsSecantArea a α L - 1)⁻¹ *
              ∫ w in Ioc r 1, ouCtsSecantEnv a α L w - ouCtsMixExpPDF a α w := by
            field_simp [hGinv_pos.ne', hGsub.ne']
        _ ≤ (ouCtsSecantArea a α L - 1)⁻¹ *
              (((ouCtsSecantArea a α L - 1) / 2) * ∫ w in Ioc r 1, ouCtsMixExpPDF a α w) :=
            mul_le_mul_of_nonneg_left h_int_bound (inv_nonneg.mpr hGsub.le)
        _ = (1 / 2) * ∫ w in Ioc r 1, ouCtsMixExpPDF a α w := by
            field_simp [hGsub.ne']
    have h_lt_rhs : ENNReal.ofReal ((1 / 2) * ∫ w in Ioc r 1, ouCtsMixExpPDF a α w) <
        ouCtsMixExpMeasure a α (Ioc r 1) := by
      rw [ouCtsMixExpMeasure_def, withDensity_apply _ measurableSet_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal (integrable_ouCtsMixExpPDF a α).integrableOn
          (ae_of_all _ (ouCtsMixExpPDF_nonneg ha₀ ha₁ hα₀)),
        ENNReal.ofReal_lt_ofReal_iff hf_pos_int]
      linarith
    have hcongr := congrArg (fun μ : Measure ℝ ↦ μ (Ioc r 1)) heq
    exact (h_lhs_le.trans_lt h_lt_rhs).ne hcongr

end DiscrepancyCounterexamples

end Papers.arxiv_2011_09147

end
