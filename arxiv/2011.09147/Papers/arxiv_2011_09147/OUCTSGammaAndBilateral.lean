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

public import Papers.arxiv_2011_09147.OUCTS
public import Papers.arxiv_2011_09147.TemperedStableLaws

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Measure.Mixture.Basic
import TauCeti.Probability.Distributions.Gamma.Measurability

/-!
# OU-CTS $\alpha \to 0^+$ Limit, $\alpha = 0$ Decomposition, and Bilateral Extension
(`arXiv:2011.09147v1`, Section 5, Remarks 2–3)

Formalization of Remark 2 (`rem:ou:cts:mixture`), the $\alpha = 0$ (OU-gamma) case of Proposition
`prop:ou:ts`, and Remark 3 (bilateral finite-variation OU-CTS extension) from Section 5 of
Nicola Cufaro Petroni and Piergiacomo Sabino, *Tempered stable distributions and finite variation
Ornstein-Uhlenbeck processes* (`arXiv:2011.09147v1`):

1. **Remark 2 ($\alpha \to 0^+$ limits)**: convergence of `ouCtsRemIntensity`, `ouCtsMixRatePDF`,
   and `ouCtsJumpPDF` as $\alpha \to 0^+$ to the OU-gamma mixture of Qu et al. (`QDZ19`), together
   with the exact $\alpha = 0$ decomposition `prop_ou_ts_alpha_zero`.
2. **Remark 3 (Bilateral OU-CTS)**: Lévy-density splitting `ouTransitionLevyDensity_bilateralCts`,
   Lévy-measure decomposition `bilateral_ouTransition_measure_eq`, and transition-law convolution
   `ouTransitionMeasure_bilateralCts_eq_conv`.

## Main declarations

* `Papers.arxiv_2011_09147.tendsto_ouCtsRemIntensity_alpha_zero`,
  `Papers.arxiv_2011_09147.ouCtsMixRatePDFAlphaZero`,
  `Papers.arxiv_2011_09147.ouCtsMixRateMeasureAlphaZero`,
  `Papers.arxiv_2011_09147.tendsto_ouCtsMixRatePDF_alpha_zero`,
  `Papers.arxiv_2011_09147.ouCtsJumpPDFAlphaZero`,
  `Papers.arxiv_2011_09147.ouCtsJumpLawAlphaZero`,
  `Papers.arxiv_2011_09147.ouCtsJumpLawAlphaZero_eq_bind_gammaMeasure`,
  `Papers.arxiv_2011_09147.isProbabilityMeasure_ouCtsJumpLawAlphaZero`,
  `Papers.arxiv_2011_09147.tendsto_ouCtsJumpPDF_alpha_zero`,
  `Papers.arxiv_2011_09147.ouTransitionLevyDensity_ctsLevyDensity_alpha_zero`,
  `Papers.arxiv_2011_09147.prop_ou_ts_alpha_zero`.
* `Papers.arxiv_2011_09147.ouTransitionLevyDensity_bilateralCts`,
  `Papers.arxiv_2011_09147.bilateral_ouTransition_measure_eq`,
  `Papers.arxiv_2011_09147.ouTransitionMeasure_bilateralCts_eq_conv`.

## Source correspondence

* `Cufaro_Sabino_CTSOUCTS.tex`: Section 5 (`\label{prop:ou:ts}`,
  `\label{rem:ou:cts:mixture}`, Remark 3 lines 1220–1231).

## Formalization notes

None.
-/

@[expose] public section
noncomputable section

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2011_09147

section AlphaZeroLimit

/-- Elementary Taylor limit $\lim_{z \to 0} (1 - e^z + z e^z) / z^2 = 1 / 2$. -/
theorem tendsto_one_sub_exp_add_mul_exp_div_sq :
    Tendsto (fun z : ℝ ↦ (1 - Real.exp z + z * Real.exp z) / z ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  have hint_id : ∀ z : ℝ, 1 - Real.exp z + z * Real.exp z =
      z ^ 2 * ∫ s in (0 : ℝ)..1, s * Real.exp (z * s) := fun z ↦ by
    have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (z * u) + z * u * Real.exp (z * u))
          (z ^ 2 * (s * Real.exp (z * s))) s := fun s _ ↦ by
      have hl : HasDerivAt (fun u : ℝ ↦ z * u) z s := by simpa using (hasDerivAt_id' s).const_mul z
      convert (hl.exp.const_sub 1).add (hl.mul hl.exp) using 1; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    rw [intervalIntegral.integral_const_mul] at hftc; simpa using hftc.symm
  have hint_half : ∫ s in (0 : ℝ)..1, s = 1 / 2 := by
    have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) s s := fun s _ ↦ by
      convert (hasDerivAt_pow 2 s).div_const 2 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable 0 1)]
    norm_num
  have htend_I : Tendsto (fun z : ℝ ↦ ∫ s in (0 : ℝ)..1, s * Real.exp (z * s))
      (𝓝 0) (𝓝 (1 / 2)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun z ↦ (1 / 2) * min 1 (Real.exp z))
      (h := fun z ↦ (1 / 2) * max 1 (Real.exp z)) ?_ ?_ (fun z ↦ ?_) (fun z ↦ ?_)
    · simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).min (Real.continuous_exp.tendsto 0))
    · simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).max (Real.continuous_exp.tendsto 0))
    · change (1 / 2) * min 1 (Real.exp z) ≤ _
      rw [← hint_half, mul_comm (∫ s in (0 : ℝ)..1, s), ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on zero_le_one
        (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1) fun s hs ↦ ?_
      rw [mul_comm _ s]; refine mul_le_mul_of_nonneg_left ?_ hs.1
      rcases le_total 0 z with hz | hz
      · exact (min_le_left 1 _).trans (Real.one_le_exp (mul_nonneg hz hs.1))
      · exact (min_le_right 1 _).trans (Real.exp_le_exp.mpr (by nlinarith [hs.2]))
    · change _ ≤ (1 / 2) * max 1 (Real.exp z)
      rw [← hint_half, mul_comm (∫ s in (0 : ℝ)..1, s), ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on zero_le_one
        (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1) fun s hs ↦ ?_
      rw [mul_comm (max 1 (Real.exp z)) s]; refine mul_le_mul_of_nonneg_left ?_ hs.1
      rcases le_total 0 z with hz | hz
      · exact (Real.exp_le_exp.mpr (by nlinarith [hs.2])).trans (le_max_right 1 _)
      · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hz hs.1)).trans
          (le_max_left 1 _)
  refine (htend_I.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  rw [hint_id z, mul_div_cancel_left₀ _ (pow_ne_zero 2 hz)]

private lemma tendsto_const_rpow_zero_right {c : ℝ} (hc : 0 < c) :
    Tendsto (fun α : ℝ ↦ c ^ α) (𝓝[>] 0) (𝓝 1) := by
  have hcont : Continuous (fun α : ℝ ↦ c ^ α) := by
    rw [show (fun α : ℝ ↦ c ^ α) = fun α ↦ Real.exp (Real.log c * α) from
      funext (Real.rpow_def_of_pos hc)]; fun_prop
  simpa using (hcont.continuousWithinAt (s := Ioi 0) (x := (0 : ℝ))).tendsto

private lemma tendsto_ouCtsMixDenom_div_sq {a : ℝ} (ha0 : 0 < a) (ha1 : a ≠ 1) :
    Tendsto (fun α : ℝ ↦ (1 - a ^ α + a ^ α * Real.log (a ^ α)) / α ^ 2) (𝓝[>] 0)
      (𝓝 ((Real.log a) ^ 2 * (1 / 2))) := by
  have hlog_ne : Real.log a ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ha0 ha1
  have hz_tend : Tendsto (fun α : ℝ ↦ α * Real.log a) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa using ((by fun_prop : Continuous fun α : ℝ ↦ α * Real.log a).continuousWithinAt
        (s := Ioi 0) (x := (0 : ℝ))).tendsto,
      by filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α) using mul_ne_zero hα.ne' hlog_ne⟩
  refine ((tendsto_one_sub_exp_add_mul_exp_div_sq.comp hz_tend).const_mul
    ((Real.log a) ^ 2)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  dsimp only [Function.comp_apply]
  rw [Real.log_rpow ha0, Real.rpow_def_of_pos ha0, mul_comm (Real.log a) α]
  field_simp [hα.ne', hlog_ne]

/-- **Remark 2 (`rem:ou:cts:mixture`) $\alpha \to 0^+$ intensity limit**:
$\Lambda_a \to \frac{c (\log a)^2}{2 T b}$ as $\alpha \to 0^+$. -/
theorem tendsto_ouCtsRemIntensity_alpha_zero {T b c β a : ℝ} (hT : T ≠ 0) (hb : b ≠ 0)
    (hβ : 0 < β) (ha0 : 0 < a) (ha1 : a ≠ 1) :
    Tendsto (fun α ↦ ouCtsRemIntensity T b c α β a) (𝓝[>] 0)
      (𝓝 (c * (Real.log a) ^ 2 / (2 * T * b))) := by
  have hΓ : Tendsto (fun α : ℝ ↦ Real.Gamma (1 - α)) (𝓝[>] 0) (𝓝 1) := by
    have hc1 : ContinuousAt Real.Gamma 1 :=
      (Real.differentiableAt_Gamma fun m ↦ by linarith).continuousAt
    have hsub : Tendsto (fun α : ℝ ↦ 1 - α) (𝓝[>] 0) (𝓝 1) := by
      simpa using ((by fun_prop : Continuous fun α : ℝ ↦ 1 - α).continuousWithinAt
        (s := Ioi 0) (x := (0 : ℝ))).tendsto
    simpa [Function.comp_def] using hc1.tendsto.comp hsub
  have hpref : Tendsto (fun α : ℝ ↦ c * β ^ α * Real.Gamma (1 - α) / (T * b * a ^ α))
      (𝓝[>] 0) (𝓝 (c * 1 * 1 / (T * b * 1))) :=
    (((tendsto_const_nhds.mul (tendsto_const_rpow_zero_right hβ)).mul hΓ).div
      (tendsto_const_nhds.mul (tendsto_const_rpow_zero_right ha0)) (by simp [hT, hb]))
  have hprod := hpref.mul (tendsto_ouCtsMixDenom_div_sq ha0 ha1)
  rw [show c * 1 * 1 / (T * b * 1) * ((Real.log a) ^ 2 * (1 / 2)) =
      c * (Real.log a) ^ 2 / (2 * T * b) by ring] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  rw [ouCtsRemIntensity_def]; field_simp [hT, hb, hα.ne', (Real.rpow_pos_of_pos ha0 α).ne']

/-- Limiting $\alpha = 0$ rate-mixture PDF $f_{V,0}(v) = \frac{2 \log v}{v (\log a)^2}$ on
$[1, 1/a]$ (`rem:ou:cts:mixture`). -/
def ouCtsMixRatePDFAlphaZero (a v : ℝ) : ℝ :=
  if 1 ≤ v ∧ v ≤ 1 / a then 2 * Real.log v / (v * (Real.log a) ^ 2) else 0

/-- Definitional unfolding of `ouCtsMixRatePDFAlphaZero`. -/
theorem ouCtsMixRatePDFAlphaZero_def (a v : ℝ) : ouCtsMixRatePDFAlphaZero a v =
    if 1 ≤ v ∧ v ≤ 1 / a then 2 * Real.log v / (v * (Real.log a) ^ 2) else 0 := rfl

/-- Evaluation of `ouCtsMixRatePDFAlphaZero` on $[1, 1/a]$. -/
theorem ouCtsMixRatePDFAlphaZero_of_mem {a v : ℝ} (hv : v ∈ Icc 1 (1 / a)) :
    ouCtsMixRatePDFAlphaZero a v = 2 * Real.log v / (v * (Real.log a) ^ 2) := ite_eq_left hv

/-- Vanishing of `ouCtsMixRatePDFAlphaZero` outside $[1, 1/a]$. -/
theorem ouCtsMixRatePDFAlphaZero_of_notMem {a v : ℝ} (hv : v ∉ Icc 1 (1 / a)) :
    ouCtsMixRatePDFAlphaZero a v = 0 := ite_eq_right hv

/-- Nonnegativity of `ouCtsMixRatePDFAlphaZero`. -/
theorem ouCtsMixRatePDFAlphaZero_nonneg (a v : ℝ) : 0 ≤ ouCtsMixRatePDFAlphaZero a v := by
  by_cases hv : v ∈ Icc 1 (1 / a)
  · rw [ouCtsMixRatePDFAlphaZero_of_mem hv]
    have := zero_lt_one.trans_le hv.1; have := Real.log_nonneg hv.1; positivity
  · rw [ouCtsMixRatePDFAlphaZero_of_notMem hv]

/-- Limiting $\alpha = 0$ rate-mixture probability measure on $\mathbb{R}$
(`rem:ou:cts:mixture`). -/
def ouCtsMixRateMeasureAlphaZero (a : ℝ) : Measure ℝ :=
  volume.withDensity fun v ↦ ENNReal.ofReal (ouCtsMixRatePDFAlphaZero a v)

/-- Definitional unfolding of `ouCtsMixRateMeasureAlphaZero`. -/
theorem ouCtsMixRateMeasureAlphaZero_def (a : ℝ) : ouCtsMixRateMeasureAlphaZero a =
    volume.withDensity fun v ↦ ENNReal.ofReal (ouCtsMixRatePDFAlphaZero a v) := rfl

/-- Normalization of `ouCtsMixRatePDFAlphaZero` to $1$ on $[1, 1/a]$. -/
theorem integral_ouCtsMixRatePDFAlphaZero_eq_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∫ v in (1 : ℝ)..(1 / a), ouCtsMixRatePDFAlphaZero a v = 1 := by
  have hle : (1 : ℝ) ≤ 1 / a := (one_lt_one_div ha0 ha1).le
  have hlog : Real.log a ≠ 0 := (Real.log_neg ha0 ha1).ne
  have hcongr : EqOn (ouCtsMixRatePDFAlphaZero a)
      (fun v ↦ 2 * Real.log v / (v * (Real.log a) ^ 2)) (uIcc 1 (1 / a)) := fun v hv ↦ by
    rw [uIcc_of_le hle] at hv; exact ouCtsMixRatePDFAlphaZero_of_mem hv
  have hderiv : ∀ v ∈ uIcc (1 : ℝ) (1 / a), HasDerivAt
      (fun u : ℝ ↦ (Real.log u) ^ 2 / (Real.log a) ^ 2)
      (2 * Real.log v / (v * (Real.log a) ^ 2)) v := fun v hv ↦ by
    rw [uIcc_of_le hle] at hv; have hv0 : 0 < v := zero_lt_one.trans_le hv.1
    convert ((Real.hasDerivAt_log hv0.ne').pow 2).div_const ((Real.log a) ^ 2) using 1
    simp only [Nat.add_one_sub_one, pow_one]; ring
  have hii : IntervalIntegrable (fun v ↦ 2 * Real.log v / (v * (Real.log a) ^ 2))
      volume 1 (1 / a) := by
    refine ContinuousOn.intervalIntegrable_of_Icc hle ?_
    refine (continuousOn_const.mul (ContinuousOn.log continuousOn_id
      fun _ (hv : _ ∈ Icc (1 : ℝ) (1 / a)) ↦ (zero_lt_one.trans_le hv.1).ne')).div
      (continuousOn_id.mul continuousOn_const) fun _ (hv : _ ∈ Icc (1 : ℝ) (1 / a)) ↦
        mul_ne_zero (zero_lt_one.trans_le hv.1).ne' (pow_ne_zero 2 hlog)
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hii, Real.log_one, zero_pow two_ne_zero,
    zero_div, sub_zero, one_div, Real.log_inv, neg_sq, div_self (pow_ne_zero 2 hlog)]

/-- `ouCtsMixRateMeasureAlphaZero a` is a probability measure for $0 < a < 1$. -/
theorem isProbabilityMeasure_ouCtsMixRateMeasureAlphaZero {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    IsProbabilityMeasure (ouCtsMixRateMeasureAlphaZero a) := by
  have hle : (1 : ℝ) ≤ 1 / a := (one_lt_one_div ha0 ha1).le
  have hmeas : Measurable (ouCtsMixRatePDFAlphaZero a) := by
    unfold ouCtsMixRatePDFAlphaZero
    exact Measurable.ite ((measurableSet_le measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const)) (by fun_prop) measurable_const
  have hint : Integrable (ouCtsMixRatePDFAlphaZero a) := by
    refine (IntegrableOn.integrable_indicator ?_ measurableSet_Icc).congr
      (ae_of_all _ fun v ↦ by
        by_cases hv : v ∈ Icc 1 (1 / a)
        · rw [indicator_of_mem hv]
        · rw [indicator_of_notMem hv, ouCtsMixRatePDFAlphaZero_of_notMem hv])
    refine ContinuousOn.integrableOn_Icc ?_
    refine ContinuousOn.congr (f := fun v ↦ 2 * Real.log v / (v * (Real.log a) ^ 2)) ?_
      fun _ hv ↦ ouCtsMixRatePDFAlphaZero_of_mem hv
    refine (continuousOn_const.mul (ContinuousOn.log continuousOn_id
      fun _ (hv : _ ∈ Icc (1 : ℝ) (1 / a)) ↦ (zero_lt_one.trans_le hv.1).ne')).div
      (continuousOn_id.mul continuousOn_const) fun _ (hv : _ ∈ Icc (1 : ℝ) (1 / a)) ↦
        mul_ne_zero (zero_lt_one.trans_le hv.1).ne' (pow_ne_zero 2 (Real.log_neg ha0 ha1).ne)
  have heq : ∫ v, ouCtsMixRatePDFAlphaZero a v = 1 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hv ↦
        ouCtsMixRatePDFAlphaZero_of_notMem hv,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
      integral_ouCtsMixRatePDFAlphaZero_eq_one ha0 ha1]
  refine ⟨?_⟩
  rw [ouCtsMixRateMeasureAlphaZero_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (ouCtsMixRatePDFAlphaZero_nonneg a)),
    heq, ENNReal.ofReal_one]

/-- **Remark 2 (`rem:ou:cts:mixture`) $\alpha \to 0^+$ rate-mixture PDF limit**: for
$0 < a < 1$ and $v \in [1, 1/a]$, $f_V(v) \to \frac{2 \log v}{v (\log a)^2}$ as
$\alpha \to 0^+$. -/
theorem tendsto_ouCtsMixRatePDF_alpha_zero {a v : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hv : v ∈ Icc 1 (1 / a)) :
    Tendsto (fun α ↦ ouCtsMixRatePDF a α v) (𝓝[>] 0)
      (𝓝 (2 * Real.log v / (v * (Real.log a) ^ 2))) := by
  have hv0 : 0 < v := zero_lt_one.trans_le hv.1
  have hlog_ne : Real.log a ≠ 0 := (Real.log_neg ha0 ha1).ne
  have hv_lim : Tendsto (fun α : ℝ ↦ (v ^ α - 1) / α) (𝓝[>] 0) (𝓝 (Real.log v)) := by
    have hd : HasDerivAt (fun α : ℝ ↦ Real.exp (Real.log v * α)) (Real.log v) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (Real.log v)).exp
    exact hd.tendsto_slope_zero_right.congr fun α ↦ by
      simp [Real.rpow_def_of_pos hv0, div_eq_inv_mul]
  have hcomb := ((tendsto_const_rpow_zero_right ha0).div
    (tendsto_ouCtsMixDenom_div_sq ha0 ha1.ne) (by positivity)).mul (hv_lim.div_const v)
  rw [show 1 / ((Real.log a) ^ 2 * (1 / 2)) * (Real.log v / v) =
      2 * Real.log v / (v * (Real.log a) ^ 2) by field_simp [hlog_ne, hv0.ne']] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  dsimp only [Pi.div_apply]; rw [ouCtsMixRatePDF_of_mem hv]
  field_simp [hα.ne', (ouCtsMixRateDenom_pos ha0 ha1 hα).ne', hv0.ne']

/-- Limiting $\alpha = 0$ jump PDF $f_{J,0}(x)$ as an exponential mixture $\mathcal{G}(1, \beta V)$
over `ouCtsMixRatePDFAlphaZero a` (`rem:ou:cts:mixture`). -/
def ouCtsJumpPDFAlphaZero (β a x : ℝ) : ℝ :=
  if 0 < x then
    ∫ v in (1 : ℝ)..(1 / a), gammaPDFReal 1 (β * v) x * ouCtsMixRatePDFAlphaZero a v
  else 0

/-- Definitional unfolding of `ouCtsJumpPDFAlphaZero`. -/
theorem ouCtsJumpPDFAlphaZero_def (β a x : ℝ) : ouCtsJumpPDFAlphaZero β a x =
    if 0 < x then
      ∫ v in (1 : ℝ)..(1 / a), gammaPDFReal 1 (β * v) x * ouCtsMixRatePDFAlphaZero a v
    else 0 := rfl

/-- Evaluation of `ouCtsJumpPDFAlphaZero` on $(0, \infty)$. -/
theorem ouCtsJumpPDFAlphaZero_of_pos (β a : ℝ) {x : ℝ} (hx : 0 < x) :
    ouCtsJumpPDFAlphaZero β a x =
      ∫ v in (1 : ℝ)..(1 / a), gammaPDFReal 1 (β * v) x * ouCtsMixRatePDFAlphaZero a v :=
  ite_eq_left hx

/-- Vanishing of `ouCtsJumpPDFAlphaZero` on $(-\infty, 0]$. -/
theorem ouCtsJumpPDFAlphaZero_of_nonpos (β a : ℝ) {x : ℝ} (hx : x ≤ 0) :
    ouCtsJumpPDFAlphaZero β a x = 0 := ite_eq_right (not_lt.mpr hx)

/-- Nonnegativity of `ouCtsJumpPDFAlphaZero`. -/
theorem ouCtsJumpPDFAlphaZero_nonneg {β a : ℝ} (hβ : 0 < β) (ha0 : 0 < a) (ha1 : a < 1) (x : ℝ) :
    0 ≤ ouCtsJumpPDFAlphaZero β a x := by
  by_cases hx : 0 < x
  · rw [ouCtsJumpPDFAlphaZero_of_pos _ _ hx]
    refine intervalIntegral.integral_nonneg (one_lt_one_div ha0 ha1).le fun v hv ↦ ?_
    exact mul_nonneg (gammaPDFReal_nonneg zero_lt_one (mul_pos hβ (zero_lt_one.trans_le hv.1)) x)
      (ouCtsMixRatePDFAlphaZero_nonneg a v)
  · rw [ouCtsJumpPDFAlphaZero_of_nonpos _ _ (not_lt.mp hx)]

/-- Limiting $\alpha = 0$ OU-gamma jump probability measure on $\mathbb{R}$
(`rem:ou:cts:mixture`). -/
def ouCtsJumpLawAlphaZero (β a : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (ouCtsJumpPDFAlphaZero β a x)

/-- Definitional unfolding of `ouCtsJumpLawAlphaZero`. -/
theorem ouCtsJumpLawAlphaZero_def (β a : ℝ) : ouCtsJumpLawAlphaZero β a =
    volume.withDensity fun x ↦ ENNReal.ofReal (ouCtsJumpPDFAlphaZero β a x) := rfl

private lemma continuousOn_mixKernelAlphaZero_Icc {β a x : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hx : 0 < x) :
    ContinuousOn (fun v : ℝ ↦ gammaPDFReal 1 (β * v) x * ouCtsMixRatePDFAlphaZero a v)
      (Icc 1 (1 / a)) := by
  have hlog : Real.log a ≠ 0 := (Real.log_neg ha0 ha1).ne
  have hg : ContinuousOn (fun v : ℝ ↦ gammaPDFReal 1 (β * v) x) (Icc 1 (1 / a)) :=
    (by fun_prop : Continuous fun v : ℝ ↦ (β * v) ^ (1 : ℝ) / Real.Gamma 1 * x ^ ((1 : ℝ) - 1) *
      Real.exp (-(β * v * x))).continuousOn.congr fun _ _ ↦ gammaPDFReal_of_nonneg hx.le
  have hr : ContinuousOn (ouCtsMixRatePDFAlphaZero a) (Icc 1 (1 / a)) :=
    ((continuousOn_const.mul (ContinuousOn.log continuousOn_id
      fun _ (hv : _ ∈ Icc (1 : ℝ) (1 / a)) ↦ (zero_lt_one.trans_le hv.1).ne')).div
      (continuousOn_id.mul continuousOn_const) fun _ (hv : _ ∈ Icc (1 : ℝ) (1 / a)) ↦
        mul_ne_zero (zero_lt_one.trans_le hv.1).ne' (pow_ne_zero 2 hlog)).congr
      fun _ hv ↦ ouCtsMixRatePDFAlphaZero_of_mem hv
  exact hg.mul hr

/-- Exponential rate-mixture representation of `ouCtsJumpLawAlphaZero` (`rem:ou:cts:mixture`). -/
theorem ouCtsJumpLawAlphaZero_eq_bind_gammaMeasure {β a : ℝ} (hβ : 0 < β) (ha0 : 0 < a)
    (ha1 : a < 1) :
    ouCtsJumpLawAlphaZero β a =
      (ouCtsMixRateMeasureAlphaZero a).bind fun v ↦ gammaMeasure 1 (β * v) := by
  have := isProbabilityMeasure_ouCtsMixRateMeasureAlphaZero ha0 ha1
  have hle : (1 : ℝ) ≤ 1 / a := (one_lt_one_div ha0 ha1).le
  let f : ℝ → ℝ → ℝ≥0∞ := fun v x ↦ gammaPDF 1 (β * v) x
  have hf_meas : Measurable f.uncurry :=
    measurable_uncurry_gammaPDF.comp
      ((measurable_const.prodMk (measurable_const.mul measurable_fst)).prodMk measurable_snd)
  have hbind := Measure.bind_withDensity (ouCtsMixRateMeasureAlphaZero a) volume hf_meas
  have hK : (fun v ↦ volume.withDensity (f v)) = fun v ↦ gammaMeasure 1 (β * v) := by
    ext v s _; rw [gammaMeasure_eq_withDensity_ofReal]; rfl
  rw [hK] at hbind; rw [hbind, ouCtsJumpLawAlphaZero_def]
  refine withDensity_congr_ae ?_
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx_ne
  rcases lt_or_gt_of_ne hx_ne with hx_neg | hx_pos
  · rw [ouCtsJumpPDFAlphaZero_of_nonpos _ _ hx_neg.le, ENNReal.ofReal_zero]
    simp [f, gammaPDF_of_neg hx_neg]
  · have hfx : Measurable fun v ↦ f v x := hf_meas.comp (measurable_id.prodMk measurable_const)
    have hmeas_r : Measurable (ouCtsMixRatePDFAlphaZero a) := by
      unfold ouCtsMixRatePDFAlphaZero
      exact Measurable.ite ((measurableSet_le measurable_const measurable_id).inter
        (measurableSet_le measurable_id measurable_const)) (by fun_prop) measurable_const
    rw [ouCtsMixRateMeasureAlphaZero_def,
      lintegral_withDensity_eq_lintegral_mul _ hmeas_r.ennreal_ofReal hfx]
    let G : ℝ → ℝ := (Icc 1 (1 / a)).indicator fun v ↦
      gammaPDFReal 1 (β * v) x * ouCtsMixRatePDFAlphaZero a v
    have hG_int : Integrable G := (continuousOn_mixKernelAlphaZero_Icc ha0 ha1 hx_pos
      ).integrableOn_Icc.integrable_indicator measurableSet_Icc
    have hG_nn : ∀ v, 0 ≤ G v := fun v ↦ by
      dsimp [G]; by_cases hv : v ∈ Icc 1 (1 / a)
      · rw [indicator_of_mem hv]
        exact mul_nonneg (gammaPDFReal_nonneg zero_lt_one
          (mul_pos hβ (zero_lt_one.trans_le hv.1)) x) (ouCtsMixRatePDFAlphaZero_nonneg a v)
      · rw [indicator_of_notMem hv]
    have hcongr : ∀ v, ENNReal.ofReal (ouCtsMixRatePDFAlphaZero a v) * f v x =
        ENNReal.ofReal (G v) := fun v ↦ by
      dsimp [f, G]; by_cases hv : v ∈ Icc 1 (1 / a)
      · rw [indicator_of_mem hv, gammaPDF,
          ← ENNReal.ofReal_mul (ouCtsMixRatePDFAlphaZero_nonneg a v), mul_comm]
      · rw [ouCtsMixRatePDFAlphaZero_of_notMem hv, ENNReal.ofReal_zero, zero_mul,
          indicator_of_notMem hv, ENNReal.ofReal_zero]
    simp_rw [Pi.mul_apply, hcongr]
    rw [← ofReal_integral_eq_lintegral_ofReal hG_int (ae_of_all _ hG_nn),
      integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hle, ouCtsJumpPDFAlphaZero_of_pos _ _ hx_pos]

/-- `ouCtsJumpLawAlphaZero β a` is a probability measure. -/
theorem isProbabilityMeasure_ouCtsJumpLawAlphaZero {β a : ℝ} (hβ : 0 < β) (ha0 : 0 < a)
    (ha1 : a < 1) : IsProbabilityMeasure (ouCtsJumpLawAlphaZero β a) := by
  have := isProbabilityMeasure_ouCtsMixRateMeasureAlphaZero ha0 ha1
  let f : ℝ → ℝ → ℝ≥0∞ := fun v x ↦ gammaPDF 1 (β * v) x
  have hf_meas : Measurable f.uncurry :=
    measurable_uncurry_gammaPDF.comp
      ((measurable_const.prodMk (measurable_const.mul measurable_fst)).prodMk measurable_snd)
  have hbind := Measure.bind_withDensity (ouCtsMixRateMeasureAlphaZero a) volume hf_meas
  have hK : (fun v ↦ volume.withDensity (f v)) = fun v ↦ gammaMeasure 1 (β * v) := by
    ext v s _; rw [gammaMeasure_eq_withDensity_ofReal]; rfl
  rw [ouCtsJumpLawAlphaZero_eq_bind_gammaMeasure hβ ha0 ha1, ← hK, hbind]
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← lintegral_lintegral_swap hf_meas.aemeasurable]
  have hae1 : ∀ᵐ v ∂ouCtsMixRateMeasureAlphaZero a, (∫⁻ x, f v x) = 1 := by
    rw [ae_iff]
    refine measure_mono_null (t := (Icc 1 (1 / a))ᶜ) (fun v hv hv_mem ↦ hv ?_) ?_
    · have := isProbabilityMeasure_gammaMeasure (a := 1) (r := β * v) zero_lt_one
        (mul_pos hβ (zero_lt_one.trans_le hv_mem.1))
      have hm1 : gammaMeasure 1 (β * v) univ = 1 := measure_univ
      rwa [← congrFun hK v, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hm1
    · rw [ouCtsMixRateMeasureAlphaZero_def, withDensity_apply _ measurableSet_Icc.compl,
        setLIntegral_congr_fun measurableSet_Icc.compl fun _ hv ↦ by
          rw [ouCtsMixRatePDFAlphaZero_of_notMem hv, ENNReal.ofReal_zero], lintegral_zero]
  rw [lintegral_congr_ae hae1, lintegral_const, one_mul, measure_univ]

private lemma exp_sub_one_le_mul_exp {u : ℝ} (hu : 0 ≤ u) : Real.exp u - 1 ≤ u * Real.exp u := by
  let g : ℝ → ℝ := fun t ↦ t * Real.exp t - (Real.exp t - 1)
  have hg_mono : MonotoneOn g (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (by fun_prop : Continuous g).continuousOn (by fun_prop : Differentiable ℝ g).differentiableOn
    fun t ht ↦ by
      have hd : HasDerivAt g (t * Real.exp t) t := by
        convert ((hasDerivAt_id' t).mul (Real.hasDerivAt_exp t)).sub
          ((Real.hasDerivAt_exp t).sub_const 1) using 1; ring
      rw [hd.deriv]; exact mul_nonneg (interior_subset ht) (Real.exp_pos t).le
  have := hg_mono (mem_Ici.mpr le_rfl) hu hu; dsimp [g] at this; norm_num at this; linarith

/-- **Remark 2 (`rem:ou:cts:mixture`) $\alpha \to 0^+$ jump PDF limit**: for fixed
$x > 0$, $\beta > 0$, $0 < a < 1$, $f_J(x) \to f_{J,0}(x)$ as $\alpha \to 0^+$. -/
theorem tendsto_ouCtsJumpPDF_alpha_zero {β a x : ℝ} (hβ : 0 < β) (ha0 : 0 < a) (ha1 : a < 1)
    (hx : 0 < x) :
    Tendsto (fun α ↦ ouCtsJumpPDF α β a x) (𝓝[>] 0) (𝓝 (ouCtsJumpPDFAlphaZero β a x)) := by
  have hle : (1 : ℝ) ≤ 1 / a := (one_lt_one_div ha0 ha1).le
  have hlog_ne : Real.log a ≠ 0 := (Real.log_neg ha0 ha1).ne
  have hΓ_lim : Tendsto (fun α : ℝ ↦ Real.Gamma (1 - α)) (𝓝[>] 0) (𝓝 1) := by
    have hc1 : ContinuousAt Real.Gamma 1 :=
      (Real.differentiableAt_Gamma fun m ↦ by linarith).continuousAt
    have hsub : Tendsto (fun α : ℝ ↦ 1 - α) (𝓝[>] 0) (𝓝 1) := by
      simpa using ((by fun_prop : Continuous fun α : ℝ ↦ 1 - α).continuousWithinAt
        (s := Ioi 0) (x := (0 : ℝ))).tendsto
    simpa [Function.comp_def] using hc1.tendsto.comp hsub
  let C1 : ℝ := max 1 (β / a) * 2 * max 1 x⁻¹
  let C2 : ℝ := (Real.log (1 / a) * (1 / a) ^ (1 / 2 : ℝ)) / ((Real.log a) ^ 2 / 4)
  let C : ℝ := C1 * C2
  have hF_meas : ∀ᶠ α in 𝓝[>] (0 : ℝ), AEStronglyMeasurable
      (fun v ↦ gammaPDFReal (1 - α) (β * v) x * ouCtsMixRatePDF a α v)
      (volume.restrict (Set.uIoc 1 (1 / a))) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with α _
    rw [uIoc_of_le hle]
    have hc_g : ContinuousOn (fun v : ℝ ↦ gammaPDFReal (1 - α) (β * v) x) (Ioc 1 (1 / a)) :=
      (((ContinuousOn.rpow_const (continuousOn_const.mul continuousOn_id)
        fun _ (hv : _ ∈ Ioc (1 : ℝ) (1 / a)) ↦
          Or.inl (mul_pos hβ (zero_lt_one.trans hv.1)).ne').div_const _).mul
        continuousOn_const |>.mul (by fun_prop)).congr fun _ _ ↦ gammaPDFReal_of_nonneg hx.le
    have hc_r : ContinuousOn (ouCtsMixRatePDF a α) (Ioc 1 (1 / a)) :=
      (continuousOn_const.mul (((ContinuousOn.rpow_const continuousOn_id
        fun _ (hv : _ ∈ Ioc (1 : ℝ) (1 / a)) ↦
          Or.inl (zero_lt_one.trans hv.1).ne').sub continuousOn_const).div continuousOn_id
        fun _ (hv : _ ∈ Ioc (1 : ℝ) (1 / a)) ↦ (zero_lt_one.trans hv.1).ne')).congr
        fun _ hv ↦ ouCtsMixRatePDF_of_mem (Ioc_subset_Icc_self hv)
    exact (hc_g.mul hc_r).aestronglyMeasurable measurableSet_Ioc
  have hF_bd : ∀ᶠ α in 𝓝[>] (0 : ℝ), ∀ᵐ v ∂volume.restrict (Set.uIoc 1 (1 / a)),
      ‖gammaPDFReal (1 - α) (β * v) x * ouCtsMixRatePDF a α v‖ ≤ C := by
    have h1 := Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)
    have h2 := hΓ_lim.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    have hlog_sq : 0 < (Real.log a) ^ 2 := sq_pos_of_ne_zero hlog_ne
    have h3 := (tendsto_ouCtsMixDenom_div_sq ha0 ha1.ne).eventually
      (eventually_gt_nhds (by linarith : (Real.log a) ^ 2 / 4 < (Real.log a) ^ 2 * (1 / 2)))
    filter_upwards [h1, h2, h3] with α hα hΓ hden
    rw [ae_restrict_iff' measurableSet_uIoc]; filter_upwards with v hv
    rw [uIoc_of_le hle] at hv; have hvc := Ioc_subset_Icc_self hv
    have hv0 : 0 < v := zero_lt_one.trans hv.1
    have hg_nn : 0 ≤ gammaPDFReal (1 - α) (β * v) x :=
      gammaPDFReal_nonneg (by linarith [hα.2]) (mul_pos hβ hv0) x
    have hr_nn : 0 ≤ ouCtsMixRatePDF a α v := ouCtsMixRatePDF_nonneg ha0 ha1 hα.1 v
    have hg_le : gammaPDFReal (1 - α) (β * v) x ≤ C1 := by
      rw [gammaPDFReal_of_nonneg hx.le, show (1 - α : ℝ) - 1 = -α by ring]
      have hbv_le : (β * v) ^ (1 - α) ≤ max 1 (β / a) := by
        rcases le_total (β * v) 1 with hle1 | hge1
        · exact (Real.rpow_le_one (mul_nonneg hβ.le hv0.le) hle1 (by linarith [hα.2])).trans
            (le_max_left 1 _)
        · exact (Real.rpow_le_rpow_of_exponent_le hge1 (sub_le_self 1 hα.1.le)).trans
            (by rw [Real.rpow_one]
                exact ((mul_le_mul_of_nonneg_left hvc.2 hβ.le).trans_eq (by ring)).trans
                  (le_max_right 1 _))
      have hΓ_inv : (Real.Gamma (1 - α))⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) two_pos]; linarith
      have hx_le : x ^ (-α) ≤ max 1 x⁻¹ := by
        rcases le_total 1 x with hx1 | hx1
        · exact (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith [hα.1])).trans
            (le_max_left 1 _)
        · calc x ^ (-α) ≤ x ^ (-1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith [hα.2])
            _ = x⁻¹ := Real.rpow_neg_one x
            _ ≤ max 1 x⁻¹ := le_max_right 1 _
      have hexp : Real.exp (-(β * v * x)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      calc (β * v) ^ (1 - α) / Real.Gamma (1 - α) * x ^ (-α) * Real.exp (-(β * v * x))
          ≤ max 1 (β / a) * 2 * max 1 x⁻¹ * 1 := by
            rw [div_eq_mul_inv]; gcongr
        _ = C1 := by dsimp [C1]; ring
    have hr_le : ouCtsMixRatePDF a α v ≤ C2 := by
      have ha_le : a ^ α ≤ 1 := Real.rpow_le_one ha0.le ha1.le hα.1.le
      have hv_exp : (v ^ α - 1) / (α * v) ≤ Real.log (1 / a) * (1 / a) ^ (1 / 2 : ℝ) := by
        have h1 : v ^ α - 1 ≤ α * Real.log v * v ^ α := by
          rw [Real.rpow_def_of_pos hv0, mul_comm (Real.log v) α]
          simpa [Real.rpow_def_of_pos hv0, mul_comm (Real.log v) α] using
            exp_sub_one_le_mul_exp (mul_nonneg hα.1.le (Real.log_nonneg hvc.1))
        have hvα : v ^ α ≤ (1 / a) ^ (1 / 2 : ℝ) :=
          (Real.rpow_le_rpow hv0.le hvc.2 hα.1.le).trans
            (Real.rpow_le_rpow_of_exponent_le hle hα.2.le)
        have hlogv : Real.log v ≤ Real.log (1 / a) := Real.log_le_log hv0 hvc.2
        have hdiv : (v ^ α - 1) / (α * v) ≤ (v ^ α - 1) / α :=
          div_le_div_of_nonneg_left (sub_nonneg.mpr (Real.one_le_rpow hvc.1 hα.1.le))
            hα.1 (le_mul_of_one_le_right hα.1.le hvc.1)
        refine hdiv.trans ?_
        rw [div_le_iff₀ hα.1]
        calc v ^ α - 1 ≤ α * Real.log v * v ^ α := h1
          _ ≤ α * Real.log (1 / a) * (1 / a) ^ (1 / 2 : ℝ) := by
            have hα_nn : 0 ≤ α := hα.1.le
            have hlog_nn : 0 ≤ Real.log (1 / a) := Real.log_nonneg hle
            have hlogv_nn : 0 ≤ Real.log v := Real.log_nonneg hvc.1
            have hvα_nn : 0 ≤ v ^ α := Real.rpow_nonneg hv0.le α
            rw [mul_assoc, mul_assoc]; gcongr
          _ = Real.log (1 / a) * (1 / a) ^ (1 / 2 : ℝ) * α := by ring
      have heq_r : ouCtsMixRatePDF a α v = a ^ α * ((v ^ α - 1) / (α * v)) /
          ((1 - a ^ α + a ^ α * Real.log (a ^ α)) / α ^ 2) := by
        rw [ouCtsMixRatePDF_of_mem hvc]; field_simp [hα.1.ne', hv0.ne']
      have hrhs_nn : 0 ≤ Real.log (1 / a) * (1 / a) ^ (1 / 2 : ℝ) :=
        mul_nonneg (Real.log_nonneg hle) (by positivity)
      rw [heq_r]
      refine div_le_div₀ hrhs_nn ?_ (by positivity) hden.le
      calc a ^ α * ((v ^ α - 1) / (α * v)) ≤ 1 * (Real.log (1 / a) * (1 / a) ^ (1 / 2 : ℝ)) := by
            have := div_nonneg (sub_nonneg.mpr (Real.one_le_rpow hvc.1 hα.1.le))
              (mul_nonneg hα.1.le hv0.le)
            gcongr
        _ = Real.log (1 / a) * (1 / a) ^ (1 / 2 : ℝ) := one_mul _
    rw [Real.norm_of_nonneg (mul_nonneg hg_nn hr_nn)]
    exact mul_le_mul hg_le hr_le hr_nn (by dsimp [C1]; positivity)
  have hF_lim : ∀ᵐ v ∂volume.restrict (Set.uIoc 1 (1 / a)), Tendsto
      (fun α ↦ gammaPDFReal (1 - α) (β * v) x * ouCtsMixRatePDF a α v) (𝓝[>] 0)
      (𝓝 (gammaPDFReal 1 (β * v) x * ouCtsMixRatePDFAlphaZero a v)) := by
    rw [ae_restrict_iff' measurableSet_uIoc]; filter_upwards with v hv
    rw [uIoc_of_le hle] at hv; have hvc := Ioc_subset_Icc_self hv
    have hv0 : 0 < v := zero_lt_one.trans hv.1
    have hg_tend : Tendsto (fun α : ℝ ↦ gammaPDFReal (1 - α) (β * v) x) (𝓝[>] 0)
        (𝓝 (gammaPDFReal 1 (β * v) x)) := by
      have hbv0 : 0 < β * v := mul_pos hβ hv0
      have hcont : Continuous fun α : ℝ ↦
          (β * v) ^ (1 - α) * x ^ ((1 - α) - 1) * Real.exp (-(β * v * x)) := by
        have h1 : Continuous fun α : ℝ ↦ (β * v) ^ (1 - α) := by
          rw [show (fun α : ℝ ↦ (β * v) ^ (1 - α)) = fun α ↦ Real.exp (Real.log (β * v) * (1 - α))
            from funext fun α ↦ Real.rpow_def_of_pos hbv0 (1 - α)]; fun_prop
        have h2 : Continuous fun α : ℝ ↦ x ^ ((1 - α) - 1) := by
          rw [show (fun α : ℝ ↦ x ^ ((1 - α) - 1)) =
            fun α ↦ Real.exp (Real.log x * ((1 - α) - 1)) from
            funext fun α ↦ Real.rpow_def_of_pos hx ((1 - α) - 1)]; fun_prop
        exact (h1.mul h2).mul continuous_const
      have hnum := (hcont.continuousWithinAt (s := Ioi 0) (x := (0 : ℝ))).tendsto
      have hquot : Tendsto (fun α : ℝ ↦
          (β * v) ^ (1 - α) * x ^ ((1 - α) - 1) * Real.exp (-(β * v * x)) / Real.Gamma (1 - α))
          (𝓝[>] 0) (𝓝 ((β * v) ^ (1 - (0 : ℝ)) * x ^ ((1 - (0 : ℝ)) - 1) *
            Real.exp (-(β * v * x)) / 1)) := hnum.div hΓ_lim one_ne_zero
      simp only [sub_zero, Real.rpow_one, div_one] at hquot
      refine hquot.congr' (Eventually.of_forall fun α ↦ ?_) |>.trans ?_
      · rw [gammaPDFReal_of_nonneg hx.le]; ring
      · rw [gammaPDFReal_of_nonneg hx.le, Real.rpow_one, Real.Gamma_one, div_one, sub_self,
          Real.rpow_zero]
    have hr_tend : Tendsto (fun α ↦ ouCtsMixRatePDF a α v) (𝓝[>] 0)
        (𝓝 (ouCtsMixRatePDFAlphaZero a v)) := by
      simpa only [ouCtsMixRatePDFAlphaZero_of_mem hvc] using
        tendsto_ouCtsMixRatePDF_alpha_zero ha0 ha1 hvc
    exact hg_tend.mul hr_tend
  have hF_bd' : ∀ᶠ α in 𝓝[>] (0 : ℝ), ∀ᵐ v, v ∈ Set.uIoc 1 (1 / a) →
      ‖gammaPDFReal (1 - α) (β * v) x * ouCtsMixRatePDF a α v‖ ≤ C := by
    filter_upwards [hF_bd] with α hα
    rwa [ae_restrict_iff' measurableSet_uIoc] at hα
  have hF_lim' : ∀ᵐ v, v ∈ Set.uIoc 1 (1 / a) → Tendsto
      (fun α ↦ gammaPDFReal (1 - α) (β * v) x * ouCtsMixRatePDF a α v) (𝓝[>] 0)
      (𝓝 (gammaPDFReal 1 (β * v) x * ouCtsMixRatePDFAlphaZero a v)) := by
    rwa [ae_restrict_iff' measurableSet_uIoc] at hF_lim
  have hlim :=
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound := fun _ ↦ C)
      hF_meas hF_bd' intervalIntegrable_const hF_lim'
  rw [ouCtsJumpPDFAlphaZero_of_pos _ _ hx]
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with α _
  exact (ouCtsJumpPDF_eq_integral_gammaPDFReal ha0 ha1 hx).symm

/-- Pointwise Lévy density decomposition of the $\alpha = 0$ (OU-gamma) transition law
(`prop:ou:ts` at $\alpha = 0$). -/
theorem ouTransitionLevyDensity_ctsLevyDensity_alpha_zero {T b c β t : ℝ} (hβ : 0 < β)
    (hT : 0 < T) (hb : 0 < b) (ht : 0 < t) (x : ℝ) :
    let a := Real.exp (-b * t)
    ouTransitionLevyDensity (ctsLevyDensity 0 β c) T b t x =
      ctsLevyDensity 0 (β / a) (-c * Real.log a / (T * b)) x +
        (c * (Real.log a) ^ 2 / (2 * T * b)) * ouCtsJumpPDFAlphaZero β a x := by
  intro a
  have ha0 : 0 < a := Real.exp_pos _; have ha1 : a < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hle : (1 : ℝ) ≤ 1 / a := (one_lt_one_div ha0 ha1).le
  have hlog : Real.log a ≠ 0 := (Real.log_neg ha0 ha1).ne
  by_cases hx : 0 < x
  · have hxa : x ≤ x / a := (le_div_iff₀ ha0).mpr (by nlinarith)
    rw [ouTransitionLevyDensity_of_pos _ _ _ _ hx, abs_of_pos hx, ctsLevyDensity_of_pos _ _ _ hx,
      ouCtsJumpPDFAlphaZero_of_pos _ _ hx, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hxa]
    have hcomp := intervalIntegral.integral_comp_mul_right (ctsLevyDensity 0 β c) hx.ne'
      (a := (1 : ℝ)) (b := 1 / a)
    simp only [one_mul, div_mul_eq_mul_div, smul_eq_mul] at hcomp
    have hint_sub : ∫ y in x..(x / a), ctsLevyDensity 0 β c y =
        x * ∫ w in (1 : ℝ)..(1 / a), c * Real.exp (-(β * w * x)) / (x * w) := by
      have h1 := congrArg (x * ·) hcomp; rw [← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul] at h1
      rw [← h1]; congr 1
      refine intervalIntegral.integral_congr fun w hw ↦ ?_; rw [uIcc_of_le hle] at hw
      have hw0 : 0 < w := zero_lt_one.trans_le hw.1
      rw [ctsLevyDensity_of_pos _ _ _ (mul_pos hw0 hx), add_zero, Real.rpow_one,
        show β * (w * x) = β * w * x by ring, mul_comm w x]
    rw [hint_sub]
    have hii_base : IntervalIntegrable (fun w : ℝ ↦ (1 : ℝ) / w) volume 1 (1 / a) :=
      (continuousOn_const.div continuousOn_id fun _ (hw : _ ∈ Icc (1 : ℝ) (1 / a)) ↦
        (zero_lt_one.trans_le hw.1).ne').intervalIntegrable_of_Icc hle
    have hw_int : ∫ w in (1 : ℝ)..(1 / a), (1 : ℝ) / w = -Real.log a := by
      have hd : ∀ w ∈ uIcc (1 : ℝ) (1 / a), HasDerivAt Real.log (1 / w) w := fun w hw ↦ by
        rw [uIcc_of_le hle] at hw
        simpa [one_div] using Real.hasDerivAt_log (zero_lt_one.trans_le hw.1).ne'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hii_base, Real.log_one, sub_zero,
        one_div, Real.log_inv]
    have hii2 : IntervalIntegrable
        (fun w : ℝ ↦ c * ((Real.exp (-(β * w * x)) - Real.exp (-(β * x / a))) / (x * w)))
        volume 1 (1 / a) :=
      (((ContinuousOn.sub (by fun_prop) continuousOn_const).div
        (continuousOn_const.mul continuousOn_id) fun _ (hw : _ ∈ Icc (1 : ℝ) (1 / a)) ↦
          mul_ne_zero hx.ne' (zero_lt_one.trans_le hw.1).ne').intervalIntegrable_of_Icc
        hle).const_mul c
    have hsplit : ∫ w in (1 : ℝ)..(1 / a), c * Real.exp (-(β * w * x)) / (x * w) =
        (c * Real.exp (-(β * x / a)) / x) * (-Real.log a) +
          c * ∫ w in (1 : ℝ)..(1 / a),
            (Real.exp (-(β * w * x)) - Real.exp (-(β * x / a))) / (x * w) := by
      rw [← hw_int, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hii_base.const_mul _) hii2]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    let F : ℝ → ℝ := fun w ↦ Real.log w * (Real.exp (-(β * w * x)) - Real.exp (-(β * x / a)))
    let g₁ : ℝ → ℝ := fun w ↦ (Real.exp (-(β * w * x)) - Real.exp (-(β * x / a))) / w
    let g₂ : ℝ → ℝ := fun w ↦ Real.log w * (β * x * Real.exp (-(β * w * x)))
    have hderiv : ∀ w ∈ uIcc (1 : ℝ) (1 / a), HasDerivAt F (g₁ w - g₂ w) w := fun w hw ↦ by
      rw [uIcc_of_le hle] at hw; have hw0 : 0 < w := zero_lt_one.trans_le hw.1
      have hd1 : HasDerivAt Real.log (1 / w) w := by
        simpa [one_div] using Real.hasDerivAt_log hw0.ne'
      have hd2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-(β * u * x)) - Real.exp (-(β * x / a)))
          (-(β * x * Real.exp (-(β * w * x)))) w := by
        have he : HasDerivAt (fun u : ℝ ↦ -(β * u * x)) (-(β * x)) w :=
          ((((hasDerivAt_id' w).const_mul β).mul_const x).fun_neg).congr_deriv (by ring)
        simpa [mul_comm, mul_left_comm, mul_assoc] using he.exp.sub_const (Real.exp (-(β * x / a)))
      convert hd1.mul hd2 using 1; dsimp [F, g₁, g₂]; ring
    have hg₁ : IntervalIntegrable g₁ volume 1 (1 / a) :=
      ((ContinuousOn.sub (by fun_prop) continuousOn_const).div continuousOn_id
        fun _ (hw : _ ∈ Icc (1 : ℝ) (1 / a)) ↦
          (zero_lt_one.trans_le hw.1).ne').intervalIntegrable_of_Icc hle
    have hg₂ : IntervalIntegrable g₂ volume 1 (1 / a) :=
      ((ContinuousOn.log continuousOn_id fun _ (hw : _ ∈ Icc (1 : ℝ) (1 / a)) ↦
        (zero_lt_one.trans_le hw.1).ne').mul (by fun_prop)).intervalIntegrable_of_Icc hle
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg₁.sub hg₂)
    rw [show F 1 = 0 by simp [F], show F (1 / a) = 0 by
      dsimp [F]; rw [show -(β * (1 / a) * x) = -(β * x / a) by ring, sub_self, mul_zero],
      sub_zero, intervalIntegral.integral_sub hg₁ hg₂, sub_eq_zero] at hftc
    have hibp : ∫ w in (1 : ℝ)..(1 / a),
        (Real.exp (-(β * w * x)) - Real.exp (-(β * x / a))) / (x * w) =
        ∫ v in (1 : ℝ)..(1 / a), Real.log v * (β * Real.exp (-(β * v * x))) := by
      have hpull : ∫ w in (1 : ℝ)..(1 / a),
          (Real.exp (-(β * w * x)) - Real.exp (-(β * x / a))) / (x * w) =
          x⁻¹ * ∫ w in (1 : ℝ)..(1 / a), g₁ w := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp [g₁]; ring
      rw [hpull, hftc, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun v _ ↦ by dsimp [g₂]; field_simp [hx.ne']
    have hRHS : ∫ v in (1 : ℝ)..(1 / a),
        gammaPDFReal 1 (β * v) x * ouCtsMixRatePDFAlphaZero a v =
        (2 / (Real.log a) ^ 2) *
          ∫ v in (1 : ℝ)..(1 / a), Real.log v * (β * Real.exp (-(β * v * x))) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun v hv ↦ ?_; rw [uIcc_of_le hle] at hv
      have hv0 : 0 < v := zero_lt_one.trans_le hv.1
      rw [gammaPDFReal_of_nonneg hx.le, ouCtsMixRatePDFAlphaZero_of_mem hv, Real.rpow_one,
        Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]
      field_simp [hv0.ne', hlog]
    rw [hsplit, hibp, hRHS, add_zero, Real.rpow_one, show -(β / a * x) = -(β * x / a) by ring]
    field_simp [hT.ne', hb.ne', hx.ne', hlog]
  · rcases (not_lt.mp hx).eq_or_lt with rfl | hxn
    · simp [ouCtsJumpPDFAlphaZero_of_nonpos]
    · rw [ouTransitionLevyDensity_of_neg _ _ _ _ hxn,
        setIntegral_eq_zero_of_forall_eq_zero fun _ (hy : _ ∈ Icc _ _) ↦
          ctsLevyDensity_of_nonpos _ _ _ (hy.2.trans hxn.le), zero_div,
        ctsLevyDensity_of_nonpos _ _ _ hxn.le, ouCtsJumpPDFAlphaZero_of_nonpos _ _ hxn.le,
        mul_zero, add_zero]

private lemma measurable_ouCtsJumpPDFAlphaZero {β a : ℝ} (hβ : 0 < β) (ha0 : 0 < a)
    (ha1 : a < 1) : Measurable (ouCtsJumpPDFAlphaZero β a) := by
  have hle : (1 : ℝ) ≤ 1 / a := (one_lt_one_div ha0 ha1).le
  let M : ℝ := ∫ v in (1 : ℝ)..(1 / a), (β * v) ^ 2 * ouCtsMixRatePDFAlphaZero a v
  have hii_M : IntervalIntegrable (fun v ↦ (β * v) ^ 2 * ouCtsMixRatePDFAlphaZero a v)
      volume 1 (1 / a) := by
    refine ContinuousOn.intervalIntegrable_of_Icc hle ?_
    exact ((continuousOn_const.mul continuousOn_id).pow 2).mul
      (((continuousOn_const.mul (ContinuousOn.log continuousOn_id
        fun _ (hv : _ ∈ Icc (1 : ℝ) (1 / a)) ↦ (zero_lt_one.trans_le hv.1).ne')).div
        (continuousOn_id.mul continuousOn_const) fun _ (hv : _ ∈ Icc (1 : ℝ) (1 / a)) ↦
          mul_ne_zero (zero_lt_one.trans_le hv.1).ne'
            (pow_ne_zero 2 (Real.log_neg ha0 ha1).ne)).congr
        fun _ hv ↦ ouCtsMixRatePDFAlphaZero_of_mem hv)
  have hcont : ContinuousOn (ouCtsJumpPDFAlphaZero β a) (Ioi 0) := by
    intro x hx; rw [Metric.continuousWithinAt_iff]; intro ε hε
    refine ⟨ε / (|M| + 1), by positivity, fun y hy hxy ↦ ?_⟩
    have hdiff : ouCtsJumpPDFAlphaZero β a y - ouCtsJumpPDFAlphaZero β a x =
        ∫ v in (1 : ℝ)..(1 / a),
          gammaPDFReal 1 (β * v) y * ouCtsMixRatePDFAlphaZero a v -
          gammaPDFReal 1 (β * v) x * ouCtsMixRatePDFAlphaZero a v := by
      rw [ouCtsJumpPDFAlphaZero_of_pos _ _ hy, ouCtsJumpPDFAlphaZero_of_pos _ _ hx,
        ← intervalIntegral.integral_sub
          ((continuousOn_mixKernelAlphaZero_Icc ha0 ha1 hy).intervalIntegrable_of_Icc hle)
          ((continuousOn_mixKernelAlphaZero_Icc ha0 ha1 hx).intervalIntegrable_of_Icc hle)]
    have hbd : ‖∫ v in (1 : ℝ)..(1 / a),
        gammaPDFReal 1 (β * v) y * ouCtsMixRatePDFAlphaZero a v -
        gammaPDFReal 1 (β * v) x * ouCtsMixRatePDFAlphaZero a v‖ ≤
        ∫ v in (1 : ℝ)..(1 / a), |y - x| * ((β * v) ^ 2 * ouCtsMixRatePDFAlphaZero a v) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hle ?_ (hii_M.const_mul |y - x|)
      filter_upwards with v hv
      have hv0 : 0 < v := zero_lt_one.trans hv.1
      rw [gammaPDFReal_of_nonneg hy.le, gammaPDFReal_of_nonneg hx.le, Real.rpow_one,
        Real.Gamma_one, div_one, sub_self]
      simp only [Real.rpow_zero, mul_one]
      rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (ouCtsMixRatePDFAlphaZero_nonneg a v),
        ← mul_sub, abs_mul, abs_of_pos (mul_pos hβ hv0)]
      have hexp_lip : |Real.exp (-(β * v * y)) - Real.exp (-(β * v * x))| ≤ β * v * |y - x| := by
        have hstep : ∀ a b : ℝ, 0 ≤ a → a ≤ b → Real.exp (-a) - Real.exp (-b) ≤ b - a := by
          intro a b ha hab
          have h1 : 1 - (b - a) ≤ Real.exp (-(b - a)) := by
            linarith [Real.add_one_le_exp (-(b - a))]
          have h2 : Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
            rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
          rw [h2]
          exact (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le).trans
            (mul_le_of_le_one_left (sub_nonneg.mpr hab) (Real.exp_le_one_iff.mpr (by linarith)))
        have hbv_nn : 0 ≤ β * v := mul_nonneg hβ.le hv0.le
        rcases le_total y x with hyx | hxy'
        · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))),
            abs_of_nonpos (sub_nonpos.mpr hyx)]
          exact (hstep (β * v * y) (β * v * x) (mul_nonneg hbv_nn hy.le) (by nlinarith)).trans_eq
            (by ring)
        · rw [abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))),
            abs_of_nonneg (sub_nonneg.mpr hxy')]
          exact (hstep (β * v * x) (β * v * y) (mul_nonneg hbv_nn hx.le) (by nlinarith)).trans_eq
            (by ring)
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp_lip (mul_pos hβ hv0).le)
        (ouCtsMixRatePDFAlphaZero_nonneg a v)
      exact h1.trans_eq (by ring)
    have hM_nn : 0 ≤ M := intervalIntegral.integral_nonneg hle fun v hv ↦
      mul_nonneg (sq_nonneg _) (ouCtsMixRatePDFAlphaZero_nonneg a v)
    have hcalc : ∫ v in (1 : ℝ)..(1 / a), |y - x| * ((β * v) ^ 2 * ouCtsMixRatePDFAlphaZero a v) =
        |y - x| * M := intervalIntegral.integral_const_mul _ _
    have hbd' : |ouCtsJumpPDFAlphaZero β a y - ouCtsJumpPDFAlphaZero β a x| ≤ |y - x| * M := by
      simpa only [Real.norm_eq_abs, hdiff, hcalc] using hbd
    rw [Real.dist_eq] at hxy ⊢
    calc |ouCtsJumpPDFAlphaZero β a y - ouCtsJumpPDFAlphaZero β a x|
        ≤ |y - x| * M := hbd'
      _ ≤ (ε / (|M| + 1)) * M := mul_le_mul_of_nonneg_right hxy.le hM_nn
      _ < (ε / (M + 1)) * (M + 1) := by
          rw [abs_of_nonneg hM_nn]
          exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = ε := div_mul_cancel₀ ε (by positivity)
  refine measurable_of_Iio fun c ↦ ?_
  have hpre : ouCtsJumpPDFAlphaZero β a ⁻¹' Iio c =
      (Ioi 0 ∩ {x : ℝ | x ∈ Ioi 0 ∧ ouCtsJumpPDFAlphaZero β a x < c}) ∪
        (Iic 0 ∩ {x : ℝ | (0 : ℝ) < c}) := by
    ext x; simp only [mem_preimage, mem_Iio, mem_union, mem_inter_iff, mem_Ioi, mem_Iic,
      mem_ofPred_eq]
    by_cases hx : 0 < x <;> simp [hx, not_lt.mp, ouCtsJumpPDFAlphaZero_of_nonpos]
  rw [hpre]
  exact (measurableSet_Ioi.inter (hcont.isOpen_inter_preimage isOpen_Ioi isOpen_Iio).measurableSet
    ).union (measurableSet_Iic.inter (MeasurableSet.const _))

/-- **Proposition `prop:ou:ts` at $\alpha = 0$ (OU-gamma case, `rem:ou:cts:mixture`)**:
$\delta_{a x_0} \ast \mathcal{CTS}(0, \beta/a, -c \log a / (T b)) \ast
\mathrm{CP}(c (\log a)^2 / (2 T b), f_{J,0})$. -/
theorem prop_ou_ts_alpha_zero {T b c β t : ℝ} (hβ : 0 < β) (hc : 0 ≤ c) (hT : 0 < T)
    (hb : 0 < b) (ht : 0 < t) (x₀ : ℝ) :
    let a := Real.exp (-b * t)
    ouTransitionMeasure (ouCtsInnovationMeasure T b 0 β c t) b t x₀ =
      Measure.dirac (a * x₀) ∗ ctsLaw 0 (β / a) (-c * Real.log a / (T * b)) ∗
        compoundPoissonMeasure (Real.toNNReal (c * (Real.log a) ^ 2 / (2 * T * b)))
          (ouCtsJumpLawAlphaZero β a) := by
  intro a
  have ha0 : 0 < a := Real.exp_pos _; have ha1 : a < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hlog_pos : 0 < -Real.log a := neg_pos.mpr (Real.log_neg ha0 ha1)
  have hc1 : 0 ≤ -c * Real.log a / (T * b) := by
    rw [show -c * Real.log a = c * (-Real.log a) by ring]; positivity
  have hΛ : 0 ≤ c * (Real.log a) ^ 2 / (2 * T * b) := by positivity
  have hprobJ := isProbabilityMeasure_ouCtsJumpLawAlphaZero hβ ha0 ha1
  have hzeroJ : ouCtsJumpLawAlphaZero β a {0} = 0 := by
    rw [ouCtsJumpLawAlphaZero_def, withDensity_apply _ (measurableSet_singleton 0)]; simp
  have hfv₁ := isFiniteVariationLevyMeasure_ctsLevyMeasure zero_lt_one (div_pos hβ ha0) hc1
  have hfv₂ := isFiniteVariationLevyMeasure_smul (lam := c * (Real.log a) ^ 2 / (2 * T * b)) hzeroJ
  have hmeasJ := measurable_ouCtsJumpPDFAlphaZero hβ ha0 ha1
  have hsplit : (volume.withDensity fun x ↦
      ENNReal.ofReal (ouTransitionLevyDensity (ctsLevyDensity 0 β c) T b t x)) =
      ctsLevyMeasure 0 (β / a) (-c * Real.log a / (T * b)) +
        ENNReal.ofReal (c * (Real.log a) ^ 2 / (2 * T * b)) • ouCtsJumpLawAlphaZero β a := by
    have hsmul : ENNReal.ofReal (c * (Real.log a) ^ 2 / (2 * T * b)) •
          ouCtsJumpLawAlphaZero β a =
        volume.withDensity fun x ↦
          ENNReal.ofReal ((c * (Real.log a) ^ 2 / (2 * T * b)) *
            ouCtsJumpPDFAlphaZero β a x) := by
      ext s hs
      rw [smul_apply, smul_eq_mul, ouCtsJumpLawAlphaZero_def, withDensity_apply _ hs,
        withDensity_apply _ hs, ← lintegral_const_mul _ hmeasJ.ennreal_ofReal]
      exact setLIntegral_congr_fun hs fun _ _ ↦ (ENNReal.ofReal_mul hΛ).symm
    rw [hsmul, ctsLevyMeasure_def,
      ← withDensity_add_left (measurable_ctsLevyDensity _ _ _).ennreal_ofReal]
    refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only [Pi.add_apply]
    rw [← ENNReal.ofReal_add (ctsLevyDensity_nonneg _ _ hc1 x)
      (mul_nonneg hΛ (ouCtsJumpPDFAlphaZero_nonneg hβ ha0 ha1 x)),
      ouTransitionLevyDensity_ctsLevyDensity_alpha_zero hβ hT hb ht x]
  have hZ_eq : ouCtsInnovationMeasure T b 0 β c t =
      ctsLaw 0 (β / a) (-c * Real.log a / (T * b)) ∗
        compoundPoissonMeasure (Real.toNNReal (c * (Real.log a) ^ 2 / (2 * T * b)))
          (ouCtsJumpLawAlphaZero β a) := by
    rw [ouCtsInnovationMeasure_eq_pureJumpLevyMeasure zero_lt_one hβ hc hT hb ht.le,
      ctsLaw_eq_pureJumpLevyMeasure zero_lt_one (div_pos hβ ha0) hc1,
      ← pureJumpLevyMeasure_smul_eq_compoundPoisson hΛ _ hzeroJ,
      ← pureJumpLevyMeasure_add hfv₁ hfv₂]
    simp only [pureJumpLevyMeasure_def, add_zero, hsplit]
  rw [ouTransitionMeasure_def, hZ_eq, show x₀ * Real.exp (-b * t) = a * x₀ from mul_comm x₀ a]

end AlphaZeroLimit

section BilateralExtension

/-- Bilateral OU-CTS transition Lévy density splitting (`Remark 3`, Section 5). -/
theorem ouTransitionLevyDensity_bilateralCts (T b c α β₁ β₂ t x : ℝ) :
    ouTransitionLevyDensity (tsLevyDensity c α (bilateralCtsTemperingFn β₁ β₂)) T b t x =
      ouTransitionLevyDensity (ctsLevyDensity α β₁ c) T b t x +
        ouTransitionLevyDensity (ctsLevyDensity α β₂ c) T b t (-x) := by
  rcases lt_trichotomy x 0 with hxn | rfl | hxp
  · have hxp' : 0 < -x := neg_pos.mpr hxn
    rw [ouTransitionLevyDensity_of_neg _ _ _ _ hxn, ouTransitionLevyDensity_of_neg _ _ _ _ hxn,
      setIntegral_eq_zero_of_forall_eq_zero fun _ (hy : _ ∈ Icc _ _) ↦
        ctsLevyDensity_of_nonpos _ _ _ (hy.2.trans hxn.le), zero_div, zero_add,
      ouTransitionLevyDensity_of_pos _ _ _ _ hxp', abs_neg]
    congr 1
    have hmap_vol : (volume : Measure ℝ).map Neg.neg = volume := Measure.map_neg_eq_self volume
    have hmap_int : ∫ y in Icc (-x) (-x / Real.exp (-b * t)), ctsLevyDensity α β₂ c y =
        ∫ y in Neg.neg ⁻¹' Icc (-x) (-x / Real.exp (-b * t)), ctsLevyDensity α β₂ c (-y) := by
      conv_lhs => rw [← hmap_vol]
      exact setIntegral_map measurableSet_Icc
        (measurable_ctsLevyDensity α β₂ c).aestronglyMeasurable measurable_neg.aemeasurable
    rw [hmap_int]
    have hpre : Neg.neg ⁻¹' Icc (-x) (-x / Real.exp (-b * t)) =
        Icc (x / Real.exp (-b * t)) x := by
      ext y; simp only [mem_preimage, mem_Icc, neg_div]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    rw [hpre]
    refine setIntegral_congr_fun (E := ℝ)
      (measurableSet_Icc : MeasurableSet (Icc (x / Real.exp (-b * t)) x)) fun y hy ↦ ?_
    have hyn : y < 0 := lt_of_le_of_lt hy.2 hxn
    rw [tsLevyDensity_of_ne_zero _ _ _ hyn.ne, bilateralCtsTemperingFn_def,
      ite_eq_right (not_le.mpr hyn), abs_of_neg hyn,
      ctsLevyDensity_of_pos _ _ _ (neg_pos.mpr hyn), mul_neg, neg_neg]
  · simp
  · have hxn' : -x < 0 := neg_lt_zero.mpr hxp
    rw [ouTransitionLevyDensity_of_pos _ _ _ _ hxp, ouTransitionLevyDensity_of_pos _ _ _ _ hxp,
      ouTransitionLevyDensity_of_neg _ _ _ _ hxn',
      setIntegral_eq_zero_of_forall_eq_zero fun _ (hy : _ ∈ Icc _ _) ↦
        ctsLevyDensity_of_nonpos _ _ _ (hy.2.trans hxn'.le), zero_div, add_zero]
    congr 1
    refine setIntegral_congr_fun (E := ℝ)
      (measurableSet_Icc : MeasurableSet (Icc x (x / Real.exp (-b * t)))) fun y hy ↦ ?_
    have hyp : 0 < y := hxp.trans_le hy.1
    rw [tsLevyDensity_of_ne_zero _ _ _ hyp.ne', bilateralCtsTemperingFn_def,
      ite_eq_left hyp.le, abs_of_pos hyp, ctsLevyDensity_of_pos _ _ _ hyp]

/-- Measure-level splitting of the bilateral OU-CTS transition Lévy measure. -/
theorem bilateral_ouTransition_measure_eq {T b c α β₁ β₂ t : ℝ} (hc : 0 ≤ c) (hT : 0 < T)
    (hb : 0 < b) :
    (volume.withDensity fun x ↦ ENNReal.ofReal
      (ouTransitionLevyDensity (tsLevyDensity c α (bilateralCtsTemperingFn β₁ β₂)) T b t x)) =
      (volume.withDensity fun x ↦
        ENNReal.ofReal (ouTransitionLevyDensity (ctsLevyDensity α β₁ c) T b t x)) +
      (volume.withDensity fun x ↦
        ENNReal.ofReal (ouTransitionLevyDensity (ctsLevyDensity α β₂ c) T b t x)).map Neg.neg := by
  have hmap : (volume.withDensity fun x ↦
      ENNReal.ofReal (ouTransitionLevyDensity (ctsLevyDensity α β₂ c) T b t x)).map Neg.neg =
      volume.withDensity fun x ↦
        ENNReal.ofReal (ouTransitionLevyDensity (ctsLevyDensity α β₂ c) T b t (-x)) := by
    ext s hs
    rw [Measure.map_apply measurable_neg hs, withDensity_apply _ (measurable_neg hs),
      withDensity_apply _ hs]
    have hm : Measurable fun x : ℝ ↦
        ENNReal.ofReal (ouTransitionLevyDensity (ctsLevyDensity α β₂ c) T b t (-x)) :=
      ((measurable_ouTransitionLevyDensity (measurable_ctsLevyDensity α β₂ c)
        (ctsLevyDensity_nonneg α β₂ hc) T b t).comp measurable_neg).ennreal_ofReal
    have hstep := setLIntegral_map (μ := (volume : Measure ℝ)) hs hm measurable_neg
    rw [Measure.map_neg_eq_self] at hstep; rw [hstep]
    exact setLIntegral_congr_fun (measurable_neg hs) fun _ _ ↦ by simp
  rw [hmap, ← withDensity_add_left (measurable_ouTransitionLevyDensity
    (measurable_ctsLevyDensity α β₁ c) (ctsLevyDensity_nonneg α β₁ hc) T b t).ennreal_ofReal]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only [Pi.add_apply]
  rw [← ENNReal.ofReal_add (ouTransitionLevyDensity_nonneg (ctsLevyDensity_nonneg α β₁ hc)
      hT.le hb.le t x)
    (ouTransitionLevyDensity_nonneg (ctsLevyDensity_nonneg α β₂ hc) hT.le hb.le t (-x)),
    ouTransitionLevyDensity_bilateralCts]

/-- **Remark 3 (Bilateral OU-CTS extension)**: a bilateral OU-CTS transition law from $x_1 - x_2$
factors as the convolution of a positive OU-CTS transition law from $x_1$ and a negated independent
OU-CTS transition law from $x_2$. -/
theorem ouTransitionMeasure_bilateralCts_eq_conv {T b c α β₁ β₂ t : ℝ} (hc : 0 ≤ c)
    (hα1 : α < 1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hT : 0 < T) (hb : 0 < b) (ht : 0 ≤ t)
    (x₁ x₂ : ℝ) :
    let νB := volume.withDensity fun x ↦ ENNReal.ofReal
      (ouTransitionLevyDensity (tsLevyDensity c α (bilateralCtsTemperingFn β₁ β₂)) T b t x)
    let hfv₁ := (isSubordinatorLevyMeasure_iff_finiteVariation.mp
      (isSubordinatorLevyMeasure_ouTransitionLevyDensity (measurable_ctsLevyDensity α β₁ c)
        (ctsLevyDensity_nonneg α β₁ hc) (fun _ ↦ ctsLevyDensity_of_nonpos α β₁ c)
        (ctsLevyMeasure_def α β₁ c ▸ isSubordinatorLevyMeasure_ctsLevyMeasure hα1 hβ₁ hc)
        hT hb ht)).2
    let hfv₂ := (isSubordinatorLevyMeasure_iff_finiteVariation.mp
      (isSubordinatorLevyMeasure_ouTransitionLevyDensity (measurable_ctsLevyDensity α β₂ c)
        (ctsLevyDensity_nonneg α β₂ hc) (fun _ ↦ ctsLevyDensity_of_nonpos α β₂ c)
        (ctsLevyMeasure_def α β₂ c ▸ isSubordinatorLevyMeasure_ctsLevyMeasure hα1 hβ₂ hc)
        hT hb ht)).2
    have hfvB : IsFiniteVariationLevyMeasure νB := by
      dsimp only [νB]; rw [bilateral_ouTransition_measure_eq hc hT hb]
      exact isFiniteVariationLevyMeasure_add hfv₁ (isFiniteVariationLevyMeasure_map_neg hfv₂)
    ouTransitionMeasure (pureJumpLevyMeasure 0 νB hfvB) b t (x₁ - x₂) =
      ouTransitionMeasure (ouCtsInnovationMeasure T b α β₁ c t) b t x₁ ∗
        (ouTransitionMeasure (ouCtsInnovationMeasure T b α β₂ c t) b t x₂).map Neg.neg := by
  intro νB hfv₁ hfv₂ hfvB
  have : IsProbabilityMeasure
      ((ouTransitionMeasure (ouCtsInnovationMeasure T b α β₂ c t) b t x₂).map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  have hchar_neg : charFun
      ((ouTransitionMeasure (ouCtsInnovationMeasure T b α β₂ c t) b t x₂).map Neg.neg) u =
      charFun (ouTransitionMeasure (ouCtsInnovationMeasure T b α β₂ c t) b t x₂) (-u) := by
    rw [show (Neg.neg : ℝ → ℝ) = ((-1 : ℝ) * ·) from funext fun _ ↦ by ring]
    simpa only [neg_one_mul] using charFun_map_mul
      (μ := ouTransitionMeasure (ouCtsInnovationMeasure T b α β₂ c t) b t x₂) (-1) u
  rw [charFun_conv, hchar_neg, charFun_ouTransitionMeasure, charFun_ouTransitionMeasure,
    charFun_ouTransitionMeasure,
    ouCtsInnovationMeasure_eq_pureJumpLevyMeasure hα1 hβ₁ hc hT hb ht,
    ouCtsInnovationMeasure_eq_pureJumpLevyMeasure hα1 hβ₂ hc hT hb ht,
    charFun_pureJumpLevyMeasure, charFun_pureJumpLevyMeasure, charFun_pureJumpLevyMeasure,
    pureJumpCharFun_def, pureJumpCharFun_def, pureJumpCharFun_def]
  simp only [Complex.ofReal_one, one_mul, ← Complex.exp_add]; congr 1
  simp only [pureJumpCharExp_def, Complex.ofReal_zero, mul_zero, zero_mul, zero_add]
  have hint_B : ∫ x, (Complex.exp (Complex.I * u * x) - 1) ∂νB =
      (∫ x, (Complex.exp (Complex.I * u * x) - 1) ∂(volume.withDensity fun x ↦
        ENNReal.ofReal (ouTransitionLevyDensity (ctsLevyDensity α β₁ c) T b t x))) +
      ∫ x, (Complex.exp (Complex.I * (-u : ℝ) * x) - 1) ∂(volume.withDensity fun x ↦
        ENNReal.ofReal (ouTransitionLevyDensity (ctsLevyDensity α β₂ c) T b t x)) := by
    rw [show νB = _ from bilateral_ouTransition_measure_eq hc hT hb, integral_add_measure
      (integrable_cexp_sub_one_of_isFiniteVariation hfv₁ u)
      (integrable_cexp_sub_one_of_isFiniteVariation (isFiniteVariationLevyMeasure_map_neg hfv₂) u)]
    congr 1
    rw [integral_map measurable_neg.aemeasurable (integrable_cexp_sub_one_of_isFiniteVariation
      (isFiniteVariationLevyMeasure_map_neg hfv₂) u).aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by push_cast; ring_nf)
  rw [hint_B]; push_cast; ring

end BilateralExtension

end Papers.arxiv_2011_09147

end
