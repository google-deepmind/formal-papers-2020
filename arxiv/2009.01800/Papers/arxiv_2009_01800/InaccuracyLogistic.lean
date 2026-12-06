module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Daneshi, A. Nezakati, S. Tahmasebi, M.
   Longobardi, "Inaccuracy measures for concomitants of GOS in Morgenstern family",
   arXiv:2009.01800 (v1), https://arxiv.org/abs/2009.01800. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2009_01800.Inaccuracy
public import TauCeti.Probability.Distributions.Logistic.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Kerridge Inaccuracy for the Morgenstern Type Bivariate Logistic Distribution

This module formalizes Example 2 of Section 2 of S. Daneshi, A. Nezakati, S. Tahmasebi, and
M. Longobardi, *Inaccuracy measures for concomitants of generalized order statistics in
Morgenstern family* (`arXiv:2009.01800v1`):

- Joint Morgenstern logistic CDF identity `fgmJointCdf_logisticMeasure` on
  `TauCeti.Probability.logisticMeasure 0 1`.
- Exact full-line ($\mathbb{R}$) inaccuracy `logistic_fullLine_inaccuracy` ($= 2$, independent of
  $\alpha, r, n$) and vanishing extreme difference `logistic_fullLine_diff`.
- Exact half-line ($(0, \infty)$) inaccuracy `logistic_orderStat_inaccuracy`
  ($1 - (\frac{1}{4} + \frac{1}{2}\log 2)\alpha \frac{n - 2r + 1}{n + 1}$), extreme difference
  $D_\alpha(n) = (\frac{1}{2} + \log 2)\alpha \frac{n - 1}{n + 1}$, and sign trichotomy.
- Concrete counterexample `logistic_erratum_counterexample` disproving the rounded `0.6` and `1.2`
  formulas of Eq. (10) on both $(0, \infty)$ and $\mathbb{R}$.

All proofs rely solely on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2009_01800

open Filter MeasureTheory Set Topology

/-! ### Private helpers -/

private lemma mul_const_ratio_pos {c α : ℝ} {n : ℕ} (hc : 0 < c) (hα : 0 < α) (hn : 1 < n) :
    0 < c * α * (((n : ℝ) - 1) / ((n : ℝ) + 1)) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  exact mul_pos (mul_pos hc hα) (div_pos (by linarith) (by linarith))

private lemma mul_const_ratio_neg {c α : ℝ} {n : ℕ} (hc : 0 < c) (hα : α < 0) (hn : 1 < n) :
    c * α * (((n : ℝ) - 1) / ((n : ℝ) + 1)) < 0 := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdiv : 0 < ((n : ℝ) - 1) / ((n : ℝ) + 1) := div_pos (by linarith) (by linarith)
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hc hα) hdiv

private lemma mul_const_ratio_zero {c α : ℝ} {n : ℕ} (h : n = 1 ∨ α = 0) :
    c * α * (((n : ℝ) - 1) / ((n : ℝ) + 1)) = 0 := by
  rcases h with rfl | rfl <;> simp

private lemma integral_Ioo_log_eq_neg_one :
    ∫ u in Set.Ioo (0 : ℝ) 1, Real.log u = -1 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_log]
  norm_num

private lemma integral_mul_log_Ioc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ u in a..b, u * Real.log u =
      (b ^ 2 / 2 * Real.log b - b ^ 2 / 4) - (a ^ 2 / 2 * Real.log a - a ^ 2 / 4) := by
  let F : ℝ → ℝ := fun u ↦ u ^ 2 / 2 * Real.log u - u ^ 2 / 4
  have hcont : ContinuousOn F (Set.Icc a b) := by
    have hF_eq : F = fun u ↦ (u / 2) * (u * Real.log u) - u ^ 2 / 4 := by
      ext u
      ring
    rw [hF_eq]
    exact (((continuous_id.div_const 2).mul Real.continuous_mul_log).sub
      ((continuous_pow 2).div_const 4)).continuousOn
  have hderiv : ∀ u ∈ Set.Ioo a b, HasDerivAt F (u * Real.log u) u := by
    intro u hu
    have hu_pos : 0 < u := lt_of_le_of_lt ha hu.1
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) u u := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by
        simpa [pow_one] using hasDerivAt_pow 2 u
      convert hsq.div_const 2 using 1
      ring
    have h2 : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu_pos.ne'
    have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 4) (u / 2) u := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by
        simpa [pow_one] using hasDerivAt_pow 2 u
      convert hsq.div_const 4 using 1
      ring
    convert (h1.mul h2).sub h3 using 1
    field_simp [hu_pos.ne']
    ring
  have hint : IntervalIntegrable (fun u ↦ u * Real.log u) volume a b :=
    Real.continuous_mul_log.intervalIntegrable a b
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv hint

private lemma logisticPDFReal_zero_one_eq (y : ℝ) :
    TauCeti.Probability.logisticPDFReal 0 1 y = Real.sigmoid y * (1 - Real.sigmoid y) := by
  simpa using TauCeti.Probability.logisticPDFReal_eq_sigmoid zero_lt_one 0 y

private lemma cdf_logisticMeasure_zero_one_eq (y : ℝ) :
    ProbabilityTheory.cdf (TauCeti.Probability.logisticMeasure 0 1) y = Real.sigmoid y := by
  simpa using TauCeti.Probability.cdf_logisticMeasure_eq zero_lt_one 0 y

private lemma sigmoid_image_Ioi_zero :
    Real.sigmoid '' Set.Ioi (0 : ℝ) = Set.Ioo (1 / 2 : ℝ) 1 := by
  ext u
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨?_, Real.sigmoid_lt_one y⟩
    have h0 : (1 / 2 : ℝ) = Real.sigmoid 0 := by
      rw [Real.sigmoid_zero]
      norm_num
    rw [h0]
    exact Real.sigmoid_strictMono (Set.mem_Ioi.mp hy)
  · intro hu
    have hu01 : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1], hu.2⟩
    rw [← Real.range_sigmoid] at hu01
    obtain ⟨y, rfl⟩ := hu01
    refine ⟨y, ?_, rfl⟩
    have hgt : Real.sigmoid 0 < Real.sigmoid y := by
      rw [Real.sigmoid_zero]
      linarith [hu.1]
    exact Set.mem_Ioi.mpr (Real.sigmoid_lt_iff.mp hgt)

private lemma integrableOn_log_sub_Ioo (a b : ℝ) (hab : a ≤ b) :
    IntegrableOn (fun u : ℝ ↦ Real.log (1 - u)) (Set.Ioo a b) := by
  have hint : IntervalIntegrable (fun u : ℝ ↦ Real.log (1 - u)) volume a b := by
    have h := (intervalIntegral.intervalIntegrable_log' (a := 1 - b) (b := 1 - a)).comp_sub_left 1
    simpa only [sub_sub_cancel] using h.symm
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hint).mono_set
    Set.Ioo_subset_Ioc_self

private lemma integrableOn_log_mul_one_sub_Ioo {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntegrableOn (fun u : ℝ ↦ Real.log (u * (1 - u))) (Set.Ioo a b) := by
  have h1 : IntegrableOn Real.log (Set.Ioo a b) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      intervalIntegral.intervalIntegrable_log').mono_set Set.Ioo_subset_Ioc_self
  have h2 : IntegrableOn (fun u : ℝ ↦ Real.log (1 - u)) (Set.Ioo a b) :=
    integrableOn_log_sub_Ioo a b hab
  have hcongr : Set.EqOn (fun u : ℝ ↦ Real.log u + Real.log (1 - u))
      (fun u : ℝ ↦ Real.log (u * (1 - u))) (Set.Ioo a b) := by
    intro u hu
    have hu0 : 0 < u := lt_of_le_of_lt ha hu.1
    have hu1 : 0 < 1 - u := by linarith [hu.2]
    exact (Real.log_mul hu0.ne' hu1.ne').symm
  exact (h1.add h2).congr_fun hcongr measurableSet_Ioo

private lemma logistic_integrable_pdf_mul_log_Ioi :
    IntegrableOn (fun y : ℝ ↦
      TauCeti.Probability.logisticPDFReal 0 1 y *
        Real.log (TauCeti.Probability.logisticPDFReal 0 1 y)) (Set.Ioi 0) := by
  have hiff := MeasureTheory.integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    (f := Real.sigmoid) (f' := fun y ↦ Real.sigmoid y * (1 - Real.sigmoid y))
    (s := Set.Ioi (0 : ℝ))
    measurableSet_Ioi
    (fun y _ ↦ (Real.hasDerivAt_sigmoid y).hasDerivWithinAt)
    (Real.sigmoid_monotone.monotoneOn _)
    (fun u : ℝ ↦ Real.log (u * (1 - u)))
  rw [sigmoid_image_Ioi_zero] at hiff
  have hint := hiff.mp (integrableOn_log_mul_one_sub_Ioo (by norm_num) (by norm_num) le_rfl)
  refine hint.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
  simp only [smul_eq_mul, logisticPDFReal_zero_one_eq]

/-! ### Example 2: Morgenstern Type Bivariate Logistic Distribution -/

/-- Joint CDF of the Morgenstern type bivariate standard logistic distribution:
$F(x, y) = (1 + e^{-x})^{-1} (1 + e^{-y})^{-1}
\left(1 + \frac{\alpha e^{-x - y}}{(1 + e^{-x})(1 + e^{-y})}\right)$. -/
theorem fgmJointCdf_logisticMeasure (α x y : ℝ) :
    fgmJointCdf (ProbabilityTheory.cdf (TauCeti.Probability.logisticMeasure 0 1))
        (ProbabilityTheory.cdf (TauCeti.Probability.logisticMeasure 0 1)) α x y =
      (1 + Real.exp (-x))⁻¹ * (1 + Real.exp (-y))⁻¹ *
        (1 + α * Real.exp (-x - y) / ((1 + Real.exp (-x)) * (1 + Real.exp (-y)))) := by
  rw [fgmJointCdf_apply, cdf_logisticMeasure_zero_one_eq, cdf_logisticMeasure_zero_one_eq,
    Real.sigmoid_def, Real.sigmoid_def]
  have hx : 1 + Real.exp (-x) ≠ 0 := by positivity
  have hy : 1 + Real.exp (-y) ≠ 0 := by positivity
  have hexp : Real.exp (-x - y) = Real.exp (-x) * Real.exp (-y) := by
    rw [← Real.exp_add]
    congr 1
  rw [hexp]
  field_simp [hx, hy]
  ring

/-- Full-line inaccuracy $-\int_{-\infty}^\infty f_{Y_{[r:n]}}(y) \log f_Y(y)\,dy = 2$ for the
standard logistic marginal (independent of $\alpha, r, n$). -/
theorem logistic_fullLine_inaccuracy (α : ℝ) (r n : ℕ) :
    -∫ y : ℝ, concomitantOrderStatPDF (TauCeti.Probability.logisticPDFReal 0 1)
        (ProbabilityTheory.cdf (TauCeti.Probability.logisticMeasure 0 1)) α r n y *
        Real.log (TauCeti.Probability.logisticPDFReal 0 1 y) = 2 := by
  set c : ℝ := α * gosCStar r n 0 1
  have h1 :
      ∫ y : ℝ, concomitantOrderStatPDF (TauCeti.Probability.logisticPDFReal 0 1)
          (ProbabilityTheory.cdf (TauCeti.Probability.logisticMeasure 0 1)) α r n y *
          Real.log (TauCeti.Probability.logisticPDFReal 0 1 y) =
        ∫ u in Set.Ioo (0 : ℝ) 1, (1 + c * (1 - 2 * u)) * Real.log (u * (1 - u)) := by
    rw [← MeasureTheory.setIntegral_univ, ← Real.range_sigmoid, ← Set.image_univ,
      MeasureTheory.integral_image_eq_integral_deriv_smul_of_monotoneOn MeasurableSet.univ
        (fun y _ ↦ (Real.hasDerivAt_sigmoid y).hasDerivWithinAt)
        (Real.sigmoid_monotone.monotoneOn _)]
    refine setIntegral_congr_fun MeasurableSet.univ fun y _ ↦ ?_
    simp only [smul_eq_mul, concomitantOrderStatPDF_apply, concomitantGOSPDF_apply,
      logisticPDFReal_zero_one_eq, cdf_logisticMeasure_zero_one_eq, c]
    ring
  have hlog : IntegrableOn (fun u : ℝ ↦ Real.log (u * (1 - u))) (Set.Ioo 0 1) :=
    integrableOn_log_mul_one_sub_Ioo le_rfl zero_le_one le_rfl
  have hodd_int : IntegrableOn
      (fun u : ℝ ↦ (1 - 2 * u) * Real.log (u * (1 - u))) (Set.Ioo 0 1) := by
    have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ (1 - 2 * u) * Real.log (u * (1 - u)))
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      ((continuous_const.sub (continuous_const.mul continuous_id)).aestronglyMeasurable).mul
        hlog.aestronglyMeasurable
    refine hlog.norm.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    have hbd : |1 - 2 * u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩
    exact mul_le_of_le_one_left (abs_nonneg _) hbd
  have hlog_val : ∫ u in Set.Ioo (0 : ℝ) 1, Real.log (u * (1 - u)) = -2 := by
    have hcongr : Set.EqOn (fun u : ℝ ↦ Real.log (u * (1 - u)))
        (fun u : ℝ ↦ Real.log u + Real.log (1 - u)) (Set.Ioo 0 1) := by
      intro u hu
      exact Real.log_mul hu.1.ne' (sub_pos.mpr hu.2).ne'
    have h1int : IntegrableOn Real.log (Set.Ioo 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        intervalIntegral.intervalIntegrable_log').mono_set Set.Ioo_subset_Ioc_self
    have h2int : IntegrableOn (fun u : ℝ ↦ Real.log (1 - u)) (Set.Ioo 0 1) :=
      integrableOn_log_sub_Ioo 0 1 zero_le_one
    have h2val : ∫ u in Set.Ioo (0 : ℝ) 1, Real.log (1 - u) = -1 := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_comp_sub_left Real.log 1]
      norm_num [integral_log]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_add h1int h2int,
      integral_Ioo_log_eq_neg_one, h2val]
    norm_num
  have hodd_val : ∫ u in Set.Ioo (0 : ℝ) 1, (1 - 2 * u) * Real.log (u * (1 - u)) = 0 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hsym := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ (1 - 2 * u) * Real.log (u * (1 - u))) (1 : ℝ) (a := 0) (b := 1)
    have hneg :
        (∫ u in (0 : ℝ)..1, (1 - 2 * (1 - u)) * Real.log ((1 - u) * (1 - (1 - u)))) =
          -(∫ u in (0 : ℝ)..1, (1 - 2 * u) * Real.log (u * (1 - u))) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      have hsub : (1 - u) * (1 - (1 - u)) = u * (1 - u) := by ring
      rw [hsub]
      ring
    norm_num at hsym
    have hrew : (∫ x in (0 : ℝ)..1, (1 - 2 * (1 - x)) * Real.log ((1 - x) * x)) =
        -(∫ u in (0 : ℝ)..1, (1 - 2 * u) * Real.log (u * (1 - u))) := by
      simpa only [sub_sub_cancel] using hneg
    linarith
  have hsplit : (fun u : ℝ ↦ (1 + c * (1 - 2 * u)) * Real.log (u * (1 - u))) =
      fun u ↦ Real.log (u * (1 - u)) + c * ((1 - 2 * u) * Real.log (u * (1 - u))) := by
    ext u
    ring
  rw [h1, hsplit, integral_add hlog (hodd_int.const_mul c), integral_const_mul,
    hlog_val, hodd_val]
  ring

/-- Full-line extreme difference vanishes identically for the standard logistic marginal. -/
theorem logistic_fullLine_diff (α : ℝ) (n : ℕ) :
    (-∫ y : ℝ, concomitantOrderStatPDF (TauCeti.Probability.logisticPDFReal 0 1)
          (ProbabilityTheory.cdf (TauCeti.Probability.logisticMeasure 0 1)) α n n y *
          Real.log (TauCeti.Probability.logisticPDFReal 0 1 y)) -
        (-∫ y : ℝ, concomitantOrderStatPDF (TauCeti.Probability.logisticPDFReal 0 1)
          (ProbabilityTheory.cdf (TauCeti.Probability.logisticMeasure 0 1)) α 1 n y *
          Real.log (TauCeti.Probability.logisticPDFReal 0 1 y)) = 0 := by
  rw [logistic_fullLine_inaccuracy, logistic_fullLine_inaccuracy, sub_self]

/-- Half-line Kerridge self-inaccuracy $-\int_0^\infty f_Y(y) \log f_Y(y)\,dy = 1$ for the
standard logistic density. -/
theorem logistic_halfLine_shannonEntropy :
    InformationTheory.kerridgeInaccuracy (TauCeti.Probability.logisticPDFReal 0 1)
        (TauCeti.Probability.logisticPDFReal 0 1) = 1 := by
  rw [InformationTheory.kerridgeInaccuracy_def]
  have hcov :
      ∫ y in Set.Ioi (0 : ℝ), TauCeti.Probability.logisticPDFReal 0 1 y *
          Real.log (TauCeti.Probability.logisticPDFReal 0 1 y) =
        ∫ u in Set.Ioo (1 / 2 : ℝ) 1, Real.log (u * (1 - u)) := by
    rw [← sigmoid_image_Ioi_zero,
      MeasureTheory.integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi
        (fun y _ ↦ (Real.hasDerivAt_sigmoid y).hasDerivWithinAt)
        (Real.sigmoid_monotone.monotoneOn _)]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    simp only [smul_eq_mul, logisticPDFReal_zero_one_eq]
  have hcongr : Set.EqOn (fun u : ℝ ↦ Real.log (u * (1 - u)))
      (fun u : ℝ ↦ Real.log u + Real.log (1 - u)) (Set.Ioo (1 / 2) 1) := by
    intro u hu
    exact Real.log_mul (by linarith [hu.1]) (sub_pos.mpr hu.2).ne'
  have h1int : IntegrableOn Real.log (Set.Ioo (1 / 2) 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)).mp
      intervalIntegral.intervalIntegrable_log').mono_set Set.Ioo_subset_Ioc_self
  have h2int : IntegrableOn (fun u : ℝ ↦ Real.log (1 - u)) (Set.Ioo (1 / 2) 1) :=
    integrableOn_log_sub_Ioo (1 / 2) 1 (by norm_num)
  have h1val : ∫ u in Set.Ioo (1 / 2 : ℝ) 1, Real.log u = (1 / 2 : ℝ) * Real.log 2 - 1 / 2 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
      integral_log, Real.log_one, one_div, Real.log_inv]
    ring
  have h2val : ∫ u in Set.Ioo (1 / 2 : ℝ) 1, Real.log (1 - u) =
      -(1 / 2 : ℝ) * Real.log 2 - 1 / 2 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
      intervalIntegral.integral_comp_sub_left Real.log 1]
    norm_num [integral_log]
    rw [one_div, Real.log_inv]
    ring
  rw [hcov, setIntegral_congr_fun measurableSet_Ioo hcongr, integral_add h1int h2int, h1val, h2val]
  ring

/-- Half-line auxiliary functional $\phi_f = -\frac{5}{8} - \frac{1}{4}\log 2$ for the standard
logistic marginal. -/
theorem logistic_halfLine_phiFunctional :
    phiFunctional (TauCeti.Probability.logisticPDFReal 0 1)
        (ProbabilityTheory.cdf (TauCeti.Probability.logisticMeasure 0 1)) =
      -(5 / 8 : ℝ) - (1 / 4 : ℝ) * Real.log 2 := by
  rw [phiFunctional_def]
  have hcov :
      ∫ y in Set.Ioi (0 : ℝ), TauCeti.Probability.logisticPDFReal 0 1 y *
          ProbabilityTheory.cdf (TauCeti.Probability.logisticMeasure 0 1) y *
          Real.log (TauCeti.Probability.logisticPDFReal 0 1 y) =
        ∫ u in Set.Ioo (1 / 2 : ℝ) 1, u * Real.log (u * (1 - u)) := by
    rw [← sigmoid_image_Ioi_zero,
      MeasureTheory.integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi
        (fun y _ ↦ (Real.hasDerivAt_sigmoid y).hasDerivWithinAt)
        (Real.sigmoid_monotone.monotoneOn _)]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    simp only [smul_eq_mul, logisticPDFReal_zero_one_eq, cdf_logisticMeasure_zero_one_eq]
    ring
  have hcongr : Set.EqOn (fun u : ℝ ↦ u * Real.log (u * (1 - u)))
      (fun u : ℝ ↦ u * Real.log u + u * Real.log (1 - u)) (Set.Ioo (1 / 2) 1) := by
    intro u hu
    dsimp only
    rw [Real.log_mul (by linarith [hu.1]) (sub_pos.mpr hu.2).ne']
    ring
  have h1int : IntegrableOn (fun u : ℝ ↦ u * Real.log u) (Set.Ioo (1 / 2) 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)).mp
      (Real.continuous_mul_log.intervalIntegrable _ _)).mono_set Set.Ioo_subset_Ioc_self
  have h2int : IntegrableOn (fun u : ℝ ↦ u * Real.log (1 - u)) (Set.Ioo (1 / 2) 1) := by
    have hlogsub := integrableOn_log_sub_Ioo (1 / 2) 1 (by norm_num)
    have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ u * Real.log (1 - u))
        (volume.restrict (Set.Ioo (1 / 2 : ℝ) 1)) :=
      continuous_id.aestronglyMeasurable.mul hlogsub.aestronglyMeasurable
    refine hlogsub.norm.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith [hu.1])]
    exact mul_le_of_le_one_left (abs_nonneg _) hu.2.le
  have h1val : ∫ u in Set.Ioo (1 / 2 : ℝ) 1, u * Real.log u =
      -(3 / 16 : ℝ) + (1 / 8 : ℝ) * Real.log 2 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
      integral_mul_log_Ioc (by norm_num) (by norm_num), Real.log_one]
    have hinv : Real.log ((1 / 2 : ℝ)) = -Real.log 2 := by rw [one_div, Real.log_inv]
    rw [hinv]
    ring
  have h2val : ∫ u in Set.Ioo (1 / 2 : ℝ) 1, u * Real.log (1 - u) =
      -(7 / 16 : ℝ) - (3 / 8 : ℝ) * Real.log 2 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun v : ℝ ↦ (1 - v) * Real.log v) (1 : ℝ) (a := (1 / 2 : ℝ)) (b := 1)
    have hrew : (∫ u in (1 / 2 : ℝ)..1, (1 - (1 - u)) * Real.log (1 - u)) =
        ∫ u in (1 / 2 : ℝ)..1, u * Real.log (1 - u) := by
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      ring
    rw [hrew] at hsub
    rw [hsub]
    norm_num
    have hsplit : (fun v : ℝ ↦ (1 - v) * Real.log v) =
        fun v ↦ Real.log v - v * Real.log v := by
      ext v
      ring
    rw [hsplit, intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_log'
        (Real.continuous_mul_log.intervalIntegrable _ _),
      integral_log, integral_mul_log_Ioc le_rfl (by norm_num)]
    have hinv : Real.log ((1 / 2 : ℝ)) = -Real.log 2 := by rw [one_div, Real.log_inv]
    norm_num [Real.log_zero, Real.log_one]
    rw [hinv]
    ring
  rw [hcov, setIntegral_congr_fun measurableSet_Ioo hcongr, integral_add h1int h2int, h1val, h2val]
  ring

/-- Exact half-line order-statistic concomitant inaccuracy for the standard logistic marginal:
$I(f_{Y_{[r:n]}}, f_Y) = 1 - (\frac{1}{4} + \frac{1}{2} \log 2) \alpha \frac{n - 2r + 1}{n + 1}$. -/
theorem logistic_orderStat_inaccuracy (α : ℝ) {r n : ℕ} (hrn : r ≤ n) :
    InformationTheory.kerridgeInaccuracy
        (concomitantOrderStatPDF (TauCeti.Probability.logisticPDFReal 0 1)
          (ProbabilityTheory.cdf (TauCeti.Probability.logisticMeasure 0 1)) α r n)
        (TauCeti.Probability.logisticPDFReal 0 1) =
      1 - ((1 / 4 : ℝ) + (1 / 2 : ℝ) * Real.log 2) * α *
        (((n : ℝ) - 2 * (r : ℝ) + 1) / ((n : ℝ) + 1)) := by
  have hFm : AEMeasurable (ProbabilityTheory.cdf (TauCeti.Probability.logisticMeasure 0 1))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (ProbabilityTheory.monotone_cdf _).measurable.aemeasurable
  have hFY : ∀ y ∈ Set.Ioi (0 : ℝ),
      ProbabilityTheory.cdf (TauCeti.Probability.logisticMeasure 0 1) y ∈ Set.Icc (0 : ℝ) 1 :=
    fun y _ ↦ ⟨ProbabilityTheory.cdf_nonneg _ y, ProbabilityTheory.cdf_le_one _ y⟩
  rw [kerridgeInaccuracy_concomitantOrderStatPDF_integral α hrn hFm hFY
      logistic_integrable_pdf_mul_log_Ioi,
    logistic_halfLine_shannonEntropy, logistic_halfLine_phiFunctional]
  ring

/-- Exact half-line extreme difference
$D_\alpha(n) = (\frac{1}{2} + \log 2) \alpha \frac{n - 1}{n + 1}$ for the standard logistic
marginal. -/
theorem logistic_orderStat_diff (α : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    InformationTheory.kerridgeInaccuracy
          (concomitantOrderStatPDF (TauCeti.Probability.logisticPDFReal 0 1)
            (ProbabilityTheory.cdf (TauCeti.Probability.logisticMeasure 0 1)) α n n)
          (TauCeti.Probability.logisticPDFReal 0 1) -
        InformationTheory.kerridgeInaccuracy
          (concomitantOrderStatPDF (TauCeti.Probability.logisticPDFReal 0 1)
            (ProbabilityTheory.cdf (TauCeti.Probability.logisticMeasure 0 1)) α 1 n)
          (TauCeti.Probability.logisticPDFReal 0 1) =
      ((1 / 2 : ℝ) + Real.log 2) * α * (((n : ℝ) - 1) / ((n : ℝ) + 1)) := by
  rw [logistic_orderStat_inaccuracy α le_rfl, logistic_orderStat_inaccuracy α hn]
  push_cast
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn1]
  ring

/-- Positivity of the half-line logistic extreme difference $D_\alpha(n)$ when $\alpha > 0$ and
$n > 1$. -/
theorem logistic_orderStat_diff_pos {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 < n) :
    0 < InformationTheory.kerridgeInaccuracy
          (concomitantOrderStatPDF (TauCeti.Probability.logisticPDFReal 0 1)
            (ProbabilityTheory.cdf (TauCeti.Probability.logisticMeasure 0 1)) α n n)
          (TauCeti.Probability.logisticPDFReal 0 1) -
        InformationTheory.kerridgeInaccuracy
          (concomitantOrderStatPDF (TauCeti.Probability.logisticPDFReal 0 1)
            (ProbabilityTheory.cdf (TauCeti.Probability.logisticMeasure 0 1)) α 1 n)
          (TauCeti.Probability.logisticPDFReal 0 1) := by
  rw [logistic_orderStat_diff α (by omega)]
  have hc : 0 < (1 / 2 : ℝ) + Real.log 2 := by linarith [Real.log_pos one_lt_two]
  exact mul_const_ratio_pos hc hα hn

/-- Negativity of the half-line logistic extreme difference $D_\alpha(n)$ when $\alpha < 0$ and
$n > 1$. -/
theorem logistic_orderStat_diff_neg {α : ℝ} (hα : α < 0) {n : ℕ} (hn : 1 < n) :
    InformationTheory.kerridgeInaccuracy
          (concomitantOrderStatPDF (TauCeti.Probability.logisticPDFReal 0 1)
            (ProbabilityTheory.cdf (TauCeti.Probability.logisticMeasure 0 1)) α n n)
          (TauCeti.Probability.logisticPDFReal 0 1) -
        InformationTheory.kerridgeInaccuracy
          (concomitantOrderStatPDF (TauCeti.Probability.logisticPDFReal 0 1)
            (ProbabilityTheory.cdf (TauCeti.Probability.logisticMeasure 0 1)) α 1 n)
          (TauCeti.Probability.logisticPDFReal 0 1) < 0 := by
  rw [logistic_orderStat_diff α (by omega)]
  have hc : 0 < (1 / 2 : ℝ) + Real.log 2 := by linarith [Real.log_pos one_lt_two]
  exact mul_const_ratio_neg hc hα hn

/-- Vanishing of the half-line logistic extreme difference $D_\alpha(n)$ when $n = 1$ or
$\alpha = 0$. -/
theorem logistic_orderStat_diff_zero {α : ℝ} {n : ℕ} (hn : 1 ≤ n) (h : n = 1 ∨ α = 0) :
    InformationTheory.kerridgeInaccuracy
          (concomitantOrderStatPDF (TauCeti.Probability.logisticPDFReal 0 1)
            (ProbabilityTheory.cdf (TauCeti.Probability.logisticMeasure 0 1)) α n n)
          (TauCeti.Probability.logisticPDFReal 0 1) -
        InformationTheory.kerridgeInaccuracy
          (concomitantOrderStatPDF (TauCeti.Probability.logisticPDFReal 0 1)
            (ProbabilityTheory.cdf (TauCeti.Probability.logisticMeasure 0 1)) α 1 n)
          (TauCeti.Probability.logisticPDFReal 0 1) = 0 := by
  rw [logistic_orderStat_diff α hn]
  exact mul_const_ratio_zero h

private lemma logistic_coeff_lt_three_fifths :
    (1 / 4 : ℝ) + (1 / 2 : ℝ) * Real.log 2 < 3 / 5 := by
  linarith [Real.log_two_lt_d9]

/-- Concrete counterexample at $n = 2, r = 1, \alpha = 1$ disproving the claimed `0.6` and `1.2`
logistic inaccuracy formulas on both the half-line $(0, \infty)$ and the full real line
$\mathbb{R}$. -/
theorem logistic_erratum_counterexample :
    InformationTheory.kerridgeInaccuracy
        (concomitantOrderStatPDF (TauCeti.Probability.logisticPDFReal 0 1)
          (ProbabilityTheory.cdf (TauCeti.Probability.logisticMeasure 0 1)) 1 1 2)
        (TauCeti.Probability.logisticPDFReal 0 1) ≠
      1 - (3 / 5 : ℝ) * 1 * (((2 : ℝ) - 2 * 1 + 1) / ((2 : ℝ) + 1)) ∧
    InformationTheory.kerridgeInaccuracy
          (concomitantOrderStatPDF (TauCeti.Probability.logisticPDFReal 0 1)
            (ProbabilityTheory.cdf (TauCeti.Probability.logisticMeasure 0 1)) 1 2 2)
          (TauCeti.Probability.logisticPDFReal 0 1) -
        InformationTheory.kerridgeInaccuracy
          (concomitantOrderStatPDF (TauCeti.Probability.logisticPDFReal 0 1)
            (ProbabilityTheory.cdf (TauCeti.Probability.logisticMeasure 0 1)) 1 1 2)
          (TauCeti.Probability.logisticPDFReal 0 1) ≠
      (6 / 5 : ℝ) * 1 * (((2 : ℝ) - 1) / ((2 : ℝ) + 1)) ∧
    (-∫ y : ℝ, concomitantOrderStatPDF (TauCeti.Probability.logisticPDFReal 0 1)
        (ProbabilityTheory.cdf (TauCeti.Probability.logisticMeasure 0 1)) 1 1 2 y *
        Real.log (TauCeti.Probability.logisticPDFReal 0 1 y)) ≠
      1 - (3 / 5 : ℝ) * 1 * (((2 : ℝ) - 2 * 1 + 1) / ((2 : ℝ) + 1)) ∧
    ((-∫ y : ℝ, concomitantOrderStatPDF (TauCeti.Probability.logisticPDFReal 0 1)
          (ProbabilityTheory.cdf (TauCeti.Probability.logisticMeasure 0 1)) 1 2 2 y *
          Real.log (TauCeti.Probability.logisticPDFReal 0 1 y)) -
        (-∫ y : ℝ, concomitantOrderStatPDF (TauCeti.Probability.logisticPDFReal 0 1)
          (ProbabilityTheory.cdf (TauCeti.Probability.logisticMeasure 0 1)) 1 1 2 y *
          Real.log (TauCeti.Probability.logisticPDFReal 0 1 y))) ≠
      (6 / 5 : ℝ) * 1 * (((2 : ℝ) - 1) / ((2 : ℝ) + 1)) := by
  have hlt := logistic_coeff_lt_three_fifths
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [logistic_orderStat_inaccuracy 1 (by omega)]
    norm_num
    linarith
  · rw [logistic_orderStat_diff 1 (by omega)]
    norm_num
    linarith
  · rw [logistic_fullLine_inaccuracy]
    norm_num
  · rw [logistic_fullLine_diff]
    norm_num

end Papers.arxiv_2009_01800
