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
public import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Kerridge Inaccuracy for the Gumbel Bivariate Exponential Distribution (GBED)

This module formalizes Examples 1 and 6 of Section 2 of S. Daneshi, A. Nezakati, S. Tahmasebi,
and M. Longobardi, *Inaccuracy measures for concomitants of generalized order statistics in
Morgenstern family* (`arXiv:2009.01800v1`):

- **Example 1 (GBED order statistics, Eq. (9))**: Shannon entropy $H(Y) = 1 + \log \theta_2$,
  auxiliary functional $\phi_f$, general GOS and order-statistic concomitant inaccuracy on
  `ProbabilityTheory.expMeasure θ₂⁻¹`, extreme difference $A_\alpha(n)$, entropy difference
  $B_{\alpha,n}(r)$, sign characterizations, and strict monotonicity/antitonicity in $r$.
  (The joint CDF identity `fgmJointCdf_expMeasure` is proved in
  `Papers.arxiv_2009_01800.CumulativePastInaccuracyExamples`.)
- **Example 6 (GBED upper record values, Eq. (20))**: exact upper-record concomitant
  inaccuracy $(1 + \log \theta_2) - \frac{\alpha}{2}(2^{1-r} - 1)$, consecutive difference
  $A_\alpha(r) = \alpha 2^{-r}$, entropy difference $B_\alpha(r)$, sign trichotomies, and
  concrete counterexample `gbed_record_erratum_counterexample` refuting the sign discrepancy in
  Eq. (20) of `arXiv:2009.01800v1`.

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

private lemma integral_Ioi_exp_weighted {r a b : ℝ} (hr : 0 < r) :
    IntegrableOn (fun y : ℝ ↦ (r * Real.exp (-(r * y))) * (a + b * y)) (Set.Ioi 0) ∧
      ∫ y in Set.Ioi (0 : ℝ), (r * Real.exp (-(r * y))) * (a + b * y) = a + b * r⁻¹ := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure r) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  have hint_id : Integrable (fun y : ℝ ↦ y) (ProbabilityTheory.expMeasure r) := by
    simpa only [pow_one] using TauCeti.Probability.integrable_pow_expMeasure hr 1
  have hint_lin : Integrable (fun y : ℝ ↦ a + b * y) (ProbabilityTheory.expMeasure r) :=
    (integrable_const a).add (hint_id.const_mul b)
  constructor
  · have h := (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr
      (fun y : ℝ ↦ a + b * y)).mp hint_lin
    simpa only [smul_eq_mul] using h
  · have h := TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr (fun y : ℝ ↦ a + b * y)
    simp only [smul_eq_mul] at h
    rw [← h, integral_add (integrable_const a) (hint_id.const_mul b),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      TauCeti.Probability.integral_id_expMeasure hr]

private lemma exponentialPDFReal_eq_of_pos {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    ProbabilityTheory.exponentialPDFReal r x = r * Real.exp (-(r * x)) := by
  have h := ProbabilityTheory.exponentialPDF_of_nonneg (r := r) hx
  exact (ENNReal.ofReal_eq_ofReal_iff
    (ProbabilityTheory.exponentialPDFReal_nonneg hr x) (by positivity)).mp h

/-! ### Example 1: Gumbel Bivariate Exponential Distribution (Order Statistics) -/

private lemma gbed_integrable_pdf_mul_log {θ₂ : ℝ} (hθ₂ : 0 < θ₂) :
    IntegrableOn (fun y : ℝ ↦
      ProbabilityTheory.exponentialPDFReal θ₂⁻¹ y *
        Real.log (ProbabilityTheory.exponentialPDFReal θ₂⁻¹ y)) (Set.Ioi 0) := by
  have hr : 0 < θ₂⁻¹ := inv_pos.mpr hθ₂
  have hcongr : Set.EqOn
      (fun y : ℝ ↦ (θ₂⁻¹ * Real.exp (-(θ₂⁻¹ * y))) * (Real.log θ₂⁻¹ + (-θ₂⁻¹) * y))
      (fun y : ℝ ↦ ProbabilityTheory.exponentialPDFReal θ₂⁻¹ y *
        Real.log (ProbabilityTheory.exponentialPDFReal θ₂⁻¹ y))
      (Set.Ioi 0) := by
    intro y hy
    have hpdf := exponentialPDFReal_eq_of_pos hr (Set.mem_Ioi.mp hy).le
    dsimp only
    rw [hpdf, Real.log_mul hr.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  exact (integral_Ioi_exp_weighted (a := Real.log θ₂⁻¹) (b := -θ₂⁻¹) hr).1.congr_fun
    hcongr measurableSet_Ioi

/-- Shannon entropy of the exponential marginal $Y \sim \mathrm{Exp}(\theta_2^{-1})$ is
$H(Y) = 1 + \log \theta_2$. -/
theorem gbed_shannonEntropy {θ₂ : ℝ} (hθ₂ : 0 < θ₂) :
    InformationTheory.kerridgeInaccuracy (ProbabilityTheory.exponentialPDFReal θ₂⁻¹)
        (ProbabilityTheory.exponentialPDFReal θ₂⁻¹) =
      1 + Real.log θ₂ := by
  have hr : 0 < θ₂⁻¹ := inv_pos.mpr hθ₂
  rw [InformationTheory.kerridgeInaccuracy_def]
  have hcongr : Set.EqOn
      (fun y : ℝ ↦ ProbabilityTheory.exponentialPDFReal θ₂⁻¹ y *
        Real.log (ProbabilityTheory.exponentialPDFReal θ₂⁻¹ y))
      (fun y : ℝ ↦ (θ₂⁻¹ * Real.exp (-(θ₂⁻¹ * y))) * (Real.log θ₂⁻¹ + (-θ₂⁻¹) * y))
      (Set.Ioi 0) := by
    intro y hy
    have hpdf := exponentialPDFReal_eq_of_pos hr (Set.mem_Ioi.mp hy).le
    dsimp only
    rw [hpdf, Real.log_mul hr.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    (integral_Ioi_exp_weighted (a := Real.log θ₂⁻¹) (b := -θ₂⁻¹) hr).2,
    Real.log_inv]
  field_simp [hθ₂.ne']
  ring

/-- Auxiliary functional $\phi_f = -\frac{3}{4} - \frac{1}{2} \log \theta_2$ for
$Y \sim \mathrm{Exp}(\theta_2^{-1})$. -/
theorem gbed_phiFunctional {θ₂ : ℝ} (hθ₂ : 0 < θ₂) :
    phiFunctional (ProbabilityTheory.exponentialPDFReal θ₂⁻¹)
        (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) =
      -(3 / 4 : ℝ) - (1 / 2 : ℝ) * Real.log θ₂ := by
  have hr : 0 < θ₂⁻¹ := inv_pos.mpr hθ₂
  have h2r : 0 < 2 * θ₂⁻¹ := by positivity
  rw [phiFunctional_def]
  have h1 := integral_Ioi_exp_weighted (r := θ₂⁻¹) (a := Real.log θ₂⁻¹) (b := -θ₂⁻¹) hr
  have h2 := integral_Ioi_exp_weighted (r := 2 * θ₂⁻¹) (a := Real.log θ₂⁻¹) (b := -θ₂⁻¹) h2r
  have hcongr : Set.EqOn
      (fun y : ℝ ↦ ProbabilityTheory.exponentialPDFReal θ₂⁻¹ y *
        ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹) y *
        Real.log (ProbabilityTheory.exponentialPDFReal θ₂⁻¹ y))
      (fun y : ℝ ↦ (θ₂⁻¹ * Real.exp (-(θ₂⁻¹ * y))) * (Real.log θ₂⁻¹ + (-θ₂⁻¹) * y) -
        (1 / 2 : ℝ) * ((2 * θ₂⁻¹ * Real.exp (-(2 * θ₂⁻¹ * y))) *
          (Real.log θ₂⁻¹ + (-θ₂⁻¹) * y)))
      (Set.Ioi 0) := by
    intro y hy
    have hy0 : 0 ≤ y := (Set.mem_Ioi.mp hy).le
    have hpdf := exponentialPDFReal_eq_of_pos hr hy0
    have hcdf : ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹) y =
        1 - Real.exp (-(θ₂⁻¹ * y)) := by
      rw [ProbabilityTheory.cdf_expMeasure_eq hr y, ite_eq_left_iff.mpr (fun h ↦ absurd hy0 h)]
    have hexp2 : Real.exp (-(2 * θ₂⁻¹ * y)) = Real.exp (-(θ₂⁻¹ * y)) * Real.exp (-(θ₂⁻¹ * y)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    dsimp only
    rw [hpdf, hcdf, Real.log_mul hr.ne' (Real.exp_pos _).ne', Real.log_exp, hexp2]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_sub h1.1 (h2.1.const_mul (1 / 2)), integral_const_mul, h1.2, h2.2, Real.log_inv]
  field_simp [hθ₂.ne']
  ring

/-- General GOS concomitant inaccuracy for the Gumbel bivariate exponential distribution (GBED):
$I(g_{[r,n,m,k]}, f_Y) = (1 + \log \theta_2) - \frac{\alpha}{2} C^*(r, n, m, k)$. -/
theorem gbed_gos_inaccuracy {θ₂ : ℝ} (hθ₂ : 0 < θ₂) (α : ℝ) (r n : ℕ) (m k : ℝ) :
    InformationTheory.kerridgeInaccuracy
        (concomitantGOSPDF (ProbabilityTheory.exponentialPDFReal θ₂⁻¹)
          (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) α r n m k)
        (ProbabilityTheory.exponentialPDFReal θ₂⁻¹) =
      (1 + Real.log θ₂) - (α / 2) * gosCStar r n m k := by
  have hFm : AEMeasurable (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (ProbabilityTheory.monotone_cdf _).measurable.aemeasurable
  have hFY : ∀ y ∈ Set.Ioi (0 : ℝ),
      ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹) y ∈ Set.Icc (0 : ℝ) 1 :=
    fun y _ ↦ ⟨ProbabilityTheory.cdf_nonneg _ y, ProbabilityTheory.cdf_le_one _ y⟩
  rw [kerridgeInaccuracy_concomitantGOSPDF_integral α r n m k hFm hFY
      (gbed_integrable_pdf_mul_log hθ₂),
    gbed_shannonEntropy hθ₂, gbed_phiFunctional hθ₂]
  ring

/-- Order-statistic concomitant inaccuracy for the Gumbel bivariate exponential distribution:
$I(f_{Y_{[r:n]}}, f_Y) = (1 + \log \theta_2) - \frac{\alpha}{2} \frac{n - 2r + 1}{n + 1}$. -/
theorem gbed_orderStat_inaccuracy {θ₂ : ℝ} (hθ₂ : 0 < θ₂) (α : ℝ) {r n : ℕ} (hrn : r ≤ n) :
    InformationTheory.kerridgeInaccuracy
        (concomitantOrderStatPDF (ProbabilityTheory.exponentialPDFReal θ₂⁻¹)
          (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) α r n)
        (ProbabilityTheory.exponentialPDFReal θ₂⁻¹) =
      (1 + Real.log θ₂) - (α / 2) * (((n : ℝ) - 2 * (r : ℝ) + 1) / ((n : ℝ) + 1)) := by
  rw [concomitantOrderStatPDF_def, gbed_gos_inaccuracy hθ₂ α r n 0 1, gosCStar_orderStat hrn]

/-- Extreme difference $A_\alpha(n) = I(f_{Y_{[n:n]}}, f_Y) - I(f_{Y_{[1:n]}}, f_Y)$ for GBED. -/
theorem gbed_orderStat_diff {θ₂ : ℝ} (hθ₂ : 0 < θ₂) (α : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    InformationTheory.kerridgeInaccuracy
          (concomitantOrderStatPDF (ProbabilityTheory.exponentialPDFReal θ₂⁻¹)
            (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) α n n)
          (ProbabilityTheory.exponentialPDFReal θ₂⁻¹) -
        InformationTheory.kerridgeInaccuracy
          (concomitantOrderStatPDF (ProbabilityTheory.exponentialPDFReal θ₂⁻¹)
            (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) α 1 n)
          (ProbabilityTheory.exponentialPDFReal θ₂⁻¹) =
      α * (((n : ℝ) - 1) / ((n : ℝ) + 1)) := by
  rw [gbed_orderStat_inaccuracy hθ₂ α le_rfl, gbed_orderStat_inaccuracy hθ₂ α hn]
  push_cast
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn1]
  ring

/-- Positivity of $A_\alpha(n)$ for GBED when $\alpha > 0$ and $n > 1$. -/
theorem gbed_orderStat_diff_pos {θ₂ : ℝ} (hθ₂ : 0 < θ₂) {α : ℝ} (hα : 0 < α)
    {n : ℕ} (hn : 1 < n) :
    0 < InformationTheory.kerridgeInaccuracy
          (concomitantOrderStatPDF (ProbabilityTheory.exponentialPDFReal θ₂⁻¹)
            (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) α n n)
          (ProbabilityTheory.exponentialPDFReal θ₂⁻¹) -
        InformationTheory.kerridgeInaccuracy
          (concomitantOrderStatPDF (ProbabilityTheory.exponentialPDFReal θ₂⁻¹)
            (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) α 1 n)
          (ProbabilityTheory.exponentialPDFReal θ₂⁻¹) := by
  rw [gbed_orderStat_diff hθ₂ α (by omega)]
  simpa only [one_mul] using mul_const_ratio_pos zero_lt_one hα hn

/-- Negativity of $A_\alpha(n)$ for GBED when $\alpha < 0$ and $n > 1$. -/
theorem gbed_orderStat_diff_neg {θ₂ : ℝ} (hθ₂ : 0 < θ₂) {α : ℝ} (hα : α < 0)
    {n : ℕ} (hn : 1 < n) :
    InformationTheory.kerridgeInaccuracy
          (concomitantOrderStatPDF (ProbabilityTheory.exponentialPDFReal θ₂⁻¹)
            (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) α n n)
          (ProbabilityTheory.exponentialPDFReal θ₂⁻¹) -
        InformationTheory.kerridgeInaccuracy
          (concomitantOrderStatPDF (ProbabilityTheory.exponentialPDFReal θ₂⁻¹)
            (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) α 1 n)
          (ProbabilityTheory.exponentialPDFReal θ₂⁻¹) < 0 := by
  rw [gbed_orderStat_diff hθ₂ α (by omega)]
  simpa only [one_mul] using mul_const_ratio_neg zero_lt_one hα hn

/-- Vanishing of $A_\alpha(n)$ for GBED when $n = 1$ or $\alpha = 0$. -/
theorem gbed_orderStat_diff_zero {θ₂ : ℝ} (hθ₂ : 0 < θ₂) {α : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (h : n = 1 ∨ α = 0) :
    InformationTheory.kerridgeInaccuracy
          (concomitantOrderStatPDF (ProbabilityTheory.exponentialPDFReal θ₂⁻¹)
            (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) α n n)
          (ProbabilityTheory.exponentialPDFReal θ₂⁻¹) -
        InformationTheory.kerridgeInaccuracy
          (concomitantOrderStatPDF (ProbabilityTheory.exponentialPDFReal θ₂⁻¹)
            (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) α 1 n)
          (ProbabilityTheory.exponentialPDFReal θ₂⁻¹) = 0 := by
  rw [gbed_orderStat_diff hθ₂ α hn]
  simpa only [one_mul] using mul_const_ratio_zero (c := (1 : ℝ)) h

/-- Difference $B_{\alpha,n}(r) = I(f_{Y_{[r:n]}}, f_Y) - H(Y)$ for GBED. -/
theorem gbed_orderStat_sub_entropy {θ₂ : ℝ} (hθ₂ : 0 < θ₂) (α : ℝ) {r n : ℕ} (hrn : r ≤ n) :
    InformationTheory.kerridgeInaccuracy
          (concomitantOrderStatPDF (ProbabilityTheory.exponentialPDFReal θ₂⁻¹)
            (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) α r n)
          (ProbabilityTheory.exponentialPDFReal θ₂⁻¹) -
        InformationTheory.kerridgeInaccuracy (ProbabilityTheory.exponentialPDFReal θ₂⁻¹)
          (ProbabilityTheory.exponentialPDFReal θ₂⁻¹) =
      -(α / 2) * (((n : ℝ) - 2 * (r : ℝ) + 1) / ((n : ℝ) + 1)) := by
  rw [gbed_orderStat_inaccuracy hθ₂ α hrn, gbed_shannonEntropy hθ₂]
  ring

/-- Positivity of $B_{\alpha,n}(r)$ for GBED when either $\alpha < 0$ and $r < (n + 1)/2$, or
$\alpha > 0$ and $(n + 1)/2 < r$. -/
theorem gbed_orderStat_sub_entropy_pos {θ₂ : ℝ} (hθ₂ : 0 < θ₂) {α : ℝ} {r n : ℕ} (hrn : r ≤ n)
    (h : (α < 0 ∧ (r : ℝ) < ((n : ℝ) + 1) / 2) ∨ (0 < α ∧ ((n : ℝ) + 1) / 2 < (r : ℝ))) :
    0 < InformationTheory.kerridgeInaccuracy
          (concomitantOrderStatPDF (ProbabilityTheory.exponentialPDFReal θ₂⁻¹)
            (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) α r n)
          (ProbabilityTheory.exponentialPDFReal θ₂⁻¹) -
        InformationTheory.kerridgeInaccuracy (ProbabilityTheory.exponentialPDFReal θ₂⁻¹)
          (ProbabilityTheory.exponentialPDFReal θ₂⁻¹) := by
  rw [gbed_orderStat_sub_entropy hθ₂ α hrn]
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  rcases h with ⟨hα, hlt⟩ | ⟨hα, hgt⟩
  · have hnum : 0 < (n : ℝ) - 2 * (r : ℝ) + 1 := by linarith
    have hdiv : 0 < ((n : ℝ) - 2 * (r : ℝ) + 1) / ((n : ℝ) + 1) := div_pos hnum hn1
    nlinarith
  · have hnum : (n : ℝ) - 2 * (r : ℝ) + 1 < 0 := by linarith
    have hdiv : ((n : ℝ) - 2 * (r : ℝ) + 1) / ((n : ℝ) + 1) < 0 := div_neg_of_neg_of_pos hnum hn1
    nlinarith

/-- Negativity of $B_{\alpha,n}(r)$ for GBED when either $\alpha < 0$ and $(n + 1)/2 < r$, or
$\alpha > 0$ and $r < (n + 1)/2$. -/
theorem gbed_orderStat_sub_entropy_neg {θ₂ : ℝ} (hθ₂ : 0 < θ₂) {α : ℝ} {r n : ℕ} (hrn : r ≤ n)
    (h : (α < 0 ∧ ((n : ℝ) + 1) / 2 < (r : ℝ)) ∨ (0 < α ∧ (r : ℝ) < ((n : ℝ) + 1) / 2)) :
    InformationTheory.kerridgeInaccuracy
          (concomitantOrderStatPDF (ProbabilityTheory.exponentialPDFReal θ₂⁻¹)
            (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) α r n)
          (ProbabilityTheory.exponentialPDFReal θ₂⁻¹) -
        InformationTheory.kerridgeInaccuracy (ProbabilityTheory.exponentialPDFReal θ₂⁻¹)
          (ProbabilityTheory.exponentialPDFReal θ₂⁻¹) < 0 := by
  rw [gbed_orderStat_sub_entropy hθ₂ α hrn]
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  rcases h with ⟨hα, hgt⟩ | ⟨hα, hlt⟩
  · have hnum : (n : ℝ) - 2 * (r : ℝ) + 1 < 0 := by linarith
    have hdiv : ((n : ℝ) - 2 * (r : ℝ) + 1) / ((n : ℝ) + 1) < 0 := div_neg_of_neg_of_pos hnum hn1
    nlinarith
  · have hnum : 0 < (n : ℝ) - 2 * (r : ℝ) + 1 := by linarith
    have hdiv : 0 < ((n : ℝ) - 2 * (r : ℝ) + 1) / ((n : ℝ) + 1) := div_pos hnum hn1
    nlinarith

/-- Vanishing of $B_{\alpha,n}(r)$ for GBED when $\alpha = 0$ or $2 r = n + 1$. -/
theorem gbed_orderStat_sub_entropy_zero {θ₂ : ℝ} (hθ₂ : 0 < θ₂) {α : ℝ} {r n : ℕ} (hrn : r ≤ n)
    (h : α = 0 ∨ 2 * r = n + 1) :
    InformationTheory.kerridgeInaccuracy
          (concomitantOrderStatPDF (ProbabilityTheory.exponentialPDFReal θ₂⁻¹)
            (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) α r n)
          (ProbabilityTheory.exponentialPDFReal θ₂⁻¹) -
        InformationTheory.kerridgeInaccuracy (ProbabilityTheory.exponentialPDFReal θ₂⁻¹)
          (ProbabilityTheory.exponentialPDFReal θ₂⁻¹) = 0 := by
  rw [gbed_orderStat_sub_entropy hθ₂ α hrn]
  rcases h with rfl | h2r
  · simp
  · have hcast : (2 : ℝ) * (r : ℝ) = (n : ℝ) + 1 := by exact_mod_cast h2r
    have hnum : (n : ℝ) - 2 * (r : ℝ) + 1 = 0 := by linarith
    rw [hnum, zero_div, mul_zero]

/-- Strict monotonicity of $I(f_{Y_{[r:n]}}, f_Y)$ in $r$ for GBED when $\alpha > 0$. -/
theorem gbed_orderStat_inaccuracy_strictMono {θ₂ : ℝ} (hθ₂ : 0 < θ₂) {α : ℝ} (hα : 0 < α)
    {r₁ r₂ n : ℕ} (hr₁₂ : r₁ < r₂) (hr₂n : r₂ ≤ n) :
    InformationTheory.kerridgeInaccuracy
        (concomitantOrderStatPDF (ProbabilityTheory.exponentialPDFReal θ₂⁻¹)
          (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) α r₁ n)
        (ProbabilityTheory.exponentialPDFReal θ₂⁻¹) <
      InformationTheory.kerridgeInaccuracy
        (concomitantOrderStatPDF (ProbabilityTheory.exponentialPDFReal θ₂⁻¹)
          (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) α r₂ n)
        (ProbabilityTheory.exponentialPDFReal θ₂⁻¹) := by
  rw [gbed_orderStat_inaccuracy hθ₂ α (le_trans hr₁₂.le hr₂n),
    gbed_orderStat_inaccuracy hθ₂ α hr₂n]
  have hcast : (r₁ : ℝ) < (r₂ : ℝ) := by exact_mod_cast hr₁₂
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  have hdiff : ((n : ℝ) - 2 * (r₂ : ℝ) + 1) / ((n : ℝ) + 1) <
      ((n : ℝ) - 2 * (r₁ : ℝ) + 1) / ((n : ℝ) + 1) :=
    div_lt_div_of_pos_right (by linarith) hn1
  nlinarith

/-- Strict antitonicity of $I(f_{Y_{[r:n]}}, f_Y)$ in $r$ for GBED when $\alpha < 0$. -/
theorem gbed_orderStat_inaccuracy_strictAnti {θ₂ : ℝ} (hθ₂ : 0 < θ₂) {α : ℝ} (hα : α < 0)
    {r₁ r₂ n : ℕ} (hr₁₂ : r₁ < r₂) (hr₂n : r₂ ≤ n) :
    InformationTheory.kerridgeInaccuracy
        (concomitantOrderStatPDF (ProbabilityTheory.exponentialPDFReal θ₂⁻¹)
          (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) α r₂ n)
        (ProbabilityTheory.exponentialPDFReal θ₂⁻¹) <
      InformationTheory.kerridgeInaccuracy
        (concomitantOrderStatPDF (ProbabilityTheory.exponentialPDFReal θ₂⁻¹)
          (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) α r₁ n)
        (ProbabilityTheory.exponentialPDFReal θ₂⁻¹) := by
  rw [gbed_orderStat_inaccuracy hθ₂ α (le_trans hr₁₂.le hr₂n),
    gbed_orderStat_inaccuracy hθ₂ α hr₂n]
  have hcast : (r₁ : ℝ) < (r₂ : ℝ) := by exact_mod_cast hr₁₂
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  have hdiff : ((n : ℝ) - 2 * (r₂ : ℝ) + 1) / ((n : ℝ) + 1) <
      ((n : ℝ) - 2 * (r₁ : ℝ) + 1) / ((n : ℝ) + 1) :=
    div_lt_div_of_pos_right (by linarith) hn1
  nlinarith

/-! ### Example 6: GBED Upper Record Values -/

/-- Exact upper-record concomitant inaccuracy for GBED:
$I(f_{R_{[r]}}, f_Y) = (1 + \log \theta_2) - \frac{\alpha}{2} (2^{1 - r} - 1)$. -/
theorem gbed_record_inaccuracy {θ₂ : ℝ} (hθ₂ : 0 < θ₂) (α : ℝ) {r : ℕ} (hr : 1 ≤ r) :
    InformationTheory.kerridgeInaccuracy
        (concomitantRecordPDF (ProbabilityTheory.exponentialPDFReal θ₂⁻¹)
          (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) α r)
        (ProbabilityTheory.exponentialPDFReal θ₂⁻¹) =
      (1 + Real.log θ₂) - (α / 2) * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1) := by
  rw [concomitantRecordPDF_def, gbed_gos_inaccuracy hθ₂ α r r (-1) 1, gosCStar_record r hr]

/-- Consecutive record-inaccuracy difference $A_\alpha(r) = I(f_{R_{[r]}}, f_Y) -
I(f_{R_{[r-1]}}, f_Y) = \alpha \cdot 2^{-r}$ for GBED ($r \ge 2$). -/
theorem gbed_record_diff {θ₂ : ℝ} (hθ₂ : 0 < θ₂) (α : ℝ) {r : ℕ} (hr : 2 ≤ r) :
    InformationTheory.kerridgeInaccuracy
          (concomitantRecordPDF (ProbabilityTheory.exponentialPDFReal θ₂⁻¹)
            (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) α r)
          (ProbabilityTheory.exponentialPDFReal θ₂⁻¹) -
        InformationTheory.kerridgeInaccuracy
          (concomitantRecordPDF (ProbabilityTheory.exponentialPDFReal θ₂⁻¹)
            (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) α (r - 1))
          (ProbabilityTheory.exponentialPDFReal θ₂⁻¹) =
      α * (2 : ℝ) ^ (-(r : ℤ)) := by
  rw [gbed_record_inaccuracy hθ₂ α (by omega), gbed_record_inaccuracy hθ₂ α (by omega)]
  have hcast : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
  rw [hcast]
  have h1 : (2 : ℝ) ^ (1 - ((r : ℤ) - 1)) = 4 * (2 : ℝ) ^ (-(r : ℤ)) := by
    have heq : (1 - ((r : ℤ) - 1)) = 2 + (-(r : ℤ)) := by omega
    rw [heq, zpow_add₀ two_ne_zero]
    norm_num
  have h2 : (2 : ℝ) ^ (1 - (r : ℤ)) = 2 * (2 : ℝ) ^ (-(r : ℤ)) := by
    have heq : (1 - (r : ℤ)) = 1 + (-(r : ℤ)) := by omega
    rw [heq, zpow_add₀ two_ne_zero]
    norm_num
  rw [h1, h2]
  ring

/-- Positivity of $A_\alpha(r)$ for GBED upper records when $\alpha > 0$ and $r \ge 2$. -/
theorem gbed_record_diff_pos {θ₂ : ℝ} (hθ₂ : 0 < θ₂) {α : ℝ} (hα : 0 < α)
    {r : ℕ} (hr : 2 ≤ r) :
    0 < InformationTheory.kerridgeInaccuracy
          (concomitantRecordPDF (ProbabilityTheory.exponentialPDFReal θ₂⁻¹)
            (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) α r)
          (ProbabilityTheory.exponentialPDFReal θ₂⁻¹) -
        InformationTheory.kerridgeInaccuracy
          (concomitantRecordPDF (ProbabilityTheory.exponentialPDFReal θ₂⁻¹)
            (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) α (r - 1))
          (ProbabilityTheory.exponentialPDFReal θ₂⁻¹) := by
  rw [gbed_record_diff hθ₂ α hr]
  exact mul_pos hα (zpow_pos zero_lt_two _)

/-- Negativity of $A_\alpha(r)$ for GBED upper records when $\alpha < 0$ and $r \ge 2$. -/
theorem gbed_record_diff_neg {θ₂ : ℝ} (hθ₂ : 0 < θ₂) {α : ℝ} (hα : α < 0)
    {r : ℕ} (hr : 2 ≤ r) :
    InformationTheory.kerridgeInaccuracy
          (concomitantRecordPDF (ProbabilityTheory.exponentialPDFReal θ₂⁻¹)
            (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) α r)
          (ProbabilityTheory.exponentialPDFReal θ₂⁻¹) -
        InformationTheory.kerridgeInaccuracy
          (concomitantRecordPDF (ProbabilityTheory.exponentialPDFReal θ₂⁻¹)
            (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) α (r - 1))
          (ProbabilityTheory.exponentialPDFReal θ₂⁻¹) < 0 := by
  rw [gbed_record_diff hθ₂ α hr]
  exact mul_neg_of_neg_of_pos hα (zpow_pos zero_lt_two _)

/-- Vanishing of $A_\alpha(r)$ for GBED upper records when $\alpha = 0$. -/
theorem gbed_record_diff_zero {θ₂ : ℝ} (hθ₂ : 0 < θ₂) {r : ℕ} (hr : 2 ≤ r) :
    InformationTheory.kerridgeInaccuracy
          (concomitantRecordPDF (ProbabilityTheory.exponentialPDFReal θ₂⁻¹)
            (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) 0 r)
          (ProbabilityTheory.exponentialPDFReal θ₂⁻¹) -
        InformationTheory.kerridgeInaccuracy
          (concomitantRecordPDF (ProbabilityTheory.exponentialPDFReal θ₂⁻¹)
            (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) 0 (r - 1))
          (ProbabilityTheory.exponentialPDFReal θ₂⁻¹) = 0 := by
  rw [gbed_record_diff hθ₂ 0 hr, zero_mul]

/-- Difference $B_{\alpha}(r) = I(f_{R_{[r]}}, f_Y) - H(Y) = -\frac{\alpha}{2}(2^{1 - r} - 1)$
for GBED upper records ($r \ge 1$). -/
theorem gbed_record_sub_entropy {θ₂ : ℝ} (hθ₂ : 0 < θ₂) (α : ℝ) {r : ℕ} (hr : 1 ≤ r) :
    InformationTheory.kerridgeInaccuracy
          (concomitantRecordPDF (ProbabilityTheory.exponentialPDFReal θ₂⁻¹)
            (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) α r)
          (ProbabilityTheory.exponentialPDFReal θ₂⁻¹) -
        InformationTheory.kerridgeInaccuracy (ProbabilityTheory.exponentialPDFReal θ₂⁻¹)
          (ProbabilityTheory.exponentialPDFReal θ₂⁻¹) =
      -(α / 2) * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1) := by
  rw [gbed_record_inaccuracy hθ₂ α hr, gbed_shannonEntropy hθ₂]
  ring

/-- Positivity of $I(f_{R_{[r]}}, f_Y) - H(Y)$ for GBED upper records when $\alpha > 0$ and
$r > 1$. -/
theorem gbed_record_sub_entropy_pos {θ₂ : ℝ} (hθ₂ : 0 < θ₂) {α : ℝ} (hα : 0 < α)
    {r : ℕ} (hr : 1 < r) :
    0 < InformationTheory.kerridgeInaccuracy
          (concomitantRecordPDF (ProbabilityTheory.exponentialPDFReal θ₂⁻¹)
            (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) α r)
          (ProbabilityTheory.exponentialPDFReal θ₂⁻¹) -
        InformationTheory.kerridgeInaccuracy (ProbabilityTheory.exponentialPDFReal θ₂⁻¹)
          (ProbabilityTheory.exponentialPDFReal θ₂⁻¹) := by
  rw [gbed_record_sub_entropy hθ₂ α (by omega)]
  have hlt : (2 : ℝ) ^ (1 - (r : ℤ)) < 1 :=
    zpow_lt_one_of_neg₀ (by norm_num : (1 : ℝ) < 2) (by omega)
  nlinarith

/-- Negativity of $I(f_{R_{[r]}}, f_Y) - H(Y)$ for GBED upper records when $\alpha < 0$ and
$r > 1$. -/
theorem gbed_record_sub_entropy_neg {θ₂ : ℝ} (hθ₂ : 0 < θ₂) {α : ℝ} (hα : α < 0)
    {r : ℕ} (hr : 1 < r) :
    InformationTheory.kerridgeInaccuracy
          (concomitantRecordPDF (ProbabilityTheory.exponentialPDFReal θ₂⁻¹)
            (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) α r)
          (ProbabilityTheory.exponentialPDFReal θ₂⁻¹) -
        InformationTheory.kerridgeInaccuracy (ProbabilityTheory.exponentialPDFReal θ₂⁻¹)
          (ProbabilityTheory.exponentialPDFReal θ₂⁻¹) < 0 := by
  rw [gbed_record_sub_entropy hθ₂ α (by omega)]
  have hlt : (2 : ℝ) ^ (1 - (r : ℤ)) < 1 :=
    zpow_lt_one_of_neg₀ (by norm_num : (1 : ℝ) < 2) (by omega)
  nlinarith

/-- Vanishing of $I(f_{R_{[r]}}, f_Y) - H(Y)$ for GBED upper records when $r = 1$ or
$\alpha = 0$. -/
theorem gbed_record_sub_entropy_zero {θ₂ : ℝ} (hθ₂ : 0 < θ₂) {α : ℝ} {r : ℕ}
    (hr : 1 ≤ r) (h : r = 1 ∨ α = 0) :
    InformationTheory.kerridgeInaccuracy
          (concomitantRecordPDF (ProbabilityTheory.exponentialPDFReal θ₂⁻¹)
            (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) α r)
          (ProbabilityTheory.exponentialPDFReal θ₂⁻¹) -
        InformationTheory.kerridgeInaccuracy (ProbabilityTheory.exponentialPDFReal θ₂⁻¹)
          (ProbabilityTheory.exponentialPDFReal θ₂⁻¹) = 0 := by
  rw [gbed_record_sub_entropy hθ₂ α hr]
  rcases h with rfl | rfl <;> norm_num

/-- Concrete counterexample at $\theta_2 = 1, r = 2, \alpha = 1$ disproving the sign error in the
claimed GBED upper-record inaccuracy formula and both associated sign claims. -/
theorem gbed_record_erratum_counterexample :
    InformationTheory.kerridgeInaccuracy
        (concomitantRecordPDF (ProbabilityTheory.exponentialPDFReal (1 : ℝ)⁻¹)
          (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure (1 : ℝ)⁻¹)) 1 2)
        (ProbabilityTheory.exponentialPDFReal (1 : ℝ)⁻¹) ≠
      (1 + Real.log 1) + (1 / 2 : ℝ) * ((2 : ℝ) ^ (1 - (2 : ℤ)) - 1) ∧
    InformationTheory.kerridgeInaccuracy
          (concomitantRecordPDF (ProbabilityTheory.exponentialPDFReal (1 : ℝ)⁻¹)
            (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure (1 : ℝ)⁻¹)) 1 2)
          (ProbabilityTheory.exponentialPDFReal (1 : ℝ)⁻¹) -
        InformationTheory.kerridgeInaccuracy
          (concomitantRecordPDF (ProbabilityTheory.exponentialPDFReal (1 : ℝ)⁻¹)
            (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure (1 : ℝ)⁻¹)) 1 1)
          (ProbabilityTheory.exponentialPDFReal (1 : ℝ)⁻¹) ≠
      -(1 : ℝ) * (2 : ℝ) ^ (-(2 : ℤ)) ∧
    0 < InformationTheory.kerridgeInaccuracy
          (concomitantRecordPDF (ProbabilityTheory.exponentialPDFReal (1 : ℝ)⁻¹)
            (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure (1 : ℝ)⁻¹)) 1 2)
          (ProbabilityTheory.exponentialPDFReal (1 : ℝ)⁻¹) -
        InformationTheory.kerridgeInaccuracy
          (concomitantRecordPDF (ProbabilityTheory.exponentialPDFReal (1 : ℝ)⁻¹)
            (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure (1 : ℝ)⁻¹)) 1 1)
          (ProbabilityTheory.exponentialPDFReal (1 : ℝ)⁻¹) ∧
    InformationTheory.kerridgeInaccuracy
          (concomitantRecordPDF (ProbabilityTheory.exponentialPDFReal (1 : ℝ)⁻¹)
            (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure (1 : ℝ)⁻¹)) 1 2)
          (ProbabilityTheory.exponentialPDFReal (1 : ℝ)⁻¹) -
        InformationTheory.kerridgeInaccuracy (ProbabilityTheory.exponentialPDFReal (1 : ℝ)⁻¹)
          (ProbabilityTheory.exponentialPDFReal (1 : ℝ)⁻¹) ≠
      (1 / 2 : ℝ) * ((2 : ℝ) ^ (1 - (2 : ℤ)) - 1) ∧
    0 < InformationTheory.kerridgeInaccuracy
          (concomitantRecordPDF (ProbabilityTheory.exponentialPDFReal (1 : ℝ)⁻¹)
            (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure (1 : ℝ)⁻¹)) 1 2)
          (ProbabilityTheory.exponentialPDFReal (1 : ℝ)⁻¹) -
        InformationTheory.kerridgeInaccuracy (ProbabilityTheory.exponentialPDFReal (1 : ℝ)⁻¹)
          (ProbabilityTheory.exponentialPDFReal (1 : ℝ)⁻¹) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [gbed_record_inaccuracy zero_lt_one 1 (by omega)]
    norm_num
  · rw [gbed_record_diff zero_lt_one 1 (by omega)]
    norm_num
  · exact gbed_record_diff_pos zero_lt_one zero_lt_one (by omega)
  · rw [gbed_record_sub_entropy zero_lt_one 1 (by omega)]
    norm_num
  · exact gbed_record_sub_entropy_pos zero_lt_one zero_lt_one (by omega)

end Papers.arxiv_2009_01800
