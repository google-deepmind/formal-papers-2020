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
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
public import TauCeti.Probability.Distributions.Weibull.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Kerridge Inaccuracy for the Morgenstern Type Bivariate Rayleigh Distribution

This module formalizes Example 3 of Section 2 of S. Daneshi, A. Nezakati, S. Tahmasebi, and
M. Longobardi, *Inaccuracy measures for concomitants of generalized order statistics in
Morgenstern family* (`arXiv:2009.01800v1`):

- Joint Morgenstern Rayleigh CDF identity `fgmJointCdf_rayleigh` on
  `TauCeti.Probability.weibullMeasure 2 (Real.sqrt 2 * σ)`.
- Rayleigh Shannon entropy `rayleigh_shannonEntropy`
  ($1 - \frac{1}{2}\psi(1) + \log(\sigma_2 / \sqrt{2})$), order-statistic concomitant inaccuracy
  `rayleigh_orderStat_inaccuracy` (Eq. (11)), extreme difference $W_\alpha(n)$, and its sign
  trichotomy.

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

private lemma rayleigh_pdf_eq {σ₂ y : ℝ} (hσ₂ : 0 < σ₂) (hy : 0 < y) :
    TauCeti.Probability.weibullPDFReal 2 (Real.sqrt 2 * σ₂) y =
      (y / σ₂ ^ 2) * Real.exp (-(y ^ 2 / (2 * σ₂ ^ 2))) := by
  have hs : 0 < Real.sqrt 2 * σ₂ := mul_pos (Real.sqrt_pos.mpr zero_lt_two) hσ₂
  rw [TauCeti.Probability.weibullPDFReal_of_pos zero_lt_two hs hy]
  have hsq : (Real.sqrt 2 * σ₂) ^ 2 = 2 * σ₂ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]
  have hrpow1 : (y / (Real.sqrt 2 * σ₂)) ^ ((2 : ℝ) - 1) = y / (Real.sqrt 2 * σ₂) := by
    norm_num
  have hrpow2 : (y / (Real.sqrt 2 * σ₂)) ^ (2 : ℝ) = y ^ 2 / (2 * σ₂ ^ 2) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow]
    norm_cast at hsq ⊢
    rw [hsq]
  rw [hrpow1, hrpow2]
  have hmul : (2 / (Real.sqrt 2 * σ₂)) * (y / (Real.sqrt 2 * σ₂)) = y / σ₂ ^ 2 := by
    have hden : (Real.sqrt 2 * σ₂) * (Real.sqrt 2 * σ₂) = 2 * σ₂ ^ 2 := by
      rw [← sq, hsq]
    rw [div_mul_div_comm, hden]
    field_simp [hσ₂.ne']
  rw [hmul]

private lemma rayleigh_cdf_eq {σ₂ y : ℝ} (hσ₂ : 0 < σ₂) (hy : 0 < y) :
    ProbabilityTheory.cdf (TauCeti.Probability.weibullMeasure 2 (Real.sqrt 2 * σ₂)) y =
      1 - Real.exp (-(y ^ 2 / (2 * σ₂ ^ 2))) := by
  have hs : 0 < Real.sqrt 2 * σ₂ := mul_pos (Real.sqrt_pos.mpr zero_lt_two) hσ₂
  rw [TauCeti.Probability.cdf_weibullMeasure_eq zero_lt_two hs y,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hy))]
  have hsq : (Real.sqrt 2 * σ₂) ^ 2 = 2 * σ₂ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]
  have hrpow2 : (y / (Real.sqrt 2 * σ₂)) ^ (2 : ℝ) = y ^ 2 / (2 * σ₂ ^ 2) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow]
    norm_cast at hsq ⊢
    rw [hsq]
  rw [hrpow2]

private lemma rayleigh_quad_image {σ₂ : ℝ} (hσ₂ : 0 < σ₂) :
    (fun y : ℝ ↦ y ^ 2 / (2 * σ₂ ^ 2)) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
  ext t
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact Set.mem_Ioi.mpr (div_pos (sq_pos_of_pos (Set.mem_Ioi.mp hy)) (by positivity))
  · intro ht
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    refine ⟨Real.sqrt (2 * σ₂ ^ 2 * t), Real.sqrt_pos.mpr (by positivity), ?_⟩
    dsimp only
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hσ₂.ne']

private lemma rayleigh_quad_hasDerivAt {σ₂ : ℝ} (hσ₂ : 0 < σ₂) (y : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x ^ 2 / (2 * σ₂ ^ 2)) (y / σ₂ ^ 2) y := by
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * y) y := by
    simpa [pow_one] using hasDerivAt_pow 2 y
  convert hsq.div_const (2 * σ₂ ^ 2) using 1
  field_simp [hσ₂.ne']

private lemma rayleigh_quad_monotoneOn {σ₂ : ℝ} (hσ₂ : 0 < σ₂) :
    MonotoneOn (fun x : ℝ ↦ x ^ 2 / (2 * σ₂ ^ 2)) (Set.Ioi 0) := by
  intro x hx y hy hxy
  exact div_le_div_of_nonneg_right
    (sq_le_sq' (by linarith [Set.mem_Ioi.mp hx, Set.mem_Ioi.mp hy]) hxy) (by positivity)

private lemma rayleigh_log_pdf_eq {σ₂ y : ℝ} (hσ₂ : 0 < σ₂) (hy : 0 < y) :
    Real.log (TauCeti.Probability.weibullPDFReal 2 (Real.sqrt 2 * σ₂) y) =
      (1 / 2 : ℝ) * Real.log (y ^ 2 / (2 * σ₂ ^ 2)) - y ^ 2 / (2 * σ₂ ^ 2) -
        Real.log (σ₂ / Real.sqrt 2) := by
  rw [rayleigh_pdf_eq hσ₂ hy,
    Real.log_mul (div_pos hy (sq_pos_of_pos hσ₂)).ne' (Real.exp_pos _).ne',
    Real.log_exp]
  have hrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hlog_t : Real.log (y ^ 2 / (2 * σ₂ ^ 2)) =
      2 * Real.log y - 2 * Real.log σ₂ - Real.log 2 := by
    rw [Real.log_div (sq_pos_of_pos hy).ne' (by positivity),
      Real.log_pow, Real.log_mul two_ne_zero (sq_pos_of_pos hσ₂).ne', Real.log_pow]
    push_cast
    ring
  rw [hlog_t, Real.log_div hy.ne' (sq_pos_of_pos hσ₂).ne', Real.log_pow,
    Real.log_div hσ₂.ne' hrt.ne', Real.log_sqrt zero_le_two]
  push_cast
  ring

private lemma integral_Ioi_exp_log_linear {r c : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦
      (r * Real.exp (-(r * t))) * ((1 / 2 : ℝ) * Real.log t - t - c)) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), (r * Real.exp (-(r * t))) * ((1 / 2 : ℝ) * Real.log t - t - c) =
        (1 / 2 : ℝ) * (Real.digamma 1 - Real.log r) - r⁻¹ - c := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure r) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  have hint_log : Integrable Real.log (ProbabilityTheory.expMeasure r) :=
    TauCeti.Probability.integrable_log_expMeasure hr
  have hint_id : Integrable (fun t : ℝ ↦ t) (ProbabilityTheory.expMeasure r) := by
    simpa only [pow_one] using TauCeti.Probability.integrable_pow_expMeasure hr 1
  have hsub : Integrable (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log t - t)
      (ProbabilityTheory.expMeasure r) :=
    (hint_log.const_mul (1 / 2)).sub hint_id
  have hint : Integrable (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log t - t - c)
      (ProbabilityTheory.expMeasure r) :=
    hsub.sub (integrable_const c)
  constructor
  · have h := (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr
      (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log t - t - c)).mp hint
    simpa only [smul_eq_mul] using h
  · have h := TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr
      (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log t - t - c)
    simp only [smul_eq_mul] at h
    rw [← h, integral_sub hsub (integrable_const c),
      integral_sub (hint_log.const_mul (1 / 2)) hint_id, integral_const_mul,
      TauCeti.Probability.integral_log_expMeasure hr,
      TauCeti.Probability.integral_id_expMeasure hr,
      integral_const, probReal_univ, one_smul, Real.digamma_one]

private lemma rayleigh_integrable_pdf_mul_log {σ₂ : ℝ} (hσ₂ : 0 < σ₂) :
    IntegrableOn (fun y : ℝ ↦
      TauCeti.Probability.weibullPDFReal 2 (Real.sqrt 2 * σ₂) y *
        Real.log (TauCeti.Probability.weibullPDFReal 2 (Real.sqrt 2 * σ₂) y)) (Set.Ioi 0) := by
  set c : ℝ := Real.log (σ₂ / Real.sqrt 2)
  have hiff := MeasureTheory.integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    measurableSet_Ioi
    (fun y _ ↦ (rayleigh_quad_hasDerivAt hσ₂ y).hasDerivWithinAt)
    (rayleigh_quad_monotoneOn hσ₂)
    (fun t : ℝ ↦ Real.exp (-t) * ((1 / 2 : ℝ) * Real.log t - t - c))
  rw [rayleigh_quad_image hσ₂] at hiff
  have hexp1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * ((1 / 2 : ℝ) * Real.log t - t - c))
      (Set.Ioi 0) := by
    simpa only [one_mul] using (integral_Ioi_exp_log_linear (r := 1) (c := c) zero_lt_one).1
  refine (hiff.mp hexp1).congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
  have hy0 : 0 < y := Set.mem_Ioi.mp hy
  dsimp only
  rw [rayleigh_log_pdf_eq hσ₂ hy0, rayleigh_pdf_eq hσ₂ hy0]
  simp only [smul_eq_mul, c]
  ring

/-! ### Example 3: Morgenstern Type Bivariate Rayleigh Distribution -/

/-- Joint CDF of the Morgenstern type bivariate Rayleigh distribution on $(0, \infty)^2$:
$F(x, y) = (1 - e^{-x^2 / (2\sigma_1^2)})(1 - e^{-y^2 / (2\sigma_2^2)})
(1 + \alpha e^{-x^2 / (2\sigma_1^2) - y^2 / (2\sigma_2^2)})$. -/
theorem fgmJointCdf_rayleigh {σ₁ σ₂ x y : ℝ} (α : ℝ)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hx : 0 < x) (hy : 0 < y) :
    fgmJointCdf
        (ProbabilityTheory.cdf (TauCeti.Probability.weibullMeasure 2 (Real.sqrt 2 * σ₁)))
        (ProbabilityTheory.cdf (TauCeti.Probability.weibullMeasure 2 (Real.sqrt 2 * σ₂)))
        α x y =
      (1 - Real.exp (-(x ^ 2 / (2 * σ₁ ^ 2)))) * (1 - Real.exp (-(y ^ 2 / (2 * σ₂ ^ 2)))) *
        (1 + α * Real.exp (-(x ^ 2 / (2 * σ₁ ^ 2)) - y ^ 2 / (2 * σ₂ ^ 2))) := by
  rw [fgmJointCdf_apply, rayleigh_cdf_eq hσ₁ hx, rayleigh_cdf_eq hσ₂ hy]
  have hexp : Real.exp (-(x ^ 2 / (2 * σ₁ ^ 2)) - y ^ 2 / (2 * σ₂ ^ 2)) =
      Real.exp (-(x ^ 2 / (2 * σ₁ ^ 2))) * Real.exp (-(y ^ 2 / (2 * σ₂ ^ 2))) := by
    rw [← Real.exp_add]
    congr 1
  rw [hexp]
  ring

/-- Shannon entropy of the Rayleigh marginal with scale $\sigma_2 > 0$:
$H(Y) = 1 - \frac{1}{2} \psi(1) + \log(\sigma_2 / \sqrt{2})$. -/
theorem rayleigh_shannonEntropy {σ₂ : ℝ} (hσ₂ : 0 < σ₂) :
    InformationTheory.kerridgeInaccuracy
        (TauCeti.Probability.weibullPDFReal 2 (Real.sqrt 2 * σ₂))
        (TauCeti.Probability.weibullPDFReal 2 (Real.sqrt 2 * σ₂)) =
      1 - (1 / 2 : ℝ) * Real.digamma 1 + Real.log (σ₂ / Real.sqrt 2) := by
  set c : ℝ := Real.log (σ₂ / Real.sqrt 2)
  rw [InformationTheory.kerridgeInaccuracy_def]
  have hcov :
      ∫ y in Set.Ioi (0 : ℝ),
          TauCeti.Probability.weibullPDFReal 2 (Real.sqrt 2 * σ₂) y *
            Real.log (TauCeti.Probability.weibullPDFReal 2 (Real.sqrt 2 * σ₂) y) =
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * ((1 / 2 : ℝ) * Real.log t - t - c) := by
    have hstep := MeasureTheory.integral_image_eq_integral_deriv_smul_of_monotoneOn
      (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi
      (fun y _ ↦ (rayleigh_quad_hasDerivAt hσ₂ y).hasDerivWithinAt)
      (rayleigh_quad_monotoneOn hσ₂)
      (fun t : ℝ ↦ Real.exp (-t) * ((1 / 2 : ℝ) * Real.log t - t - c))
    rw [rayleigh_quad_image hσ₂] at hstep
    rw [hstep]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    have hy0 : 0 < y := Set.mem_Ioi.mp hy
    rw [rayleigh_log_pdf_eq hσ₂ hy0, rayleigh_pdf_eq hσ₂ hy0]
    simp only [smul_eq_mul, c]
    ring
  have hval := (integral_Ioi_exp_log_linear (r := 1) (c := c) zero_lt_one).2
  simp only [one_mul, Real.log_one, sub_zero, inv_one] at hval
  rw [hcov, hval]
  ring

private lemma rayleigh_phiFunctional {σ₂ : ℝ} (hσ₂ : 0 < σ₂) :
    phiFunctional (TauCeti.Probability.weibullPDFReal 2 (Real.sqrt 2 * σ₂))
        (ProbabilityTheory.cdf (TauCeti.Probability.weibullMeasure 2 (Real.sqrt 2 * σ₂))) =
      (1 / 4 : ℝ) * Real.digamma 1 + (1 / 2 : ℝ) * Real.log (Real.sqrt 2) - 3 / 4 -
        (1 / 2 : ℝ) * Real.log (σ₂ / Real.sqrt 2) := by
  set c : ℝ := Real.log (σ₂ / Real.sqrt 2)
  rw [phiFunctional_def]
  have hcov :
      ∫ y in Set.Ioi (0 : ℝ),
          TauCeti.Probability.weibullPDFReal 2 (Real.sqrt 2 * σ₂) y *
            ProbabilityTheory.cdf (TauCeti.Probability.weibullMeasure 2 (Real.sqrt 2 * σ₂)) y *
            Real.log (TauCeti.Probability.weibullPDFReal 2 (Real.sqrt 2 * σ₂) y) =
        ∫ t in Set.Ioi (0 : ℝ),
          (Real.exp (-t) * (1 - Real.exp (-t))) * ((1 / 2 : ℝ) * Real.log t - t - c) := by
    have hstep := MeasureTheory.integral_image_eq_integral_deriv_smul_of_monotoneOn
      (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi
      (fun y _ ↦ (rayleigh_quad_hasDerivAt hσ₂ y).hasDerivWithinAt)
      (rayleigh_quad_monotoneOn hσ₂)
      (fun t : ℝ ↦ (Real.exp (-t) * (1 - Real.exp (-t))) * ((1 / 2 : ℝ) * Real.log t - t - c))
    rw [rayleigh_quad_image hσ₂] at hstep
    rw [hstep]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    have hy0 : 0 < y := Set.mem_Ioi.mp hy
    rw [rayleigh_log_pdf_eq hσ₂ hy0, rayleigh_pdf_eq hσ₂ hy0, rayleigh_cdf_eq hσ₂ hy0]
    simp only [smul_eq_mul, c]
    ring
  have h1 := integral_Ioi_exp_log_linear (r := 1) (c := c) zero_lt_one
  have h2 := integral_Ioi_exp_log_linear (r := 2) (c := c) zero_lt_two
  have hsplit : (fun t : ℝ ↦
      (Real.exp (-t) * (1 - Real.exp (-t))) * ((1 / 2 : ℝ) * Real.log t - t - c)) =
      fun t ↦ (1 * Real.exp (-(1 * t))) * ((1 / 2 : ℝ) * Real.log t - t - c) -
        (1 / 2 : ℝ) * ((2 * Real.exp (-(2 * t))) * ((1 / 2 : ℝ) * Real.log t - t - c)) := by
    ext t
    have hexp2 : Real.exp (-(2 * t)) = Real.exp (-t) * Real.exp (-t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [one_mul, one_mul, hexp2]
    ring
  rw [hcov, hsplit, integral_sub h1.1 (h2.1.const_mul (1 / 2)), integral_const_mul, h1.2, h2.2,
    Real.log_one, Real.log_sqrt zero_le_two]
  ring

/-- Order-statistic concomitant inaccuracy for the Morgenstern type bivariate Rayleigh
distribution. -/
theorem rayleigh_orderStat_inaccuracy {σ₂ : ℝ} (hσ₂ : 0 < σ₂) (α : ℝ) {r n : ℕ} (hrn : r ≤ n) :
    InformationTheory.kerridgeInaccuracy
        (concomitantOrderStatPDF (TauCeti.Probability.weibullPDFReal 2 (Real.sqrt 2 * σ₂))
          (ProbabilityTheory.cdf (TauCeti.Probability.weibullMeasure 2 (Real.sqrt 2 * σ₂))) α r n)
        (TauCeti.Probability.weibullPDFReal 2 (Real.sqrt 2 * σ₂)) =
      (α * ((n : ℝ) - 2 * (r : ℝ) + 1) / ((n : ℝ) + 1)) * (Real.log (Real.sqrt 2) - 1 / 2) +
        1 - (1 / 2 : ℝ) * Real.digamma 1 + Real.log (σ₂ / Real.sqrt 2) := by
  have hFm : AEMeasurable
      (ProbabilityTheory.cdf (TauCeti.Probability.weibullMeasure 2 (Real.sqrt 2 * σ₂)))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (ProbabilityTheory.monotone_cdf _).measurable.aemeasurable
  have hFY : ∀ y ∈ Set.Ioi (0 : ℝ),
      ProbabilityTheory.cdf (TauCeti.Probability.weibullMeasure 2 (Real.sqrt 2 * σ₂)) y ∈
        Set.Icc (0 : ℝ) 1 :=
    fun y _ ↦ ⟨ProbabilityTheory.cdf_nonneg _ y, ProbabilityTheory.cdf_le_one _ y⟩
  rw [kerridgeInaccuracy_concomitantOrderStatPDF_integral α hrn hFm hFY
      (rayleigh_integrable_pdf_mul_log hσ₂),
    rayleigh_shannonEntropy hσ₂, rayleigh_phiFunctional hσ₂]
  ring

/-- Extreme difference $W_\alpha(n) = I(f_{Y_{[n:n]}}, f_Y) - I(f_{Y_{[1:n]}}, f_Y)$ for the
Morgenstern type bivariate Rayleigh distribution. -/
theorem rayleigh_orderStat_diff {σ₂ : ℝ} (hσ₂ : 0 < σ₂) (α : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    InformationTheory.kerridgeInaccuracy
          (concomitantOrderStatPDF (TauCeti.Probability.weibullPDFReal 2 (Real.sqrt 2 * σ₂))
            (ProbabilityTheory.cdf (TauCeti.Probability.weibullMeasure 2 (Real.sqrt 2 * σ₂)))
            α n n)
          (TauCeti.Probability.weibullPDFReal 2 (Real.sqrt 2 * σ₂)) -
        InformationTheory.kerridgeInaccuracy
          (concomitantOrderStatPDF (TauCeti.Probability.weibullPDFReal 2 (Real.sqrt 2 * σ₂))
            (ProbabilityTheory.cdf (TauCeti.Probability.weibullMeasure 2 (Real.sqrt 2 * σ₂)))
            α 1 n)
          (TauCeti.Probability.weibullPDFReal 2 (Real.sqrt 2 * σ₂)) =
      2 * α * (1 / 2 - Real.log (Real.sqrt 2)) * (((n : ℝ) - 1) / ((n : ℝ) + 1)) := by
  rw [rayleigh_orderStat_inaccuracy hσ₂ α le_rfl, rayleigh_orderStat_inaccuracy hσ₂ α hn]
  push_cast
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn1]
  ring

private lemma rayleigh_const_pos : 0 < 2 * (1 / 2 - Real.log (Real.sqrt 2)) := by
  rw [Real.log_sqrt zero_le_two]
  linarith [Real.log_two_lt_d9]

/-- Positivity of $W_\alpha(n)$ for the Rayleigh marginal when $\alpha > 0$ and $n > 1$. -/
theorem rayleigh_orderStat_diff_pos {σ₂ : ℝ} (hσ₂ : 0 < σ₂) {α : ℝ} (hα : 0 < α)
    {n : ℕ} (hn : 1 < n) :
    0 < InformationTheory.kerridgeInaccuracy
          (concomitantOrderStatPDF (TauCeti.Probability.weibullPDFReal 2 (Real.sqrt 2 * σ₂))
            (ProbabilityTheory.cdf (TauCeti.Probability.weibullMeasure 2 (Real.sqrt 2 * σ₂)))
            α n n)
          (TauCeti.Probability.weibullPDFReal 2 (Real.sqrt 2 * σ₂)) -
        InformationTheory.kerridgeInaccuracy
          (concomitantOrderStatPDF (TauCeti.Probability.weibullPDFReal 2 (Real.sqrt 2 * σ₂))
            (ProbabilityTheory.cdf (TauCeti.Probability.weibullMeasure 2 (Real.sqrt 2 * σ₂)))
            α 1 n)
          (TauCeti.Probability.weibullPDFReal 2 (Real.sqrt 2 * σ₂)) := by
  rw [rayleigh_orderStat_diff hσ₂ α (by omega)]
  have h := mul_const_ratio_pos rayleigh_const_pos hα hn
  linarith

/-- Negativity of $W_\alpha(n)$ for the Rayleigh marginal when $\alpha < 0$ and $n > 1$. -/
theorem rayleigh_orderStat_diff_neg {σ₂ : ℝ} (hσ₂ : 0 < σ₂) {α : ℝ} (hα : α < 0)
    {n : ℕ} (hn : 1 < n) :
    InformationTheory.kerridgeInaccuracy
          (concomitantOrderStatPDF (TauCeti.Probability.weibullPDFReal 2 (Real.sqrt 2 * σ₂))
            (ProbabilityTheory.cdf (TauCeti.Probability.weibullMeasure 2 (Real.sqrt 2 * σ₂)))
            α n n)
          (TauCeti.Probability.weibullPDFReal 2 (Real.sqrt 2 * σ₂)) -
        InformationTheory.kerridgeInaccuracy
          (concomitantOrderStatPDF (TauCeti.Probability.weibullPDFReal 2 (Real.sqrt 2 * σ₂))
            (ProbabilityTheory.cdf (TauCeti.Probability.weibullMeasure 2 (Real.sqrt 2 * σ₂)))
            α 1 n)
          (TauCeti.Probability.weibullPDFReal 2 (Real.sqrt 2 * σ₂)) < 0 := by
  rw [rayleigh_orderStat_diff hσ₂ α (by omega)]
  have h := mul_const_ratio_neg rayleigh_const_pos hα hn
  linarith

/-- Vanishing of $W_\alpha(n)$ for the Rayleigh marginal when $n = 1$ or $\alpha = 0$. -/
theorem rayleigh_orderStat_diff_zero {σ₂ : ℝ} (hσ₂ : 0 < σ₂) {α : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (h : n = 1 ∨ α = 0) :
    InformationTheory.kerridgeInaccuracy
          (concomitantOrderStatPDF (TauCeti.Probability.weibullPDFReal 2 (Real.sqrt 2 * σ₂))
            (ProbabilityTheory.cdf (TauCeti.Probability.weibullMeasure 2 (Real.sqrt 2 * σ₂)))
            α n n)
          (TauCeti.Probability.weibullPDFReal 2 (Real.sqrt 2 * σ₂)) -
        InformationTheory.kerridgeInaccuracy
          (concomitantOrderStatPDF (TauCeti.Probability.weibullPDFReal 2 (Real.sqrt 2 * σ₂))
            (ProbabilityTheory.cdf (TauCeti.Probability.weibullMeasure 2 (Real.sqrt 2 * σ₂)))
            α 1 n)
          (TauCeti.Probability.weibullPDFReal 2 (Real.sqrt 2 * σ₂)) = 0 := by
  rw [rayleigh_orderStat_diff hσ₂ α hn]
  have h0 := mul_const_ratio_zero (c := 2 * (1 / 2 - Real.log (Real.sqrt 2))) h
  linarith

end Papers.arxiv_2009_01800
