module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Daneshi, A. Nezakati, S. Tahmasebi, M.
   Longobardi, "Inaccuracy measures for concomitants of GOS in Morgenstern family",
   arXiv:2009.01800 (v1), https://arxiv.org/abs/2009.01800. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2009_01800.CumulativePastInaccuracy
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Distributions.Weibull.Basic
import PaperLib.Analysis.SpecialFunctions.SineIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Cumulative Past Inaccuracy Examples in the Morgenstern Family

This module formalizes the three worked examples of Section 2.1 of S. Daneshi, A. Nezakati,
S. Tahmasebi, and M. Longobardi, *Inaccuracy measures for concomitants of generalized order
statistics in Morgenstern family* (`arXiv:2009.01800v1`):

1. **Morgenstern type bivariate uniform distribution (MTBUD)** (Example 7, Eq. (24)):
   exact cumulative entropy of `TauCeti.Probability.uniformMeasure 0 θ₂` and its squared CDF,
   the closed-form CPI $I(F_{Y_{[r:n]}}, F_Y)$, the extreme-order-statistic difference
   $D_{\alpha, \theta_2}(n)$, and its sign trichotomy.
2. **Gumbel bivariate exponential distribution (GBED)** (Example 8, Eq. (25)):
   exact cumulative entropy of `ProbabilityTheory.expMeasure θ₂⁻¹` and its squared CDF via
   `Real.integral_log_one_sub_div_zero_one`, the closed-form CPI $I(F_{Y_{[r:n]}}, F_Y)$,
   the extreme-order-statistic difference $Q_{\alpha, \theta_2}(n)$, and its sign trichotomy.
3. **Morgenstern type bivariate inverse Weibull distribution** (Example 9, Eq. (26)):
   the inverse Weibull CDF `invWeibullCdf` (identified with the CDF of the reciprocal of
   `TauCeti.Probability.weibullMeasure β θ⁻¹`), its cumulative entropy and squared-CDF
   cumulative entropy via the Euler gamma integral, the closed-form CPI $I(F_{Y_{[r:n]}}, F_Y)$,
   the corrected extreme-order-statistic difference $D_{\alpha, \theta_2}(n)$ (which includes a
   factor of $2$ omitted in the source display, demonstrated by
   `cpi_invWeibullCdf_diff_ne_source_formula`), and its sign trichotomy.

All proofs rely solely on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2009_01800

open Filter MeasureTheory ProbabilityTheory Real Set Topology

/-! ### Positive scaling helper for cumulative entropy -/

private lemma div_image_Ioi {θ : ℝ} (hθ : 0 < θ) :
    (fun y : ℝ ↦ y / θ) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
  ext u
  simp only [Set.mem_image, Set.mem_Ioi]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact div_pos hy hθ
  · intro hu
    exact ⟨u * θ, mul_pos hu hθ, mul_div_cancel_right₀ u hθ.ne'⟩

private lemma cumulativeEntropy_comp_div {F : ℝ → ℝ} {θ : ℝ} (hθ : 0 < θ) :
    InformationTheory.cumulativeEntropyFun (fun y ↦ F (y / θ)) =
      θ * InformationTheory.cumulativeEntropyFun F := by
  rw [InformationTheory.cumulativeEntropyFun_def, InformationTheory.cumulativeEntropyFun_def]
  have hderiv : ∀ y ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ ↦ t / θ) (1 / θ) (Set.Ioi 0) y :=
    fun y _ ↦ ((hasDerivAt_id y).div_const θ).hasDerivWithinAt
  have hmono : MonotoneOn (fun t : ℝ ↦ t / θ) (Set.Ioi 0) :=
    fun _ _ _ _ hab ↦ div_le_div_of_nonneg_right hab hθ.le
  have hcov := MeasureTheory.integral_image_eq_integral_deriv_smul_of_monotoneOn
    measurableSet_Ioi hderiv hmono (fun u ↦ F u * Real.log (F u))
  rw [div_image_Ioi hθ] at hcov
  simp only [smul_eq_mul, integral_const_mul] at hcov
  rw [hcov]
  field_simp [hθ.ne']

private lemma integrableOn_Ioi_comp_div {g : ℝ → ℝ} {θ : ℝ} (hθ : 0 < θ)
    (hg : IntegrableOn g (Set.Ioi 0)) :
    IntegrableOn (fun y ↦ g (y / θ)) (Set.Ioi 0) := by
  have hderiv : ∀ y ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ ↦ t / θ) (1 / θ) (Set.Ioi 0) y :=
    fun y _ ↦ ((hasDerivAt_id y).div_const θ).hasDerivWithinAt
  have hmono : MonotoneOn (fun t : ℝ ↦ t / θ) (Set.Ioi 0) :=
    fun _ _ _ _ hab ↦ div_le_div_of_nonneg_right hab hθ.le
  have hiff := MeasureTheory.integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    measurableSet_Ioi hderiv hmono g
  rw [div_image_Ioi hθ] at hiff
  have hscaled : IntegrableOn (fun y ↦ (1 / θ) * g (y / θ)) (Set.Ioi 0) := by
    simpa only [smul_eq_mul] using hiff.mp hg
  have hres : IntegrableOn (fun y ↦ θ * ((1 / θ) * g (y / θ))) (Set.Ioi 0) :=
    hscaled.const_mul θ
  refine hres.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
  dsimp only
  field_simp [hθ.ne']

/-! ### Morgenstern type bivariate uniform distribution (MTBUD) -/

/-- Joint CDF of the Morgenstern type bivariate uniform distribution (MTBUD) on
$(0, \theta_1) \times (0, \theta_2)$. -/
theorem fgmJointCdf_uniformMeasure {θ₁ θ₂ x y : ℝ} (α : ℝ)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hx : x ∈ Set.Ioo 0 θ₁) (hy : y ∈ Set.Ioo 0 θ₂) :
    fgmJointCdf (ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure 0 θ₁))
        (ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure 0 θ₂)) α x y =
      (x * y) / (θ₁ * θ₂) * (1 + α * (1 - x / θ₁) * (1 - y / θ₂)) := by
  rw [fgmJointCdf_apply, TauCeti.Probability.cdf_uniformMeasure hθ₁,
    TauCeti.Probability.cdf_uniformMeasure hθ₂]
  split_ifs <;> try linarith [hx.1, hx.2, hy.1, hy.2]
  simp only [sub_zero]
  ring

/-- Identification of the CDF of `TauCeti.Probability.uniformMeasure 0 θ` with a rescaled
`ProbabilityTheory.clampUnit`. -/
theorem cdf_uniformMeasure_eq_clampUnit {θ : ℝ} (hθ : 0 < θ) (y : ℝ) :
    ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure 0 θ) y =
      ProbabilityTheory.clampUnit (y / θ) := by
  rw [TauCeti.Probability.cdf_uniformMeasure hθ, ProbabilityTheory.clampUnit_apply]
  split_ifs with h1 h2
  · have hdiv : y / θ ≤ 0 := div_nonpos_of_nonpos_of_nonneg h1 hθ.le
    rw [max_eq_left hdiv, min_eq_right zero_le_one]
  · have hdiv : 1 ≤ y / θ := (one_le_div hθ).mpr h2
    rw [max_eq_right (zero_le_one.trans hdiv), min_eq_left hdiv]
  · push Not at h1 h2
    have hdiv0 : 0 ≤ y / θ := div_nonneg h1.le hθ.le
    have hdiv1 : y / θ ≤ 1 := (div_le_one hθ).mpr h2.le
    rw [max_eq_right hdiv0, min_eq_right hdiv1, sub_zero, sub_zero]

/-- Integrability of $F_Y \log F_Y$ on $(0, \infty)$ for $Y \sim \mathrm{Uniform}(0, \theta)$. -/
theorem integrableOn_Ioi_cdf_uniformMeasure_mul_log {θ : ℝ} (hθ : 0 < θ) :
    IntegrableOn
      (fun y ↦ ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure 0 θ) y *
        Real.log (ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure 0 θ) y))
      (Set.Ioi 0) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 θ) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hθ
  refine InformationTheory.integrableOn_Ioi_cdf_mul_log ?_ ?_
  · rw [TauCeti.Probability.uniformMeasure_Iio hθ hθ.le]
    simp
  · exact TauCeti.Probability.integrable_uniformMeasure continuous_id.integrableOn_Ioc

/-- Cumulative entropy $\mathcal{CE}(Y) = \theta / 4$ for $Y \sim \mathrm{Uniform}(0, \theta)$. -/
theorem cumulativeEntropy_uniformMeasure {θ : ℝ} (hθ : 0 < θ) :
    InformationTheory.cumulativeEntropyFun
        (ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure 0 θ)) =
      θ / 4 := by
  have hfun :
      (ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure 0 θ) : ℝ → ℝ) =
        fun y ↦ ProbabilityTheory.clampUnit (y / θ) :=
    funext (cdf_uniformMeasure_eq_clampUnit hθ)
  rw [hfun, cumulativeEntropy_comp_div hθ, InformationTheory.cumulativeEntropyFun_clampUnit]
  ring

/-- Cumulative entropy $\mathcal{CE}(Y_{(2:2)}) = 2 \theta / 9$ for
$Y \sim \mathrm{Uniform}(0, \theta)$. -/
theorem cumulativeEntropy_uniformMeasure_sq {θ : ℝ} (hθ : 0 < θ) :
    InformationTheory.cumulativeEntropyFun
        (fun y ↦ ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure 0 θ) y ^ 2) =
      2 * θ / 9 := by
  have hfun :
      (fun y ↦ ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure 0 θ) y ^ 2) =
        fun y ↦ (fun u ↦ ProbabilityTheory.clampUnit u ^ 2) (y / θ) :=
    funext fun y ↦ by rw [cdf_uniformMeasure_eq_clampUnit hθ]
  rw [hfun, cumulativeEntropy_comp_div (F := fun u ↦ ProbabilityTheory.clampUnit u ^ 2) hθ,
    InformationTheory.cumulativeEntropyFun_clampUnit_sq]
  ring

/-- Intermediate form of the cumulative past inaccuracy $I(F_{Y_{[r:n]}}, F_Y)$ for the
Morgenstern type bivariate uniform distribution (MTBUD). -/
theorem cpi_concomitantOrderStatCdf_uniformMeasure_expanded (α : ℝ) {θ₂ : ℝ} {r n : ℕ}
    (hθ : 0 < θ₂) (hrn : r ≤ n) :
    InformationTheory.cumulativePastInaccuracy
        (concomitantOrderStatCdf
          (ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure 0 θ₂)) α r n)
        (ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure 0 θ₂)) =
      (1 + α * (((n : ℝ) - 2 * (r : ℝ) + 1) / ((n : ℝ) + 1))) * (θ₂ / 4) -
        α * (((n : ℝ) - 2 * (r : ℝ) + 1) / ((n : ℝ) + 1)) * (θ₂ / 9) := by
  have h := cpi_concomitantOrderStatCdf α hrn
    (ProbabilityTheory.monotone_cdf
      (TauCeti.Probability.uniformMeasure 0 θ₂)).measurable.aemeasurable
    (fun y _ ↦ ⟨ProbabilityTheory.cdf_nonneg _ y, ProbabilityTheory.cdf_le_one _ y⟩)
    (integrableOn_Ioi_cdf_uniformMeasure_mul_log hθ)
  rw [h, cumulativeEntropy_uniformMeasure hθ, cumulativeEntropy_uniformMeasure_sq hθ]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn1]

/-- Closed-form cumulative past inaccuracy $I(F_{Y_{[r:n]}}, F_Y)$ for the Morgenstern type
bivariate uniform distribution (MTBUD). -/
theorem cpi_concomitantOrderStatCdf_uniformMeasure (α : ℝ) {θ₂ : ℝ} {r n : ℕ}
    (hθ : 0 < θ₂) (hrn : r ≤ n) :
    InformationTheory.cumulativePastInaccuracy
        (concomitantOrderStatCdf
          (ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure 0 θ₂)) α r n)
        (ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure 0 θ₂)) =
      θ₂ / 4 + α * (((n : ℝ) - 2 * (r : ℝ) + 1) / ((n : ℝ) + 1)) * (5 * θ₂ / 36) := by
  rw [cpi_concomitantOrderStatCdf_uniformMeasure_expanded α hθ hrn]
  ring

/-- Difference $D_{\alpha, \theta_2}(n) = I(F_{Y_{[n:n]}}, F_Y) - I(F_{Y_{[1:n]}}, F_Y)$ for
the Morgenstern type bivariate uniform distribution (MTBUD). -/
theorem cpi_uniformMeasure_diff (α : ℝ) {θ₂ : ℝ} {n : ℕ} (hθ : 0 < θ₂) (hn : 1 ≤ n) :
    InformationTheory.cumulativePastInaccuracy
          (concomitantOrderStatCdf
            (ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure 0 θ₂)) α n n)
          (ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure 0 θ₂)) -
        InformationTheory.cumulativePastInaccuracy
          (concomitantOrderStatCdf
            (ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure 0 θ₂)) α 1 n)
          (ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure 0 θ₂)) =
      5 * α * θ₂ * (-(n : ℝ) + 1) / (18 * ((n : ℝ) + 1)) := by
  rw [cpi_concomitantOrderStatCdf_uniformMeasure α hθ le_rfl,
    cpi_concomitantOrderStatCdf_uniformMeasure α hθ hn]
  push_cast
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn1]
  ring

/-- Positivity of $D_{\alpha, \theta_2}(n)$ for MTBUD when $\alpha < 0$ and $n > 1$. -/
theorem cpi_uniformMeasure_diff_pos {α θ₂ : ℝ} {n : ℕ}
    (hα : α < 0) (hθ : 0 < θ₂) (hn : 1 < n) :
    0 < InformationTheory.cumulativePastInaccuracy
          (concomitantOrderStatCdf
            (ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure 0 θ₂)) α n n)
          (ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure 0 θ₂)) -
        InformationTheory.cumulativePastInaccuracy
          (concomitantOrderStatCdf
            (ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure 0 θ₂)) α 1 n)
          (ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure 0 θ₂)) := by
  rw [cpi_uniformMeasure_diff α hθ (by omega)]
  have hn' : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnum : 0 < 5 * α * θ₂ * (-(n : ℝ) + 1) := by
    have h1 : 5 * α * θ₂ < 0 := by nlinarith
    nlinarith
  exact div_pos hnum (by positivity)

/-- Negativity of $D_{\alpha, \theta_2}(n)$ for MTBUD when $\alpha > 0$ and $n > 1$. -/
theorem cpi_uniformMeasure_diff_neg {α θ₂ : ℝ} {n : ℕ}
    (hα : 0 < α) (hθ : 0 < θ₂) (hn : 1 < n) :
    InformationTheory.cumulativePastInaccuracy
          (concomitantOrderStatCdf
            (ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure 0 θ₂)) α n n)
          (ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure 0 θ₂)) -
        InformationTheory.cumulativePastInaccuracy
          (concomitantOrderStatCdf
            (ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure 0 θ₂)) α 1 n)
          (ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure 0 θ₂)) < 0 := by
  rw [cpi_uniformMeasure_diff α hθ (by omega)]
  have hn' : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnum : 5 * α * θ₂ * (-(n : ℝ) + 1) < 0 := by
    have h1 : 0 < 5 * α * θ₂ := by positivity
    nlinarith
  exact div_neg_of_neg_of_pos hnum (by positivity)

/-- Vanishing of $D_{\alpha, \theta_2}(n)$ for MTBUD when $n = 1$ or $\alpha = 0$. -/
theorem cpi_uniformMeasure_diff_eq_zero {α θ₂ : ℝ} {n : ℕ}
    (hθ : 0 < θ₂) (hn : 1 ≤ n) (h : n = 1 ∨ α = 0) :
    InformationTheory.cumulativePastInaccuracy
          (concomitantOrderStatCdf
            (ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure 0 θ₂)) α n n)
          (ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure 0 θ₂)) -
        InformationTheory.cumulativePastInaccuracy
          (concomitantOrderStatCdf
            (ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure 0 θ₂)) α 1 n)
          (ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure 0 θ₂)) = 0 := by
  rw [cpi_uniformMeasure_diff α hθ hn]
  rcases h with rfl | rfl <;> simp

/-! ### Gumbel bivariate exponential distribution (GBED) -/

private lemma intervalIntegral_log_zero_one :
    ∫ u in (0 : ℝ)..1, Real.log u = -1 := by
  rw [integral_log]
  simp

private lemma intervalIntegral_log_one_sub_zero_one :
    ∫ s in (0 : ℝ)..1, Real.log (1 - s) = -1 := by
  have h := intervalIntegral.integral_comp_sub_left (fun u ↦ Real.log u) (1 : ℝ) (a := 0) (b := 1)
  simp only [sub_zero, sub_self] at h
  rw [h, intervalIntegral_log_zero_one]

private lemma intervalIntegrable_log_zero_one :
    IntervalIntegrable Real.log volume (0 : ℝ) 1 :=
  intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)

private lemma intervalIntegrable_log_one_sub_zero_one :
    IntervalIntegrable (fun s : ℝ ↦ Real.log (1 - s)) volume (0 : ℝ) 1 := by
  have h := (intervalIntegrable_log_zero_one.comp_sub_left (1 : ℝ)).symm
  simpa only [sub_zero, sub_self] using h

private lemma intervalIntegral_id_mul_log_zero_one :
    ∫ u in (0 : ℝ)..1, u * Real.log u = -(1 / 4 : ℝ) := by
  let G : ℝ → ℝ := fun u ↦ (u ^ 2 / 2) * Real.log u - u ^ 2 / 4
  have hG_cont : Continuous G := by
    have hfun : G = fun u ↦ (u / 2) * (u * Real.log u) - u ^ 2 / 4 := by
      ext u
      ring
    rw [hfun]
    exact ((continuous_id.div_const 2).mul Real.continuous_mul_log).sub
      ((continuous_pow 2).div_const 4)
  have hG_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt G (u * Real.log u) u := by
    intro u hu
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) u u := by
      convert ((hasDerivAt_pow 2 u).div_const (2 : ℝ)) using 1
      ring
    have h2 : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu.1.ne'
    have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 4) (u / 2) u := by
      convert ((hasDerivAt_pow 2 u).div_const (4 : ℝ)) using 1
      ring
    convert (h1.mul h2).sub h3 using 1
    field_simp [hu.1.ne']
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hG_cont.continuousOn
    hG_deriv (Real.continuous_mul_log.intervalIntegrable 0 1)]
  simp only [G]
  norm_num

private lemma intervalIntegral_id_mul_log_one_sub_zero_one :
    ∫ s in (0 : ℝ)..1, s * Real.log (1 - s) = -(3 / 4 : ℝ) := by
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun u : ℝ ↦ (1 - u) * Real.log u) (1 : ℝ) (a := 0) (b := 1)
  have hfun : (fun s : ℝ ↦ s * Real.log (1 - s)) =
      fun s ↦ (1 - (1 - s)) * Real.log (1 - s) := by
    ext s
    ring
  rw [hfun, hcomp]
  norm_num
  have hsub : (fun u : ℝ ↦ (1 - u) * Real.log u) = fun u ↦ Real.log u - u * Real.log u := by
    ext u
    ring
  rw [hsub, intervalIntegral.integral_sub intervalIntegrable_log_zero_one
    (Real.continuous_mul_log.intervalIntegrable 0 1),
    intervalIntegral_log_zero_one, intervalIntegral_id_mul_log_zero_one]
  norm_num

private lemma intervalIntegrable_id_mul_log_one_sub_zero_one :
    IntervalIntegrable (fun s : ℝ ↦ s * Real.log (1 - s)) volume (0 : ℝ) 1 := by
  have h1 : IntervalIntegrable (fun u : ℝ ↦ Real.log u - u * Real.log u) volume (0 : ℝ) 1 :=
    intervalIntegrable_log_zero_one.sub (Real.continuous_mul_log.intervalIntegrable 0 1)
  have h2 := (h1.comp_sub_left (1 : ℝ)).symm
  simp only [sub_zero, sub_self] at h2
  have hfun : (fun s : ℝ ↦ Real.log (1 - s) - (1 - s) * Real.log (1 - s)) =
      fun s ↦ s * Real.log (1 - s) := by
    ext s
    ring
  rwa [hfun] at h2

private lemma setIntegral_Ioi_exp_neg_comp (g : ℝ → ℝ) :
    ∫ y in Set.Ioi (0 : ℝ), Real.exp (-y) * g (Real.exp (-y)) =
      ∫ s in Set.Ioo (0 : ℝ) 1, g s := by
  have himg : (fun y : ℝ ↦ Real.exp (-y)) '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
    ext s
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨Real.exp_pos (-y), Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hy)⟩
    · rintro ⟨hs0, hs1⟩
      refine ⟨-Real.log s, neg_pos.mpr (Real.log_neg hs0 hs1), ?_⟩
      rw [neg_neg, Real.exp_log hs0]
  have hderiv : ∀ y ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-y)) (Set.Ioi 0) y := by
    intro y _
    have h := (hasDerivAt_neg y).exp.hasDerivWithinAt (s := Set.Ioi 0)
    convert h using 1
    ring
  have hanti : AntitoneOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Ioi 0) :=
    fun _ _ _ _ hab ↦ Real.exp_le_exp.mpr (neg_le_neg hab)
  have hcov := MeasureTheory.integral_image_eq_integral_deriv_smul_of_antitoneOn
    measurableSet_Ioi hderiv hanti g
  rw [himg] at hcov
  simpa only [neg_neg, smul_eq_mul] using hcov.symm

/-- Joint CDF of the Gumbel bivariate exponential distribution (GBED) on $[0, \infty)^2$. -/
theorem fgmJointCdf_expMeasure {θ₁ θ₂ x y : ℝ} (α : ℝ)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    fgmJointCdf (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₁⁻¹))
        (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) α x y =
      (1 - Real.exp (-x / θ₁)) * (1 - Real.exp (-y / θ₂)) *
        (1 + α * Real.exp (-x / θ₁ - y / θ₂)) := by
  rw [fgmJointCdf_apply, ProbabilityTheory.cdf_expMeasure_eq (inv_pos.mpr hθ₁),
    ProbabilityTheory.cdf_expMeasure_eq (inv_pos.mpr hθ₂),
    ite_eq_left_iff.mpr (fun h ↦ absurd hx h), ite_eq_left_iff.mpr (fun h ↦ absurd hy h)]
  have hx' : -(θ₁⁻¹ * x) = -x / θ₁ := by ring
  have hy' : -(θ₂⁻¹ * y) = -y / θ₂ := by ring
  have hexp : Real.exp (-x / θ₁ - y / θ₂) = Real.exp (-x / θ₁) * Real.exp (-y / θ₂) := by
    rw [sub_eq_add_neg, Real.exp_add]
    simp [neg_div]
  rw [hx', hy', hexp]
  ring

/-- Integrability of $F_Y \log F_Y$ on $(0, \infty)$ for $Y \sim \mathrm{Exp}(\theta^{-1})$. -/
theorem integrableOn_Ioi_cdf_expMeasure_mul_log {θ : ℝ} (hθ : 0 < θ) :
    IntegrableOn
      (fun y ↦ ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ⁻¹) y *
        Real.log (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ⁻¹) y))
      (Set.Ioi 0) := by
  have hr : 0 < θ⁻¹ := inv_pos.mpr hθ
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure θ⁻¹) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  refine InformationTheory.integrableOn_Ioi_cdf_mul_log ?_ ?_
  · have hpos := TauCeti.Probability.ae_pos_expMeasure θ⁻¹
    have hIic : ProbabilityTheory.expMeasure θ⁻¹ (Set.Iic 0) = 0 := by
      have h' : ProbabilityTheory.expMeasure θ⁻¹ {a : ℝ | a ≤ 0} = 0 := by
        simpa only [ae_iff, not_lt] using hpos
      exact h'
    exact measure_mono_null Set.Iio_subset_Iic_self hIic
  · have h1 : Integrable (fun x : ℝ ↦ x) (ProbabilityTheory.expMeasure θ⁻¹) := by
      simpa only [pow_one] using TauCeti.Probability.integrable_pow_expMeasure hr 1
    exact h1

private lemma cumulativeEntropy_expMeasure_one :
    InformationTheory.cumulativeEntropyFun
        (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1)) =
      Real.pi ^ 2 / 6 - 1 := by
  rw [InformationTheory.cumulativeEntropyFun_def]
  have heq : Set.EqOn
      (fun y ↦ ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1) y *
        Real.log (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1) y))
      (fun y ↦ Real.exp (-y) *
        ((1 - Real.exp (-y)) * Real.log (1 - Real.exp (-y)) / Real.exp (-y)))
      (Set.Ioi (0 : ℝ)) := by
    intro y hy
    dsimp only
    rw [ProbabilityTheory.cdf_expMeasure_eq zero_lt_one,
      ite_eq_left_iff.mpr (fun h ↦ absurd hy.le h), one_mul]
    have hexp : Real.exp (-y) ≠ 0 := (Real.exp_pos (-y)).ne'
    field_simp [hexp]
  rw [setIntegral_congr_fun measurableSet_Ioi heq,
    setIntegral_Ioi_exp_neg_comp (fun s ↦ (1 - s) * Real.log (1 - s) / s)]
  have hsplit : Set.EqOn
      (fun s : ℝ ↦ (1 - s) * Real.log (1 - s) / s)
      (fun s : ℝ ↦ Real.log (1 - s) / s - Real.log (1 - s))
      (Set.Ioo (0 : ℝ) 1) := by
    intro s hs
    dsimp only
    field_simp [hs.1.ne']
  rw [setIntegral_congr_fun measurableSet_Ioo hsplit,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_sub Real.intervalIntegrable_log_one_sub_div_zero_one
      intervalIntegrable_log_one_sub_zero_one,
    Real.integral_log_one_sub_div_zero_one, intervalIntegral_log_one_sub_zero_one]
  ring

private lemma cumulativeEntropy_expMeasure_one_sq :
    InformationTheory.cumulativeEntropyFun
        (fun y ↦ ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1) y ^ 2) =
      2 * (Real.pi ^ 2 / 6 - 5 / 4) := by
  rw [InformationTheory.cumulativeEntropyFun_sq_eq (fun y _ ↦ ProbabilityTheory.cdf_nonneg _ y)]
  have heq : Set.EqOn
      (fun y ↦ ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1) y ^ 2 *
        Real.log (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1) y))
      (fun y ↦ Real.exp (-y) *
        ((1 - Real.exp (-y)) ^ 2 * Real.log (1 - Real.exp (-y)) / Real.exp (-y)))
      (Set.Ioi (0 : ℝ)) := by
    intro y hy
    dsimp only
    rw [ProbabilityTheory.cdf_expMeasure_eq zero_lt_one,
      ite_eq_left_iff.mpr (fun h ↦ absurd hy.le h), one_mul]
    have hexp : Real.exp (-y) ≠ 0 := (Real.exp_pos (-y)).ne'
    field_simp [hexp]
  rw [setIntegral_congr_fun measurableSet_Ioi heq,
    setIntegral_Ioi_exp_neg_comp (fun s ↦ (1 - s) ^ 2 * Real.log (1 - s) / s)]
  have hsplit : Set.EqOn
      (fun s : ℝ ↦ (1 - s) ^ 2 * Real.log (1 - s) / s)
      (fun s : ℝ ↦ (Real.log (1 - s) / s - 2 * Real.log (1 - s)) + s * Real.log (1 - s))
      (Set.Ioo (0 : ℝ) 1) := by
    intro s hs
    dsimp only
    field_simp [hs.1.ne']
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hsplit,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_add
      (Real.intervalIntegrable_log_one_sub_div_zero_one.sub
        (intervalIntegrable_log_one_sub_zero_one.const_mul 2))
      intervalIntegrable_id_mul_log_one_sub_zero_one,
    intervalIntegral.integral_sub Real.intervalIntegrable_log_one_sub_div_zero_one
      (intervalIntegrable_log_one_sub_zero_one.const_mul 2),
    intervalIntegral.integral_const_mul,
    Real.integral_log_one_sub_div_zero_one, intervalIntegral_log_one_sub_zero_one,
    intervalIntegral_id_mul_log_one_sub_zero_one]
  ring

private lemma cdf_expMeasure_inv_eq_comp_div {θ : ℝ} (hθ : 0 < θ) (y : ℝ) :
    ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ⁻¹) y =
      ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1) (y / θ) := by
  rw [ProbabilityTheory.cdf_expMeasure_eq (inv_pos.mpr hθ),
    ProbabilityTheory.cdf_expMeasure_eq zero_lt_one]
  by_cases hy : 0 ≤ y
  · have hy' : 0 ≤ y / θ := div_nonneg hy hθ.le
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy h), ite_eq_left_iff.mpr (fun h ↦ absurd hy' h)]
    congr 2
    ring
  · have hy' : ¬ 0 ≤ y / θ := by
      intro hdiv
      exact hy (by nlinarith [mul_nonneg hdiv hθ.le, div_mul_cancel₀ y hθ.ne'])
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy), ite_eq_right_iff.mpr (fun h ↦ absurd h hy')]

/-- Cumulative entropy $\mathcal{CE}(Y) = (\pi^2 / 6 - 1)\theta$ for
$Y \sim \mathrm{Exp}(\theta^{-1})$. -/
theorem cumulativeEntropy_expMeasure {θ : ℝ} (hθ : 0 < θ) :
    InformationTheory.cumulativeEntropyFun
        (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ⁻¹)) =
      (Real.pi ^ 2 / 6 - 1) * θ := by
  have hfun :
      (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ⁻¹) : ℝ → ℝ) =
        fun y ↦ ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1) (y / θ) :=
    funext (cdf_expMeasure_inv_eq_comp_div hθ)
  rw [hfun, cumulativeEntropy_comp_div hθ, cumulativeEntropy_expMeasure_one]
  ring

/-- Cumulative entropy $\mathcal{CE}(Y_{(2:2)}) = 2 (\pi^2 / 6 - 5 / 4) \theta$ for
$Y \sim \mathrm{Exp}(\theta^{-1})$. -/
theorem cumulativeEntropy_expMeasure_sq {θ : ℝ} (hθ : 0 < θ) :
    InformationTheory.cumulativeEntropyFun
        (fun y ↦ ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ⁻¹) y ^ 2) =
      2 * (Real.pi ^ 2 / 6 - 5 / 4) * θ := by
  have hfun :
      (fun y ↦ ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ⁻¹) y ^ 2) =
        fun y ↦ (fun u ↦ ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1) u ^ 2) (y / θ) :=
    funext fun y ↦ by rw [cdf_expMeasure_inv_eq_comp_div hθ]
  rw [hfun,
    cumulativeEntropy_comp_div
      (F := fun u ↦ ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1) u ^ 2) hθ,
    cumulativeEntropy_expMeasure_one_sq]
  ring

/-- Intermediate form of the cumulative past inaccuracy $I(F_{Y_{[r:n]}}, F_Y)$ for the
Gumbel bivariate exponential distribution (GBED). -/
theorem cpi_concomitantOrderStatCdf_expMeasure_expanded (α : ℝ) {θ₂ : ℝ} {r n : ℕ}
    (hθ : 0 < θ₂) (hrn : r ≤ n) :
    InformationTheory.cumulativePastInaccuracy
        (concomitantOrderStatCdf
          (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) α r n)
        (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) =
      (1 + α * (((n : ℝ) - 2 * (r : ℝ) + 1) / ((n : ℝ) + 1))) *
          (Real.pi ^ 2 / 6 - 1) * θ₂ -
        α * (((n : ℝ) - 2 * (r : ℝ) + 1) / ((n : ℝ) + 1)) *
          (Real.pi ^ 2 / 6 - 5 / 4) * θ₂ := by
  have h := cpi_concomitantOrderStatCdf α hrn
    (ProbabilityTheory.monotone_cdf
      (ProbabilityTheory.expMeasure θ₂⁻¹)).measurable.aemeasurable
    (fun y _ ↦ ⟨ProbabilityTheory.cdf_nonneg _ y, ProbabilityTheory.cdf_le_one _ y⟩)
    (integrableOn_Ioi_cdf_expMeasure_mul_log hθ)
  rw [h, cumulativeEntropy_expMeasure hθ, cumulativeEntropy_expMeasure_sq hθ]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn1]

/-- Closed-form cumulative past inaccuracy $I(F_{Y_{[r:n]}}, F_Y)$ for the Gumbel bivariate
exponential distribution (GBED). -/
theorem cpi_concomitantOrderStatCdf_expMeasure (α : ℝ) {θ₂ : ℝ} {r n : ℕ}
    (hθ : 0 < θ₂) (hrn : r ≤ n) :
    InformationTheory.cumulativePastInaccuracy
        (concomitantOrderStatCdf
          (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) α r n)
        (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) =
      (Real.pi ^ 2 / 6 - 1) * θ₂ +
        (α * θ₂ / 4) * (((n : ℝ) - 2 * (r : ℝ) + 1) / ((n : ℝ) + 1)) := by
  rw [cpi_concomitantOrderStatCdf_expMeasure_expanded α hθ hrn]
  ring

/-- Difference $Q_{\alpha, \theta_2}(n) = I(F_{Y_{[n:n]}}, F_Y) - I(F_{Y_{[1:n]}}, F_Y)$ for
the Gumbel bivariate exponential distribution (GBED). -/
theorem cpi_expMeasure_diff (α : ℝ) {θ₂ : ℝ} {n : ℕ} (hθ : 0 < θ₂) (hn : 1 ≤ n) :
    InformationTheory.cumulativePastInaccuracy
          (concomitantOrderStatCdf
            (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) α n n)
          (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) -
        InformationTheory.cumulativePastInaccuracy
          (concomitantOrderStatCdf
            (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) α 1 n)
          (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) =
      α * θ₂ * (-(n : ℝ) + 1) / (2 * ((n : ℝ) + 1)) := by
  rw [cpi_concomitantOrderStatCdf_expMeasure α hθ le_rfl,
    cpi_concomitantOrderStatCdf_expMeasure α hθ hn]
  push_cast
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn1]
  ring

/-- Positivity of $Q_{\alpha, \theta_2}(n)$ for GBED when $\alpha < 0$ and $n > 1$. -/
theorem cpi_expMeasure_diff_pos {α θ₂ : ℝ} {n : ℕ}
    (hα : α < 0) (hθ : 0 < θ₂) (hn : 1 < n) :
    0 < InformationTheory.cumulativePastInaccuracy
          (concomitantOrderStatCdf
            (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) α n n)
          (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) -
        InformationTheory.cumulativePastInaccuracy
          (concomitantOrderStatCdf
            (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) α 1 n)
          (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) := by
  rw [cpi_expMeasure_diff α hθ (by omega)]
  have hn' : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnum : 0 < α * θ₂ * (-(n : ℝ) + 1) := by
    have h1 : α * θ₂ < 0 := by nlinarith
    nlinarith
  exact div_pos hnum (by positivity)

/-- Negativity of $Q_{\alpha, \theta_2}(n)$ for GBED when $\alpha > 0$ and $n > 1$. -/
theorem cpi_expMeasure_diff_neg {α θ₂ : ℝ} {n : ℕ}
    (hα : 0 < α) (hθ : 0 < θ₂) (hn : 1 < n) :
    InformationTheory.cumulativePastInaccuracy
          (concomitantOrderStatCdf
            (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) α n n)
          (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) -
        InformationTheory.cumulativePastInaccuracy
          (concomitantOrderStatCdf
            (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) α 1 n)
          (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) < 0 := by
  rw [cpi_expMeasure_diff α hθ (by omega)]
  have hn' : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnum : α * θ₂ * (-(n : ℝ) + 1) < 0 := by
    have h1 : 0 < α * θ₂ := by positivity
    nlinarith
  exact div_neg_of_neg_of_pos hnum (by positivity)

/-- Vanishing of $Q_{\alpha, \theta_2}(n)$ for GBED when $n = 1$ or $\alpha = 0$. -/
theorem cpi_expMeasure_diff_eq_zero {α θ₂ : ℝ} {n : ℕ}
    (hθ : 0 < θ₂) (hn : 1 ≤ n) (h : n = 1 ∨ α = 0) :
    InformationTheory.cumulativePastInaccuracy
          (concomitantOrderStatCdf
            (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) α n n)
          (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) -
        InformationTheory.cumulativePastInaccuracy
          (concomitantOrderStatCdf
            (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) α 1 n)
          (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure θ₂⁻¹)) = 0 := by
  rw [cpi_expMeasure_diff α hθ hn]
  rcases h with rfl | rfl <;> simp

/-! ### Morgenstern type bivariate inverse Weibull distribution -/

/-- Inverse Weibull (Fréchet) cumulative distribution function
$F(y) = \exp(-(\theta / y)^\beta)$ for $y > 0$ and $0$ for $y \le 0$. -/
noncomputable def invWeibullCdf (θ β y : ℝ) : ℝ :=
  if 0 < y then Real.exp (-(θ / y) ^ β) else 0

/-- Function-level unfolding of `invWeibullCdf`. -/
theorem invWeibullCdf_def (θ β : ℝ) :
    invWeibullCdf θ β = fun y ↦ if 0 < y then Real.exp (-(θ / y) ^ β) else 0 :=
  (rfl)

/-- Pointwise evaluation of `invWeibullCdf`. -/
@[simp]
theorem invWeibullCdf_apply (θ β y : ℝ) :
    invWeibullCdf θ β y = if 0 < y then Real.exp (-(θ / y) ^ β) else 0 :=
  (rfl)

/-- Evaluation of `invWeibullCdf` on the positive half-line. -/
theorem invWeibullCdf_of_pos (θ β : ℝ) {y : ℝ} (hy : 0 < y) :
    invWeibullCdf θ β y = Real.exp (-(θ / y) ^ β) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hy h

/-- Evaluation of `invWeibullCdf` on $(-\infty, 0]$. -/
theorem invWeibullCdf_of_nonpos (θ β : ℝ) {y : ℝ} (hy : y ≤ 0) :
    invWeibullCdf θ β y = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hy)

/-- Range bound `invWeibullCdf θ β y ∈ [0, 1]` for $\theta > 0$. -/
theorem invWeibullCdf_mem_Icc {θ : ℝ} (hθ : 0 < θ) (β y : ℝ) :
    invWeibullCdf θ β y ∈ Set.Icc (0 : ℝ) 1 := by
  rw [invWeibullCdf_apply]
  split_ifs with hy
  · refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
    exact neg_nonpos.mpr (Real.rpow_nonneg (div_nonneg hθ.le hy.le) β)
  · exact ⟨le_rfl, zero_le_one⟩

/-- Measurability of `invWeibullCdf θ β`. -/
theorem measurable_invWeibullCdf (θ β : ℝ) : Measurable (invWeibullCdf θ β) := by
  rw [invWeibullCdf_def]
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact (((measurable_const.div measurable_id).pow_const β).neg).exp

/-- Identification of `invWeibullCdf θ β` with the canonical `ProbabilityTheory.cdf` of the
reciprocal of a Weibull random variable with law `TauCeti.Probability.weibullMeasure β θ⁻¹`. -/
theorem cdf_map_inv_weibullMeasure_eq_invWeibullCdf {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β) :
    (ProbabilityTheory.cdf ((TauCeti.Probability.weibullMeasure β θ⁻¹).map (·⁻¹)) : ℝ → ℝ) =
      invWeibullCdf θ β := by
  have hθinv : 0 < θ⁻¹ := inv_pos.mpr hθ
  have hprob : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure β θ⁻¹) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure hβ hθinv
  have : IsProbabilityMeasure ((TauCeti.Probability.weibullMeasure β θ⁻¹).map (·⁻¹)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_inv.aemeasurable).mpr hprob
  ext y
  rw [ProbabilityTheory.cdf_eq_real, Measure.real,
    Measure.map_apply measurable_inv measurableSet_Iic, invWeibullCdf_apply]
  split_ifs with hy
  · have hsymm :
        (TauCeti.Probability.weibullMeasure β θ⁻¹) ((·⁻¹) ⁻¹' Set.Iic y) =
          (TauCeti.Probability.weibullMeasure β θ⁻¹) (Set.Ioi y⁻¹) := by
      have hsub1 : (·⁻¹ : ℝ → ℝ) ⁻¹' Set.Iic y \ Set.Ioi y⁻¹ ⊆ Set.Iic 0 ∪ {y⁻¹} := by
        intro x ⟨hx1, hx2⟩
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ioi, not_lt] at hx1 hx2
        by_cases hx0 : x ≤ 0
        · exact Or.inl hx0
        · push Not at hx0
          have hle : y⁻¹ ≤ x := (inv_le_comm₀ hx0 hy).mp hx1
          exact Or.inr (Set.mem_singleton_iff.mpr (le_antisymm hx2 hle))
      have hsub2 : Set.Ioi y⁻¹ \ (·⁻¹ : ℝ → ℝ) ⁻¹' Set.Iic y = ∅ := by
        ext x
        simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_preimage, Set.mem_Iic,
          Set.mem_empty_iff_false, iff_false, not_and, not_not]
        intro hx
        have hx0 : 0 < x := lt_trans (inv_pos.mpr hy) hx
        exact (inv_le_comm₀ hx0 hy).mpr hx.le
      have hnull_sing : (TauCeti.Probability.weibullMeasure β θ⁻¹) {y⁻¹} = 0 := by
        rw [TauCeti.Probability.weibullMeasure_def, withDensity_apply _ (measurableSet_singleton _)]
        simp
      have hnull1 : (TauCeti.Probability.weibullMeasure β θ⁻¹)
          ((·⁻¹ : ℝ → ℝ) ⁻¹' Set.Iic y \ Set.Ioi y⁻¹) = 0 := by
        refine measure_mono_null hsub1 ?_
        rw [measure_union_null_iff]
        exact ⟨TauCeti.Probability.weibullMeasure_Iic_zero β θ⁻¹, hnull_sing⟩
      have hnull2 : (TauCeti.Probability.weibullMeasure β θ⁻¹)
          (Set.Ioi y⁻¹ \ (·⁻¹ : ℝ → ℝ) ⁻¹' Set.Iic y) = 0 := by
        rw [hsub2, measure_empty]
      exact measure_congr (ae_eq_set.mpr ⟨hnull1, hnull2⟩)
    rw [hsymm]
    have hreal := TauCeti.Probability.measureReal_Ioi_weibullMeasure hβ hθinv (inv_pos.mpr hy)
    rw [Measure.real] at hreal
    rw [hreal]
    have hdiv : y⁻¹ / θ⁻¹ = θ / y := by field_simp [hθ.ne', hy.ne']
    rw [hdiv]
  · have hsub : (·⁻¹ : ℝ → ℝ) ⁻¹' Set.Iic y ⊆ Set.Iic 0 := by
      intro x hx
      simp only [Set.mem_preimage, Set.mem_Iic] at hx ⊢
      by_contra hx0
      push Not at hx0
      have h1 : 0 < x⁻¹ := inv_pos.mpr hx0
      linarith [not_lt.mp hy]
    have hzero : (TauCeti.Probability.weibullMeasure β θ⁻¹) ((·⁻¹) ⁻¹' Set.Iic y) = 0 :=
      measure_mono_null hsub (TauCeti.Probability.weibullMeasure_Iic_zero β θ⁻¹)
    rw [hzero, ENNReal.toReal_zero]

/-- Joint CDF of the Morgenstern type bivariate inverse Weibull distribution on
$(0, \infty)^2$. -/
theorem fgmJointCdf_invWeibullCdf {θ₁ β₁ θ₂ β₂ x y : ℝ} (α : ℝ) (hx : 0 < x) (hy : 0 < y) :
    fgmJointCdf (invWeibullCdf θ₁ β₁) (invWeibullCdf θ₂ β₂) α x y =
      Real.exp (-(θ₁ / x) ^ β₁ - (θ₂ / y) ^ β₂) *
        (1 + α * (1 - Real.exp (-(θ₁ / x) ^ β₁)) * (1 - Real.exp (-(θ₂ / y) ^ β₂))) := by
  have hexp :
      Real.exp (-(θ₁ / x) ^ β₁ - (θ₂ / y) ^ β₂) =
        Real.exp (-(θ₁ / x) ^ β₁) * Real.exp (-(θ₂ / y) ^ β₂) := by
    rw [sub_eq_add_neg, Real.exp_add]
  rw [fgmJointCdf_apply, invWeibullCdf_of_pos θ₁ β₁ hx, invWeibullCdf_of_pos θ₂ β₂ hy, hexp]

private lemma invWeibullCdf_eq_comp_div {θ : ℝ} (hθ : 0 < θ) (β y : ℝ) :
    invWeibullCdf θ β y = invWeibullCdf 1 β (y / θ) := by
  rw [invWeibullCdf_apply, invWeibullCdf_apply]
  by_cases hy : 0 < y
  · have hy' : 0 < y / θ := div_pos hy hθ
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy h), ite_eq_left_iff.mpr (fun h ↦ absurd hy' h)]
    congr 2
    field_simp [hθ.ne', hy.ne']
  · have hy' : ¬ 0 < y / θ := fun hdiv ↦ hy ((div_pos_iff_of_pos_right hθ).mp hdiv)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy), ite_eq_right_iff.mpr (fun h ↦ absurd h hy')]

private lemma rpow_neg_image_Ioi {β : ℝ} (hβ : 0 < β) :
    (fun y : ℝ ↦ y ^ (-β)) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
  ext t
  simp only [Set.mem_image, Set.mem_Ioi]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact Real.rpow_pos_of_pos hy (-β)
  · intro ht
    refine ⟨t ^ (-(1 / β)), Real.rpow_pos_of_pos ht _, ?_⟩
    rw [← Real.rpow_mul ht.le]
    have hexp : -(1 / β) * (-β) = 1 := by field_simp [hβ.ne']
    rw [hexp, Real.rpow_one]

private lemma hasDerivWithinAt_rpow_neg {β y : ℝ} (hy : y ∈ Set.Ioi (0 : ℝ)) :
    HasDerivWithinAt (fun t : ℝ ↦ t ^ (-β)) ((-β) * y ^ (-β - 1)) (Set.Ioi 0) y :=
  (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).hasDerivWithinAt

private lemma antitoneOn_rpow_neg {β : ℝ} (hβ : 0 < β) :
    AntitoneOn (fun t : ℝ ↦ t ^ (-β)) (Set.Ioi 0) :=
  fun _ ha _ _ hab ↦ Real.rpow_le_rpow_of_nonpos ha hab (neg_nonpos.mpr hβ.le)

private lemma invWeibull_gamma_pointwise {β c y : ℝ} (hβ : 0 < β) (hy : 0 < y) :
    (-((-β) * y ^ (-β - 1))) •
        (β⁻¹ * ((y ^ (-β)) ^ ((β - 1) / β - 1) * Real.exp (-(c * y ^ (-β))))) =
      (1 / y) ^ β * Real.exp (-(c * (1 / y) ^ β)) := by
  have hexp1 : (β - 1) / β - 1 = -(1 / β) := by field_simp [hβ.ne']; ring
  have hrpow1 : (y ^ (-β)) ^ (-(1 / β)) = y := by
    rw [← Real.rpow_mul hy.le]
    have h1 : (-β) * (-(1 / β)) = 1 := by field_simp [hβ.ne']
    rw [h1, Real.rpow_one]
  have hrpow2 : y ^ (-β - 1) * y = y ^ (-β) := by
    calc
      y ^ (-β - 1) * y = y ^ (-β - 1) * y ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = y ^ ((-β - 1) + 1) := (Real.rpow_add hy _ _).symm
      _ = y ^ (-β) := by ring_nf
  have hinv : (1 / y) ^ β = y ^ (-β) := by
    rw [one_div, Real.inv_rpow hy.le, ← Real.rpow_neg hy.le]
  rw [smul_eq_mul, hexp1, hrpow1, hinv]
  calc
    -((-β) * y ^ (-β - 1)) * (β⁻¹ * (y * Real.exp (-(c * y ^ (-β)))))
        = (y ^ (-β - 1) * y) * Real.exp (-(c * y ^ (-β))) := by field_simp [hβ.ne']
    _ = y ^ (-β) * Real.exp (-(c * y ^ (-β))) := by rw [hrpow2]

private lemma setIntegral_Ioi_invWeibull_gamma {β c : ℝ} (hβ : 1 < β) (hc : 0 < c) :
    ∫ y in Set.Ioi (0 : ℝ), (1 / y) ^ β * Real.exp (-(c * (1 / y) ^ β)) =
      β⁻¹ * ((1 / c) ^ ((β - 1) / β) * Real.Gamma ((β - 1) / β)) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have ha : 0 < (β - 1) / β := div_pos (sub_pos.mpr hβ) hβ0
  let g : ℝ → ℝ := fun t ↦ β⁻¹ * (t ^ ((β - 1) / β - 1) * Real.exp (-(c * t)))
  have hcov := MeasureTheory.integral_image_eq_integral_deriv_smul_of_antitoneOn
    measurableSet_Ioi (fun y hy ↦ hasDerivWithinAt_rpow_neg (β := β) hy)
    (antitoneOn_rpow_neg hβ0) g
  rw [rpow_neg_image_Ioi hβ0] at hcov
  have hpoint : Set.EqOn
      (fun y : ℝ ↦ (1 / y) ^ β * Real.exp (-(c * (1 / y) ^ β)))
      (fun y : ℝ ↦ (-((-β) * y ^ (-β - 1))) • g (y ^ (-β)))
      (Set.Ioi (0 : ℝ)) :=
    fun y hy ↦ (invWeibull_gamma_pointwise (c := c) hβ0 hy).symm
  rw [setIntegral_congr_fun measurableSet_Ioi hpoint, ← hcov]
  simp only [g, integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi ha hc]

/-- Integrability of $F_Y \log F_Y$ on $(0, \infty)$ for the inverse Weibull distribution with
$\theta > 0$ and $\beta > 1$. -/
theorem integrableOn_Ioi_invWeibullCdf_mul_log {θ β : ℝ} (hθ : 0 < θ) (hβ : 1 < β) :
    IntegrableOn (fun y ↦ invWeibullCdf θ β y * Real.log (invWeibullCdf θ β y)) (Set.Ioi 0) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have ha : 0 < (β - 1) / β := div_pos (sub_pos.mpr hβ) hβ0
  let g : ℝ → ℝ := fun t ↦ β⁻¹ * (t ^ ((β - 1) / β - 1) * Real.exp (-(1 * t)))
  have hg : IntegrableOn g (Set.Ioi 0) := by
    have hgam := Real.GammaIntegral_convergent ha
    have hcomm : g = fun t ↦ β⁻¹ * (Real.exp (-t) * t ^ ((β - 1) / β - 1)) := by
      ext t
      simp only [g, one_mul]
      ring
    rw [hcomm]
    exact hgam.const_mul β⁻¹
  have hiff := MeasureTheory.integrableOn_image_iff_integrableOn_deriv_smul_of_antitoneOn
    measurableSet_Ioi (fun y hy ↦ hasDerivWithinAt_rpow_neg (β := β) hy)
    (antitoneOn_rpow_neg hβ0) g
  rw [rpow_neg_image_Ioi hβ0] at hiff
  have hint_pos :
      IntegrableOn (fun y ↦ (1 / y) ^ β * Real.exp (-(1 * (1 / y) ^ β))) (Set.Ioi 0) :=
    (hiff.mp hg).congr_fun (fun y hy ↦ invWeibull_gamma_pointwise hβ0 hy) measurableSet_Ioi
  have hint1 : IntegrableOn
      (fun y ↦ invWeibullCdf 1 β y * Real.log (invWeibullCdf 1 β y)) (Set.Ioi 0) := by
    refine hint_pos.neg.congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
    dsimp only [Pi.neg_apply]
    rw [invWeibullCdf_of_pos 1 β hy, Real.log_exp, one_mul]
    ring
  have hscaled := integrableOn_Ioi_comp_div hθ hint1
  refine hscaled.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [invWeibullCdf_eq_comp_div hθ β y]

private lemma cumulativeEntropy_invWeibullCdf_one {β : ℝ} (hβ : 1 < β) :
    InformationTheory.cumulativeEntropyFun (invWeibullCdf 1 β) =
      (1 / β) * Real.Gamma ((β - 1) / β) := by
  rw [InformationTheory.cumulativeEntropyFun_def]
  have heq : Set.EqOn
      (fun y ↦ invWeibullCdf 1 β y * Real.log (invWeibullCdf 1 β y))
      (fun y ↦ -((1 / y) ^ β * Real.exp (-(1 * (1 / y) ^ β))))
      (Set.Ioi (0 : ℝ)) := by
    intro y hy
    dsimp only
    rw [invWeibullCdf_of_pos 1 β hy, Real.log_exp, one_mul]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_neg, neg_neg,
    setIntegral_Ioi_invWeibull_gamma hβ zero_lt_one]
  simp only [div_self one_ne_zero, Real.one_rpow, one_mul, one_div]

private lemma cumulativeEntropy_invWeibullCdf_one_sq {β : ℝ} (hβ : 1 < β) :
    InformationTheory.cumulativeEntropyFun (fun y ↦ invWeibullCdf 1 β y ^ 2) =
      2 * ((2 : ℝ) ^ (1 / β - 1) / β * Real.Gamma ((β - 1) / β)) := by
  rw [InformationTheory.cumulativeEntropyFun_sq_eq
    (fun y _ ↦ (invWeibullCdf_mem_Icc zero_lt_one β y).1)]
  have heq : Set.EqOn
      (fun y ↦ invWeibullCdf 1 β y ^ 2 * Real.log (invWeibullCdf 1 β y))
      (fun y ↦ -((1 / y) ^ β * Real.exp (-(2 * (1 / y) ^ β))))
      (Set.Ioi (0 : ℝ)) := by
    intro y hy
    dsimp only
    rw [invWeibullCdf_of_pos 1 β hy, Real.log_exp, sq, ← Real.exp_add]
    have hexp : -(1 / y) ^ β + -(1 / y) ^ β = -(2 * (1 / y) ^ β) := by ring
    rw [hexp]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_neg,
    setIntegral_Ioi_invWeibull_gamma hβ zero_lt_two]
  have hβ0 : β ≠ 0 := (zero_lt_one.trans hβ).ne'
  have hpow : (1 / (2 : ℝ)) ^ ((β - 1) / β) = (2 : ℝ) ^ (1 / β - 1) := by
    rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
    congr 1
    field_simp [hβ0]
    ring
  rw [hpow]
  ring

/-- Cumulative entropy $\mathcal{CE}(Y) = (\theta / \beta)\Gamma((\beta - 1)/\beta)$ for
the inverse Weibull distribution with $\theta > 0$ and $\beta > 1$. -/
theorem cumulativeEntropy_invWeibullCdf {θ β : ℝ} (hθ : 0 < θ) (hβ : 1 < β) :
    InformationTheory.cumulativeEntropyFun (invWeibullCdf θ β) =
      (θ / β) * Real.Gamma ((β - 1) / β) := by
  have hfun : invWeibullCdf θ β = fun y ↦ invWeibullCdf 1 β (y / θ) :=
    funext (invWeibullCdf_eq_comp_div hθ β)
  rw [hfun, cumulativeEntropy_comp_div hθ, cumulativeEntropy_invWeibullCdf_one hβ]
  ring

/-- Cumulative entropy $\mathcal{CE}(Y_{(2:2)}) = 2 (2^{1/\beta - 1} \theta / \beta)
\Gamma((\beta - 1)/\beta)$ for the inverse Weibull distribution with $\theta > 0$ and
$\beta > 1$. -/
theorem cumulativeEntropy_invWeibullCdf_sq {θ β : ℝ} (hθ : 0 < θ) (hβ : 1 < β) :
    InformationTheory.cumulativeEntropyFun (fun y ↦ invWeibullCdf θ β y ^ 2) =
      2 * ((2 : ℝ) ^ (1 / β - 1) * θ / β * Real.Gamma ((β - 1) / β)) := by
  have hfun : (fun y ↦ invWeibullCdf θ β y ^ 2) =
      fun y ↦ (fun u ↦ invWeibullCdf 1 β u ^ 2) (y / θ) :=
    funext fun y ↦ by rw [invWeibullCdf_eq_comp_div hθ β y]
  rw [hfun, cumulativeEntropy_comp_div (F := fun u ↦ invWeibullCdf 1 β u ^ 2) hθ,
    cumulativeEntropy_invWeibullCdf_one_sq hβ]
  ring

/-- Intermediate form of the cumulative past inaccuracy $I(F_{Y_{[r:n]}}, F_Y)$ for the
Morgenstern type bivariate inverse Weibull distribution. -/
theorem cpi_concomitantOrderStatCdf_invWeibullCdf_expanded (α : ℝ) {θ₂ β₂ : ℝ} {r n : ℕ}
    (hθ : 0 < θ₂) (hβ : 1 < β₂) (hrn : r ≤ n) :
    InformationTheory.cumulativePastInaccuracy
        (concomitantOrderStatCdf (invWeibullCdf θ₂ β₂) α r n) (invWeibullCdf θ₂ β₂) =
      (1 + α * (((n : ℝ) - 2 * (r : ℝ) + 1) / ((n : ℝ) + 1))) *
          ((θ₂ / β₂) * Real.Gamma ((β₂ - 1) / β₂)) -
        α * (((n : ℝ) - 2 * (r : ℝ) + 1) / ((n : ℝ) + 1)) *
          ((2 : ℝ) ^ (1 / β₂ - 1) * θ₂ / β₂ * Real.Gamma ((β₂ - 1) / β₂)) := by
  have h := cpi_concomitantOrderStatCdf α hrn
    (measurable_invWeibullCdf θ₂ β₂).aemeasurable
    (fun y _ ↦ invWeibullCdf_mem_Icc hθ β₂ y)
    (integrableOn_Ioi_invWeibullCdf_mul_log hθ hβ)
  rw [h, cumulativeEntropy_invWeibullCdf hθ hβ, cumulativeEntropy_invWeibullCdf_sq hθ hβ]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn1]

/-- Closed-form cumulative past inaccuracy $I(F_{Y_{[r:n]}}, F_Y)$ for the Morgenstern type
bivariate inverse Weibull distribution. -/
theorem cpi_concomitantOrderStatCdf_invWeibullCdf (α : ℝ) {θ₂ β₂ : ℝ} {r n : ℕ}
    (hθ : 0 < θ₂) (hβ : 1 < β₂) (hrn : r ≤ n) :
    InformationTheory.cumulativePastInaccuracy
        (concomitantOrderStatCdf (invWeibullCdf θ₂ β₂) α r n) (invWeibullCdf θ₂ β₂) =
      (θ₂ / β₂) * Real.Gamma ((β₂ - 1) / β₂) +
        α * (((n : ℝ) - 2 * (r : ℝ) + 1) / ((n : ℝ) + 1)) *
          ((θ₂ / β₂) * Real.Gamma ((β₂ - 1) / β₂) * (1 - (2 : ℝ) ^ (1 / β₂ - 1))) := by
  rw [cpi_concomitantOrderStatCdf_invWeibullCdf_expanded α hθ hβ hrn]
  ring

/-- Exact extreme-order-statistic difference
$D_{\alpha, \theta_2}(n) = I(F_{Y_{[n:n]}}, F_Y) - I(F_{Y_{[1:n]}}, F_Y)$ for the Morgenstern
type bivariate inverse Weibull distribution (carrying the factor of $2$ from
$C^*(n, n, 0, 1) - C^*(1, n, 0, 1) = 2(1 - n)/(n + 1)$). -/
theorem cpi_invWeibullCdf_diff (α : ℝ) {θ₂ β₂ : ℝ} {n : ℕ}
    (hθ : 0 < θ₂) (hβ : 1 < β₂) (hn : 1 ≤ n) :
    InformationTheory.cumulativePastInaccuracy
          (concomitantOrderStatCdf (invWeibullCdf θ₂ β₂) α n n) (invWeibullCdf θ₂ β₂) -
        InformationTheory.cumulativePastInaccuracy
          (concomitantOrderStatCdf (invWeibullCdf θ₂ β₂) α 1 n) (invWeibullCdf θ₂ β₂) =
      2 * α * (θ₂ * (1 - (n : ℝ)) / (β₂ * ((n : ℝ) + 1))) *
        Real.Gamma ((β₂ - 1) / β₂) * (1 - (2 : ℝ) ^ (1 / β₂ - 1)) := by
  rw [cpi_concomitantOrderStatCdf_invWeibullCdf α hθ hβ le_rfl,
    cpi_concomitantOrderStatCdf_invWeibullCdf α hθ hβ hn]
  push_cast
  have hβ0 : β₂ ≠ 0 := (zero_lt_one.trans hβ).ne'
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hβ0, hn1]
  ring

private lemma invWeibullCdf_factor_pos {θ₂ β₂ : ℝ} (hθ : 0 < θ₂) (hβ : 1 < β₂) :
    0 < (θ₂ / β₂) * Real.Gamma ((β₂ - 1) / β₂) * (1 - (2 : ℝ) ^ (1 / β₂ - 1)) := by
  have hβ0 : 0 < β₂ := zero_lt_one.trans hβ
  have hgam : 0 < Real.Gamma ((β₂ - 1) / β₂) :=
    Real.Gamma_pos_of_pos (div_pos (sub_pos.mpr hβ) hβ0)
  have hexp : 1 / β₂ - 1 < 0 := sub_neg.mpr ((div_lt_one hβ0).mpr hβ)
  have h2lt : (2 : ℝ) ^ (1 / β₂ - 1) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hexp
  have h1sub : 0 < 1 - (2 : ℝ) ^ (1 / β₂ - 1) := sub_pos.mpr h2lt
  exact mul_pos (mul_pos (div_pos hθ hβ0) hgam) h1sub

/-- Counterexample showing that for every $\alpha \ne 0$, $n > 1$, $\theta_2 > 0$, and
$\beta_2 > 1$ (for instance $\alpha = 1, n = 2, \theta_2 = 1, \beta_2 = 2$), the true
difference $I(F_{Y_{[n:n]}}, F_Y) - I(F_{Y_{[1:n]}}, F_Y)$ differs from the source display
lacking the factor of $2$. -/
theorem cpi_invWeibullCdf_diff_ne_source_formula {α θ₂ β₂ : ℝ} {n : ℕ}
    (hα : α ≠ 0) (hθ : 0 < θ₂) (hβ : 1 < β₂) (hn : 1 < n) :
    InformationTheory.cumulativePastInaccuracy
          (concomitantOrderStatCdf (invWeibullCdf θ₂ β₂) α n n) (invWeibullCdf θ₂ β₂) -
        InformationTheory.cumulativePastInaccuracy
          (concomitantOrderStatCdf (invWeibullCdf θ₂ β₂) α 1 n) (invWeibullCdf θ₂ β₂) ≠
      α * (θ₂ * (1 - (n : ℝ)) / (β₂ * ((n : ℝ) + 1))) *
        Real.Gamma ((β₂ - 1) / β₂) * (1 - (2 : ℝ) ^ (1 / β₂ - 1)) := by
  rw [cpi_invWeibullCdf_diff α hθ hβ (by omega)]
  intro heq
  have hβ0 : 0 < β₂ := zero_lt_one.trans hβ
  have hn' : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hfac := invWeibullCdf_factor_pos hθ hβ
  have hsub : 1 - (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hval :
      α * (θ₂ * (1 - (n : ℝ)) / (β₂ * ((n : ℝ) + 1))) *
          Real.Gamma ((β₂ - 1) / β₂) * (1 - (2 : ℝ) ^ (1 / β₂ - 1)) = 0 := by
    linarith
  have hrewrite :
      α * (θ₂ * (1 - (n : ℝ)) / (β₂ * ((n : ℝ) + 1))) *
          Real.Gamma ((β₂ - 1) / β₂) * (1 - (2 : ℝ) ^ (1 / β₂ - 1)) =
        α * ((1 - (n : ℝ)) / ((n : ℝ) + 1)) *
          ((θ₂ / β₂) * Real.Gamma ((β₂ - 1) / β₂) * (1 - (2 : ℝ) ^ (1 / β₂ - 1))) := by
    field_simp [hβ0.ne', hn1]
  rw [hrewrite] at hval
  have hne : α * ((1 - (n : ℝ)) / ((n : ℝ) + 1)) *
      ((θ₂ / β₂) * Real.Gamma ((β₂ - 1) / β₂) * (1 - (2 : ℝ) ^ (1 / β₂ - 1))) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hα (div_ne_zero hsub hn1)) hfac.ne'
  exact hne hval

/-- Instantiated counterexample at $\alpha = 1$, $\theta_2 = 1$, $\beta_2 = 2$, $n = 2$ showing
that the exact extreme-order-statistic CPI difference for the inverse Weibull marginal differs
from the expression lacking the factor of $2$. -/
theorem cpi_invWeibullCdf_diff_counterexample :
    InformationTheory.cumulativePastInaccuracy
          (concomitantOrderStatCdf (invWeibullCdf 1 2) 1 2 2) (invWeibullCdf 1 2) -
        InformationTheory.cumulativePastInaccuracy
          (concomitantOrderStatCdf (invWeibullCdf 1 2) 1 1 2) (invWeibullCdf 1 2) ≠
      (1 : ℝ) * ((1 : ℝ) * (1 - (2 : ℝ)) / ((2 : ℝ) * ((2 : ℝ) + 1))) *
        Real.Gamma (((2 : ℝ) - 1) / (2 : ℝ)) * (1 - (2 : ℝ) ^ (1 / (2 : ℝ) - 1)) := by
  simpa using cpi_invWeibullCdf_diff_ne_source_formula (α := 1) (θ₂ := 1) (β₂ := 2) (n := 2)
    one_ne_zero zero_lt_one one_lt_two (by omega)

/-- Positivity of $D_{\alpha, \theta_2}(n)$ for the inverse Weibull distribution when
$\alpha < 0$, $n > 1$, $\theta_2 > 0$, and $\beta_2 > 1$. -/
theorem cpi_invWeibullCdf_diff_pos {α θ₂ β₂ : ℝ} {n : ℕ}
    (hα : α < 0) (hθ : 0 < θ₂) (hβ : 1 < β₂) (hn : 1 < n) :
    0 < InformationTheory.cumulativePastInaccuracy
          (concomitantOrderStatCdf (invWeibullCdf θ₂ β₂) α n n) (invWeibullCdf θ₂ β₂) -
        InformationTheory.cumulativePastInaccuracy
          (concomitantOrderStatCdf (invWeibullCdf θ₂ β₂) α 1 n) (invWeibullCdf θ₂ β₂) := by
  rw [cpi_invWeibullCdf_diff α hθ hβ (by omega)]
  have hβ0 : 0 < β₂ := zero_lt_one.trans hβ
  have hn' : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hfac := invWeibullCdf_factor_pos hθ hβ
  have hrewrite :
      2 * α * (θ₂ * (1 - (n : ℝ)) / (β₂ * ((n : ℝ) + 1))) *
          Real.Gamma ((β₂ - 1) / β₂) * (1 - (2 : ℝ) ^ (1 / β₂ - 1)) =
        (2 * α * (1 - (n : ℝ)) / ((n : ℝ) + 1)) *
          ((θ₂ / β₂) * Real.Gamma ((β₂ - 1) / β₂) * (1 - (2 : ℝ) ^ (1 / β₂ - 1))) := by
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hβ0.ne', hn1]
  rw [hrewrite]
  have hcoef : 0 < 2 * α * (1 - (n : ℝ)) / ((n : ℝ) + 1) :=
    div_pos (by nlinarith) (by positivity)
  exact mul_pos hcoef hfac

/-- Negativity of $D_{\alpha, \theta_2}(n)$ for the inverse Weibull distribution when
$\alpha > 0$, $n > 1$, $\theta_2 > 0$, and $\beta_2 > 1$. -/
theorem cpi_invWeibullCdf_diff_neg {α θ₂ β₂ : ℝ} {n : ℕ}
    (hα : 0 < α) (hθ : 0 < θ₂) (hβ : 1 < β₂) (hn : 1 < n) :
    InformationTheory.cumulativePastInaccuracy
          (concomitantOrderStatCdf (invWeibullCdf θ₂ β₂) α n n) (invWeibullCdf θ₂ β₂) -
        InformationTheory.cumulativePastInaccuracy
          (concomitantOrderStatCdf (invWeibullCdf θ₂ β₂) α 1 n) (invWeibullCdf θ₂ β₂) < 0 := by
  rw [cpi_invWeibullCdf_diff α hθ hβ (by omega)]
  have hβ0 : 0 < β₂ := zero_lt_one.trans hβ
  have hn' : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hfac := invWeibullCdf_factor_pos hθ hβ
  have hrewrite :
      2 * α * (θ₂ * (1 - (n : ℝ)) / (β₂ * ((n : ℝ) + 1))) *
          Real.Gamma ((β₂ - 1) / β₂) * (1 - (2 : ℝ) ^ (1 / β₂ - 1)) =
        (2 * α * (1 - (n : ℝ)) / ((n : ℝ) + 1)) *
          ((θ₂ / β₂) * Real.Gamma ((β₂ - 1) / β₂) * (1 - (2 : ℝ) ^ (1 / β₂ - 1))) := by
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hβ0.ne', hn1]
  rw [hrewrite]
  have hcoef : 2 * α * (1 - (n : ℝ)) / ((n : ℝ) + 1) < 0 :=
    div_neg_of_neg_of_pos (by nlinarith) (by positivity)
  exact mul_neg_of_neg_of_pos hcoef hfac

/-- Vanishing of $D_{\alpha, \theta_2}(n)$ for the inverse Weibull distribution when $n = 1$ or
$\alpha = 0$. -/
theorem cpi_invWeibullCdf_diff_eq_zero {α θ₂ β₂ : ℝ} {n : ℕ}
    (hθ : 0 < θ₂) (hβ : 1 < β₂) (hn : 1 ≤ n) (h : n = 1 ∨ α = 0) :
    InformationTheory.cumulativePastInaccuracy
          (concomitantOrderStatCdf (invWeibullCdf θ₂ β₂) α n n) (invWeibullCdf θ₂ β₂) -
        InformationTheory.cumulativePastInaccuracy
          (concomitantOrderStatCdf (invWeibullCdf θ₂ β₂) α 1 n) (invWeibullCdf θ₂ β₂) = 0 := by
  rw [cpi_invWeibullCdf_diff α hθ hβ hn]
  rcases h with rfl | rfl <;> simp

end Papers.arxiv_2009_01800
