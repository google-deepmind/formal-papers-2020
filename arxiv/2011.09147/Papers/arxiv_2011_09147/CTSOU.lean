module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nicola Cufaro Petroni and Piergiacomo Sabino, "Tempered stable distributions and finite variation
Ornstein-Uhlenbeck processes", arXiv:2011.09147v1, https://arxiv.org/abs/2011.09147. Original paper
copyright (c) 2020 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2011_09147.ClassicalTemperedStable
public import Papers.arxiv_2011_09147.OUPreliminaries
public import Papers.arxiv_2011_09147.TemperedStableOU
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import TauCeti.MeasureTheory.Measure.Mixture.Basic
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gamma.Measurability

/-!
# Finite-Variation CTS-OU Processes, Simulation, and Cumulants (`arXiv:2011.09147v1`, §§4, 6.1, 7.1)

Formalization of Classical Tempered Stable Ornstein–Uhlenbeck (CTS-OU) processes from Sections 4,
6.1, and 7.1 of Cufaro Petroni and Sabino (`arXiv:2011.09147v1`):
1. **CTS-OU $a$-remainder & Gamma-mixture jump law** (`prop:ctsou`, `eq:prop:ctsou`,
   `eq:lambda:ctsou`, `eq:fj:cts:ou`, `eq:mix:law:ctsou`): `ctsLaw_eq_tsSubLaw`,
   `ctsOuRemIntensity`, `tsSubRemIntensity_exp_eq_ctsOuRemIntensity`, `ctsOuMixRatePDF`,
   `ctsOuMixRateMeasure`, `map_ctsOuMixRateInvCDF_uniformMeasure`, `ctsOuJumpPDF`,
   `ctsOuMixRateMeasure_bind_gammaMeasure`, `prop_ctsou`, `prop_ctsou_transition`,
   `prop_ctsou_alpha_zero`.
2. **Section 4 discrepancies**: `not_integrableOn_printedCtsOuJumpPDF`, `printedCtsOuExpDiff_ne`,
   `printedCtsOuSecondIntegral_ne`, `map_printedCtsOuMixRateInvCDF_ne`.
3. **Simulation (`alg:ctsou`), cumulants (`eq:cumulants:ctsou`), tables, and small-$\Delta t$
   asymptotic**: `ctsOuStepInnovation`, `ctsOuRecursion`, `cumulant_id_ctsOuTransition`,
   `ctsOuRecursion_stationary_and_transition`, `cumulant_ctsOu_ig_closed_form`,
   `cumulant_ctsOu_table_1_365`, `cumulant_ctsOu_table_30_365`, `tendsto_ctsOuRemIntensity_div_dt`.
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2011_09147

section CTSBridgeAndJumpLaw

/-- Exponential tempering $x \mapsto e^{-\beta x}$ ($\beta > 0$) is a one-sided tempering map. -/
theorem isOneSidedTemperingFunction_exp_neg_mul {β : ℝ} (hβ : 0 < β) :
    IsOneSidedTemperingFunction (fun x : ℝ ↦ Real.exp (-(β * x))) := by
  rw [isOneSidedTemperingFunction_def]; exact ⟨by fun_prop, fun _ ↦ (Real.exp_pos _).le, by simp,
    fun _ _ _ _ hxy ↦ Real.exp_le_exp.mpr (by nlinarith),
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hβ))⟩
private lemma tendsto_exp_neg_mul_zero_right (β : ℝ) :
    Tendsto (fun x : ℝ ↦ Real.exp (-(β * x))) (𝓝[>] 0) (𝓝 1) := by
  simpa using ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-(β * x))).continuousWithinAt
    (s := Ioi 0) (x := (0 : ℝ))).tendsto
private lemma integrableOn_exp_neg_mul_div_rpow_Ici (α : ℝ) {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-(β * x)) / x ^ (1 + α)) (Ici 1) :=
  ((integrableOn_Ici_iff_integrableOn_Ioi).mpr
    (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := -α) hβ zero_lt_one)).congr_fun
    (fun x (hx : 1 ≤ x) ↦ by rw [div_eq_mul_inv, ← Real.rpow_neg (zero_lt_one.trans_le hx).le,
      show -(1 + α) = -α - 1 by ring, mul_comm]) measurableSet_Ici
/-- Exact law bridge `ctsLaw α β c = tsSubLaw c α (fun x ↦ Real.exp (-(β * x)))`. -/
theorem ctsLaw_eq_tsSubLaw {α β c : ℝ} (hα1 : α < 1) (hβ : 0 < β) (hc : 0 ≤ c) :
    ctsLaw α β c = tsSubLaw c α (fun x ↦ Real.exp (-(β * x))) := by
  have hm : ctsLevyMeasure α β c = tsSubLevyMeasure c α (fun y ↦ Real.exp (-(β * y))) := by
    rw [ctsLevyMeasure_def, tsSubLevyMeasure_def]
    simp_rw [ctsLevyDensity_def, tsSubLevyDensity_def]
  rw [ctsLaw_eq_pureJumpLevyMeasure hα1 hβ hc, tsSubLaw_eq_pureJumpLevyMeasure hc hα1
    (isOneSidedTemperingFunction_exp_neg_mul hβ)
    (Or.inr (integrableOn_exp_neg_mul_div_rpow_Ici α hβ))]; simp only [pureJumpLevyMeasure_def, hm]
/-- Repaired identity $e^{-\beta x} - e^{-\beta x/a} = \int_1^{1/a} \beta x e^{-\beta v x}\,dv$. -/
theorem exp_neg_mul_sub_eq_intervalIntegral (β : ℝ) {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    Real.exp (-(β * x)) - Real.exp (-(β * (x / a))) =
      ∫ v in (1 : ℝ)..(1 / a), β * x * Real.exp (-(β * v * x)) := by
  have hderiv : ∀ v ∈ Set.uIcc (1 : ℝ) (1 / a), HasDerivAt
      (fun w : ℝ ↦ (-1 : ℝ) * Real.exp (-(β * x) * w)) (β * x * Real.exp (-(β * v * x))) v :=
    fun v _ ↦ (((hasDerivAt_id' v).const_mul (-(β * x))).exp.const_mul (-1 : ℝ)).congr_deriv
      (by rw [show -(β * x) * v = -(β * v * x) by ring]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun v : ℝ ↦ _).intervalIntegrable _ _),
    show -(β * x) * (1 / a) = -(β * (x / a)) by field_simp [ha], mul_one]; ring
/-- Closed-form jump intensity $\Lambda_a = c\Gamma(1-\alpha)(\beta^\alpha/\alpha)(1-a^\alpha)$. -/
def ctsOuRemIntensity (α β c a : ℝ) : ℝ := c * Real.Gamma (1 - α) * (β ^ α / α) * (1 - a ^ α)

/-- Definitional unfolding of `ctsOuRemIntensity`. -/
theorem ctsOuRemIntensity_def (α β c a : ℝ) :
    ctsOuRemIntensity α β c a = c * Real.Gamma (1 - α) * (β ^ α / α) * (1 - a ^ α) := rfl

/-- Positivity of `ctsOuRemIntensity` for $0 < \alpha < 1$, $\beta > 0$, $c > 0$, $0 < a < 1$. -/
theorem ctsOuRemIntensity_pos {α β c a : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hc : 0 < c)
    (ha0 : 0 < a) (ha1 : a < 1) : 0 < ctsOuRemIntensity α β c a := by
  rw [ctsOuRemIntensity_def]; have := Real.Gamma_pos_of_pos (by linarith : 0 < 1 - α)
  have := sub_pos.mpr (Real.rpow_lt_one ha0.le ha1 hα0); positivity
/-- At $\alpha = 0$, the CTS-OU remainder intensity for $a = e^{-b t}$ equals $c b t$. -/
theorem tsSubRemIntensity_exp_alpha_zero {β c b t : ℝ} (hβ : 0 < β) (hb : 0 < b) (ht : 0 < t) :
    tsSubRemIntensity c 0 (Real.exp (-b * t)) (fun x ↦ Real.exp (-(β * x))) = c * b * t := by
  rw [tsSubRemIntensity_alpha_zero (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (by nlinarith))
    (isOneSidedTemperingFunction_exp_neg_mul hβ) (tendsto_exp_neg_mul_zero_right β), Real.log_exp]
  ring
/-- Right-hand limit $\lim_{\alpha \to 0^+} \Lambda_a = -c \log a$. -/
theorem tendsto_ctsOuRemIntensity_zero_right {β c a : ℝ} (hβ : 0 < β) (ha0 : 0 < a) :
    Tendsto (fun α : ℝ ↦ ctsOuRemIntensity α β c a) (𝓝[>] 0) (𝓝 (-(c * Real.log a))) := by
  have hsub : Tendsto (fun α : ℝ ↦ 1 - α) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((by fun_prop : Continuous fun α : ℝ ↦ 1 - α).continuousWithinAt
      (s := Ioi 0) (x := (0 : ℝ))).tendsto
  have hΓ : Tendsto (fun α : ℝ ↦ Real.Gamma (1 - α)) (𝓝[>] 0) (𝓝 1) := by
    simpa [Function.comp_def] using
      ((Real.differentiableAt_Gamma fun m ↦ by linarith).continuousAt).tendsto.comp hsub
  have hcβ : Continuous (fun α : ℝ ↦ β ^ α) := by
    rw [show (fun α : ℝ ↦ β ^ α) = fun α ↦ Real.exp (Real.log β * α) from
      funext (Real.rpow_def_of_pos hβ)]; fun_prop
  have hβpow : Tendsto (fun α : ℝ ↦ β ^ α) (𝓝[>] 0) (𝓝 1) := by
    simpa using (hcβ.continuousWithinAt (s := Ioi 0) (x := (0 : ℝ))).tendsto
  have hd : HasDerivAt (fun α : ℝ ↦ 1 - Real.exp (α * Real.log a)) (-Real.log a) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (Real.log a)).exp.const_sub 1
  have hslope : Tendsto (fun α : ℝ ↦ (1 - a ^ α) / α) (𝓝[>] 0) (𝓝 (-Real.log a)) :=
    hd.tendsto_slope_zero_right.congr fun α ↦ by
      simp only [zero_add, zero_mul, Real.exp_zero, sub_self, sub_zero, smul_eq_mul,
        Real.rpow_def_of_pos ha0, mul_comm (Real.log a) α, div_eq_inv_mul]
  exact ((((tendsto_const_nhds (x := c)).mul hΓ).mul hβpow).mul hslope).congr
    (fun α ↦ by rw [ctsOuRemIntensity]; ring) |>.trans (by simp [mul_neg])
/-- Density $f_V(v) = \frac{\alpha}{a^{-\alpha} - 1} v^{\alpha - 1}$ on $[1, 1/a]$. -/
def ctsOuMixRatePDF (α a v : ℝ) : ℝ :=
  if 1 ≤ v ∧ v ≤ 1 / a then (α / (a ^ (-α) - 1)) * v ^ (α - 1) else 0
private lemma ctsOuMixRatePDF_of_mem {α a v : ℝ} (hv : v ∈ Icc 1 (1 / a)) :
    ctsOuMixRatePDF α a v = (α / (a ^ (-α) - 1)) * v ^ (α - 1) := ite_eq_left ⟨hv.1, hv.2⟩
private lemma ctsOuMixRatePDF_of_notMem {α a v : ℝ} (hv : v ∉ Icc 1 (1 / a)) :
    ctsOuMixRatePDF α a v = 0 := ite_eq_right fun h ↦ hv ⟨h.1, h.2⟩
private lemma one_lt_rpow_neg_of_lt_one {α a : ℝ} (hα0 : 0 < α) (ha0 : 0 < a) (ha1 : a < 1) :
    1 < a ^ (-α) := (Real.rpow_neg ha0.le α).symm ▸
  (one_lt_inv₀ (Real.rpow_pos_of_pos ha0 α)).mpr (Real.rpow_lt_one ha0.le ha1 hα0)
private lemma ctsOuMixRatePDF_nonneg {α a : ℝ} (hα0 : 0 < α) (ha0 : 0 < a) (ha1 : a < 1) (v : ℝ) :
    0 ≤ ctsOuMixRatePDF α a v := by
  by_cases hv : v ∈ Icc 1 (1 / a)
  · rw [ctsOuMixRatePDF_of_mem hv]; have := sub_pos.mpr (one_lt_rpow_neg_of_lt_one hα0 ha0 ha1)
    have := zero_lt_one.trans_le hv.1; positivity
  · rw [ctsOuMixRatePDF_of_notMem hv]
private lemma measurable_ctsOuMixRatePDF (α a : ℝ) : Measurable (ctsOuMixRatePDF α a) := by
  unfold ctsOuMixRatePDF; exact Measurable.ite ((measurableSet_le measurable_const
    measurable_id).inter (measurableSet_le measurable_id measurable_const)) (by fun_prop)
    measurable_const

/-- Probability measure on $\mathbb{R}$ with density `ctsOuMixRatePDF α a`. -/
def ctsOuMixRateMeasure (α a : ℝ) : Measure ℝ :=
  volume.withDensity fun v ↦ ENNReal.ofReal (ctsOuMixRatePDF α a v)
/-- Repaired inverse-CDF transform $v(u) = (1 + (a^{-\alpha} - 1) u)^{1/\alpha}$. -/
def ctsOuMixRateInvCDF (α a u : ℝ) : ℝ := (1 + (a ^ (-α) - 1) * u) ^ (1 / α)

/-- Exact inverse-CDF pushforward (`eq:mix:law:ctsou` repaired) from `uniformMeasure 0 1`. -/
theorem map_ctsOuMixRateInvCDF_uniformMeasure {α a : ℝ} (hα0 : 0 < α) (ha0 : 0 < a) (ha1 : a < 1) :
    (uniformMeasure 0 1).map (ctsOuMixRateInvCDF α a) = ctsOuMixRateMeasure α a := by
  let k : ℝ := a ^ (-α) - 1; have hk : 0 < k := sub_pos.mpr (one_lt_rpow_neg_of_lt_one hα0 ha0 ha1)
  let φ : ℝ → ℝ := ctsOuMixRateInvCDF α a
  let φ' : ℝ → ℝ := fun u ↦ (k / α) * (1 + k * u) ^ (1 / α - 1)
  have hφ' : ∀ u ∈ Ioc (0 : ℝ) 1, HasDerivWithinAt φ (φ' u) (Ioc 0 1) u := fun u hu ↦ by
    have hpos : 0 < 1 + k * u := by nlinarith [hu.1]
    have hlin : HasDerivAt (fun w : ℝ ↦ 1 + k * w) k u := by
      simpa using ((hasDerivAt_id' u).const_mul k).const_add 1
    change HasDerivWithinAt ((fun x : ℝ ↦ x ^ (1 / α)) ∘ fun w : ℝ ↦ 1 + k * w) (φ' u) _ u
    exact (((Real.hasDerivAt_rpow_const (p := 1 / α) (Or.inl hpos.ne')).comp u hlin).congr_deriv
      (by dsimp [φ']; ring)).hasDerivWithinAt
  have hinj : InjOn φ (Ioc 0 1) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
    have h1 := congrArg (fun z : ℝ ↦ z ^ α) heq; dsimp only [φ, ctsOuMixRateInvCDF] at h1
    rw [← Real.rpow_mul (by nlinarith [hu₁.1]), ← Real.rpow_mul (by nlinarith [hu₂.1]),
      one_div_mul_cancel hα0.ne', Real.rpow_one, Real.rpow_one] at h1
    exact mul_left_cancel₀ hk.ne' (by linarith)
  have himg : φ '' Ioc 0 1 = Ioc 1 (1 / a) := by
    ext v; simp only [mem_image, mem_Ioc]; refine ⟨?_, ?_⟩
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      refine ⟨Real.one_lt_rpow (by nlinarith) (by positivity), (Real.rpow_le_rpow (y := a ^ (-α))
        (by positivity) (by nlinarith) (by positivity)).trans_eq ?_⟩
      rw [← Real.rpow_mul ha0.le, show -α * (1 / α) = -1 by field_simp [hα0.ne'],
        Real.rpow_neg_one, one_div]
    · rintro ⟨hv1, hva⟩; have hv0 : 0 < v := zero_lt_one.trans hv1
      refine ⟨(v ^ α - 1) / k, ⟨div_pos (sub_pos.mpr (Real.one_lt_rpow hv1 hα0)) hk, ?_⟩, ?_⟩
      · rw [div_le_one hk]; have := (Real.rpow_le_rpow hv0.le hva hα0.le).trans_eq
          (by rw [one_div, Real.inv_rpow ha0.le, ← Real.rpow_neg ha0.le]); linarith
      · dsimp [φ, ctsOuMixRateInvCDF]; rw [mul_div_cancel₀ _ hk.ne', add_sub_cancel,
          ← Real.rpow_mul hv0.le, mul_one_div_cancel hα0.ne', Real.rpow_one]
  have hmap := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul
    (f := fun v ↦ ENNReal.ofReal (ctsOuMixRatePDF α a v)) measurableSet_Ioc hφ' hinj
  rw [himg] at hmap
  have hweight : EqOn (fun u ↦ ENNReal.ofReal |φ' u| * ENNReal.ofReal (ctsOuMixRatePDF α a (φ u)))
      1 (Ioc 0 1) := fun u hu ↦ by
    dsimp only [Pi.one_apply]; have hpos_u : 0 < 1 + k * u := by nlinarith [hu.1]
    have hφ'_pos : 0 < φ' u := by dsimp [φ']; positivity
    rw [abs_of_pos hφ'_pos, ← ENNReal.ofReal_mul hφ'_pos.le,
      ctsOuMixRatePDF_of_mem (Ioc_subset_Icc_self (himg ▸ mem_image_of_mem φ hu))]
    dsimp [φ', φ, ctsOuMixRateInvCDF, k]; rw [← Real.rpow_mul hpos_u.le]
    have hprod : k / α * (1 + k * u) ^ (1 / α - 1) * (α / k * (1 + k * u) ^ (1 / α * (α - 1))) =
        1 := by
      rw [show k / α * (1 + k * u) ^ (1 / α - 1) * (α / k * (1 + k * u) ^ (1 / α * (α - 1))) =
        (k / α * (α / k)) * ((1 + k * u) ^ (1 / α - 1) * (1 + k * u) ^ (1 / α * (α - 1))) by ring,
        ← Real.rpow_add hpos_u,
        show (1 / α - 1) + 1 / α * (α - 1) = 0 by field_simp [hα0.ne']; ring,
        Real.rpow_zero, mul_one]; field_simp [hk.ne', hα0.ne']
    dsimp [k] at hprod; rw [hprod, ENNReal.ofReal_one]
  have hunif : uniformMeasure 0 1 = (volume.restrict (Ioc (0 : ℝ) 1)).withDensity
      (fun u ↦ ENNReal.ofReal |φ' u| * ENNReal.ofReal (ctsOuMixRatePDF α a (φ u))) := by
    rw [withDensity_congr_ae ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ hweight)),
      withDensity_one, uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
  have hrhs : (volume.restrict (Ioc 1 (1 / a))).withDensity
      (fun v ↦ ENNReal.ofReal (ctsOuMixRatePDF α a v)) = ctsOuMixRateMeasure α a := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc, ← withDensity_indicator measurableSet_Icc,
      ctsOuMixRateMeasure]; refine withDensity_congr_ae (ae_of_all _ fun v ↦ ?_); dsimp only
    by_cases hv : v ∈ Icc 1 (1 / a)
    · rw [indicator_of_mem hv]
    · rw [indicator_of_notMem hv, ctsOuMixRatePDF_of_notMem hv, ENNReal.ofReal_zero]
  rw [hunif, hmap, hrhs]
/-- For $\alpha > 0$ and $0 < a < 1$, `ctsOuMixRateMeasure α a` is a probability measure. -/
theorem isProbabilityMeasure_ctsOuMixRateMeasure {α a : ℝ} (hα0 : 0 < α) (ha0 : 0 < a)
    (ha1 : a < 1) : IsProbabilityMeasure (ctsOuMixRateMeasure α a) := by
  rw [← map_ctsOuMixRateInvCDF_uniformMeasure hα0 ha0 ha1]
  have hm : Measurable (ctsOuMixRateInvCDF α a) := by unfold ctsOuMixRateInvCDF; fun_prop
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

/-- Repaired jump PDF $f_J(x)$ (`eq:fj:cts:ou`, including $e^{-\beta v x}$). -/
def ctsOuJumpPDF (α β a x : ℝ) : ℝ := if 0 < x then (α / (a ^ (-α) - 1)) * ∫ v in (1 : ℝ)..(1 / a),
  ((β * v) ^ (1 - α) * x ^ (-α) * Real.exp (-(β * v * x)) * v ^ (α - 1)) / Real.Gamma (1 - α) else 0
private lemma ctsOuJumpPDF_of_pos (α β a : ℝ) {x : ℝ} (hx : 0 < x) :
    ctsOuJumpPDF α β a x = (α / (a ^ (-α) - 1)) * ∫ v in (1 : ℝ)..(1 / a),
      ((β * v) ^ (1 - α) * x ^ (-α) * Real.exp (-(β * v * x)) * v ^ (α - 1)) /
        Real.Gamma (1 - α) := ite_eq_left hx
private lemma ctsOuJumpPDF_of_nonpos (α β a : ℝ) {x : ℝ} (hx : x ≤ 0) :
    ctsOuJumpPDF α β a x = 0 := ite_eq_right (not_lt.mpr hx)
/-- Probability measure on $\mathbb{R}$ with density `ctsOuJumpPDF α β a`. -/
def ctsOuJumpMeasure (α β a : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (ctsOuJumpPDF α β a x)

/-- Exact identification of `ctsOuJumpPDF α β a x` with `tsSubRemDensity₂ / ctsOuRemIntensity`. -/
theorem ctsOuJumpPDF_eq_tsSubRemDensity₂_div {α β c a : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hc : 0 < c) (ha0 : 0 < a) (ha1 : a < 1) (x : ℝ) :
    ctsOuJumpPDF α β a x =
      tsSubRemDensity₂ c α a (fun y ↦ Real.exp (-(β * y))) x / ctsOuRemIntensity α β c a := by
  by_cases hx : 0 < x
  · have hle : (1 : ℝ) ≤ 1 / a := (one_lt_one_div ha0 ha1).le
    have hΓ : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hden : a ^ (-α) - 1 ≠ 0 := (sub_pos.mpr (one_lt_rpow_neg_of_lt_one hα0 ha0 ha1)).ne'
    rw [ctsOuJumpPDF_of_pos _ _ _ hx, tsSubRemDensity₂_of_pos _ _ _ _ hx, ctsOuRemIntensity]
    have hint_congr : (∫ v in (1 : ℝ)..(1 / a),
          ((β * v) ^ (1 - α) * x ^ (-α) * Real.exp (-(β * v * x)) * v ^ (α - 1)) /
            Real.Gamma (1 - α)) = (β ^ (-α) / (Real.Gamma (1 - α) * x ^ (1 + α))) *
          ∫ v in (1 : ℝ)..(1 / a), β * x * Real.exp (-(β * v * x)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [Set.uIcc_of_le hle] at hv; have hv0 : 0 < v := zero_lt_one.trans_le hv.1
      have hv_pow : (β * v) ^ (1 - α) * v ^ (α - 1) = β * β ^ (-α) := by
        rw [Real.mul_rpow hβ.le hv0.le, mul_assoc, ← Real.rpow_add hv0,
          show (1 - α) + (α - 1) = 0 by ring, Real.rpow_zero, mul_one,
          show (1 - α : ℝ) = 1 + (-α) by ring, Real.rpow_add hβ, Real.rpow_one]
      have hx_pow : x / x ^ (1 + α) = x ^ (-α) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hx.le, mul_comm, ← Real.rpow_add_one hx.ne']
        congr 1; ring
      rw [show ((β * v) ^ (1 - α) * x ^ (-α) * Real.exp (-(β * v * x)) * v ^ (α - 1)) /
          Real.Gamma (1 - α) = (((β * v) ^ (1 - α) * v ^ (α - 1)) * x ^ (-α) *
            Real.exp (-(β * v * x))) / Real.Gamma (1 - α) by ring, hv_pow, ← hx_pow]; ring
    rw [hint_congr, ← exp_neg_mul_sub_eq_intervalIntegral β ha0.ne' x, Real.rpow_neg hβ.le,
      show 1 - a ^ α = a ^ α * (a ^ (-α) - 1) by
        rw [mul_sub, mul_one, ← Real.rpow_add ha0, add_neg_cancel, Real.rpow_zero]]
    field_simp [hden, hΓ, (Real.rpow_pos_of_pos ha0 α).ne', (Real.rpow_pos_of_pos hβ α).ne',
      hc.ne', hα0.ne', (Real.rpow_pos_of_pos hx (1 + α)).ne']
  · rw [ctsOuJumpPDF_of_nonpos _ _ _ (not_lt.mp hx),
      tsSubRemDensity₂_of_nonpos _ _ _ _ (not_lt.mp hx), zero_div]
private lemma ctsOuJumpMeasure_eq_and_lintegral {α β a : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (ha0 : 0 < a) (ha1 : a < 1) :
    (ctsOuMixRateMeasure α a).bind (fun v ↦ gammaMeasure (1 - α) (β * v)) = ctsOuJumpMeasure α β a ∧
      ∫⁻ x, ENNReal.ofReal (ctsOuJumpPDF α β a x) = 1 := by
  have := isProbabilityMeasure_ctsOuMixRateMeasure hα0 ha0 ha1
  have hle : (1 : ℝ) ≤ 1 / a := (one_lt_one_div ha0 ha1).le
  let f : ℝ → ℝ → ℝ≥0∞ := fun v x ↦ gammaPDF (1 - α) (β * v) x
  have hf_meas : Measurable f.uncurry := measurable_uncurry_gammaPDF.comp
    ((measurable_const.prodMk (measurable_const.mul measurable_fst)).prodMk measurable_snd)
  have hbind := Measure.bind_withDensity (ctsOuMixRateMeasure α a) volume hf_meas
  have hK_eq : (fun v ↦ volume.withDensity (f v)) = fun v ↦ gammaMeasure (1 - α) (β * v) := by
    ext v s _; rw [gammaMeasure_eq_withDensity_ofReal]; rfl
  have hwd : volume.withDensity (fun x ↦ ∫⁻ v, f v x ∂ctsOuMixRateMeasure α a) =
      ctsOuJumpMeasure α β a := by
    rw [ctsOuJumpMeasure]; refine withDensity_congr_ae ?_
    filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx_ne
    rcases lt_or_gt_of_ne hx_ne with hx_neg | hx_pos
    · rw [ctsOuJumpPDF_of_nonpos _ _ _ hx_neg.le, ENNReal.ofReal_zero]
      simp [f, gammaPDF_of_neg hx_neg]
    · have hfx : Measurable fun v ↦ f v x := hf_meas.comp (measurable_id.prodMk measurable_const)
      rw [ctsOuMixRateMeasure, lintegral_withDensity_eq_lintegral_mul _
        (measurable_ctsOuMixRatePDF α a).ennreal_ofReal hfx]
      let g : ℝ → ℝ := fun v ↦ (α / (a ^ (-α) - 1)) *
        (((β * v) ^ (1 - α) * x ^ (-α) * Real.exp (-(β * v * x)) * v ^ (α - 1)) /
          Real.Gamma (1 - α))
      have hc1 : ContinuousOn (fun v : ℝ ↦ (β * v) ^ (1 - α)) (Icc 1 (1 / a)) :=
        ContinuousOn.rpow_const (continuousOn_const.mul continuousOn_id) fun _ hv ↦
          Or.inl (mul_pos hβ (zero_lt_one.trans_le hv.1)).ne'
      have hc2 : ContinuousOn (fun v : ℝ ↦ v ^ (α - 1)) (Icc 1 (1 / a)) :=
        ContinuousOn.rpow_const continuousOn_id fun _ hv ↦ Or.inl (zero_lt_one.trans_le hv.1).ne'
      have hg_cont : ContinuousOn g (Icc 1 (1 / a)) := continuousOn_const.mul
        ((((hc1.mul continuousOn_const).mul (by fun_prop)).mul hc2).div_const _)
      let G : ℝ → ℝ := (Icc 1 (1 / a)).indicator g
      have hG_nn : ∀ v, 0 ≤ G v := fun v ↦ by
        dsimp [G, g]; by_cases hv : v ∈ Icc 1 (1 / a)
        · rw [indicator_of_mem hv]; have := zero_lt_one.trans_le hv.1
          have := sub_pos.mpr (one_lt_rpow_neg_of_lt_one hα0 ha0 ha1)
          have := Real.Gamma_pos_of_pos (by linarith : 0 < 1 - α); positivity
        · rw [indicator_of_notMem hv]
      have hcongr_v : ∀ v, ENNReal.ofReal (ctsOuMixRatePDF α a v) * f v x =
          ENNReal.ofReal (G v) := fun v ↦ by
        dsimp [f, G, g]; by_cases hv : v ∈ Icc 1 (1 / a)
        · rw [ctsOuMixRatePDF_of_mem hv, gammaPDF_of_nonneg hx_pos.le, ← ENNReal.ofReal_mul
            (ctsOuMixRatePDF_of_mem hv ▸ ctsOuMixRatePDF_nonneg hα0 ha0 ha1 v),
            indicator_of_mem hv, show (1 - α : ℝ) - 1 = -α by ring]; congr 1; ring
        · rw [ctsOuMixRatePDF_of_notMem hv, ENNReal.ofReal_zero, zero_mul,
            indicator_of_notMem hv, ENNReal.ofReal_zero]
      simp_rw [Pi.mul_apply, hcongr_v]
      rw [← ofReal_integral_eq_lintegral_ofReal
        (hg_cont.integrableOn_Icc.integrable_indicator measurableSet_Icc) (ae_of_all _ hG_nn),
        integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hle, intervalIntegral.integral_const_mul,
        ctsOuJumpPDF_of_pos _ _ _ hx_pos]
  refine ⟨by rwa [hK_eq, hwd] at hbind, ?_⟩
  have huniv := congrArg (fun μ : Measure ℝ ↦ μ univ) hwd
  rw [ctsOuJumpMeasure, withDensity_apply _ MeasurableSet.univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← lintegral_lintegral_swap hf_meas.aemeasurable] at huniv
  have hae1 : ∀ᵐ v ∂ctsOuMixRateMeasure α a, (∫⁻ x, f v x) = 1 := by
    rw [ae_iff]; refine measure_mono_null (t := (Icc 1 (1 / a))ᶜ) (fun v hv hv_mem ↦ hv ?_) ?_
    · have := isProbabilityMeasure_gammaMeasure (a := 1 - α) (r := β * v) (by linarith)
        (mul_pos hβ (zero_lt_one.trans_le hv_mem.1))
      have hm1 : gammaMeasure (1 - α) (β * v) univ = 1 := measure_univ
      rwa [← congrFun hK_eq v, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hm1
    · rw [ctsOuMixRateMeasure, withDensity_apply _ measurableSet_Icc.compl,
        setLIntegral_congr_fun measurableSet_Icc.compl fun _ hv ↦ by
          rw [ctsOuMixRatePDF_of_notMem hv, ENNReal.ofReal_zero], lintegral_zero]
  rw [lintegral_congr_ae hae1, lintegral_const, one_mul, measure_univ] at huniv; exact huniv.symm

/-- Gamma-mixture law of `ctsOuJumpMeasure` (Remark 1: shape $1-\alpha$, rate $\beta v$). -/
theorem ctsOuMixRateMeasure_bind_gammaMeasure {α β a : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (ha0 : 0 < a) (ha1 : a < 1) :
    (ctsOuMixRateMeasure α a).bind (fun v ↦ gammaMeasure (1 - α) (β * v)) =
      ctsOuJumpMeasure α β a := (ctsOuJumpMeasure_eq_and_lintegral hα0 hα1 hβ ha0 ha1).1
/-- Integrability and closed-form evaluation (`eq:lambda:ctsou`) of `tsSubRemIntensity`. -/
theorem tsSubRemIntensity_exp_eq_ctsOuRemIntensity {α β a : ℝ} (c : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (ha0 : 0 < a) (ha1 : a < 1) :
    IntegrableOn (tsSubRemDensity₂ c α a (fun x ↦ Real.exp (-(β * x)))) (Ioi 0) ∧
      tsSubRemIntensity c α a (fun x ↦ Real.exp (-(β * x))) = ctsOuRemIntensity α β c a := by
  let q : ℝ → ℝ := fun x ↦ Real.exp (-(β * x))
  have hΛ1 := ctsOuRemIntensity_pos hα0 hα1 hβ one_pos ha0 ha1
  have hJ_eq : ctsOuJumpPDF α β a =
      fun x ↦ tsSubRemDensity₂ 1 α a q x / ctsOuRemIntensity α β 1 a :=
    funext (ctsOuJumpPDF_eq_tsSubRemDensity₂_div hα0 hα1 hβ one_pos ha0 ha1)
  have hJ_meas : Measurable (ctsOuJumpPDF α β a) := by
    rw [hJ_eq, show tsSubRemDensity₂ 1 α a q = fun x ↦
      if 0 < x then 1 * a ^ α * (q x - q (x / a)) / x ^ (1 + α) else 0 from
      funext (tsSubRemDensity₂_def 1 α a q)]
    exact (Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const).div_const _
  have hJ_nn : ∀ x, 0 ≤ ctsOuJumpPDF α β a x := fun x ↦ hJ_eq ▸ div_nonneg
    (tsSubRemDensity₂_nonneg zero_le_one ha0 ha1.le (isOneSidedTemperingFunction_exp_neg_mul hβ) x)
    hΛ1.le
  have hl1 := (ctsOuJumpMeasure_eq_and_lintegral hα0 hα1 hβ ha0 ha1).2
  have hJ_int : Integrable (ctsOuJumpPDF α β a) := ⟨hJ_meas.aestronglyMeasurable,
    (lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (hJ_nn x)).trans_lt (hl1 ▸ ENNReal.one_lt_top)⟩
  have hJ_one : ∫ x in Ioi (0 : ℝ), ctsOuJumpPDF α β a x = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      ctsOuJumpPDF_of_nonpos _ _ _ (not_lt.mp hx)]
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hJ_nn) zero_le_one).mp
      ((ofReal_integral_eq_lintegral_ofReal hJ_int (ae_of_all _ hJ_nn)).trans
        (hl1.trans ENNReal.ofReal_one.symm))
  have hscale :
      tsSubRemDensity₂ c α a q = fun x ↦ ctsOuRemIntensity α β c a * ctsOuJumpPDF α β a x :=
    funext fun x ↦ by
      rw [hJ_eq, show ctsOuRemIntensity α β c a = c * ctsOuRemIntensity α β 1 a by
        simp only [ctsOuRemIntensity]; ring, mul_assoc, mul_div_cancel₀ _ hΛ1.ne',
        tsSubRemDensity₂_def, tsSubRemDensity₂_def]; split_ifs <;> ring
  refine ⟨hscale ▸ (hJ_int.const_mul _).integrableOn, ?_⟩
  exact (by rw [hscale, integral_const_mul, hJ_one, mul_one] :
    (∫ x in Ioi (0 : ℝ), tsSubRemDensity₂ c α a q x) = ctsOuRemIntensity α β c a)
/-- Identification of `tsSubRemJumpLaw` for $q(y) = e^{-\beta y}$ with `ctsOuJumpMeasure α β a`. -/
theorem tsSubRemJumpLaw_exp_eq_ctsOuJumpMeasure {α β c a : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hc : 0 < c) (ha0 : 0 < a) (ha1 : a < 1) :
    tsSubRemJumpLaw c α a (fun y ↦ Real.exp (-(β * y))) = ctsOuJumpMeasure α β a := by
  let q : ℝ → ℝ := fun y ↦ Real.exp (-(β * y))
  have hΛ_eq := (tsSubRemIntensity_exp_eq_ctsOuRemIntensity c hα0 hα1 hβ ha0 ha1).2
  have hΛ_pos : 0 < tsSubRemIntensity c α a q := hΛ_eq ▸ ctsOuRemIntensity_pos hα0 hα1 hβ hc ha0 ha1
  have hJ : @ite _ (0 < tsSubRemIntensity c α a q) (Classical.propDecidable _)
      (volume.withDensity fun x ↦
        ENNReal.ofReal (tsSubRemDensity₂ c α a q x / tsSubRemIntensity c α a q))
      (Measure.dirac 1) = ctsOuJumpMeasure α β a := by
    rw [ite_eq_left hΛ_pos, ctsOuJumpMeasure]; exact withDensity_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only [q]; rw [hΛ_eq, ctsOuJumpPDF_eq_tsSubRemDensity₂_div hα0 hα1 hβ hc ha0 ha1 x])
  exact hJ
private lemma isARemainder_ctsLaw_conv_compoundPoisson {α β c a : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hc : 0 ≤ c) (ha0 : 0 < a) (ha1 : a < 1) :
    IsARemainder (ctsLaw α β c) (ctsLaw α β (c * (1 - a ^ α)) ∗
      compoundPoissonMeasure (Real.toNNReal (ctsOuRemIntensity α β c a))
        (tsSubRemJumpLaw c α a (fun y ↦ Real.exp (-(β * y))))) a := by
  have hc1 := mul_nonneg hc (sub_nonneg.mpr (Real.rpow_le_one ha0.le ha1.le hα0.le))
  obtain ⟨hint2, hΛ⟩ := tsSubRemIntensity_exp_eq_ctsOuRemIntensity c hα0 hα1 hβ ha0 ha1
  have hrem := tsSubARemainder_eq_conv_compoundPoisson hc hα0.le hα1 ha0 ha1
    (isOneSidedTemperingFunction_exp_neg_mul hβ) (Or.inl hα0) hint2
  rwa [← ctsLaw_eq_tsSubLaw hα1 hβ hc, ← ctsLaw_eq_tsSubLaw hα1 hβ hc1, hΛ] at hrem

/-- **CTS-OU $a$-remainder factorization** (`prop:ctsou`, `eq:prop:ctsou`). -/
theorem prop_ctsou {α β c b t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hc : 0 ≤ c)
    (hb : 0 < b) (ht : 0 < t) :
    let a := Real.exp (-b * t)
    IsARemainder (ctsLaw α β c) (ctsLaw α β (c * (1 - a ^ α)) ∗
      compoundPoissonMeasure (Real.toNNReal (ctsOuRemIntensity α β c a))
        (tsSubRemJumpLaw c α a (fun y ↦ Real.exp (-(β * y))))) a :=
  isARemainder_ctsLaw_conv_compoundPoisson hα0 hα1 hβ hc (Real.exp_pos _)
    (Real.exp_lt_one_iff.mpr (by nlinarith))
/-- **CTS-OU transition measure** (`eq:prop:ctsou`) via `ctsOuJumpMeasure`. -/
theorem prop_ctsou_transition {α β c b t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hc : 0 ≤ c) (hb : 0 < b) (ht : 0 < t) (x₀ : ℝ) :
    let a := Real.exp (-b * t)
    let μZ := ctsLaw α β (c * (1 - a ^ α)) ∗
      compoundPoissonMeasure (Real.toNNReal (ctsOuRemIntensity α β c a)) (ctsOuJumpMeasure α β a)
    IsARemainder (ctsLaw α β c) μZ a ∧ ouTransitionMeasure μZ b t x₀ =
      ouTransitionMeasure (ctsLaw α β (c * (1 - a ^ α)) ∗
        compoundPoissonMeasure (Real.toNNReal (ctsOuRemIntensity α β c a))
          (tsSubRemJumpLaw c α a (fun y ↦ Real.exp (-(β * y))))) b t x₀ := by
  intro a μZ; have hcp_eq : compoundPoissonMeasure (Real.toNNReal (ctsOuRemIntensity α β c a))
      (ctsOuJumpMeasure α β a) = compoundPoissonMeasure (Real.toNNReal (ctsOuRemIntensity α β c a))
        (tsSubRemJumpLaw c α a (fun y ↦ Real.exp (-(β * y)))) := by
    rcases hc.eq_or_lt with rfl | hc_pos
    · simp [ctsOuRemIntensity]
    · rw [tsSubRemJumpLaw_exp_eq_ctsOuJumpMeasure hα0 hα1 hβ hc_pos (Real.exp_pos _)
        (Real.exp_lt_one_iff.mpr (by nlinarith))]
  exact ⟨by dsimp [μZ]; rw [hcp_eq]; exact prop_ctsou hα0 hα1 hβ hc hb ht,
    by dsimp [μZ]; rw [hcp_eq]⟩
/-- At $\alpha = 0$ ($\Gamma$-OU case), the $e^{-b t}$-remainder reduces to compound Poisson. -/
theorem prop_ctsou_alpha_zero {β c b t : ℝ} (hβ : 0 < β) (hc : 0 ≤ c) (hb : 0 < b) (ht : 0 < t) :
    let a := Real.exp (-b * t)
    IsARemainder (ctsLaw 0 β c) (compoundPoissonMeasure (Real.toNNReal (c * b * t))
      (tsSubRemJumpLaw c 0 a (fun y ↦ Real.exp (-(β * y))))) a := by
  intro a; have ha0 : 0 < a := Real.exp_pos _
  have ha1 : a < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hq := isOneSidedTemperingFunction_exp_neg_mul hβ
  have hint0 := integrableOn_tsSubRemDensity₂_alpha_zero (c := c) ha0 ha1 hq
    (tendsto_exp_neg_mul_zero_right β)
  have := tsSubRemJumpLaw_isProbabilityMeasure hc ha0 ha1.le hq hint0
  have hrem := tsSubARemainder_eq_conv_compoundPoisson hc le_rfl zero_lt_one ha0 ha1 hq
    (Or.inr (integrableOn_exp_neg_mul_div_rpow_Ici 0 hβ)) hint0
  rwa [← ctsLaw_eq_tsSubLaw zero_lt_one hβ hc, Real.rpow_zero, sub_self, mul_zero,
    ← ctsLaw_eq_tsSubLaw zero_lt_one hβ le_rfl, ctsLaw_zero_right, Measure.dirac_zero_conv,
    tsSubRemIntensity_exp_alpha_zero hβ hb ht] at hrem

end CTSBridgeAndJumpLaw

section Section4Errata

/-- Verbatim printed integrand of `eq:fj:cts:ou` (omitting $e^{-\beta v x}$). -/
def printedCtsOuJumpPDF (α β a x : ℝ) : ℝ := if 0 < x then (α / (a ^ (-α) - 1)) *
  ∫ v in (1 : ℝ)..(1 / a), ((β * v) ^ (1 - α) * x ^ (-α) * v ^ (α - 1)) / Real.Gamma (1 - α) else 0
private lemma printedCtsOuJumpPDF_of_pos {α β a x : ℝ} (hβ : 0 < β) (ha0 : 0 < a) (ha1 : a < 1)
    (hx : 0 < x) : printedCtsOuJumpPDF α β a x =
      ((α * β ^ (1 - α) * (1 / a - 1)) / ((a ^ (-α) - 1) * Real.Gamma (1 - α))) * x ^ (-α) := by
  have hle : (1 : ℝ) ≤ 1 / a := (one_lt_one_div ha0 ha1).le
  rw [printedCtsOuJumpPDF, ite_eq_left hx]
  have hcongr : ∀ v ∈ Set.uIcc (1 : ℝ) (1 / a),
      ((β * v) ^ (1 - α) * x ^ (-α) * v ^ (α - 1)) / Real.Gamma (1 - α) =
        (β ^ (1 - α) * x ^ (-α)) / Real.Gamma (1 - α) := fun v hv ↦ by
    rw [Set.uIcc_of_le hle] at hv; have hv0 : 0 < v := zero_lt_one.trans_le hv.1
    rw [Real.mul_rpow hβ.le hv0.le, show β ^ (1 - α) * v ^ (1 - α) * x ^ (-α) * v ^ (α - 1) =
      β ^ (1 - α) * (v ^ (1 - α) * v ^ (α - 1)) * x ^ (-α) by ring, ← Real.rpow_add hv0,
      show (1 - α) + (α - 1) = 0 by ring, Real.rpow_zero, mul_one]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
  simp only [div_eq_mul_inv, mul_inv]; ring
/-- **Erratum 4a** (`eq:fj:cts:ou`): `printedCtsOuJumpPDF (1/2) 1 (1/2)` fails integrability. -/
theorem not_integrableOn_printedCtsOuJumpPDF :
    ¬ IntegrableOn (printedCtsOuJumpPDF (1 / 2) 1 (1 / 2)) (Ioi 0) := by
  intro hint; let C : ℝ := ((1 / 2 : ℝ) * (1 : ℝ) ^ (1 - (1 / 2 : ℝ)) * (1 / (1 / 2 : ℝ) - 1)) /
    (((1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) - 1) * Real.Gamma (1 - 1 / 2))
  have := sub_pos.mpr (one_lt_rpow_neg_of_lt_one (α := 1 / 2) (a := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num))
  have := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 2)
  have hC : 0 < C := by dsimp [C]; positivity
  have hint1 : IntegrableOn (fun x : ℝ ↦ C * x ^ (-(1 / 2 : ℝ))) (Ioi 1) :=
    (hint.mono_set (Ioi_subset_Ioi zero_le_one)).congr_fun (fun x (hx : 1 < x) ↦
      printedCtsOuJumpPDF_of_pos one_pos (by norm_num) (by norm_num) (zero_lt_one.trans hx))
      measurableSet_Ioi
  linarith [(integrableOn_Ioi_rpow_iff one_pos).mp
    ((hint1.const_mul C⁻¹).congr (ae_of_all _ fun _ ↦ inv_mul_cancel_left₀ hC.ne' _))]

/-- **Erratum 4b** (`prop:ctsou` proof, line 965): lower limit $0$ disagrees at $(1, 1/2, 1)$. -/
theorem printedCtsOuExpDiff_ne :
    Real.exp (-(1 * (1 : ℝ))) - Real.exp (-(1 * ((1 : ℝ) / (1 / 2)))) ≠
      ∫ v in (0 : ℝ)..(1 / (1 / 2 : ℝ)), 1 * (1 : ℝ) * Real.exp (-(1 * v * 1)) := by
  have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) (1 / (1 / 2 : ℝ)), HasDerivAt
      (fun w : ℝ ↦ (-1 : ℝ) * Real.exp ((-1 : ℝ) * w)) (1 * (1 : ℝ) * Real.exp (-(1 * v * 1))) v :=
    fun v _ ↦ (((hasDerivAt_id' v).const_mul (-1 : ℝ)).exp.const_mul (-1 : ℝ)).congr_deriv
      (by rw [show (-1 : ℝ) * v = -(1 * v * 1) by ring]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun v : ℝ ↦ _).intervalIntegrable _ _),
    show (-1 : ℝ) * (1 / (1 / 2 : ℝ)) = -2 by norm_num, mul_zero]
  norm_num; linarith [Real.exp_lt_one_iff.mpr (show (-1 : ℝ) < 0 by norm_num)]

/-- Verbatim printed second integral in line 972 of the proof of `prop:ctsou`. -/
def printedCtsOuSecondIntegral (α β a x : ℝ) : ℝ := (α / (a ^ (-α) - 1)) *
  ∫ v in (1 : ℝ)..a, ((β * v) ^ (1 - α) * x ^ (1 - α) * v ^ (α - 1)) / Real.Gamma (1 - α)
/-- **Erratum 4c** (`prop:ctsou` proof, line 972): disagrees at $(1/2, 1, 1/2, 1)$. -/
theorem printedCtsOuSecondIntegral_ne :
    ctsOuJumpPDF (1 / 2) 1 (1 / 2) 1 ≠ printedCtsOuSecondIntegral (1 / 2) 1 (1 / 2) 1 := by
  have hpos : 0 < ctsOuJumpPDF (1 / 2) 1 (1 / 2) 1 := by
    rw [ctsOuJumpPDF_eq_tsSubRemDensity₂_div (c := 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) 1, tsSubRemDensity₂_of_pos _ _ _ _ one_pos]
    have := ctsOuRemIntensity_pos (α := 1 / 2) (β := 1) (c := 1) (a := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have := sub_pos.mpr (Real.exp_lt_exp.mpr
      (by norm_num : -(1 * (1 / (1 / 2 : ℝ))) < -(1 * (1 : ℝ)))); positivity
  have hneg : printedCtsOuSecondIntegral (1 / 2) 1 (1 / 2) 1 < 0 := by
    rw [printedCtsOuSecondIntegral]
    have := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 2)
    have := sub_pos.mpr (one_lt_rpow_neg_of_lt_one (α := 1 / 2) (a := 1 / 2) (by norm_num)
      (by norm_num) (by norm_num))
    have hcongr : ∀ v ∈ Set.uIcc (1 : ℝ) (1 / 2),
        ((1 * v) ^ (1 - (1 / 2 : ℝ)) * (1 : ℝ) ^ (1 - (1 / 2 : ℝ)) * v ^ ((1 / 2 : ℝ) - 1)) /
          Real.Gamma (1 - 1 / 2) = 1 / Real.Gamma (1 - 1 / 2) := fun v hv ↦ by
      rw [Set.uIcc_of_ge (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hv
      rw [one_mul, Real.one_rpow, mul_one, ← Real.rpow_add (lt_of_lt_of_le (by norm_num) hv.1),
        show (1 - (1 / 2 : ℝ)) + ((1 / 2 : ℝ) - 1) = 0 by ring, Real.rpow_zero]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (by positivity)
      (mul_neg_of_neg_of_pos (by norm_num) (by positivity))
  exact ne_of_gt (hneg.trans hpos)
/-- Verbatim printed inverse-CDF formula in `eq:mix:law:ctsou` and `alg:ctsou` step 7. -/
def printedCtsOuMixRateInvCDF (α a u : ℝ) : ℝ := (1 + ((a ^ (-α) - 1) * u) / α) ^ (1 / α)
/-- **Erratum 4d** (`eq:mix:law:ctsou` & `alg:ctsou`): assigns positive mass to $(1/a, \infty)$. -/
theorem map_printedCtsOuMixRateInvCDF_ne {α a : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ha0 : 0 < a)
    (ha1 : a < 1) :
    (uniformMeasure 0 1).map (printedCtsOuMixRateInvCDF α a) ≠ ctsOuMixRateMeasure α a := by
  intro heq; have hk : 0 < a ^ (-α) - 1 := sub_pos.mpr (one_lt_rpow_neg_of_lt_one hα0 ha0 ha1)
  have hmeas : Measurable (printedCtsOuMixRateInvCDF α a) := by
    unfold printedCtsOuMixRateInvCDF; fun_prop
  have hrhs : ctsOuMixRateMeasure α a (Ioi (1 / a)) = 0 := by
    rw [ctsOuMixRateMeasure, withDensity_apply _ measurableSet_Ioi,
      setLIntegral_congr_fun measurableSet_Ioi fun _ hv ↦ by
        rw [ctsOuMixRatePDF_of_notMem fun h ↦ hv.not_ge h.2, ENNReal.ofReal_zero], lintegral_zero]
  have hsub : Ioc α 1 ⊆ printedCtsOuMixRateInvCDF α a ⁻¹' Ioi (1 / a) := fun u hu ↦ by
    simp only [mem_preimage, mem_Ioi, printedCtsOuMixRateInvCDF]
    have hgt : a ^ (-α) < 1 + ((a ^ (-α) - 1) * u) / α := by
      have := lt_mul_of_one_lt_right hk ((one_lt_div hα0).mpr hu.1)
      linarith [show ((a ^ (-α) - 1) * u) / α = (a ^ (-α) - 1) * (u / α) by ring]
    exact (by rw [← Real.rpow_mul ha0.le, show -α * (1 / α) = -1 by field_simp [hα0.ne'],
      Real.rpow_neg_one, one_div] : 1 / a = (a ^ (-α)) ^ (1 / α)).trans_lt
      (Real.rpow_lt_rpow (Real.rpow_nonneg ha0.le _) hgt (by positivity))
  have hlhs : 0 < ((uniformMeasure 0 1).map (printedCtsOuMixRateInvCDF α a)) (Ioi (1 / a)) := by
    rw [Measure.map_apply hmeas measurableSet_Ioi]; refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [uniformMeasure_apply, inter_eq_self_of_subset_left (Ioc_subset_Ioc_left hα0.le),
      Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, inv_one, one_mul, ENNReal.ofReal_pos]; linarith
  exact hlhs.ne' ((congrArg (fun μ : Measure ℝ ↦ μ (Ioi (1 / a))) heq).trans hrhs)

end Section4Errata

section AlgorithmAndCumulants

/-- Exact single-step innovation measure of `alg:ctsou` (Section 6.1). -/
def ctsOuStepInnovation (α β c a : ℝ) : Measure ℝ :=
  ctsLaw α β (c * (1 - a ^ α)) ∗ compoundPoissonMeasure (Real.toNNReal (ctsOuRemIntensity α β c a))
    (((uniformMeasure 0 1).map (ctsOuMixRateInvCDF α a)).bind fun v ↦ gammaMeasure (1 - α) (β * v))
/-- `ctsOuStepInnovation α β c a` is the exact $a$-remainder of `ctsLaw α β c`. -/
theorem isARemainder_ctsOuStepInnovation {α β c a : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hc : 0 ≤ c) (ha0 : 0 < a) (ha1 : a < 1) :
    IsARemainder (ctsLaw α β c) (ctsOuStepInnovation α β c a) a := by
  rw [ctsOuStepInnovation, map_ctsOuMixRateInvCDF_uniformMeasure hα0 ha0 ha1,
    ctsOuMixRateMeasure_bind_gammaMeasure hα0 hα1 hβ ha0 ha1]
  have hbase := isARemainder_ctsLaw_conv_compoundPoisson hα0 hα1 hβ hc ha0 ha1
  rcases hc.eq_or_lt with rfl | hc_pos
  · simpa [ctsOuRemIntensity] using hbase
  · rwa [tsSubRemJumpLaw_exp_eq_ctsOuJumpMeasure hα0 hα1 hβ hc_pos ha0 ha1] at hbase
/-- Multi-step discrete-time CTS-OU skeleton measure recursion (`alg:ctsou`, Section 6.1). -/
def ctsOuRecursion (α β c b : ℝ) (μ₀ : Measure ℝ) (t : ℕ → ℝ) : ℕ → Measure ℝ :=
  ouRecursion μ₀ b t fun m ↦ ctsOuStepInnovation α β c (Real.exp (-b * (t (m + 1) - t m)))
/-- **Exactness and stationarity of `alg:ctsou`** (Section 6.1). -/
theorem ctsOuRecursion_stationary_and_transition {α β c b : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hc : 0 ≤ c) (hb : 0 < b) {t : ℕ → ℝ} (ht : ∀ m : ℕ, t m < t (m + 1)) :
    ∀ m : ℕ, ∃ μZm : Measure ℝ,
      IsARemainder (ctsLaw α β c) μZm (Real.exp (-b * (t m - t 0))) ∧
      ctsOuRecursion α β c b (ctsLaw α β c) t m = ctsLaw α β c ∧
      ∀ x₀ : ℝ, ctsOuRecursion α β c b (Measure.dirac x₀) t m =
        ouTransitionMeasure μZm b (t m - t 0) x₀ :=
  ouRecursion_isARemainder inferInstance fun m ↦
    isARemainder_ctsOuStepInnovation hα0 hα1 hβ hc (Real.exp_pos _)
      (Real.exp_lt_one_iff.mpr (by nlinarith [ht m]))
private lemma zero_mem_interior_integrableExpSet_of_isARemainder {μX μZ : Measure ℝ} {a : ℝ}
    (hrem : IsARemainder μX μZ a) (hX : (0 : ℝ) ∈ interior (integrableExpSet id μX)) :
    (0 : ℝ) ∈ interior (integrableExpSet id μZ) := by
  let := hrem.isProbabilityMeasure; let := hrem.isProbabilityMeasure_remainder
  let μ₁ : Measure ℝ := μX.map (a * ·)
  let : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_mul a).aemeasurable).mpr inferInstance
  refine interior_mono (fun r hr ↦ ?_) hX
  simp only [integrableExpSet, mem_ofPred_eq, id_eq] at hr ⊢; rw [hrem.eq_conv] at hr
  have hlt : ∫⁻ z, ENNReal.ofReal (Real.exp (r * z)) ∂(μ₁ ∗ μZ) < ∞ :=
    (lintegral_congr fun _ ↦ (Real.eNorm_eq_ofReal (Real.exp_pos _).le).symm).trans_lt hr.2
  rw [Measure.conv, lintegral_map (by fun_prop)
      (by fun_prop : Measurable fun x : ℝ × ℝ ↦ x.1 + x.2),
    show (fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (r * (p.1 + p.2)))) = fun p : ℝ × ℝ ↦
      ENNReal.ofReal (Real.exp (r * p.1)) * ENNReal.ofReal (Real.exp (r * p.2)) from
      funext fun ⟨_, _⟩ ↦ by rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le],
    lintegral_prod_mul (f := fun x ↦ ENNReal.ofReal (Real.exp (r * x)))
      (g := fun y ↦ ENNReal.ofReal (Real.exp (r * y))) (by fun_prop) (by fun_prop)] at hlt
  have hc1_ne : ∫⁻ x, ENNReal.ofReal (Real.exp (r * x)) ∂μ₁ ≠ 0 := fun h0 ↦ by
    have hfalse : ∀ᵐ _ ∂μ₁, False := by
      filter_upwards [(lintegral_eq_zero_iff (by fun_prop)).mp h0] with x hx
      exact (ENNReal.ofReal_pos.mpr (Real.exp_pos (r * x))).ne' hx
    exact one_ne_zero ((measure_univ (μ := μ₁)).symm.trans (by simpa using ae_iff.mp hfalse))
  have hc2_lt : ∫⁻ y, ENNReal.ofReal (Real.exp (r * y)) ∂μZ < ∞ := by
    by_contra htop; rw [not_lt_top_iff] at htop; rw [htop, ENNReal.mul_top hc1_ne] at hlt
    exact lt_irrefl _ hlt
  exact ⟨by fun_prop,
    (lintegral_congr fun _ ↦ Real.eNorm_eq_ofReal (Real.exp_pos _).le).trans_lt hc2_lt⟩
/-- **CTS-OU transition cumulants** (`eq:cumulants:ctsou`, Section 7.1). -/
theorem cumulant_id_ctsOuTransition {α β c b Δt : ℝ} (hα1 : α < 1) (hβ : 0 < β) (hc : 0 ≤ c)
    {μZ : Measure ℝ} (hrem : IsARemainder (ctsLaw α β c) μZ (Real.exp (-b * Δt)))
    (x₀ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    cumulant id k (ouTransitionMeasure μZ b Δt x₀) =
      (if k = 1 then x₀ * Real.exp (-b * Δt) else 0) +
        c * β ^ (α - k) * Real.Gamma (k - α) * (1 - Real.exp (-(k : ℝ) * b * Δt)) := by
  have hX := zero_mem_interior_integrableExpSet_ctsLaw hα1 hβ hc
  have hZ := zero_mem_interior_integrableExpSet_of_isARemainder hrem hX
  rcases hk.eq_or_lt with rfl | hk2
  · rw [ite_eq_left rfl, cumulant_id_ouTransitionMeasure_stat_one hrem hX hZ,
      cumulant_id_ctsLaw hα1 hβ hc le_rfl, Nat.cast_one, neg_one_mul]
  · rw [ite_eq_right (by omega), zero_add,
      cumulant_id_ouTransitionMeasure_stat_of_two_le hrem hX hZ hk2]
    rw [cumulant_id_ctsLaw hα1 hβ hc hk]
/-- **Closed-form IG-OU cumulants** (`(b, c, β) = (10, 0.8, 1.4)`, `x₀ = 0`, `α = 1/2`). -/
theorem cumulant_ctsOu_ig_closed_form {Δt : ℝ} (hΔt : 0 < Δt) :
    let P := ouTransitionMeasure (ctsOuStepInnovation (1 / 2) 1.4 0.8 (Real.exp (-10 * Δt))) 10 Δt 0
    cumulant id 1 P = (4 / 5) * Real.sqrt (5 * Real.pi / 7) * (1 - Real.exp (-10 * Δt)) ∧
      cumulant id 2 P = (2 / 7) * Real.sqrt (5 * Real.pi / 7) * (1 - Real.exp (-20 * Δt)) ∧
      cumulant id 3 P = (15 / 49) * Real.sqrt (5 * Real.pi / 7) * (1 - Real.exp (-30 * Δt)) ∧
      cumulant id 4 P = (375 / 686) * Real.sqrt (5 * Real.pi / 7) * (1 - Real.exp (-40 * Δt)) := by
  intro P; have hrem := isARemainder_ctsOuStepInnovation (α := 1 / 2) (β := 1.4) (c := 0.8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Real.exp_pos _)
    (Real.exp_lt_one_iff.mpr (by linarith : -10 * Δt < 0))
  have hrpow_half : (1.4 : ℝ) ^ (-(1 / 2 : ℝ)) = Real.sqrt (5 / 7) := by
    rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num),
      show (1.4 : ℝ)⁻¹ = 5 / 7 by norm_num, Real.sqrt_eq_rpow]
  have hsq : Real.sqrt (5 / 7) * Real.sqrt Real.pi = Real.sqrt (5 * Real.pi / 7) := by
    rw [← Real.sqrt_mul (by norm_num), show (5 / 7 : ℝ) * Real.pi = 5 * Real.pi / 7 by ring]
  have hrpow_k (m : ℕ) : (1.4 : ℝ) ^ ((1 / 2 : ℝ) - ((m + 1 : ℕ) : ℝ)) =
      (5 / 7 : ℝ) ^ m * Real.sqrt (5 / 7) := by
    rw [show (1 / 2 : ℝ) - ((m + 1 : ℕ) : ℝ) = -(m : ℝ) + (-(1 / 2 : ℝ)) by push_cast; ring,
      Real.rpow_add (by norm_num), hrpow_half, Real.rpow_neg (by norm_num), Real.rpow_natCast,
      ← inv_pow, show (1.4 : ℝ)⁻¹ = 5 / 7 by norm_num]
  have hstep (m : ℕ) (g coef e : ℝ)
      (hG : Real.Gamma ((m + 1 : ℕ) - (1 / 2 : ℝ)) = g * Real.sqrt Real.pi)
      (hc : 0.8 * (5 / 7 : ℝ) ^ m * g = coef := by norm_num)
      (he : -((m + 1 : ℕ) : ℝ) * 10 = e := by norm_num) :
      cumulant id (m + 1) P = coef * Real.sqrt (5 * Real.pi / 7) * (1 - Real.exp (e * Δt)) := by
    dsimp only [P]
    rw [cumulant_id_ctsOuTransition (by norm_num) (by norm_num) (by norm_num) hrem 0 (by omega),
      show (if m + 1 = 1 then 0 * Real.exp (-10 * Δt) else 0) = 0 by split_ifs <;> simp, zero_add,
      hG, hrpow_k m, he, ← hc, ← hsq]; ring
  exact ⟨hstep 0 1 (4 / 5) (-10) (by norm_num [Real.Gamma_one_half_eq]),
    hstep 1 (1 / 2) (2 / 7) (-20) (by
      rw [show ((1 + 1 : ℕ) : ℝ) - 1 / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]),
    hstep 2 (3 / 4) (15 / 49) (-30) (by
      rw [show ((2 + 1 : ℕ) : ℝ) - 1 / 2 = (1 / 2 + 1) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]; ring),
    hstep 3 (15 / 8) (375 / 686) (-40) (by
      rw [show ((3 + 1 : ℕ) : ℝ) - 1 / 2 = ((1 / 2 + 1) + 1) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num),
        Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring)⟩
private lemma ig_approx (c target tol e Δt x : ℝ) (n k : ℕ)
    (he : e * Δt = -((k : ℝ) * x) := by norm_num) (hc : 0 < c := by norm_num)
    (hx0 : 0 < x := by norm_num) (hx1 : x ≤ 1 := by norm_num)
    (hn : 2 ≤ n := by decide) (hk : k ≠ 0 := by decide)
    (hlo : target - tol < c * (149799 / 100000) * (1 -
      ((∑ m ∈ Finset.range n, x ^ m / m.factorial)⁻¹) ^ k) := by norm_num [Finset.sum_range_succ])
    (hhi : c * (149800 / 100000) * (1 - (((∑ m ∈ Finset.range n, x ^ m / m.factorial) +
      x ^ n * (n + 1) / (n.factorial * n))⁻¹) ^ k) < target + tol := by
        norm_num [Finset.sum_range_succ]) :
    |c * Real.sqrt (5 * Real.pi / 7) * (1 - Real.exp (e * Δt)) - target| < tol := by
  let S : ℝ := ∑ m ∈ Finset.range n, x ^ m / m.factorial
  let elo : ℝ := (S + x ^ n * (n + 1) / (n.factorial * n))⁻¹; let ehi : ℝ := S⁻¹
  have hS1 : 1 < S := by
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
    dsimp [S]; rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have : 0 ≤ ∑ m ∈ Finset.range j, x ^ (m + 1 + 1) / (m + 1 + 1).factorial :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]; linarith
  have he0 : 0 ≤ elo := by have := zero_lt_one.trans hS1; dsimp [elo]; positivity
  have he1 : ehi < 1 := inv_lt_one_of_one_lt₀ hS1
  have he_lo : elo ≤ Real.exp (-x) :=
    Real.exp_neg x ▸ inv_anti₀ (Real.exp_pos x) (Real.exp_bound' hx0.le hx1 (by omega))
  have he_hi : Real.exp (-x) ≤ ehi := Real.exp_neg x ▸
    inv_anti₀ (zero_lt_one.trans hS1) (Real.sum_le_exp_of_nonneg hx0.le n)
  have hsq_lo : (149799 / 100000 : ℝ) < Real.sqrt (5 * Real.pi / 7) :=
    (Real.lt_sqrt (by norm_num)).mpr (by linarith [Real.pi_gt_d6])
  have hsq_hi : Real.sqrt (5 * Real.pi / 7) < 149800 / 100000 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith [Real.pi_lt_d6])
  rw [he, show -((k : ℝ) * x) = (k : ℝ) * (-x) by ring, Real.exp_nat_mul]
  have h1 := sub_le_sub_left (pow_le_pow_left₀ (he0.trans he_lo) he_hi k) 1
  have h2 := sub_le_sub_left (pow_le_pow_left₀ he0 he_lo k) 1
  have hpos := sub_pos.mpr (pow_lt_one₀ (he0.trans (he_lo.trans he_hi)) he1 hk)
  have hlow := (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hsq_lo hc) hpos).trans_le
    (mul_le_mul_of_nonneg_left h1 (mul_nonneg hc.le (by linarith)))
  have hhigh := (mul_le_mul_of_nonneg_left h2 (mul_nonneg hc.le (by linarith))).trans_lt
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hsq_hi hc) (lt_of_lt_of_le hpos (h1.trans h2)))
  exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
/-- **Benchmark verification for `Tables/cts_ou_1_365.tex`** (`Δt = 1/365`, `α = 0.5`). -/
theorem cumulant_ctsOu_table_1_365 :
    let P := ouTransitionMeasure
      (ctsOuStepInnovation (1 / 2) 1.4 0.8 (Real.exp (-10 * (1 / 365)))) 10 (1 / 365) 0
    |cumulant id 1 P - 3.24e-2| < 5e-5 ∧ |cumulant id 2 P - 2.28e-2| < 5e-5 ∧
      |cumulant id 3 P - 3.62e-2| < 5e-5 ∧ |cumulant id 4 P - 8.50e-2| < 5e-5 := by
  intro P; obtain ⟨h1, h2, h3, h4⟩ := cumulant_ctsOu_ig_closed_form (Δt := 1 / 365) (by norm_num)
  exact ⟨by dsimp [P]; rw [h1]; exact ig_approx (4 / 5) 3.24e-2 5e-5 (-10) (1 / 365) (2 / 73) 5 1,
    by dsimp [P]; rw [h2]; exact ig_approx (2 / 7) 2.28e-2 5e-5 (-20) (1 / 365) (2 / 73) 5 2,
    by dsimp [P]; rw [h3]; exact ig_approx (15 / 49) 3.62e-2 5e-5 (-30) (1 / 365) (2 / 73) 5 3,
    by dsimp [P]; rw [h4]; exact ig_approx (375 / 686) 8.50e-2 5e-5 (-40) (1 / 365) (2 / 73) 5 4⟩
/-- **Benchmark verification for `Tables/cts_ou_30_365.tex`** (`Δt = 30/365`, `α = 0.5`). -/
theorem cumulant_ctsOu_table_30_365 :
    let P := ouTransitionMeasure
      (ctsOuStepInnovation (1 / 2) 1.4 0.8 (Real.exp (-10 * (30 / 365)))) 10 (30 / 365) 0
    |cumulant id 1 P - 6.72e-1| < 5e-4 ∧ |cumulant id 2 P - 3.45e-1| < 5e-4 ∧
      |cumulant id 3 P - 4.20e-1| < 5e-4 ∧ |cumulant id 4 P - 7.88e-1| < 5e-4 := by
  intro P; obtain ⟨h1, h2, h3, h4⟩ := cumulant_ctsOu_ig_closed_form (Δt := 30 / 365) (by norm_num)
  exact ⟨by dsimp [P]; rw [h1]; exact ig_approx (4 / 5) 6.72e-1 5e-4 (-10) (30 / 365) (60 / 73) 7 1,
    by dsimp [P]; rw [h2]; exact ig_approx (2 / 7) 3.45e-1 5e-4 (-20) (30 / 365) (60 / 73) 7 2,
    by dsimp [P]; rw [h3]; exact ig_approx (15 / 49) 4.20e-1 5e-4 (-30) (30 / 365) (60 / 73) 7 3,
    by dsimp [P]; rw [h4]; exact ig_approx (375 / 686) 7.88e-1 5e-4 (-40) (30 / 365) (60 / 73) 7 4⟩
/-- **First-order small-$\Delta t$ intensity asymptotic** (`sec:num:exp`, line 1667): for
$\alpha \ne 0$, $\Lambda_{e^{-b \Delta t}} = c\,\Gamma(1 - \alpha)\,b\,\beta^\alpha\,\Delta t +
o(\Delta t)$ as $\Delta t \to 0^+$. -/
theorem tendsto_ctsOuRemIntensity_div_dt {α β c b : ℝ} (hα : α ≠ 0) :
    Tendsto (fun dt : ℝ ↦ ctsOuRemIntensity α β c (Real.exp (-b * dt)) / dt) (𝓝[>] 0)
      (𝓝 (c * Real.Gamma (1 - α) * b * β ^ α)) := by
  have hd : HasDerivAt (fun dt : ℝ ↦ 1 - Real.exp (-(α * b) * dt)) (α * b) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul (-(α * b))).exp).const_sub 1
  have hsl : Tendsto (fun dt : ℝ ↦ (1 - (Real.exp (-b * dt)) ^ α) / dt) (𝓝[>] 0) (𝓝 (α * b)) :=
    hd.tendsto_slope_zero_right.congr fun dt ↦ by
      simp only [zero_add, mul_zero, Real.exp_zero, sub_self, sub_zero, smul_eq_mul, div_eq_inv_mul]
      rw [← Real.exp_mul, show (-b * dt) * α = -(α * b) * dt by ring]
  refine ((hsl.const_mul (c * Real.Gamma (1 - α) * (β ^ α / α))).congr fun dt ↦ ?_).trans ?_
  · rw [ctsOuRemIntensity]; ring
  · rw [show c * Real.Gamma (1 - α) * (β ^ α / α) * (α * b) =
      c * Real.Gamma (1 - α) * b * β ^ α by field_simp [hα]]

end AlgorithmAndCumulants

end Papers.arxiv_2011_09147

end
