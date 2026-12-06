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

public import Papers.arxiv_2011_09147.CTSOU
public import Papers.arxiv_2011_09147.LawranceIdentity
public import Papers.arxiv_2011_09147.OUCTS
public import Papers.arxiv_2011_09147.TemperedStableLaws

import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# OU-CTS Simulation Algorithm (`alg:ou`) and 3-Term = 4-Term Equivalence (`Remark 4`)
(`arXiv:2011.09147v1`, Section 6.2)

Formalization of Section 6.2 (`alg:ou`) and Remark 4 (`eq:levy:bdlp:ctsou`) of Nicola Cufaro
Petroni and Piergiacomo Sabino, *Tempered stable distributions and finite variation
Ornstein-Uhlenbeck processes* (`arXiv:2011.09147v1`):

1. **Exactness of Algorithm 2 (`alg:ou`)**: single-step innovation equivalence
   `alg_ou_step_eq_ouCtsInnovationMeasure` using the piecewise-secant rejection sampler
   `Simulation.lean` and multi-step recursion `alg_ou_ouRecursion_eq`.
2. **Remark 4 BDLP decomposition (`eq:levy:bdlp:ctsou`)**: `ctsOuBdlpDensity`, ODE/Gamma
   decomposition `ctsLevyDensity_eq_ouCtsBdlp_add`, and equivalence in law between the 3-term
   CTS-OU transition law (`prop:ctsou`) and the 4-term BDLP splitting `ctsOu_threeTerm_eq_fourTerm`.

## Main declarations

* `Papers.arxiv_2011_09147.alg_ou_step_eq_ouCtsInnovationMeasure`,
  `Papers.arxiv_2011_09147.alg_ou_ouRecursion_eq`.
* `Papers.arxiv_2011_09147.ctsOuBdlpDensity`,
  `Papers.arxiv_2011_09147.ctsOuBdlpDensity_def`,
  `Papers.arxiv_2011_09147.ctsLevyDensity_eq_ouCtsBdlp_add`,
  `Papers.arxiv_2011_09147.ctsOu_threeTerm_eq_fourTerm`.

## Source correspondence

* `Cufaro_Sabino_CTSOUCTS.tex`: Section 6.2 (`\label{alg:ou}`),
  Remark 4 (`\label{eq:levy:bdlp:ctsou}`, lines 1414–1471).

## Formalization notes

* Algorithm 2 (`\label{alg:ou}`) line 5 (`Cufaro_Sabino_CTSOUCTS.tex` line 1297) cites
  `\refeqq{eq:lambda:ctsou}` for $\Lambda_a$ rather than `\refeqq{eq:outs:intensity}`, and line 7
  comment (line 1301) prints "generalized gamma ... with the same $p$, scale $p-\alpha$" instead
  of Gamma $(1-\alpha, \beta v_i)$; our `alg_ou_step_eq_ouCtsInnovationMeasure` uses
  `ouCtsRemIntensity` (`eq:outs:intensity`) and `gammaMeasure (1 - α) (β * v)`.
-/

@[expose] public section
noncomputable section

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2011_09147

section SimulationAndEquivalence

/-- **Algorithm 2 (`alg:ou`) single-step innovation**: sampling $W$ from the piecewise-secant
rejection law, setting $V = a^{-W}$, drawing $J \mid V \sim \mathrm{Gamma}(1 - \alpha, \beta V)$,
and adding an independent $\mathcal{CTS}(\alpha, \beta/a, c(1-a^\alpha)/(T\alpha b))$ yields
`ouCtsInnovationMeasure`. -/
theorem alg_ou_step_eq_ouCtsInnovationMeasure {T b c α β Δt : ℝ} {L : ℕ} (hα0 : 0 < α)
    (hα1 : α < 1) (hβ : 0 < β) (hc : 0 ≤ c) (hT : 0 < T) (hb : 0 < b) (hΔt : 0 < Δt)
    (hL : 0 < L) :
    let a := Real.exp (-b * Δt)
    let μV := (rejectionAcceptedLaw (ouCtsSecantProposal a α L) (ouCtsAcceptRatio a α L) 1).map
      (fun w ↦ a ^ (-w))
    ctsLaw α (β / a) (c * (1 - a ^ α) / (T * α * b)) ∗
        compoundPoissonMeasure (Real.toNNReal (ouCtsRemIntensity T b c α β a))
          (μV.bind fun v ↦ gammaMeasure (1 - α) (β * v)) =
      ouCtsInnovationMeasure T b α β c Δt := by
  intro a μV
  have ha0 : 0 < a := Real.exp_pos _; have ha1 : a < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have := isProbabilityMeasure_ouCtsJumpLaw hα0 hα1 hβ ha0 ha1
  rw [show μV = ouCtsMixRateMeasure a α from map_rejectionAcceptedLaw_ouCtsSecant ha0 ha1 hα0 hL,
    ← ouCtsJumpLaw_eq_bind_gammaMeasure hα0 hα1 hβ ha0 ha1]
  have h0 := prop_ou_ts hα0 hα1 hβ hc hT hb hΔt 0; dsimp only at h0
  rw [ouTransitionMeasure_def, zero_mul, mul_zero, Measure.dirac_zero_conv,
    Measure.dirac_zero_conv] at h0
  exact h0.symm

/-- **Algorithm 2 (`alg:ou`) line 5 intensity mismatch (`Cufaro_Sabino_CTSOUCTS.tex` line 1297)**:
at $(T, b, c, \alpha, \beta, a) = (1, 1, 1, 1/2, 1, 1/4)$, the cited CTS-OU intensity
`eq:lambda:ctsou` (`ctsOuRemIntensity`) strictly differs from the OU-CTS intensity
`eq:outs:intensity` (`ouCtsRemIntensity`). -/
theorem ctsOuRemIntensity_ne_ouCtsRemIntensity :
    ctsOuRemIntensity (1 / 2) 1 1 (1 / 4) ≠ ouCtsRemIntensity 1 1 1 (1 / 2) 1 (1 / 4) := by
  rw [ctsOuRemIntensity_def, ouCtsRemIntensity_def]
  have hq : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
    rw [← Real.sqrt_eq_rpow, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have hΓ : 0 < Real.Gamma (1 - 1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hlog2 : Real.log 2 < 3 / 4 := by
    rw [Real.log_lt_iff_lt_exp zero_lt_two]
    have hpow := Real.sum_le_exp_of_nonneg (x := (3 / 4 : ℝ)) (by norm_num) 3
    norm_num [Finset.sum_range_succ] at hpow
    linarith
  rw [hq, hlog]
  norm_num
  nlinarith

/-- **Algorithm 2 (`alg:ou`) multi-step skeleton recursion**: running `ouRecursion` from
$\delta_{x_0}$ with `ouCtsInnovationMeasure` steps reproduces the exact OU-CTS transition law. -/
theorem alg_ou_ouRecursion_eq {T b c α β : ℝ} (hα1 : α < 1) (hβ : 0 < β) (hc : 0 ≤ c)
    (hT : 0 < T) (hb : 0 < b) {t : ℕ → ℝ} (ht_mono : Monotone t) (x₀ : ℝ) (m : ℕ) :
    ouRecursion (Measure.dirac x₀) b t
        (fun k ↦ ouCtsInnovationMeasure T b α β c (t (k + 1) - t k)) m =
      ouTransitionMeasure (ouCtsInnovationMeasure T b α β c (t m - t 0)) b (t m - t 0) x₀ := by
  have hmeas := measurable_ctsLevyDensity α β c; have hnn := ctsLevyDensity_nonneg α β hc
  have hzero := fun y ↦ ctsLevyDensity_of_nonpos α β c (x := y)
  have hsub : IsSubordinatorLevyMeasure
      (volume.withDensity fun y ↦ ENNReal.ofReal (ctsLevyDensity α β c y)) :=
    ctsLevyMeasure_def α β c ▸ isSubordinatorLevyMeasure_ctsLevyMeasure hα1 hβ hc
  have hlog : IntegrableOn (fun y : ℝ ↦ Real.log y * ctsLevyDensity α β c y) (Ioi 1) :=
    integrableOn_log_mul_of_exp_sub_one hmeas hnn (half_pos hβ)
      (ctsLevyMeasure_def α β c ▸
        integrable_exp_mul_sub_one_ctsLevyMeasure hα1 hβ hc (r := β / 2) (by linarith))
  let hfvStat := (isSubordinatorLevyMeasure_iff_finiteVariation.mp
    (isSubordinatorLevyMeasure_ouStationaryLevyDensity hmeas hnn hzero hsub hlog hT hb)).2
  let μStat := pureJumpLevyMeasure 0 (volume.withDensity fun x ↦
    ENNReal.ofReal (ouStationaryLevyDensity (ctsLevyDensity α β c) T b x)) hfvStat
  have hZ : ∀ k : ℕ, IsARemainder μStat
      (ouCtsInnovationMeasure T b α β c (t (k + 1) - t k))
      (Real.exp (-b * (t (k + 1) - t k))) := fun k ↦ by
    have htk : 0 ≤ t (k + 1) - t k := sub_nonneg.mpr (ht_mono (Nat.le_succ k))
    rw [ouCtsInnovationMeasure_eq_pureJumpLevyMeasure hα1 hβ hc hT hb htk]
    exact isARemainder_ouStationary_ouTransition hmeas hnn hzero hsub hlog hT hb htk
  obtain ⟨μZm, hrem_m, _, hrec_m⟩ :=
    ouRecursion_isARemainder (inferInstance : IsProbabilityMeasure μStat) hZ m
  have htm : 0 ≤ t m - t 0 := sub_nonneg.mpr (ht_mono (Nat.zero_le m))
  have hrem_true : IsARemainder μStat (ouCtsInnovationMeasure T b α β c (t m - t 0))
      (Real.exp (-b * (t m - t 0))) := by
    rw [ouCtsInnovationMeasure_eq_pureJumpLevyMeasure hα1 hβ hc hT hb htm]
    exact isARemainder_ouStationary_ouTransition hmeas hnn hzero hsub hlog hT hb htm
  have hne : ∀ u : ℝ, charFun μStat u ≠ 0 := fun u ↦ by
    rw [charFun_pureJumpLevyMeasure, pureJumpCharFun_def]; exact Complex.exp_ne_zero _
  rw [hrec_m x₀, isARemainder_unique hne hrem_m hrem_true]

/-- BDLP Lévy density $\nu_L(x) = c T b \alpha e^{-\beta x} / x^{\alpha+1} +
c T b \beta e^{-\beta x} / x^\alpha$ of a finite-variation CTS-OU process (`eq:levy:bdlp:ctsou`,
Remark 4). -/
def ctsOuBdlpDensity (T b α β c x : ℝ) : ℝ :=
  if 0 < x then
    (c * T * b * α * Real.exp (-(β * x)) / x ^ (α + 1)) +
      (c * T * b * β * Real.exp (-(β * x)) / x ^ α)
  else 0

/-- Definitional unfolding of `ctsOuBdlpDensity`. -/
theorem ctsOuBdlpDensity_def (T b α β c x : ℝ) : ctsOuBdlpDensity T b α β c x =
    if 0 < x then (c * T * b * α * Real.exp (-(β * x)) / x ^ (α + 1)) +
      (c * T * b * β * Real.exp (-(β * x)) / x ^ α) else 0 := rfl

private lemma integrableOn_ctsOuBdlpDensity_Ioi {T b α β c x : ℝ} (hβ : 0 < β) (hx : 0 < x) :
    IntegrableOn (ctsOuBdlpDensity T b α β c) (Ioi x) := by
  have h1 : IntegrableOn (fun y : ℝ ↦ (c * T * b * α) * (y ^ (-α - 1) * Real.exp (-(β * y))))
      (Ioi x) := (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := -α) hβ hx).const_mul _
  have h2 : IntegrableOn (fun y : ℝ ↦ (c * T * b * β) * (y ^ ((1 - α) - 1) * Real.exp (-(β * y))))
      (Ioi x) := (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := 1 - α) hβ hx).const_mul _
  refine (h1.add h2).congr_fun (fun y (hy : x < y) ↦ ?_) measurableSet_Ioi
  have hy0 : 0 < y := hx.trans hy
  rw [Pi.add_apply, ctsOuBdlpDensity_def, ite_eq_left hy0, show -α - 1 = -(α + 1) by ring,
    show (1 - α : ℝ) - 1 = -α by ring, Real.rpow_neg hy0.le, Real.rpow_neg hy0.le]; ring

/-- **Remark 4 BDLP decomposition (`eq:levy:bdlp:ctsou`)**: the OU ODE operator applied to
`ctsLevyDensity α β c` produces `ctsOuBdlpDensity`, splitting into an OU-CTS BDLP of scale
$c T b \alpha$ plus a compound Poisson $\mathrm{Gamma}(1-\alpha, \beta)$ density of intensity
$c T b \beta^\alpha \Gamma(1-\alpha)$, and recovering `ctsLevyDensity α β c` as stationary OU
Lévy density. -/
theorem ctsLevyDensity_eq_ouCtsBdlp_add {T b α β c : ℝ} (hα1 : α < 1) (hβ : 0 < β) (hT : 0 < T)
    (hb : 0 < b) :
    (∀ x > 0, -(T * b * (ctsLevyDensity α β c x + x * deriv (ctsLevyDensity α β c) x)) =
      (c * T * b * α * Real.exp (-(β * x)) / x ^ (α + 1)) +
        (c * T * b * β * Real.exp (-(β * x)) / x ^ α)) ∧
    (∀ x, ctsOuBdlpDensity T b α β c x =
      ctsLevyDensity α β (c * T * b * α) x +
        (c * T * b * β ^ α * Real.Gamma (1 - α)) *
          (if 0 < x then gammaPDFReal (1 - α) β x else 0)) ∧
    (∀ x, ouStationaryLevyDensity (ctsOuBdlpDensity T b α β c) T b x =
      ctsLevyDensity α β c x) := by
  refine ⟨fun x hx ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hderiv : HasDerivAt (ctsLevyDensity α β c)
        (c * (-(β * Real.exp (-(β * x))) * x ^ (1 + α) -
          Real.exp (-(β * x)) * ((1 + α) * x ^ α)) / (x ^ (1 + α)) ^ 2) x := by
      have hev : ctsLevyDensity α β c =ᶠ[𝓝 x]
          fun y ↦ c * (Real.exp (-(β * y)) / y ^ (1 + α)) := by
        filter_upwards [Ioi_mem_nhds hx] with y hy
        rw [ctsLevyDensity_of_pos _ _ _ hy, mul_div_assoc]
      rw [hev.hasDerivAt_iff]
      have hd_exp : HasDerivAt (fun y : ℝ ↦ Real.exp (-(β * y)))
          (-(β * Real.exp (-(β * x)))) x := by
        simpa [mul_comm] using (((hasDerivAt_id' x).const_mul β).fun_neg).exp
      have hd_pow : HasDerivAt (fun y : ℝ ↦ y ^ (1 + α)) ((1 + α) * x ^ α) x := by
        simpa [add_sub_cancel_left] using Real.hasDerivAt_rpow_const (p := 1 + α) (Or.inl hx.ne')
      convert (hd_exp.div hd_pow (Real.rpow_pos_of_pos hx _).ne').const_mul c using 1; ring
    rw [hderiv.deriv, ctsLevyDensity_of_pos _ _ _ hx, add_comm α 1,
      show x ^ (1 + α) = x * x ^ α by rw [add_comm 1 α, Real.rpow_add_one hx.ne']; ring]
    field_simp [hx.ne', (Real.rpow_pos_of_pos hx α).ne']; ring
  · by_cases hx : 0 < x
    · rw [ctsOuBdlpDensity_def, ite_eq_left hx, ctsLevyDensity_of_pos _ _ _ hx, ite_eq_left hx,
        gammaPDFReal_of_nonneg hx.le, show (1 - α : ℝ) - 1 = -α by ring, add_comm α 1,
        Real.rpow_neg hx.le]
      have hβ_prod : β ^ α * β ^ (1 - α) = β := by
        rw [← Real.rpow_add hβ, show α + (1 - α) = 1 by ring, Real.rpow_one]
      have hΓ : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      have h2 : (c * T * b * β ^ α * Real.Gamma (1 - α)) *
          (β ^ (1 - α) / Real.Gamma (1 - α) * (x ^ α)⁻¹ * Real.exp (-(β * x))) =
          c * T * b * (β ^ α * β ^ (1 - α)) * Real.exp (-(β * x)) / x ^ α := by
        field_simp [hΓ, (Real.rpow_pos_of_pos hx α).ne']
      rw [h2, hβ_prod]
    · simp [ctsOuBdlpDensity_def, hx, ctsLevyDensity_of_nonpos _ _ _ (not_lt.mp hx)]
  · rcases lt_trichotomy x 0 with hxn | rfl | hxp
    · rw [ouStationaryLevyDensity_def, ouStationaryTailU_of_neg _ hxn,
        setIntegral_eq_zero_of_forall_eq_zero fun _ (hy : _ ∈ Iic _) ↦ by
          rw [ctsOuBdlpDensity_def, ite_eq_right (not_lt.mpr (hy.trans hxn.le))],
        zero_div, ctsLevyDensity_of_nonpos _ _ _ hxn.le]
    · simp
    · rw [ouStationaryLevyDensity_def, ouStationaryTailU_of_pos _ hxp, abs_of_pos hxp,
        integral_Ici_eq_integral_Ioi, ctsLevyDensity_of_pos _ _ _ hxp]
      let F : ℝ → ℝ := fun y ↦ -(c * T * b * Real.exp (-(β * y)) / y ^ α)
      have hcont_F : ContinuousWithinAt F (Ici x) x :=
        ((((continuousAt_const.mul (by fun_prop)).div
          (ContinuousAt.rpow_const continuousAt_id (Or.inl hxp.ne'))
          (Real.rpow_pos_of_pos hxp α).ne').neg)).continuousWithinAt
      have hderiv_F : ∀ y ∈ Ioi x, HasDerivAt F (ctsOuBdlpDensity T b α β c y) y := fun y hy ↦ by
        have hy0 : 0 < y := hxp.trans hy; rw [ctsOuBdlpDensity_def, ite_eq_left hy0]
        have hd1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-(β * u)))
            (-(β * Real.exp (-(β * y)))) y := by
          simpa [mul_comm] using (((hasDerivAt_id' y).const_mul β).fun_neg).exp
        have heq_F : F =ᶠ[𝓝 y] fun u ↦ -(c * T * b) * (Real.exp (-(β * u)) * u ^ (-α)) := by
          filter_upwards [Ioi_mem_nhds hy0] with u hu
          dsimp [F]; rw [Real.rpow_neg hu.le]; ring
        rw [heq_F.hasDerivAt_iff]
        convert (hd1.mul (Real.hasDerivAt_rpow_const (p := -α) (Or.inl hy0.ne'))).const_mul
          (-(c * T * b)) using 1
        rw [show -α - 1 = -(α + 1) by ring, Real.rpow_neg hy0.le, Real.rpow_neg hy0.le]
        field_simp [(Real.rpow_pos_of_pos hy0 α).ne', (Real.rpow_pos_of_pos hy0 (α + 1)).ne']; ring
      have htend_F : Tendsto F atTop (𝓝 0) := by
        have h0 := ((isLittleO_rpow_exp_atTop (-α)).tendsto_div_nhds_zero.comp
          (tendsto_id.const_mul_atTop hβ)).const_mul (-(c * T * b) * β ^ α)
        rw [mul_zero] at h0; refine h0.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
        simp only [Function.comp_apply, id_eq, Real.mul_rpow hβ.le hy.le, Real.exp_neg,
          div_eq_mul_inv, F]
        rw [Real.rpow_neg hy.le, show -(c * T * b) * β ^ α * (β ^ (-α) * (y ^ α)⁻¹ *
          (Real.exp (β * y))⁻¹) = -(c * T * b) * (β ^ α * β ^ (-α)) *
          ((Real.exp (β * y))⁻¹ * (y ^ α)⁻¹) by ring, ← Real.rpow_add hβ, add_neg_cancel,
          Real.rpow_zero, mul_one]; ring
      rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont_F hderiv_F
        (integrableOn_ctsOuBdlpDensity_Ioi hβ hxp) htend_F]
      dsimp [F]
      rw [show x ^ (1 + α) = x * x ^ α by rw [add_comm 1 α, Real.rpow_add_one hxp.ne']; ring]
      field_simp [hT.ne', hb.ne', hxp.ne', (Real.rpow_pos_of_pos hxp α).ne']; ring

/-- **Remark 4 (`eq:levy:bdlp:ctsou`, lines 1437–1458) 3-term = 4-term CTS-OU equivalence**:
the 3-term CTS-OU transition law (`prop:ctsou`) coincides in distribution with the 4-term
decomposition obtained by splitting the BDLP into an OU-CTS process $Z_1(t)$ plus an independent
compound Poisson shot-noise term $Z_2(t)$. -/
theorem ctsOu_threeTerm_eq_fourTerm {T b c α β t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hc : 0 ≤ c) (hT : 0 < T) (hb : 0 < b) (ht : 0 < t) (x₀ : ℝ) :
    let a := Real.exp (-b * t)
    Measure.dirac (a * x₀) ∗ ctsLaw α β (c * (1 - a ^ α)) ∗
        compoundPoissonMeasure
          (Real.toNNReal (c * Real.Gamma (1 - α) * (β ^ α / α) * (1 - a ^ α)))
          (tsSubRemJumpLaw c α a (fun x ↦ Real.exp (-(β * x)))) =
      Measure.dirac (a * x₀) ∗ ctsLaw α (β / a) (c * (1 - a ^ α)) ∗
        compoundPoissonMeasure
          (Real.toNNReal (ouCtsRemIntensity T b (c * T * b * α) α β a))
          (ouCtsJumpLaw α β a) ∗
        compoundPoissonMeasure
          (Real.toNNReal (c * b * t * β ^ α * Real.Gamma (1 - α)))
          (((gammaMeasure (1 - α) β).prod (uniformMeasure 0 1)).map
            fun p : ℝ × ℝ ↦ p.1 * Real.exp (-b * t * p.2)) := by
  intro a
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp [ouCtsRemIntensity_def]
  have ha0 : 0 < a := Real.exp_pos _; have ha1 : a < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hrem_3 := prop_ctsou hα0 hα1 hβ hc_pos.le hb ht
  dsimp only at hrem_3
  rw [ctsOuRemIntensity_def] at hrem_3
  let lam₂ : ℝ := c * b * β ^ α * Real.Gamma (1 - α)
  have hlam₂ : 0 < lam₂ := by have := Real.Gamma_pos_of_pos (by linarith : 0 < 1 - α); positivity
  let fJ₂ : ℝ → ℝ := fun x ↦ if 0 < x then gammaPDFReal (1 - α) β x else 0
  have hfJ₂_meas : Measurable fJ₂ :=
    Measurable.ite measurableSet_Ioi (measurable_gammaPDFReal _ _) measurable_const
  have hfJ₂_nn : ∀ x, 0 ≤ fJ₂ x := fun x ↦ by
    dsimp [fJ₂]; split_ifs
    · exact gammaPDFReal_nonneg (by linarith) hβ x
    · exact le_rfl
  have hfJ₂_zero : ∀ x ≤ 0, fJ₂ x = 0 := fun _ hx ↦ ite_eq_right (not_lt.mpr hx)
  have hprobG : IsProbabilityMeasure (gammaMeasure (1 - α) β) :=
    isProbabilityMeasure_gammaMeasure (by linarith) hβ
  have hμJ₂_eq : (volume.withDensity fun x ↦ ENNReal.ofReal (fJ₂ x)) = gammaMeasure (1 - α) β := by
    rw [gammaMeasure_eq_withDensity_ofReal]; refine withDensity_congr_ae ?_
    filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx0
    rcases lt_trichotomy x 0 with hxn | rfl | hxp
    · simp [fJ₂, not_lt.mpr hxn.le, gammaPDFReal, not_le.mpr hxn]
    · exact absurd rfl hx0
    · simp [fJ₂, hxp]
  have hfJ₂_int : IntegrableOn fJ₂ (Ioi 0) := by
    have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (gammaMeasure (1 - α) β) := integrable_const 1
    rw [integrable_gammaMeasure_iff_integrableOn_Ioi (by linarith) hβ] at h1
    exact h1.congr_fun (fun _ (hx : 0 < _) ↦ by simp [fJ₂, hx, gammaPDFReal_of_nonneg hx.le])
      measurableSet_Ioi
  have hfJ₂_one : ∫ x in Ioi (0 : ℝ), fJ₂ x = 1 := by
    have h1 : ∫ _ : ℝ, (1 : ℝ) ∂gammaMeasure (1 - α) β = 1 := by simp
    rw [integral_gammaMeasure_eq_integral_Ioi (by linarith) hβ] at h1; rw [← h1]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ (hx : 0 < _) ↦ by
      simp [fJ₂, hx, gammaPDFReal_of_nonneg hx.le]
  have hlaw₂ := ouCompoundPoissonTransition_eq_lawranceUniform hT hb ht hlam₂ hfJ₂_meas hfJ₂_nn
    hfJ₂_zero hfJ₂_int hfJ₂_one
  have hc1_pos : 0 ≤ c * T * b * α := by positivity
  have hνL₂_meas : Measurable (fun x : ℝ ↦ T * lam₂ * fJ₂ x) := measurable_const.mul hfJ₂_meas
  have hνL₂_nn : ∀ x, 0 ≤ T * lam₂ * fJ₂ x := fun x ↦ mul_nonneg (by positivity) (hfJ₂_nn x)
  have hνL₂_zero : ∀ x ≤ 0, T * lam₂ * fJ₂ x = 0 := fun x hx ↦ by simp [hfJ₂_zero x hx]
  have hsub₁ : IsSubordinatorLevyMeasure
      (volume.withDensity fun y ↦ ENNReal.ofReal (ctsLevyDensity α β (c * T * b * α) y)) :=
    ctsLevyMeasure_def α β (c * T * b * α) ▸
      isSubordinatorLevyMeasure_ctsLevyMeasure hα1 hβ hc1_pos
  have hsub₂ : IsSubordinatorLevyMeasure
      (volume.withDensity fun y ↦ ENNReal.ofReal (T * lam₂ * fJ₂ y)) := by
    rw [isSubordinatorLevyMeasure_withDensity_iff hνL₂_meas hνL₂_nn hνL₂_zero]
    exact (hfJ₂_int.const_mul (T * lam₂)).bdd_mul (c := 1)
      (measurable_id.inf measurable_const).aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          rw [Real.norm_of_nonneg (le_min hx.le zero_le_one)]; exact min_le_right x 1)
  have hfvZ₁ := (isSubordinatorLevyMeasure_iff_finiteVariation.mp
    (isSubordinatorLevyMeasure_ouTransitionLevyDensity (measurable_ctsLevyDensity _ _ _)
      (ctsLevyDensity_nonneg _ _ hc1_pos) (fun _ ↦ ctsLevyDensity_of_nonpos _ _ _)
      hsub₁ hT hb ht.le)).2
  have hfvZ₂ := (isSubordinatorLevyMeasure_iff_finiteVariation.mp
    (isSubordinatorLevyMeasure_ouTransitionLevyDensity hνL₂_meas hνL₂_nn hνL₂_zero
      hsub₂ hT hb ht.le)).2
  have hνL_split : ∀ x, ctsOuBdlpDensity T b α β c x =
      ctsLevyDensity α β (c * T * b * α) x + T * lam₂ * fJ₂ x := fun x ↦ by
    have h := (ctsLevyDensity_eq_ouCtsBdlp_add (c := c) hα1 hβ hT hb).2.1 x
    rw [h]; dsimp only [lam₂, fJ₂]; ring
  have hou_add : ∀ x, ouTransitionLevyDensity (ctsOuBdlpDensity T b α β c) T b t x =
      ouTransitionLevyDensity (ctsLevyDensity α β (c * T * b * α)) T b t x +
        ouTransitionLevyDensity (fun y ↦ T * lam₂ * fJ₂ y) T b t x := fun x ↦ by
    rcases lt_trichotomy x 0 with hxn | rfl | hxp
    · rw [ouTransitionLevyDensity_of_neg _ _ _ _ hxn, ouTransitionLevyDensity_of_neg _ _ _ _ hxn,
        ouTransitionLevyDensity_of_neg _ _ _ _ hxn,
        setIntegral_eq_zero_of_forall_eq_zero fun _ (hy : _ ∈ Icc _ _) ↦ by
          rw [ctsOuBdlpDensity_def, ite_eq_right (not_lt.mpr (hy.2.trans hxn.le))],
        setIntegral_eq_zero_of_forall_eq_zero fun _ (hy : _ ∈ Icc _ _) ↦
          ctsLevyDensity_of_nonpos _ _ _ (hy.2.trans hxn.le),
        setIntegral_eq_zero_of_forall_eq_zero fun _ (hy : _ ∈ Icc _ _) ↦
          hνL₂_zero _ (hy.2.trans hxn.le)]; simp
    · simp
    · rw [ouTransitionLevyDensity_of_pos _ _ _ _ hxp, ouTransitionLevyDensity_of_pos _ _ _ _ hxp,
        ouTransitionLevyDensity_of_pos _ _ _ _ hxp]
      have hi1 : IntegrableOn (ctsLevyDensity α β (c * T * b * α)) (Icc x (x / a)) :=
        ((continuousOn_const.mul (by fun_prop)).div
          (ContinuousOn.rpow_const continuousOn_id fun _ (hy : _ ∈ Icc _ _) ↦
            Or.inl (hxp.trans_le hy.1).ne')
          fun _ (hy : _ ∈ Icc _ _) ↦
            (Real.rpow_pos_of_pos (hxp.trans_le hy.1) _).ne').integrableOn_Icc.congr_fun
          (fun _ (hy : _ ∈ Icc _ _) ↦ (ctsLevyDensity_of_pos _ _ _ (hxp.trans_le hy.1)).symm)
          measurableSet_Icc
      have hi2 : IntegrableOn (fun y ↦ T * lam₂ * fJ₂ y) (Icc x (x / a)) :=
        IntegrableOn.mono_set (hfJ₂_int.const_mul (T * lam₂))
          fun _ (hy : _ ∈ Icc _ _) ↦ hxp.trans_le hy.1
      rw [setIntegral_congr_fun measurableSet_Icc fun y _ ↦ hνL_split y,
        integral_add hi1 hi2, add_div]
  have hou_eq_arem : ∀ x, ouTransitionLevyDensity (ctsOuBdlpDensity T b α β c) T b t x =
      aRemainderLevyDensity (ctsSatoK α β c) a x := fun x ↦ by
    by_cases hx0 : x = 0
    · subst hx0; simp [aRemainderLevyDensity_def]
    · have hint_neg : x < 0 → IntegrableOn (ctsOuBdlpDensity T b α β c) (Iic x) := fun hxn ↦ by
        have heq : EqOn (fun _ : ℝ ↦ (0 : ℝ)) (ctsOuBdlpDensity T b α β c) (Iic x) :=
          fun y (hy : y ≤ x) ↦ by
            symm; rw [ctsOuBdlpDensity_def, ite_eq_right (not_lt.mpr (hy.trans hxn.le))]
        exact (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Iic x)).congr_fun heq
          measurableSet_Iic
      have hint_pos : 0 < x → IntegrableOn (ctsOuBdlpDensity T b α β c) (Ici x) := fun hxp ↦
        (integrableOn_Ici_iff_integrableOn_Ioi (μ := volume)).mpr
          (integrableOn_ctsOuBdlpDensity_Ioi hβ hxp)
      rw [ouTransitionLevyDensity_eq_sub hx0 ht.le hb hint_neg hint_pos,
        (ctsLevyDensity_eq_ouCtsBdlp_add (c := c) hα1 hβ hT hb).2.2 x,
        (ctsLevyDensity_eq_ouCtsBdlp_add (c := c) hα1 hβ hT hb).2.2 (x / a)]
      rcases lt_or_gt_of_ne hx0 with hxn | hxp
      · have hxa : x / a < 0 := div_neg_of_neg_of_pos hxn ha0
        simp [aRemainderLevyDensity_def, ctsSatoK_of_nonpos _ _ _ hxn.le,
          ctsSatoK_of_nonpos _ _ _ hxa.le, ctsLevyDensity_of_nonpos _ _ _ hxn.le,
          ctsLevyDensity_of_nonpos _ _ _ hxa.le]
      · have hxa : 0 < x / a := div_pos hxp ha0
        rw [aRemainderLevyDensity_def, ctsSatoK_of_pos _ _ _ hxp, ctsSatoK_of_pos _ _ _ hxa,
          abs_of_pos hxp, ctsLevyDensity_of_pos _ _ _ hxp, ctsLevyDensity_of_pos _ _ _ hxa,
          show x ^ (1 + α) = x * x ^ α by rw [add_comm 1 α, Real.rpow_add_one hxp.ne']; ring,
          show (x / a) ^ (1 + α) = (x / a) * (x / a) ^ α by
            rw [add_comm 1 α, Real.rpow_add_one hxa.ne']; ring]
        dsimp only [a]
        field_simp [(Real.exp_pos _).ne', hxp.ne', (Real.rpow_pos_of_pos hxp α).ne',
          (Real.rpow_pos_of_pos hxa α).ne']
  have hsato := isSatoKFunction_ctsSatoK hα0.le hα1 hβ hc_pos.le
  have hfv_orig : IsFiniteVariationLevyMeasure (satoLevyMeasure (ctsSatoK α β c)) := by
    rw [satoLevyMeasure_ctsSatoK]
    exact isFiniteVariationLevyMeasure_ctsLevyMeasure hα1 hβ hc_pos.le
  have hrem_4 := isARemainder_pureJumpLevyMeasure_sato hsato hfv_orig ha0 ha1
  have hcts_orig : pureJumpLevyMeasure 0 (satoLevyMeasure (ctsSatoK α β c)) hfv_orig =
      ctsLaw α β c := by
    rw [ctsLaw_eq_pureJumpLevyMeasure hα1 hβ hc_pos.le]
    simp only [pureJumpLevyMeasure_def, satoLevyMeasure_ctsSatoK]
  have harem_m : aRemainderLevyMeasure (ctsSatoK α β c) a =
      (volume.withDensity fun x ↦ ENNReal.ofReal
        (ouTransitionLevyDensity (ctsLevyDensity α β (c * T * b * α)) T b t x)) +
      (volume.withDensity fun x ↦ ENNReal.ofReal
        (ouTransitionLevyDensity (fun y ↦ T * lam₂ * fJ₂ y) T b t x)) := by
    rw [aRemainderLevyMeasure_def,
      ← withDensity_add_left (measurable_ouTransitionLevyDensity
        (measurable_ctsLevyDensity _ _ _) (ctsLevyDensity_nonneg _ _ hc1_pos) T b t).ennreal_ofReal]
    refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only [Pi.add_apply]
    rw [← ENNReal.ofReal_add (ouTransitionLevyDensity_nonneg (ctsLevyDensity_nonneg _ _ hc1_pos)
        hT.le hb.le t x) (ouTransitionLevyDensity_nonneg hνL₂_nn hT.le hb.le t x),
      ← hou_add x, hou_eq_arem x]
  have hpj_split : pureJumpLevyMeasure 0 (aRemainderLevyMeasure (ctsSatoK α β c) a)
      (isFiniteVariationLevyMeasure_aRemainderLevyMeasure hsato hfv_orig a) =
      pureJumpLevyMeasure 0 (volume.withDensity fun x ↦ ENNReal.ofReal
        (ouTransitionLevyDensity (ctsLevyDensity α β (c * T * b * α)) T b t x)) hfvZ₁ ∗
      pureJumpLevyMeasure 0 (volume.withDensity fun x ↦ ENNReal.ofReal
        (ouTransitionLevyDensity (fun y ↦ T * lam₂ * fJ₂ y) T b t x)) hfvZ₂ := by
    rw [← pureJumpLevyMeasure_add hfvZ₁ hfvZ₂]
    simp only [pureJumpLevyMeasure_def, add_zero, harem_m]
  have := isProbabilityMeasure_ouCtsJumpLaw hα0 hα1 hβ ha0 ha1
  have hZ₁_val : pureJumpLevyMeasure 0 (volume.withDensity fun x ↦ ENNReal.ofReal
      (ouTransitionLevyDensity (ctsLevyDensity α β (c * T * b * α)) T b t x)) hfvZ₁ =
      ctsLaw α (β / a) (c * (1 - a ^ α)) ∗
        compoundPoissonMeasure
          (Real.toNNReal (ouCtsRemIntensity T b (c * T * b * α) α β a))
          (ouCtsJumpLaw α β a) := by
    have hp := prop_ou_ts hα0 hα1 hβ hc1_pos hT hb ht 0; dsimp only at hp
    rw [ouTransitionMeasure_def, zero_mul, mul_zero, Measure.dirac_zero_conv,
      Measure.dirac_zero_conv, ouCtsInnovationMeasure_eq_pureJumpLevyMeasure hα1 hβ hc1_pos hT hb
        ht.le, show c * T * b * α * (1 - a ^ α) / (T * α * b) = c * (1 - a ^ α) by
          field_simp [hT.ne', hb.ne', hα0.ne']] at hp
    exact hp
  have hZ₂_val : pureJumpLevyMeasure 0 (volume.withDensity fun x ↦ ENNReal.ofReal
      (ouTransitionLevyDensity (fun y ↦ T * lam₂ * fJ₂ y) T b t x)) hfvZ₂ =
      compoundPoissonMeasure (Real.toNNReal (c * b * t * β ^ α * Real.Gamma (1 - α)))
        (((gammaMeasure (1 - α) β).prod (uniformMeasure 0 1)).map
          fun p : ℝ × ℝ ↦ p.1 * Real.exp (-b * t * p.2)) := by
    rw [hlaw₂, hμJ₂_eq, show lam₂ * t = c * b * t * β ^ α * Real.Gamma (1 - α) by
      dsimp [lam₂]; ring]
  rw [hcts_orig, hpj_split, hZ₁_val, hZ₂_val] at hrem_4
  have hne : ∀ u : ℝ, charFun (ctsLaw α β c) u ≠ 0 := fun u ↦ by
    rw [charFun_ctsLaw hα0.le hα1 hβ hc_pos.le u]; exact Complex.exp_ne_zero _
  have heq_rem := isARemainder_unique hne hrem_3 hrem_4
  have hprob_map : IsProbabilityMeasure
      (((gammaMeasure (1 - α) β).prod (uniformMeasure 0 1)).map
        fun p : ℝ × ℝ ↦ p.1 * Real.exp (-b * t * p.2)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable fun p : ℝ × ℝ ↦
      p.1 * Real.exp (-b * t * p.2)).aemeasurable).mpr inferInstance
  rw [heq_rem, Measure.conv_assoc]

end SimulationAndEquivalence

end Papers.arxiv_2011_09147

end
