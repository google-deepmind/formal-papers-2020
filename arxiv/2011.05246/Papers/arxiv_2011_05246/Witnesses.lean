/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2011_05246.MainTheorem

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2011_05246.SeparatedModes
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Nontrivial Intended-Domain Witnesses for the Nonlinear Beam System

This module constructs concrete, non-degenerate dissipative weak solutions
(`Papers.arxiv_2011_05246.IsDissipativeSolution`) verifying joint non-vacuity and intended-domain
inhabitability of the main results:

1. `Papers.arxiv_2011_05246.theorem_main_nonvacuous_witness`: on `(0, π)` with `κ₁ = κ₂ = 1` and
   constant initial data `(v₀, v₁) = (0, 2)`, the regime-transitioning trajectory
   `u(t, x) = if t ≤ π / 6 then 2 sin t else 1 + √3 (t - π / 6)` satisfies every hypothesis of
   `Papers.arxiv_2011_05246.IsDissipativeSolution.spatially_const_after_detachment`
   (`IsDissipativeSolution`,
   constant initial data with `|v₀| < 1`, detachment `|u(1, x)| > 1`, `IsC1BeamReg`, and
   `IsEnergyPreserving` with `E[u](t) = 2π`), transitions from `|u| < 1` on `[0, π / 6)` to
   `|u| > 1` on `(π / 6, ∞)`, and exhibits spatial constancy after detachment.
2. `Papers.arxiv_2011_05246.attached_spatial_witness`: on `(0, π)` with `κ₁ = κ₂ = 1`, the
spatially varying
   standing wave `u(t, x) = (1 / 2) cos(√2 t) cos x` is a genuine non-constant
   `IsDissipativeSolution` strictly inside the attached regime `|u| ≤ 1 / 2 < 1`, whose spectral
   decomposition produces a strictly positive amplitude `A₁ = √(π / 8) > 0` at mode `n = 1`.

## Main declarations

* `Papers.arxiv_2011_05246.theorem_main_nonvacuous_witness`.
* `Papers.arxiv_2011_05246.attached_spatial_witness`.

## Source correspondence

In `Scale_coupling-fin.tex`:
* `\label{th:main}` non-vacuity witness:
  `Papers.arxiv_2011_05246.theorem_main_nonvacuous_witness`.
* `\label{lm:<1}` nontrivial attached witness: `Papers.arxiv_2011_05246.attached_spatial_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2011_05246

open MeasureTheory Set Filter intervalIntegral
open scoped Real Interval RealInnerProductSpace ContDiff Topology

section TheoremMainWitness

/-- Displacement trajectory for the regime-transition witness on `[0, ∞)`:
`2 sin t` on `[0, π / 6]` and `1 + √3 (t - π / 6)` on `(π / 6, ∞)`. -/
private def transDisp (t : ℝ) : ℝ :=
  if t ≤ π / 6 then 2 * Real.sin t else 1 + Real.sqrt 3 * (t - π / 6)

/-- Continuous time velocity for `transDisp`:
`2 cos t` on `[0, π / 6]` and `√3` on `(π / 6, ∞)`. -/
private def transVel (t : ℝ) : ℝ :=
  if t ≤ π / 6 then 2 * Real.cos t else Real.sqrt 3

/-- Adhesive subdifferential forcing selection `h_u` matching `transDisp`:
`2 sin t` on `[0, π / 6]` and `0` on `(π / 6, ∞)`. -/
private def transForce (t : ℝ) : ℝ :=
  if t ≤ π / 6 then 2 * Real.sin t else 0

private lemma transDisp_at_switch : transDisp (π / 6) = 1 := by
  simp [transDisp, Real.sin_pi_div_six]

private lemma transVel_at_switch : transVel (π / 6) = Real.sqrt 3 := by
  simp [transVel, Real.cos_pi_div_six]
  ring

private lemma continuous_transVel : Continuous transVel := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t (π / 6) with hlt | rfl | hgt
  · exact ((continuous_const.mul Real.continuous_cos :
      Continuous fun s : ℝ ↦ 2 * Real.cos s).continuousAt).congr
      (eventuallyEq_of_mem (Iio_mem_nhds hlt) fun s (hs : s < π / 6) ↦ by
        simp [transVel, hs.le])
  · have hleft : ContinuousWithinAt transVel (Iic (π / 6)) (π / 6) := by
      have hc : Continuous fun s : ℝ ↦ 2 * Real.cos s := continuous_const.mul Real.continuous_cos
      refine hc.continuousWithinAt.congr (fun s (hs : s ≤ π / 6) ↦ by simp [transVel, hs]) ?_
      simp [transVel]
    have hright : ContinuousWithinAt transVel (Ici (π / 6)) (π / 6) := by
      refine (continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ ↦ Real.sqrt 3)
        (Ici (π / 6)) (π / 6)).congr (fun s (hs : π / 6 ≤ s) ↦ ?_) ?_
      · dsimp only [transVel]
        split_ifs with hle
        · rw [le_antisymm hle hs, Real.cos_pi_div_six]; ring
        · rfl
      · simp [transVel, Real.cos_pi_div_six]; ring
    have hunion := hleft.union hright
    rwa [Iic_union_Ici, continuousWithinAt_univ] at hunion
  · exact (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ Real.sqrt 3) t).congr
      (eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun s (hs : π / 6 < s) ↦ by
        simp [transVel, not_le.mpr hs])

private lemma hasDerivAt_transDisp (t : ℝ) : HasDerivAt transDisp (transVel t) t := by
  rcases lt_trichotomy t (π / 6) with hlt | rfl | hgt
  · have hnhds : transDisp =ᶠ[𝓝 t] fun s ↦ 2 * Real.sin s :=
      eventuallyEq_of_mem (Iio_mem_nhds hlt) fun s (hs : s < π / 6) ↦ by
        simp [transDisp, hs.le]
    have hd : HasDerivAt (fun s ↦ 2 * Real.sin s) (transVel t) t := by
      simpa [transVel, hlt.le] using (Real.hasDerivAt_sin t).const_mul 2
    exact hd.congr_of_eventuallyEq hnhds
  · have hL : HasDerivWithinAt transDisp (Real.sqrt 3) (Iic (π / 6)) (π / 6) := by
      have hd : HasDerivWithinAt (fun s ↦ 2 * Real.sin s) (Real.sqrt 3) (Iic (π / 6)) (π / 6) := by
        have h1 : HasDerivWithinAt (fun s ↦ 2 * Real.sin s) (2 * Real.cos (π / 6))
            (Iic (π / 6)) (π / 6) := ((Real.hasDerivAt_sin (π / 6)).const_mul 2).hasDerivWithinAt
        convert h1 using 2
        rw [Real.cos_pi_div_six]; ring
      refine hd.congr (fun s (hs : s ≤ π / 6) ↦ by simp [transDisp, hs]) ?_
      simp [transDisp, Real.sin_pi_div_six]
    have hR : HasDerivWithinAt transDisp (Real.sqrt 3) (Ici (π / 6)) (π / 6) := by
      have hd : HasDerivWithinAt (fun s ↦ 1 + Real.sqrt 3 * (s - π / 6))
          (Real.sqrt 3) (Ici (π / 6)) (π / 6) := by
        simpa using ((((hasDerivAt_id (π / 6)).sub_const (π / 6)).const_mul
          (Real.sqrt 3)).const_add 1).hasDerivWithinAt
      refine hd.congr (fun s (hs : π / 6 ≤ s) ↦ ?_) ?_
      · dsimp only [transDisp]
        split_ifs with hle
        · rw [le_antisymm hle hs, Real.sin_pi_div_six]; ring
        · rfl
      · simp [transDisp, Real.sin_pi_div_six]
    have hU := hL.union hR
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hU
    simpa [transVel_at_switch] using hU
  · have hnhds : transDisp =ᶠ[𝓝 t] fun s ↦ 1 + Real.sqrt 3 * (s - π / 6) :=
      eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun s (hs : π / 6 < s) ↦ by
        simp [transDisp, not_le.mpr hs]
    have hd : HasDerivAt (fun s ↦ 1 + Real.sqrt 3 * (s - π / 6)) (transVel t) t := by
      simpa [transVel, not_le.mpr hgt] using
        (((hasDerivAt_id t).sub_const (π / 6)).const_mul (Real.sqrt 3)).const_add 1
    exact hd.congr_of_eventuallyEq hnhds

/-- **Joint intended-domain non-vacuity witness for the main regularity theorem:**
On `(0, π)` with `κ₁ = 1, κ₂ = 1`, the spatially constant piecewise trajectory
`u(t, x) = if t ≤ π / 6 then 2 sin t else 1 + √3 (t - π / 6)` satisfies every hypothesis of
`IsDissipativeSolution.spatially_const_after_detachment`, transitions smoothly from attached
(`|u| < 1` on `[0, π / 6)`) to detached (`|u| > 1` on `(π / 6, ∞)`), and is energy preserving
with constant energy `2π`. -/
theorem theorem_main_nonvacuous_witness :
    ∃ (u : ℝ → ℝ → ℝ)
      (uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) π, isOpen_Ioo⟩ 2 2)
      (u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) π)))
      (h_u : ℝ → ℝ → ℝ),
      IsDissipativeSolution π 1 1 Real.pi_pos (constWkp π 0) (constLp π 2) u uH2 u_t h_u ∧
      IsC1BeamReg π u ∧
      IsEnergyPreserving π 1 1 (constWkp π 0) (constLp π 2) u uH2 u_t ∧
      (∀ t ∈ Ico (0 : ℝ) (π / 6), ∀ x ∈ Icc (0 : ℝ) π, |u t x| < 1) ∧
      (∀ t ∈ Ioi (π / 6), ∀ x ∈ Icc (0 : ℝ) π, 1 < |u t x|) ∧
      (∀ x ∈ Icc (0 : ℝ) π, 1 < |u 1 x|) ∧
      (∀ t ≥ (1 : ℝ), ∃ c : ℝ, ∀ x ∈ Icc (0 : ℝ) π, u t x = c) := by
  let u : ℝ → ℝ → ℝ := fun t _ ↦ transDisp t
  let uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) π, isOpen_Ioo⟩ 2 2 := fun t ↦
    constWkp π (transDisp t)
  let u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) π)) := fun t ↦
    constLp π (transVel t)
  let h_u : ℝ → ℝ → ℝ := fun t _ ↦ transForce t
  have hc1_disp : ContDiff ℝ 1 transDisp :=
    contDiff_one_iff_deriv.mpr
      ⟨fun t ↦ (hasDerivAt_transDisp t).differentiableAt, by
        have hd : deriv transDisp = transVel := funext fun t ↦ (hasDerivAt_transDisp t).deriv
        rw [hd]
        exact continuous_transVel⟩
  have hC1 : IsC1BeamReg π u := by
    rw [isC1BeamReg_iff]
    exact (hc1_disp.comp contDiff_fst).contDiffOn
  have hwd : TauCeti.HasWeakLineDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩
      (fun t ↦ TauCeti.Wkp.value 2 (uH2 t)) u_t 1 := by
    have hc1_fun : Continuous fun t ↦ TauCeti.Wkp.value 2 (uH2 t) := by
      have hc : Continuous fun t ↦ transDisp t • constLp π 1 :=
        hc1_disp.continuous.smul continuous_const
      exact hc.congr fun t ↦ by
        dsimp only [uH2]; rw [value_constWkp, constLp_eq_smul π (transDisp t)]
    have hc2_fun : Continuous u_t := by
      have hc : Continuous fun t ↦ transVel t • constLp π 1 :=
        continuous_transVel.smul continuous_const
      exact hc.congr fun t ↦ by dsimp only [u_t]; rw [constLp_eq_smul π (transVel t)]
    refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (hc1_fun.continuousOn.locallyIntegrableOn measurableSet_Ioi)
      (hc2_fun.continuousOn.locallyIntegrableOn measurableSet_Ioi) fun t _ ↦ ?_
    have hfn : (fun s ↦ TauCeti.Wkp.value 2 (uH2 s)) = fun s ↦ transDisp s • constLp π 1 := by
      ext1 s; dsimp only [uH2]; rw [value_constWkp, constLp_eq_smul]
    have hval : u_t t = transVel t • constLp π 1 := by
      dsimp only [u_t]; rw [constLp_eq_smul]
    rw [hfn, hval]
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      ((hasDerivAt_transDisp t).smul_const (constLp π 1)).hasFDerivAt.hasLineDerivAt 1
  have hmem_ut : MemLp u_t ⊤ (volume.restrict (Ioi 0)) := by
    have hm : AEStronglyMeasurable u_t (volume.restrict (Ioi 0)) := by
      have hc : Continuous fun t ↦ transVel t • constLp π 1 :=
        continuous_transVel.smul continuous_const
      exact (hc.congr fun t ↦ (constLp_eq_smul π (transVel t)).symm).aestronglyMeasurable
    refine memLp_top_of_bound hm (2 * ‖constLp π 1‖) (ae_of_all _ fun t ↦ ?_)
    have hbd : |transVel t| ≤ 2 := by
      dsimp only [transVel]
      split_ifs
      · rw [abs_mul, abs_two]; linarith [Real.abs_cos_le_one t]
      · rw [abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by norm_num)
    have hnorm : ‖u_t t‖ = |transVel t| * ‖constLp π 1‖ := by
      dsimp only [u_t]; rw [constLp_eq_smul, norm_smul, Real.norm_eq_abs]
    rw [hnorm]
    exact mul_le_mul_of_nonneg_right hbd (norm_nonneg _)
  have hmem_uxx : MemLp
      (fun t ↦ TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2 (uH2 t))) ⊤
      (volume.restrict (Ioi 0)) := by
    have h0 : (fun t ↦ TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2 (uH2 t))) = 0 := by
      ext1 t; exact gradient_derivW1pL_constWkp π (transDisp t)
    rw [h0]
    exact MemLp.zero
  have hmem_uH2 : ∀ T > 0, MemLp uH2 ⊤ (volume.restrict (Ioo 0 T)) := by
    intro T _
    have hm : AEStronglyMeasurable uH2 (volume.restrict (Ioo 0 T)) := by
      have hc : Continuous fun t ↦ transDisp t • constWkp π 1 :=
        hc1_disp.continuous.smul continuous_const
      exact (hc.congr fun t ↦ (constWkp_eq_smul π (transDisp t)).symm).aestronglyMeasurable
    refine memLp_top_of_bound hm ((2 + Real.sqrt 3 * (|T| + π / 6)) * ‖constWkp π 1‖) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hbd : |transDisp t| ≤ 2 + Real.sqrt 3 * (|T| + π / 6) := by
      dsimp only [transDisp]
      split_ifs with hle
      · rw [abs_mul, abs_two]
        have hsin := Real.abs_sin_le_one t
        nlinarith [Real.pi_pos, abs_nonneg T, Real.sqrt_nonneg 3]
      · have hpos : 0 ≤ 1 + Real.sqrt 3 * (t - π / 6) := by
          have : π / 6 < t := not_le.mp hle
          positivity
        rw [abs_of_nonneg hpos]
        have hltT : t ≤ |T| := ht.2.le.trans (le_abs_self T)
        nlinarith [Real.sqrt_nonneg 3, Real.pi_pos]
    have hnorm : ‖uH2 t‖ = |transDisp t| * ‖constWkp π 1‖ := by
      dsimp only [uH2]; rw [constWkp_eq_smul, norm_smul, Real.norm_eq_abs]
    rw [hnorm]
    exact mul_le_mul_of_nonneg_right hbd (norm_nonneg _)
  have hmeas_hu : AEStronglyMeasurable (Function.uncurry h_u)
      (volume.restrict (Ioi 0 ×ˢ Ioo 0 π)) := by
    have hm : Measurable (fun p : ℝ × ℝ ↦ transForce p.1) := by
      dsimp only [transForce]
      exact Measurable.ite (measurable_fst measurableSet_Iic)
        (measurable_const.mul (Real.continuous_sin.measurable.comp measurable_fst)) measurable_const
    exact hm.aestronglyMeasurable
  have hatt_pre : ∀ t ∈ Ico (0 : ℝ) (π / 6), ∀ x ∈ Icc (0 : ℝ) π, |u t x| < 1 := by
    intro t ht _ _
    have hsin_lt : Real.sin t < 1 / 2 := by
      rw [← Real.sin_pi_div_six]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
        (by linarith [Real.pi_pos, ht.1]) (by linarith [Real.pi_pos]) ht.2
    have hsin_nn : 0 ≤ Real.sin t :=
      Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [Real.pi_pos, ht.2])
    simp only [u, transDisp, ht.2.le, ↓reduceIte, abs_mul, abs_two, abs_of_nonneg hsin_nn]
    linarith
  have hdet_post : ∀ t ∈ Ioi (π / 6), ∀ x ∈ Icc (0 : ℝ) π, 1 < |u t x| := by
    intro t ht _ _
    have hgt1 : 1 < transDisp t := by
      simp only [transDisp, not_le.mpr ht, ↓reduceIte]
      have : 0 < Real.sqrt 3 * (t - π / 6) :=
        mul_pos (Real.sqrt_pos.mpr (by norm_num)) (sub_pos.mpr ht)
      linarith
    exact lt_of_lt_of_le hgt1 (le_abs_self _)
  have hfil : ∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) π)),
      InFilippovSubdiffPhiPrime 1 (u p.1 p.2) (h_u p.1 p.2) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with ⟨t, x⟩ ⟨ht, hx⟩
    dsimp only [u, h_u]
    by_cases hle : t ≤ π / 6
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · rw [inFilippovSubdiffPhiPrime_iff]
        simp [transDisp_at_switch, transForce, Real.sin_pi_div_six]
      · have habs := hatt_pre t ⟨ht.le, hlt⟩ x (Ioo_subset_Icc_self hx)
        dsimp only [u] at habs
        rw [inFilippovSubdiffPhiPrime_of_abs_lt habs]
        simp [transDisp, transForce, hle]
    · have habs := hdet_post t (not_le.mp hle) x (Ioo_subset_Icc_self hx)
      dsimp only [u] at habs
      rw [inFilippovSubdiffPhiPrime_of_one_lt_abs habs]
      simp [transForce, hle]
  have hweak : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∀ t : ℝ, deriv (fun x ↦ φ (t, x)) 0 = 0 ∧ deriv (fun x ↦ φ (t, x)) π = 0) →
      (∫ t in Ioi (0 : ℝ), ∫ x in (0 : ℝ)..π,
        (u t x * iteratedDeriv 2 (fun s ↦ φ (s, x)) t +
          1 ^ 2 * TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2 (uH2 t)) x *
            iteratedDeriv 2 (fun y ↦ φ (t, y)) x +
          h_u t x * φ (t, x))) -
        (∫ x in (0 : ℝ)..π, (constLp π 2) x * φ (0, x)) +
        (∫ x in (0 : ℝ)..π, TauCeti.Wkp.value 2 (constWkp π 0) x *
          deriv (fun s ↦ φ (s, x)) 0) = 0 := by
    intro φ hφ hφc _
    obtain ⟨R₀, _, hvan⟩ := hasCompactSupport_time_cutoff hφc
    let R : ℝ := max R₀ (π / 6 + 1)
    have hR_sw : π / 6 < R := by linarith [le_max_right R₀ (π / 6 + 1)]
    have hR_pos : 0 < R := by linarith [Real.pi_pos]
    have hvanR : ∀ t ≥ R, ∀ x : ℝ,
        φ (t, x) = 0 ∧ deriv (fun s ↦ φ (s, x)) t = 0 ∧
          iteratedDeriv 2 (fun s ↦ φ (s, x)) t = 0 :=
      fun t ht x ↦ hvan t (le_trans (le_max_left R₀ (π / 6 + 1)) ht) x
    obtain ⟨hd1_c, hd2t_c, _⟩ := continuous_partial_time_derivs hφ
    have hae_x : ∀ t : ℝ, ∫ x in (0 : ℝ)..π,
        (u t x * iteratedDeriv 2 (fun s ↦ φ (s, x)) t +
          1 ^ 2 * TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2 (uH2 t)) x *
            iteratedDeriv 2 (fun y ↦ φ (t, y)) x +
          h_u t x * φ (t, x)) =
        ∫ x in (0 : ℝ)..π,
          (transDisp t * iteratedDeriv 2 (fun s ↦ φ (s, x)) t + transForce t * φ (t, x)) := by
      intro t
      rw [intervalIntegral.integral_of_le Real.pi_pos.le,
        intervalIntegral.integral_of_le Real.pi_pos.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      have huxx : (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2 (uH2 t)) : ℝ → ℝ) =ᵐ[
          volume.restrict (Ioo 0 π)] (0 : ℝ → ℝ) := by
        dsimp only [uH2]
        rw [gradient_derivW1pL_constWkp]
        exact Lp.coeFn_zero ℝ 2 _
      filter_upwards [huxx] with x hx
      rw [hx, Pi.zero_apply]
      dsimp only [u, h_u]
      ring
    simp_rw [hae_x]
    let G : ℝ → ℝ → ℝ := fun t x ↦
      transDisp t * iteratedDeriv 2 (fun s ↦ φ (s, x)) t + transForce t * φ (t, x)
    have hG_int : Integrable (Function.uncurry G)
        ((volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioc 0 π))) := by
      have hG1 : Integrable
          (fun p : ℝ × ℝ ↦ transDisp p.1 * iteratedDeriv 2 (fun s ↦ φ (s, p.2)) p.1)
          ((volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioc 0 π))) :=
        integrable_prod_of_continuousOn Real.pi_pos hR_pos
          (G := fun t x ↦ transDisp t * iteratedDeriv 2 (fun s ↦ φ (s, x)) t)
          ((hc1_disp.continuous.comp continuous_fst).mul hd2t_c).continuousOn
      have hG2 : Integrable (fun p : ℝ × ℝ ↦ transForce p.1 * φ p)
          ((volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioc 0 π))) := by
        have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) R)) := ⟨by simp⟩
        have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) π)) := ⟨by simp⟩
        obtain ⟨pM, _, hpM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
          ⟨(0, 0), ⟨⟨le_rfl, hR_pos.le⟩, ⟨le_rfl, Real.pi_pos.le⟩⟩⟩
          (hφ.continuous.continuousOn).norm
        have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ transForce p.1 * φ p)
            ((volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioc 0 π))) := by
          have hm1 : Measurable (fun p : ℝ × ℝ ↦ transForce p.1) := by
            dsimp only [transForce]
            exact Measurable.ite (measurable_fst measurableSet_Iic)
              (measurable_const.mul (Real.continuous_sin.measurable.comp measurable_fst))
              measurable_const
          exact (hm1.mul hφ.continuous.measurable).aestronglyMeasurable
        refine Integrable.of_bound hm (2 * ‖φ pM‖) ?_
        rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
        have hbd_f : |transForce p.1| ≤ 2 := by
          dsimp only [transForce]
          split_ifs
          · rw [abs_mul, abs_two]; linarith [Real.abs_sin_le_one p.1]
          · norm_num
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul hbd_f
          (hpM ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩)
          (abs_nonneg _) (by positivity)
      exact hG1.add hG2
    have hvan_G : ∀ t ≥ R, ∀ x ∈ Icc (0 : ℝ) π, G t x = 0 := fun t ht x _ ↦ by
      obtain ⟨h0, _, h2⟩ := hvanR t ht x
      simp [G, h0, h2]
    rw [integral_Ioi_intervalIntegral_swap Real.pi_pos hR_pos hG_int hvan_G]
    have htime : ∀ x ∈ Icc (0 : ℝ) π, ∫ t in (0 : ℝ)..R, G t x = 2 * φ (0, x) := by
      intro x _
      let φx : ℝ → ℝ := fun s ↦ φ (s, x)
      have hφx : ContDiff ℝ ∞ φx := hφ.comp (contDiff_id.prodMk contDiff_const)
      have hRx := hvanR R le_rfl x
      have hibp1 : ∫ t in (0 : ℝ)..R, transDisp t * deriv (deriv φx) t =
          -(∫ t in (0 : ℝ)..R, transVel t * deriv φx t) := by
        have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
          (a := (0 : ℝ)) (b := R)
          (u := transDisp) (v := deriv φx)
          (u' := transVel) (v' := deriv (deriv φx))
          (fun t _ ↦ hasDerivAt_transDisp t)
          (fun t _ ↦ (((contDiff_infty_iff_deriv.mp hφx).2).differentiable (by simp) t).hasDerivAt)
          (continuous_transVel.intervalIntegrable _ _)
          ((((contDiff_infty_iff_deriv.mp hφx).2).continuous_deriv
            (by simp)).intervalIntegrable _ _)
        have h0 : transDisp 0 = 0 := by
          simp [transDisp, div_nonneg Real.pi_pos.le (by norm_num : (0 : ℝ) ≤ 6)]
        rw [hRx.2.1, h0, mul_zero, zero_mul, sub_self, zero_sub] at h1
        exact h1
      have hi_split1 : IntervalIntegrable (fun t ↦ transVel t * deriv φx t) volume 0 (π / 6) :=
        (continuous_transVel.mul
          ((contDiff_infty_iff_deriv.mp hφx).2).continuous).intervalIntegrable _ _
      have hi_split2 : IntervalIntegrable (fun t ↦ transVel t * deriv φx t) volume (π / 6) R :=
        (continuous_transVel.mul
          ((contDiff_infty_iff_deriv.mp hφx).2).continuous).intervalIntegrable _ _
      have hibp2_L : ∫ t in (0 : ℝ)..(π / 6), transVel t * deriv φx t =
          transVel (π / 6) * φx (π / 6) - 2 * φx 0 -
            ∫ t in (0 : ℝ)..(π / 6), (-(transForce t)) * φx t := by
        have hcongr_v : ∫ t in (0 : ℝ)..(π / 6), transVel t * deriv φx t =
            ∫ t in (0 : ℝ)..(π / 6), (2 * Real.cos t) * deriv φx t := by
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [uIcc_of_le (by positivity)] at ht
          simp [transVel, ht.2]
        have hcongr_f : ∫ t in (0 : ℝ)..(π / 6), (-(transForce t)) * φx t =
            ∫ t in (0 : ℝ)..(π / 6), (-2 * Real.sin t) * φx t := by
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [uIcc_of_le (by positivity)] at ht
          simp only [transForce, ht.2, ↓reduceIte]
          ring
        have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
          (a := (0 : ℝ)) (b := π / 6)
          (u := fun t ↦ 2 * Real.cos t) (v := φx)
          (u' := fun t ↦ -2 * Real.sin t) (v' := deriv φx)
          (fun t _ ↦ by simpa [neg_mul] using (Real.hasDerivAt_cos t).const_mul 2)
          (fun t _ ↦ (hφx.differentiable (by simp) t).hasDerivAt)
          ((continuous_const.mul Real.continuous_sin).intervalIntegrable _ _)
          ((hφx.continuous_deriv (by simp)).intervalIntegrable _ _)
        rw [hcongr_v, hcongr_f, h2, Real.cos_zero, mul_one, transVel_at_switch, Real.cos_pi_div_six]
        ring
      have hibp2_R : ∫ t in (π / 6)..R, transVel t * deriv φx t =
          -(Real.sqrt 3 * φx (π / 6)) -
            ∫ t in (π / 6)..R, (-(transForce t)) * φx t := by
        have hcongr_v : ∫ t in (π / 6)..R, transVel t * deriv φx t =
            ∫ t in (π / 6)..R, Real.sqrt 3 * deriv φx t := by
          refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
          rw [uIoc_of_le hR_sw.le] at ht
          simp [transVel, not_le.mpr ht.1]
        have hcongr_f : ∫ t in (π / 6)..R, (-(transForce t)) * φx t =
            ∫ t in (π / 6)..R, (0 : ℝ) * φx t := by
          refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
          rw [uIoc_of_le hR_sw.le] at ht
          simp [transForce, not_le.mpr ht.1]
        have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
          (a := π / 6) (b := R)
          (u := fun _ ↦ Real.sqrt 3) (v := φx)
          (u' := fun _ ↦ (0 : ℝ)) (v' := deriv φx)
          (fun t _ ↦ hasDerivAt_const t (Real.sqrt 3))
          (fun t _ ↦ (hφx.differentiable (by simp) t).hasDerivAt)
          intervalIntegrable_const
          ((hφx.continuous_deriv (by simp)).intervalIntegrable _ _)
        rw [hcongr_v, hcongr_f, h2, show φx R = 0 from hRx.1, mul_zero, zero_sub]
      have hG_add : ∫ t in (0 : ℝ)..R, G t x =
          (∫ t in (0 : ℝ)..R, transDisp t * deriv (deriv φx) t) +
            (∫ t in (0 : ℝ)..(π / 6), transForce t * φx t) +
            ∫ t in (π / 6)..R, transForce t * φx t := by
        have hi_d : IntervalIntegrable (fun t ↦ transDisp t * iteratedDeriv 2 φx t) volume 0 R :=
          (hc1_disp.continuous.mul
            ((hd2t_c.comp (continuous_id.prodMk continuous_const)))).intervalIntegrable _ _
        have hi_f1 : IntervalIntegrable (fun t ↦ transForce t * φx t) volume 0 (π / 6) := by
          refine (((continuous_const : Continuous fun _ : ℝ ↦ (2 : ℝ)).mul
            Real.continuous_sin).mul hφx.continuous).intervalIntegrable 0 (π / 6) |>.congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
          rw [uIoc_of_le (by positivity)] at ht
          simp [transForce, ht.2]
        have hi_f2 : IntervalIntegrable (fun t ↦ transForce t * φx t) volume (π / 6) R := by
          refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
          rw [uIoc_of_le hR_sw.le] at ht
          simp [transForce, not_le.mpr ht.1]
        have hi_f : IntervalIntegrable (fun t ↦ transForce t * φx t) volume 0 R :=
          hi_f1.trans hi_f2
        have hcongr : ∫ t in (0 : ℝ)..R, transDisp t * iteratedDeriv 2 φx t =
            ∫ t in (0 : ℝ)..R, transDisp t * deriv (deriv φx) t := by
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          rw [iteratedDeriv_succ, iteratedDeriv_one]
        have hcongr_G : ∀ t, G t x = transDisp t * iteratedDeriv 2 φx t + transForce t * φx t :=
          fun _ ↦ rfl
        simp_rw [hcongr_G]
        rw [intervalIntegral.integral_add hi_d hi_f, hcongr,
          ← intervalIntegral.integral_add_adjacent_intervals hi_f1 hi_f2]
        ring
      have hsplit_v := intervalIntegral.integral_add_adjacent_intervals hi_split1 hi_split2
      have hneg_L : ∫ t in (0 : ℝ)..(π / 6), (-(transForce t)) * φx t =
          -∫ t in (0 : ℝ)..(π / 6), transForce t * φx t := by
        simp_rw [neg_mul]; exact intervalIntegral.integral_neg
      have hneg_R : ∫ t in (π / 6)..R, (-(transForce t)) * φx t =
          -∫ t in (π / 6)..R, transForce t * φx t := by
        simp_rw [neg_mul]; exact intervalIntegral.integral_neg
      rw [hG_add, hibp1, ← hsplit_v, hibp2_L, hibp2_R, hneg_L, hneg_R, transVel_at_switch]
      linarith
    have hcongr_lhs : ∫ x in (0 : ℝ)..π, ∫ t in (0 : ℝ)..R, G t x =
        ∫ x in (0 : ℝ)..π, 2 * φ (0, x) :=
      intervalIntegral.integral_congr fun x hx ↦ htime x (uIcc_of_le Real.pi_pos.le ▸ hx)
    have hinit1 : ∫ x in (0 : ℝ)..π, (constLp π 2 : ℝ → ℝ) x * φ (0, x) =
        ∫ x in (0 : ℝ)..π, 2 * φ (0, x) := by
      rw [intervalIntegral.integral_of_le Real.pi_pos.le,
        intervalIntegral.integral_of_le Real.pi_pos.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_constLp π 2] with x hx
      rw [hx]
    have hinit0 : ∫ x in (0 : ℝ)..π,
        TauCeti.Wkp.value 2 (constWkp π 0) x * deriv (fun s ↦ φ (s, x)) 0 = 0 := by
      rw [value_constWkp, constLp_zero, intervalIntegral.integral_of_le Real.pi_pos.le,
        integral_Ioc_eq_integral_Ioo]
      have hae : (fun x ↦ (0 : Lp ℝ 2 (volume.restrict (Ioo 0 π))) x *
          deriv (fun s ↦ φ (s, x)) 0) =ᵐ[volume.restrict (Ioo 0 π)] fun _ ↦ 0 := by
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 π))] with x hx
        rw [hx, Pi.zero_apply, zero_mul]
      rw [integral_congr_ae hae, MeasureTheory.integral_zero]
    rw [hcongr_lhs, hinit1, hinit0]
    ring
  have hE_eq : ∀ t ≥ (0 : ℝ),
      beamEnergy π 1 1 (u_t t) (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2 (uH2 t))) (u t) =
        beamInitialEnergy π 1 1 (constWkp π 0) (constLp π 2) := by
    intro t ht
    have hEinit : beamInitialEnergy π 1 1 (constWkp π 0) (constLp π 2) = 2 * π := by
      rw [beamInitialEnergy_const Real.pi_pos
        (by rw [value_constWkp]; exact coeFn_constLp π 0) (coeFn_constLp π 2)]
      simp only [phiPotential_of_abs_le (by norm_num : |(0 : ℝ)| ≤ 1), zero_pow two_ne_zero,
        mul_zero, zero_div, add_zero]
      ring
    have hEt : beamEnergy π 1 1 (u_t t)
          (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2 (uH2 t))) (u t) =
        π * (transVel t ^ 2 / 2 + phiPotential 1 (transDisp t)) := by
      have hcongr : beamEnergy π 1 1 (u_t t)
            (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2 (uH2 t))) (u t) =
          beamEnergy π 1 1 (constLp π (transVel t))
            (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2 (constWkp π (transDisp t))))
            (fun _ ↦ transDisp t) := rfl
      rw [hcongr, beamEnergy_const Real.pi_pos]
    rw [hEt, hEinit]
    by_cases hle : t ≤ π / 6
    · have habs : |transDisp t| ≤ 1 := by
        have hsin_nn : 0 ≤ Real.sin t :=
          Real.sin_nonneg_of_nonneg_of_le_pi ht (by linarith [Real.pi_pos])
        have hsin_le : Real.sin t ≤ 1 / 2 := by
          rw [← Real.sin_pi_div_six]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
            (by linarith [Real.pi_pos]) hle
        simp only [transDisp, hle, ↓reduceIte, abs_mul, abs_two, abs_of_nonneg hsin_nn]
        linarith
      rw [phiPotential_of_abs_le habs]
      simp only [transVel, transDisp, hle, ↓reduceIte, one_pow, one_mul]
      have htrig := Real.sin_sq_add_cos_sq t
      nlinarith
    · have hgt : π / 6 < t := not_le.mp hle
      have hgt1 : 1 < |transDisp t| := hdet_post t hgt 0 ⟨le_rfl, Real.pi_pos.le⟩
      rw [phiPotential_of_one_lt_abs hgt1]
      simp only [transVel, hle, ↓reduceIte, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      ring
  have hdis : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      beamEnergy π 1 1 (u_t t) (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2 (uH2 t))) (u t) ≤
        beamInitialEnergy π 1 1 (constWkp π 0) (constLp π 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hE_eq t ht.le).le
  have hcons : IsEnergyPreserving π 1 1 (constWkp π 0) (constLp π 2) u uH2 u_t := by
    rw [isEnergyPreserving_iff]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hE_eq t ht.le
  have hsol : IsDissipativeSolution π 1 1 Real.pi_pos
      (constWkp π 0) (constLp π 2) u uH2 u_t h_u := by
    rw [isDissipativeSolution_iff]
    exact ⟨(isC1BeamReg_iff _ _).mp hC1 |>.continuousOn,
      ae_of_all _ fun t ↦ by
        dsimp only [uH2]; rw [value_constWkp]; exact coeFn_constLp π (transDisp t),
      hwd, hmem_ut, hmem_uxx, hmem_uH2,
      ae_of_all _ fun t ↦ ⟨derivIntervalRepresentativeL_constWkp Real.pi_pos (transDisp t) _,
        derivIntervalRepresentativeL_constWkp Real.pi_pos (transDisp t) _⟩,
      hmeas_hu, hfil, hweak, hdis⟩
  have hdet1 : ∀ x ∈ Icc (0 : ℝ) π, 1 < |u 1 x| :=
    hdet_post 1 (show π / 6 < 1 by linarith [Real.pi_lt_four])
  have hconst_after := hsol.spatially_const_after_detachment (κ₁ := 1) (κ₂ := 1)
    one_pos (by norm_num : |(0 : ℝ)| < 1)
    (by rw [value_constWkp]; exact coeFn_constLp π 0) (coeFn_constLp π 2)
    one_pos hdet1 hC1 hcons
  exact ⟨u, uH2, u_t, h_u, hsol, hC1, hcons, hatt_pre, hdet_post, hdet1, hconst_after⟩

end TheoremMainWitness

section AttachedSpatialWitness

/-- **Nontrivial spatially varying attached witness:**
On `(0, π)` with `κ₁ = 1, κ₂ = 1`, `u(t, x) = (1 / 2) cos(√2 t) cos x` is a genuine spatially
non-constant dissipative solution strictly in the attached regime `|u| ≤ 1 / 2 < 1`, whose
attached spectral decomposition recovers `A₁ = √(π / 8) > 0`. -/
theorem attached_spatial_witness :
    ∃ (v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) π, isOpen_Ioo⟩ 2 2)
      (v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) π)))
      (u : ℝ → ℝ → ℝ)
      (uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) π, isOpen_Ioo⟩ 2 2)
      (u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) π)))
      (h_u : ℝ → ℝ → ℝ),
      IsDissipativeSolution π 1 1 Real.pi_pos v₀ v₁ u uH2 u_t h_u ∧
      (∀ t : ℝ, ∀ x : ℝ, |u t x| ≤ 1 / 2) ∧
      u 0 0 ≠ u 0 π ∧
      ∃ A φ : ℕ → ℝ,
        0 < A 1 ∧
        (∀ t ∈ Ici (0 : ℝ), ∀ n : ℕ,
          modeCoeff π u n t = A n * Real.cos (attachedFreq π 1 1 n * t + φ n)) := by
  obtain ⟨e₁H2, he₁_val, _, _, he₁_grad, he₁_bc0, he₁_bcL⟩ := intervalCosineMode_wkp Real.pi_pos 1
  let c : ℝ := Real.sqrt (π / 8)
  let a : ℝ → ℝ := fun t ↦ c * Real.cos (Real.sqrt 2 * t)
  let a' : ℝ → ℝ := fun t ↦ -(c * Real.sqrt 2 * Real.sin (Real.sqrt 2 * t))
  have ha_cd : ContDiff ℝ ∞ a := by fun_prop
  have ha'_eq : deriv a = a' := by
    ext t
    have harg : HasDerivAt (fun s ↦ Real.sqrt 2 * s) (Real.sqrt 2) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.sqrt 2)
    have hd : HasDerivAt a (a' t) t := by
      convert (harg.cos.const_mul c) using 1
      simp only [a']; ring
    exact hd.deriv
  have ha''_eq : ∀ t : ℝ, iteratedDeriv 2 a t = -2 * a t := fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, ha'_eq]
    have harg : HasDerivAt (fun s ↦ Real.sqrt 2 * s) (Real.sqrt 2) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.sqrt 2)
    have hfun : a' = fun s ↦ -(c * Real.sqrt 2) * Real.sin (Real.sqrt 2 * s) := by
      ext s; simp only [a']; ring
    rw [hfun]
    have hd : HasDerivAt (fun s ↦ -(c * Real.sqrt 2) * Real.sin (Real.sqrt 2 * s))
        (-2 * a t) t := by
      convert (harg.sin.const_mul (-(c * Real.sqrt 2))) using 1
      calc
        -2 * a t = -(c * (Real.sqrt 2 * Real.sqrt 2) * Real.cos (Real.sqrt 2 * t)) := by
          rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          dsimp only [a]
          ring
        _ = -(c * Real.sqrt 2) * (Real.cos (Real.sqrt 2 * t) * Real.sqrt 2) := by ring
    exact hd.deriv
  have hlam1 : FourierSeries.intervalCosineWaveNumber 0 π 1 = 1 := by
    rw [FourierSeries.intervalCosineWaveNumber_def]; simp [Real.pi_ne_zero]
  have hode : ∀ t : ℝ, iteratedDeriv 2 a t +
      1 ^ 2 * FourierSeries.intervalCosineWaveNumber 0 π 1 ^ 4 * a t + a t = 0 := fun t ↦ by
    rw [ha''_eq t, hlam1]
    ring
  have hc_mode : ∀ x : ℝ, c * FourierSeries.intervalCosineMode 0 π 1 x =
      (1 / 2 : ℝ) * Real.cos x := by
    intro x
    rw [FourierSeries.intervalCosineMode_ne_zero one_ne_zero, hlam1, sub_zero, one_mul]
    have hc_mul : c * Real.sqrt (2 / π) = 1 / 2 := by
      dsimp only [c]
      rw [← Real.sqrt_mul (by positivity : 0 ≤ π / 8),
        show (π / 8) * (2 / π) = (1 / 2 : ℝ) ^ 2 by field_simp [Real.pi_ne_zero]; ring,
        Real.sqrt_sq (by norm_num)]
    rw [← mul_assoc, hc_mul]
    simp only [sub_zero]
  let u : ℝ → ℝ → ℝ := fun t x ↦ a t * FourierSeries.intervalCosineMode 0 π 1 x
  let uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) π, isOpen_Ioo⟩ 2 2 := fun t ↦ a t • e₁H2
  let u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) π)) := fun t ↦
    a' t • FourierSeries.intervalCosineModeLp 0 π 1
  let h_u : ℝ → ℝ → ℝ := fun t x ↦ a t * FourierSeries.intervalCosineMode 0 π 1 x
  let v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) π, isOpen_Ioo⟩ 2 2 := c • e₁H2
  let v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) π)) := 0
  have ha0 : a 0 = c := by simp [a]
  have ha'0 : deriv a 0 = 0 := by rw [ha'_eq]; simp [a']
  have hu_eq : ∀ t x : ℝ, u t x = (1 / 2 : ℝ) * Real.cos (Real.sqrt 2 * t) * Real.cos x := by
    intro t x
    dsimp only [u, a]
    calc
      c * Real.cos (Real.sqrt 2 * t) * FourierSeries.intervalCosineMode 0 π 1 x
          = Real.cos (Real.sqrt 2 * t) * (c * FourierSeries.intervalCosineMode 0 π 1 x) := by ring
      _ = Real.cos (Real.sqrt 2 * t) * ((1 / 2 : ℝ) * Real.cos x) := by rw [hc_mode x]
      _ = (1 / 2 : ℝ) * Real.cos (Real.sqrt 2 * t) * Real.cos x := by ring
  have hu_bd : ∀ t x : ℝ, |u t x| ≤ 1 / 2 := by
    intro t x
    rw [hu_eq, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    nlinarith [Real.abs_cos_le_one (Real.sqrt 2 * t),
      Real.abs_cos_le_one x, abs_nonneg (Real.cos x)]
  have hC0 : ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ Icc 0 π) := by
    have hc : Continuous (Function.uncurry u) :=
      (ha_cd.continuous.comp continuous_fst).mul
        ((FourierSeries.continuous_intervalCosineMode 0 π 1).comp continuous_snd)
    exact hc.continuousOn
  have hae_val : ∀ t : ℝ,
      (TauCeti.Wkp.value 2 (uH2 t) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 π)] u t := fun t ↦ by
    dsimp only [uH2]
    rw [← TauCeti.Wkp.valueL_apply, map_smul, TauCeti.Wkp.valueL_apply]
    filter_upwards [Lp.coeFn_smul (a t) (TauCeti.Wkp.value 2 e₁H2), he₁_val] with x hx1 hx2
    rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
  have hwd : TauCeti.HasWeakLineDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩
      (fun t ↦ TauCeti.Wkp.value 2 (uH2 t)) u_t 1 := by
    have hderiv_a : ∀ t : ℝ, HasDerivAt a (a' t) t := fun t ↦ by
      rw [← ha'_eq]
      exact (ha_cd.differentiable (by simp) t).hasDerivAt
    have hd_w : ∀ t : ℝ, HasDerivAt (fun s ↦ a s • TauCeti.Wkp.value 2 e₁H2)
        (a' t • TauCeti.Wkp.value 2 e₁H2) t := fun t ↦
      (hderiv_a t).smul_const (TauCeti.Wkp.value 2 e₁H2)
    have hval_eq : (fun t ↦ TauCeti.Wkp.value 2 (uH2 t)) =
        fun t ↦ a t • TauCeti.Wkp.value 2 e₁H2 := by
      ext1 t; dsimp only [uH2]; rw [← TauCeti.Wkp.valueL_apply, map_smul, TauCeti.Wkp.valueL_apply]
    have hut_eq : u_t = fun t ↦ a' t • TauCeti.Wkp.value 2 e₁H2 := by
      ext1 t
      have he1 : TauCeti.Wkp.value 2 e₁H2 = FourierSeries.intervalCosineModeLp 0 π 1 :=
        Lp.ext (he₁_val.trans (FourierSeries.coeFn_intervalCosineModeLp 0 π 1).symm)
      dsimp only [u_t]; rw [he1]
    have hc' : Continuous a' := by
      have := ha_cd.continuous_deriv (by simp)
      rwa [ha'_eq] at this
    rw [hval_eq, hut_eq]
    exact TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      ((ha_cd.continuous.smul continuous_const).continuousOn.locallyIntegrableOn measurableSet_Ioi)
      ((hc'.smul continuous_const).continuousOn.locallyIntegrableOn measurableSet_Ioi)
      fun t _ ↦ by
        simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
          (hd_w t).hasFDerivAt.hasLineDerivAt 1
  have hmem_ut : MemLp u_t ⊤ (volume.restrict (Ioi 0)) := by
    have hc' : Continuous a' := by
      have := ha_cd.continuous_deriv (by simp)
      rwa [ha'_eq] at this
    refine memLp_top_of_bound (hc'.smul continuous_const).aestronglyMeasurable
      (c * Real.sqrt 2 * ‖FourierSeries.intervalCosineModeLp 0 π 1‖) (ae_of_all _ fun t ↦ ?_)
    have hbd : |a' t| ≤ c * Real.sqrt 2 := by
      dsimp only [a']
      rw [abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ c * Real.sqrt 2)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    dsimp only [u_t]; rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hbd (norm_nonneg _)
  have hmem_uxx : MemLp
      (fun t ↦ TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2 (uH2 t))) ⊤
      (volume.restrict (Ioi 0)) := by
    let g₁ := TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2 e₁H2)
    have hfn : (fun t ↦ TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2 (uH2 t))) =
        fun t ↦ a t • g₁ := by
      ext1 t
      have hm := map_smul (TauCeti.W1p.gradientL (mu := volume) (Omega := ⟨Ioo 0 π, isOpen_Ioo⟩)
        (p := 2)) (a t) (TauCeti.Wkp.derivW1pL 0 π 2 e₁H2)
      have hdm := map_smul (TauCeti.Wkp.derivW1pL 0 π 2) (a t) e₁H2
      rw [TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradientL_apply] at hm
      dsimp only [uH2]; rw [hdm, hm]
    rw [hfn]
    refine memLp_top_of_bound (ha_cd.continuous.smul continuous_const).aestronglyMeasurable
      (c * ‖g₁‖) (ae_of_all _ fun t ↦ ?_)
    have hbd : |a t| ≤ c := by
      dsimp only [a]
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hbd (norm_nonneg _)
  have hmem_uH2 : ∀ T > 0, MemLp uH2 ⊤ (volume.restrict (Ioo 0 T)) := fun _ _ ↦ by
    refine memLp_top_of_bound (ha_cd.continuous.smul continuous_const).aestronglyMeasurable
      (c * ‖e₁H2‖) (ae_of_all _ fun t ↦ ?_)
    have hbd : |a t| ≤ c := by
      dsimp only [a]
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)
    dsimp only [uH2]; rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hbd (norm_nonneg _)
  have hneum : ∀ t : ℝ,
      TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos (uH2 t)
          ⟨0, left_mem_Icc.2 Real.pi_pos.le⟩ = 0 ∧
      TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos (uH2 t)
          ⟨π, right_mem_Icc.2 Real.pi_pos.le⟩ = 0 := fun t ↦ by
    dsimp only [uH2]
    simp only [map_smul, ContinuousMap.smul_apply, he₁_bc0, he₁_bcL, smul_zero, and_self]
  have hmeas_hu : AEStronglyMeasurable (Function.uncurry h_u)
      (volume.restrict (Ioi 0 ×ˢ Ioo 0 π)) :=
    ((ha_cd.continuous.comp continuous_fst).mul
      ((FourierSeries.continuous_intervalCosineMode 0 π 1).comp
          continuous_snd)).aestronglyMeasurable
  have hfil : ∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) π)),
      InFilippovSubdiffPhiPrime 1 (u p.1 p.2) (h_u p.1 p.2) := by
    refine ae_of_all _ fun ⟨t, x⟩ ↦ ?_
    have hlt : |u t x| < 1 := lt_of_le_of_lt (hu_bd t x) (by norm_num)
    rw [inFilippovSubdiffPhiPrime_of_abs_lt hlt]
    dsimp only [u, h_u]; ring
  have hweak : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∀ t : ℝ, deriv (fun x ↦ φ (t, x)) 0 = 0 ∧ deriv (fun x ↦ φ (t, x)) π = 0) →
      (∫ t in Ioi (0 : ℝ), ∫ x in (0 : ℝ)..π,
        (u t x * iteratedDeriv 2 (fun s ↦ φ (s, x)) t +
          1 ^ 2 * TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2 (uH2 t)) x *
            iteratedDeriv 2 (fun y ↦ φ (t, y)) x +
          h_u t x * φ (t, x))) -
        (∫ x in (0 : ℝ)..π, v₁ x * φ (0, x)) +
        (∫ x in (0 : ℝ)..π, TauCeti.Wkp.value 2 v₀ x * deriv (fun s ↦ φ (s, x)) 0) = 0 := by
    intro φ hφ hφc hbc
    have hv₀_ae : (TauCeti.Wkp.value 2 v₀ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 π)]
        fun x ↦ a 0 * FourierSeries.intervalCosineMode 0 π 1 x := by
      dsimp only [v₀]
      rw [← TauCeti.Wkp.valueL_apply, map_smul, TauCeti.Wkp.valueL_apply, ha0]
      filter_upwards [Lp.coeFn_smul c (TauCeti.Wkp.value 2 e₁H2), he₁_val] with x hx1 hx2
      rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
    have hv₁_ae : (v₁ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 π)]
        fun x ↦ deriv a 0 * FourierSeries.intervalCosineMode 0 π 1 x := by
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 π))] with x hx
      dsimp only [v₁]; rw [hx, Pi.zero_apply, ha'0, zero_mul]
    exact separated_mode_weak_eq Real.pi_pos 1 (ha_cd.of_le (by simp)) ha_cd.continuous hode
      e₁H2 he₁_grad hv₀_ae hv₁_ae hφ hφc hbc
  have hE_eq : ∀ t : ℝ,
      beamEnergy π 1 1 (u_t t) (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2 (uH2 t))) (u t) =
        π / 8 := by
    intro t
    have hc_t : ContinuousOn (u t) (Icc 0 π) := by
      have hc : Continuous (u t) := by
        dsimp only [u]; exact continuous_const.mul (FourierSeries.continuous_intervalCosineMode 0
            π 1)
      exact hc.continuousOn
    have hhs := hasSum_beamEnergy_attached (κ₁ := 1) (κ₂ := 1) Real.pi_pos (uH2 t)
      (hneum t).1 (hneum t).2 (u_t t) hc_t (hae_val t)
      (fun x _ ↦ (hu_bd t x).trans (by norm_num))
    have hterm : ∀ k : ℕ,
        ((FourierSeries.intervalCosineBasis Real.pi_pos).repr (u_t t) k ^ 2 +
          attachedFreq π 1 1 k ^ 2 *
            (FourierSeries.intervalCosineBasis Real.pi_pos).repr
              (TauCeti.Wkp.value 2 (uH2 t)) k ^ 2) / 2 =
          if k = 1 then π / 8 else 0 := by
      intro k
      have hu_rep : (FourierSeries.intervalCosineBasis Real.pi_pos).repr
            (TauCeti.Wkp.value 2 (uH2 t)) k = if k = 1 then a t else 0 := by
        rw [← modeCoeff_eq_repr_of_ae Real.pi_pos (hae_val t) k, modeCoeff_def]
        have hrepr : ∫ x in (0 : ℝ)..π,
            (a t * FourierSeries.intervalCosineMode 0 π 1 x) *
              FourierSeries.intervalCosineMode 0 π k x =
            a t * ⟪FourierSeries.intervalCosineModeLp 0 π 1,
              FourierSeries.intervalCosineModeLp 0 π k⟫ := by
          have hcongr : ∫ x in (0 : ℝ)..π,
              (a t * FourierSeries.intervalCosineMode 0 π 1 x) *
                FourierSeries.intervalCosineMode 0 π k x =
              a t * ∫ x in (0 : ℝ)..π,
                FourierSeries.intervalCosineMode 0 π 1 x *
                    FourierSeries.intervalCosineMode 0 π k x := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun x _ ↦ by ring
          rw [hcongr, FourierSeries.inner_intervalCosineModeLp_eq_integral Real.pi_pos.le]
          congr 1
          rw [intervalIntegral.integral_of_le Real.pi_pos.le,
            intervalIntegral.integral_of_le Real.pi_pos.le,
            integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
          refine integral_congr_ae ?_
          filter_upwards [FourierSeries.coeFn_intervalCosineModeLp 0 π k] with x hx
          rw [hx, mul_comm]
        rw [hrepr, FourierSeries.inner_intervalCosineModeLp Real.pi_pos 1 k]
        by_cases hk : k = 1
        · subst hk; simp
        · simp [hk, Ne.symm hk]
      have hv_rep : (FourierSeries.intervalCosineBasis Real.pi_pos).repr (u_t t) k =
          if k = 1 then a' t else 0 := by
        dsimp only [u_t]
        rw [(FourierSeries.intervalCosineBasis Real.pi_pos).repr_apply_apply,
          FourierSeries.intervalCosineBasis_apply, real_inner_smul_right,
          FourierSeries.inner_intervalCosineModeLp Real.pi_pos k 1]
        by_cases hk : k = 1
        · subst hk; simp
        · simp [hk]
      rw [hu_rep, hv_rep]
      by_cases hk : k = 1
      · subst hk
        simp only [↓reduceIte, attachedFreq_sq, hlam1, one_pow, mul_one]
        norm_num
        have htrig := Real.sin_sq_add_cos_sq (Real.sqrt 2 * t)
        have hc_sq : c ^ 2 = π / 8 := Real.sq_sqrt (by positivity)
        dsimp only [a, a']
        calc
          ((-(c * Real.sqrt 2 * Real.sin (Real.sqrt 2 * t))) ^ 2 +
              2 * (c * Real.cos (Real.sqrt 2 * t)) ^ 2) / 2
              = c ^ 2 * (Real.sin (Real.sqrt 2 * t) ^ 2 + Real.cos (Real.sqrt 2 * t) ^ 2) := by
                rw [neg_sq, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
          _ = π / 8 := by rw [htrig, mul_one, hc_sq]
      · simp [hk]
    have hs_eq : HasSum (fun k : ℕ ↦ if k = 1 then (π / 8 : ℝ) else 0) (π / 8) :=
      hasSum_ite_eq 1 (π / 8)
    rw [← (hhs.congr_fun fun k ↦ (hterm k).symm).unique hs_eq]
  have hE0 : beamInitialEnergy π 1 1 v₀ v₁ = π / 8 := by
    have hdiff : beamInitialEnergy π 1 1 v₀ v₁ =
        beamEnergy π 1 1 (u_t 0) (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2 (uH2 0)))
          (u 0) := by
      rw [beamInitialEnergy_def, beamEnergy_def, beamEnergy_def,
        intervalIntegral.integral_of_le Real.pi_pos.le,
        intervalIntegral.integral_of_le Real.pi_pos.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      have hv₁_0 : (v₁ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 π)] (u_t 0 : ℝ → ℝ) := by
        have h0 : a' 0 = 0 := by simp [a']
        dsimp only [u_t]; rw [h0, zero_smul]
      have hv₀_0 : (TauCeti.Wkp.value 2 v₀ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 π)] u 0 := by
        dsimp only [v₀]
        rw [← TauCeti.Wkp.valueL_apply, map_smul, TauCeti.Wkp.valueL_apply]
        filter_upwards [Lp.coeFn_smul c (TauCeti.Wkp.value 2 e₁H2), he₁_val] with x hx1 hx2
        rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
        dsimp only [u, a]
        simp
      have huH2_0 : uH2 0 = v₀ := by dsimp only [uH2, v₀]; rw [ha0]
      rw [huH2_0]
      filter_upwards [hv₁_0, hv₀_0] with x h1 h0
      rw [h1, h0]
    rw [hdiff, hE_eq 0]
  have hdis : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      beamEnergy π 1 1 (u_t t) (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2 (uH2 t))) (u t) ≤
        beamInitialEnergy π 1 1 v₀ v₁ := by
    filter_upwards with t
    rw [hE_eq t, hE0]
  have hsol : IsDissipativeSolution π 1 1 Real.pi_pos v₀ v₁ u uH2 u_t h_u := by
    rw [isDissipativeSolution_iff]
    exact ⟨hC0, ae_of_all _ hae_val, hwd, hmem_ut, hmem_uxx, hmem_uH2,
      ae_of_all _ hneum, hmeas_hu, hfil, hweak, hdis⟩
  have hatt_Ioi : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ioo (0 : ℝ) π, |u t x| < 1 :=
    fun t _ x _ ↦ lt_of_le_of_lt (hu_bd t x) (by norm_num)
  obtain ⟨A, φ, hA_nn, _, _, hmode, _⟩ := hsol.attached_spectral_decomposition one_pos hatt_Ioi
  have hmode0 : modeCoeff π u 1 0 = c := by
    rw [modeCoeff_def, intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
    have hcongr : ∫ x in Ioo (0 : ℝ) π, u 0 x * FourierSeries.intervalCosineMode 0 π 1 x =
        a 0 * ∫ x in Ioo (0 : ℝ) π,
          FourierSeries.intervalCosineMode 0 π 1 x * FourierSeries.intervalCosineMode 0 π 1 x := by
      rw [← MeasureTheory.integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [u]; ring
    have h1 : ∫ x in Ioo (0 : ℝ) π,
        FourierSeries.intervalCosineMode 0 π 1 x * FourierSeries.intervalCosineMode 0 π 1 x =
            1 := by
      have hin := FourierSeries.inner_intervalCosineModeLp Real.pi_pos 1 1
      simp only [↓reduceIte] at hin
      rw [FourierSeries.inner_intervalCosineModeLp_eq_integral Real.pi_pos.le,
        intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo] at hin
      have hsub : ∫ x in Ioo (0 : ℝ) π,
          (FourierSeries.intervalCosineModeLp 0 π 1 : ℝ → ℝ) x *
              FourierSeries.intervalCosineMode 0 π 1 x =
          ∫ x in Ioo (0 : ℝ) π,
            FourierSeries.intervalCosineMode 0 π 1 x *
                FourierSeries.intervalCosineMode 0 π 1 x := by
        refine integral_congr_ae ?_
        filter_upwards [FourierSeries.coeFn_intervalCosineModeLp 0 π 1] with x hx
        rw [hx]
      linarith
    rw [hcongr, h1, mul_one, ha0]
  have hA1_pos : 0 < A 1 := by
    have h1 := hmode 0 le_rfl 1
    rw [hmode0] at h1
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
    by_contra hle
    have h0 : A 1 = 0 := le_antisymm (not_lt.mp hle) (hA_nn 1)
    rw [h0, zero_mul] at h1
    linarith
  have hneq : u 0 0 ≠ u 0 π := by
    rw [hu_eq 0 0, hu_eq 0 π]
    norm_num
  exact ⟨v₀, v₁, u, uH2, u_t, h_u, hsol, hu_bd, hneq, A, φ, hA1_pos, hmode⟩

end AttachedSpatialWitness

end Papers.arxiv_2011_05246

end
