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
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2011_05246.DetachedRegularity
import Papers.arxiv_2011_05246.LacunarySolution
import Papers.arxiv_2011_05246.SeparatedModes
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Counterexamples and Structural Discrepancy Proofs for the Nonlinear Beam System

This module establishes compiling counterexamples and structural proofs documenting three
statement discrepancies in `arXiv:2011.05246`:

1. `Papers.arxiv_2011_05246.erratum_lemma_detached_initial_vel_counterexample`:
on
   `(0, π)` with `κ₁ = 1, κ₂ = 1`, the globally detached dissipative solution
   `u(t, x) = 2 + sin t * e₁(x)` has initial velocity `v₁ = e₁` (`⟪v₁, e₁⟫ = 1`), disproving the
   printed initial-velocity expansion `v₁(x) = -∑ Bₙ ωₙ sin(ψₙ) uₙ(x) + C₁ u₀(x)` with the
   attached frequency `ω₁ = √2` instead of the detached frequency `ν₁ = 1`.
2. `Papers.arxiv_2011_05246.erratum_corollary_nonc1_vacuous`: any dissipative
weak
   solution with `0 < κ₁`, constant initial data `(c₀, c₁)` (`|c₀| < 1`), and full-interval
   detachment `|u(tbar, x)| > 1` on `[0, L]` at some `tbar > 0` automatically satisfies
   `IsC1BeamReg L u`, `IsEnergyPreserving`, and global spatial constancy, rendering the non-`C¹`
   hypothesis of `\label{cor:1}` vacuously inconsistent.
3. `Papers.arxiv_2011_05246.erratum_sequence_decay_counterexample` and
   `Papers.arxiv_2011_05246.erratum_solution_decay_counterexample`: constructs
   both a
   lacunary coefficient sequence `b(16^{k+1}) = 2^{-9(k+1)}` and a genuine globally detached
   dissipative weak solution
   `lacU(t, x) = 10 + ∑_{k=0}^∞ 2^{-9(k+1)} sin(2^{8(k+1)} t) e_{16^{k+1}}(x)`
   satisfying `∑ Bₙ² n⁴ = 1 / 3 < ∞` while violating `Bₙ ≲ n^{-5/2}`.

## Main declarations

* `Papers.arxiv_2011_05246.erratum_lemma_detached_initial_vel_counterexample`.
* `Papers.arxiv_2011_05246.erratum_corollary_nonc1_vacuous`.
* `Papers.arxiv_2011_05246.erratum_sequence_decay_counterexample`.
* `Papers.arxiv_2011_05246.erratum_solution_decay_counterexample`.

## Source correspondence

In `Scale_coupling-fin.tex`:
* `\label{lm:>1}` velocity-frequency discrepancy:
  `Papers.arxiv_2011_05246.erratum_lemma_detached_initial_vel_counterexample`.
* `\label{cor:1}` vacuous non-`C¹` assumption:
  `Papers.arxiv_2011_05246.erratum_corollary_nonc1_vacuous`.
* `\label{cor:1}` `H²`-summability vs `n^{-5/2}` decay discrepancy:
  `Papers.arxiv_2011_05246.erratum_sequence_decay_counterexample`,
  `Papers.arxiv_2011_05246.erratum_solution_decay_counterexample`.

## Formalization Notes

Documents all three statement discrepancies above with compiling counterexamples.
-/

public section

noncomputable section

namespace Papers.arxiv_2011_05246

open MeasureTheory Set Filter intervalIntegral
open scoped Real Interval RealInnerProductSpace ContDiff Topology

section ErratumDetachedInitialVel

private def detVelU (t x : ℝ) : ℝ :=
  2 + Real.sin t * FourierSeries.intervalCosineMode 0 π 1 x

private lemma detVelU_one_lt_abs (t x : ℝ) : 1 < |detVelU t x| := by
  have he₁_bd : |FourierSeries.intervalCosineMode 0 π 1 x| < 1 := by
    have hbd := FourierSeries.abs_intervalCosineMode_le Real.pi_pos 1 x
    rw [sub_zero] at hbd
    have hlt1 : Real.sqrt (2 / π) < 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by positivity)
        ((div_lt_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three]))
    exact lt_of_le_of_lt hbd hlt1
  have hmul : |Real.sin t * FourierSeries.intervalCosineMode 0 π 1 x| < 1 := by
    rw [abs_mul]
    calc
      |Real.sin t| * |FourierSeries.intervalCosineMode 0 π 1 x|
          ≤ 1 * |FourierSeries.intervalCosineMode 0 π 1 x| :=
        mul_le_mul_of_nonneg_right (Real.abs_sin_le_one t) (abs_nonneg _)
      _ = |FourierSeries.intervalCosineMode 0 π 1 x| := one_mul _
      _ < 1 := he₁_bd
  have hgt1 : 1 < detVelU t x := by dsimp only [detVelU]; linarith [(abs_lt.mp hmul).1]
  exact lt_of_lt_of_le hgt1 (le_abs_self _)

private lemma detVelU_weak_eq
    (e₁H2 : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) π, isOpen_Ioo⟩ 2 2)
    (he₁_grad : (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2 e₁H2) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo 0 π)]
      fun x ↦ -(FourierSeries.intervalCosineWaveNumber 0 π 1 ^ 2) *
        FourierSeries.intervalCosineMode 0 π 1 x)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hbc : ∀ t : ℝ, deriv (fun x ↦ φ (t, x)) 0 = 0 ∧ deriv (fun x ↦ φ (t, x)) π = 0) :
    (∫ t in Ioi (0 : ℝ), ∫ x in (0 : ℝ)..π,
      (detVelU t x * iteratedDeriv 2 (fun s ↦ φ (s, x)) t +
        1 ^ 2 * TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2
          (constWkp π 2 + Real.sin t • e₁H2)) x *
          iteratedDeriv 2 (fun y ↦ φ (t, y)) x +
        (0 : ℝ) * φ (t, x))) -
      (∫ x in (0 : ℝ)..π, FourierSeries.intervalCosineModeLp 0 π 1 x * φ (0, x)) +
      (∫ x in (0 : ℝ)..π, TauCeti.Wkp.value 2 (constWkp π 2) x *
        deriv (fun s ↦ φ (s, x)) 0) = 0 := by
  obtain ⟨R, hR, hvan⟩ := hasCompactSupport_time_cutoff hφc
  obtain ⟨hd1_c, hd2t_c, _⟩ := continuous_partial_time_derivs hφ
  let e₁ := FourierSeries.intervalCosineMode 0 π 1
  have hlam1 : FourierSeries.intervalCosineWaveNumber 0 π 1 = 1 := by
    rw [FourierSeries.intervalCosineWaveNumber_def]; simp [Real.pi_ne_zero]
  let G : ℝ → ℝ → ℝ := fun t x ↦
    (2 + Real.sin t * e₁ x) * iteratedDeriv 2 (fun s ↦ φ (s, x)) t +
      Real.sin t * e₁ x * φ (t, x)
  have hspatial_t : ∀ t : ℝ, ∫ x in (0 : ℝ)..π,
      (detVelU t x * iteratedDeriv 2 (fun s ↦ φ (s, x)) t +
        1 ^ 2 * TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2
          (constWkp π 2 + Real.sin t • e₁H2)) x *
          iteratedDeriv 2 (fun y ↦ φ (t, y)) x +
        (0 : ℝ) * φ (t, x)) = ∫ x in (0 : ℝ)..π, G t x := fun t ↦ by
    have hgrad_eq : TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2
        (constWkp π 2 + Real.sin t • e₁H2)) =
        Real.sin t • TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2 e₁H2) := by
      rw [map_add, ← TauCeti.W1p.gradientL_apply, map_add, TauCeti.W1p.gradientL_apply,
        TauCeti.W1p.gradientL_apply, gradient_derivW1pL_constWkp, zero_add,
        map_smul, ← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
    have hae_grad : (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2
        (constWkp π 2 + Real.sin t • e₁H2)) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo 0 π)] fun x ↦ -(Real.sin t * e₁ x) := by
      rw [hgrad_eq]
      filter_upwards [Lp.coeFn_smul (Real.sin t)
        (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2 e₁H2)), he₁_grad] with x hs hg
      rw [hs, Pi.smul_apply, smul_eq_mul, hg, hlam1]; ring
    have hcont_t : ContDiff ℝ ∞ (fun y ↦ φ (t, y)) :=
      hφ.comp (contDiff_const.prodMk contDiff_id)
    have hi1 : IntervalIntegrable
        (fun x ↦ detVelU t x * iteratedDeriv 2 (fun s ↦ φ (s, x)) t) volume 0 π := by
      have hc : Continuous fun x ↦ detVelU t x :=
        continuous_const.add (continuous_const.mul (FourierSeries.continuous_intervalCosineMode 0
            π 1))
      exact (hc.mul (hd2t_c.comp (continuous_const.prodMk continuous_id'))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun x ↦ 1 ^ 2 * TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2
          (constWkp π 2 + Real.sin t • e₁H2)) x *
          iteratedDeriv 2 (fun y ↦ φ (t, y)) x) volume 0 π := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le]
      have hcongr : (fun x ↦
          1 ^ 2 * TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2
            (constWkp π 2 + Real.sin t • e₁H2)) x *
            iteratedDeriv 2 (fun y ↦ φ (t, y)) x) =ᵐ[volume.restrict (Ioo 0 π)]
          fun x ↦ -(Real.sin t * e₁ x) * iteratedDeriv 2 (fun y ↦ φ (t, y)) x := by
        filter_upwards [hae_grad] with x hx; rw [hx]; ring
      have h1 : Continuous fun x ↦ -(Real.sin t * e₁ x) :=
        (continuous_const.mul (FourierSeries.continuous_intervalCosineMode 0 π 1)).neg
      have h2 : Continuous fun x ↦ iteratedDeriv 2 (fun y ↦ φ (t, y)) x :=
        hcont_t.continuous_iteratedDeriv 2 (by simp)
      exact ((h1.mul h2).continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self).congr hcongr.symm
    have hi3 : IntervalIntegrable (fun x ↦ (0 : ℝ) * φ (t, x)) volume 0 π := by
      simp [intervalIntegrable_const]
    have hibp := integral_mode_secondDeriv_mul_iteratedDeriv_two Real.pi_pos 1 hcont_t
      (hbc t).1 (hbc t).2
    rw [hlam1] at hibp
    have hterm2 : ∫ x in (0 : ℝ)..π,
        1 ^ 2 * TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2
          (constWkp π 2 + Real.sin t • e₁H2)) x *
          iteratedDeriv 2 (fun y ↦ φ (t, y)) x =
        ∫ x in (0 : ℝ)..π, Real.sin t * e₁ x * φ (t, x) := by
      have hae_int : ∫ x in (0 : ℝ)..π,
          1 ^ 2 * TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2
            (constWkp π 2 + Real.sin t • e₁H2)) x *
            iteratedDeriv 2 (fun y ↦ φ (t, y)) x =
          Real.sin t * ∫ x in (0 : ℝ)..π,
            (-(1 ^ 2) * e₁ x) * iteratedDeriv 2 (fun y ↦ φ (t, y)) x := by
        rw [← intervalIntegral.integral_const_mul,
          intervalIntegral.integral_of_le Real.pi_pos.le,
          intervalIntegral.integral_of_le Real.pi_pos.le,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        refine integral_congr_ae ?_
        filter_upwards [hae_grad] with x hx; rw [hx]; ring
      have hrhs_int : ∫ x in (0 : ℝ)..π, Real.sin t * e₁ x * φ (t, x) =
          Real.sin t * ∫ x in (0 : ℝ)..π, e₁ x * φ (t, x) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun x _ ↦ by ring
      rw [hae_int, hibp, hrhs_int]; ring
    have hi_rhs2 : IntervalIntegrable (fun x ↦ Real.sin t * e₁ x * φ (t, x)) volume 0 π :=
      ((continuous_const.mul (FourierSeries.continuous_intervalCosineMode 0 π 1)).mul
        (hφ.continuous.comp (continuous_const.prodMk continuous_id'))).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
      show (∫ x in (0 : ℝ)..π, (0 : ℝ) * φ (t, x)) = 0 by simp, add_zero, hterm2,
      ← intervalIntegral.integral_add hi1 hi_rhs2]
    rfl
  simp_rw [hspatial_t]
  have hGc : Continuous (Function.uncurry G) :=
    ((continuous_const.add ((Real.continuous_sin.comp continuous_fst).mul
      ((FourierSeries.continuous_intervalCosineMode 0 π 1).comp continuous_snd))).mul hd2t_c).add
    (((Real.continuous_sin.comp continuous_fst).mul
      ((FourierSeries.continuous_intervalCosineMode 0 π 1).comp continuous_snd)).mul hφ.continuous)
  have hvanG : ∀ t ≥ R, ∀ x ∈ Icc (0 : ℝ) π, G t x = 0 := fun t ht x _ ↦ by
    obtain ⟨h0, _, h2⟩ := hvan t ht x; simp [G, h0, h2]
  rw [integral_Ioi_intervalIntegral_swap Real.pi_pos hR
    (integrable_prod_of_continuousOn Real.pi_pos hR hGc.continuousOn) hvanG]
  have htime : ∀ x ∈ Icc (0 : ℝ) π, ∫ t in (0 : ℝ)..R, G t x =
      e₁ x * φ (0, x) - 2 * deriv (fun s ↦ φ (s, x)) 0 := fun x _ ↦ by
    let φx : ℝ → ℝ := fun s ↦ φ (s, x)
    have hφx : ContDiff ℝ ∞ φx := hφ.comp (contDiff_id.prodMk contDiff_const)
    have hRx := hvan R le_rfl x
    have hi1 : IntervalIntegrable (fun t ↦ 2 * deriv (deriv φx) t) volume 0 R :=
      (continuous_const.mul
        (((contDiff_infty_iff_deriv.mp hφx).2).continuous_deriv (by simp))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t ↦ (Real.sin t * e₁ x) * deriv (deriv φx) t) volume 0 R :=
      ((Real.continuous_sin.mul continuous_const).mul
        (((contDiff_infty_iff_deriv.mp hφx).2).continuous_deriv (by simp))).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun t ↦ Real.sin t * e₁ x * φx t) volume 0 R :=
      ((Real.continuous_sin.mul continuous_const).mul hφx.continuous).intervalIntegrable _ _
    have hcongr_G : ∫ t in (0 : ℝ)..R, G t x =
        (∫ t in (0 : ℝ)..R, 2 * deriv (deriv φx) t) +
          (∫ t in (0 : ℝ)..R, (Real.sin t * e₁ x) * deriv (deriv φx) t) +
          ∫ t in (0 : ℝ)..R, Real.sin t * e₁ x * φx t := by
      have hpt : ∫ t in (0 : ℝ)..R, G t x = ∫ t in (0 : ℝ)..R,
          (2 * deriv (deriv φx) t + (Real.sin t * e₁ x) * deriv (deriv φx) t +
            Real.sin t * e₁ x * φx t) :=
        intervalIntegral.integral_congr fun t _ ↦ by
          simp only [G, φx, iteratedDeriv_succ, iteratedDeriv_zero]; ring
      rw [hpt, intervalIntegral.integral_add (hi1.add hi2) hi3,
        intervalIntegral.integral_add hi1 hi2]
    have hint1 : ∫ t in (0 : ℝ)..R, 2 * deriv (deriv φx) t = -(2 * deriv φx 0) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_deriv_eq_sub
        (fun t _ ↦ ((contDiff_infty_iff_deriv.mp hφx).2).differentiable (by simp) t)
        ((((contDiff_infty_iff_deriv.mp hφx).2).continuous_deriv (by simp)).intervalIntegrable
          _ _), hRx.2.1, zero_sub]; ring
    have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := 0) (b := R) (u := fun t ↦ Real.sin t * e₁ x) (v := deriv φx)
      (u' := fun t ↦ Real.cos t * e₁ x) (v' := deriv (deriv φx))
      (fun t _ ↦ (Real.hasDerivAt_sin t).mul_const _)
      (fun t _ ↦ (((contDiff_infty_iff_deriv.mp hφx).2).differentiable (by simp) t).hasDerivAt)
      ((Real.continuous_cos.mul continuous_const).intervalIntegrable _ _)
      ((((contDiff_infty_iff_deriv.mp hφx).2).continuous_deriv (by simp)).intervalIntegrable _ _)
    have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := 0) (b := R) (u := fun t ↦ Real.cos t * e₁ x) (v := φx)
      (u' := fun t ↦ -Real.sin t * e₁ x) (v' := deriv φx)
      (fun t _ ↦ by simpa [neg_mul] using (Real.hasDerivAt_cos t).mul_const _)
      (fun t _ ↦ (hφx.differentiable (by simp) t).hasDerivAt)
      ((Real.continuous_sin.neg.mul continuous_const).intervalIntegrable _ _)
      ((hφx.continuous_deriv (by simp)).intervalIntegrable _ _)
    have hneg : ∫ t in (0 : ℝ)..R, (-Real.sin t * e₁ x) * φx t =
        -∫ t in (0 : ℝ)..R, Real.sin t * e₁ x * φx t := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hRx.2.1, Real.sin_zero, zero_mul, mul_zero, zero_mul, sub_self, zero_sub] at hibp1
    rw [show φx R = 0 from hRx.1, Real.cos_zero, one_mul, mul_zero, zero_sub, hneg] at hibp2
    rw [hcongr_G, hint1, hibp1, hibp2]; ring
  have hcongr_x : ∫ x in (0 : ℝ)..π, ∫ t in (0 : ℝ)..R, G t x =
      ∫ x in (0 : ℝ)..π, (e₁ x * φ (0, x) - 2 * deriv (fun s ↦ φ (s, x)) 0) :=
    intervalIntegral.integral_congr fun x hx ↦ htime x (uIcc_of_le Real.pi_pos.le ▸ hx)
  have hi_a : IntervalIntegrable (fun x ↦ e₁ x * φ (0, x)) volume 0 π :=
    ((FourierSeries.continuous_intervalCosineMode 0 π 1).mul
      (hφ.continuous.comp (continuous_const.prodMk continuous_id'))).intervalIntegrable _ _
  have hi_b : IntervalIntegrable (fun x ↦ 2 * deriv (fun s ↦ φ (s, x)) 0) volume 0 π :=
    (continuous_const.mul
      (hd1_c.comp (continuous_const.prodMk continuous_id'))).intervalIntegrable _ _
  have hv₁_int : ∫ x in (0 : ℝ)..π, (FourierSeries.intervalCosineModeLp 0 π 1 : ℝ → ℝ) x *
      φ (0, x) =
      ∫ x in (0 : ℝ)..π, e₁ x * φ (0, x) := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_of_le Real.pi_pos.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [FourierSeries.coeFn_intervalCosineModeLp 0 π 1] with x hx; rw [hx]
  have hv₀_int : ∫ x in (0 : ℝ)..π, TauCeti.Wkp.value 2 (constWkp π 2) x *
      deriv (fun s ↦ φ (s, x)) 0 =
      ∫ x in (0 : ℝ)..π, 2 * deriv (fun s ↦ φ (s, x)) 0 := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_of_le Real.pi_pos.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, value_constWkp]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_constLp π 2] with x hx; rw [hx]
  rw [hcongr_x, intervalIntegral.integral_sub hi_a hi_b, hv₁_int, hv₀_int]; ring

private lemma detVelU_energy_eq
    (e₁H2 : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) π, isOpen_Ioo⟩ 2 2)
    (he₁_val : (TauCeti.Wkp.value 2 e₁H2 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 π)]
      FourierSeries.intervalCosineMode 0 π 1)
    (he₁_bc0 : TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos e₁H2
      ⟨0, left_mem_Icc.2 Real.pi_pos.le⟩ = 0)
    (he₁_bcL : TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos e₁H2
      ⟨π, right_mem_Icc.2 Real.pi_pos.le⟩ = 0) (t : ℝ) :
    beamEnergy π 1 1 (Real.cos t • FourierSeries.intervalCosineModeLp 0 π 1)
      (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2 (constWkp π 2 + Real.sin t • e₁H2)))
      (detVelU t) = (π + 1) / 2 := by
  have hlam1 : FourierSeries.intervalCosineWaveNumber 0 π 1 = 1 := by
    rw [FourierSeries.intervalCosineWaveNumber_def]; simp [Real.pi_ne_zero]
  have hneum : TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos
        (constWkp π 2 + Real.sin t • e₁H2) ⟨0, left_mem_Icc.2 Real.pi_pos.le⟩ = 0 ∧
      TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos
        (constWkp π 2 + Real.sin t • e₁H2) ⟨π, right_mem_Icc.2 Real.pi_pos.le⟩ = 0 := by
    simp only [map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      derivIntervalRepresentativeL_constWkp Real.pi_pos 2, he₁_bc0, he₁_bcL, smul_zero, add_zero,
      and_self]
  have hphi_int : IntervalIntegrable (fun x ↦ phiPotential 1 (detVelU t x)) volume 0 π := by
    have hc : Continuous (detVelU t) :=
      continuous_const.add (continuous_const.mul (FourierSeries.continuous_intervalCosineMode 0 π
          1))
    exact ((continuous_phiPotential 1).comp hc).intervalIntegrable _ _
  have hphi_eq : ∫ x in (0 : ℝ)..π, phiPotential 1 (detVelU t x) = π / 2 := by
    have hcongr : ∫ x in (0 : ℝ)..π, phiPotential 1 (detVelU t x) =
        ∫ _ in (0 : ℝ)..π, (1 / 2 : ℝ) :=
      intervalIntegral.integral_congr fun x _ ↦ by
        simp [phiPotential_of_one_lt_abs (detVelU_one_lt_abs t x)]
    rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  have hkb := hasSum_kinetic_plus_bending (κ₁ := 1) Real.pi_pos
    (constWkp π 2 + Real.sin t • e₁H2) hneum.1 hneum.2
    (Real.cos t • FourierSeries.intervalCosineModeLp 0 π 1)
  have hterm : ∀ k : ℕ,
      ((FourierSeries.intervalCosineBasis Real.pi_pos).repr
          (Real.cos t • FourierSeries.intervalCosineModeLp 0 π 1) k ^ 2 +
        1 ^ 2 * FourierSeries.intervalCosineWaveNumber 0 π k ^ 4 *
          (FourierSeries.intervalCosineBasis Real.pi_pos).repr
            (TauCeti.Wkp.value 2 (constWkp π 2 + Real.sin t • e₁H2)) k ^ 2) / 2 =
        if k = 1 then 1 / 2 else 0 := fun k ↦ by
    have hv_rep : (FourierSeries.intervalCosineBasis Real.pi_pos).repr
        (Real.cos t • FourierSeries.intervalCosineModeLp 0 π 1) k =
        if k = 1 then Real.cos t else 0 := by
      rw [(FourierSeries.intervalCosineBasis Real.pi_pos).repr_apply_apply,
        FourierSeries.intervalCosineBasis_apply, real_inner_smul_right,
        FourierSeries.inner_intervalCosineModeLp Real.pi_pos k 1]
      by_cases hk : k = 1
      · subst hk; simp
      · simp [hk]
    have hu_rep : (FourierSeries.intervalCosineBasis Real.pi_pos).repr
          (TauCeti.Wkp.value 2 (constWkp π 2 + Real.sin t • e₁H2)) k =
        if k = 0 then 2 * Real.sqrt π else if k = 1 then Real.sin t else 0 := by
      rw [← TauCeti.Wkp.valueL_apply, map_add, map_smul, TauCeti.Wkp.valueL_apply,
        TauCeti.Wkp.valueL_apply, value_constWkp,
        Lp.ext (he₁_val.trans (FourierSeries.coeFn_intervalCosineModeLp 0 π 1).symm),
        (FourierSeries.intervalCosineBasis Real.pi_pos).repr_apply_apply,
        inner_add_right, real_inner_smul_right,
        ← (FourierSeries.intervalCosineBasis Real.pi_pos).repr_apply_apply,
        intervalCosineBasis_repr_constLp Real.pi_pos,
        FourierSeries.intervalCosineBasis_apply,
            FourierSeries.inner_intervalCosineModeLp Real.pi_pos k 1]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · by_cases hk1 : k = 1
        · subst hk1; simp
        · simp [hk0, hk1]
    rw [hv_rep, hu_rep]
    by_cases hk : k = 1
    · subst hk
      simp only [↓reduceIte, one_ne_zero, hlam1, one_pow, mul_one]
      linarith [Real.sin_sq_add_cos_sq t]
    · by_cases hk0 : k = 0
      · subst hk0; simp
      · simp [hk, hk0]
  have hhs_val := (hkb.congr_fun fun k ↦ (hterm k).symm).unique (hasSum_ite_eq 1 (1 / 2 : ℝ))
  rw [beamEnergy_eq_split Real.pi_pos _ _ hphi_int, hphi_eq, hhs_val]; ring

private lemma detVelU_isDissipativeSolution
    (e₁H2 : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) π, isOpen_Ioo⟩ 2 2)
    (he₁_val : (TauCeti.Wkp.value 2 e₁H2 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 π)]
      FourierSeries.intervalCosineMode 0 π 1)
    (he₁_grad : (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2 e₁H2) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo 0 π)]
      fun x ↦ -(FourierSeries.intervalCosineWaveNumber 0 π 1 ^ 2) *
        FourierSeries.intervalCosineMode 0 π 1 x)
    (he₁_bc0 : TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos e₁H2
      ⟨0, left_mem_Icc.2 Real.pi_pos.le⟩ = 0)
    (he₁_bcL : TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos e₁H2
      ⟨π, right_mem_Icc.2 Real.pi_pos.le⟩ = 0) :
    IsDissipativeSolution π 1 1 Real.pi_pos (constWkp π 2)
      (FourierSeries.intervalCosineModeLp 0 π 1) detVelU
      (fun t ↦ constWkp π 2 + Real.sin t • e₁H2)
      (fun t ↦ Real.cos t • FourierSeries.intervalCosineModeLp 0 π 1) (fun _ _ ↦ 0) := by
  let e₁Lp := FourierSeries.intervalCosineModeLp 0 π 1
  let uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) π, isOpen_Ioo⟩ 2 2 :=
    fun t ↦ constWkp π 2 + Real.sin t • e₁H2
  let u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) π)) := fun t ↦ Real.cos t • e₁Lp
  have hC0 : ContinuousOn (Function.uncurry detVelU) (Ici 0 ×ˢ Icc 0 π) :=
    (continuous_const.add ((Real.continuous_sin.comp continuous_fst).mul
      ((FourierSeries.continuous_intervalCosineMode 0 π 1).comp continuous_snd))).continuousOn
  have hae_val : ∀ t : ℝ,
      (TauCeti.Wkp.value 2 (uH2 t) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 π)] detVelU t := fun t ↦ by
    dsimp only [uH2]
    rw [← TauCeti.Wkp.valueL_apply, map_add, map_smul, TauCeti.Wkp.valueL_apply,
      TauCeti.Wkp.valueL_apply, value_constWkp]
    filter_upwards [Lp.coeFn_add (constLp π 2) (Real.sin t • TauCeti.Wkp.value 2 e₁H2),
      coeFn_constLp π 2, Lp.coeFn_smul (Real.sin t) (TauCeti.Wkp.value 2 e₁H2), he₁_val]
      with x hadd hc hs he
    rw [detVelU, hadd, Pi.add_apply, hc, hs, Pi.smul_apply, smul_eq_mul, he]
  have hwd : TauCeti.HasWeakLineDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩
      (fun t ↦ TauCeti.Wkp.value 2 (uH2 t)) u_t 1 := by
    have hval_eq : (fun t ↦ TauCeti.Wkp.value 2 (uH2 t)) =
        fun t ↦ constLp π 2 + Real.sin t • e₁Lp := by
      ext1 t; dsimp only [uH2, e₁Lp]
      rw [← TauCeti.Wkp.valueL_apply, map_add, map_smul, TauCeti.Wkp.valueL_apply,
        TauCeti.Wkp.valueL_apply, value_constWkp,
        Lp.ext (he₁_val.trans (FourierSeries.coeFn_intervalCosineModeLp 0 π 1).symm)]
    have hc1 : Continuous fun t ↦ constLp π 2 + Real.sin t • e₁Lp :=
      continuous_const.add (Real.continuous_sin.smul continuous_const)
    have hc2 : Continuous u_t := Real.continuous_cos.smul continuous_const
    rw [hval_eq]
    exact TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (hc1.continuousOn.locallyIntegrableOn measurableSet_Ioi)
      (hc2.continuousOn.locallyIntegrableOn measurableSet_Ioi) fun t _ ↦ by
        simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
          ((Real.hasDerivAt_sin t).smul_const e₁Lp |>.const_add
            (constLp π 2)).hasFDerivAt.hasLineDerivAt 1
  have hmem_ut : MemLp u_t ⊤ (volume.restrict (Ioi 0)) := by
    refine memLp_top_of_bound (Real.continuous_cos.smul continuous_const).aestronglyMeasurable
      ‖e₁Lp‖ (ae_of_all _ fun t ↦ ?_)
    dsimp only [u_t]; rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one t)
  have hmem_uxx : MemLp
      (fun t ↦ TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2 (uH2 t))) ⊤
      (volume.restrict (Ioi 0)) := by
    let g₁ := TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2 e₁H2)
    have hfn : (fun t ↦ TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2 (uH2 t))) =
        fun t ↦ Real.sin t • g₁ := funext fun t ↦ by
      dsimp only [uH2]
      rw [map_add, ← TauCeti.W1p.gradientL_apply, map_add, TauCeti.W1p.gradientL_apply,
        TauCeti.W1p.gradientL_apply, gradient_derivW1pL_constWkp, zero_add,
        map_smul, ← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
    rw [hfn]
    refine memLp_top_of_bound (Real.continuous_sin.smul continuous_const).aestronglyMeasurable
      ‖g₁‖ (ae_of_all _ fun t ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one t)
  have hmem_uH2 : ∀ T > 0, MemLp uH2 ⊤ (volume.restrict (Ioo 0 T)) := fun _ _ ↦ by
    have hc : Continuous uH2 := continuous_const.add (Real.continuous_sin.smul continuous_const)
    refine memLp_top_of_bound hc.aestronglyMeasurable (‖constWkp π 2‖ + ‖e₁H2‖)
      (ae_of_all _ fun t ↦ ?_)
    dsimp only [uH2]
    have hsm : ‖Real.sin t • e₁H2‖ ≤ ‖e₁H2‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one t)
    linarith [norm_add_le (constWkp π 2) (Real.sin t • e₁H2)]
  have hneum : ∀ t : ℝ,
      TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos (uH2 t)
          ⟨0, left_mem_Icc.2 Real.pi_pos.le⟩ = 0 ∧
      TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos (uH2 t)
          ⟨π, right_mem_Icc.2 Real.pi_pos.le⟩ = 0 := fun t ↦ by
    dsimp only [uH2]
    simp only [map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      derivIntervalRepresentativeL_constWkp Real.pi_pos 2, he₁_bc0, he₁_bcL, smul_zero, add_zero,
      and_self]
  have hE0 : beamInitialEnergy π 1 1 (constWkp π 2) e₁Lp = (π + 1) / 2 := by
    have hdiff : beamInitialEnergy π 1 1 (constWkp π 2) e₁Lp =
        beamEnergy π 1 1 (u_t 0) (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2 (uH2 0)))
          (detVelU 0) := by
      have huH2_0 : uH2 0 = constWkp π 2 := by dsimp only [uH2]; simp
      have hut_0 : u_t 0 = e₁Lp := by dsimp only [u_t]; rw [Real.cos_zero, one_smul]
      rw [beamInitialEnergy_def, huH2_0, hut_0, beamEnergy_def, beamEnergy_def,
        intervalIntegral.integral_of_le Real.pi_pos.le,
        intervalIntegral.integral_of_le Real.pi_pos.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, value_constWkp]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_constLp π 2] with x hx
      simp [detVelU, hx]
    rw [hdiff, detVelU_energy_eq e₁H2 he₁_val he₁_bc0 he₁_bcL 0]
  rw [isDissipativeSolution_iff]
  exact ⟨hC0, ae_of_all _ hae_val, hwd, hmem_ut, hmem_uxx, hmem_uH2, ae_of_all _ hneum,
    (continuous_const : Continuous fun _ : ℝ × ℝ ↦ (0 : ℝ)).aestronglyMeasurable,
    ae_of_all _ fun ⟨t, x⟩ ↦ (inFilippovSubdiffPhiPrime_of_one_lt_abs (detVelU_one_lt_abs t x)).mpr
      rfl,
    fun φ hφ hφc hbc ↦ detVelU_weak_eq e₁H2 he₁_grad hφ hφc hbc,
    ae_of_all _ fun t ↦ by rw [detVelU_energy_eq e₁H2 he₁_val he₁_bc0 he₁_bcL t, hE0]⟩

private lemma detVelU_modeCoeff_one (t : ℝ) : modeCoeff π detVelU 1 t = Real.sin t := by
  obtain ⟨e₁H2, he₁_val, _, _, _, _, _⟩ := intervalCosineMode_wkp Real.pi_pos 1
  have hae : (TauCeti.Wkp.value 2 (constWkp π 2 + Real.sin t • e₁H2) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo 0 π)] detVelU t := by
    rw [← TauCeti.Wkp.valueL_apply, map_add, map_smul, TauCeti.Wkp.valueL_apply,
      TauCeti.Wkp.valueL_apply, value_constWkp]
    filter_upwards [Lp.coeFn_add (constLp π 2) (Real.sin t • TauCeti.Wkp.value 2 e₁H2),
      coeFn_constLp π 2, Lp.coeFn_smul (Real.sin t) (TauCeti.Wkp.value 2 e₁H2), he₁_val]
      with x hadd hc hs he
    rw [detVelU, hadd, Pi.add_apply, hc, hs, Pi.smul_apply, smul_eq_mul, he]
  rw [modeCoeff_eq_repr_of_ae Real.pi_pos hae 1, ← TauCeti.Wkp.valueL_apply, map_add, map_smul,
    TauCeti.Wkp.valueL_apply, TauCeti.Wkp.valueL_apply, value_constWkp,
    Lp.ext (he₁_val.trans (FourierSeries.coeFn_intervalCosineModeLp 0 π 1).symm),
    (FourierSeries.intervalCosineBasis Real.pi_pos).repr_apply_apply,
    inner_add_right, real_inner_smul_right,
    ← (FourierSeries.intervalCosineBasis Real.pi_pos).repr_apply_apply,
    intervalCosineBasis_repr_constLp Real.pi_pos,
    FourierSeries.intervalCosineBasis_apply,
        FourierSeries.inner_intervalCosineModeLp Real.pi_pos 1 1]
  simp

/-- **Counterexample to the detached initial-velocity expansion:**
On `(0, π)` with `κ₁ = 1, κ₂ = 1`, `u(t, x) = 2 + sin t * e₁(x)` is a genuine globally detached
(`|u| > 1` everywhere) dissipative weak solution with `v₀ = 2`, `v₁ = e₁`, and `E[u](t) = (π+1)/2`,
for which no constants `(B, ψ, C₀, C₁)` satisfy the detached trajectory formula together with
the attached-frequency initial velocity series `-∑ Bₙ ωₙ sin(ψₙ) eₙ` (since `ω₁ = √2 ≠ 1 = ν₁`). -/
theorem erratum_lemma_detached_initial_vel_counterexample :
    ∃ (v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) π, isOpen_Ioo⟩ 2 2)
      (v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) π)))
      (u : ℝ → ℝ → ℝ)
      (uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) π, isOpen_Ioo⟩ 2 2)
      (u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) π)))
      (h_u : ℝ → ℝ → ℝ),
      IsDissipativeSolution π 1 1 Real.pi_pos v₀ v₁ u uH2 u_t h_u ∧
      (∀ t : ℝ, ∀ x : ℝ, 1 < |u t x|) ∧
      ¬ ∃ (B ψ : ℕ → ℝ) (C₀ C₁ : ℝ),
        HasSum (fun n : ℕ ↦ (B (n + 1) * Real.cos (ψ (n + 1))) •
            FourierSeries.intervalCosineModeLp 0 π (n + 1))
          (TauCeti.Wkp.value 2 v₀ - C₀ • FourierSeries.intervalCosineModeLp 0 π 0) ∧
        HasSum (fun n : ℕ ↦
            (-(B (n + 1) * attachedFreq π 1 1 (n + 1) * Real.sin (ψ (n + 1)))) •
            FourierSeries.intervalCosineModeLp 0 π (n + 1))
          (v₁ - C₁ • FourierSeries.intervalCosineModeLp 0 π 0) ∧
        (∀ᵐ t ∂(volume.restrict (Ioi 0)),
          modeCoeff π u 0 t = C₀ + C₁ * t ∧
          ∀ n : ℕ, 0 < n →
            modeCoeff π u n t = B n * Real.cos (detachedFreq π 1 n * t + ψ n)) := by
  obtain ⟨e₁H2, he₁_val, _, _, he₁_grad, he₁_bc0, he₁_bcL⟩ := intervalCosineMode_wkp Real.pi_pos 1
  let e₁Lp := FourierSeries.intervalCosineModeLp 0 π 1
  refine ⟨constWkp π 2, e₁Lp, detVelU, fun t ↦ constWkp π 2 + Real.sin t • e₁H2,
    fun t ↦ Real.cos t • e₁Lp, fun _ _ ↦ 0,
    detVelU_isDissipativeSolution e₁H2 he₁_val he₁_grad he₁_bc0 he₁_bcL,
    detVelU_one_lt_abs, ?_⟩
  rintro ⟨B, ψ, C₀, C₁, hv₀_sum, hv₁_sum, htraj⟩
  have hlam1 : FourierSeries.intervalCosineWaveNumber 0 π 1 = 1 := by
    rw [FourierSeries.intervalCosineWaveNumber_def]; simp [Real.pi_ne_zero]
  have he₁_repr_v₀ :
      ⟪e₁Lp, TauCeti.Wkp.value 2 (constWkp π 2) - C₀ • FourierSeries.intervalCosineModeLp 0 π 0⟫ =
          0 := by
    dsimp only [e₁Lp]
    rw [inner_sub_right, real_inner_smul_right, value_constWkp,
      ← FourierSeries.intervalCosineBasis_apply Real.pi_pos 1,
      ← (FourierSeries.intervalCosineBasis Real.pi_pos).repr_apply_apply,
      intervalCosineBasis_repr_constLp Real.pi_pos, FourierSeries.intervalCosineBasis_apply,
      FourierSeries.inner_intervalCosineModeLp Real.pi_pos 1 0]
    simp
  have he₁_repr_v₁ : ⟪e₁Lp, e₁Lp - C₁ • FourierSeries.intervalCosineModeLp 0 π 0⟫ = 1 := by
    dsimp only [e₁Lp]
    rw [inner_sub_right, real_inner_smul_right,
      FourierSeries.inner_intervalCosineModeLp Real.pi_pos 1 1,
      FourierSeries.inner_intervalCosineModeLp Real.pi_pos 1 0]
    simp
  have hv₀_coeff : B 1 * Real.cos (ψ 1) = 0 := by
    have hts := ((innerSL ℝ e₁Lp).hasSum hv₀_sum).tsum_eq.symm
    rw [innerSL_apply_apply, he₁_repr_v₀] at hts
    have hterm : (fun n : ℕ ↦ (innerSL ℝ e₁Lp)
        ((B (n + 1) * Real.cos (ψ (n + 1))) • FourierSeries.intervalCosineModeLp 0 π (n + 1))) =
        fun n : ℕ ↦ if n = 0 then B 1 * Real.cos (ψ 1) else 0 := by
      ext n; dsimp only [e₁Lp]
      rw [innerSL_apply_apply, real_inner_smul_right,
        FourierSeries.inner_intervalCosineModeLp Real.pi_pos 1 (n + 1)]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · simp [hn.ne']
    rw [hterm, tsum_ite_eq] at hts; exact hts.symm
  have hv₁_coeff : -(B 1 * attachedFreq π 1 1 1 * Real.sin (ψ 1)) = 1 := by
    have hts := ((innerSL ℝ e₁Lp).hasSum hv₁_sum).tsum_eq.symm
    rw [innerSL_apply_apply, he₁_repr_v₁] at hts
    have hterm : (fun n : ℕ ↦ (innerSL ℝ e₁Lp)
        ((-(B (n + 1) * attachedFreq π 1 1 (n + 1) * Real.sin (ψ (n + 1)))) •
          FourierSeries.intervalCosineModeLp 0 π (n + 1))) =
        fun n : ℕ ↦ if n = 0 then -(B 1 * attachedFreq π 1 1 1 * Real.sin (ψ 1)) else 0 := by
      ext n; dsimp only [e₁Lp]
      rw [innerSL_apply_apply, real_inner_smul_right,
        FourierSeries.inner_intervalCosineModeLp Real.pi_pos 1 (n + 1)]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · simp [hn.ne']
    rw [hterm, tsum_ite_eq] at hts; exact hts.symm
  have hsubIoi : Ioo (π / 4) (3 * π / 4) ⊆ Ioi (0 : ℝ) := fun _ ht ↦
    lt_trans (by positivity) ht.1
  have htraj' := ae_restrict_of_ae_restrict_of_subset hsubIoi htraj
  have hne : (ae (volume.restrict (Ioo (π / 4) (3 * π / 4)))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioo]
    simp [ENNReal.ofReal_eq_zero]; linarith [Real.pi_pos]
  obtain ⟨t, ht_mem, ht_tr⟩ := ((ae_restrict_mem measurableSet_Ioo).and htraj').exists
  have hν1 : detachedFreq π 1 1 = 1 := by rw [detachedFreq_def, hlam1]; norm_num
  have ht1 := ht_tr.2 1 one_pos
  rw [detVelU_modeCoeff_one t, hν1, one_mul, Real.cos_add] at ht1
  have hsin_eq : Real.sin t = -(B 1 * Real.sin (ψ 1)) * Real.sin t := by
    calc
      Real.sin t = B 1 * (Real.cos t * Real.cos (ψ 1) - Real.sin t * Real.sin (ψ 1)) := ht1
      _ = (B 1 * Real.cos (ψ 1)) * Real.cos t - (B 1 * Real.sin (ψ 1)) * Real.sin t := by ring
      _ = -(B 1 * Real.sin (ψ 1)) * Real.sin t := by rw [hv₀_coeff]; ring
  have hsin_pos : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ht_mem.1, Real.pi_pos])
      (by linarith [ht_mem.2, Real.pi_pos])
  have hBsin : -(B 1 * Real.sin (ψ 1)) = 1 := mul_right_cancel₀ hsin_pos.ne' (by linarith)
  have hω1 : attachedFreq π 1 1 1 = Real.sqrt 2 := by rw [attachedFreq_def, hlam1]; norm_num
  have hsqrt2 : Real.sqrt 2 = 1 := by
    calc
      Real.sqrt 2 = Real.sqrt 2 * -(B 1 * Real.sin (ψ 1)) := by rw [hBsin, mul_one]
      _ = -(B 1 * attachedFreq π 1 1 1 * Real.sin (ψ 1)) := by rw [hω1]; ring
      _ = 1 := hv₁_coeff
  have hcontra : (2 : ℝ) = 1 := by
    have := congrArg (· ^ 2) hsqrt2
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_pow] at this
    exact this
  norm_num at hcontra

end ErratumDetachedInitialVel

section ErratumNonC1Vacuous

/-- **Vacuity of the non-`C¹` assumption in the detached-regime energy corollary:**
Under `0 < κ₁`, constant initial data `(c₀, c₁)` with `|c₀| < 1`, and full-interval detachment
`|u(tbar, x)| > 1` on `[0, L]` at some `tbar > 0`, no dissipative weak solution can fail to be
jointly `C¹([0, ∞) × [0, L])`. -/
theorem erratum_corollary_nonc1_vacuous
    {L κ₁ κ₂ : ℝ} {hL : 0 < L} (hκ₁ : 0 < κ₁)
    {v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {u : ℝ → ℝ → ℝ}
    {uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {h_u : ℝ → ℝ → ℝ}
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u)
    {c₀ c₁ : ℝ} (hc₀ : |c₀| < 1)
    (hv₀ : (TauCeti.Wkp.value 2 v₀ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)] fun _ ↦ c₀)
    (hv₁ : (v₁ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)] fun _ ↦ c₁)
    {tbar : ℝ} (htbar : 0 < tbar)
    (hdet : ∀ x ∈ Icc (0 : ℝ) L, 1 < |u tbar x|)
    (hnonc1 : ¬ IsC1BeamReg L u) : False :=
  hnonc1
    (h.c1_and_energyPreserving_and_const_of_const_init_of_detached
      hκ₁ hc₀ hv₀ hv₁ htbar hdet).1

end ErratumNonC1Vacuous

section ErratumDecayRate

private def lacCoeff (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, if n = lacIdx k then lacAmp k else 0

private lemma lacCoeff_nonneg (n : ℕ) : 0 ≤ lacCoeff n :=
  Finset.sum_nonneg fun k _ ↦ by
    split_ifs
    · exact (lacAmp_pos k).le
    · exact le_rfl

private lemma lacCoeff_lacIdx (k : ℕ) : lacCoeff (lacIdx k) = lacAmp k := by
  rw [lacCoeff, Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [lacIdx_strictMono.injective.ne hjk.symm]
  · intro hk; exact absurd (Finset.mem_range.mpr (lt_lacIdx k)) hk

private lemma lacCoeff_eq_zero_of_notMem {n : ℕ} (h : ∀ k : ℕ, n ≠ lacIdx k) :
    lacCoeff n = 0 :=
  Finset.sum_eq_zero fun k _ ↦ by simp [h k]

private lemma lacIdx_rpow_neg_five_halves (k : ℕ) :
    ((lacIdx k : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) = (1 / 2 : ℝ) ^ (10 * (k + 1)) := by
  have hcast : ((lacIdx k : ℕ) : ℝ) = ((4 : ℝ) ^ (k + 1)) ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul, lacIdx_def,
      Nat.cast_pow, Nat.cast_ofNat, show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num, ← pow_mul]
    congr 1; ring
  rw [hcast, ← Real.rpow_mul (by positivity),
    show (2 : ℝ) * -(5 / 2 : ℝ) = ((-5 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
    zpow_neg, show (5 : ℤ) = ((5 : ℕ) : ℤ) by rfl, zpow_natCast, ← pow_mul, ← inv_pow,
    show ((4 : ℝ)⁻¹) = (1 / 2 : ℝ) ^ 2 by norm_num, ← pow_mul]
  congr 1; ring

private lemma not_bound_five_halves_of_ge {B : ℕ → ℝ} (hle : ∀ k : ℕ, lacAmp k ≤ |B (lacIdx k)|) :
    ¬ ∃ C : ℝ, ∀ n : ℕ, 1 < n → |B n| ≤ C * (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
  rintro ⟨C, hC⟩
  obtain ⟨K, hCK⟩ := exists_nat_gt C
  have hk_pow : (K : ℝ) < (2 : ℝ) ^ (K + 1) := by
    have h1 : K < 2 ^ K := Nat.lt_pow_self (by norm_num : 1 < 2)
    have h2 : 2 ^ K < 2 ^ (K + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self K)
    exact_mod_cast h1.trans h2
  have hbd := hC (lacIdx K) (one_lt_lacIdx K)
  rw [lacIdx_rpow_neg_five_halves] at hbd
  have hamp := (hle K).trans hbd
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (10 * (K + 1)) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hamp hpos.le
  have hL : lacAmp K * (2 : ℝ) ^ (10 * (K + 1)) = (2 : ℝ) ^ (K + 1) := by
    rw [lacAmp_def]
    have hsplit : 10 * (K + 1) = 9 * (K + 1) + (K + 1) := by omega
    rw [hsplit, pow_add, ← mul_assoc, ← mul_pow]
    norm_num
  have hR : C * (1 / 2 : ℝ) ^ (10 * (K + 1)) * (2 : ℝ) ^ (10 * (K + 1)) = C := by
    rw [mul_assoc, ← mul_pow]
    norm_num
  linarith

/-- **Lacunary sequence counterexample to `∑ Bₙ² n⁴ < ∞ ⇒ Bₙ ≲ n^{-5/2}`:**
Setting `b(16^{k+1}) = 2^{-9(k+1)}` and `b(n) = 0` otherwise gives `b(n) ≥ 0` with
`∑_{n=1}^∞ b(n)² n⁴ = 1 / 3 < ∞`, while `n^{5/2} b(16^{k+1}) = 2^{k+1} → ∞`. -/
theorem erratum_sequence_decay_counterexample :
    ∃ b : ℕ → ℝ,
      (∀ n, 0 ≤ b n) ∧
      HasSum (fun n : ℕ ↦ b (n + 1) ^ 2 * ((n + 1 : ℝ) ^ 4)) (1 / 3) ∧
      ¬ ∃ C : ℝ, ∀ n : ℕ, 1 < n → |b n| ≤ C * (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
  refine ⟨lacCoeff, lacCoeff_nonneg, ?_, ?_⟩
  · let φ : ℕ → ℕ := fun k ↦ lacIdx k - 1
    have hφ_add : ∀ k : ℕ, φ k + 1 = lacIdx k := fun k ↦
      Nat.sub_add_cancel (one_lt_lacIdx k).le
    have hφ_inj : Function.Injective φ := fun m n hmn ↦
      lacIdx_strictMono.injective (by rw [← hφ_add m, ← hφ_add n, hmn])
    refine (hφ_inj.hasSum_iff (f := fun n : ℕ ↦ lacCoeff (n + 1) ^ 2 * ((n + 1 : ℝ) ^ 4))
      ?_).mp ?_
    · intro n hn
      have hnot : ∀ k : ℕ, n + 1 ≠ lacIdx k := fun k heq ↦
        hn ⟨k, by dsimp only [φ]; omega⟩
      simp [lacCoeff_eq_zero_of_notMem hnot]
    · refine hasSum_quarter_succ.congr_fun fun k ↦ ?_
      dsimp only [Function.comp_apply]
      have hcast_φ : (φ k : ℝ) + 1 = (lacIdx k : ℝ) := by exact_mod_cast hφ_add k
      rw [hφ_add k, lacCoeff_lacIdx, hcast_φ]
      have hcast : ((lacIdx k : ℕ) : ℝ) = (2 : ℝ) ^ (4 * (k + 1)) := by
        rw [lacIdx_def, Nat.cast_pow, Nat.cast_ofNat, show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num,
          ← pow_mul]
      rw [hcast, lacAmp_def, ← pow_mul, ← pow_mul,
        show 9 * (k + 1) * 2 = 16 * (k + 1) + 2 * (k + 1) by omega,
        show 4 * (k + 1) * 4 = 16 * (k + 1) by ring, pow_add, mul_right_comm, ← mul_pow,
        show (1 : ℝ) / 2 * 2 = 1 by norm_num, one_pow, one_mul, pow_mul]
      norm_num
  · exact not_bound_five_halves_of_ge fun k ↦ by
      rw [lacCoeff_lacIdx, abs_of_nonneg (lacAmp_pos k).le]

private lemma lacAmp_le_of_detached_traj {B ψ : ℕ → ℝ} {C₀ C₁ : ℝ}
    (htraj : ∀ t ∈ Ici (0 : ℝ),
      modeCoeff π lacU 0 t = C₀ + C₁ * t ∧
      ∀ n : ℕ, 0 < n →
        modeCoeff π lacU n t = B n * Real.cos (detachedFreq π 1 n * t + ψ n))
    (k : ℕ) : lacAmp k ≤ |B (lacIdx k)| := by
  let tk : ℝ := (π / 2) / lacFreq k
  have htk_nn : tk ∈ Ici (0 : ℝ) := div_nonneg (by positivity) (lacFreq_pos k).le
  have hmul_tk : lacFreq k * tk = π / 2 := mul_div_cancel₀ _ (lacFreq_pos k).ne'
  have hmode_k := (htraj tk htk_nn).2 (lacIdx k) (lt_trans zero_lt_one (one_lt_lacIdx k))
  rw [lacU_modeCoeff_eq, hmul_tk, Real.sin_pi_div_two, mul_one] at hmode_k
  have habs := congrArg abs hmode_k
  rw [abs_of_pos (lacAmp_pos k), abs_mul] at habs
  exact habs ▸ mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- **Counterexample to `Bₙ ≲ n^{-5/2}` for a genuine globally detached dissipative beam solution:**
Constructs a globally detached (`|u(t, x)| > 1` everywhere) dissipative weak solution
`lacU(t, x) = 10 + ∑_{k=0}^∞ 2^{-9(k+1)} sin(2^{8(k+1)} t) e_{16^{k+1}}(x)` on `(0, π)` with
`κ₁ = κ₂ = 1` whose detached spectral amplitudes satisfy `∑_{n=1}^∞ Bₙ² n⁴ < ∞` yet violate
`Bₙ ≲ n^{-5/2}` for **every** detached spectral representation `(B, ψ, C₀, C₁)` of `u`. -/
theorem erratum_solution_decay_counterexample :
    ∃ (v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) π, isOpen_Ioo⟩ 2 2)
      (v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) π)))
      (u : ℝ → ℝ → ℝ)
      (uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) π, isOpen_Ioo⟩ 2 2)
      (u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) π)))
      (h_u : ℝ → ℝ → ℝ),
      IsDissipativeSolution π 1 1 Real.pi_pos v₀ v₁ u uH2 u_t h_u ∧
      (∀ t x : ℝ, 1 < |u t x|) ∧
      (∃ B ψ : ℕ → ℝ, ∃ C₀ C₁ : ℝ,
        (∀ n, 0 ≤ B n) ∧
        (∀ t ∈ Ici (0 : ℝ),
          modeCoeff π u 0 t = C₀ + C₁ * t ∧
          ∀ n : ℕ, 0 < n →
            modeCoeff π u n t = B n * Real.cos (detachedFreq π 1 n * t + ψ n)) ∧
        Summable (fun n : ℕ ↦ B (n + 1) ^ 2 * ((n + 1 : ℝ) ^ 4)) ∧
        ¬ ∃ C : ℝ, ∀ n : ℕ, 1 < n → |B n| ≤ C * (n : ℝ) ^ (-(5 / 2 : ℝ))) ∧
      (∀ (B ψ : ℕ → ℝ) (C₀ C₁ : ℝ),
        (∀ n, 0 ≤ B n) →
        (∀ t ∈ Ici (0 : ℝ),
          modeCoeff π u 0 t = C₀ + C₁ * t ∧
          ∀ n : ℕ, 0 < n →
            modeCoeff π u n t = B n * Real.cos (detachedFreq π 1 n * t + ψ n)) →
        ¬ ∃ C : ℝ, ∀ n : ℕ, 1 < n → |B n| ≤ C * (n : ℝ) ^ (-(5 / 2 : ℝ))) := by
  obtain ⟨v₀, v₁, uH2, u_t, h_u, hsol⟩ := lac_isDissipativeSolution_witness
  have hno_decay : ∀ (B ψ : ℕ → ℝ) (C₀ C₁ : ℝ),
      (∀ t ∈ Ici (0 : ℝ),
        modeCoeff π lacU 0 t = C₀ + C₁ * t ∧
        ∀ n : ℕ, 0 < n →
          modeCoeff π lacU n t = B n * Real.cos (detachedFreq π 1 n * t + ψ n)) →
      ¬ ∃ C : ℝ, ∀ n : ℕ, 1 < n → |B n| ≤ C * (n : ℝ) ^ (-(5 / 2 : ℝ)) :=
    fun _ _ _ _ htraj ↦ not_bound_five_halves_of_ge (lacAmp_le_of_detached_traj htraj)
  obtain ⟨B, ψ, C₀, C₁, hB, htraj_zero, _, hsumm, _, _, _, _⟩ :=
    hsol.mode_decay_of_detached_from one_pos (le_rfl : (0 : ℝ) ≤ 0)
      (fun t _ x _ ↦ lacU_one_lt_abs t x)
  have htraj : ∀ t ∈ Ici (0 : ℝ),
      modeCoeff π lacU 0 t = C₀ + C₁ * t ∧
      ∀ n : ℕ, 0 < n →
        modeCoeff π lacU n t = B n * Real.cos (detachedFreq π 1 n * t + ψ n) := fun t ht ↦ by
    obtain ⟨h0, hn⟩ := htraj_zero t ht
    simp only [sub_zero] at h0 hn
    exact ⟨h0, hn⟩
  exact ⟨v₀, v₁, lacU, uH2, u_t, h_u, hsol, lacU_one_lt_abs,
    ⟨B, ψ, C₀, C₁, hB, htraj, hsumm, hno_decay B ψ C₀ C₁ htraj⟩,
    fun B' ψ' C₀' C₁' _ htr ↦ hno_decay B' ψ' C₀' C₁' htr⟩

end ErratumDecayRate

end Papers.arxiv_2011_05246

end
