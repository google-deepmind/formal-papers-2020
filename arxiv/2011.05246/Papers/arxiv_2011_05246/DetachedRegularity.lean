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
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Regularity, Energy Preservation, and Global Constancy Under Full-Interval Detachment

This module establishes the structural bootstrap proving that a dissipative weak solution
(`Papers.arxiv_2011_05246.IsDissipativeSolution`) with `0 < κ₁`, constant initial data `(c₀, c₁)`
satisfying `|c₀| < 1`, and full-interval detachment `|u(t̄, x)| > 1` on `[0, L]` at some `t̄ > 0`
cannot lose `C¹([0, ∞) × [0, L])` regularity or dissipate energy:

1. `IsDissipativeSolution.c1_and_energyPreserving_and_const_of_const_init_of_detached`:
   proves that `IsC1BeamReg L u`, `IsEnergyPreserving L κ₁ κ₂ v₀ v₁ u uH2 u_t`, and global
   spatial constancy `u(t, x) = α₀(t) / √L` hold for all `t ≥ 0` and `x ∈ [0, L]`, without
   assuming `IsC1BeamReg` or `IsEnergyPreserving` a priori.

The proof combines the pre-crossing analysis (`preCrossing_of_const_init_of_detached`), the mean
velocity Lipschitz bound (`abs_modeVelocity_zero_sub_le`), an energy-dissipation bootstrap on
`[t_*, t_* + δ₁]` giving `‖u(t, ·) - α₀(t) / √L‖_{L²} = O((t - t_*)^{3/2})` and
`‖u_{xx}(t, ·)‖_{L²} = O((t - t_*)^{1/2})`, and a 1D `H²` Agmon interpolation bound
`‖w‖_{L^\infty}^8 ≤ 16 ‖w‖_{L²}^6 ‖u_{xx}‖_{L²}^2 = O((t - t_*)^{10})` proving persistent
detachment past `t_*`.

## Main declarations

* `IsDissipativeSolution.c1_and_energyPreserving_and_const_of_const_init_of_detached`.

## Source correspondence

In `Scale_coupling-fin.tex`:
* Structural vacuity of the non-`C¹` hypothesis in `\label{cor:1}`:
  `IsDissipativeSolution.c1_and_energyPreserving_and_const_of_const_init_of_detached`.

## Formalization Notes

Shows that the hypotheses of `\label{cor:1}` in `arXiv:2011.05246` are jointly inconsistent for
dissipative weak solutions with `0 < κ₁`.
-/

public section

noncomputable section

namespace Papers.arxiv_2011_05246

open MeasureTheory Set Filter intervalIntegral
open scoped Real Interval RealInnerProductSpace ContDiff Topology

section AnalyticBootstrapHelpers

/-- Interval Cauchy--Schwarz inequality `(∫ f g)^2 ≤ (∫ f^2) (∫ g^2)` on `a ≤ b`. -/
private lemma intervalIntegral_mul_sq_le {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf2 : IntervalIntegrable (fun r ↦ f r ^ 2) volume a b)
    (hg2 : IntervalIntegrable (fun r ↦ g r ^ 2) volume a b)
    (hfg : IntervalIntegrable (fun r ↦ f r * g r) volume a b) :
    (∫ r in a..b, f r * g r) ^ 2 ≤
      (∫ r in a..b, f r ^ 2) * (∫ r in a..b, g r ^ 2) := by
  let A : ℝ := ∫ r in a..b, f r ^ 2
  let B : ℝ := ∫ r in a..b, f r * g r
  let C : ℝ := ∫ r in a..b, g r ^ 2
  have hC_nn : 0 ≤ C := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * C := fun t ↦ by
    have hnn : 0 ≤ ∫ r in a..b, (f r - t * g r) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    have hpt : (fun r ↦ (f r - t * g r) ^ 2) =
        fun r ↦ f r ^ 2 - 2 * t * (f r * g r) + t ^ 2 * g r ^ 2 := by
      ext r; ring
    have heq : ∫ r in a..b, (f r - t * g r) ^ 2 = A - 2 * t * B + t ^ 2 * C := by
      rw [hpt, intervalIntegral.integral_add (hf2.sub (hfg.const_mul _)) (hg2.const_mul _),
        intervalIntegral.integral_sub hf2 (hfg.const_mul _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    linarith
  rcases eq_or_lt_of_le hC_nn with hC0 | hCpos
  · have hB0 : B = 0 := by
      by_contra hne
      have h := hquad ((A + 1) / (2 * B))
      rw [← hC0, mul_zero, add_zero] at h
      have hmul : 2 * ((A + 1) / (2 * B)) * B = A + 1 := by
        field_simp [hne]
      linarith
    change B ^ 2 ≤ A * C
    rw [hB0, zero_pow two_ne_zero, ← hC0, mul_zero]
  · have h := hquad (B / C)
    have hsimp : A - 2 * (B / C) * B + (B / C) ^ 2 * C = A - B ^ 2 / C := by
      field_simp [hCpos.ne']
      ring
    rw [hsimp] at h
    have hle : B ^ 2 / C ≤ A := by linarith
    exact (div_le_iff₀ hCpos).mp hle

/-- Potential deficit bound: whenever `1 ≤ |m|`, `κ₂² / 2 - Φ(y) ≤ κ₂² |y - m|` for all `y`. -/
private lemma phiPotential_sub_le_sq_mul_abs_sub {κ₂ m y : ℝ} (hm : 1 ≤ |m|) :
    κ₂ ^ 2 / 2 - phiPotential κ₂ y ≤ κ₂ ^ 2 * |y - m| := by
  by_cases hy : 1 < |y|
  · rw [phiPotential_of_one_lt_abs hy, sub_self]
    positivity
  · have hyle : |y| ≤ 1 := not_lt.mp hy
    rw [phiPotential_of_abs_le hyle]
    have h1 : 1 - |y| ≤ |y - m| := by
      have htri := abs_sub_abs_le_abs_sub m y
      rw [abs_sub_comm] at htri
      linarith
    have h2 : 0 ≤ 1 + |y| := by positivity
    have h3 : 1 + |y| ≤ 2 := by linarith
    have hsq : 1 - y ^ 2 ≤ 2 * |y - m| := by
      rw [← sq_abs y]
      nlinarith [abs_nonneg (y - m)]
    calc
      κ₂ ^ 2 / 2 - κ₂ ^ 2 * y ^ 2 / 2 = κ₂ ^ 2 * ((1 - y ^ 2) / 2) := by ring
      _ ≤ κ₂ ^ 2 * ((2 * |y - m|) / 2) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg κ₂)
      _ = κ₂ ^ 2 * |y - m| := by ring

/-- Any continuous function on `[0, L]` (`0 < L`) with zero integral vanishes at some
`x₀ ∈ [0, L]`. -/
private lemma exists_root_of_intervalIntegral_eq_zero {L : ℝ} (hL : 0 < L) {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Icc 0 L)) (hint_zero : ∫ y in (0 : ℝ)..L, w y = 0) :
    ∃ x₀ ∈ Icc (0 : ℝ) L, w x₀ = 0 := by
  have hle0 : ∃ x₁ ∈ Icc (0 : ℝ) L, w x₁ ≤ 0 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨xm, hxm, hxm_min⟩ :=
      isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.2 hL.le⟩ hw_cont
    have hm_pos : 0 < w xm := hnot xm hxm
    have hlow : L * w xm ≤ ∫ y in (0 : ℝ)..L, w y := by
      have hconst : L * w xm = ∫ _ in (0 : ℝ)..L, w xm := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      rw [hconst]
      exact intervalIntegral.integral_mono_on hL.le intervalIntegrable_const
        (hw_cont.intervalIntegrable_of_Icc hL.le) fun y hy ↦ hxm_min hy
    linarith [mul_pos hL hm_pos]
  have hge0 : ∃ x₂ ∈ Icc (0 : ℝ) L, 0 ≤ w x₂ := by
    by_contra hnot
    push Not at hnot
    obtain ⟨xM, hxM, hxM_max⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 hL.le⟩ hw_cont
    have hM_neg : w xM < 0 := hnot xM hxM
    have hup : ∫ y in (0 : ℝ)..L, w y ≤ L * w xM := by
      have hconst : L * w xM = ∫ _ in (0 : ℝ)..L, w xM := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      rw [hconst]
      exact intervalIntegral.integral_mono_on hL.le
        (hw_cont.intervalIntegrable_of_Icc hL.le) intervalIntegrable_const fun y hy ↦ hxM_max hy
    linarith [mul_neg_of_pos_of_neg hL hM_neg]
  obtain ⟨x₁, hx₁, hw₁⟩ := hle0
  obtain ⟨x₂, hx₂, hw₂⟩ := hge0
  rcases le_total x₁ x₂ with h12 | h21
  · obtain ⟨x₀, hx₀, hwx⟩ := intermediate_value_Icc h12
      (hw_cont.mono (Icc_subset_Icc hx₁.1 hx₂.2)) ⟨hw₁, hw₂⟩
    exact ⟨x₀, ⟨hx₁.1.trans hx₀.1, hx₀.2.trans hx₂.2⟩, hwx⟩
  · obtain ⟨x₀, hx₀, hwx⟩ := intermediate_value_Icc' h21
      (hw_cont.mono (Icc_subset_Icc hx₂.1 hx₁.2)) ⟨hw₁, hw₂⟩
    exact ⟨x₀, ⟨hx₂.1.trans hx₀.1, hx₀.2.trans hx₁.2⟩, hwx⟩

/-- One-dimensional `H²(0, L)` Agmon interpolation inequality for zero-mean Neumann functions:
`w(x)^8 ≤ 16 (∫₀ᴸ w^2)^3 (∫₀ᴸ u''^2)` for every `x ∈ [0, L]`. -/
private lemma agmon_zero_mean_pow_eight_le {L : ℝ} (hL : 0 < L)
    (uH2 : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2)
    (ha : TauCeti.Wkp.derivIntervalRepresentativeL hL uH2 ⟨0, left_mem_Icc.2 hL.le⟩ = 0)
    (hb : TauCeti.Wkp.derivIntervalRepresentativeL hL uH2 ⟨L, right_mem_Icc.2 hL.le⟩ = 0)
    {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Icc 0 L))
    (hu_ae : (TauCeti.Wkp.value 2 uH2 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)] u) :
    let α₀ : ℝ := ∫ x in (0 : ℝ)..L, u x * FourierSeries.intervalCosineMode 0 L 0 x
    let w : ℝ → ℝ := fun x ↦ u x - α₀ / Real.sqrt L
    ∀ x ∈ Icc (0 : ℝ) L,
      w x ^ 8 ≤ 16 * (∫ y in (0 : ℝ)..L, w y ^ 2) ^ 3 *
        ∫ y in (0 : ℝ)..L, TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 uH2) y ^ 2 := by
  intro α₀ w
  let wH2 : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2 :=
    uH2 - constWkp L (α₀ / Real.sqrt L)
  let w₁ : TauCeti.W1p volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 := TauCeti.Wkp.lowerOrder 1 wH2
  let w' := TauCeti.W1p.gradient w₁
  let u'' := TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 uH2)
  have hw_cont : ContinuousOn w (Icc 0 L) := hu_cont.sub continuousOn_const
  have hw_ae : (TauCeti.Wkp.value 2 wH2 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)] w := by
    dsimp only [wH2]
    rw [← TauCeti.Wkp.valueL_apply, map_sub, TauCeti.Wkp.valueL_apply, TauCeti.Wkp.valueL_apply,
      value_constWkp]
    filter_upwards [Lp.coeFn_sub (TauCeti.Wkp.value 2 uH2) (constLp L (α₀ / Real.sqrt L)),
      hu_ae, coeFn_constLp L (α₀ / Real.sqrt L)] with y hsub hu_y hc_y
    rw [hsub, Pi.sub_apply, hu_y, hc_y]
  have hw_bc0 : TauCeti.Wkp.derivIntervalRepresentativeL hL wH2 ⟨0, left_mem_Icc.2 hL.le⟩ = 0 := by
    dsimp only [wH2]
    rw [map_sub, ContinuousMap.sub_apply, ha, derivIntervalRepresentativeL_constWkp hL, sub_zero]
  have hw_bcL : TauCeti.Wkp.derivIntervalRepresentativeL hL wH2 ⟨L, right_mem_Icc.2 hL.le⟩ = 0 := by
    dsimp only [wH2]
    rw [map_sub, ContinuousMap.sub_apply, hb, derivIntervalRepresentativeL_constWkp hL, sub_zero]
  have hw''_eq : TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 wH2) = u'' := by
    dsimp only [wH2, u'']
    rw [map_sub, ← TauCeti.W1p.gradientL_apply, map_sub, TauCeti.W1p.gradientL_apply,
      TauCeti.W1p.gradientL_apply, gradient_derivW1pL_constWkp, sub_zero]
  let wCont : C(Icc (0 : ℝ) L, ℝ) := ⟨fun y : Icc (0 : ℝ) L ↦ w y.1, hw_cont.domRestrict⟩
  have hrep_eq : TauCeti.W1p.intervalRepresentativeL hL w₁ = wCont := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff]
    rw [TauCeti.Wkp.value_lowerOrder_one]
    filter_upwards [hw_ae, ae_restrict_mem measurableSet_Ioo] with y hy hyI
    rw [hy, projIcc_of_mem hL.le (Ioo_subset_Icc_self hyI)]
    rfl
  let rep : ℝ → ℝ := fun y ↦ TauCeti.W1p.intervalRepresentativeL hL w₁ (projIcc 0 L hL.le y)
  have hrep_on : ∀ y ∈ Icc (0 : ℝ) L, rep y = w y := fun y hy ↦ by
    simp only [rep, projIcc_of_mem hL.le hy, hrep_eq]
    rfl
  have hi_w2 : IntervalIntegrable (fun y ↦ w y ^ 2) volume 0 L :=
    (hw_cont.pow 2).intervalIntegrable_of_Icc hL.le
  have hi_w'2 : IntervalIntegrable (fun y ↦ w' y ^ 2) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).mpr (Lp.memLp w').integrable_sq
  have hi_u''2 : IntervalIntegrable (fun y ↦ u'' y ^ 2) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).mpr (Lp.memLp u'').integrable_sq
  have hi_u''w : IntervalIntegrable (fun y ↦ u'' y * w y) volume 0 L := by
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) L)) := ⟨by simp⟩
    have hL2 : IntervalIntegrable (fun y ↦ u'' y) volume 0 L :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).mpr
        ((Lp.memLp u'').integrable one_le_two)
    exact hL2.mul_continuousOn (uIcc_of_le hL.le ▸ hw_cont)
  have hi_ww' : IntervalIntegrable (fun y ↦ w y * w' y) volume 0 L := by
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) L)) := ⟨by simp⟩
    have hL2 : IntervalIntegrable (fun y ↦ w' y) volume 0 L :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).mpr
        ((Lp.memLp w').integrable one_le_two)
    exact hL2.continuousOn_mul (uIcc_of_le hL.le ▸ hw_cont)
  have hw'_sq_le :
      (∫ y in (0 : ℝ)..L, w' y ^ 2) ^ 2 ≤
        (∫ y in (0 : ℝ)..L, u'' y ^ 2) * (∫ y in (0 : ℝ)..L, w y ^ 2) := by
    have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hL
      (TauCeti.Wkp.derivW1pL 0 L 2 wH2) w₁
    have hL_eq : ∫ y in (0 : ℝ)..L,
        TauCeti.W1p.intervalRepresentativeL hL (TauCeti.Wkp.derivW1pL 0 L 2 wH2)
          (projIcc 0 L hL.le y) * w' y =
        ∫ y in (0 : ℝ)..L, w' y ^ 2 := by
      rw [intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hL
        (TauCeti.Wkp.derivW1pL 0 L 2 wH2)] with y hy
      rw [TauCeti.Wkp.value_derivW1pL] at hy
      rw [← hy]
      dsimp only [w', w₁]
      ring
    have hR_eq : ∫ y in (0 : ℝ)..L,
        TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 wH2) y * rep y =
        ∫ y in (0 : ℝ)..L, u'' y * w y := by
      rw [hw''_eq]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [hrep_on y (uIcc_of_le hL.le ▸ hy)]
    have hbc_zero :
        (TauCeti.W1p.intervalTraceL hL (TauCeti.Wkp.derivW1pL 0 L 2 wH2)).2 *
            (TauCeti.W1p.intervalTraceL hL w₁).2 -
          (TauCeti.W1p.intervalTraceL hL (TauCeti.Wkp.derivW1pL 0 L 2 wH2)).1 *
            (TauCeti.W1p.intervalTraceL hL w₁).1 = 0 := by
      rw [TauCeti.W1p.intervalTraceL_apply, TauCeti.W1p.intervalTraceL_apply,
        ← TauCeti.Wkp.derivIntervalRepresentativeL_def, hw_bc0, hw_bcL]
      ring
    have heq : ∫ y in (0 : ℝ)..L, w' y ^ 2 = -(∫ y in (0 : ℝ)..L, u'' y * w y) := by
      have h1 := hibp
      rw [hL_eq, hbc_zero, zero_sub] at h1
      change ∫ y in (0 : ℝ)..L, w' y ^ 2 = -∫ y in (0 : ℝ)..L,
        TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 wH2) y * rep y at h1
      rwa [hR_eq] at h1
    rw [heq, neg_sq]
    exact intervalIntegral_mul_sq_le hL.le hi_u''2 hi_w2 hi_u''w
  have hint_zero : ∫ y in (0 : ℝ)..L, w y = 0 := by
    have hi_u : IntervalIntegrable u volume 0 L := hu_cont.intervalIntegrable_of_Icc hL.le
    have hα : α₀ = (1 / Real.sqrt L) * ∫ y in (0 : ℝ)..L, u y := by
      simp only [α₀, FourierSeries.intervalCosineMode_zero, sub_zero,
          mul_comm (u _) (1 / Real.sqrt L)]
      exact intervalIntegral.integral_const_mul _ _
    have hne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
    have hLmul : L * (α₀ / Real.sqrt L) = ∫ y in (0 : ℝ)..L, u y := by
      rw [hα]
      calc
        L * ((1 / Real.sqrt L) * (∫ y in (0 : ℝ)..L, u y) / Real.sqrt L)
            = (Real.sqrt L * Real.sqrt L) *
                ((1 / Real.sqrt L) * (∫ y in (0 : ℝ)..L, u y) / Real.sqrt L) := by
              rw [Real.mul_self_sqrt hL.le]
        _ = ∫ y in (0 : ℝ)..L, u y := by field_simp [hne]
    rw [intervalIntegral.integral_sub hi_u intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, hLmul, sub_self]
  obtain ⟨x₀, hx₀, hwx₀⟩ := exists_root_of_intervalIntegral_eq_zero hL hw_cont hint_zero
  intro x hx
  let a : ℝ := min x₀ x
  let b : ℝ := max x₀ x
  have hab : a ≤ b := min_le_max
  have ha_ge : 0 ≤ a := le_min hx₀.1 hx.1
  have hb_le : b ≤ L := max_le hx₀.2 hx.2
  have hsub_uIcc : uIcc a b ⊆ Icc 0 L := by
    rw [uIcc_of_le hab]
    exact Icc_subset_Icc ha_ge hb_le
  have huIcc_sub : [[a, b]] ⊆ [[(0 : ℝ), L]] :=
    uIcc_subset_uIcc (mem_uIcc_of_le ha_ge (hab.trans hb_le))
      (mem_uIcc_of_le (ha_ge.trans hab) hb_le)
  have huIoc_sub : Ι a b ⊆ Ι (0 : ℝ) L := uIoc_subset_uIoc_of_uIcc_subset_uIcc huIcc_sub
  have hibp_ab := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    ((TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hL w₁).mono huIcc_sub)
    ((TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hL w₁).mono huIcc_sub)
    (by
      filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hL w₁] with y hy hyI
      exact hy (huIoc_sub hyI))
    (by
      filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hL w₁] with y hy hyI
      exact hy (huIoc_sub hyI))
  have hrep_int : ∫ y in a..b, rep y * w' y = ∫ y in a..b, w y * w' y :=
    intervalIntegral.integral_congr fun y hy ↦ by rw [hrep_on y (hsub_uIcc hy)]
  have hrep_int2 : ∫ y in a..b, w' y * rep y = ∫ y in a..b, w y * w' y :=
    intervalIntegral.integral_congr fun y hy ↦ by rw [hrep_on y (hsub_uIcc hy), mul_comm]
  rw [hrep_int, hrep_int2] at hibp_ab
  have hwx_sq_eq : w x ^ 2 ≤ 2 * |∫ y in a..b, w y * w' y| := by
    have hdiff : rep b * rep b - rep a * rep a = 2 * ∫ y in a..b, w y * w' y := by linarith
    have hab_eq : w x ^ 2 = |rep b * rep b - rep a * rep a| := by
      rw [hrep_on b ⟨ha_ge.trans hab, hb_le⟩, hrep_on a ⟨ha_ge, hab.trans hb_le⟩]
      rcases le_total x₀ x with h0x | hx0
      · have hb : b = x := max_eq_right h0x
        have ha : a = x₀ := min_eq_left h0x
        rw [hb, ha, hwx₀, zero_mul, sub_zero, ← sq, abs_of_nonneg (sq_nonneg _)]
      · have hb : b = x₀ := max_eq_left hx0
        have ha : a = x := min_eq_right hx0
        rw [hb, ha, hwx₀, zero_mul, zero_sub, abs_neg, ← sq, abs_of_nonneg (sq_nonneg _)]
    rw [hab_eq, hdiff, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have habs_int_le : |∫ y in a..b, w y * w' y| ≤ ∫ y in (0 : ℝ)..L, |w y| * |w' y| := by
    have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) hab
      (f := fun y ↦ w y * w' y)
    have h2 : ∫ y in a..b, |w y * w' y| ≤ ∫ y in (0 : ℝ)..L, |w y * w' y| :=
      intervalIntegral.integral_mono_interval ha_ge hab hb_le
        (ae_of_all _ fun _ ↦ abs_nonneg _) hi_ww'.abs
    have hcongr : ∫ y in (0 : ℝ)..L, |w y * w' y| = ∫ y in (0 : ℝ)..L, |w y| * |w' y| :=
      intervalIntegral.integral_congr fun y _ ↦ abs_mul _ _
    linarith
  have hcs_ww' : (∫ y in (0 : ℝ)..L, |w y| * |w' y|) ^ 2 ≤
      (∫ y in (0 : ℝ)..L, w y ^ 2) * (∫ y in (0 : ℝ)..L, w' y ^ 2) := by
    have h := intervalIntegral_mul_sq_le hL.le (f := fun y ↦ |w y|) (g := fun y ↦ |w' y|)
      (by simpa [sq_abs] using hi_w2) (by simpa [sq_abs] using hi_w'2)
      (by simpa [abs_mul] using hi_ww'.abs)
    simpa only [sq_abs] using h
  have hpow4 : w x ^ 4 ≤ 4 * (∫ y in (0 : ℝ)..L, w y ^ 2) * (∫ y in (0 : ℝ)..L, w' y ^ 2) := by
    have hsq1 : (w x ^ 2) ^ 2 ≤ (2 * ∫ y in (0 : ℝ)..L, |w y| * |w' y|) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) (hwx_sq_eq.trans (by linarith)) 2
    nlinarith [show (w x ^ 2) ^ 2 = w x ^ 4 by ring,
      show (2 * ∫ y in (0 : ℝ)..L, |w y| * |w' y|) ^ 2 =
        4 * (∫ y in (0 : ℝ)..L, |w y| * |w' y|) ^ 2 by ring]
  have hpow8 : w x ^ 8 ≤ 16 * (∫ y in (0 : ℝ)..L, w y ^ 2) ^ 2 *
      (∫ y in (0 : ℝ)..L, w' y ^ 2) ^ 2 := by
    have hsq2 : (w x ^ 4) ^ 2 ≤
        (4 * (∫ y in (0 : ℝ)..L, w y ^ 2) * (∫ y in (0 : ℝ)..L, w' y ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hpow4 2
    nlinarith [show (w x ^ 4) ^ 2 = w x ^ 8 by ring]
  have hw2_nn : 0 ≤ ∫ y in (0 : ℝ)..L, w y ^ 2 :=
    intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _
  nlinarith [sq_nonneg (∫ y in (0 : ℝ)..L, w y ^ 2)]

/-- `L²(0, L)` tail-energy bound on `u t - α₀(t)/√L` over `[tStar, t]` from a pointwise a.e.
upper bound on finite modal velocity sums `∑_{n=1}^N vₙ(r)²`. -/
private lemma l2_zero_mean_tail_sq_le_of_sum_vel_le {L κ₁ κ₂ : ℝ} {hL : 0 < L}
    {v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {u : ℝ → ℝ → ℝ}
    {uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {h_u : ℝ → ℝ → ℝ}
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u)
    {tStar t : ℝ} (htStar : 0 ≤ tStar) (ht : tStar ≤ t)
    (hmodes : ∀ n : ℕ, 0 < n → modeCoeff L u n tStar = 0)
    {C_vel : ℝ → ℝ} (hC_cont : ContinuousOn C_vel (Icc tStar t))
    (hC_bd : ∀ N : ℕ, ∀ᵐ r ∂(volume.restrict (Ioo tStar t)),
      (∑ n ∈ Finset.Icc 1 N, modeVelocity L κ₁ hL v₁ u h_u n r ^ 2) ≤ C_vel r) :
    ∫ x in (0 : ℝ)..L, (u t x - modeCoeff L u 0 t / Real.sqrt L) ^ 2 ≤
      (t - tStar) * ∫ r in tStar..t, C_vel r := by
  let w : ℝ → ℝ := fun x ↦ u t x - modeCoeff L u 0 t / Real.sqrt L
  have hw_cont : ContinuousOn w (Icc 0 L) :=
    (h.continuousOn_space (htStar.trans ht)).sub continuousOn_const
  have hw_mem : MemLp w 2 (volume.restrict (Ioo (0 : ℝ) L)) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact hw_cont isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  let wLp : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L)) := hw_mem.toLp w
  have hw_coe : (wLp : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) L)] w := hw_mem.coeFn_toLp
  have hw_eq : ∫ x in (0 : ℝ)..L, w x ^ 2 = ∫ x in (0 : ℝ)..L, wLp x ^ 2 := by
    rw [intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hw_coe] with x hx
    rw [hx]
  have hrepr0 : (FourierSeries.intervalCosineBasis hL).repr wLp 0 = 0 := by
    rw [FourierSeries.intervalCosineBasis_repr_apply]
    have hae : ∫ x in Ioo (0 : ℝ) L, (wLp : ℝ → ℝ) x * FourierSeries.intervalCosineMode 0 L 0 x =
        ∫ x in (0 : ℝ)..L, w x * FourierSeries.intervalCosineMode 0 L 0 x := by
      rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [hw_coe] with x hx
      rw [hx]
    have hsp : ∫ x in (0 : ℝ)..L, w x * FourierSeries.intervalCosineMode 0 L 0 x =
        modeCoeff L u 0 t -
          (modeCoeff L u 0 t / Real.sqrt L) * ∫ x in (0 : ℝ)..L,
            FourierSeries.intervalCosineMode 0 L 0 x := by
      have hi1 : IntervalIntegrable (fun x ↦ u t x * FourierSeries.intervalCosineMode 0 L 0 x)
          volume 0 L :=
        ((h.continuousOn_space (htStar.trans ht)).mul
          (FourierSeries.continuous_intervalCosineMode 0 L
              0).continuousOn).intervalIntegrable_of_Icc
          hL.le
      have hi2 : IntervalIntegrable
          (fun x ↦ (modeCoeff L u 0 t / Real.sqrt L) * FourierSeries.intervalCosineMode 0 L 0 x)
          volume 0 L :=
        (continuous_const.mul (FourierSeries.continuous_intervalCosineMode 0 L
            0)).intervalIntegrable _ _
      have hpt : ∫ x in (0 : ℝ)..L, w x * FourierSeries.intervalCosineMode 0 L 0 x =
          ∫ x in (0 : ℝ)..L, (u t x * FourierSeries.intervalCosineMode 0 L 0 x -
            (modeCoeff L u 0 t / Real.sqrt L) * FourierSeries.intervalCosineMode 0 L 0 x) := by
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        dsimp only [w]; ring
      rw [hpt, intervalIntegral.integral_sub hi1 hi2, ← modeCoeff_def,
        intervalIntegral.integral_const_mul]
    have hint_e0 : ∫ x in (0 : ℝ)..L, FourierSeries.intervalCosineMode 0 L 0 x = Real.sqrt L := by
      have hmc := modeCoeff_const (t := 0) hL 1 0
      rw [modeCoeff_def] at hmc
      simpa using hmc
    rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo, hae, hsp, hint_e0,
      div_mul_cancel₀ _ (Real.sqrt_pos.mpr hL).ne', sub_self]
  have hrepr_pos : ∀ n : ℕ, 0 < n →
      (FourierSeries.intervalCosineBasis hL).repr wLp n = modeCoeff L u n t := fun n hn ↦ by
    rw [← modeCoeff_eq_repr_of_ae (u := fun _ ↦ w) (t := 0) hL hw_coe n, modeCoeff_def,
      modeCoeff_def]
    have hi1 : IntervalIntegrable (fun x ↦ u t x * FourierSeries.intervalCosineMode 0 L n x)
        volume 0 L :=
      ((h.continuousOn_space (htStar.trans ht)).mul
        (FourierSeries.continuous_intervalCosineMode 0 L n).continuousOn).intervalIntegrable_of_Icc
        hL.le
    have hi2 : IntervalIntegrable
        (fun x ↦ (modeCoeff L u 0 t / Real.sqrt L) * FourierSeries.intervalCosineMode 0 L n x)
        volume 0 L :=
      (continuous_const.mul (FourierSeries.continuous_intervalCosineMode 0 L
          n)).intervalIntegrable _ _
    have hpt : ∫ x in (0 : ℝ)..L, w x * FourierSeries.intervalCosineMode 0 L n x =
        ∫ x in (0 : ℝ)..L, (u t x * FourierSeries.intervalCosineMode 0 L n x -
          (modeCoeff L u 0 t / Real.sqrt L) * FourierSeries.intervalCosineMode 0 L n x) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      dsimp only [w]; ring
    have h0 : ∫ x in (0 : ℝ)..L,
        (modeCoeff L u 0 t / Real.sqrt L) * FourierSeries.intervalCosineMode 0 L n x = 0 := by
      have hmc := modeCoeff_const (t := 0) hL (modeCoeff L u 0 t / Real.sqrt L) n
      rw [modeCoeff_def] at hmc
      simpa [hn.ne'] using hmc
    rw [hpt, intervalIntegral.integral_sub hi1 hi2, h0, sub_zero]
  have hpartial : ∀ N : ℕ,
      (∑ n ∈ Finset.range (N + 1), (FourierSeries.intervalCosineBasis hL).repr wLp n ^ 2) ≤
        (t - tStar) * ∫ r in tStar..t, C_vel r := by
    intro N
    have hsum_eq : ∑ n ∈ Finset.range (N +
        1), (FourierSeries.intervalCosineBasis hL).repr wLp n ^ 2 =
        ∑ n ∈ Finset.Icc 1 N, modeCoeff L u n t ^ 2 := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N + 1), hrepr0,
        zero_pow two_ne_zero, zero_add, zero_add, Finset.Ico_add_one_right_eq_Icc]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [hrepr_pos n (Finset.mem_Icc.mp hn).1]
    rw [hsum_eq]
    have hterm_le : ∀ n : ℕ, 0 < n →
        modeCoeff L u n t ^ 2 ≤
          (t - tStar) * ∫ r in tStar..t, modeVelocity L κ₁ hL v₁ u h_u n r ^ 2 := fun n hn ↦ by
      have hsub := h.modeCoeff_sub_eq_integral n htStar ht
      rw [hmodes n hn, sub_zero] at hsub
      rw [hsub]
      have hvc : ContinuousOn (modeVelocity L κ₁ hL v₁ u h_u n) (Icc tStar t) :=
        (h.continuousOn_modeVelocity n).mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr htStar))
      have hcs := intervalIntegral_mul_sq_le ht (f := fun _ ↦ (1 : ℝ))
        (g := modeVelocity L κ₁ hL v₁ u h_u n)
        intervalIntegrable_const ((hvc.pow 2).intervalIntegrable_of_Icc ht)
        ((continuousOn_const.mul hvc).intervalIntegrable_of_Icc ht)
      simpa only [one_mul, one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one] using hcs
    have hle1 : ∑ n ∈ Finset.Icc 1 N, modeCoeff L u n t ^ 2 ≤
        ∑ n ∈ Finset.Icc 1 N,
          (t - tStar) * ∫ r in tStar..t, modeVelocity L κ₁ hL v₁ u h_u n r ^ 2 :=
      Finset.sum_le_sum fun n hn ↦ hterm_le n (Finset.mem_Icc.mp hn).1
    have hi_fn : ∀ n ∈ Finset.Icc 1 N,
        IntervalIntegrable (fun r ↦ modeVelocity L κ₁ hL v₁ u h_u n r ^ 2) volume tStar t :=
      fun n _ ↦ (((h.continuousOn_modeVelocity n).mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr htStar))).pow 2).intervalIntegrable_of_Icc
        ht
    have hswap : ∑ n ∈ Finset.Icc 1 N,
          (t - tStar) * ∫ r in tStar..t, modeVelocity L κ₁ hL v₁ u h_u n r ^ 2 =
        (t - tStar) * ∫ r in tStar..t,
          ∑ n ∈ Finset.Icc 1 N, modeVelocity L κ₁ hL v₁ u h_u n r ^ 2 := by
      rw [← Finset.mul_sum, intervalIntegral.integral_finsetSum hi_fn]
    have hi_sum : IntervalIntegrable
        (fun r ↦ ∑ n ∈ Finset.Icc 1 N, modeVelocity L κ₁ hL v₁ u h_u n r ^ 2) volume tStar t := by
      convert IntervalIntegrable.sum (Finset.Icc 1 N) hi_fn using 1
      ext r
      simp
    have hmono : ∫ r in tStar..t,
          (∑ n ∈ Finset.Icc 1 N, modeVelocity L κ₁ hL v₁ u h_u n r ^ 2) ≤
        ∫ r in tStar..t, C_vel r := by
      rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine integral_mono_ae ?_ ?_ (hC_bd N)
      · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mp hi_sum
      · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mp
          (hC_cont.intervalIntegrable_of_Icc ht)
    calc
      ∑ n ∈ Finset.Icc 1 N, modeCoeff L u n t ^ 2
          ≤ (t - tStar) * ∫ r in tStar..t,
              ∑ n ∈ Finset.Icc 1 N, modeVelocity L κ₁ hL v₁ u h_u n r ^ 2 :=
            hle1.trans_eq hswap
      _ ≤ (t - tStar) * ∫ r in tStar..t, C_vel r :=
          mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr ht)
  have hhs := FourierSeries.hasSum_intervalCosineBasis_repr_sq hL wLp
  have htend : Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range (N +
          1), (FourierSeries.intervalCosineBasis hL).repr wLp n ^ 2)
      atTop (𝓝 (∫ x in (0 : ℝ)..L, wLp x ^ 2)) :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ sq_nonneg _) _).mp hhs |>.comp
      (tendsto_add_atTop_nat 1)
  rw [hw_eq]
  exact le_of_tendsto htend (Eventually.of_forall hpartial)

end AnalyticBootstrapHelpers

section DetachedRegularityBootstrap

private lemma IsDissipativeSolution.mean_mode_lower_of_crossing
    {L κ₁ κ₂ : ℝ} {hL : 0 < L}
    {v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {u : ℝ → ℝ → ℝ}
    {uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {h_u : ℝ → ℝ → ℝ}
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u)
    {tStar : ℝ} (htStar : 0 < tStar) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hα_σ : modeCoeff L u 0 tStar = σ * Real.sqrt L)
    (hv_sign : 0 < σ * modeVelocity L κ₁ hL v₁ u h_u 0 tStar) :
    let v0Star := modeVelocity L κ₁ hL v₁ u h_u 0 tStar
    let cStar : ℝ := (σ * v0Star) / (2 * Real.sqrt L)
    let δ₁ : ℝ := min 1 ((σ * v0Star) / (2 * (Real.sqrt L * κ₂ ^ 2 + 1)))
    0 < cStar ∧ 0 < δ₁ ∧
      (∀ r ∈ Icc tStar (tStar + δ₁), (σ * v0Star) / 2 ≤ σ * modeVelocity L κ₁ hL v₁ u h_u 0 r) ∧
      (∀ t ∈ Icc tStar (tStar + δ₁),
        1 + cStar * (t - tStar) ≤ σ * (modeCoeff L u 0 t / Real.sqrt L)) ∧
      (∀ t ∈ Icc tStar (tStar + δ₁), 1 ≤ |modeCoeff L u 0 t / Real.sqrt L|) := by
  intro v0Star cStar δ₁
  have hposL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hcStar_pos : 0 < cStar := div_pos hv_sign (by positivity)
  have hδ₁ : 0 < δ₁ := lt_min zero_lt_one (div_pos hv_sign (by positivity))
  have hv₀_lb : ∀ r ∈ Icc tStar (tStar + δ₁),
      (σ * v0Star) / 2 ≤ σ * modeVelocity L κ₁ hL v₁ u h_u 0 r := by
    intro r hr
    have hlip := h.abs_modeVelocity_zero_sub_le htStar.le hr.1
    have hσ_diff : |σ * modeVelocity L κ₁ hL v₁ u h_u 0 r - σ * v0Star| ≤
        Real.sqrt L * κ₂ ^ 2 * (r - tStar) := by
      rw [← mul_sub, abs_mul]
      rcases hσ with h1 | h1 <;> simpa [h1] using hlip
    have hr_bd : Real.sqrt L * κ₂ ^ 2 * (r - tStar) ≤ (σ * v0Star) / 2 := by
      have h1 : r - tStar ≤ (σ * v0Star) / (2 * (Real.sqrt L * κ₂ ^ 2 + 1)) :=
        (sub_le_sub_right hr.2 tStar).trans_eq (add_sub_cancel_left tStar δ₁) |>.trans
          (min_le_right _ _)
      calc
        Real.sqrt L * κ₂ ^ 2 * (r - tStar)
            ≤ Real.sqrt L * κ₂ ^ 2 * ((σ * v0Star) / (2 * (Real.sqrt L * κ₂ ^ 2 + 1))) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ (Real.sqrt L * κ₂ ^ 2 + 1) * ((σ * v0Star) / (2 * (Real.sqrt L * κ₂ ^ 2 + 1))) :=
            mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hv_sign.le (by positivity))
        _ = (σ * v0Star) / 2 := by
            have hne : Real.sqrt L * κ₂ ^ 2 + 1 ≠ 0 := by positivity
            field_simp [hne]
    linarith [(abs_le.mp hσ_diff).1]
  have hα_lb : ∀ t ∈ Icc tStar (tStar + δ₁),
      1 + cStar * (t - tStar) ≤ σ * (modeCoeff L u 0 t / Real.sqrt L) := by
    intro t ht
    have hsub := h.modeCoeff_sub_eq_integral 0 htStar.le ht.1
    have hvc : ContinuousOn (modeVelocity L κ₁ hL v₁ u h_u 0) (Icc tStar t) :=
      (h.continuousOn_modeVelocity 0).mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr htStar.le))
    have hmono : ((σ * v0Star) / 2) * (t - tStar) ≤
        ∫ r in tStar..t, σ * modeVelocity L κ₁ hL v₁ u h_u 0 r := by
      have hconst : ((σ * v0Star) / 2) * (t - tStar) =
          ∫ _ in tStar..t, ((σ * v0Star) / 2 : ℝ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rw [hconst]
      exact intervalIntegral.integral_mono_on ht.1 intervalIntegrable_const
        ((continuousOn_const.mul hvc).intervalIntegrable_of_Icc ht.1)
        fun r hr ↦ hv₀_lb r ⟨hr.1, hr.2.trans ht.2⟩
    have hσ_mul : σ * modeCoeff L u 0 t =
        Real.sqrt L + ∫ r in tStar..t, σ * modeVelocity L κ₁ hL v₁ u h_u 0 r := by
      have hσ2 : σ * σ = 1 := by rcases hσ with h1 | h1 <;> simp [h1]
      have h1 : σ * (modeCoeff L u 0 t - modeCoeff L u 0 tStar) =
          ∫ r in tStar..t, σ * modeVelocity L κ₁ hL v₁ u h_u 0 r := by
        rw [hsub, ← intervalIntegral.integral_const_mul]
      rw [mul_sub, hα_σ, ← mul_assoc, hσ2, one_mul] at h1
      linarith
    rw [mul_div_assoc', le_div_iff₀ hposL, add_mul, one_mul]
    have hcmul : cStar * (t - tStar) * Real.sqrt L = ((σ * v0Star) / 2) * (t - tStar) := by
      dsimp only [cStar]; field_simp [hposL.ne']
    linarith
  have hα_abs_ge : ∀ t ∈ Icc tStar (tStar + δ₁), 1 ≤ |modeCoeff L u 0 t / Real.sqrt L| := by
    intro t ht
    have h1 : 1 ≤ σ * (modeCoeff L u 0 t / Real.sqrt L) := by
      have := hα_lb t ht
      have hnn : 0 ≤ cStar * (t - tStar) := mul_nonneg hcStar_pos.le (sub_nonneg.mpr ht.1)
      linarith
    rcases hσ with h1' | h1'
    · rw [h1', one_mul] at h1; exact h1.trans (le_abs_self _)
    · rw [h1'] at h1; linarith [neg_le_abs (modeCoeff L u 0 t / Real.sqrt L)]
  exact ⟨hcStar_pos, hδ₁, hv₀_lb, hα_lb, hα_abs_ge⟩

private lemma IsDissipativeSolution.l2_tail_linear_of_crossing
    {L κ₁ κ₂ : ℝ} {hL : 0 < L}
    {v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {u : ℝ → ℝ → ℝ}
    {uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {h_u : ℝ → ℝ → ℝ}
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u)
    {tStar δ₁ : ℝ} (htStar : 0 < tStar)
    (hmodes_star : ∀ n : ℕ, 0 < n → modeCoeff L u n tStar = 0)
    (hgood_all : ∀ᵐ r ∂(volume.restrict (Ioo tStar (tStar + δ₁))),
      beamEnergy L κ₁ κ₂ (u_t r)
          (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (uH2 r))) (u r) ≤
        beamInitialEnergy L κ₁ κ₂ v₀ v₁ ∧
      (∀ n : ℕ, modeVelCoeff L hL u_t n r = modeVelocity L κ₁ hL v₁ u h_u n r)) :
    ∀ t ∈ Icc tStar (tStar + δ₁),
      ∫ x in (0 : ℝ)..L, (u t x - modeCoeff L u 0 t / Real.sqrt L) ^ 2 ≤
        2 * beamInitialEnergy L κ₁ κ₂ v₀ v₁ * (t - tStar) ^ 2 := by
  intro t ht
  let E₀ : ℝ := beamInitialEnergy L κ₁ κ₂ v₀ v₁
  have hsub : Ioo tStar t ⊆ Ioo tStar (tStar + δ₁) := fun _ hr ↦ ⟨hr.1, hr.2.trans_le ht.2⟩
  have hres := l2_zero_mean_tail_sq_le_of_sum_vel_le h htStar.le ht.1 hmodes_star
    continuousOn_const (C_vel := fun _ ↦ 2 * E₀) fun N ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset hsub hgood_all] with r hr ⟨hrE, hrV⟩
    have hphi_int : IntervalIntegrable (fun x ↦ phiPotential κ₂ (u r x)) volume 0 L :=
      ((continuous_phiPotential κ₂).comp_continuousOn
        (h.continuousOn_space (htStar.le.trans hr.1.le))).intervalIntegrable_of_Icc hL.le
    have hsplit := beamEnergy_eq_split (κ₁ := κ₁) hL (u_t r)
      (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (uH2 r))) hphi_int
    have hphi_nn : 0 ≤ ∫ x in (0 : ℝ)..L, phiPotential κ₂ (u r x) :=
      intervalIntegral.integral_nonneg hL.le fun x _ ↦ phiPotential_nonneg _ _
    have huxx_nn : 0 ≤ κ₁ ^ 2 * ∫ x in (0 : ℝ)..L,
        TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (uH2 r)) x ^ 2 :=
      mul_nonneg (sq_nonneg _) (intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _)
    have hut_bd : ∫ x in (0 : ℝ)..L, (u_t r : ℝ → ℝ) x ^ 2 ≤ 2 * E₀ := by linarith
    have hhs := FourierSeries.hasSum_intervalCosineBasis_repr_sq hL (u_t r)
    have hsum_le := hhs.summable.sum_le_tsum (Finset.Icc 1 N) (fun _ _ ↦ sq_nonneg _)
    rw [hhs.tsum_eq] at hsum_le
    have hcongr : ∑ n ∈ Finset.Icc 1 N, (FourierSeries.intervalCosineBasis hL).repr (u_t r) n ^ 2 =
        ∑ n ∈ Finset.Icc 1 N, modeVelocity L κ₁ hL v₁ u h_u n r ^ 2 := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← modeVelCoeff_def L hL u_t n r, hrV n]
    linarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at hres
  linarith [hres]

private lemma IsDissipativeSolution.energy_dissip_rate_of_crossing
    {L κ₁ κ₂ : ℝ} {hL : 0 < L}
    {v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {u : ℝ → ℝ → ℝ}
    {uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {h_u : ℝ → ℝ → ℝ}
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u)
    {tStar δ₁ : ℝ} (htStar : 0 < tStar) (hδ₁_le : δ₁ ≤ 1)
    (hα_abs_ge : ∀ t ∈ Icc tStar (tStar + δ₁), 1 ≤ |modeCoeff L u 0 t / Real.sqrt L|)
    (hE₀_eq : beamInitialEnergy L κ₁ κ₂ v₀ v₁ =
      L * κ₂ ^ 2 / 2 + modeVelocity L κ₁ hL v₁ u h_u 0 tStar ^ 2 / 2)
    (hstep1 : ∀ t ∈ Icc tStar (tStar + δ₁),
      ∫ x in (0 : ℝ)..L, (u t x - modeCoeff L u 0 t / Real.sqrt L) ^ 2 ≤
        2 * beamInitialEnergy L κ₁ κ₂ v₀ v₁ * (t - tStar) ^ 2)
    (hdissip : ∀ᵐ r ∂(volume.restrict (Ioo tStar (tStar + δ₁))),
      beamEnergy L κ₁ κ₂ (u_t r)
          (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (uH2 r))) (u r) ≤
        beamInitialEnergy L κ₁ κ₂ v₀ v₁) :
    let E₀ := beamInitialEnergy L κ₁ κ₂ v₀ v₁
    let v0Star := modeVelocity L κ₁ hL v₁ u h_u 0 tStar
    let C_v : ℝ := Real.sqrt L * κ₂ ^ 2 * (|v0Star| + Real.sqrt L * κ₂ ^ 2 / 2)
    let K₁ : ℝ := κ₂ ^ 2 * Real.sqrt L * Real.sqrt (2 * E₀) + C_v
    ∀ᵐ r ∂(volume.restrict (Ioo tStar (tStar + δ₁))),
      (1 / 2 : ℝ) * ((∫ x in (0 : ℝ)..L, (u_t r : ℝ → ℝ) x ^ 2) -
          modeVelocity L κ₁ hL v₁ u h_u 0 r ^ 2) +
        (κ₁ ^ 2 / 2) * ∫ x in (0 : ℝ)..L,
          TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (uH2 r)) x ^ 2 ≤
        K₁ * (r - tStar) := by
  intro E₀ v0Star C_v K₁
  have hE₀_nn : 0 ≤ E₀ := by dsimp only [E₀]; rw [hE₀_eq]; positivity
  have hvel_diff_bd : ∀ r ∈ Icc tStar (tStar + δ₁),
      (v0Star ^ 2 - modeVelocity L κ₁ hL v₁ u h_u 0 r ^ 2) / 2 ≤ C_v * (r - tStar) := by
    intro r hr
    have h1 := h.abs_modeVelocity_zero_sub_le htStar.le hr.1
    have hr_le : r - tStar ≤ 1 :=
      (sub_le_sub_right hr.2 tStar).trans_eq (add_sub_cancel_left _ _) |>.trans hδ₁_le
    have hsum_bd : |v0Star + modeVelocity L κ₁ hL v₁ u h_u 0 r| ≤
        2 * |v0Star| + Real.sqrt L * κ₂ ^ 2 := by
      have htri : |v0Star + modeVelocity L κ₁ hL v₁ u h_u 0 r| =
          |2 * v0Star + (modeVelocity L κ₁ hL v₁ u h_u 0 r - v0Star)| := by ring_nf
      rw [htri]
      have htri2 := abs_add_le (2 * v0Star) (modeVelocity L κ₁ hL v₁ u h_u 0 r - v0Star)
      rw [abs_mul, abs_two] at htri2
      have h3 : Real.sqrt L * κ₂ ^ 2 * (r - tStar) ≤ Real.sqrt L * κ₂ ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hr_le (by positivity)
      linarith
    have hprod : |(v0Star - modeVelocity L κ₁ hL v₁ u h_u 0 r) *
        (v0Star + modeVelocity L κ₁ hL v₁ u h_u 0 r)| ≤ 2 * (C_v * (r - tStar)) := by
      rw [abs_mul, abs_sub_comm]
      have hm := mul_le_mul h1 hsum_bd (abs_nonneg _)
        (mul_nonneg (by positivity) (sub_nonneg.mpr hr.1))
      refine hm.trans_eq ?_
      dsimp only [C_v]; ring
    have hsq_eq : v0Star ^ 2 - modeVelocity L κ₁ hL v₁ u h_u 0 r ^ 2 =
        (v0Star - modeVelocity L κ₁ hL v₁ u h_u 0 r) *
          (v0Star + modeVelocity L κ₁ hL v₁ u h_u 0 r) := by ring
    linarith [(abs_le.mp hprod).2]
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hdissip] with r hr hrE
  have hrIcc : r ∈ Icc tStar (tStar + δ₁) := Ioo_subset_Icc_self hr
  have hphi_int : IntervalIntegrable (fun x ↦ phiPotential κ₂ (u r x)) volume 0 L :=
    ((continuous_phiPotential κ₂).comp_continuousOn
      (h.continuousOn_space (htStar.le.trans hr.1.le))).intervalIntegrable_of_Icc hL.le
  have hsplit := beamEnergy_eq_split (κ₁ := κ₁) hL (u_t r)
    (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (uH2 r))) hphi_int
  rw [hsplit, hE₀_eq] at hrE
  have hphi_def_bd : L * κ₂ ^ 2 / 2 - ∫ x in (0 : ℝ)..L, phiPotential κ₂ (u r x) ≤
      κ₂ ^ 2 * Real.sqrt L * Real.sqrt (2 * E₀) * (r - tStar) := by
    let m := modeCoeff L u 0 r / Real.sqrt L
    have hm : 1 ≤ |m| := hα_abs_ge r hrIcc
    have hpt : L * κ₂ ^ 2 / 2 - ∫ x in (0 : ℝ)..L, phiPotential κ₂ (u r x) =
        ∫ x in (0 : ℝ)..L, (κ₂ ^ 2 / 2 - phiPotential κ₂ (u r x)) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const hphi_int,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring
    have hi_abs : IntervalIntegrable (fun x ↦ κ₂ ^ 2 * |u r x - m|) volume 0 L :=
      (continuousOn_const.mul ((h.continuousOn_space (htStar.le.trans hr.1.le)).sub
        continuousOn_const).abs).intervalIntegrable_of_Icc hL.le
    have hmono : ∫ x in (0 : ℝ)..L, (κ₂ ^ 2 / 2 - phiPotential κ₂ (u r x)) ≤
        κ₂ ^ 2 * ∫ x in (0 : ℝ)..L, |u r x - m| := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hL.le (intervalIntegrable_const.sub hphi_int) hi_abs
        fun x _ ↦ phiPotential_sub_le_sq_mul_abs_sub hm
    have hcs := intervalIntegral_mul_sq_le hL.le (f := fun _ ↦ (1 : ℝ)) (g := fun x ↦ |u r x - m|)
      intervalIntegrable_const
      ((((h.continuousOn_space (htStar.le.trans hr.1.le)).sub
        continuousOn_const).abs.pow 2).intervalIntegrable_of_Icc hL.le)
      ((continuousOn_const.mul ((h.continuousOn_space (htStar.le.trans hr.1.le)).sub
        continuousOn_const).abs).intervalIntegrable_of_Icc hL.le)
    simp only [one_mul, mul_one, one_pow, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      sq_abs] at hcs
    have hsq_l1 : (∫ x in (0 : ℝ)..L, |u r x - m|) ^ 2 ≤
        (Real.sqrt L * Real.sqrt (2 * E₀) * (r - tStar)) ^ 2 := by
      have h1 := hcs.trans (mul_le_mul_of_nonneg_left (hstep1 r hrIcc) hL.le)
      refine h1.trans_eq ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt hL.le, Real.sq_sqrt (by positivity)]
      ring
    have hl1 := le_of_sq_le_sq hsq_l1 (mul_nonneg (by positivity) (sub_nonneg.mpr hrIcc.1))
    calc
      L * κ₂ ^ 2 / 2 - ∫ x in (0 : ℝ)..L, phiPotential κ₂ (u r x)
          = ∫ x in (0 : ℝ)..L, (κ₂ ^ 2 / 2 - phiPotential κ₂ (u r x)) := hpt
      _ ≤ κ₂ ^ 2 * ∫ x in (0 : ℝ)..L, |u r x - m| := hmono
      _ ≤ κ₂ ^ 2 * (Real.sqrt L * Real.sqrt (2 * E₀) * (r - tStar)) :=
          mul_le_mul_of_nonneg_left hl1 (sq_nonneg _)
      _ = κ₂ ^ 2 * Real.sqrt L * Real.sqrt (2 * E₀) * (r - tStar) := by ring
  have hvd := hvel_diff_bd r hrIcc
  dsimp only [K₁]
  linarith

private lemma IsDissipativeSolution.agmon_pow_eight_of_crossing
    {L κ₁ κ₂ : ℝ} {hL : 0 < L} (hκ₁ : 0 < κ₁)
    {v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {u : ℝ → ℝ → ℝ}
    {uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {h_u : ℝ → ℝ → ℝ}
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u)
    {tStar δ₁ K₁ : ℝ} (htStar : 0 < tStar) (hK₁_nn : 0 ≤ K₁)
    (hmodes_star : ∀ n : ℕ, 0 < n → modeCoeff L u n tStar = 0)
    (hgood_all : ∀ᵐ r ∂(volume.restrict (Ioo tStar (tStar + δ₁))),
      (TauCeti.Wkp.value 2 (uH2 r) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)] u r ∧
      (TauCeti.Wkp.derivIntervalRepresentativeL hL (uH2 r) ⟨0, left_mem_Icc.2 hL.le⟩ = 0 ∧
       TauCeti.Wkp.derivIntervalRepresentativeL hL (uH2 r) ⟨L, right_mem_Icc.2 hL.le⟩ = 0) ∧
      (∀ n : ℕ, modeVelCoeff L hL u_t n r = modeVelocity L κ₁ hL v₁ u h_u n r))
    (hstep2_energy : ∀ᵐ r ∂(volume.restrict (Ioo tStar (tStar + δ₁))),
      (1 / 2 : ℝ) * ((∫ x in (0 : ℝ)..L, (u_t r : ℝ → ℝ) x ^ 2) -
          modeVelocity L κ₁ hL v₁ u h_u 0 r ^ 2) +
        (κ₁ ^ 2 / 2) * ∫ x in (0 : ℝ)..L,
          TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (uH2 r)) x ^ 2 ≤
        K₁ * (r - tStar)) :
    let K₂ : ℝ := 16 * K₁ ^ 3 * (2 * K₁ / κ₁ ^ 2) + 1
    ∀ t ∈ Ioo tStar (tStar + δ₁), ∀ x ∈ Icc (0 : ℝ) L,
      (u t x - modeCoeff L u 0 t / Real.sqrt L) ^ 8 ≤ K₂ * (t - tStar) ^ 10 := by
  intro K₂
  have hstep2_l2 : ∀ t ∈ Icc tStar (tStar + δ₁),
      ∫ x in (0 : ℝ)..L, (u t x - modeCoeff L u 0 t / Real.sqrt L) ^ 2 ≤ K₁ * (t - tStar) ^ 3 := by
    intro t ht
    have hsub : Ioo tStar t ⊆ Ioo tStar (tStar + δ₁) := fun _ hr ↦ ⟨hr.1, hr.2.trans_le ht.2⟩
    have hC_cont : ContinuousOn (fun r : ℝ ↦ 2 * K₁ * (r - tStar)) (Icc tStar t) :=
      (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
    have hres := l2_zero_mean_tail_sq_le_of_sum_vel_le h htStar.le ht.1 hmodes_star hC_cont
      fun N ↦ by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hstep2_energy,
        ae_restrict_of_ae_restrict_of_subset hsub hgood_all] with r hrE_bd ⟨_, _, hrV⟩
      have hhs := FourierSeries.hasSum_intervalCosineBasis_repr_sq hL (u_t r)
      have hsum_le := hhs.summable.sum_le_tsum (Finset.range (N + 1)) (fun _ _ ↦ sq_nonneg _)
      rw [hhs.tsum_eq, Finset.range_eq_Ico,
        Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N + 1), zero_add,
        Finset.Ico_add_one_right_eq_Icc] at hsum_le
      have hcongr : ∑ n ∈ Finset.Icc 1 N,
          (FourierSeries.intervalCosineBasis hL).repr (u_t r) n ^ 2 =
          ∑ n ∈ Finset.Icc 1 N, modeVelocity L κ₁ hL v₁ u h_u n r ^ 2 := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [← modeVelCoeff_def L hL u_t n r, hrV n]
      have hv0_eq : (FourierSeries.intervalCosineBasis hL).repr (u_t r) 0 =
          modeVelocity L κ₁ hL v₁ u h_u 0 r := by
        rw [← modeVelCoeff_def L hL u_t 0 r, hrV 0]
      rw [hv0_eq, hcongr] at hsum_le
      have huxx_nn : 0 ≤ (κ₁ ^ 2 / 2) * ∫ x in (0 : ℝ)..L,
          TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (uH2 r)) x ^ 2 :=
        mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _)
      linarith
    have hint_lin : ∫ r in tStar..t, 2 * K₁ * (r - tStar) = K₁ * (t - tStar) ^ 2 := by
      have hd : ∀ r ∈ uIcc tStar t, HasDerivAt (fun r : ℝ ↦ K₁ * (r - tStar) ^ 2)
          (2 * K₁ * (r - tStar)) r := fun r _ ↦ by
        have h1 := (((hasDerivAt_id r).sub_const tStar).pow 2).const_mul K₁
        convert h1 using 1
        · ext x; simp
        · simp; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _)]
      ring
    rw [hint_lin] at hres
    linarith [hres]
  have h_agmon_ae : ∀ᵐ t ∂(volume.restrict (Ioo tStar (tStar + δ₁))),
      ∀ x ∈ Icc (0 : ℝ) L,
        (u t x - modeCoeff L u 0 t / Real.sqrt L) ^ 8 ≤ K₂ * (t - tStar) ^ 10 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hgood_all, hstep2_energy]
      with t ht ⟨ht_val, ⟨ht_bc0, ht_bcL⟩, htV⟩ htE
    have htIcc : t ∈ Icc tStar (tStar + δ₁) := Ioo_subset_Icc_self ht
    have hsub_nn : 0 ≤ t - tStar := sub_nonneg.mpr ht.1.le
    have hkin_nn : 0 ≤ (1 / 2 : ℝ) * ((∫ x in (0 : ℝ)..L, (u_t t : ℝ → ℝ) x ^ 2) -
        modeVelocity L κ₁ hL v₁ u h_u 0 t ^ 2) := by
      have hhs := FourierSeries.hasSum_intervalCosineBasis_repr_sq hL (u_t t)
      have h0 : (FourierSeries.intervalCosineBasis hL).repr (u_t t) 0 ^ 2 ≤
          ∫ x in (0 : ℝ)..L, (u_t t : ℝ → ℝ) x ^ 2 := by
        rw [← hhs.tsum_eq]
        exact hhs.summable.le_tsum 0 fun _ _ ↦ sq_nonneg _
      have hv0_eq : (FourierSeries.intervalCosineBasis hL).repr (u_t t) 0 =
          modeVelocity L κ₁ hL v₁ u h_u 0 t := by
        rw [← modeVelCoeff_def L hL u_t 0 t, htV 0]
      rw [hv0_eq] at h0
      linarith
    have huxx_bd : ∫ x in (0 : ℝ)..L,
        TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (uH2 t)) x ^ 2 ≤
        (2 * K₁ / κ₁ ^ 2) * (t - tStar) := by
      have h1 : (κ₁ ^ 2 / 2) * ∫ x in (0 : ℝ)..L,
          TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (uH2 t)) x ^ 2 ≤ K₁ * (t - tStar) := by
        linarith
      calc
        ∫ x in (0 : ℝ)..L, TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (uH2 t)) x ^ 2
            ≤ (K₁ * (t - tStar)) / (κ₁ ^ 2 / 2) := (le_div_iff₀ (by positivity)).mpr (by linarith)
        _ = (2 * K₁ / κ₁ ^ 2) * (t - tStar) := by ring
    have hw_bd := hstep2_l2 t htIcc
    have hw_nn : 0 ≤ ∫ y in (0 : ℝ)..L, (u t y - modeCoeff L u 0 t / Real.sqrt L) ^ 2 :=
      intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _
    have hag := agmon_zero_mean_pow_eight_le hL (uH2 t) ht_bc0 ht_bcL
      (h.continuousOn_space (htStar.le.trans ht.1.le)) ht_val
    intro x hx
    have h1 := hag x hx
    rw [← modeCoeff_def] at h1
    have hpow3 : (∫ y in (0 : ℝ)..L, (u t y - modeCoeff L u 0 t / Real.sqrt L) ^ 2) ^ 3 ≤
        (K₁ * (t - tStar) ^ 3) ^ 3 := pow_le_pow_left₀ hw_nn hw_bd 3
    have hmul : 16 * (∫ y in (0 : ℝ)..L, (u t y - modeCoeff L u 0 t / Real.sqrt L) ^ 2) ^ 3 *
          (∫ y in (0 : ℝ)..L, TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (uH2 t)) y ^ 2) ≤
        16 * (K₁ * (t - tStar) ^ 3) ^ 3 * ((2 * K₁ / κ₁ ^ 2) * (t - tStar)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpow3 (by norm_num)) huxx_bd
        (intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _) (by positivity)
    have hrhs_eq : 16 * (K₁ * (t - tStar) ^ 3) ^ 3 * ((2 * K₁ / κ₁ ^ 2) * (t - tStar)) =
        (16 * K₁ ^ 3 * (2 * K₁ / κ₁ ^ 2)) * (t - tStar) ^ 10 := by ring
    have h10_nn : 0 ≤ (t - tStar) ^ 10 := by positivity
    dsimp only [K₂]
    linarith [h1.trans (hmul.trans_eq hrhs_eq)]
  intro t₀ ht₀ x hx
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let f : ℝ → ℝ := fun t ↦ (u t x - modeCoeff L u 0 t / Real.sqrt L) ^ 8 - K₂ * (t - tStar) ^ 10
  have hf_cont : ContinuousOn f (Icc tStar (tStar + δ₁)) := by
    have hu_line : ContinuousOn (fun t ↦ u t x) (Icc tStar (tStar + δ₁)) :=
      h.continuousOn.comp (continuousOn_id.prodMk continuousOn_const :
        ContinuousOn (fun t : ℝ ↦ (t, x)) (Icc tStar (tStar + δ₁)))
        fun _ ht ↦ ⟨htStar.le.trans ht.1, hx⟩
    have hα_line : ContinuousOn (fun t ↦ modeCoeff L u 0 t / Real.sqrt L)
        (Icc tStar (tStar + δ₁)) :=
      ((continuousOn_modeCoeff hL h.continuousOn 0).mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr htStar.le))).div_const _
    exact ((hu_line.sub hα_line).pow 8).sub
      (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 10))
  have hf_at : ContinuousAt f t₀ := hf_cont.continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)
  obtain ⟨η, hη, hη_ball⟩ := Metric.continuousAt_iff.mp hf_at ε hε
  let ρ : ℝ := min η (min (t₀ - tStar) (tStar + δ₁ - t₀))
  have hρ : 0 < ρ := lt_min hη (lt_min (sub_pos.mpr ht₀.1) (sub_pos.mpr ht₀.2))
  have hsub_Ioo : Ioo (t₀ - ρ) (t₀ + ρ) ⊆ Ioo tStar (tStar + δ₁) := fun r hr ↦
    ⟨by linarith [hr.1, min_le_right η (min (t₀ - tStar) (tStar + δ₁ - t₀)),
      min_le_left (t₀ - tStar) (tStar + δ₁ - t₀)],
     by linarith [hr.2, min_le_right η (min (t₀ - tStar) (tStar + δ₁ - t₀)),
      min_le_right (t₀ - tStar) (tStar + δ₁ - t₀)]⟩
  have hne : (ae (volume.restrict (Ioo (t₀ - ρ) (t₀ + ρ)))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioo]
    simp [ENNReal.ofReal_eq_zero]
    linarith
  obtain ⟨t, ht_Ioo, ht_ag⟩ := ((ae_restrict_mem measurableSet_Ioo).and
    (ae_restrict_of_ae_restrict_of_subset hsub_Ioo h_agmon_ae)).exists
  have hdist : dist t t₀ < η := by
    rw [Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith [ht_Ioo.2, min_le_left η (min (t₀ - tStar) (tStar + δ₁ - t₀))],
      by linarith [ht_Ioo.1, min_le_left η (min (t₀ - tStar) (tStar + δ₁ - t₀))]⟩
  have hf_diff := hη_ball hdist
  rw [Real.dist_eq] at hf_diff
  have ht_le : f t ≤ 0 := sub_nonpos.mpr (ht_ag x hx)
  linarith [(abs_lt.mp hf_diff).1]

/-- Local detachment bootstrap past the first threshold-crossing time `tStar`: without assuming
`C¹` regularity or energy preservation, energy dissipation and the `H²` Agmon inequality force
`1 < |u t x|` on `(tStar, tStar + δ] × [0, L]` for some `δ > 0`. -/
private lemma IsDissipativeSolution.local_detached_of_const_init_of_detached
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
    {tStar : ℝ} (htStar : 0 < tStar) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hα_σ : modeCoeff L u 0 tStar = σ * Real.sqrt L)
    (hmodes_star : ∀ n : ℕ, 0 < n →
      modeCoeff L u n tStar = 0 ∧ modeVelocity L κ₁ hL v₁ u h_u n tStar = 0)
    (hE₀ : modeVelocity L κ₁ hL v₁ u h_u 0 tStar ^ 2 = L * (c₁ ^ 2 + κ₂ ^ 2 * c₀ ^ 2 - κ₂ ^ 2))
    (hv_sign : 0 < σ * modeVelocity L κ₁ hL v₁ u h_u 0 tStar) :
    ∃ δ > 0, ∀ t ∈ Ioc tStar (tStar + δ), ∀ x ∈ Icc (0 : ℝ) L, 1 < |u t x| := by
  let v0Star := modeVelocity L κ₁ hL v₁ u h_u 0 tStar
  let cStar : ℝ := (σ * v0Star) / (2 * Real.sqrt L)
  let δ₁ : ℝ := min 1 ((σ * v0Star) / (2 * (Real.sqrt L * κ₂ ^ 2 + 1)))
  obtain ⟨hcStar_pos, hδ₁, _, hα_lb, hα_abs_ge⟩ :=
    h.mean_mode_lower_of_crossing htStar hσ hα_σ hv_sign
  let E₀ : ℝ := beamInitialEnergy L κ₁ κ₂ v₀ v₁
  have hE₀_eq : E₀ = L * κ₂ ^ 2 / 2 + v0Star ^ 2 / 2 := by
    dsimp only [E₀, v0Star]
    rw [beamInitialEnergy_const hL hv₀ hv₁, phiPotential_of_abs_le hc₀.le, hE₀]
    ring
  have hE₀_nn : 0 ≤ E₀ := by rw [hE₀_eq]; positivity
  have hsubIoi : Ioo tStar (tStar + δ₁) ⊆ Ioi (0 : ℝ) :=
    fun _ hr ↦ lt_of_lt_of_le htStar hr.1.le
  have hvel_ae : ∀ᵐ r ∂(volume.restrict (Ioi 0)), ∀ n : ℕ,
      modeVelCoeff L hL u_t n r = modeVelocity L κ₁ hL v₁ u h_u n r :=
    ae_all_iff.mpr h.modeVelCoeff_ae_eq_modeVelocity
  have hdissip := ae_restrict_of_ae_restrict_of_subset hsubIoi h.energy_dissip
  have hgood : ∀ᵐ r ∂(volume.restrict (Ioo tStar (tStar + δ₁))),
      (TauCeti.Wkp.value 2 (uH2 r) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)] u r ∧
      (TauCeti.Wkp.derivIntervalRepresentativeL hL (uH2 r) ⟨0, left_mem_Icc.2 hL.le⟩ = 0 ∧
       TauCeti.Wkp.derivIntervalRepresentativeL hL (uH2 r) ⟨L, right_mem_Icc.2 hL.le⟩ = 0) ∧
      (∀ n : ℕ, modeVelCoeff L hL u_t n r = modeVelocity L κ₁ hL v₁ u h_u n r) :=
    (ae_restrict_of_ae_restrict_of_subset hsubIoi h.ae_value_eq).and
      ((ae_restrict_of_ae_restrict_of_subset hsubIoi h.ae_neumann).and
        (ae_restrict_of_ae_restrict_of_subset hsubIoi hvel_ae))
  have hstep1 := h.l2_tail_linear_of_crossing htStar (fun n hn ↦ (hmodes_star n hn).1)
    (hdissip.and (ae_restrict_of_ae_restrict_of_subset hsubIoi hvel_ae))
  let C_v : ℝ := Real.sqrt L * κ₂ ^ 2 * (|v0Star| + Real.sqrt L * κ₂ ^ 2 / 2)
  let K₁ : ℝ := κ₂ ^ 2 * Real.sqrt L * Real.sqrt (2 * E₀) + C_v
  have hK₁_nn : 0 ≤ K₁ := by positivity
  have hstep2_energy := h.energy_dissip_rate_of_crossing htStar (min_le_left _ _) hα_abs_ge
    hE₀_eq hstep1 hdissip
  let K₂ : ℝ := 16 * K₁ ^ 3 * (2 * K₁ / κ₁ ^ 2) + 1
  have hK₂_pos : 0 < K₂ := by positivity
  have h_agmon := h.agmon_pow_eight_of_crossing hκ₁ htStar hK₁_nn
    (fun n hn ↦ (hmodes_star n hn).1) hgood hstep2_energy
  let δ : ℝ := min (δ₁ / 2) (cStar ^ 4 / (2 * Real.sqrt K₂))
  have hδ : 0 < δ := lt_min (half_pos hδ₁) (div_pos (pow_pos hcStar_pos 4)
    (mul_pos two_pos (Real.sqrt_pos.mpr hK₂_pos)))
  refine ⟨δ, hδ, fun t ht x hx ↦ ?_⟩
  have ht_Ioo : t ∈ Ioo tStar (tStar + δ₁) :=
    ⟨ht.1, lt_of_le_of_lt ht.2
      (by linarith [min_le_left (δ₁ / 2) (cStar ^ 4 / (2 * Real.sqrt K₂))])⟩
  have hdiff_lt : t - tStar < cStar ^ 4 / Real.sqrt K₂ := by
    have hle1 : t - tStar ≤ δ := sub_le_iff_le_add'.mpr ht.2
    have hle2 : δ ≤ cStar ^ 4 / (2 * Real.sqrt K₂) := min_le_right _ _
    have hpos_d : 0 < cStar ^ 4 / (2 * Real.sqrt K₂) :=
      div_pos (pow_pos hcStar_pos 4) (mul_pos two_pos (Real.sqrt_pos.mpr hK₂_pos))
    have hhalf : cStar ^ 4 / (2 * Real.sqrt K₂) = (1 / 2) * (cStar ^ 4 / Real.sqrt K₂) := by ring
    linarith
  have hsub_pos : 0 < t - tStar := sub_pos.mpr ht.1
  have hsq2 : K₂ * (t - tStar) ^ 2 < cStar ^ 8 := by
    have h1 : Real.sqrt K₂ * (t - tStar) < cStar ^ 4 :=
      (lt_div_iff₀' (Real.sqrt_pos.mpr hK₂_pos)).mp hdiff_lt
    have hsq := pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
    rw [mul_pow, Real.sq_sqrt hK₂_pos.le, ← pow_mul] at hsq
    simpa using hsq
  have hpow10 : K₂ * (t - tStar) ^ 10 < (cStar * (t - tStar)) ^ 8 := by
    calc
      K₂ * (t - tStar) ^ 10 = (K₂ * (t - tStar) ^ 2) * (t - tStar) ^ 8 := by ring
      _ < cStar ^ 8 * (t - tStar) ^ 8 := mul_lt_mul_of_pos_right hsq2 (pow_pos hsub_pos 8)
      _ = (cStar * (t - tStar)) ^ 8 := by ring
  have hw_lt : |u t x - modeCoeff L u 0 t / Real.sqrt L| < cStar * (t - tStar) := by
    have h8 : |u t x - modeCoeff L u 0 t / Real.sqrt L| ^ 8 < (cStar * (t - tStar)) ^ 8 := by
      calc
        |u t x - modeCoeff L u 0 t / Real.sqrt L| ^ 8
            = (|u t x - modeCoeff L u 0 t / Real.sqrt L| ^ 2) ^ 4 := by ring
        _ = ((u t x - modeCoeff L u 0 t / Real.sqrt L) ^ 2) ^ 4 := by rw [sq_abs]
        _ = (u t x - modeCoeff L u 0 t / Real.sqrt L) ^ 8 := by ring
        _ < (cStar * (t - tStar)) ^ 8 := lt_of_le_of_lt (h_agmon t ht_Ioo x hx) hpow10
    exact lt_of_pow_lt_pow_left₀ 8 (mul_nonneg hcStar_pos.le hsub_pos.le) h8
  have hα := hα_lb t (Ioo_subset_Icc_self ht_Ioo)
  have hσw : σ * u t x > 1 := by
    have hsub : |σ * u t x - σ * (modeCoeff L u 0 t / Real.sqrt L)| < cStar * (t - tStar) := by
      rw [← mul_sub, abs_mul]
      rcases hσ with h1 | h1 <;> simpa [h1] using hw_lt
    linarith [(abs_lt.mp hsub).1]
  rcases hσ with h1 | h1
  · rw [h1, one_mul] at hσw; exact lt_of_lt_of_le hσw (le_abs_self _)
  · rw [h1] at hσw; linarith [neg_le_abs (u t x)]

private lemma IsDissipativeSolution.global_detached_after_crossing
    {L κ₁ κ₂ : ℝ} {hL : 0 < L}
    {v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {u : ℝ → ℝ → ℝ}
    {uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {h_u : ℝ → ℝ → ℝ}
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u)
    {tStar δ : ℝ} (htStar : 0 < tStar) (hδ : 0 < δ)
    (hdet_loc : ∀ t ∈ Ioc tStar (tStar + δ), ∀ x ∈ Icc (0 : ℝ) L, 1 < |u t x|)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hα_σ : modeCoeff L u 0 tStar = σ * Real.sqrt L)
    (hmodes_star : ∀ n : ℕ, 0 < n →
      modeCoeff L u n tStar = 0 ∧ modeVelocity L κ₁ hL v₁ u h_u n tStar = 0)
    (hv_sign : 0 < σ * modeVelocity L κ₁ hL v₁ u h_u 0 tStar) :
    ∀ t ∈ Ioi tStar, ∀ x ∈ Icc (0 : ℝ) L, 1 < |u t x| := by
  have hposL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  by_contra hnot
  push Not at hnot
  obtain ⟨t_fail, ht_fail, x_fail, hx_fail, hfail⟩ := hnot
  have hfail_ge : tStar + δ < t_fail := by
    by_contra hle
    exact absurd (hdet_loc t_fail ⟨ht_fail, not_lt.mp hle⟩ x_fail hx_fail) (not_lt.mpr hfail)
  let F_set : Set ℝ := {t ∈ Icc (tStar + δ) t_fail | ∃ x ∈ Icc (0 : ℝ) L, |u t x| ≤ 1}
  let KF : Set (ℝ × ℝ) := {p ∈ Icc (tStar + δ) t_fail ×ˢ Icc 0 L | |u p.1 p.2| ≤ 1}
  have hKF_comp : IsCompact KF := by
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ |Function.uncurry u p|)
        (Icc (tStar + δ) t_fail ×ˢ Icc 0 L) :=
      (h.continuousOn.mono (Set.prod_mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (by linarith))) Subset.rfl)).abs
    exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) isClosed_Iic)
      fun _ hx ↦ hx.1
  have hF_comp : IsCompact F_set := by
    have hF_eq : F_set = Prod.fst '' KF := by
      ext t
      refine ⟨fun ⟨ht, x, hx, hle⟩ ↦ ⟨(t, x), ⟨⟨ht, hx⟩, hle⟩, rfl⟩,
        fun ⟨⟨s, x⟩, ⟨⟨ht, hx⟩, hle⟩, hst⟩ ↦ ?_⟩
      dsimp only at hst; subst hst; exact ⟨ht, x, hx, hle⟩
    rw [hF_eq]; exact hKF_comp.image continuous_fst
  have hF_ne : F_set.Nonempty := ⟨t_fail, ⟨hfail_ge.le, le_rfl⟩, x_fail, hx_fail, hfail⟩
  have hF_bdd : BddBelow F_set := ⟨tStar + δ, fun _ ht ↦ ht.1.1⟩
  let T₁ : ℝ := sInf F_set
  have hT₁_F : T₁ ∈ F_set := hF_comp.isClosed.csInf_mem hF_ne hF_bdd
  have hT₁_gt : tStar + δ < T₁ := by
    refine lt_of_le_of_ne hT₁_F.1.1 fun heq ↦ ?_
    obtain ⟨_, x, hx, hle⟩ := hT₁_F
    rw [← heq] at hle
    exact absurd (hdet_loc (tStar + δ) ⟨by linarith, le_rfl⟩ x hx) (not_lt.mpr hle)
  have hdet_open : ∀ t ∈ Ioo tStar T₁, ∀ x ∈ Ioo (0 : ℝ) L, 1 < |u t x| := by
    intro t ht x hx
    by_cases htd : t ≤ tStar + δ
    · exact hdet_loc t ⟨ht.1, htd⟩ x (Ioo_subset_Icc_self hx)
    · by_contra hle
      exact absurd (csInf_le hF_bdd ⟨⟨(not_le.mp htd).le, ht.2.le.trans hT₁_F.1.2⟩,
        x, Ioo_subset_Icc_self hx, not_lt.mp hle⟩) (not_le.mpr ht.2)
  have hmodes_T₁ : ∀ n : ℕ, 0 < n → modeCoeff L u n T₁ = 0 := fun n hn ↦ by
    have hsubIcc : Icc tStar T₁ ⊆ Ici 0 := fun _ ht ↦ htStar.le.trans ht.1
    exact (ode_harmonic_zero_eq_of_integral (by linarith : tStar ≤ T₁)
      (w := detachedFreq L κ₁ n)
      ((continuousOn_modeCoeff hL h.continuousOn n).mono hsubIcc)
      ((h.continuousOn_modeVelocity n).mono hsubIcc)
      (fun s r hs hr _ ↦ h.modeCoeff_sub_eq_integral n (htStar.le.trans hs) hr)
      (fun s r hs hr hrT₁ ↦ h.modeVelocity_sub_detached htStar.le hdet_open n hs hr hrT₁)
      (hmodes_star n hn).1 (hmodes_star n hn).2 T₁ ⟨by linarith, le_rfl⟩).1
  have h0_T₁ : modeCoeff L u 0 T₁ =
      modeCoeff L u 0 tStar + modeVelocity L κ₁ hL v₁ u h_u 0 tStar * (T₁ - tStar) :=
    (ode_linear_eq_of_integral (t₁ := tStar) (t₂ := T₁)
      (fun s r hs hr _ ↦ h.modeCoeff_sub_eq_integral 0 (htStar.le.trans hs) hr)
      (fun s r hs hr hrT₁ ↦ by
        simpa [detachedFreq_zero] using
          h.modeVelocity_sub_detached htStar.le hdet_open 0 hs hr hrT₁)
      T₁ ⟨by linarith, le_rfl⟩).1
  have huT₁_const := h.eq_const_of_pos_modeCoeff_eq_zero (by linarith) hmodes_T₁
  have hgt1_T₁ : ∀ x ∈ Icc (0 : ℝ) L, 1 < |u T₁ x| := by
    intro x hx
    have hσ_prod : σ * modeCoeff L u 0 T₁ > Real.sqrt L := by
      rw [h0_T₁, mul_add, hα_σ, ← mul_assoc]
      have hσ2 : σ * σ = 1 := by rcases hσ with h1 | h1 <;> simp [h1]
      rw [hσ2, one_mul, ← mul_assoc]
      linarith [mul_pos hv_sign (by linarith : 0 < T₁ - tStar)]
    have h1 : 1 < σ * u T₁ x := by
      rw [huT₁_const x hx, mul_div_assoc']
      exact (one_lt_div hposL).mpr hσ_prod
    rcases hσ with h1' | h1'
    · rw [h1', one_mul] at h1; exact lt_of_lt_of_le h1 (le_abs_self _)
    · rw [h1'] at h1; linarith [neg_le_abs (u T₁ x)]
  obtain ⟨_, x, hx, hle⟩ := hT₁_F
  exact absurd (hgt1_T₁ x hx) (not_lt.mpr hle)

private lemma IsDissipativeSolution.energyPreserving_of_spatially_const
    {L κ₁ κ₂ : ℝ} {hL : 0 < L}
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
    {tStar : ℝ} (htStar : 0 < tStar)
    (htStar_lt : ∀ t ∈ Ico (0 : ℝ) tStar, ∀ x ∈ Icc (0 : ℝ) L, |u t x| < 1)
    (hdet_all : ∀ t ∈ Ioi tStar, ∀ x ∈ Icc (0 : ℝ) L, 1 < |u t x|)
    (hE₀ : modeVelocity L κ₁ hL v₁ u h_u 0 tStar ^ 2 = L * (c₁ ^ 2 + κ₂ ^ 2 * c₀ ^ 2 - κ₂ ^ 2))
    (hmodes_all : ∀ t ∈ Ici (0 : ℝ), ∀ n : ℕ, 0 < n →
      modeCoeff L u n t = 0 ∧ modeVelocity L κ₁ hL v₁ u h_u n t = 0)
    (hconst_all : ∀ t ∈ Ici (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) L,
      u t x = modeCoeff L u 0 t / Real.sqrt L) :
    IsEnergyPreserving L κ₁ κ₂ v₀ v₁ u uH2 u_t := by
  have hposL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  rw [isEnergyPreserving_iff]
  have hvel_ae := ae_all_iff.mpr h.modeVelCoeff_ae_eq_modeVelocity
  filter_upwards [ae_restrict_mem measurableSet_Ioi, h.ae_value_eq, hvel_ae,
    ae_restrict_of_ae (volume.ae_ne tStar)] with t ht ht_val ht_vel hne_star
  have huH2_eq : uH2 t = constWkp L (modeCoeff L u 0 t / Real.sqrt L) := by
    apply TauCeti.Wkp.ext 2
    rw [value_constWkp]
    apply Lp.ext
    have hae_const : u t =ᵐ[volume.restrict (Ioo (0 : ℝ) L)]
        fun _ ↦ modeCoeff L u 0 t / Real.sqrt L := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact hconst_all t ht.le x (Ioo_subset_Icc_self hx)
    exact ht_val.trans (hae_const.trans (coeFn_constLp L _).symm)
  have hut_eq : u_t t = constLp L (modeVelocity L κ₁ hL v₁ u h_u 0 t / Real.sqrt L) := by
    apply (FourierSeries.intervalCosineBasis hL).repr.injective
    ext n
    rw [intervalCosineBasis_repr_constLp hL, ← modeVelCoeff_def L hL u_t n t, ht_vel n]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [div_mul_cancel₀ _ hposL.ne']
    · simp [hn.ne', (hmodes_all t ht.le n hn).2]
  have hE_pt : beamEnergy L κ₁ κ₂ (u_t t)
        (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (uH2 t))) (u t) =
      modeVelocity L κ₁ hL v₁ u h_u 0 t ^ 2 / 2 +
        L * phiPotential κ₂ (modeCoeff L u 0 t / Real.sqrt L) := by
    have hcongr : beamEnergy L κ₁ κ₂ (u_t t)
          (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (uH2 t))) (u t) =
        beamEnergy L κ₁ κ₂ (constLp L (modeVelocity L κ₁ hL v₁ u h_u 0 t / Real.sqrt L))
          (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2
            (constWkp L (modeCoeff L u 0 t / Real.sqrt L))))
          (fun _ ↦ modeCoeff L u 0 t / Real.sqrt L) := by
      rw [huH2_eq, hut_eq, beamEnergy_def, beamEnergy_def,
        intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [hconst_all t ht.le x (Ioo_subset_Icc_self hx)]
    rw [hcongr, beamEnergy_const hL, div_pow, Real.sq_sqrt hL.le]
    field_simp [hL.ne']
  have hEinit : beamInitialEnergy L κ₁ κ₂ v₀ v₁ = L * (c₁ ^ 2 / 2 + κ₂ ^ 2 * c₀ ^ 2 / 2) := by
    rw [beamInitialEnergy_const hL hv₀ hv₁, phiPotential_of_abs_le hc₀.le]
  rcases lt_or_gt_of_ne hne_star with hlt | hgt
  · have habs : |modeCoeff L u 0 t / Real.sqrt L| ≤ 1 := by
      have hlt1 := htStar_lt t ⟨ht.le, hlt⟩ 0 ⟨le_rfl, hL.le⟩
      rw [hconst_all t ht.le 0 ⟨le_rfl, hL.le⟩] at hlt1
      exact hlt1.le
    rw [hE_pt, phiPotential_of_abs_le habs, hEinit]
    let y := modeCoeff L u 0
    let v := modeVelocity L κ₁ hL v₁ u h_u 0
    let E : ℝ → ℝ := fun s ↦ v s ^ 2 + κ₂ ^ 2 * y s ^ 2
    have hyc : ContinuousOn y (Icc 0 t) :=
      (continuousOn_modeCoeff hL h.continuousOn 0).mono Icc_subset_Ici_self
    have hvc : ContinuousOn v (Icc 0 t) :=
      (h.continuousOn_modeVelocity 0).mono Icc_subset_Ici_self
    have hyd : ∀ r ∈ Ioo (0 : ℝ) t, HasDerivAt y (v r) r := fun r hr ↦
      (h.hasDerivWithinAt_modeCoeff 0 hr.1.le).hasDerivAt (Ici_mem_nhds hr.1)
    have hvd : ∀ r ∈ Ioo (0 : ℝ) t, HasDerivAt v (-(κ₂ ^ 2 * y r)) r := fun r hr ↦ by
      have hint : IntervalIntegrable (fun s ↦ -(κ₂ ^ 2 * y s)) volume 0 t :=
        (continuousOn_const.mul hyc).neg.intervalIntegrable_of_Icc ht.le
      have hmeas : StronglyMeasurableAtFilter (fun s ↦ -(κ₂ ^ 2 * y s)) (𝓝 r) volume :=
        ((continuousOn_const.mul hyc).neg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter
          isOpen_Ioo r hr
      have hprim : HasDerivAt (fun s ↦ v 0 + ∫ x in (0 : ℝ)..s, -(κ₂ ^ 2 * y x))
          (-(κ₂ ^ 2 * y r)) r := by
        have h1 := intervalIntegral.integral_hasDerivAt_right
          (hint.mono_set (uIcc_subset_uIcc left_mem_uIcc
            (Icc_subset_uIcc (Ioo_subset_Icc_self hr))))
          hmeas ((continuousOn_const.mul hyc).neg.continuousAt (Icc_mem_nhds hr.1 hr.2))
        simpa using h1.const_add (v 0)
      refine hprim.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
      have hsub := h.modeVelocity_sub_attached le_rfl
        (fun τ hτ x hx ↦ htStar_lt τ ⟨hτ.1.le, hτ.2.trans hlt⟩ x (Ioo_subset_Icc_self hx))
        0 le_rfl hs.1.le hs.2.le
      simp only [attachedFreq_zero, sq_abs] at hsub
      linarith
    have hEd : ∀ r ∈ Ioo (0 : ℝ) t, HasDerivAt E 0 r := fun r hr ↦ by
      have hd := ((hvd r hr).pow 2).add (((hyd r hr).pow 2).const_mul (κ₂ ^ 2))
      convert hd using 1
      norm_num; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le
      ((hvc.pow 2).add (continuousOn_const.mul (hyc.pow 2))) hEd intervalIntegrable_const
    simp only [intervalIntegral.integral_zero, Pi.add_apply, Pi.mul_apply, Pi.pow_apply] at hftc
    have hy0 : y 0 = c₀ * Real.sqrt L := by
      change modeCoeff L u 0 0 = c₀ * Real.sqrt L
      rw [h.modeCoeff_zero_eq 0, Lp.ext (hv₀.trans (coeFn_constLp L c₀).symm),
        intervalCosineBasis_repr_constLp hL]
      simp
    have hv0 : v 0 = c₁ * Real.sqrt L := by
      change modeVelocity L κ₁ hL v₁ u h_u 0 0 = c₁ * Real.sqrt L
      rw [modeVelocity_zero, Lp.ext (hv₁.trans (coeFn_constLp L c₁).symm),
        intervalCosineBasis_repr_constLp hL]
      simp
    have hE_eq : E t = E 0 := by linarith
    dsimp only [E] at hE_eq
    rw [hv0, hy0] at hE_eq
    have hv_sq : (c₁ * Real.sqrt L) ^ 2 = c₁ ^ 2 * L := by rw [mul_pow, Real.sq_sqrt hL.le]
    have hy_sq : (c₀ * Real.sqrt L) ^ 2 = c₀ ^ 2 * L := by rw [mul_pow, Real.sq_sqrt hL.le]
    have hy_div : L * (κ₂ ^ 2 * (y t / Real.sqrt L) ^ 2 / 2) = κ₂ ^ 2 * y t ^ 2 / 2 := by
      rw [div_pow, Real.sq_sqrt hL.le]; field_simp [hL.ne']
    rw [hy_div]
    change v t ^ 2 / 2 + κ₂ ^ 2 * y t ^ 2 / 2 = L * (c₁ ^ 2 / 2 + κ₂ ^ 2 * c₀ ^ 2 / 2)
    nlinarith
  · have hgt1 : 1 < |modeCoeff L u 0 t / Real.sqrt L| := by
      have h1 := hdet_all t hgt 0 ⟨le_rfl, hL.le⟩
      rwa [hconst_all t ht.le 0 ⟨le_rfl, hL.le⟩] at h1
    have hv_eq : modeVelocity L κ₁ hL v₁ u h_u 0 t = modeVelocity L κ₁ hL v₁ u h_u 0 tStar :=
      (ode_linear_eq_of_integral (t₁ := tStar) (t₂ := t)
        (fun s r hs hr _ ↦ h.modeCoeff_sub_eq_integral 0 (htStar.le.trans hs) hr)
        (fun s r hs hr _ ↦ by
          simpa [detachedFreq_zero] using
            h.modeVelocity_sub_detached htStar.le
              (fun τ hτ x hx ↦ hdet_all τ hτ.1 x (Ioo_subset_Icc_self hx)) 0 hs hr le_rfl)
        t ⟨hgt.le, le_rfl⟩).2
    rw [hE_pt, phiPotential_of_one_lt_abs hgt1, hv_eq, hE₀, hEinit]
    ring

/-- **Automatic `C¹` regularity, energy preservation, and global constancy under full-interval
detachment:**
If a dissipative weak solution with `0 < κ₁` starts from constant data `(c₀, c₁)` with `|c₀| < 1`
and attains `|u(tbar, x)| > 1` for all `x ∈ [0, L]` at some `tbar > 0`, then necessarily
`IsC1BeamReg L u`, `IsEnergyPreserving L κ₁ κ₂ v₀ v₁ u uH2 u_t`, and `u(t, ·)` is spatially
constant for all `t ≥ 0`. -/
theorem IsDissipativeSolution.c1_and_energyPreserving_and_const_of_const_init_of_detached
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
    (hdet : ∀ x ∈ Icc (0 : ℝ) L, 1 < |u tbar x|) :
    IsC1BeamReg L u ∧
    IsEnergyPreserving L κ₁ κ₂ v₀ v₁ u uH2 u_t ∧
    (∀ t ∈ Ici (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) L, u t x = modeCoeff L u 0 t / Real.sqrt L) := by
  obtain ⟨tStar, htStar, σ, hσ, htStar_lt, _, hα_σ, hmodes_star, hE₀, hv_sign⟩ :=
    h.preCrossing_of_const_init_of_detached hκ₁ hc₀ hv₀ hv₁ htbar hdet
  obtain ⟨δ, hδ, hdet_loc⟩ := h.local_detached_of_const_init_of_detached hκ₁ hc₀ hv₀ hv₁
    htStar.1 σ hσ hα_σ hmodes_star hE₀ hv_sign
  have hdet_all := h.global_detached_after_crossing htStar.1 hδ hdet_loc hσ hα_σ hmodes_star
    hv_sign
  have hmodes_all : ∀ t ∈ Ici (0 : ℝ), ∀ n : ℕ, 0 < n →
      modeCoeff L u n t = 0 ∧ modeVelocity L κ₁ hL v₁ u h_u n t = 0 := by
    intro t ht n hn
    by_cases hle : t ≤ tStar
    · have hsubIcc : Icc (0 : ℝ) tStar ⊆ Ici 0 := Icc_subset_Ici_self
      have hv₀_n : modeVelocity L κ₁ hL v₁ u h_u n 0 = 0 := by
        rw [modeVelocity_zero, Lp.ext (hv₁.trans (coeFn_constLp L c₁).symm),
          intervalCosineBasis_repr_constLp hL]
        simp [hn.ne']
      have hα₀_n : modeCoeff L u n 0 = 0 := by
        rw [h.modeCoeff_zero_eq n, Lp.ext (hv₀.trans (coeFn_constLp L c₀).symm),
          intervalCosineBasis_repr_constLp hL]
        simp [hn.ne']
      exact ode_harmonic_zero_eq_of_integral htStar.1.le (w := attachedFreq L κ₁ κ₂ n)
        ((continuousOn_modeCoeff hL h.continuousOn n).mono hsubIcc)
        ((h.continuousOn_modeVelocity n).mono hsubIcc)
        (fun s r hs hr _ ↦ h.modeCoeff_sub_eq_integral n hs hr)
        (fun s r hs hr hr_le ↦ h.modeVelocity_sub_attached le_rfl
          (fun τ hτ x hx ↦ htStar_lt τ ⟨hτ.1.le, hτ.2⟩ x (Ioo_subset_Icc_self hx))
          n hs hr hr_le)
        hα₀_n hv₀_n t ⟨ht, hle⟩
    · have hgt : tStar < t := not_le.mp hle
      have hsubIcc : Icc tStar t ⊆ Ici 0 := fun _ hr ↦ htStar.1.le.trans hr.1
      exact ode_harmonic_zero_eq_of_integral hgt.le (w := detachedFreq L κ₁ n)
        ((continuousOn_modeCoeff hL h.continuousOn n).mono hsubIcc)
        ((h.continuousOn_modeVelocity n).mono hsubIcc)
        (fun s r hs hr _ ↦ h.modeCoeff_sub_eq_integral n (htStar.1.le.trans hs) hr)
        (fun s r hs hr hr_le ↦ h.modeVelocity_sub_detached htStar.1.le
          (fun τ hτ x hx ↦ hdet_all τ hτ.1 x (Ioo_subset_Icc_self hx)) n hs hr hr_le)
        (hmodes_star n hn).1 (hmodes_star n hn).2 t ⟨hgt.le, le_rfl⟩
  have hconst_all : ∀ t ∈ Ici (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) L,
      u t x = modeCoeff L u 0 t / Real.sqrt L := fun t ht ↦
    h.eq_const_of_pos_modeCoeff_eq_zero ht fun n hn ↦ (hmodes_all t ht n hn).1
  have hC1 : IsC1BeamReg L u := by
    rw [isC1BeamReg_iff]
    have hα_cd : ContDiffOn ℝ 1 (modeCoeff L u 0) (Ici 0) := by
      rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
      refine ⟨fun t ht ↦ (h.hasDerivWithinAt_modeCoeff 0 ht).differentiableWithinAt, ?_⟩
      refine (h.continuousOn_modeVelocity 0).congr fun t ht ↦ ?_
      exact (h.hasDerivWithinAt_modeCoeff 0 ht).derivWithin (uniqueDiffOn_Ici 0 t ht)
    have hprod_cd : ContDiffOn ℝ 1
        (fun p : ℝ × ℝ ↦ modeCoeff L u 0 p.1 / Real.sqrt L) (Ici 0 ×ˢ Icc 0 L) :=
      ((hα_cd.div_const (Real.sqrt L)).comp contDiffOn_fst fun _ hp ↦ hp.1)
    exact hprod_cd.congr fun p hp ↦ hconst_all p.1 hp.1 p.2 hp.2
  have hcons := h.energyPreserving_of_spatially_const hc₀ hv₀ hv₁ htStar.1 htStar_lt hdet_all hE₀
    hmodes_all hconst_all
  exact ⟨hC1, hcons, hconst_all⟩

end DetachedRegularityBootstrap

end Papers.arxiv_2011_05246

end
