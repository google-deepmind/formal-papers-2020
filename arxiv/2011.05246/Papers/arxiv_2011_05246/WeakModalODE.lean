/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2011_05246.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Modal Projections, Weak Second-Order ODEs, and Harmonic Uniqueness

This module connects weak dissipative solutions of the fourth-order Bernoulli--Navier beam
equation (`Papers.arxiv_2011_05246.IsDissipativeSolution`) to ordinary differential equations on
each Fourier
cosine mode `eₙ`:

1. `Papers.arxiv_2011_05246.modeCoeff` and `Papers.arxiv_2011_05246.modeVelCoeff` extract the
spatial Fourier cosine
   coordinates `αₙ(t) = ∫₀ᴸ u(t, x) eₙ(x) dx` and `⟪u_t(t), eₙ⟫`.
2. Smooth spatial cutoffs (`ContDiffBump`) lift any `χ ∈ C_c^\infty(ℝ)` to an admissible Neumann
   test function `φ(t, x) = χ(t) η(x) eₙ(x)` in `(1.6)`, yielding the weak modal equation
   `Papers.arxiv_2011_05246.IsDissipativeSolution.integral_modeCoeff_mul_iteratedDeriv_two`.
3. `Papers.arxiv_2011_05246.modeVelocity` gives the explicit continuous
`W^{1,∞}_{\mathrm{loc}}([0, ∞))`
   velocity representative of `modeCoeff L u n`, proving `αₙ ∈ C¹([0, ∞))`, initial traces
   `αₙ(0) = ⟪v₀, eₙ⟫`, `αₙ'(0) = ⟪v₁, eₙ⟫`, weak integral equations on `[0, ∞)`, and the
   exact `√L κ₂²`-Lipschitz bound on the mean velocity `n = 0`.
4. Linear second-order harmonic oscillator uniqueness (`ode_harmonic_eq_of_integral`,
   `ode_harmonic_polar_of_integral`, `ode_linear_eq_of_integral`) solves the attached and detached
   modal ODEs on arbitrary subintervals `[t₁, t₂]`.

## Main declarations

* `Papers.arxiv_2011_05246.modeCoeff`, `Papers.arxiv_2011_05246.modeVelCoeff`,
  `Papers.arxiv_2011_05246.modeVelocity`.
* `Papers.arxiv_2011_05246.IsDissipativeSolution.integral_modeCoeff_mul_iteratedDeriv_two`.
* `Papers.arxiv_2011_05246.IsDissipativeSolution.hasDerivWithinAt_modeCoeff`,
  `Papers.arxiv_2011_05246.IsDissipativeSolution.modeVelocity_sub`,
  `Papers.arxiv_2011_05246.IsDissipativeSolution.abs_modeVelocity_zero_sub_le`.
* `Papers.arxiv_2011_05246.ode_harmonic_eq_of_integral`,
  `Papers.arxiv_2011_05246.ode_harmonic_polar_of_integral`,
  `Papers.arxiv_2011_05246.ode_linear_eq_of_integral`.

## Source correspondence

In `Scale_coupling-fin.tex`:
* `\label{eq:dec}`, `\label{eq:weak}`: modal coordinate projections
  (`Papers.arxiv_2011_05246.modeCoeff`,
  `Papers.arxiv_2011_05246.modeVelCoeff`, `Papers.arxiv_2011_05246.modeVelocity`) and weak
  second-order modal ODEs
  under `\label{def:sol}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2011_05246

open MeasureTheory Set Filter intervalIntegral
open scoped Real Interval RealInnerProductSpace ContDiff Topology Distributions

section ModeProjections

/-- `n`-th Fourier cosine coordinate `αₙ(t) = ∫₀ᴸ u(t, x) eₙ(x) dx` of `u`. -/
def modeCoeff (L : ℝ) (u : ℝ → ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, u t x * FourierSeries.intervalCosineMode 0 L n x

/-- Definitional formula for `Papers.arxiv_2011_05246.modeCoeff`. -/
theorem modeCoeff_def (L : ℝ) (u : ℝ → ℝ → ℝ) (n : ℕ) (t : ℝ) :
    modeCoeff L u n t = ∫ x in (0 : ℝ)..L, u t x * FourierSeries.intervalCosineMode 0 L n x := (rfl)

/-- Fourier cosine coordinate of a spatially constant function `x ↦ c`. -/
theorem modeCoeff_const {L : ℝ} (hL : 0 < L) (c : ℝ) (n : ℕ) (t : ℝ) :
    modeCoeff L (fun _ _ ↦ c) n t = if n = 0 then c * Real.sqrt L else 0 := by
  rw [modeCoeff_def]
  have hae : ∫ x in (0 : ℝ)..L, c * FourierSeries.intervalCosineMode 0 L n x =
      ∫ x in (0 : ℝ)..L, (constLp L c : ℝ → ℝ) x * FourierSeries.intervalCosineMode 0 L n x := by
    rw [intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_constLp L c] with x hx
    rw [hx]
  rw [hae, ← FourierSeries.intervalCosineBasis_repr_apply hL, intervalCosineBasis_repr_constLp hL]

/-- `modeCoeff L u n` agrees with the `L²(0, L)` Fourier cosine coordinate whenever
`w =ᵐ u t` on `(0, L)`. -/
theorem modeCoeff_eq_repr_of_ae {L : ℝ} (hL : 0 < L) {u : ℝ → ℝ → ℝ}
    {w : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))} {t : ℝ}
    (hae : (w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)] u t) (n : ℕ) :
    modeCoeff L u n t = (FourierSeries.intervalCosineBasis hL).repr w n := by
  rw [modeCoeff_def, FourierSeries.intervalCosineBasis_repr_apply]
  rw [intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [hae] with x hx
  rw [hx]

/-- `n`-th Fourier cosine coordinate of the velocity `u_t(t) ∈ L²(0, L)`. -/
def modeVelCoeff (L : ℝ) (hL : 0 < L)
    (u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))) (n : ℕ) (t : ℝ) : ℝ :=
  (FourierSeries.intervalCosineBasis hL).repr (u_t t) n

/-- Definitional formula for `Papers.arxiv_2011_05246.modeVelCoeff`. -/
theorem modeVelCoeff_def (L : ℝ) (hL : 0 < L)
    (u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))) (n : ℕ) (t : ℝ) :
    modeVelCoeff L hL u_t n t = (FourierSeries.intervalCosineBasis hL).repr (u_t t) n := (rfl)

/-- Continuity of `t ↦ modeCoeff L u n t` on `[0, ∞)` when `u` is jointly continuous on
`[0, ∞) × [0, L]`. -/
theorem continuousOn_modeCoeff {L : ℝ} (hL : 0 < L) {u : ℝ → ℝ → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ Icc 0 L)) (n : ℕ) :
    ContinuousOn (modeCoeff L u n) (Ici 0) := by
  intro t₀ ht₀
  have hcomp : IsCompact (Icc 0 (t₀ + 1) ×ˢ Icc 0 L) := isCompact_Icc.prod isCompact_Icc
  have hne : (Icc 0 (t₀ + 1) ×ˢ Icc 0 L).Nonempty :=
    ⟨(0, 0), ⟨le_rfl, by linarith [show 0 ≤ t₀ from ht₀]⟩, ⟨le_rfl, hL.le⟩⟩
  have hcont_prod : ContinuousOn
      (fun p : ℝ × ℝ ↦ u p.1 p.2 * FourierSeries.intervalCosineMode 0 L n p.2)
      (Icc 0 (t₀ + 1) ×ˢ Icc 0 L) :=
    (hu.mono (Set.prod_mono Icc_subset_Ici_self Subset.rfl)).mul
      ((FourierSeries.continuous_intervalCosineMode 0 L n).comp continuous_snd).continuousOn
  obtain ⟨pM, _, hpM⟩ := hcomp.exists_isMaxOn hne hcont_prod.norm
  let M : ℝ := ‖u pM.1 pM.2 * FourierSeries.intervalCosineMode 0 L n pM.2‖
  have hmem_nhds : Icc 0 (t₀ + 1) ∈ 𝓝[Ici 0] t₀ := by
    rw [mem_nhdsWithin]
    refine ⟨Iio (t₀ + 1), isOpen_Iio, by simp, fun t ⟨ht1, ht0⟩ ↦ ⟨ht0, ht1.le⟩⟩
  have hIoc : ContinuousWithinAt
      (fun t ↦ ∫ x in Ioc (0 : ℝ) L, u t x * FourierSeries.intervalCosineMode 0 L n x)
      (Ici 0) t₀ := by
    refine MeasureTheory.continuousWithinAt_of_dominated (X := ℝ) (α := ℝ)
      (F := fun t x ↦ u t x * FourierSeries.intervalCosineMode 0 L n x)
      (bound := fun _ ↦ M) ?_ ?_ ?_ ?_
    · filter_upwards [hmem_nhds] with t ht
      have hct : ContinuousOn
          (fun x ↦ u t x * FourierSeries.intervalCosineMode 0 L n x) (Icc 0 L) :=
        (hu.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨ht.1, hx⟩).mul
          (FourierSeries.continuous_intervalCosineMode 0 L n).continuousOn
      exact (hct.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
    · filter_upwards [hmem_nhds] with (t : ℝ) ht
      filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := (0 : ℝ)) (b := L))]
        with (x : ℝ) hx
      exact hpM (⟨ht, Ioc_subset_Icc_self hx⟩ : (t, x) ∈ Icc 0 (t₀ + 1) ×ˢ Icc 0 L)
    · exact integrableOn_const (by simp : volume (Ioc (0 : ℝ) L) ≠ ⊤)
    · filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := (0 : ℝ)) (b := L))]
        with (x : ℝ) hx
      have hslice : ContinuousOn
          (fun t ↦ u t x * FourierSeries.intervalCosineMode 0 L n x) (Ici 0) :=
        (hu.comp ((continuousOn_id.prodMk continuousOn_const :
          ContinuousOn (fun t : ℝ ↦ (t, x)) (Ici 0)))
          fun t ht ↦ ⟨ht, Ioc_subset_Icc_self hx⟩).mul continuousOn_const
      exact hslice.continuousWithinAt ht₀
  have hfun_eq : modeCoeff L u n =
      fun t ↦ ∫ x in Ioc (0 : ℝ) L, u t x * FourierSeries.intervalCosineMode 0 L n x := by
    ext t
    rw [modeCoeff_def, intervalIntegral.integral_of_le hL.le]
  rw [hfun_eq]
  exact hIoc

/-- Explicit continuous `W^{1,∞}_{\mathrm{loc}}([0, ∞))` modal velocity representative
`vₙ(t) = ⟪v₁, eₙ⟫ - ∫₀ᵗ (κ₁² λₙ⁴ αₙ(s) + ∫₀ᴸ h_u(s, x) eₙ(x) dx) ds`. -/
def modeVelocity (L κ₁ : ℝ) (hL : 0 < L)
    (v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L)))
    (u h_u : ℝ → ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (FourierSeries.intervalCosineBasis hL).repr v₁ n -
    ∫ s in (0 : ℝ)..t,
      (κ₁ ^ 2 * FourierSeries.intervalCosineWaveNumber 0 L n ^ 4 * modeCoeff L u n s +
        ∫ x in (0 : ℝ)..L, h_u s x * FourierSeries.intervalCosineMode 0 L n x)

/-- Definitional formula for `Papers.arxiv_2011_05246.modeVelocity`. -/
theorem modeVelocity_def (L κ₁ : ℝ) (hL : 0 < L)
    (v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L)))
    (u h_u : ℝ → ℝ → ℝ) (n : ℕ) (t : ℝ) :
    modeVelocity L κ₁ hL v₁ u h_u n t =
      (FourierSeries.intervalCosineBasis hL).repr v₁ n -
        ∫ s in (0 : ℝ)..t,
          (κ₁ ^ 2 * FourierSeries.intervalCosineWaveNumber 0 L n ^ 4 * modeCoeff L u n s +
            ∫ x in (0 : ℝ)..L, h_u s x * FourierSeries.intervalCosineMode 0 L n x) := (rfl)

@[simp, grind =]
theorem modeVelocity_zero (L κ₁ : ℝ) (hL : 0 < L)
    (v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L)))
    (u h_u : ℝ → ℝ → ℝ) (n : ℕ) :
    modeVelocity L κ₁ hL v₁ u h_u n 0 = (FourierSeries.intervalCosineBasis hL).repr v₁ n := by
  simp [modeVelocity_def]

end ModeProjections

section WeakModalEquation

/-- Smooth compactly supported cutoff on `ℝ` equal to `1` on `[-1, L + 1]`. -/
private lemma exists_cutoff_eq_one_Icc {L : ℝ} (hL : 0 < L) :
    ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      EqOn η 1 (Icc (-1 : ℝ) (L + 1)) := by
  let b : ContDiffBump (0 : ℝ) := ⟨L + 2, L + 3, by linarith, by linarith⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, fun x hx ↦ ?_⟩
  apply b.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Smooth compactly supported cutoff on `ℝ` supported inside `(a, b)` with prescribed value
and derivative at `0 ∈ (a, b)`. -/
private lemma exists_testFun_at_zero {a b c₀ c₁ : ℝ} (ha : a < 0) (hb : 0 < b) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ Ioo a b ∧ χ 0 = c₀ ∧ deriv χ 0 = c₁ := by
  let r : ℝ := min (-a) b / 2
  have hr : 0 < r := half_pos (lt_min (neg_pos.mpr ha) hb)
  let bump : ContDiffBump (0 : ℝ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let χ : ℝ → ℝ := fun t ↦ (c₀ + c₁ * t) * bump t
  have hbump_one : (bump : ℝ → ℝ) =ᶠ[𝓝 0] 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hr)] with t ht
    exact bump.one_of_mem_closedBall (Metric.ball_subset_closedBall ht)
  have hχ_eq : χ =ᶠ[𝓝 0] fun t ↦ c₀ + c₁ * t := by
    filter_upwards [hbump_one] with t ht
    simp [χ, ht]
  have hts : tsupport χ ⊆ Ioo a b := by
    have hsub1 : tsupport χ ⊆ tsupport (bump : ℝ → ℝ) :=
      closure_mono fun t ht hb0 ↦ ht (by simp [χ, hb0])
    have hsub2 : tsupport (bump : ℝ → ℝ) ⊆ Metric.closedBall 0 r := by
      rw [tsupport, bump.support_eq]
      exact closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
    intro t ht
    have hball := hsub2 (hsub1 ht)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hball
    have hr1 : r < -a := (half_lt_self (lt_min (neg_pos.mpr ha) hb)).trans_le (min_le_left _ _)
    have hr2 : r < b := (half_lt_self (lt_min (neg_pos.mpr ha) hb)).trans_le (min_le_right _ _)
    exact ⟨by linarith [hball.1], by linarith [hball.2]⟩
  refine ⟨χ, (contDiff_const.add (contDiff_const.mul contDiff_id)).mul bump.contDiff,
    bump.hasCompactSupport.mul_left, hts, ?_, ?_⟩
  · have hb0 : bump 0 = 1 :=
      bump.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr).le)
    simp [χ, hb0]
  · rw [hχ_eq.deriv_eq]
    have hd := ((hasDerivAt_id (0 : ℝ)).const_mul c₁).const_add c₀
    simp only [id_eq, mul_one] at hd
    exact hd.deriv

/-- Smooth product `φ (t, x) = χ t * (η x * eₙ x)` satisfies all regularity, compact-support,
and homogeneous Neumann boundary conditions required by the weak beam formulation. -/
private lemma prod_testFun_admissible {L : ℝ} (hL : 0 < L) {χ η : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hη1 : EqOn η 1 (Icc (-1 : ℝ) (L + 1))) (n : ℕ) :
    let φ : ℝ × ℝ → ℝ := fun p ↦ χ p.1 * (η p.2 * FourierSeries.intervalCosineMode 0 L n p.2)
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ t : ℝ, deriv (fun x ↦ φ (t, x)) 0 = 0 ∧ deriv (fun x ↦ φ (t, x)) L = 0) := by
  let ψ : ℝ → ℝ := fun x ↦ η x * FourierSeries.intervalCosineMode 0 L n x
  let φ : ℝ × ℝ → ℝ := fun p ↦ χ p.1 * ψ p.2
  have hψ : ContDiff ℝ ∞ ψ := hη.mul (FourierSeries.contDiff_intervalCosineMode 0 L n)
  have hψc : HasCompactSupport ψ := hηc.mul_right
  have hφ : ContDiff ℝ ∞ φ := (hχ.comp contDiff_fst).mul (hψ.comp contDiff_snd)
  have hφc : HasCompactSupport φ := by
    have hK : IsCompact (tsupport χ ×ˢ tsupport ψ) := hχc.isCompact.prod hψc.isCompact
    refine hK.of_isClosed_subset (isClosed_tsupport φ) ?_
    refine closure_minimal ?_ (hχc.isClosed.prod hψc.isClosed)
    intro p hp
    have hne : χ p.1 * ψ p.2 ≠ 0 := hp
    exact ⟨subset_tsupport χ (left_ne_zero_of_mul hne),
      subset_tsupport ψ (right_ne_zero_of_mul hne)⟩
  have hψ_nhds : ∀ x ∈ Icc (0 : ℝ) L, ψ =ᶠ[𝓝 x] FourierSeries.intervalCosineMode 0 L n := by
    intro x hx
    have hIoo : Ioo (-1 : ℝ) (L + 1) ∈ 𝓝 x := Ioo_mem_nhds (by linarith [hx.1]) (by linarith [hx.2])
    filter_upwards [hIoo] with y hy
    simp [ψ, hη1 (Ioo_subset_Icc_self hy)]
  have hbc : ∀ t : ℝ, deriv (fun x ↦ φ (t, x)) 0 = 0 ∧ deriv (fun x ↦ φ (t, x)) L = 0 := by
    intro t
    have h0 : (fun x ↦ φ (t, x)) =ᶠ[𝓝 (0 : ℝ)]
        fun x ↦ χ t * FourierSeries.intervalCosineMode 0 L n x := by
      filter_upwards [hψ_nhds 0 ⟨le_rfl, hL.le⟩] with x hx
      simp [φ, ψ, hx]
    have hL' : (fun x ↦ φ (t, x)) =ᶠ[𝓝 L]
        fun x ↦ χ t * FourierSeries.intervalCosineMode 0 L n x := by
      filter_upwards [hψ_nhds L ⟨hL.le, le_rfl⟩] with x hx
      simp [φ, ψ, hx]
    constructor
    · rw [h0.deriv_eq, deriv_const_mul _
          ((FourierSeries.contDiff_intervalCosineMode 0 L n (k := 1)).differentiable one_ne_zero 0),
        FourierSeries.deriv_intervalCosineMode_left, mul_zero]
    · rw [hL'.deriv_eq, deriv_const_mul _
          ((FourierSeries.contDiff_intervalCosineMode 0 L n (k := 1)).differentiable one_ne_zero L),
        FourierSeries.deriv_intervalCosineMode_right hL.ne, mul_zero]
  exact ⟨hφ, hφc, hbc⟩

/-- Integrability of `h_u` on `(0, T) × (0, L)` for every `T : ℝ`. -/
private lemma IsDissipativeSolution.integrableOn_hu_prod {L κ₁ κ₂ : ℝ} {hL : 0 < L}
    {v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {u : ℝ → ℝ → ℝ}
    {uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {h_u : ℝ → ℝ → ℝ}
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u) (T : ℝ) :
    Integrable (Function.uncurry h_u)
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 L))) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) := ⟨by simp⟩
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) L)) := ⟨by simp⟩
  have hsub : Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) L ⊆ Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) L :=
    Set.prod_mono (fun _ hx ↦ hx.1) Subset.rfl
  refine Integrable.of_bound ?_ (κ₂ ^ 2) ?_
  · rw [Measure.prod_restrict]
    exact h.aestronglyMeasurable_hu.mono_measure (Measure.restrict_mono hsub le_rfl)
  · rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h.inFilippov] with p hp
    rw [Real.norm_eq_abs]
    exact abs_le_sq_of_inFilippovSubdiffPhiPrime hp

/-- Integrability of `t ↦ ∫ x in 0..L, h_u t x * eₙ x` on `Ioo 0 T` for any `T : ℝ`. -/
theorem IsDissipativeSolution.integrableOn_hu_mode {L κ₁ κ₂ : ℝ} {hL : 0 < L}
    {v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {u : ℝ → ℝ → ℝ}
    {uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {h_u : ℝ → ℝ → ℝ}
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u) (n : ℕ) (T : ℝ) :
    IntegrableOn (fun t ↦ ∫ x in (0 : ℝ)..L, h_u t x * FourierSeries.intervalCosineMode 0 L n x)
      (Ioo 0 T) volume := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) := ⟨by simp⟩
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) L)) := ⟨by simp⟩
  have hsub : Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) L ⊆ Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) L :=
    Set.prod_mono (fun _ hx ↦ hx.1) Subset.rfl
  have hint_prod : Integrable
      (fun p : ℝ × ℝ ↦ h_u p.1 p.2 * FourierSeries.intervalCosineMode 0 L n p.2)
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 L))) := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ FourierSeries.intervalCosineMode 0 L n p.2) :=
      (FourierSeries.continuous_intervalCosineMode 0 L n).comp continuous_snd
    refine Integrable.of_bound
      ((h.integrableOn_hu_prod T).aestronglyMeasurable.mul hcont.aestronglyMeasurable)
      (κ₂ ^ 2 * Real.sqrt (2 / L)) ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h.inFilippov] with p hp
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (abs_le_sq_of_inFilippovSubdiffPhiPrime hp)
      (by simpa [sub_zero] using FourierSeries.abs_intervalCosineMode_le hL n p.2)
      (abs_nonneg _) (sq_nonneg κ₂)
  have hint_left := hint_prod.integral_prod_left
  refine hint_left.congr (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]

/-- Pointwise a.e. bound `|∫₀ᴸ h_u(t, x) e₀(x) dx| ≤ √L κ₂²` on `Ioi 0`. -/
theorem IsDissipativeSolution.ae_abs_integral_hu_mode_zero_le {L κ₁ κ₂ : ℝ} {hL : 0 < L}
    {v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {u : ℝ → ℝ → ℝ}
    {uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {h_u : ℝ → ℝ → ℝ}
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u) :
    ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      |∫ x in (0 : ℝ)..L, h_u t x * FourierSeries.intervalCosineMode 0 L 0 x| ≤
        Real.sqrt L * κ₂ ^ 2 := by
  have hIoo_ae : ∀ N : ℕ, ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) (N + 1))),
      |∫ x in (0 : ℝ)..L, h_u t x * FourierSeries.intervalCosineMode 0 L 0 x| ≤
        Real.sqrt L * κ₂ ^ 2 := by
    intro N
    have hprod := h.integrableOn_hu_prod (N + 1 : ℝ)
    have hsub : Ioo (0 : ℝ) (N + 1) ×ˢ Ioo (0 : ℝ) L ⊆ Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) L :=
      Set.prod_mono (fun _ hx ↦ hx.1) Subset.rfl
    have hae_fil : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) (N + 1))),
        ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) L)),
          InFilippovSubdiffPhiPrime κ₂ (u t x) (h_u t x) := by
      have hf := ae_restrict_of_ae_restrict_of_subset hsub h.inFilippov
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hf
      exact Measure.ae_ae_of_ae_prod hf
    filter_upwards [hprod.prod_right_ae, hae_fil] with t ht_int ht_fil
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) L)) := ⟨by simp⟩
    have hint : Integrable (fun x ↦ h_u t x * FourierSeries.intervalCosineMode 0 L 0 x)
        (volume.restrict (Ioo 0 L)) := by
      refine Integrable.of_bound
        (ht_int.aestronglyMeasurable.mul
          (FourierSeries.continuous_intervalCosineMode 0 L 0).aestronglyMeasurable)
        (κ₂ ^ 2 * (1 / Real.sqrt L)) ?_
      filter_upwards [ht_fil] with x hx
      rw [FourierSeries.intervalCosineMode_zero, sub_zero, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg L))]
      exact mul_le_mul_of_nonneg_right (abs_le_sq_of_inFilippovSubdiffPhiPrime hx)
        (div_nonneg zero_le_one (Real.sqrt_nonneg L))
    rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
    calc
      |∫ x in Ioo (0 : ℝ) L, h_u t x * FourierSeries.intervalCosineMode 0 L 0 x|
          = ‖∫ x in Ioo (0 : ℝ) L, h_u t x * FourierSeries.intervalCosineMode 0 L 0 x‖ :=
        (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in Ioo (0 : ℝ) L, ‖h_u t x * FourierSeries.intervalCosineMode 0 L 0 x‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Ioo (0 : ℝ) L, κ₂ ^ 2 * (1 / Real.sqrt L) := by
        refine integral_mono_ae hint.norm (integrableOn_const (by simp)) ?_
        filter_upwards [ht_fil] with x hx
        rw [FourierSeries.intervalCosineMode_zero, sub_zero, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg L))]
        exact mul_le_mul_of_nonneg_right (abs_le_sq_of_inFilippovSubdiffPhiPrime hx)
          (div_nonneg zero_le_one (Real.sqrt_nonneg L))
      _ = Real.sqrt L * κ₂ ^ 2 := by
        rw [MeasureTheory.integral_const, measureReal_def, Measure.restrict_apply_univ,
          Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hL.le, smul_eq_mul]
        have hsq : L = Real.sqrt L * Real.sqrt L := (Real.mul_self_sqrt hL.le).symm
        have hne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
        calc
          L * (κ₂ ^ 2 * (1 / Real.sqrt L))
              = (Real.sqrt L * Real.sqrt L) * (κ₂ ^ 2 * (1 / Real.sqrt L)) := by rw [← hsq]
          _ = Real.sqrt L * κ₂ ^ 2 := by field_simp [hne]
  have hU : (⋃ N : ℕ, Ioo (0 : ℝ) (N + 1)) = Ioi (0 : ℝ) := by
    ext t
    simp only [mem_iUnion, mem_Ioo, mem_Ioi]
    exact ⟨fun ⟨N, h0, _⟩ ↦ h0, fun h0 ↦
      ⟨Nat.floor t, h0, by linarith [Nat.lt_floor_add_one t]⟩⟩
  rw [← hU]
  exact (ae_restrict_iUnion_iff (fun N : ℕ ↦ Ioo (0 : ℝ) (N + 1)) _).mpr hIoo_ae

/-- Almost-everywhere spatial slice integrability and Filippov subdifferential inclusion on
`(0, ∞)`. -/
private lemma IsDissipativeSolution.ae_integrable_and_inFilippov_slice
    {L κ₁ κ₂ : ℝ} {hL : 0 < L}
    {v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {u : ℝ → ℝ → ℝ}
    {uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {h_u : ℝ → ℝ → ℝ}
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u) :
    ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      Integrable (h_u t) (volume.restrict (Ioo 0 L)) ∧
        ∀ᵐ x ∂(volume.restrict (Ioo 0 L)), InFilippovSubdiffPhiPrime κ₂ (u t x) (h_u t x) := by
  have hN : ∀ N : ℕ, ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) (N + 1))),
      Integrable (h_u t) (volume.restrict (Ioo 0 L)) ∧
        ∀ᵐ x ∂(volume.restrict (Ioo 0 L)), InFilippovSubdiffPhiPrime κ₂ (u t x) (h_u t x) := by
    intro N
    have hprod := h.integrableOn_hu_prod (N + 1 : ℝ)
    have hsub : Ioo (0 : ℝ) (N + 1) ×ˢ Ioo (0 : ℝ) L ⊆ Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) L :=
      Set.prod_mono (fun _ hx ↦ hx.1) Subset.rfl
    have hf := ae_restrict_of_ae_restrict_of_subset hsub h.inFilippov
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hf
    exact hprod.prod_right_ae.and (Measure.ae_ae_of_ae_prod hf)
  have hU : (⋃ N : ℕ, Ioo (0 : ℝ) (N + 1)) = Ioi (0 : ℝ) := by
    ext t
    simp only [mem_iUnion, mem_Ioo, mem_Ioi]
    exact ⟨fun ⟨N, h0, _⟩ ↦ h0, fun h0 ↦
      ⟨Nat.floor t, h0, by linarith [Nat.lt_floor_add_one t]⟩⟩
  rw [← hU]
  exact (ae_restrict_iUnion_iff (fun N : ℕ ↦ Ioo (0 : ℝ) (N + 1)) _).mpr hN

/-- Spatial slice evaluation of the weak beam integrand against `φ(t, x) = χ(t) η(x) eₙ(x)`. -/
private lemma IsDissipativeSolution.spatial_integral_prod_testFun_ae
    {L κ₁ κ₂ : ℝ} {hL : 0 < L}
    {v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {u : ℝ → ℝ → ℝ}
    {uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {h_u : ℝ → ℝ → ℝ}
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u)
    (n : ℕ) {χ : ℝ → ℝ} {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (h_eq_t : ∀ t : ℝ, ∀ x ∈ Icc (0 : ℝ) L, φ (t, x) =
        χ t * FourierSeries.intervalCosineMode 0 L n x)
    (h_dt_eq : ∀ t : ℝ, ∀ x ∈ Icc (0 : ℝ) L,
      iteratedDeriv 2 (fun s ↦ φ (s, x)) t =
        iteratedDeriv 2 χ t * FourierSeries.intervalCosineMode 0 L n x)
    (h_dx2_eq : ∀ t : ℝ, ∀ x ∈ Icc (0 : ℝ) L,
      iteratedDeriv 2 (fun y ↦ φ (t, y)) x =
        χ t * (-(FourierSeries.intervalCosineWaveNumber 0 L n ^ 2) *
          FourierSeries.intervalCosineMode 0 L n x)) :
    (fun t ↦ ∫ x in (0 : ℝ)..L,
      (u t x * iteratedDeriv 2 (fun s ↦ φ (s, x)) t +
        κ₁ ^ 2 * TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (uH2 t)) x *
          iteratedDeriv 2 (fun y ↦ φ (t, y)) x +
        h_u t x * φ (t, x))) =ᵐ[volume.restrict (Ioi 0)]
      fun t ↦ modeCoeff L u n t * iteratedDeriv 2 χ t +
        (κ₁ ^ 2 * FourierSeries.intervalCosineWaveNumber 0 L n ^ 4 * modeCoeff L u n t +
          ∫ x in (0 : ℝ)..L, h_u t x * FourierSeries.intervalCosineMode 0 L n x) * χ t := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi, h.ae_value_eq, h.ae_neumann,
    h.ae_integrable_and_inFilippov_slice] with t ht ht_val ht_bc ⟨ht_int, ht_fil⟩
  have hi1 : IntervalIntegrable
      (fun x ↦ u t x * iteratedDeriv 2 (fun s ↦ φ (s, x)) t) volume 0 L :=
    ContinuousOn.intervalIntegrable_of_Icc hL.le
      ((h.continuousOn_space ht.le).mul (ContinuousOn.congr
        ((FourierSeries.continuous_intervalCosineMode 0 L n).continuousOn.const_mul (iteratedDeriv
            2 χ t))
        (fun x hx ↦ by rw [h_dt_eq t x hx, mul_comm])))
  have hi2 : IntervalIntegrable
      (fun x ↦ κ₁ ^ 2 * TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (uH2 t)) x *
        iteratedDeriv 2 (fun y ↦ φ (t, y)) x) volume 0 L := by
    have : IsFiniteMeasure
        (volume.restrict (({ carrier := Ioo (0 : ℝ) L, is_open' := isOpen_Ioo } :
          TopologicalSpace.Opens ℝ) : Set ℝ)) := ⟨by simp⟩
    have hL2 : IntervalIntegrable
        (fun x ↦ (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (uH2 t)) : ℝ → ℝ) x)
        volume 0 L :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).mpr
        ((Lp.memLp (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (uH2 t)))).integrable
          one_le_two)
    have hc : ContinuousOn (fun x ↦ κ₁ ^ 2 * iteratedDeriv 2 (fun y ↦ φ (t, y)) x)
        (uIcc 0 L) := by
      rw [uIcc_of_le hL.le]
      exact ContinuousOn.const_mul (ContinuousOn.congr
        (((FourierSeries.continuous_intervalCosineMode 0 L n).continuousOn.const_mul _).const_mul _)
        (fun x hx ↦ by rw [h_dx2_eq t x hx])) _
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).mpr
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).mp
        (hL2.mul_continuousOn hc)).congr_fun (fun x _ ↦ by ring) measurableSet_Ioo)
  have hi3 : IntervalIntegrable (fun x ↦ h_u t x * φ (t, x)) volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le]
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) L)) := ⟨by simp⟩
    refine Integrable.of_bound
      (ht_int.aestronglyMeasurable.mul
        (hφ.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (κ₂ ^ 2 * (|χ t| * Real.sqrt (2 / L))) ?_
    filter_upwards [ht_fil, ae_restrict_mem (measurableSet_Ioo (a := (0 : ℝ)) (b := L))]
      with x hx hxI
    rw [h_eq_t t x (Ioo_subset_Icc_self hxI), Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul (abs_le_sq_of_inFilippovSubdiffPhiPrime hx)
      (mul_le_mul_of_nonneg_left
        (by simpa [sub_zero] using FourierSeries.abs_intervalCosineMode_le hL n x) (abs_nonneg _))
      (by positivity) (sq_nonneg κ₂)
  rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2]
  have hterm1 : ∫ x in (0 : ℝ)..L, u t x * iteratedDeriv 2 (fun s ↦ φ (s, x)) t =
      modeCoeff L u n t * iteratedDeriv 2 χ t := by
    have hcongr : ∫ x in (0 : ℝ)..L, u t x * iteratedDeriv 2 (fun s ↦ φ (s, x)) t =
        ∫ x in (0 : ℝ)..L, iteratedDeriv 2 χ t *
          (u t x * FourierSeries.intervalCosineMode 0 L n x) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le hL.le] at hx; rw [h_dt_eq t x hx]; ring
    rw [hcongr, intervalIntegral.integral_const_mul, ← modeCoeff_def, mul_comm]
  have hterm2 : ∫ x in (0 : ℝ)..L,
      κ₁ ^ 2 * TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (uH2 t)) x *
        iteratedDeriv 2 (fun y ↦ φ (t, y)) x =
      κ₁ ^ 2 * FourierSeries.intervalCosineWaveNumber 0 L n ^ 4 * modeCoeff L u n t * χ t := by
    have hcongr : ∫ x in (0 : ℝ)..L,
        κ₁ ^ 2 * TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (uH2 t)) x *
          iteratedDeriv 2 (fun y ↦ φ (t, y)) x =
        (κ₁ ^ 2 * χ t * -(FourierSeries.intervalCosineWaveNumber 0 L n ^ 2)) *
          ∫ x in (0 : ℝ)..L,
            TauCeti.Wkp.iteratedGradient 1 (uH2 t) x 1 *
              FourierSeries.intervalCosineMode 0 L n x := by
      rw [← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.Wkp.gradient_derivW1pL_ae (uH2 t),
        ae_restrict_mem (measurableSet_Ioo (a := (0 : ℝ)) (b := L))] with x hxg hxI
      rw [hxg, h_dx2_eq t x (Ioo_subset_Icc_self hxI)]; ring
    have hibp := FourierSeries.integral_iteratedGradient_mul_intervalCosineMode_of_neumann
      hL (uH2 t) ht_bc.1 ht_bc.2 n
    have hu_eq : ∫ x in (0 : ℝ)..L,
        TauCeti.Wkp.value 2 (uH2 t) x * FourierSeries.intervalCosineMode 0 L n x =
        modeCoeff L u n t := by
      rw [modeCoeff_def, intervalIntegral.integral_of_le hL.le,
        intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [ht_val] with x hx; rw [hx]
    rw [hcongr, hibp, hu_eq]; ring
  have hterm3 : ∫ x in (0 : ℝ)..L, h_u t x * φ (t, x) =
      (∫ x in (0 : ℝ)..L, h_u t x * FourierSeries.intervalCosineMode 0 L n x) * χ t := by
    have hcongr : ∫ x in (0 : ℝ)..L, h_u t x * φ (t, x) =
        ∫ x in (0 : ℝ)..L, χ t * (h_u t x * FourierSeries.intervalCosineMode 0 L n x) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le hL.le] at hx; rw [h_eq_t t x hx]; ring
    rw [hcongr, intervalIntegral.integral_const_mul, mul_comm]
  rw [hterm1, hterm2, hterm3]; ring

/-- Testing the weak beam equation against `φ(t, x) = χ(t) η(x) eₙ(x)` yields the second-order weak
modal identity for `αₙ(t) = modeCoeff L u n t` on `(0, ∞)` with boundary terms at `t = 0`. -/
theorem IsDissipativeSolution.integral_modeCoeff_mul_iteratedDeriv_two
    {L κ₁ κ₂ : ℝ} {hL : 0 < L}
    {v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {u : ℝ → ℝ → ℝ}
    {uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {h_u : ℝ → ℝ → ℝ}
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u)
    (n : ℕ) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    (∫ t in Ioi (0 : ℝ),
      (modeCoeff L u n t * iteratedDeriv 2 χ t +
        (κ₁ ^ 2 * FourierSeries.intervalCosineWaveNumber 0 L n ^ 4 * modeCoeff L u n t +
          ∫ x in (0 : ℝ)..L, h_u t x * FourierSeries.intervalCosineMode 0 L n x) * χ t)) -
      (FourierSeries.intervalCosineBasis hL).repr v₁ n * χ 0 +
      (FourierSeries.intervalCosineBasis hL).repr (TauCeti.Wkp.value 2 v₀) n * deriv χ 0 = 0 := by
  obtain ⟨η, hη, hηc, hη1⟩ := exists_cutoff_eq_one_Icc hL
  let φ : ℝ × ℝ → ℝ := fun p ↦ χ p.1 * (η p.2 * FourierSeries.intervalCosineMode 0 L n p.2)
  obtain ⟨hφ, hφc, hbc⟩ := prod_testFun_admissible hL hχ hχc hη hηc hη1 n
  have hweak := h.weak_eq hφ hφc hbc
  have h_eq_t : ∀ t : ℝ, ∀ x ∈ Icc (0 : ℝ) L,
      φ (t, x) = χ t * FourierSeries.intervalCosineMode 0 L n x := fun t x hx ↦ by
    simp [φ, show η x = 1 from hη1 ⟨by linarith [hx.1], by linarith [hx.2]⟩]
  have h_dt_eq : ∀ t : ℝ, ∀ x ∈ Icc (0 : ℝ) L,
      iteratedDeriv 2 (fun s ↦ φ (s, x)) t =
        iteratedDeriv 2 χ t * FourierSeries.intervalCosineMode 0 L n x := fun t x hx ↦ by
    have hfun : (fun s ↦ φ (s, x)) =
        fun s ↦ χ s * (η x * FourierSeries.intervalCosineMode 0 L n x) := rfl
    rw [hfun, iteratedDeriv_mul_const_field,
      show η x = 1 from hη1 ⟨by linarith [hx.1], by linarith [hx.2]⟩, one_mul]
  have h_dx2_eq : ∀ t : ℝ, ∀ x ∈ Icc (0 : ℝ) L,
      iteratedDeriv 2 (fun y ↦ φ (t, y)) x =
        χ t * (-(FourierSeries.intervalCosineWaveNumber 0 L n ^ 2) *
          FourierSeries.intervalCosineMode 0 L n x) := fun t x hx ↦ by
    have hnhds : (fun y ↦ φ (t, y)) =ᶠ[𝓝 x]
        fun y ↦ χ t * FourierSeries.intervalCosineMode 0 L n y := by
      filter_upwards [Ioo_mem_nhds (by linarith [hx.1] : (-1 : ℝ) < x)
        (by linarith [hx.2] : x < L + 1)] with y hy
      simp [φ, show η y = 1 from hη1 ⟨hy.1.le, hy.2.le⟩]
    rw [hnhds.iteratedDeriv_eq 2, iteratedDeriv_const_mul_field,
      FourierSeries.iteratedDeriv_two_intervalCosineMode]
  have hinit1 : ∫ x in (0 : ℝ)..L, v₁ x * φ (0, x) =
      (FourierSeries.intervalCosineBasis hL).repr v₁ n * χ 0 := by
    have hcongr : ∫ x in (0 : ℝ)..L, v₁ x * φ (0, x) =
        ∫ x in (0 : ℝ)..L, χ 0 * (v₁ x * FourierSeries.intervalCosineMode 0 L n x) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le hL.le] at hx; rw [h_eq_t 0 x hx]; ring
    rw [hcongr, intervalIntegral.integral_const_mul,
        ← FourierSeries.intervalCosineBasis_repr_apply hL]
    ring
  have hinit0 : ∫ x in (0 : ℝ)..L, TauCeti.Wkp.value 2 v₀ x * deriv (fun s ↦ φ (s, x)) 0 =
      (FourierSeries.intervalCosineBasis hL).repr (TauCeti.Wkp.value 2 v₀) n * deriv χ 0 := by
    have hcongr : ∫ x in (0 : ℝ)..L, TauCeti.Wkp.value 2 v₀ x * deriv (fun s ↦ φ (s, x)) 0 =
        ∫ x in (0 : ℝ)..L,
          deriv χ 0 * (TauCeti.Wkp.value 2 v₀ x * FourierSeries.intervalCosineMode 0 L n x) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le hL.le] at hx
        have hfun : (fun s ↦ φ (s, x)) =
            fun s ↦ χ s * (η x * FourierSeries.intervalCosineMode 0 L n x) := rfl
        rw [hfun, deriv_mul_const ((hχ.differentiable (by simp)) 0),
          show η x = 1 from hη1 ⟨by linarith [hx.1], by linarith [hx.2]⟩, one_mul]; ring
    rw [hcongr, intervalIntegral.integral_const_mul,
        ← FourierSeries.intervalCosineBasis_repr_apply hL]
    ring
  have hlhs := integral_congr_ae (h.spatial_integral_prod_testFun_ae n hφ h_eq_t h_dt_eq h_dx2_eq)
  change (∫ t in Ioi (0 : ℝ), ∫ x in (0 : ℝ)..L,
      (u t x * iteratedDeriv 2 (fun s ↦ φ (s, x)) t +
        κ₁ ^ 2 * TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (uH2 t)) x *
          iteratedDeriv 2 (fun y ↦ φ (t, y)) x +
        h_u t x * φ (t, x))) -
      (∫ x in (0 : ℝ)..L, v₁ x * φ (0, x)) +
      (∫ x in (0 : ℝ)..L, TauCeti.Wkp.value 2 v₀ x * deriv (fun s ↦ φ (s, x)) 0) = 0 at hweak
  rw [hlhs, hinit1, hinit0] at hweak
  exact hweak

end WeakModalEquation

section ModalRegularityAndTraces

/-- Weak time derivative of `modeCoeff L u n` on `(0, ∞)` is `modeVelCoeff L hL u_t n`. -/
theorem IsDissipativeSolution.hasWeakLineDerivOn_modeCoeff {L κ₁ κ₂ : ℝ} {hL : 0 < L}
    {v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {u : ℝ → ℝ → ℝ}
    {uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {h_u : ℝ → ℝ → ℝ}
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u) (n : ℕ) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩
      (modeCoeff L u n) (modeVelCoeff L hL u_t n) 1 := by
  let proj : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L)) →L[ℝ] ℝ :=
    innerSL ℝ (FourierSeries.intervalCosineModeLp 0 L n)
  have hclm := h.hasWeakLineDerivOn.clm_comp proj
  have hae1 : (fun t ↦ proj (TauCeti.Wkp.value 2 (uH2 t))) =ᵐ[volume.restrict (Ioi 0)]
      modeCoeff L u n := by
    filter_upwards [h.ae_value_eq] with t ht
    change ⟪FourierSeries.intervalCosineModeLp 0 L n, TauCeti.Wkp.value 2 (uH2 t)⟫ =
        modeCoeff L u n t
    rw [← FourierSeries.intervalCosineBasis_apply hL,
      ← (FourierSeries.intervalCosineBasis hL).repr_apply_apply (TauCeti.Wkp.value 2 (uH2 t)) n,
      modeCoeff_eq_repr_of_ae hL ht n]
  have hae2 : (fun t ↦ proj (u_t t)) =ᵐ[volume.restrict (Ioi 0)] modeVelCoeff L hL u_t n :=
    Eventually.of_forall fun t ↦ by
      change ⟪FourierSeries.intervalCosineModeLp 0 L n, u_t t⟫ = modeVelCoeff L hL u_t n t
      rw [← FourierSeries.intervalCosineBasis_apply hL,
        ← (FourierSeries.intervalCosineBasis hL).repr_apply_apply (u_t t) n, modeVelCoeff_def]
  exact (hclm.congr_ae hae1).congr_ae_deriv hae2

/-- Local integrability of the modal forcing term on `(0, ∞)`. -/
private lemma IsDissipativeSolution.locallyIntegrableOn_modalForce {L κ₁ κ₂ : ℝ} {hL : 0 < L}
    {v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {u : ℝ → ℝ → ℝ}
    {uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {h_u : ℝ → ℝ → ℝ}
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u) (n : ℕ) :
    LocallyIntegrableOn
      (fun t ↦ -(κ₁ ^ 2 * FourierSeries.intervalCosineWaveNumber 0 L n ^ 4 * modeCoeff L u n t +
        ∫ x in (0 : ℝ)..L, h_u t x * FourierSeries.intervalCosineMode 0 L n x)) (Ioi 0) volume := by
  intro t ht
  refine ⟨Ioo 0 (t + 1), nhdsWithin_le_nhds (Ioo_mem_nhds ht (by linarith)), ?_⟩
  have ha_int : IntegrableOn (modeCoeff L u n) (Ioo 0 (t + 1)) volume :=
    ((continuousOn_modeCoeff hL h.continuousOn n).mono
      Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  exact ((ha_int.const_mul (κ₁ ^ 2 * FourierSeries.intervalCosineWaveNumber 0 L n ^ 4)).add
    (h.integrableOn_hu_mode n (t + 1))).neg

/-- Second-order weak modal derivative identity on `(0, ∞)`: `modeVelCoeff L hL u_t n` has weak
derivative `-(κ₁² λₙ⁴ αₙ(t) + ∫₀ᴸ h_u(t, x) eₙ(x) dx)`. -/
theorem IsDissipativeSolution.hasWeakLineDerivOn_modeVelCoeff {L κ₁ κ₂ : ℝ} {hL : 0 < L}
    {v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {u : ℝ → ℝ → ℝ}
    {uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {h_u : ℝ → ℝ → ℝ}
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u) (n : ℕ) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩
      (modeVelCoeff L hL u_t n)
      (fun t ↦ -(κ₁ ^ 2 * FourierSeries.intervalCosineWaveNumber 0 L n ^ 4 * modeCoeff L u n t +
        ∫ x in (0 : ℝ)..L, h_u t x * FourierSeries.intervalCosineMode 0 L n x)) 1 := by
  let g : ℝ → ℝ := fun t ↦
    -(κ₁ ^ 2 * FourierSeries.intervalCosineWaveNumber 0 L n ^ 4 * modeCoeff L u n t +
      ∫ x in (0 : ℝ)..L, h_u t x * FourierSeries.intervalCosineMode 0 L n x)
  have hg_loc : LocallyIntegrableOn g (Ioi 0) volume := h.locallyIntegrableOn_modalForce n
  rw [TauCeti.hasWeakLineDerivOn_iff (h.hasWeakLineDerivOn_modeCoeff n).locallyIntegrableOn_deriv
    hg_loc]
  intro χ hχ hχc hχs
  have hχs' : tsupport χ ⊆ Ioi 0 := hχs
  have hχ0 : χ 0 = 0 := image_eq_zero_of_notMem_tsupport fun hs ↦ not_lt_of_ge le_rfl (hχs' hs)
  have hdχ0 : deriv χ 0 = 0 :=
    Function.notMem_support.mp fun hs ↦ not_lt_of_ge le_rfl (hχs' (support_deriv_subset hs))
  have hweak := h.integral_modeCoeff_mul_iteratedDeriv_two n hχ hχc
  rw [hχ0, hdχ0, mul_zero, mul_zero, sub_zero, add_zero] at hweak
  have hdχ_cont : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.mp hχ).2
  have hdχ_supp : HasCompactSupport (deriv χ) := hχc.deriv
  have hdχ_tsupp : tsupport (deriv χ) ⊆ Ioi 0 :=
    (closure_mono support_deriv_subset).trans (by rw [(isClosed_tsupport χ).closure_eq]; exact hχs')
  let φχ : 𝓓(⟨Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ) := ⟨χ, hχ, hχc, hχs'⟩
  let φdχ : 𝓓(⟨Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ) := ⟨deriv χ, hdχ_cont, hdχ_supp, hdχ_tsupp⟩
  have hweak1 := (h.hasWeakLineDerivOn_modeCoeff n).integral_lineDeriv_smul_eq_neg_integral_smul φdχ
  have hint1 : Integrable (fun t ↦ modeCoeff L u n t * iteratedDeriv 2 χ t)
      (volume.restrict (Ioi 0)) := by
    have h1 := TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
      (h.hasWeakLineDerivOn_modeCoeff n).locallyIntegrableOn φdχ 1
    refine h1.integrableOn.congr (ae_of_all _ fun t ↦ ?_)
    have hld : lineDeriv ℝ (φdχ : ℝ → ℝ) t 1 = deriv (deriv χ) t := by
      change lineDeriv ℝ (deriv χ) t 1 = deriv (deriv χ) t
      rw [((hdχ_cont.differentiable (by simp) t).hasFDerivAt.hasLineDerivAt 1).lineDeriv]
      simp
    dsimp only
    rw [smul_eq_mul, mul_comm, iteratedDeriv_succ, iteratedDeriv_one, hld]
  have hint2 : Integrable (fun t ↦ -(g t) * χ t) (volume.restrict (Ioi 0)) := by
    have h2 := (TestFunction.integrable_smul φχ hg_loc).neg
    refine h2.integrableOn.congr (ae_of_all _ fun t ↦ ?_)
    dsimp only [Pi.neg_apply, φχ]
    change -(χ t • g t) = -(g t) * χ t
    rw [smul_eq_mul]
    ring
  have hint_eq2 : ∫ t in Ioi (0 : ℝ), -(g t) * χ t = -∫ t, χ t • g t := by
    have hneg : ∫ t in Ioi (0 : ℝ), -(g t) * χ t = -∫ t in Ioi (0 : ℝ), χ t • g t := by
      rw [← MeasureTheory.integral_neg]
      refine setIntegral_congr_ae measurableSet_Ioi (ae_of_all _ fun t _ ↦ ?_)
      rw [smul_eq_mul]
      ring
    rw [hneg, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro t ht
    have hχt : χ t = 0 := image_eq_zero_of_notMem_tsupport fun hs ↦ ht (hχs' hs)
    simp [hχt]
  have hint_eq1 : ∫ t in Ioi (0 : ℝ), modeCoeff L u n t * iteratedDeriv 2 χ t =
      ∫ t, lineDeriv ℝ (φdχ : ℝ → ℝ) t 1 • modeCoeff L u n t := by
    have hpt : ∀ t : ℝ, lineDeriv ℝ (φdχ : ℝ → ℝ) t 1 • modeCoeff L u n t =
        modeCoeff L u n t * iteratedDeriv 2 χ t := fun t ↦ by
      have hld : lineDeriv ℝ (φdχ : ℝ → ℝ) t 1 = deriv (deriv χ) t := by
        change lineDeriv ℝ (deriv χ) t 1 = deriv (deriv χ) t
        rw [((hdχ_cont.differentiable (by simp) t).hasFDerivAt.hasLineDerivAt 1).lineDeriv]
        simp
      rw [smul_eq_mul, mul_comm, iteratedDeriv_succ, iteratedDeriv_one, hld]
    simp_rw [hpt]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
    have hd2 : iteratedDeriv 2 χ t = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact Function.notMem_support.mp fun hs ↦
        ht (hdχ_tsupp (support_deriv_subset hs))
    simp [hd2]
  have hIoi_split : ∫ t in Ioi (0 : ℝ),
      (modeCoeff L u n t * iteratedDeriv 2 χ t + -(g t) * χ t) =
      (∫ t in Ioi (0 : ℝ), modeCoeff L u n t * iteratedDeriv 2 χ t) +
        ∫ t in Ioi (0 : ℝ), -(g t) * χ t :=
    integral_add hint1 hint2
  have hweak' : ∫ t in Ioi (0 : ℝ),
      (modeCoeff L u n t * iteratedDeriv 2 χ t + -(g t) * χ t) = 0 := by
    simpa [g] using hweak
  rw [hIoi_split, hint_eq1, hint_eq2, hweak1] at hweak'
  have hIoi3 : ∫ t, lineDeriv ℝ χ t 1 • modeVelCoeff L hL u_t n t =
      ∫ t, (φdχ : ℝ → ℝ) t • modeVelCoeff L hL u_t n t := by
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    have hld : lineDeriv ℝ χ t 1 = deriv χ t := by
      rw [((hχ.differentiable (by simp) t).hasFDerivAt.hasLineDerivAt 1).lineDeriv]
      simp
    dsimp only
    rw [hld]
    rfl
  rw [hIoi3]
  linarith

/-- Identification of `modeVelocity`, `modeVelCoeff`, and initial trace
`modeCoeff L u n 0 = ⟪v₀, eₙ⟫`. This proves that `modeVelocity` is the unique continuous
representative of `modeVelCoeff` on `[0, ∞)` satisfying the weak initial data and integral
evolution equations. -/
theorem IsDissipativeSolution.modeVelCoeff_ae_eq_modeVelocity_and_zero {L κ₁ κ₂ : ℝ} {hL : 0 < L}
    {v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {u : ℝ → ℝ → ℝ}
    {uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {h_u : ℝ → ℝ → ℝ}
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u) (n : ℕ) :
    modeVelCoeff L hL u_t n =ᵐ[volume.restrict (Ioi 0)] modeVelocity L κ₁ hL v₁ u h_u n ∧
      modeCoeff L u n 0 =
          (FourierSeries.intervalCosineBasis hL).repr (TauCeti.Wkp.value 2 v₀) n := by
  let g : ℝ → ℝ := fun t ↦
    -(κ₁ ^ 2 * FourierSeries.intervalCosineWaveNumber 0 L n ^ 4 * modeCoeff L u n t +
      ∫ x in (0 : ℝ)..L, h_u t x * FourierSeries.intervalCosineMode 0 L n x)
  have hIoo_ae : ∀ T : ℝ, 0 < T →
      modeVelCoeff L hL u_t n =ᵐ[volume.restrict (Ioo 0 T)] modeVelocity L κ₁ hL v₁ u h_u n ∧
        modeCoeff L u n 0 =
            (FourierSeries.intervalCosineBasis hL).repr (TauCeti.Wkp.value 2 v₀) n := by
    intro T hT
    have hg_int : IntegrableOn g (Ioo 0 T) volume := by
      have ha_int : IntegrableOn (modeCoeff L u n) (Ioo 0 T) volume :=
        ((continuousOn_modeCoeff hL h.continuousOn n).mono
          Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioo_subset_Icc_self
      exact ((ha_int.const_mul (κ₁ ^ 2 * FourierSeries.intervalCosineWaveNumber 0 L n ^ 4)).add
        (h.integrableOn_hu_mode n T)).neg
    have hwd1 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
        (modeCoeff L u n) (modeVelCoeff L hL u_t n) 1 :=
      (h.hasWeakLineDerivOn_modeCoeff n).mono Ioo_subset_Ioi_self
    have hwd2 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
        (modeVelCoeff L hL u_t n) g 1 :=
      (h.hasWeakLineDerivOn_modeVelCoeff n).mono Ioo_subset_Ioi_self
    obtain ⟨cT, hcT⟩ := hwd2.exists_ae_eq_add_intervalIntegral_left hg_int
    let vT : ℝ → ℝ := fun t ↦ cT + ∫ s in (0 : ℝ)..t, g s
    have hg_ii : IntervalIntegrable g volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hg_int
    have hvT_cont : ContinuousOn vT (Icc 0 T) := continuousOn_const.add
      (by
        simpa [uIcc_of_le hT.le] using
          intervalIntegral.continuousOn_primitive_interval' hg_ii left_mem_uIcc)
    have hα_cont : ContinuousOn (modeCoeff L u n) (Icc 0 T) :=
      (continuousOn_modeCoeff hL h.continuousOn n).mono Icc_subset_Ici_self
    have hvT_int : IntegrableOn vT (Ioo 0 T) volume :=
      hvT_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hwd1' : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
        (modeCoeff L u n) vT 1 :=
      hwd1.congr_ae_deriv hcT
    have hpair : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Ioo (-1) T →
        (cT - (FourierSeries.intervalCosineBasis hL).repr v₁ n) * χ 0 +
          ((FourierSeries.intervalCosineBasis hL).repr (TauCeti.Wkp.value 2 v₀) n -
            modeCoeff L u n 0) * deriv χ 0 = 0 := by
      intro χ hχ hχc hχT
      have hχT_val : χ T = 0 := image_eq_zero_of_notMem_tsupport fun hs ↦
        not_lt_of_ge le_rfl (hχT hs).2
      have hdχT_val : deriv χ T = 0 := Function.notMem_support.mp fun hs ↦
        not_lt_of_ge le_rfl (hχT (support_deriv_subset hs)).2
      have hdχ_cont1 : ContDiff ℝ 1 (deriv χ) :=
        ((contDiff_infty_iff_deriv.mp hχ).2).of_le (by simp)
      have hd2χ_cont : ContDiff ℝ ∞ (deriv (deriv χ)) :=
        (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hχ).2).2
      have hibp1 := hwd1'.integral_deriv_smul_eq_sub hvT_int hα_cont
        (EventuallyEq.rfl) hT.le hdχ_cont1
      have hibp2 := hwd2.integral_deriv_smul_eq_sub hg_int hvT_cont hcT hT.le
        (hχ.of_le (by simp))
      simp only [smul_eq_mul, hχT_val, hdχT_val, zero_mul, zero_sub] at hibp1 hibp2
      have hvT0 : vT 0 = cT := by simp [vT]
      rw [hvT0] at hibp2
      have hd2 : (fun t ↦ deriv (deriv χ) t * modeCoeff L u n t) =
          fun t ↦ modeCoeff L u n t * iteratedDeriv 2 χ t := by
        ext t; rw [iteratedDeriv_succ, iteratedDeriv_one, mul_comm]
      have h_split : ∫ t in Ioi (0 : ℝ),
          (modeCoeff L u n t * iteratedDeriv 2 χ t + -(g t) * χ t) =
          ∫ t in (0 : ℝ)..T, (modeCoeff L u n t * iteratedDeriv 2 χ t - g t * χ t) := by
        rw [intervalIntegral.integral_of_le hT.le,
          ← MeasureTheory.integral_indicator measurableSet_Ioi,
          ← MeasureTheory.integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        by_cases htIoc : t ∈ Ioc (0 : ℝ) T
        · have htIoi : t ∈ Ioi (0 : ℝ) := htIoc.1
          simp only [Set.indicator_of_mem htIoi, Set.indicator_of_mem htIoc]
          ring
        · rw [Set.indicator_of_notMem htIoc]
          by_cases htIoi : t ∈ Ioi (0 : ℝ)
          · have htge : T < t := by
              by_contra hle
              exact htIoc ⟨htIoi, not_lt.mp hle⟩
            have hχt : χ t = 0 := image_eq_zero_of_notMem_tsupport fun hs ↦
              not_lt_of_gt htge (hχT hs).2
            have hts_deriv : ∀ f : ℝ → ℝ, tsupport (deriv f) ⊆ tsupport f := fun f ↦
              (closure_mono support_deriv_subset).trans (isClosed_tsupport f).closure_subset
            have hderiv2 : tsupport (deriv (deriv χ)) ⊆ tsupport χ :=
              (hts_deriv (deriv χ)).trans (hts_deriv χ)
            have hd2t : iteratedDeriv 2 χ t = 0 := by
              rw [iteratedDeriv_succ, iteratedDeriv_one]
              exact Function.notMem_support.mp fun hs ↦
                not_lt_of_gt htge (hχT (hderiv2 (subset_tsupport (deriv (deriv χ)) hs))).2
            simp [Set.indicator_of_mem htIoi, hχt, hd2t]
          · simp [Set.indicator_of_notMem htIoi]
      have hweak := h.integral_modeCoeff_mul_iteratedDeriv_two n hχ hχc
      have hweak' : (∫ t in Ioi (0 : ℝ),
          (modeCoeff L u n t * iteratedDeriv 2 χ t + -(g t) * χ t)) -
          (FourierSeries.intervalCosineBasis hL).repr v₁ n * χ 0 +
          (FourierSeries.intervalCosineBasis hL).repr (TauCeti.Wkp.value 2 v₀) n * deriv χ 0 =
              0 := by
        simpa [g] using hweak
      rw [h_split] at hweak'
      have hint_a : IntervalIntegrable (fun t ↦ modeCoeff L u n t * iteratedDeriv 2 χ t)
          volume 0 T := by
        have hid : (fun t ↦ modeCoeff L u n t * iteratedDeriv 2 χ t) =
            fun t ↦ modeCoeff L u n t * deriv (deriv χ) t := by
          ext t; rw [iteratedDeriv_succ, iteratedDeriv_one]
        rw [hid]
        exact (hα_cont.mul hd2χ_cont.continuous.continuousOn).intervalIntegrable_of_Icc hT.le
      have hint_g : IntervalIntegrable (fun t ↦ g t * χ t) volume 0 T :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hg_int
          |>.mul_continuousOn (uIcc_of_le hT.le ▸ hχ.continuous.continuousOn)
      rw [intervalIntegral.integral_sub hint_a hint_g] at hweak'
      have hint_a_eq : ∫ t in (0 : ℝ)..T, modeCoeff L u n t * iteratedDeriv 2 χ t =
          -(deriv χ 0 * modeCoeff L u n 0) - ∫ t in (0 : ℝ)..T, deriv χ t * vT t := by
        rw [← hd2]
        exact hibp1
      have hint_g_eq : ∫ t in (0 : ℝ)..T, deriv χ t * vT t =
          -(χ 0 * cT) - ∫ t in (0 : ℝ)..T, χ t * g t := hibp2
      have hcomm : ∫ t in (0 : ℝ)..T, g t * χ t = ∫ t in (0 : ℝ)..T, χ t * g t :=
        intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
      linarith [hweak', hint_a_eq, hint_g_eq, hcomm]
    obtain ⟨χ₁, hχ₁, hχ₁c, hχ₁s, hχ₁0, hdχ₁0⟩ :=
      exists_testFun_at_zero (by norm_num : (-1 : ℝ) < 0) hT (c₀ := 1) (c₁ := 0)
    obtain ⟨χ₂, hχ₂, hχ₂c, hχ₂s, hχ₂0, hdχ₂0⟩ :=
      exists_testFun_at_zero (by norm_num : (-1 : ℝ) < 0) hT (c₀ := 0) (c₁ := 1)
    have hp1 := hpair χ₁ hχ₁ hχ₁c hχ₁s
    rw [hχ₁0, hdχ₁0, mul_one, mul_zero, add_zero] at hp1
    have hcT_eq : cT = (FourierSeries.intervalCosineBasis hL).repr v₁ n := sub_eq_zero.mp hp1
    have hp2 := hpair χ₂ hχ₂ hχ₂c hχ₂s
    rw [hχ₂0, hdχ₂0, mul_zero, zero_add, mul_one] at hp2
    have hα0_eq : modeCoeff L u n 0 =
        (FourierSeries.intervalCosineBasis hL).repr (TauCeti.Wkp.value 2 v₀) n :=
      (sub_eq_zero.mp hp2).symm
    refine ⟨?_, hα0_eq⟩
    filter_upwards [hcT] with t ht
    rw [ht, hcT_eq, modeVelocity_def]
    have hcongr : ∫ s in (0 : ℝ)..t, g s =
        -∫ s in (0 : ℝ)..t,
          (κ₁ ^ 2 * FourierSeries.intervalCosineWaveNumber 0 L n ^ 4 * modeCoeff L u n s +
            ∫ x in (0 : ℝ)..L, h_u s x * FourierSeries.intervalCosineMode 0 L n x) := by
      simp_rw [g]
      exact intervalIntegral.integral_neg
    rw [hcongr, sub_eq_add_neg]
  have hU : (⋃ N : ℕ, Ioo (0 : ℝ) (N + 1)) = Ioi (0 : ℝ) := by
    ext t
    simp only [mem_iUnion, mem_Ioo, mem_Ioi]
    exact ⟨fun ⟨N, h0, _⟩ ↦ h0, fun h0 ↦
      ⟨Nat.floor t, h0, by linarith [Nat.lt_floor_add_one t]⟩⟩
  refine ⟨?_, (hIoo_ae 1 zero_lt_one).2⟩
  rw [← hU]
  exact (ae_restrict_iUnion_iff (fun N : ℕ ↦ Ioo (0 : ℝ) (N + 1)) _).mpr
    fun N ↦ (hIoo_ae (N + 1) (by positivity)).1

/-- Initial value `modeCoeff L u n 0 = ⟪v₀, eₙ⟫` for every dissipative solution. -/
theorem IsDissipativeSolution.modeCoeff_zero_eq {L κ₁ κ₂ : ℝ} {hL : 0 < L}
    {v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {u : ℝ → ℝ → ℝ}
    {uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {h_u : ℝ → ℝ → ℝ}
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u) (n : ℕ) :
    modeCoeff L u n 0 = (FourierSeries.intervalCosineBasis hL).repr (TauCeti.Wkp.value 2 v₀) n :=
  (h.modeVelCoeff_ae_eq_modeVelocity_and_zero n).2

/-- Almost-everywhere identification of `modeVelCoeff` with the continuous `modeVelocity`. -/
theorem IsDissipativeSolution.modeVelCoeff_ae_eq_modeVelocity {L κ₁ κ₂ : ℝ} {hL : 0 < L}
    {v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {u : ℝ → ℝ → ℝ}
    {uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {h_u : ℝ → ℝ → ℝ}
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u) (n : ℕ) :
    modeVelCoeff L hL u_t n =ᵐ[volume.restrict (Ioi 0)] modeVelocity L κ₁ hL v₁ u h_u n :=
  (h.modeVelCoeff_ae_eq_modeVelocity_and_zero n).1

/-- Continuity of `modeVelocity` on `[0, ∞)`. -/
theorem IsDissipativeSolution.continuousOn_modeVelocity {L κ₁ κ₂ : ℝ} {hL : 0 < L}
    {v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {u : ℝ → ℝ → ℝ}
    {uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {h_u : ℝ → ℝ → ℝ}
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u) (n : ℕ) :
    ContinuousOn (modeVelocity L κ₁ hL v₁ u h_u n) (Ici 0) := by
  intro t₀ ht₀
  have hT : (0 : ℝ) < t₀ + 1 := by linarith [show 0 ≤ t₀ from ht₀]
  have ha_int : IntegrableOn (modeCoeff L u n) (Ioo 0 (t₀ + 1)) volume :=
    ((continuousOn_modeCoeff hL h.continuousOn n).mono
      Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hforce_int : IntervalIntegrable
      (fun s ↦ κ₁ ^ 2 * FourierSeries.intervalCosineWaveNumber 0 L n ^ 4 * modeCoeff L u n s +
        ∫ x in (0 : ℝ)..L, h_u s x * FourierSeries.intervalCosineMode 0 L n x) volume 0 (t₀ + 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr
      ((ha_int.const_mul _).add (h.integrableOn_hu_mode n (t₀ + 1)))
  have hcont_Icc : ContinuousOn (modeVelocity L κ₁ hL v₁ u h_u n) (Icc 0 (t₀ + 1)) :=
    continuousOn_const.sub
      (by
        simpa [uIcc_of_le hT.le] using
          intervalIntegral.continuousOn_primitive_interval' hforce_int left_mem_uIcc)
  exact (hcont_Icc.continuousWithinAt ⟨ht₀, by linarith⟩).mono_of_mem_nhdsWithin
    (by
      rw [mem_nhdsWithin]
      exact ⟨Iio (t₀ + 1), isOpen_Iio, by simp, fun t ⟨ht1, ht0⟩ ↦ ⟨ht0, ht1.le⟩⟩)

/-- Fundamental theorem of calculus for `modeCoeff` on `[0, ∞)`:
`αₙ(t) - αₙ(s) = ∫ r in s..t, vₙ(r)` for all `0 ≤ s ≤ t`. -/
theorem IsDissipativeSolution.modeCoeff_sub_eq_integral {L κ₁ κ₂ : ℝ} {hL : 0 < L}
    {v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {u : ℝ → ℝ → ℝ}
    {uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {h_u : ℝ → ℝ → ℝ}
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u) (n : ℕ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    modeCoeff L u n t - modeCoeff L u n s =
      ∫ r in s..t, modeVelocity L κ₁ hL v₁ u h_u n r := by
  let T : ℝ := t + 1
  have hT : 0 < T := by linarith
  have hwd : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (modeCoeff L u n) (modeVelocity L κ₁ hL v₁ u h_u n) 1 :=
    ((h.hasWeakLineDerivOn_modeCoeff n).mono Ioo_subset_Ioi_self).congr_ae_deriv
      (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self
        (h.modeVelCoeff_ae_eq_modeVelocity n))
  have hv_cont : ContinuousOn (modeVelocity L κ₁ hL v₁ u h_u n) (Icc 0 T) :=
    (h.continuousOn_modeVelocity n).mono Icc_subset_Ici_self
  have ha_cont : ContinuousOn (modeCoeff L u n) (Icc 0 T) :=
    (continuousOn_modeCoeff hL h.continuousOn n).mono Icc_subset_Ici_self
  exact (hwd.integral_eq_sub (hv_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self) ha_cont
    EventuallyEq.rfl ⟨hs, by linarith⟩ ⟨by linarith, by linarith⟩).symm

/-- Every `modeCoeff L u n` is `C¹([0, ∞))` with derivative `modeVelocity` on `Ici 0`. -/
theorem IsDissipativeSolution.hasDerivWithinAt_modeCoeff {L κ₁ κ₂ : ℝ} {hL : 0 < L}
    {v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {u : ℝ → ℝ → ℝ}
    {uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {h_u : ℝ → ℝ → ℝ}
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u) (n : ℕ)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (modeCoeff L u n) (modeVelocity L κ₁ hL v₁ u h_u n t) (Ici 0) t := by
  have hint : IntervalIntegrable (modeVelocity L κ₁ hL v₁ u h_u n) volume 0 (t + 1) :=
    ((h.continuousOn_modeVelocity n).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc
      (by linarith [show 0 ≤ t from ht])
  have hcw : ContinuousWithinAt (modeVelocity L κ₁ hL v₁ u h_u n) (Ici 0) t :=
    (h.continuousOn_modeVelocity n).continuousWithinAt ht
  have hprim : HasDerivWithinAt
      (fun r ↦ modeCoeff L u n 0 + ∫ s in (0 : ℝ)..r, modeVelocity L κ₁ hL v₁ u h_u n s)
      (modeVelocity L κ₁ hL v₁ u h_u n t) (Ici 0) t := by
    have hcont_ioi := (h.continuousOn_modeVelocity n).mono Ioi_subset_Ici_self
    rcases eq_or_lt_of_le (show 0 ≤ t from ht) with rfl | ht0
    · have hmeas : StronglyMeasurableAtFilter (modeVelocity L κ₁ hL v₁ u h_u n)
          (𝓝[>] (0 : ℝ)) volume :=
        hcont_ioi.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi 0
      have h1 : HasDerivWithinAt (fun r ↦ ∫ s in (0 : ℝ)..r, modeVelocity L κ₁ hL v₁ u h_u n s)
          (modeVelocity L κ₁ hL v₁ u h_u n 0) (Ici 0) 0 :=
        intervalIntegral.integral_hasDerivWithinAt_right (s := Ici 0) (t := Ioi 0)
          (hint.mono_set (uIcc_subset_uIcc left_mem_uIcc
            (Icc_subset_uIcc ⟨le_rfl, by linarith⟩)))
          hmeas (hcw.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self))
      simpa using h1.const_add (modeCoeff L u n 0)
    · have hmeas : StronglyMeasurableAtFilter (modeVelocity L κ₁ hL v₁ u h_u n)
          (𝓝 t) volume :=
        hcont_ioi.stronglyMeasurableAtFilter isOpen_Ioi t ht0
      have h1 := intervalIntegral.integral_hasDerivAt_right
        (hint.mono_set (uIcc_subset_uIcc left_mem_uIcc
          (Icc_subset_uIcc ⟨ht0.le, by linarith⟩)))
        hmeas ((h.continuousOn_modeVelocity n).continuousAt (Ici_mem_nhds ht0))
      simpa using (h1.const_add (modeCoeff L u n 0)).hasDerivWithinAt
  refine hprim.congr_of_eventuallyEq_of_mem ?_ ht
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hsub := h.modeCoeff_sub_eq_integral n le_rfl hr
  linarith

/-- Integral acceleration identity for `modeVelocity` on `[0, ∞)`:
`vₙ(t) - vₙ(s) = -∫ r in s..t, (κ₁² λₙ⁴ αₙ(r) + ∫₀ᴸ h_u(r, x) eₙ(x) dx)`. -/
theorem IsDissipativeSolution.modeVelocity_sub {L κ₁ κ₂ : ℝ} {hL : 0 < L}
    {v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {u : ℝ → ℝ → ℝ}
    {uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {h_u : ℝ → ℝ → ℝ}
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u) (n : ℕ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    modeVelocity L κ₁ hL v₁ u h_u n t - modeVelocity L κ₁ hL v₁ u h_u n s =
      -∫ r in s..t,
        (κ₁ ^ 2 * FourierSeries.intervalCosineWaveNumber 0 L n ^ 4 * modeCoeff L u n r +
          ∫ x in (0 : ℝ)..L, h_u r x * FourierSeries.intervalCosineMode 0 L n x) := by
  have hT : 0 < t + 1 := by linarith
  have ha_int : IntervalIntegrable (modeCoeff L u n) volume 0 (t + 1) :=
    ((continuousOn_modeCoeff hL h.continuousOn n).mono
      Icc_subset_Ici_self).intervalIntegrable_of_Icc hT.le
  have hu_int : IntervalIntegrable
      (fun r ↦ ∫ x in (0 : ℝ)..L, h_u r x * FourierSeries.intervalCosineMode 0 L n x)
      volume 0 (t + 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr (h.integrableOn_hu_mode n (t + 1))
  have hf_int : IntervalIntegrable
      (fun r ↦ κ₁ ^ 2 * FourierSeries.intervalCosineWaveNumber 0 L n ^ 4 * modeCoeff L u n r +
        ∫ x in (0 : ℝ)..L, h_u r x * FourierSeries.intervalCosineMode 0 L n x) volume 0 (t + 1) :=
    (ha_int.const_mul _).add hu_int
  have h1 := hf_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ⟨hs, by linarith⟩))
  have h2 := hf_int.mono_set
    (uIcc_subset_uIcc (Icc_subset_uIcc ⟨hs, by linarith⟩)
      (Icc_subset_uIcc ⟨by linarith, by linarith⟩))
  rw [modeVelocity_def, modeVelocity_def,
    ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  ring

/-- Uniform Lipschitz bound `|v₀(t) - v₀(s)| ≤ √L κ₂² (t - s)` on the mean mode velocity `n = 0`. -/
theorem IsDissipativeSolution.abs_modeVelocity_zero_sub_le {L κ₁ κ₂ : ℝ} {hL : 0 < L}
    {v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {u : ℝ → ℝ → ℝ}
    {uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {h_u : ℝ → ℝ → ℝ}
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    |modeVelocity L κ₁ hL v₁ u h_u 0 t - modeVelocity L κ₁ hL v₁ u h_u 0 s| ≤
      Real.sqrt L * κ₂ ^ 2 * (t - s) := by
  rw [h.modeVelocity_sub 0 hs hst, abs_neg]
  simp only [FourierSeries.intervalCosineWaveNumber_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true,
    zero_pow, mul_zero, zero_mul, zero_add]
  have hae : ∀ᵐ r ∂volume, r ∈ Ι s t →
      ‖∫ x in (0 : ℝ)..L, h_u r x * FourierSeries.intervalCosineMode 0 L 0 x‖ ≤
        Real.sqrt L * κ₂ ^ 2 := by
    have h0 := (ae_restrict_iff' measurableSet_Ioi).mp h.ae_abs_integral_hu_mode_zero_le
    filter_upwards [h0] with r hr hrI
    rw [uIoc_of_le hst] at hrI
    rw [Real.norm_eq_abs]
    exact hr (lt_of_le_of_lt hs hrI.1)
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const_ae hae
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] using hle

end ModalRegularityAndTraces

section HarmonicODEUniqueness

/-- Uniqueness for the homogeneous second-order harmonic oscillator `y' = v`, `v' = -w² y`
on `[t₁, t₂]`. -/
theorem ode_harmonic_zero_eq_of_integral {t₁ t₂ w : ℝ} (h₁₂ : t₁ ≤ t₂) {y v : ℝ → ℝ}
    (hyc : ContinuousOn y (Icc t₁ t₂)) (hvc : ContinuousOn v (Icc t₁ t₂))
    (hy : ∀ s t, t₁ ≤ s → s ≤ t → t ≤ t₂ → y t - y s = ∫ r in s..t, v r)
    (hv : ∀ s t, t₁ ≤ s → s ≤ t → t ≤ t₂ → v t - v s = ∫ r in s..t, -(w ^ 2 * y r))
    (hy₀ : y t₁ = 0) (hv₀ : v t₁ = 0) :
    ∀ t ∈ Icc t₁ t₂, y t = 0 ∧ v t = 0 := by
  let E : ℝ → ℝ := fun t ↦ v t ^ 2 + w ^ 2 * y t ^ 2
  have hEc : ContinuousOn E (Icc t₁ t₂) :=
    (hvc.pow 2).add (continuousOn_const.mul (hyc.pow 2))
  have hy_deriv : ∀ r ∈ Ioo t₁ t₂, HasDerivAt y (v r) r := fun r hr ↦ by
    have hint : IntervalIntegrable v volume t₁ t₂ :=
      hvc.intervalIntegrable_of_Icc h₁₂
    have hmeas : StronglyMeasurableAtFilter v (𝓝 r) volume :=
      (hvc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr
    have hprim : HasDerivAt (fun s ↦ y t₁ + ∫ x in t₁..s, v x) (v r) r := by
      have h1 := intervalIntegral.integral_hasDerivAt_right
        (hint.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc (Ioo_subset_Icc_self hr))))
        hmeas (hvc.continuousAt (Icc_mem_nhds hr.1 hr.2))
      simpa using h1.const_add (y t₁)
    refine hprim.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
    have hsub := hy t₁ s le_rfl hs.1.le hs.2.le
    linarith
  have hv_deriv : ∀ r ∈ Ioo t₁ t₂, HasDerivAt v (-(w ^ 2 * y r)) r := fun r hr ↦ by
    have hint : IntervalIntegrable (fun x ↦ -(w ^ 2 * y x)) volume t₁ t₂ :=
      (continuousOn_const.mul hyc).neg.intervalIntegrable_of_Icc h₁₂
    have hmeas : StronglyMeasurableAtFilter (fun x ↦ -(w ^ 2 * y x)) (𝓝 r) volume :=
      ((continuousOn_const.mul hyc).neg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter
        isOpen_Ioo r hr
    have hprim : HasDerivAt (fun s ↦ v t₁ + ∫ x in t₁..s, -(w ^ 2 * y x)) (-(w ^ 2 * y r)) r := by
      have h1 := intervalIntegral.integral_hasDerivAt_right
        (hint.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc (Ioo_subset_Icc_self hr))))
        hmeas ((continuousOn_const.mul hyc).neg.continuousAt (Icc_mem_nhds hr.1 hr.2))
      simpa using h1.const_add (v t₁)
    refine hprim.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
    have hsub := hv t₁ s le_rfl hs.1.le hs.2.le
    linarith
  have hE_eq : ∀ t ∈ Icc t₁ t₂, E t = 0 := fun t ht ↦ by
    have hEd : ∀ r ∈ Ioo t₁ t, HasDerivAt E 0 r := fun r hr ↦ by
      have hr' : r ∈ Ioo t₁ t₂ := ⟨hr.1, hr.2.trans_le ht.2⟩
      have hd := ((hv_deriv r hr').pow 2).add (((hy_deriv r hr').pow 2).const_mul (w ^ 2))
      convert hd using 1
      norm_num
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hEc.mono (Icc_subset_Icc_right ht.2)) hEd intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at hftc
    have hE0 : E t₁ = 0 := by simp [E, hy₀, hv₀]
    linarith [hftc, hE0]
  have hv_zero : ∀ t ∈ Icc t₁ t₂, v t = 0 := fun t ht ↦ by
    have hsum := hE_eq t ht
    have hvsq : v t ^ 2 ≤ 0 := by nlinarith [sq_nonneg (w * y t)]
    exact sq_eq_zero_iff.mp (le_antisymm hvsq (sq_nonneg _))
  intro t ht
  refine ⟨?_, hv_zero t ht⟩
  have hcongr : ∫ r in t₁..t, v r = ∫ _ in t₁..t, (0 : ℝ) :=
    intervalIntegral.integral_congr fun r hr ↦ by
      rw [uIcc_of_le ht.1] at hr
      exact hv_zero r ⟨hr.1, hr.2.trans ht.2⟩
  have hsub := hy t₁ t le_rfl ht.1 ht.2
  rw [hcongr, intervalIntegral.integral_zero, hy₀, sub_zero] at hsub
  exact hsub

/-- Exact cosine/sine solution of the second-order harmonic oscillator `y' = v`, `v' = -w² y`
on `[t₁, t₂]` for `w ≠ 0`. -/
theorem ode_harmonic_eq_of_integral {t₁ t₂ w : ℝ} (h₁₂ : t₁ ≤ t₂) (hw : w ≠ 0) {y v : ℝ → ℝ}
    (hyc : ContinuousOn y (Icc t₁ t₂)) (hvc : ContinuousOn v (Icc t₁ t₂))
    (hy : ∀ s t, t₁ ≤ s → s ≤ t → t ≤ t₂ → y t - y s = ∫ r in s..t, v r)
    (hv : ∀ s t, t₁ ≤ s → s ≤ t → t ≤ t₂ → v t - v s = ∫ r in s..t, -(w ^ 2 * y r)) :
    ∀ t ∈ Icc t₁ t₂,
      y t = y t₁ * Real.cos (w * (t - t₁)) + (v t₁ / w) * Real.sin (w * (t - t₁)) ∧
      v t = -(y t₁ * w) * Real.sin (w * (t - t₁)) + v t₁ * Real.cos (w * (t - t₁)) := by
  let y₀ : ℝ → ℝ := fun t ↦
    y t₁ * Real.cos (w * (t - t₁)) + (v t₁ / w) * Real.sin (w * (t - t₁))
  let v₀ : ℝ → ℝ := fun t ↦
    -(y t₁ * w) * Real.sin (w * (t - t₁)) + v t₁ * Real.cos (w * (t - t₁))
  have hy₀d : ∀ r : ℝ, HasDerivAt y₀ (v₀ r) r := fun r ↦ by
    have harg : HasDerivAt (fun t ↦ w * (t - t₁)) w r := by
      simpa using ((hasDerivAt_id r).sub_const t₁).const_mul w
    convert ((harg.cos.const_mul (y t₁)).add (harg.sin.const_mul (v t₁ / w))) using 1
    simp only [v₀]
    field_simp [hw]
  have hv₀d : ∀ r : ℝ, HasDerivAt v₀ (-(w ^ 2 * y₀ r)) r := fun r ↦ by
    have harg : HasDerivAt (fun t ↦ w * (t - t₁)) w r := by
      simpa using ((hasDerivAt_id r).sub_const t₁).const_mul w
    convert ((harg.sin.const_mul (-(y t₁ * w))).add (harg.cos.const_mul (v t₁))) using 1
    simp only [y₀]
    field_simp [hw]
    ring
  have hy₀c : Continuous y₀ := by fun_prop
  have hv₀c : Continuous v₀ := by fun_prop
  have hdiff := ode_harmonic_zero_eq_of_integral h₁₂ (w := w) (y := y - y₀) (v := v - v₀)
    (hyc.sub hy₀c.continuousOn) (hvc.sub hv₀c.continuousOn)
    (fun s t hs1 hst ht2 ↦ by
      have h1 := hy s t hs1 hst ht2
      have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hy₀d r)
        (hv₀c.intervalIntegrable s t)
      have hi1 : IntervalIntegrable v volume s t :=
        (hvc.intervalIntegrable_of_Icc h₁₂).mono_set
          (uIcc_subset_uIcc (Icc_subset_uIcc ⟨hs1, hst.trans ht2⟩)
            (Icc_subset_uIcc ⟨hs1.trans hst, ht2⟩))
      have hsub := intervalIntegral.integral_sub hi1 (hv₀c.intervalIntegrable s t)
      change (y t - y₀ t) - (y s - y₀ s) = ∫ r in s..t, (v r - v₀ r)
      rw [hsub]
      linarith)
    (fun s t hs1 hst ht2 ↦ by
      have h1 := hv s t hs1 hst ht2
      have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hv₀d r)
        ((continuous_const.mul hy₀c).neg.intervalIntegrable s t)
      have hi1 : IntervalIntegrable (fun r ↦ -(w ^ 2 * y r)) volume s t :=
        ((continuousOn_const.mul hyc).neg.intervalIntegrable_of_Icc h₁₂).mono_set
          (uIcc_subset_uIcc (Icc_subset_uIcc ⟨hs1, hst.trans ht2⟩)
            (Icc_subset_uIcc ⟨hs1.trans hst, ht2⟩))
      have hi2 : IntervalIntegrable (fun r ↦ -(w ^ 2 * y₀ r)) volume s t :=
        (continuous_const.mul hy₀c).neg.intervalIntegrable s t
      have hcongr : (fun r ↦ -(w ^ 2 * (y - y₀) r)) =
          fun r ↦ -(w ^ 2 * y r) - -(w ^ 2 * y₀ r) := by
        ext r; simp only [Pi.sub_apply]; ring
      change (v t - v₀ t) - (v s - v₀ s) = ∫ r in s..t, -(w ^ 2 * (y - y₀) r)
      rw [hcongr, intervalIntegral.integral_sub hi1 hi2]
      linarith)
    (by simp [y₀]) (by simp [v₀])
  intro t ht
  have ht' := hdiff t ht
  exact ⟨sub_eq_zero.mp ht'.1, sub_eq_zero.mp ht'.2⟩

/-- Polar-coordinate representation `y t = A cos(w(t - t₁) + φ)` of a harmonic oscillator
trajectory on `[t₁, t₂]` with `A ≥ 0`. -/
theorem ode_harmonic_polar_of_integral {t₁ t₂ w : ℝ} (h₁₂ : t₁ ≤ t₂) (hw : w ≠ 0) {y v : ℝ → ℝ}
    (hyc : ContinuousOn y (Icc t₁ t₂)) (hvc : ContinuousOn v (Icc t₁ t₂))
    (hy : ∀ s t, t₁ ≤ s → s ≤ t → t ≤ t₂ → y t - y s = ∫ r in s..t, v r)
    (hv : ∀ s t, t₁ ≤ s → s ≤ t → t ≤ t₂ → v t - v s = ∫ r in s..t, -(w ^ 2 * y r)) :
    ∃ A ≥ 0, ∃ φ : ℝ,
      A * Real.cos φ = y t₁ ∧ -(A * w * Real.sin φ) = v t₁ ∧
      ∀ t ∈ Icc t₁ t₂,
        y t = A * Real.cos (w * (t - t₁) + φ) ∧
        v t = -(A * w * Real.sin (w * (t - t₁) + φ)) := by
  let z : ℂ := ⟨y t₁, -(v t₁ / w)⟩
  let A : ℝ := ‖z‖
  let φ : ℝ := Complex.arg z
  have hA_cos : A * Real.cos φ = y t₁ := by
    have hre := congrArg Complex.re (Complex.norm_mul_exp_arg_mul_I z)
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hre
    simpa only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, mul_one] using hre
  have hA_sin : A * Real.sin φ = -(v t₁ / w) := by
    have him := congrArg Complex.im (Complex.norm_mul_exp_arg_mul_I z)
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at him
    simpa only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, zero_add, mul_one] using him
  have hv_init : -(A * w * Real.sin φ) = v t₁ := by
    calc
      -(A * w * Real.sin φ) = -(w * (A * Real.sin φ)) := by ring
      _ = -(w * -(v t₁ / w)) := by rw [hA_sin]
      _ = v t₁ := by field_simp [hw]
  refine ⟨A, norm_nonneg z, φ, hA_cos, hv_init, fun t ht ↦ ?_⟩
  obtain ⟨hyt, hvt⟩ := ode_harmonic_eq_of_integral h₁₂ hw hyc hvc hy hv t ht
  refine ⟨?_, ?_⟩
  · rw [hyt, ← hA_cos, Real.cos_add]
    calc
      A * Real.cos φ * Real.cos (w * (t - t₁)) + (v t₁ / w) * Real.sin (w * (t - t₁))
          = A * Real.cos φ * Real.cos (w * (t - t₁)) -
              (-(v t₁ / w)) * Real.sin (w * (t - t₁)) := by ring
      _ = A * Real.cos φ * Real.cos (w * (t - t₁)) -
              (A * Real.sin φ) * Real.sin (w * (t - t₁)) := by rw [hA_sin]
      _ = A * (Real.cos (w * (t - t₁)) * Real.cos φ -
              Real.sin (w * (t - t₁)) * Real.sin φ) := by ring
  · rw [hvt, ← hA_cos, ← hv_init, Real.sin_add]
    ring

/-- Linear trajectory `y t = y t₁ + v t₁ (t - t₁)` for the zero-frequency (`w = 0`) mode on
`[t₁, t₂]`. -/
theorem ode_linear_eq_of_integral {t₁ t₂ : ℝ} {y v : ℝ → ℝ}
    (hy : ∀ s t, t₁ ≤ s → s ≤ t → t ≤ t₂ → y t - y s = ∫ r in s..t, v r)
    (hv : ∀ s t, t₁ ≤ s → s ≤ t → t ≤ t₂ → v t - v s = 0) :
    ∀ t ∈ Icc t₁ t₂, y t = y t₁ + v t₁ * (t - t₁) ∧ v t = v t₁ := by
  have hv_eq : ∀ t ∈ Icc t₁ t₂, v t = v t₁ := fun t ht ↦ sub_eq_zero.mp (hv t₁ t le_rfl ht.1 ht.2)
  intro t ht
  refine ⟨?_, hv_eq t ht⟩
  have hsub := hy t₁ t le_rfl ht.1 ht.2
  have hcongr : ∫ r in t₁..t, v r = ∫ _ in t₁..t, v t₁ :=
    intervalIntegral.integral_congr fun r hr ↦ by
      rw [uIcc_of_le ht.1] at hr
      exact hv_eq r ⟨hr.1, hr.2.trans ht.2⟩
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul] at hsub
  linarith

end HarmonicODEUniqueness

end Papers.arxiv_2011_05246

end
