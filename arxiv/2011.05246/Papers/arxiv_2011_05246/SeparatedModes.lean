/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2011_05246.Spectral

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Test-Function Helpers, $H^2$ Cosine Modes, and Separated-Mode Weak Solutions

This module provides reusable analytic helpers for constructing concrete dissipative weak solutions
and testing separated-variable cosine trajectories `u(t, x) = a(t) eₙ(x)` against the weak beam
formulation (`Papers.arxiv_2011_05246.IsDissipativeSolution`):

1. Compactly supported test-function time cutoffs (`hasCompactSupport_time_cutoff`), joint
   continuity of second-order partial derivatives (`continuous_partial_time_derivs`), and Fubini
   reductions on `(0, ∞) × (0, L)` (`setIntegral_Ioi_eq_intervalIntegral_of_vanish`,
   `integral_Ioi_intervalIntegral_swap`, `integrable_prod_of_continuousOn`).
2. `H²(0, L)` construction (`intervalCosineMode_wkp`) and explicit Sobolev norm bound
   (`intervalCosineMode_wkp_norm_le`) for each Neumann cosine mode
       `FourierSeries.intervalCosineMode`.
3. Spatial integration by parts (`integral_mode_secondDeriv_mul_iteratedDeriv_two`) and the
   separated-mode weak PDE identities `separated_mode_integral_eq` and `separated_mode_weak_eq`.

## Main declarations

* `Papers.arxiv_2011_05246.hasCompactSupport_time_cutoff`,
  `Papers.arxiv_2011_05246.continuous_partial_time_derivs`,
  `Papers.arxiv_2011_05246.setIntegral_Ioi_eq_intervalIntegral_of_vanish`,
  `Papers.arxiv_2011_05246.integral_Ioi_intervalIntegral_swap`,
  `Papers.arxiv_2011_05246.integrable_prod_of_continuousOn`.
* `Papers.arxiv_2011_05246.intervalCosineMode_wkp`,
  `Papers.arxiv_2011_05246.intervalCosineMode_wkp_norm_le`.
* `Papers.arxiv_2011_05246.integral_mode_secondDeriv_mul_iteratedDeriv_two`,
  `Papers.arxiv_2011_05246.separated_mode_integral_eq`,
  `Papers.arxiv_2011_05246.separated_mode_weak_eq`.

## Source correspondence

In `Scale_coupling-fin.tex`:
* Reusable `H²(0, L)` cosine-mode and weak-PDE helpers supporting `\label{def:sol}` witnesses in
  `Witnesses`, `LacunarySolution`, and `Errata`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2011_05246

open MeasureTheory Set Filter intervalIntegral
open scoped Real Interval RealInnerProductSpace ContDiff Topology

section TestAndFubiniHelpers

/-- Compact-support time cutoff: any `φ ∈ C_c^\infty(ℝ²)` admits `R > 0` beyond which
`φ (t, x)`, `∂_t φ (t, x)`, and `∂_{tt}^2 φ (t, x)` vanish identically. -/
theorem hasCompactSupport_time_cutoff {φ : ℝ × ℝ → ℝ} (hφc : HasCompactSupport φ) :
    ∃ R : ℝ, 0 < R ∧ ∀ t ≥ R, ∀ x : ℝ,
      φ (t, x) = 0 ∧ deriv (fun s ↦ φ (s, x)) t = 0 ∧
        iteratedDeriv 2 (fun s ↦ φ (s, x)) t = 0 := by
  obtain ⟨R₀, hR₀⟩ := hφc.isCompact.isBounded.subset_ball (0, 0)
  refine ⟨max R₀ 0 + 1, by positivity, fun t ht x ↦ ?_⟩
  have htR : R₀ < t := by linarith [le_max_left R₀ 0]
  have hnhds : (fun s ↦ φ (s, x)) =ᶠ[𝓝 t] 0 := by
    filter_upwards [Ioi_mem_nhds htR] with s hs
    have hnot : (s, x) ∉ tsupport φ := fun hmem ↦ by
      have hball := hR₀ hmem
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero] at hball
      have hge : s ≤ max |s| |x| := (le_abs_self s).trans (le_max_left _ _)
      linarith [show R₀ < s from hs, hball]
    exact image_eq_zero_of_notMem_tsupport hnot
  refine ⟨image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_, ?_, ?_⟩
  · have hball := hR₀ hmem
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero] at hball
    have hge : t ≤ max |t| |x| := (le_abs_self t).trans (le_max_left _ _)
    linarith [hball]
  · simp [hnhds.deriv_eq]
  · simp [hnhds.iteratedDeriv_eq 2]

/-- Continuity of `p ↦ ∂_t φ(p)`, `p ↦ ∂_{tt}^2 φ(p)`, and `p ↦ ∂_{xx}^2 φ(p)` for
`φ ∈ C^∞(ℝ²)`. -/
theorem continuous_partial_time_derivs {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) ∧
    Continuous (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (fun s ↦ φ (s, p.2)) p.1) ∧
    Continuous (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (fun y ↦ φ (p.1, y)) p.2) := by
  let g₁ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ φ p (1, 0)
  have hg₁_cd : ContDiff ℝ ∞ g₁ :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp (hφ.fderiv_right (by simp))
  have hg₁_eq : ∀ p : ℝ × ℝ, deriv (fun s ↦ φ (s, p.2)) p.1 = g₁ p := fun p ↦ by
    have hd : HasDerivAt (fun s ↦ φ (s, p.2)) (g₁ p) p.1 := by
      have h1 : HasFDerivAt φ (fderiv ℝ φ p) p := (hφ.differentiable (by simp) p).hasFDerivAt
      have h2 : HasDerivAt (fun s : ℝ ↦ (s, p.2)) (1, 0) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      simpa only [g₁, Function.comp_def] using (h1.comp_hasDerivAt p.1 h2)
    exact hd.deriv
  have hh₁_eq : ∀ p : ℝ × ℝ,
      iteratedDeriv 2 (fun s ↦ φ (s, p.2)) p.1 = fderiv ℝ g₁ p (1, 0) := fun p ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (fun s ↦ φ (s, p.2)) = fun s ↦ g₁ (s, p.2) from funext fun s ↦ hg₁_eq (s, p.2)]
    have hd : HasDerivAt (fun s ↦ g₁ (s, p.2)) (fderiv ℝ g₁ p (1, 0)) p.1 := by
      have h1 : HasFDerivAt g₁ (fderiv ℝ g₁ p) p := (hg₁_cd.differentiable (by simp) p).hasFDerivAt
      have h2 : HasDerivAt (fun s : ℝ ↦ (s, p.2)) (1, 0) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      simpa only [Function.comp_def] using (h1.comp_hasDerivAt p.1 h2)
    exact hd.deriv
  let g₂ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ φ p (0, 1)
  have hg₂_cd : ContDiff ℝ ∞ g₂ :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp (hφ.fderiv_right (by simp))
  have hg₂_eq : ∀ p : ℝ × ℝ, deriv (fun y ↦ φ (p.1, y)) p.2 = g₂ p := fun p ↦ by
    have hd : HasDerivAt (fun y ↦ φ (p.1, y)) (g₂ p) p.2 := by
      have h1 : HasFDerivAt φ (fderiv ℝ φ p) p := (hφ.differentiable (by simp) p).hasFDerivAt
      have h2 : HasDerivAt (fun y : ℝ ↦ (p.1, y)) (0, 1) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
      simpa only [g₂, Function.comp_def] using (h1.comp_hasDerivAt p.2 h2)
    exact hd.deriv
  have hh₂_eq : ∀ p : ℝ × ℝ,
      iteratedDeriv 2 (fun y ↦ φ (p.1, y)) p.2 = fderiv ℝ g₂ p (0, 1) := fun p ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (fun y ↦ φ (p.1, y)) = fun y ↦ g₂ (p.1, y) from funext fun y ↦ hg₂_eq (p.1, y)]
    have hd : HasDerivAt (fun y ↦ g₂ (p.1, y)) (fderiv ℝ g₂ p (0, 1)) p.2 := by
      have h1 : HasFDerivAt g₂ (fderiv ℝ g₂ p) p := (hg₂_cd.differentiable (by simp) p).hasFDerivAt
      have h2 : HasDerivAt (fun y : ℝ ↦ (p.1, y)) (0, 1) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
      simpa only [Function.comp_def] using (h1.comp_hasDerivAt p.2 h2)
    exact hd.deriv
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [show (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) = g₁ from funext hg₁_eq]
    exact hg₁_cd.continuous
  · simp_rw [hh₁_eq]
    exact ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp
      (hg₁_cd.fderiv_right (m := ∞) (by simp))).continuous
  · simp_rw [hh₂_eq]
    exact ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
      (hg₂_cd.fderiv_right (m := ∞) (by simp))).continuous

/-- Reduction of `∫ t in Ioi 0, F t` to `∫ t in 0..R, F t` when `F` vanishes for `t ≥ R`. -/
theorem setIntegral_Ioi_eq_intervalIntegral_of_vanish {F : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hvan : ∀ t ≥ R, F t = 0) :
    ∫ t in Ioi (0 : ℝ), F t = ∫ t in (0 : ℝ)..R, F t := by
  rw [intervalIntegral.integral_of_le hR.le, ← MeasureTheory.integral_indicator measurableSet_Ioi,
    ← MeasureTheory.integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  by_cases htIoi : t ∈ Ioi (0 : ℝ)
  · by_cases htIoc : t ∈ Ioc (0 : ℝ) R
    · simp [htIoi, htIoc]
    · have hge : R ≤ t := by
        by_contra hlt
        exact htIoc ⟨htIoi, (not_le.mp hlt).le⟩
      simp [htIoi, htIoc, hvan t hge]
  · have hnot : t ∉ Ioc (0 : ℝ) R := fun hmem ↦ htIoi hmem.1
    simp [htIoi, hnot]

/-- Fubini swap `∫ t in Ioi 0, ∫ x in 0..L, G t x = ∫ x in 0..L, ∫ t in 0..R, G t x` for
product-integrable `G` vanishing for `t ≥ R`. -/
theorem integral_Ioi_intervalIntegral_swap {L R : ℝ} (hL : 0 < L) (hR : 0 < R)
    {G : ℝ → ℝ → ℝ}
    (hGi : Integrable (Function.uncurry G)
      ((volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioc 0 L))))
    (hvan : ∀ t ≥ R, ∀ x ∈ Icc (0 : ℝ) L, G t x = 0) :
    ∫ t in Ioi (0 : ℝ), ∫ x in (0 : ℝ)..L, G t x =
      ∫ x in (0 : ℝ)..L, ∫ t in (0 : ℝ)..R, G t x := by
  have hvan_int : ∀ t ≥ R, ∫ x in (0 : ℝ)..L, G t x = 0 := fun t ht ↦ by
    have hcongr : ∫ x in (0 : ℝ)..L, G t x = ∫ _ in (0 : ℝ)..L, (0 : ℝ) :=
      intervalIntegral.integral_congr fun x hx ↦ hvan t ht x (uIcc_of_le hL.le ▸ hx)
    rw [hcongr, intervalIntegral.integral_zero]
  rw [setIntegral_Ioi_eq_intervalIntegral_of_vanish hR hvan_int,
    intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_of_le hL.le]
  have hL_eq : ∫ t in Ioc (0 : ℝ) R, ∫ x in (0 : ℝ)..L, G t x =
      ∫ p : ℝ × ℝ, Function.uncurry G p
        ∂((volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioc 0 L))) := by
    rw [MeasureTheory.integral_prod _ hGi]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only [Function.uncurry]
    rw [intervalIntegral.integral_of_le hL.le]
  have hR_eq : ∫ x in Ioc (0 : ℝ) L, ∫ t in (0 : ℝ)..R, G t x =
      ∫ p : ℝ × ℝ, Function.uncurry G p
        ∂((volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioc 0 L))) := by
    rw [MeasureTheory.integral_prod_symm _ hGi]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [Function.uncurry]
    rw [intervalIntegral.integral_of_le hR.le]
  rw [hL_eq, hR_eq]

/-- Product integrability on `Ioc 0 R ×ˢ Ioc 0 L` from continuity on `Icc 0 R ×ˢ Icc 0 L`. -/
theorem integrable_prod_of_continuousOn {L R : ℝ} (hL : 0 < L) (hR : 0 < R)
    {G : ℝ → ℝ → ℝ} (hGc : ContinuousOn (Function.uncurry G) (Icc 0 R ×ˢ Icc 0 L)) :
    Integrable (Function.uncurry G)
      ((volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioc 0 L))) := by
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) R)) := ⟨by simp⟩
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) L)) := ⟨by simp⟩
  obtain ⟨pM, _, hpM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(0, 0), ⟨⟨le_rfl, hR.le⟩, ⟨le_rfl, hL.le⟩⟩⟩ hGc.norm
  refine Integrable.of_bound ?_ ‖Function.uncurry G pM‖ ?_
  · have hm := (hGc.aestronglyMeasurable (μ := volume)
        (measurableSet_Icc.prod measurableSet_Icc)).mono_measure
      (Measure.restrict_mono (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self) le_rfl)
    rwa [Measure.prod_restrict]
  · rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    exact hpM ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩

end TestAndFubiniHelpers

section CosineModeWkp

/-- Pointwise `H²(0, L)` constructor and derivative/boundary specification for
`FourierSeries.intervalCosineMode 0 L n`. -/
theorem intervalCosineMode_wkp {L : ℝ} (hL : 0 < L) (n : ℕ) :
    ∃ w : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2,
      (TauCeti.Wkp.value 2 w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)]
        FourierSeries.intervalCosineMode 0 L n ∧
      (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w) : ℝ → ℝ) =ᵐ[
          volume.restrict (Ioo 0 L)]
        deriv (FourierSeries.intervalCosineMode 0 L n) ∧
      (fun x ↦ TauCeti.Wkp.iteratedGradient 1 w x 1) =ᵐ[volume.restrict (Ioo 0 L)]
        iteratedDeriv 2 (FourierSeries.intervalCosineMode 0 L n) ∧
      (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 w) : ℝ → ℝ) =ᵐ[
          volume.restrict (Ioo 0 L)]
        (fun x ↦ -(FourierSeries.intervalCosineWaveNumber 0 L n ^ 2) *
          FourierSeries.intervalCosineMode 0 L n x) ∧
      TauCeti.Wkp.derivIntervalRepresentativeL hL w ⟨0, left_mem_Icc.2 hL.le⟩ = 0 ∧
      TauCeti.Wkp.derivIntervalRepresentativeL hL w ⟨L, right_mem_Icc.2 hL.le⟩ = 0 := by
  have hc : ContDiff ℝ 2 (FourierSeries.intervalCosineMode 0 L n) :=
    FourierSeries.contDiff_intervalCosineMode 0 L n
  have hmem : ∀ g : ℝ → ℝ, Continuous g → MemLp g 2 (volume.restrict (Ioo (0 : ℝ) L)) :=
    fun g hg ↦ ContinuousOn.memLp_restrict_of_subset_isCompact hg.continuousOn isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self 2
  obtain ⟨w, hw0, hw1, hw2⟩ := TauCeti.Wkp.exists_two_of_contDiffOn hc.contDiffOn
    (hmem _ hc.continuous) (hmem _ (hc.continuous_deriv one_le_two))
    (hmem _ (hc.continuous_iteratedDeriv 2 le_rfl))
  let rep : C(Icc (0 : ℝ) L, ℝ) :=
    ⟨fun y : Icc (0 : ℝ) L ↦ deriv (FourierSeries.intervalCosineMode 0 L n) y.1,
      (hc.continuous_deriv one_le_two).continuousOn.domRestrict⟩
  have hrep_ae :
      (TauCeti.W1p.value (TauCeti.Wkp.derivW1pL 0 L 2 w) : ℝ → ℝ) =ᵐ[
          volume.restrict (Ioo 0 L)]
        fun t ↦ rep (projIcc (0 : ℝ) L hL.le t) := by
    rw [TauCeti.Wkp.value_derivW1pL]
    filter_upwards [hw1, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht, projIcc_of_mem hL.le (Ioo_subset_Icc_self htI)]
    rfl
  have hrep_eq :=
    (TauCeti.W1p.intervalRepresentativeL_eq_iff hL (TauCeti.Wkp.derivW1pL 0 L 2 w) rep).mpr hrep_ae
  refine ⟨w, hw0, hw1, hw2, ?_, ?_, ?_⟩
  · filter_upwards [TauCeti.Wkp.gradient_derivW1pL_ae w, hw2] with x hx1 hx2
    rw [hx1, hx2, FourierSeries.iteratedDeriv_two_intervalCosineMode]
  · rw [TauCeti.Wkp.derivIntervalRepresentativeL_def, hrep_eq]
    exact FourierSeries.deriv_intervalCosineMode_left 0 L n
  · rw [TauCeti.Wkp.derivIntervalRepresentativeL_def, hrep_eq]
    exact FourierSeries.deriv_intervalCosineMode_right hL.ne n

/-- Helper: on `(0, L)`, an `L²` function bounded a.e. by `√(2 / L) * c` has `L²` norm `≤ 2 * c`. -/
private lemma lp_norm_le_two_mul_of_ae_norm_le {F : Type*} [NormedAddCommGroup F]
    {L : ℝ} (hL : 0 < L) (f : Lp F 2 (volume.restrict (Ioo (0 : ℝ) L))) (c : ℝ) (hc : 0 ≤ c)
    (hbd : ∀ᵐ x ∂(volume.restrict (Ioo 0 L)), ‖f x‖ ≤ Real.sqrt (2 / L) * c) :
    ‖f‖ ≤ 2 * c := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) L)) := ⟨by simp⟩
  have hint : Integrable (fun x ↦ ‖f x‖ ^ 2) (volume.restrict (Ioo 0 L)) :=
    (Lp.memLp f).integrable_norm_pow two_ne_zero
  have hsq_le : ∫ x in Ioo (0 : ℝ) L, ‖f x‖ ^ 2 ≤ ∫ _ in Ioo (0 : ℝ) L, (2 / L) * c ^ 2 := by
    refine integral_mono_ae hint (integrableOn_const (by simp)) ?_
    filter_upwards [hbd] with x hx
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hx 2
    rwa [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  have hLmul : L * ((2 / L) * c ^ 2) = 2 * c ^ 2 := by field_simp [hL.ne']
  rw [Lp.integral_norm_sq_eq_norm_sq, MeasureTheory.integral_const, measureReal_def,
    Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hL.le,
    smul_eq_mul, hLmul] at hsq_le
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg c]) (by positivity)

/-- Uniform `H²(0, L)` Sobolev norm bound `‖w‖ ≤ 3 * (1 + λₙ²)` for any `w` representing
`FourierSeries.intervalCosineMode 0 L n`. -/
theorem intervalCosineMode_wkp_norm_le {L : ℝ} (hL : 0 < L) (n : ℕ)
    {w : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    (hw0 : (TauCeti.Wkp.value 2 w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)]
      FourierSeries.intervalCosineMode 0 L n)
    (hw1 : (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo 0 L)]
      deriv (FourierSeries.intervalCosineMode 0 L n))
    (hw2 : (fun x ↦ TauCeti.Wkp.iteratedGradient 1 w x 1) =ᵐ[volume.restrict (Ioo 0 L)]
      iteratedDeriv 2 (FourierSeries.intervalCosineMode 0 L n)) :
    ‖w‖ ≤ 3 * (1 + FourierSeries.intervalCosineWaveNumber 0 L n ^ 2) := by
  let lam := FourierSeries.intervalCosineWaveNumber 0 L n
  have hlam_nn : 0 ≤ lam := FourierSeries.intervalCosineWaveNumber_nonneg hL n
  have hnorm0 : ‖TauCeti.Wkp.value 2 w‖ ≤ 2 := by
    refine (lp_norm_le_two_mul_of_ae_norm_le hL (TauCeti.Wkp.value 2 w) 1 zero_le_one ?_).trans_eq
      (mul_one 2)
    filter_upwards [hw0] with x hx
    rw [hx, Real.norm_eq_abs, mul_one]
    simpa [sub_zero] using FourierSeries.abs_intervalCosineMode_le hL n x
  have hnorm1 : ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w)‖ ≤ 2 * lam := by
    refine lp_norm_le_two_mul_of_ae_norm_le hL
      (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w)) lam hlam_nn ?_
    filter_upwards [hw1] with x hx
    rw [hx, FourierSeries.deriv_intervalCosineMode, Real.norm_eq_abs]
    by_cases hn : n = 0
    · subst hn; simp [lam, FourierSeries.intervalCosineWaveNumber_zero]
    · simp only [hn, ↓reduceIte, sub_zero, abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [abs_of_nonneg (FourierSeries.intervalCosineWaveNumber_nonneg hL n)]
      exact mul_le_of_le_one_right
        (mul_nonneg (Real.sqrt_nonneg _) (FourierSeries.intervalCosineWaveNumber_nonneg hL n))
        (Real.abs_sin_le_one _)
  have hnorm2 : ‖TauCeti.Wkp.iteratedGradient 1 w‖ ≤ 2 * lam ^ 2 := by
    refine lp_norm_le_two_mul_of_ae_norm_le hL
      (TauCeti.Wkp.iteratedGradient 1 w) (lam ^ 2) (sq_nonneg _) ?_
    filter_upwards [hw2] with x hx
    have hop : ‖TauCeti.Wkp.iteratedGradient 1 w x‖ ≤ |TauCeti.Wkp.iteratedGradient 1 w x 1| := by
      refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v ↦ ?_
      have hsmul : TauCeti.Wkp.iteratedGradient 1 w x v =
          v * TauCeti.Wkp.iteratedGradient 1 w x 1 := by
        simpa only [smul_eq_mul, mul_one] using
          map_smul (TauCeti.Wkp.iteratedGradient 1 w x) v (1 : ℝ)
      rw [hsmul, Real.norm_eq_abs, abs_mul, mul_comm, ← Real.norm_eq_abs v]
    have h2 : |TauCeti.Wkp.iteratedGradient 1 w x 1| ≤ Real.sqrt (2 / L) * lam ^ 2 := by
      rw [hx, FourierSeries.iteratedDeriv_two_intervalCosineMode, abs_mul, abs_neg,
        abs_of_nonneg (sq_nonneg _), mul_comm]
      exact mul_le_mul_of_nonneg_right
        (by simpa [sub_zero] using FourierSeries.abs_intervalCosineMode_le hL n x) (sq_nonneg _)
    exact hop.trans h2
  have hsum : ‖w‖ ≤ TauCeti.Wkp.sumNormTwo w := TauCeti.Wkp.norm_le_sumNormTwo w
  rw [TauCeti.Wkp.sumNormTwo_def] at hsum
  nlinarith [sq_nonneg (lam - 1)]

end CosineModeWkp

section SeparatedModeWeakPDE

/-- Twofold spatial integration by parts against `eₙ''`: for `ψ ∈ C^∞` with
`ψ'(0) = ψ'(L) = 0`, `∫₀ᴸ (-λₙ² eₙ(x)) ψ''(x) dx = λₙ⁴ ∫₀ᴸ eₙ(x) ψ(x) dx`. -/
theorem integral_mode_secondDeriv_mul_iteratedDeriv_two {L : ℝ} (hL : 0 < L) (n : ℕ)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hbc0 : deriv ψ 0 = 0) (hbcL : deriv ψ L = 0) :
    ∫ x in (0 : ℝ)..L,
        (-(FourierSeries.intervalCosineWaveNumber 0 L n ^ 2) *
          FourierSeries.intervalCosineMode 0 L n x) * iteratedDeriv 2 ψ x =
      FourierSeries.intervalCosineWaveNumber 0 L n ^ 4 *
        ∫ x in (0 : ℝ)..L, FourierSeries.intervalCosineMode 0 L n x * ψ x := by
  let e := FourierSeries.intervalCosineMode 0 L n
  have he : ContDiff ℝ ∞ e := FourierSeries.contDiff_intervalCosineMode 0 L n
  have h2_fun : iteratedDeriv 2 e =
      fun x ↦ -(FourierSeries.intervalCosineWaveNumber 0 L n ^ 2) * e x :=
    funext (FourierSeries.iteratedDeriv_two_intervalCosineMode 0 L n)
  have h3_fun : iteratedDeriv 3 e =
      fun x ↦ -(FourierSeries.intervalCosineWaveNumber 0 L n ^ 2) * deriv e x :=
    funext (iteratedDeriv_three_intervalCosineMode 0 L n)
  have hde_cd : ContDiff ℝ ∞ (deriv e) := FourierSeries.contDiff_deriv_intervalCosineMode 0 L n
  have hibp1 : ∫ x in (0 : ℝ)..L, iteratedDeriv 2 e x * deriv (deriv ψ) x =
      -(∫ x in (0 : ℝ)..L, iteratedDeriv 3 e x * deriv ψ x) := by
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (0 : ℝ)) (b := L)
      (u := iteratedDeriv 2 e) (v := deriv ψ)
      (u' := iteratedDeriv 3 e) (v' := deriv (deriv ψ))
      (fun x _ ↦ by
        rw [h2_fun, h3_fun]
        exact ((he.differentiable (by simp) x).hasDerivAt).const_mul _)
      (fun x _ ↦ (((contDiff_infty_iff_deriv.mp hψ).2).differentiable (by simp) x).hasDerivAt)
      ((he.continuous_iteratedDeriv 3 (by simp)).intervalIntegrable _ _)
      ((((contDiff_infty_iff_deriv.mp hψ).2).continuous_deriv (by simp)).intervalIntegrable _ _)
    rw [hbc0, hbcL, mul_zero, mul_zero, sub_self, zero_sub] at h1
    exact h1
  have hibp2 : ∫ x in (0 : ℝ)..L, iteratedDeriv 3 e x * deriv ψ x =
      -(∫ x in (0 : ℝ)..L, iteratedDeriv 4 e x * ψ x) := by
    have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (0 : ℝ)) (b := L)
      (u := iteratedDeriv 3 e) (v := ψ)
      (u' := iteratedDeriv 4 e) (v' := deriv ψ)
      (fun x _ ↦ by
        rw [h3_fun, FourierSeries.iteratedDeriv_four_intervalCosineMode]
        have hd : HasDerivAt (deriv e) (iteratedDeriv 2 e x) x := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
          exact (hde_cd.differentiable (by simp) x).hasDerivAt
        convert hd.const_mul (-(FourierSeries.intervalCosineWaveNumber 0 L n ^ 2)) using 1
        rw [FourierSeries.iteratedDeriv_two_intervalCosineMode]
        ring)
      (fun x _ ↦ (hψ.differentiable (by simp) x).hasDerivAt)
      ((he.continuous_iteratedDeriv 4 (by simp)).intervalIntegrable _ _)
      ((hψ.continuous_deriv (by simp)).intervalIntegrable _ _)
    rw [iteratedDeriv_three_intervalCosineMode_left,
      iteratedDeriv_three_intervalCosineMode_right hL.ne, zero_mul, zero_mul, sub_self, zero_sub]
      at h2
    exact h2
  have hcongr : ∫ x in (0 : ℝ)..L,
      (-(FourierSeries.intervalCosineWaveNumber 0 L n ^ 2) * e x) * iteratedDeriv 2 ψ x =
      ∫ x in (0 : ℝ)..L, iteratedDeriv 2 e x * deriv (deriv ψ) x := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hψ2 : iteratedDeriv 2 ψ x = deriv (deriv ψ) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [h2_fun, hψ2]
  have h4 : ∫ x in (0 : ℝ)..L, iteratedDeriv 4 e x * ψ x =
      FourierSeries.intervalCosineWaveNumber 0 L n ^ 4 * ∫ x in (0 : ℝ)..L, e x * ψ x := by
    have hcongr4 : ∫ x in (0 : ℝ)..L, iteratedDeriv 4 e x * ψ x =
        ∫ x in (0 : ℝ)..L, FourierSeries.intervalCosineWaveNumber 0 L n ^ 4 * (e x * ψ x) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [FourierSeries.iteratedDeriv_four_intervalCosineMode]
      ring
    rw [hcongr4, intervalIntegral.integral_const_mul]
  rw [hcongr, hibp1, hibp2, neg_neg, h4]

/-- Space-time weak PDE integral identity over `(0, R) × (0, L)` for a single classical `C^2`
mode `a(t) eₙ(x)` satisfying `a'' + κ₁² λₙ⁴ a + h_a = 0`, whenever `φ` and its time derivatives
vanish for `t ≥ R`. -/
theorem separated_mode_integral_eq {L κ₁ : ℝ} (hL : 0 < L) (n : ℕ)
    {a h_a : ℝ → ℝ} (ha : ContDiff ℝ 2 a) (hh_a : Continuous h_a)
    (hode : ∀ t : ℝ, iteratedDeriv 2 a t +
      κ₁ ^ 2 * FourierSeries.intervalCosineWaveNumber 0 L n ^ 4 * a t + h_a t = 0)
    (w : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2)
    (hw_grad : (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 w) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo 0 L)]
      (fun x ↦ -(FourierSeries.intervalCosineWaveNumber 0 L n ^ 2) *
        FourierSeries.intervalCosineMode 0 L n x))
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hbc : ∀ t : ℝ, deriv (fun x ↦ φ (t, x)) 0 = 0 ∧ deriv (fun x ↦ φ (t, x)) L = 0)
    {R : ℝ} (hR : 0 < R)
    (hvan : ∀ t ≥ R, ∀ x : ℝ,
      φ (t, x) = 0 ∧ deriv (fun s ↦ φ (s, x)) t = 0 ∧
        iteratedDeriv 2 (fun s ↦ φ (s, x)) t = 0) :
    ∫ t in Ioi (0 : ℝ), ∫ x in (0 : ℝ)..L,
      (a t * FourierSeries.intervalCosineMode 0 L n x * iteratedDeriv 2 (fun s ↦ φ (s, x)) t +
        κ₁ ^ 2 * TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (a t • w)) x *
          iteratedDeriv 2 (fun y ↦ φ (t, y)) x +
        (h_a t * FourierSeries.intervalCosineMode 0 L n x) * φ (t, x)) =
      (∫ x in (0 : ℝ)..L, (deriv a 0 * FourierSeries.intervalCosineMode 0 L n x) * φ (0, x)) -
      (∫ x in (0 : ℝ)..L,
        (a 0 * FourierSeries.intervalCosineMode 0 L n x) * deriv (fun s ↦ φ (s, x)) 0) := by
  let e := FourierSeries.intervalCosineMode 0 L n
  change ∫ t in Ioi (0 : ℝ), ∫ x in (0 : ℝ)..L,
      (a t * e x * iteratedDeriv 2 (fun s ↦ φ (s, x)) t +
        κ₁ ^ 2 * TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (a t • w)) x *
          iteratedDeriv 2 (fun y ↦ φ (t, y)) x +
        (h_a t * e x) * φ (t, x)) =
      (∫ x in (0 : ℝ)..L, (deriv a 0 * e x) * φ (0, x)) -
      (∫ x in (0 : ℝ)..L, (a 0 * e x) * deriv (fun s ↦ φ (s, x)) 0)
  obtain ⟨hd1_c, hd2t_c, hd2x_c⟩ := continuous_partial_time_derivs hφ
  have hspatial_t : ∀ t : ℝ, ∫ x in (0 : ℝ)..L,
      (a t * e x * iteratedDeriv 2 (fun s ↦ φ (s, x)) t +
        κ₁ ^ 2 * TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (a t • w)) x *
          iteratedDeriv 2 (fun y ↦ φ (t, y)) x +
        (h_a t * e x) * φ (t, x)) =
      ∫ x in (0 : ℝ)..L,
        (a t * e x * iteratedDeriv 2 (fun s ↦ φ (s, x)) t +
          (κ₁ ^ 2 * FourierSeries.intervalCosineWaveNumber 0 L n ^ 4 * a t + h_a t) * e x *
            φ (t, x)) := by
    intro t
    have hae_grad : (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (a t • w)) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo 0 L)]
        fun x ↦ a t * (-(FourierSeries.intervalCosineWaveNumber 0 L n ^ 2) * e x) := by
      have hm := map_smul (TauCeti.W1p.gradientL (mu := volume) (Omega := ⟨Ioo 0 L, isOpen_Ioo⟩)
        (p := 2)) (a t) (TauCeti.Wkp.derivW1pL 0 L 2 w)
      have hdm := map_smul (TauCeti.Wkp.derivW1pL 0 L 2) (a t) w
      rw [TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradientL_apply] at hm
      filter_upwards [Lp.coeFn_smul (a t) (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 w)),
        hw_grad] with x hsmul hg
      rw [hdm, hm, hsmul, Pi.smul_apply, smul_eq_mul, hg]
    have hcont_t : ContDiff ℝ ∞ (fun y ↦ φ (t, y)) :=
      hφ.comp (contDiff_const.prodMk contDiff_id)
    have hi1 : IntervalIntegrable
        (fun x ↦ a t * e x * iteratedDeriv 2 (fun s ↦ φ (s, x)) t) volume 0 L :=
      ((continuous_const.mul (FourierSeries.continuous_intervalCosineMode 0 L n)).mul
        (hd2t_c.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun x ↦ κ₁ ^ 2 * TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (a t • w)) x *
          iteratedDeriv 2 (fun y ↦ φ (t, y)) x) volume 0 L := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le]
      have hcongr : (fun x ↦ κ₁ ^ 2 *
          TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (a t • w)) x *
            iteratedDeriv 2 (fun y ↦ φ (t, y)) x) =ᵐ[volume.restrict (Ioo 0 L)]
          fun x ↦ κ₁ ^ 2 * (a t * (-(FourierSeries.intervalCosineWaveNumber 0 L n ^ 2) * e x)) *
            iteratedDeriv 2 (fun y ↦ φ (t, y)) x := by
        filter_upwards [hae_grad] with x hx
        rw [hx]
      have h1 : Continuous fun x ↦
          κ₁ ^ 2 * (a t * (-(FourierSeries.intervalCosineWaveNumber 0 L n ^ 2) * e x)) :=
        continuous_const.mul (continuous_const.mul (continuous_const.mul
          (FourierSeries.continuous_intervalCosineMode 0 L n)))
      have h2 : Continuous fun x ↦ iteratedDeriv 2 (fun y ↦ φ (t, y)) x :=
        hcont_t.continuous_iteratedDeriv 2 (by simp)
      have hc : Continuous fun x ↦
          κ₁ ^ 2 * (a t * (-(FourierSeries.intervalCosineWaveNumber 0 L n ^ 2) * e x)) *
            iteratedDeriv 2 (fun y ↦ φ (t, y)) x := h1.mul h2
      have hi2_rhs : IntegrableOn
          (fun x ↦ κ₁ ^ 2 * (a t * (-(FourierSeries.intervalCosineWaveNumber 0 L n ^ 2) * e x)) *
            iteratedDeriv 2 (fun y ↦ φ (t, y)) x) (Ioo 0 L) volume :=
        hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      exact hi2_rhs.congr hcongr.symm
    have hi3 : IntervalIntegrable (fun x ↦ (h_a t * e x) * φ (t, x)) volume 0 L :=
      ((continuous_const.mul (FourierSeries.continuous_intervalCosineMode 0 L n)).mul
        (hφ.continuous.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
    have hi_rhs : IntervalIntegrable
        (fun x ↦ (κ₁ ^ 2 * FourierSeries.intervalCosineWaveNumber 0 L n ^ 4 * a t + h_a t) * e x *
          φ (t, x)) volume 0 L :=
      ((continuous_const.mul (FourierSeries.continuous_intervalCosineMode 0 L n)).mul
        (hφ.continuous.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
    have hibp := integral_mode_secondDeriv_mul_iteratedDeriv_two hL n hcont_t (hbc t).1 (hbc t).2
    have hterm2 : ∫ x in (0 : ℝ)..L,
        κ₁ ^ 2 * TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (a t • w)) x *
          iteratedDeriv 2 (fun y ↦ φ (t, y)) x =
        κ₁ ^ 2 * FourierSeries.intervalCosineWaveNumber 0 L n ^ 4 * a t *
          ∫ x in (0 : ℝ)..L, e x * φ (t, x) := by
      have hae_int : ∫ x in (0 : ℝ)..L,
          κ₁ ^ 2 * TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (a t • w)) x *
            iteratedDeriv 2 (fun y ↦ φ (t, y)) x =
          ∫ x in (0 : ℝ)..L, (κ₁ ^ 2 * a t) *
            ((-(FourierSeries.intervalCosineWaveNumber 0 L n ^ 2) * e x) *
              iteratedDeriv 2 (fun y ↦ φ (t, y)) x) := by
        rw [intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        refine integral_congr_ae ?_
        filter_upwards [hae_grad] with x hx
        rw [hx]
        ring
      rw [hae_int, intervalIntegral.integral_const_mul, hibp]
      ring
    have hterm3 : ∫ x in (0 : ℝ)..L, (h_a t * e x) * φ (t, x) =
        h_a t * ∫ x in (0 : ℝ)..L, e x * φ (t, x) := by
      have hcongr : ∫ x in (0 : ℝ)..L, (h_a t * e x) * φ (t, x) =
          ∫ x in (0 : ℝ)..L, h_a t * (e x * φ (t, x)) := by
        refine intervalIntegral.integral_congr fun x _ ↦ by ring
      rw [hcongr, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_add hi1 hi_rhs, hterm2, hterm3]
    have hrhs3 : ∫ x in (0 : ℝ)..L,
        (κ₁ ^ 2 * FourierSeries.intervalCosineWaveNumber 0 L n ^ 4 * a t + h_a t) * e x *
          φ (t, x) =
        (κ₁ ^ 2 * FourierSeries.intervalCosineWaveNumber 0 L n ^ 4 * a t + h_a t) *
          ∫ x in (0 : ℝ)..L, e x * φ (t, x) := by
      have hcongr : ∫ x in (0 : ℝ)..L,
          (κ₁ ^ 2 * FourierSeries.intervalCosineWaveNumber 0 L n ^ 4 * a t + h_a t) * e x *
              φ (t, x) =
          ∫ x in (0 : ℝ)..L,
            (κ₁ ^ 2 * FourierSeries.intervalCosineWaveNumber 0 L n ^ 4 * a t + h_a t) *
              (e x * φ (t, x)) := by
        refine intervalIntegral.integral_congr fun x _ ↦ by ring
      rw [hcongr, intervalIntegral.integral_const_mul]
    rw [hrhs3]
    ring
  simp_rw [hspatial_t]
  let G : ℝ → ℝ → ℝ := fun t x ↦
    a t * e x * iteratedDeriv 2 (fun s ↦ φ (s, x)) t +
      (κ₁ ^ 2 * FourierSeries.intervalCosineWaveNumber 0 L n ^ 4 * a t + h_a t) * e x * φ (t, x)
  have hGc : Continuous (Function.uncurry G) := by
    have hc1 : Continuous (fun p : ℝ × ℝ ↦
        a p.1 * e p.2 * iteratedDeriv 2 (fun s ↦ φ (s, p.2)) p.1) :=
      ((ha.continuous.comp continuous_fst).mul
        ((FourierSeries.continuous_intervalCosineMode 0 L n).comp continuous_snd)).mul hd2t_c
    have hc2 : Continuous (fun p : ℝ × ℝ ↦
        (κ₁ ^ 2 * FourierSeries.intervalCosineWaveNumber 0 L n ^ 4 * a p.1 + h_a p.1) *
          e p.2 * φ p) :=
      ((((continuous_const.mul (ha.continuous.comp continuous_fst)).add
        (hh_a.comp continuous_fst))).mul
        ((FourierSeries.continuous_intervalCosineMode 0 L n).comp continuous_snd)).mul hφ.continuous
    exact hc1.add hc2
  have hvan_G : ∀ t ≥ R, ∀ x ∈ Icc (0 : ℝ) L, G t x = 0 := fun t ht x _ ↦ by
    obtain ⟨h0, _, h2⟩ := hvan t ht x
    simp [G, h0, h2]
  rw [integral_Ioi_intervalIntegral_swap hL hR
    (integrable_prod_of_continuousOn hL hR hGc.continuousOn) hvan_G]
  have htime : ∀ x ∈ Icc (0 : ℝ) L, ∫ t in (0 : ℝ)..R, G t x =
      (deriv a 0 * e x) * φ (0, x) - (a 0 * e x) * deriv (fun s ↦ φ (s, x)) 0 := by
    intro x _
    let φx : ℝ → ℝ := fun s ↦ φ (s, x)
    have hφx : ContDiff ℝ ∞ φx := hφ.comp (contDiff_id.prodMk contDiff_const)
    have hR_van := hvan R le_rfl x
    have hibp1 : ∫ t in (0 : ℝ)..R, (a t * e x) * deriv (deriv φx) t =
        -(a 0 * e x * deriv φx 0) -
          ∫ t in (0 : ℝ)..R, (deriv a t * e x) * deriv φx t := by
      have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (a := (0 : ℝ)) (b := R)
        (u := fun t ↦ a t * e x) (v := deriv φx)
        (u' := fun t ↦ deriv a t * e x) (v' := deriv (deriv φx))
        (fun t _ ↦ ((ha.differentiable (by simp) t).hasDerivAt).mul_const (e x))
        (fun t _ ↦ (((contDiff_infty_iff_deriv.mp hφx).2).differentiable (by simp) t).hasDerivAt)
        (((ha.continuous_deriv one_le_two).mul continuous_const).intervalIntegrable _ _)
        ((((contDiff_infty_iff_deriv.mp hφx).2).continuous_deriv (by simp)).intervalIntegrable _ _)
      rw [hR_van.2.1, mul_zero, zero_sub] at h1
      exact h1
    have hibp2 : ∫ t in (0 : ℝ)..R, (deriv a t * e x) * deriv φx t =
        -(deriv a 0 * e x * φx 0) -
          ∫ t in (0 : ℝ)..R, (iteratedDeriv 2 a t * e x) * φx t := by
      have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (a := (0 : ℝ)) (b := R)
        (u := fun t ↦ deriv a t * e x) (v := φx)
        (u' := fun t ↦ iteratedDeriv 2 a t * e x) (v' := deriv φx)
        (fun t _ ↦ by
          have hd : HasDerivAt (deriv a) (iteratedDeriv 2 a t) t := by
            rw [iteratedDeriv_succ, iteratedDeriv_one]
            exact (ha.differentiable_deriv_two t).hasDerivAt
          exact hd.mul_const (e x))
        (fun t _ ↦ (hφx.differentiable (by simp) t).hasDerivAt)
        (((ha.continuous_iteratedDeriv 2 le_rfl).mul continuous_const).intervalIntegrable _ _)
        ((hφx.continuous_deriv (by simp)).intervalIntegrable _ _)
      rw [show φx R = 0 from hR_van.1, mul_zero, zero_sub] at h2
      exact h2
    have hsplit : ∫ t in (0 : ℝ)..R, G t x =
        (∫ t in (0 : ℝ)..R, (a t * e x) * deriv (deriv φx) t) +
          ∫ t in (0 : ℝ)..R,
            (κ₁ ^ 2 * FourierSeries.intervalCosineWaveNumber 0 L n ^ 4 * a t + h_a t) * e x *
                φx t := by
      have hcongr1 : ∫ t in (0 : ℝ)..R, a t * e x * iteratedDeriv 2 φx t =
          ∫ t in (0 : ℝ)..R, (a t * e x) * deriv (deriv φx) t := by
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hi1 : IntervalIntegrable (fun t ↦ a t * e x * iteratedDeriv 2 φx t) volume 0 R :=
        ((ha.continuous.mul continuous_const).mul
          ((hd2t_c.comp (continuous_id.prodMk continuous_const)))).intervalIntegrable _ _
      have hi2 : IntervalIntegrable
          (fun t ↦ (κ₁ ^ 2 * FourierSeries.intervalCosineWaveNumber 0 L n ^ 4 * a t + h_a t) *
            e x * φx t) volume 0 R :=
        ((((continuous_const.mul ha.continuous).add hh_a).mul continuous_const).mul
          hφx.continuous).intervalIntegrable _ _
      rw [← hcongr1, ← intervalIntegral.integral_add hi1 hi2]
    have hcancel : (∫ t in (0 : ℝ)..R, (iteratedDeriv 2 a t * e x) * φx t) +
        ∫ t in (0 : ℝ)..R,
          (κ₁ ^ 2 * FourierSeries.intervalCosineWaveNumber 0 L n ^ 4 * a t + h_a t) * e x * φx t =
              0 := by
      have hi1 : IntervalIntegrable (fun t ↦ (iteratedDeriv 2 a t * e x) * φx t) volume 0 R :=
        (((ha.continuous_iteratedDeriv 2 le_rfl).mul continuous_const).mul
          hφx.continuous).intervalIntegrable _ _
      have hi2 : IntervalIntegrable
          (fun t ↦ (κ₁ ^ 2 * FourierSeries.intervalCosineWaveNumber 0 L n ^ 4 * a t + h_a t) *
            e x * φx t) volume 0 R :=
        ((((continuous_const.mul ha.continuous).add hh_a).mul continuous_const).mul
          hφx.continuous).intervalIntegrable _ _
      rw [← intervalIntegral.integral_add hi1 hi2]
      have hzero : ∫ t in (0 : ℝ)..R,
          ((iteratedDeriv 2 a t * e x) * φx t +
            (κ₁ ^ 2 * FourierSeries.intervalCosineWaveNumber 0 L n ^ 4 * a t + h_a t) * e x *
                φx t) =
          ∫ _ in (0 : ℝ)..R, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        have hode_t := hode t
        calc
          (iteratedDeriv 2 a t * e x) * φx t +
              (κ₁ ^ 2 * FourierSeries.intervalCosineWaveNumber 0 L n ^ 4 * a t + h_a t) * e x * φx t
              = (iteratedDeriv 2 a t +
                  κ₁ ^ 2 * FourierSeries.intervalCosineWaveNumber 0 L n ^ 4 * a t + h_a t) *
                  (e x * φx t) := by ring
          _ = 0 := by rw [hode_t, zero_mul]
      rw [hzero, intervalIntegral.integral_zero]
    rw [hsplit, hibp1, hibp2]
    linarith
  have hcongr_x : ∫ x in (0 : ℝ)..L, ∫ t in (0 : ℝ)..R, G t x =
      ∫ x in (0 : ℝ)..L, ((deriv a 0 * e x) * φ (0, x) -
        (a 0 * e x) * deriv (fun s ↦ φ (s, x)) 0) :=
    intervalIntegral.integral_congr fun x hx ↦ htime x (uIcc_of_le hL.le ▸ hx)
  have hi_init1 : IntervalIntegrable (fun x ↦ (deriv a 0 * e x) * φ (0, x)) volume 0 L :=
    ((continuous_const.mul (FourierSeries.continuous_intervalCosineMode 0 L n)).mul
      (hφ.continuous.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
  have hi_init0 : IntervalIntegrable
      (fun x ↦ (a 0 * e x) * deriv (fun s ↦ φ (s, x)) 0) volume 0 L :=
    ((continuous_const.mul (FourierSeries.continuous_intervalCosineMode 0 L n)).mul
      (hd1_c.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
  rw [hcongr_x, intervalIntegral.integral_sub hi_init1 hi_init0]

/-- Weak PDE identity for any classical `C^2` single-mode trajectory
`u(t, x) = a(t) eₙ(x)` satisfying `a'' + κ₁² λₙ⁴ a + h_a = 0` on `(0, ∞)`. -/
theorem separated_mode_weak_eq {L κ₁ : ℝ} (hL : 0 < L) (n : ℕ)
    {a h_a : ℝ → ℝ} (ha : ContDiff ℝ 2 a) (hh_a : Continuous h_a)
    (hode : ∀ t : ℝ, iteratedDeriv 2 a t +
      κ₁ ^ 2 * FourierSeries.intervalCosineWaveNumber 0 L n ^ 4 * a t + h_a t = 0)
    (w : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2)
    (hw_grad : (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 w) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo 0 L)]
      (fun x ↦ -(FourierSeries.intervalCosineWaveNumber 0 L n ^ 2) *
        FourierSeries.intervalCosineMode 0 L n x))
    {v₀w : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    (hv₀ : (TauCeti.Wkp.value 2 v₀w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ a 0 * FourierSeries.intervalCosineMode 0 L n x)
    {v₁w : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    (hv₁ : (v₁w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ deriv a 0 * FourierSeries.intervalCosineMode 0 L n x)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hbc : ∀ t : ℝ, deriv (fun x ↦ φ (t, x)) 0 = 0 ∧ deriv (fun x ↦ φ (t, x)) L = 0) :
    (∫ t in Ioi (0 : ℝ), ∫ x in (0 : ℝ)..L,
      (a t * FourierSeries.intervalCosineMode 0 L n x * iteratedDeriv 2 (fun s ↦ φ (s, x)) t +
        κ₁ ^ 2 * TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (a t • w)) x *
          iteratedDeriv 2 (fun y ↦ φ (t, y)) x +
        (h_a t * FourierSeries.intervalCosineMode 0 L n x) * φ (t, x))) -
      (∫ x in (0 : ℝ)..L, v₁w x * φ (0, x)) +
      (∫ x in (0 : ℝ)..L, TauCeti.Wkp.value 2 v₀w x * deriv (fun s ↦ φ (s, x)) 0) = 0 := by
  let e := FourierSeries.intervalCosineMode 0 L n
  change (∫ t in Ioi (0 : ℝ), ∫ x in (0 : ℝ)..L,
      (a t * e x * iteratedDeriv 2 (fun s ↦ φ (s, x)) t +
        κ₁ ^ 2 * TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (a t • w)) x *
          iteratedDeriv 2 (fun y ↦ φ (t, y)) x +
        (h_a t * e x) * φ (t, x))) -
      (∫ x in (0 : ℝ)..L, v₁w x * φ (0, x)) +
      (∫ x in (0 : ℝ)..L, TauCeti.Wkp.value 2 v₀w x * deriv (fun s ↦ φ (s, x)) 0) = 0
  obtain ⟨R, hR, hvan⟩ := hasCompactSupport_time_cutoff hφc
  have hint := separated_mode_integral_eq hL n ha hh_a hode w hw_grad hφ hbc hR hvan
  have hinit1 : ∫ x in (0 : ℝ)..L, v₁w x * φ (0, x) =
      ∫ x in (0 : ℝ)..L, (deriv a 0 * e x) * φ (0, x) := by
    rw [intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hv₁] with x hx
    rw [hx]
  have hinit0 : ∫ x in (0 : ℝ)..L, TauCeti.Wkp.value 2 v₀w x * deriv (fun s ↦ φ (s, x)) 0 =
      ∫ x in (0 : ℝ)..L, (a 0 * e x) * deriv (fun s ↦ φ (s, x)) 0 := by
    rw [intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hv₀] with x hx
    rw [hx]
  rw [hint, hinit1, hinit0]
  ring

end SeparatedModeWeakPDE

end Papers.arxiv_2011_05246

end
