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
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2011_05246.SeparatedModes
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Lacunary Detached Dissipative Solution on `(0, π)`

This module constructs the concrete lacunary globally detached dissipative weak solution
`lacU(t, x) = 10 + ∑_{k=0}^∞ 2^{-9(k+1)} sin(2^{8(k+1)} t) e_{16^{k+1}}(x)` on `(0, π)` with
`κ₁ = 1, κ₂ = 1`, verifying every regularity, boundary, weak-PDE, Filippov-inclusion, and
energy-preservation condition of `Papers.arxiv_2011_05246.IsDissipativeSolution`, and computing
its Fourier
cosine modes `modeCoeff π lacU (16^{k+1}) t`.

## Main declarations

* `Papers.arxiv_2011_05246.lacIdx`, `Papers.arxiv_2011_05246.lacAmp`,
  `Papers.arxiv_2011_05246.lacFreq`, `Papers.arxiv_2011_05246.lacU`.
* `Papers.arxiv_2011_05246.lacU_one_lt_abs`, `Papers.arxiv_2011_05246.lacU_modeCoeff_eq`,
  `Papers.arxiv_2011_05246.lac_isDissipativeSolution_witness`.

## Source correspondence

In `Scale_coupling-fin.tex`:
* Auxiliary witness construction supporting `\label{cor:1}` decay analysis in `Errata`.

## Formalization Notes

None (supporting construction for the `\label{cor:1}` counterexample).
-/

public section

noncomputable section

namespace Papers.arxiv_2011_05246

open MeasureTheory Set Filter intervalIntegral FourierSeries
open scoped Real Interval RealInnerProductSpace ContDiff Topology

section LacunaryParameters

/-- Lacunary mode index `16^{k+1}` for `k : ℕ`. -/
def lacIdx (k : ℕ) : ℕ := 16 ^ (k + 1)

theorem lacIdx_def (k : ℕ) : lacIdx k = 16 ^ (k + 1) := (rfl)

/-- Strict monotonicity of `lacIdx`. -/
theorem lacIdx_strictMono : StrictMono lacIdx := fun _ _ h ↦
  Nat.pow_lt_pow_right (by norm_num) (Nat.succ_lt_succ h)

/-- Lower bound `k < lacIdx k`. -/
theorem lt_lacIdx (k : ℕ) : k < lacIdx k := by
  induction k with
  | zero => norm_num [lacIdx]
  | succ k ih =>
    have hpow : lacIdx (k + 1) = 16 * lacIdx k := by simp [lacIdx, pow_succ]; ring
    omega

/-- Lower bound `1 < lacIdx k`. -/
theorem one_lt_lacIdx (k : ℕ) : 1 < lacIdx k :=
  lt_of_lt_of_le (by norm_num : 1 < 16 ^ 1)
    (Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos k))

/-- Lacunary amplitude `2^{-9(k+1)}` for `k : ℕ`. -/
def lacAmp (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (9 * (k + 1))

theorem lacAmp_def (k : ℕ) : lacAmp k = (1 / 2 : ℝ) ^ (9 * (k + 1)) := (rfl)

/-- Lacunary detached frequency `2^{8(k+1)}` for `k : ℕ` on `(0, π)` with `κ₁ = 1`. -/
def lacFreq (k : ℕ) : ℝ := (2 : ℝ) ^ (8 * (k + 1))

theorem lacFreq_def (k : ℕ) : lacFreq k = (2 : ℝ) ^ (8 * (k + 1)) := (rfl)

private def lacTimeCoeff (k : ℕ) (t : ℝ) : ℝ := lacAmp k * Real.sin (lacFreq k * t)

private def lacTimeVel (k : ℕ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) ^ (k + 1) * Real.cos (lacFreq k * t)

/-- Strict positivity of `lacAmp k`. -/
theorem lacAmp_pos (k : ℕ) : 0 < lacAmp k := by dsimp only [lacAmp]; positivity

/-- Strict positivity of `lacFreq k`. -/
theorem lacFreq_pos (k : ℕ) : 0 < lacFreq k := by dsimp only [lacFreq]; positivity

private lemma continuous_lacTimeCoeff (k : ℕ) : Continuous (lacTimeCoeff k) := by
  unfold lacTimeCoeff; fun_prop

private lemma continuous_lacTimeVel (k : ℕ) : Continuous (lacTimeVel k) := by
  unfold lacTimeVel; fun_prop

private lemma hasSum_half_succ : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) 1 := by
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 2)
  convert hg using 1
  · ext k; ring
  · norm_num

/-- Geometric sum `∑_{k=0}^∞ (1 / 4)^{k+1} = 1 / 3`. -/
theorem hasSum_quarter_succ : HasSum (fun k : ℕ ↦ (1 / 4 : ℝ) ^ (k + 1)) (1 / 3) := by
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1)).mul_left (1 / 4)
  convert hg using 1
  · ext k; ring
  · norm_num

private lemma hasSum_half_succ_shift (N : ℕ) :
    HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + N + 1)) ((1 / 2 : ℝ) ^ N) := by
  simpa only [mul_one, show ∀ k : ℕ, (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ (k + 1) =
    (1 / 2 : ℝ) ^ (k + N + 1) from fun k ↦ by ring] using
    hasSum_half_succ.mul_left ((1 / 2 : ℝ) ^ N)

private lemma waveNumber_lacIdx_eq (k : ℕ) :
    intervalCosineWaveNumber 0 π (lacIdx k) = (2 : ℝ) ^ (4 * (k + 1)) := by
  rw [intervalCosineWaveNumber_def, sub_zero, lacIdx, Nat.cast_pow, Nat.cast_ofNat,
    mul_div_cancel_right₀ _ Real.pi_ne_zero, show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_mul]

private lemma waveNumber_lacIdx_sq (k : ℕ) :
    intervalCosineWaveNumber 0 π (lacIdx k) ^ 2 = lacFreq k := by
  rw [waveNumber_lacIdx_eq, lacFreq, ← pow_mul]
  congr 1; ring

/-- Detached frequency of `lacIdx k` on `(0, π)` with `κ₁ = 1` equals `lacFreq k`. -/
@[simp, grind =]
theorem detachedFreq_lacIdx (k : ℕ) : detachedFreq π 1 (lacIdx k) = lacFreq k := by
  rw [detachedFreq_def, abs_one, one_mul, waveNumber_lacIdx_sq]

private lemma lacAmp_mul_lacFreq (k : ℕ) : lacAmp k * lacFreq k = (1 / 2 : ℝ) ^ (k + 1) := by
  dsimp only [lacAmp, lacFreq]
  have hsplit : 9 * (k + 1) = 8 * (k + 1) + (k + 1) := by omega
  rw [hsplit, pow_add, mul_right_comm, ← mul_pow]
  norm_num

private lemma lacAmp_le_half_succ (k : ℕ) : lacAmp k ≤ (1 / 2 : ℝ) ^ (k + 1) := by
  dsimp only [lacAmp]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

private lemma hasDerivAt_lacTimeCoeff (k : ℕ) (t : ℝ) :
    HasDerivAt (lacTimeCoeff k) (lacTimeVel k t) t := by
  have harg : HasDerivAt (fun s : ℝ ↦ lacFreq k * s) (lacFreq k) t := by
    simpa using (hasDerivAt_id t).const_mul (lacFreq k)
  refine (harg.sin.const_mul (lacAmp k)).congr_deriv ?_
  rw [lacTimeVel, ← lacAmp_mul_lacFreq k]
  ring

private lemma lacTimeCoeff_ode (k : ℕ) (t : ℝ) :
    iteratedDeriv 2 (lacTimeCoeff k) t +
      1 ^ 2 * intervalCosineWaveNumber 0 π (lacIdx k) ^ 4 * lacTimeCoeff k t + 0 = 0 := by
  have h1 : deriv (lacTimeCoeff k) = lacTimeVel k :=
    funext fun s ↦ (hasDerivAt_lacTimeCoeff k s).deriv
  have hd2 : HasDerivAt (lacTimeVel k) (-(lacFreq k ^ 2 * lacTimeCoeff k t)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ lacFreq k * s) (lacFreq k) t := by
      simpa using (hasDerivAt_id t).const_mul (lacFreq k)
    refine (hlin.cos.const_mul ((1 / 2 : ℝ) ^ (k + 1))).congr_deriv ?_
    rw [lacTimeCoeff, ← lacAmp_mul_lacFreq k]
    ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1, hd2.deriv,
    show intervalCosineWaveNumber 0 π (lacIdx k) ^ 4 = lacFreq k ^ 2 by
      rw [← waveNumber_lacIdx_sq]; ring]
  ring

private lemma abs_intervalCosineMode_pi_le_one (n : ℕ) (x : ℝ) :
    |intervalCosineMode 0 π n x| ≤ 1 := by
  have hbd := abs_intervalCosineMode_le Real.pi_pos n x
  rw [sub_zero] at hbd
  have hlt1 : Real.sqrt (2 / π) < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by positivity)
      ((div_lt_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three]))
  exact hbd.trans hlt1.le

private lemma norm_intervalCosineModeLp_eq_one (n : ℕ) :
    ‖intervalCosineModeLp 0 π n‖ = 1 := by
  have h1 := real_inner_self_eq_norm_sq (intervalCosineModeLp 0 π n)
  rw [inner_intervalCosineModeLp Real.pi_pos n n] at h1
  simp only [↓reduceIte] at h1
  nlinarith [norm_nonneg (intervalCosineModeLp 0 π n)]

private lemma exists_lp_of_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    ∃ g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) π)),
      (g : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) π)] f := by
  have hmem : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) π)) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact hf.continuousOn isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self 2
  exact ⟨hmem.toLp f, hmem.coeFn_toLp⟩

private lemma norm_Lp_le_of_ae_bound {f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) π))} {C : ℝ}
    (hC : 0 ≤ C) (hbd : ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) π)), |f x| ≤ C) :
    ‖f‖ ≤ Real.sqrt π * C := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) π)) := ⟨by simp⟩
  have hint : Integrable (fun x ↦ ‖f x‖ ^ 2) (volume.restrict (Ioo 0 π)) :=
    (Lp.memLp f).integrable_norm_pow two_ne_zero
  have hsq : ‖f‖ ^ 2 ≤ (Real.sqrt π * C) ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    calc
      ∫ x in Ioo (0 : ℝ) π, ‖f x‖ ^ 2 ≤ ∫ _ in Ioo (0 : ℝ) π, C ^ 2 := by
        refine integral_mono_ae hint (integrableOn_const (by simp)) ?_
        filter_upwards [hbd] with x hx
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hx 2
      _ = π * C ^ 2 := by
        rw [MeasureTheory.integral_const, measureReal_def, Measure.restrict_apply_univ,
          Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul]
      _ = (Real.sqrt π * C) ^ 2 := by rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]
  exact le_of_sq_le_sq hsq (by positivity)

private lemma intervalIntegral_lp_mul_ae (g h : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) π)))
    {f : ℝ → ℝ} (hh : (h : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) π)] f) :
    ∫ x in (0 : ℝ)..π, g x * f x = ⟪g, h⟫ := by
  rw [inner_intervalLp_eq_integral Real.pi_pos.le,
    intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_of_le Real.pi_pos.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [hh] with x hx
  rw [hx]

end LacunaryParameters

section LacunarySeriesConstruction

/-- Lacunary detached displacement
`u(t, x) = 10 + ∑' k, 2^{-9(k+1)} sin(2^{8(k+1)} t) e_{16^{k+1}}(x)`. -/
def lacU (t x : ℝ) : ℝ :=
  10 + ∑' k : ℕ, lacTimeCoeff k t * intervalCosineMode 0 π (lacIdx k) x

theorem lacU_def (t x : ℝ) : lacU t x =
    10 + ∑' k : ℕ, (lacAmp k * Real.sin (lacFreq k * t)) *
      intervalCosineMode 0 π (lacIdx k) x := (rfl)

private def lacUt (t : ℝ) : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) π)) :=
  ∑' k : ℕ, lacTimeVel k t • intervalCosineModeLp 0 π (lacIdx k)

private def lacUH2
    (w : ℕ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) π, isOpen_Ioo⟩ 2 2) (t : ℝ) :
    TauCeti.Wkp volume ⟨Ioo (0 : ℝ) π, isOpen_Ioo⟩ 2 2 :=
  constWkp π 10 + ∑' k : ℕ, lacTimeCoeff k t • w k

private lemma abs_lacTimeCoeff_mul_mode_le (k : ℕ) (t x : ℝ) :
    |lacTimeCoeff k t * intervalCosineMode 0 π (lacIdx k) x| ≤ (1 / 2 : ℝ) ^ (k + 1) := by
  rw [abs_mul]
  calc
    |lacTimeCoeff k t| * |intervalCosineMode 0 π (lacIdx k) x|
        ≤ |lacTimeCoeff k t| * 1 :=
          mul_le_mul_of_nonneg_left (abs_intervalCosineMode_pi_le_one (lacIdx k) x) (abs_nonneg _)
    _ = lacAmp k * |Real.sin (lacFreq k * t)| := by
          rw [mul_one, lacTimeCoeff, abs_mul, abs_of_nonneg (lacAmp_pos k).le]
    _ ≤ lacAmp k * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (lacAmp_pos k).le
    _ ≤ (1 / 2 : ℝ) ^ (k + 1) := by rw [mul_one]; exact lacAmp_le_half_succ k

private lemma norm_lacTimeVel_smul_le (k : ℕ) (t : ℝ) :
    ‖lacTimeVel k t • intervalCosineModeLp 0 π (lacIdx k)‖ ≤ (1 / 2 : ℝ) ^ (k + 1) := by
  rw [norm_smul, Real.norm_eq_abs, norm_intervalCosineModeLp_eq_one, mul_one, lacTimeVel, abs_mul,
    abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

private lemma norm_lacGrad_term_le (k : ℕ) (t : ℝ) :
    ‖(-(lacTimeCoeff k t * lacFreq k)) • intervalCosineModeLp 0 π (lacIdx k)‖ ≤
      (1 / 2 : ℝ) ^ (k + 1) := by
  rw [norm_smul, Real.norm_eq_abs, norm_intervalCosineModeLp_eq_one, mul_one, abs_neg,
    lacTimeCoeff, abs_mul, abs_mul, abs_of_nonneg (lacAmp_pos k).le,
    abs_of_nonneg (lacFreq_pos k).le, mul_right_comm, lacAmp_mul_lacFreq]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

/-- Global detachment `|lacU t x| > 1` everywhere on `ℝ × ℝ`. -/
theorem lacU_one_lt_abs (t x : ℝ) : 1 < |lacU t x| := by
  have hle : ‖∑' k : ℕ, lacTimeCoeff k t * intervalCosineMode 0 π (lacIdx k) x‖ ≤ 1 :=
    tsum_of_norm_bounded hasSum_half_succ fun k ↦ by
      simpa only [Real.norm_eq_abs] using abs_lacTimeCoeff_mul_mode_le k t x
  rw [Real.norm_eq_abs] at hle
  have hgt : (1 : ℝ) < lacU t x := by dsimp only [lacU]; linarith [(abs_le.mp hle).1]
  exact lt_of_lt_of_le hgt (le_abs_self _)

private lemma lacU_continuous : Continuous (Function.uncurry lacU) := by
  refine continuous_const.add (continuous_tsum ?_ hasSum_half_succ.summable ?_)
  · intro k
    exact ((continuous_lacTimeCoeff k).comp continuous_fst).mul
      ((continuous_intervalCosineMode 0 π (lacIdx k)).comp continuous_snd)
  · intro k p
    simpa only [Real.norm_eq_abs] using abs_lacTimeCoeff_mul_mode_le k p.1 p.2

private lemma continuous_lacU_slice (t : ℝ) : Continuous (lacU t) :=
  continuous_const.add (continuous_tsum
    (fun k ↦ continuous_const.mul (continuous_intervalCosineMode 0 π (lacIdx k)))
    hasSum_half_succ.summable fun k x ↦ by
      simpa only [Real.norm_eq_abs] using abs_lacTimeCoeff_mul_mode_le k t x)

private lemma ae_coeFn_finset_sum_smul {N : ℕ} (c : ℕ → ℝ)
    (f : ℕ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) π))) (g : ℕ → ℝ → ℝ)
    (hfg : ∀ k, (f k : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 π)] g k) :
    ((∑ k ∈ Finset.range N, c k • f k : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) π))) :
        ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 π)]
      fun x ↦ ∑ k ∈ Finset.range N, c k * g k x := by
  induction N with
  | zero =>
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) π))] with x hx
    simp only [Finset.sum_range_zero]
    exact hx
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    filter_upwards [Lp.coeFn_add (∑ k ∈ Finset.range N, c k • f k) (c N • f N),
      ih, Lp.coeFn_smul (c N) (f N), hfg N] with x hadd hsum hsmul hfn
    rw [hadd, Pi.add_apply, hsum, hsmul, Pi.smul_apply, smul_eq_mul, hfn]

private lemma norm_lacTimeCoeff_smul_wkp_le
    (w : ℕ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) π, isOpen_Ioo⟩ 2 2)
    (hw_val : ∀ k, (TauCeti.Wkp.value 2 (w k) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 π)]
      intervalCosineMode 0 π (lacIdx k))
    (hw_d1 : ∀ k,
      (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (w k)) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo 0 π)]
      deriv (intervalCosineMode 0 π (lacIdx k)))
    (hw_d2 : ∀ k,
      (fun x ↦ TauCeti.Wkp.iteratedGradient 1 (w k) x 1) =ᵐ[volume.restrict (Ioo 0 π)]
      iteratedDeriv 2 (intervalCosineMode 0 π (lacIdx k)))
    (k : ℕ) (t : ℝ) :
    ‖lacTimeCoeff k t • w k‖ ≤ 6 * (1 / 2 : ℝ) ^ (k + 1) := by
  have hwbd := intervalCosineMode_wkp_norm_le Real.pi_pos (lacIdx k) (hw_val k) (hw_d1 k) (hw_d2 k)
  rw [waveNumber_lacIdx_sq] at hwbd
  have h1le : (1 : ℝ) ≤ lacFreq k := by dsimp only [lacFreq]; exact one_le_pow₀ (by norm_num)
  have ha : |lacTimeCoeff k t| ≤ lacAmp k := by
    rw [lacTimeCoeff, abs_mul, abs_of_nonneg (lacAmp_pos k).le]
    exact mul_le_of_le_one_right (lacAmp_pos k).le (Real.abs_sin_le_one _)
  rw [norm_smul, Real.norm_eq_abs]
  calc
    |lacTimeCoeff k t| * ‖w k‖ ≤ lacAmp k * (6 * lacFreq k) :=
      mul_le_mul ha (by linarith) (norm_nonneg _) (lacAmp_pos k).le
    _ = 6 * (lacAmp k * lacFreq k) := by ring
    _ = 6 * (1 / 2 : ℝ) ^ (k + 1) := by rw [lacAmp_mul_lacFreq]

private lemma summable_lacUH2_terms
    (w : ℕ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) π, isOpen_Ioo⟩ 2 2)
    (hw_val : ∀ k, (TauCeti.Wkp.value 2 (w k) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 π)]
      intervalCosineMode 0 π (lacIdx k))
    (hw_d1 : ∀ k,
      (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (w k)) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo 0 π)]
      deriv (intervalCosineMode 0 π (lacIdx k)))
    (hw_d2 : ∀ k,
      (fun x ↦ TauCeti.Wkp.iteratedGradient 1 (w k) x 1) =ᵐ[volume.restrict (Ioo 0 π)]
      iteratedDeriv 2 (intervalCosineMode 0 π (lacIdx k))) (t : ℝ) :
    Summable fun k : ℕ ↦ lacTimeCoeff k t • w k :=
  .of_norm_bounded (hasSum_half_succ.summable.mul_left 6) fun k ↦
    norm_lacTimeCoeff_smul_wkp_le w hw_val hw_d1 hw_d2 k t

private lemma summable_lacTimeCoeff_smul_modeLp (t : ℝ) :
    Summable fun k : ℕ ↦ lacTimeCoeff k t • intervalCosineModeLp 0 π (lacIdx k) := by
  refine .of_norm_bounded hasSum_half_succ.summable fun k ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, norm_intervalCosineModeLp_eq_one, mul_one, lacTimeCoeff,
    abs_mul, abs_of_nonneg (lacAmp_pos k).le]
  exact (mul_le_of_le_one_right (lacAmp_pos k).le
    (Real.abs_sin_le_one _)).trans (lacAmp_le_half_succ k)

private lemma lacUH2_value_eq (w : ℕ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) π, isOpen_Ioo⟩ 2 2)
    (hw_val : ∀ k, (TauCeti.Wkp.value 2 (w k) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 π)]
      intervalCosineMode 0 π (lacIdx k))
    (hw_d1 : ∀ k,
      (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (w k)) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo 0 π)]
      deriv (intervalCosineMode 0 π (lacIdx k)))
    (hw_d2 : ∀ k,
      (fun x ↦ TauCeti.Wkp.iteratedGradient 1 (w k) x 1) =ᵐ[volume.restrict (Ioo 0 π)]
      iteratedDeriv 2 (intervalCosineMode 0 π (lacIdx k))) (t : ℝ) :
    TauCeti.Wkp.value 2 (lacUH2 w t) =
      constLp π 10 + ∑' k : ℕ, lacTimeCoeff k t • intervalCosineModeLp 0 π (lacIdx k) := by
  have hs_w := summable_lacUH2_terms w hw_val hw_d1 hw_d2 t
  dsimp only [lacUH2]
  rw [← TauCeti.Wkp.valueL_apply, map_add, TauCeti.Wkp.valueL_apply, value_constWkp,
    (TauCeti.Wkp.valueL 2).map_tsum hs_w]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [map_smul, TauCeti.Wkp.valueL_apply,
    Lp.ext ((hw_val k).trans (coeFn_intervalCosineModeLp 0 π (lacIdx k)).symm)]

private def lacPartialU (N : ℕ) (t x : ℝ) : ℝ :=
  10 + ∑ k ∈ Finset.range N, lacTimeCoeff k t * intervalCosineMode 0 π (lacIdx k) x

private lemma continuous_lacPartialU_slice (N : ℕ) (t : ℝ) : Continuous (lacPartialU N t) := by
  unfold lacPartialU
  refine continuous_const.add ?_
  induction N with
  | zero => simp [continuous_const]
  | succ N ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add (continuous_const.mul (continuous_intervalCosineMode 0 π (lacIdx N)))

private lemma continuous_lacPartialU_uncurry (N : ℕ) :
    Continuous fun p : ℝ × ℝ ↦ lacPartialU N p.1 p.2 := by
  unfold lacPartialU
  refine continuous_const.add ?_
  induction N with
  | zero => simp [continuous_const]
  | succ N ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add (((continuous_lacTimeCoeff N).comp continuous_fst).mul
      ((continuous_intervalCosineMode 0 π (lacIdx N)).comp continuous_snd))

private lemma continuous_lacPartialUxx_uncurry (N : ℕ) :
    Continuous fun p : ℝ × ℝ ↦ ∑ k ∈ Finset.range N,
      (-(lacTimeCoeff k p.1 * lacFreq k)) * intervalCosineMode 0 π (lacIdx k) p.2 := by
  induction N with
  | zero => simp [continuous_const]
  | succ N ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add ((((continuous_lacTimeCoeff N).comp continuous_fst).mul
      continuous_const).neg.mul
      ((continuous_intervalCosineMode 0 π (lacIdx N)).comp continuous_snd))

private def lacPartialLp (N : ℕ) (t : ℝ) : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) π)) :=
  constLp π 10 + ∑ k ∈ Finset.range N,
    lacTimeCoeff k t • intervalCosineModeLp 0 π (lacIdx k)

private lemma lacU_partial_sub_le (N : ℕ) (t x : ℝ) :
    |lacPartialU N t x - lacU t x| ≤ (1 / 2 : ℝ) ^ N := by
  have hs : Summable fun k : ℕ ↦
      lacTimeCoeff k t * intervalCosineMode 0 π (lacIdx k) x :=
    .of_norm_bounded hasSum_half_succ.summable fun k ↦ by
      simpa only [Real.norm_eq_abs] using abs_lacTimeCoeff_mul_mode_le k t x
  have htail : lacPartialU N t x - lacU t x =
      -(∑' k : ℕ, lacTimeCoeff (k + N) t *
        intervalCosineMode 0 π (lacIdx (k + N)) x) := by
    dsimp only [lacU, lacPartialU]; linarith [hs.sum_add_tsum_nat_add N]
  rw [htail, abs_neg, ← Real.norm_eq_abs]
  exact tsum_of_norm_bounded (hasSum_half_succ_shift N) fun k ↦ by
    simpa only [Real.norm_eq_abs, add_assoc] using abs_lacTimeCoeff_mul_mode_le (k + N) t x

private lemma norm_lacPartialLp_sub_le (N : ℕ) (t : ℝ)
    {uLp : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) π))}
    (hu_ae : (uLp : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) π)] lacU t) :
    ‖lacPartialLp N t - uLp‖ ≤ Real.sqrt π * (1 / 2 : ℝ) ^ N := by
  refine norm_Lp_le_of_ae_bound (by positivity) ?_
  have hsum_ae := ae_coeFn_finset_sum_smul (N := N) (fun k ↦ lacTimeCoeff k t)
    (fun k ↦ intervalCosineModeLp 0 π (lacIdx k))
    (fun k ↦ intervalCosineMode 0 π (lacIdx k))
    (fun k ↦ coeFn_intervalCosineModeLp 0 π (lacIdx k))
  filter_upwards [Lp.coeFn_sub (lacPartialLp N t) uLp,
    Lp.coeFn_add (constLp π 10)
      (∑ k ∈ Finset.range N, lacTimeCoeff k t • intervalCosineModeLp 0 π (lacIdx k)),
    coeFn_constLp π 10, hsum_ae, hu_ae] with x hsub hadd h10 hs_x hu_x
  rw [hsub, Pi.sub_apply, lacPartialLp, hadd, Pi.add_apply, h10, hs_x, hu_x]
  exact lacU_partial_sub_le N t x

private lemma lacUH2_value_ae
    (w : ℕ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) π, isOpen_Ioo⟩ 2 2)
    (hw_val : ∀ k, (TauCeti.Wkp.value 2 (w k) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 π)]
      intervalCosineMode 0 π (lacIdx k))
    (hw_d1 : ∀ k,
      (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (w k)) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo 0 π)]
      deriv (intervalCosineMode 0 π (lacIdx k)))
    (hw_d2 : ∀ k,
      (fun x ↦ TauCeti.Wkp.iteratedGradient 1 (w k) x 1) =ᵐ[volume.restrict (Ioo 0 π)]
      iteratedDeriv 2 (intervalCosineMode 0 π (lacIdx k))) (t : ℝ) :
    (TauCeti.Wkp.value 2 (lacUH2 w t) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 π)] lacU t := by
  have htend1 : Tendsto (fun N ↦ lacPartialLp N t) atTop
      (𝓝 (TauCeti.Wkp.value 2 (lacUH2 w t))) := by
    rw [lacUH2_value_eq w hw_val hw_d1 hw_d2 t]
    exact tendsto_const_nhds.add (summable_lacTimeCoeff_smul_modeLp t).hasSum.tendsto_sum_nat
  obtain ⟨uLp, hu_ae⟩ := exists_lp_of_continuous (continuous_lacU_slice t)
  have htend_norm : Tendsto (fun N : ℕ ↦ ‖lacPartialLp N t - uLp‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ ↦ norm_nonneg _) fun N ↦ norm_lacPartialLp_sub_le N t hu_ae
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (Real.sqrt π)
  rw [tendsto_nhds_unique htend1 (tendsto_iff_norm_sub_tendsto_zero.mpr htend_norm)]
  exact hu_ae

private lemma lacUH2_hasWeakLineDerivOn
    (w : ℕ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) π, isOpen_Ioo⟩ 2 2)
    (hw_val : ∀ k, (TauCeti.Wkp.value 2 (w k) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 π)]
      intervalCosineMode 0 π (lacIdx k))
    (hw_d1 : ∀ k,
      (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (w k)) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo 0 π)]
      deriv (intervalCosineMode 0 π (lacIdx k)))
    (hw_d2 : ∀ k,
      (fun x ↦ TauCeti.Wkp.iteratedGradient 1 (w k) x 1) =ᵐ[volume.restrict (Ioo 0 π)]
      iteratedDeriv 2 (intervalCosineMode 0 π (lacIdx k))) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩
      (fun t ↦ TauCeti.Wkp.value 2 (lacUH2 w t)) lacUt 1 := by
  have hval_fun : (fun t ↦ TauCeti.Wkp.value 2 (lacUH2 w t)) =
      fun t ↦ constLp π 10 + ∑' k : ℕ, lacTimeCoeff k t •
        intervalCosineModeLp 0 π (lacIdx k) :=
    funext (lacUH2_value_eq w hw_val hw_d1 hw_d2)
  have hcont1 : Continuous fun t : ℝ ↦
      constLp π 10 + ∑' k : ℕ, lacTimeCoeff k t • intervalCosineModeLp 0 π (lacIdx k) := by
    refine continuous_const.add (continuous_tsum ?_ hasSum_half_succ.summable ?_)
    · intro k; exact (continuous_lacTimeCoeff k).smul continuous_const
    · intro k t
      rw [norm_smul, Real.norm_eq_abs, norm_intervalCosineModeLp_eq_one, mul_one, lacTimeCoeff,
        abs_mul, abs_of_nonneg (lacAmp_pos k).le]
      exact (mul_le_of_le_one_right (lacAmp_pos k).le
        (Real.abs_sin_le_one _)).trans (lacAmp_le_half_succ k)
  have hcont2 : Continuous lacUt :=
    continuous_tsum (fun k ↦ (continuous_lacTimeVel k).smul continuous_const)
      hasSum_half_succ.summable norm_lacTimeVel_smul_le
  rw [hval_fun]
  refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
    (hcont1.continuousOn.locallyIntegrableOn measurableSet_Ioi)
    (hcont2.continuousOn.locallyIntegrableOn measurableSet_Ioi) fun t _ ↦ ?_
  have hder : HasDerivAt
      (fun s ↦ ∑' k : ℕ, lacTimeCoeff k s • intervalCosineModeLp 0 π (lacIdx k))
      (lacUt t) t :=
    hasDerivAt_tsum hasSum_half_succ.summable
      (fun k s ↦ (hasDerivAt_lacTimeCoeff k s).smul_const _)
      (fun k s ↦ norm_lacTimeVel_smul_le k s)
      (summable_lacTimeCoeff_smul_modeLp 0) t
  simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
    (hder.const_add (constLp π 10)).hasFDerivAt.hasLineDerivAt 1

private lemma lacUH2_grad_eq (w : ℕ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) π, isOpen_Ioo⟩ 2 2)
    (hw_val : ∀ k, (TauCeti.Wkp.value 2 (w k) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 π)]
      intervalCosineMode 0 π (lacIdx k))
    (hw_d1 : ∀ k,
      (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (w k)) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo 0 π)]
      deriv (intervalCosineMode 0 π (lacIdx k)))
    (hw_d2 : ∀ k,
      (fun x ↦ TauCeti.Wkp.iteratedGradient 1 (w k) x 1) =ᵐ[volume.restrict (Ioo 0 π)]
      iteratedDeriv 2 (intervalCosineMode 0 π (lacIdx k)))
    (hw_grad : ∀ k,
      (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2 (w k)) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo 0 π)]
      fun x ↦ -(intervalCosineWaveNumber 0 π (lacIdx k) ^ 2) *
        intervalCosineMode 0 π (lacIdx k) x) (t : ℝ) :
    TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2 (lacUH2 w t)) =
      ∑' k : ℕ, (-(lacTimeCoeff k t * lacFreq k)) •
        intervalCosineModeLp 0 π (lacIdx k) := by
  have hs_w := summable_lacUH2_terms w hw_val hw_d1 hw_d2 t
  let T : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) π, isOpen_Ioo⟩ 2 2 →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) π)) :=
    TauCeti.W1p.gradientL.comp (TauCeti.Wkp.derivW1pL 0 π 2)
  have hT_eq : ∀ u, T u = TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2 u) := fun u ↦ by
    dsimp only [T]; exact TauCeti.W1p.gradientL_apply _
  rw [← hT_eq]
  dsimp only [lacUH2]
  rw [map_add, hT_eq, gradient_derivW1pL_constWkp, zero_add, T.map_tsum hs_w]
  refine tsum_congr fun k ↦ ?_
  rw [map_smul, hT_eq]
  have hgk : TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2 (w k)) =
      (-lacFreq k) • intervalCosineModeLp 0 π (lacIdx k) := by
    apply Lp.ext
    refine (hw_grad k).trans ?_
    filter_upwards [Lp.coeFn_smul (-lacFreq k) (intervalCosineModeLp 0 π (lacIdx k)),
      coeFn_intervalCosineModeLp 0 π (lacIdx k)] with x hsmul he
    rw [hsmul, Pi.smul_apply, smul_eq_mul, he, waveNumber_lacIdx_sq]
  rw [hgk, smul_smul]; congr 1; ring

private lemma lac_memLp_and_neumann
    (w : ℕ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) π, isOpen_Ioo⟩ 2 2)
    (hw_val : ∀ k, (TauCeti.Wkp.value 2 (w k) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 π)]
      intervalCosineMode 0 π (lacIdx k))
    (hw_d1 : ∀ k,
      (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (w k)) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo 0 π)]
      deriv (intervalCosineMode 0 π (lacIdx k)))
    (hw_d2 : ∀ k,
      (fun x ↦ TauCeti.Wkp.iteratedGradient 1 (w k) x 1) =ᵐ[volume.restrict (Ioo 0 π)]
      iteratedDeriv 2 (intervalCosineMode 0 π (lacIdx k)))
    (hw_grad : ∀ k,
      (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2 (w k)) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo 0 π)]
      fun x ↦ -(intervalCosineWaveNumber 0 π (lacIdx k) ^ 2) *
        intervalCosineMode 0 π (lacIdx k) x)
    (hw_bc0 : ∀ k, TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos (w k)
      ⟨0, left_mem_Icc.2 Real.pi_pos.le⟩ = 0)
    (hw_bcL : ∀ k, TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos (w k)
      ⟨π, right_mem_Icc.2 Real.pi_pos.le⟩ = 0) :
    MemLp lacUt ⊤ (volume.restrict (Ioi 0)) ∧
    MemLp (fun t ↦ TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2 (lacUH2 w t))) ⊤
      (volume.restrict (Ioi 0)) ∧
    (∀ T > 0, MemLp (lacUH2 w) ⊤ (volume.restrict (Ioo 0 T))) ∧
    (∀ t : ℝ,
      TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos (lacUH2 w t)
          ⟨0, left_mem_Icc.2 Real.pi_pos.le⟩ = 0 ∧
      TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos (lacUH2 w t)
          ⟨π, right_mem_Icc.2 Real.pi_pos.le⟩ = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hc : Continuous lacUt :=
      continuous_tsum (fun k ↦ (continuous_lacTimeVel k).smul continuous_const)
        hasSum_half_succ.summable norm_lacTimeVel_smul_le
    exact memLp_top_of_bound hc.aestronglyMeasurable 1 (ae_of_all _ fun t ↦
      tsum_of_norm_bounded hasSum_half_succ fun k ↦ norm_lacTimeVel_smul_le k t)
  · have hfn : (fun t ↦ TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2 (lacUH2 w t))) =
        fun t ↦ ∑' k : ℕ, (-(lacTimeCoeff k t * lacFreq k)) •
          intervalCosineModeLp 0 π (lacIdx k) :=
      funext (lacUH2_grad_eq w hw_val hw_d1 hw_d2 hw_grad)
    rw [hfn]
    have hc : Continuous fun t : ℝ ↦ ∑' k : ℕ,
        (-(lacTimeCoeff k t * lacFreq k)) • intervalCosineModeLp 0 π (lacIdx k) :=
      continuous_tsum
        (fun k ↦ (((continuous_lacTimeCoeff k).mul continuous_const).neg).smul continuous_const)
        hasSum_half_succ.summable norm_lacGrad_term_le
    exact memLp_top_of_bound hc.aestronglyMeasurable 1 (ae_of_all _ fun t ↦
      tsum_of_norm_bounded hasSum_half_succ fun k ↦ norm_lacGrad_term_le k t)
  · intro T _
    have hc : Continuous (lacUH2 w) :=
      continuous_const.add (continuous_tsum
        (fun k ↦ (continuous_lacTimeCoeff k).smul continuous_const)
        (hasSum_half_succ.summable.mul_left 6)
        (norm_lacTimeCoeff_smul_wkp_le w hw_val hw_d1 hw_d2))
    refine memLp_top_of_bound hc.aestronglyMeasurable (‖constWkp π 10‖ + 6)
      (ae_of_all _ fun t ↦ ?_)
    have h6 : HasSum (fun k : ℕ ↦ 6 * (1 / 2 : ℝ) ^ (k + 1)) 6 := by
      simpa only [mul_one] using hasSum_half_succ.mul_left 6
    have hts : ‖∑' k : ℕ, lacTimeCoeff k t • w k‖ ≤ 6 :=
      tsum_of_norm_bounded h6 fun k ↦ norm_lacTimeCoeff_smul_wkp_le w hw_val hw_d1 hw_d2 k t
    dsimp only [lacUH2]
    linarith [norm_add_le (constWkp π 10) (∑' k : ℕ, lacTimeCoeff k t • w k)]
  · intro t
    have hs_w := summable_lacUH2_terms w hw_val hw_d1 hw_d2 t
    let D := TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) Real.pi_pos
    have hD_eval : ∀ x : Icc (0 : ℝ) π,
        D (lacUH2 w t) x = 0 + ∑' k : ℕ, lacTimeCoeff k t * D (w k) x := by
      intro x
      let E : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) π, isOpen_Ioo⟩ 2 2 →L[ℝ] ℝ :=
        (ContinuousMap.evalCLM ℝ x).comp D
      have hEx : ∀ u, E u = D u x := fun _ ↦ rfl
      rw [← hEx]
      dsimp only [lacUH2]
      rw [map_add, E.map_tsum hs_w, hEx, derivIntervalRepresentativeL_constWkp Real.pi_pos]
      simp [hEx]
    exact ⟨by simp [hD_eval, D, hw_bc0], by simp [hD_eval, D, hw_bcL]⟩

end LacunarySeriesConstruction

section LacunaryWeakPDE

private lemma lac_weak_zero_mode
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {R : ℝ} (hR : 0 < R) (hvan : ∀ t ≥ R, ∀ x : ℝ,
      φ (t, x) = 0 ∧ deriv (fun s ↦ φ (s, x)) t = 0 ∧
        iteratedDeriv 2 (fun s ↦ φ (s, x)) t = 0) :
    ∫ t in (0 : ℝ)..R, ∫ x in (0 : ℝ)..π, (10 * iteratedDeriv 2 (fun s ↦ φ (s, x)) t) =
      -(∫ x in (0 : ℝ)..π, TauCeti.Wkp.value 2 (constWkp π 10) x *
        deriv (fun s ↦ φ (s, x)) 0) := by
  obtain ⟨_, hd2t_c, _⟩ := continuous_partial_time_derivs hφ
  let G : ℝ → ℝ → ℝ := fun t x ↦ 10 * iteratedDeriv 2 (fun s ↦ φ (s, x)) t
  have hGc : Continuous (Function.uncurry G) := continuous_const.mul hd2t_c
  have hvanG : ∀ t ≥ R, ∀ x ∈ Icc (0 : ℝ) π, G t x = 0 := fun t ht x _ ↦ by
    simp [G, (hvan t ht x).2.2]
  have hvan_int : ∀ t ≥ R, ∫ x in (0 : ℝ)..π, G t x = 0 := fun t ht ↦ by
    have hc : ∫ x in (0 : ℝ)..π, G t x = ∫ _ in (0 : ℝ)..π, (0 : ℝ) :=
      intervalIntegral.integral_congr fun x _ ↦ by simp [G, (hvan t ht x).2.2]
    rw [hc, intervalIntegral.integral_zero]
  rw [← setIntegral_Ioi_eq_intervalIntegral_of_vanish hR hvan_int,
    integral_Ioi_intervalIntegral_swap Real.pi_pos hR
      (integrable_prod_of_continuousOn Real.pi_pos hR hGc.continuousOn) hvanG]
  have htime : ∀ x : ℝ, ∫ t in (0 : ℝ)..R, G t x = -(10 * deriv (fun s ↦ φ (s, x)) 0) :=
    fun x ↦ by
      let φx : ℝ → ℝ := fun s ↦ φ (s, x)
      have hφx : ContDiff ℝ ∞ φx := hφ.comp (contDiff_id.prodMk contDiff_const)
      have hcongr : ∫ t in (0 : ℝ)..R, G t x = ∫ t in (0 : ℝ)..R, 10 * deriv (deriv φx) t :=
        intervalIntegral.integral_congr fun t _ ↦ by
          simp only [G, φx, iteratedDeriv_succ, iteratedDeriv_zero]
      rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral.integral_deriv_eq_sub
        (fun t _ ↦ ((contDiff_infty_iff_deriv.mp hφx).2).differentiable (by simp) t)
        ((((contDiff_infty_iff_deriv.mp hφx).2).continuous_deriv (by simp)).intervalIntegrable
          _ _), (hvan R le_rfl x).2.1, zero_sub, mul_neg]
  have hcongr_x : ∫ x in (0 : ℝ)..π, ∫ t in (0 : ℝ)..R, G t x =
      -(∫ x in (0 : ℝ)..π, 10 * deriv (fun s ↦ φ (s, x)) 0) := by
    simp_rw [htime]
    exact intervalIntegral.integral_neg
  rw [hcongr_x, neg_inj, intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_of_le Real.pi_pos.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  rw [value_constWkp]
  filter_upwards [coeFn_constLp π 10] with x hx
  rw [hx]

private lemma lac_weak_single_mode
    (w : ℕ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) π, isOpen_Ioo⟩ 2 2)
    (hw_grad : ∀ k,
      (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2 (w k)) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo 0 π)]
      fun x ↦ -(intervalCosineWaveNumber 0 π (lacIdx k) ^ 2) *
        intervalCosineMode 0 π (lacIdx k) x)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hbc : ∀ t : ℝ, deriv (fun x ↦ φ (t, x)) 0 = 0 ∧ deriv (fun x ↦ φ (t, x)) π = 0)
    {R : ℝ} (hR : 0 < R) (hvan : ∀ t ≥ R, ∀ x : ℝ,
      φ (t, x) = 0 ∧ deriv (fun s ↦ φ (s, x)) t = 0 ∧
        iteratedDeriv 2 (fun s ↦ φ (s, x)) t = 0) (k : ℕ) :
    ∫ t in (0 : ℝ)..R, ∫ x in (0 : ℝ)..π,
      (lacTimeCoeff k t * intervalCosineMode 0 π (lacIdx k) x *
          iteratedDeriv 2 (fun s ↦ φ (s, x)) t +
        1 ^ 2 * ((-(lacTimeCoeff k t * lacFreq k)) •
          intervalCosineModeLp 0 π (lacIdx k)) x *
          iteratedDeriv 2 (fun y ↦ φ (t, y)) x) =
      ∫ x in (0 : ℝ)..π, ((1 / 2 : ℝ) ^ (k + 1) *
        intervalCosineMode 0 π (lacIdx k) x) * φ (0, x) := by
  have hcd : ContDiff ℝ 2 (lacTimeCoeff k) :=
    (by unfold lacTimeCoeff; fun_prop : ContDiff ℝ ∞ (lacTimeCoeff k)).of_le (by simp)
  have hsm := separated_mode_integral_eq Real.pi_pos (lacIdx k) hcd continuous_const
    (lacTimeCoeff_ode k) (w k) (hw_grad k) hφ hbc hR hvan
  have hvan_k : ∀ t ≥ R, ∫ x in (0 : ℝ)..π,
      (lacTimeCoeff k t * intervalCosineMode 0 π (lacIdx k) x *
          iteratedDeriv 2 (fun s ↦ φ (s, x)) t +
        1 ^ 2 * ((-(lacTimeCoeff k t * lacFreq k)) •
          intervalCosineModeLp 0 π (lacIdx k)) x *
          iteratedDeriv 2 (fun y ↦ φ (t, y)) x) = 0 := fun t ht ↦ by
    have h0 : (fun y : ℝ ↦ φ (t, y)) = 0 := funext fun y ↦ (hvan t ht y).1
    have hd2y : ∀ x : ℝ, iteratedDeriv 2 (fun y ↦ φ (t, y)) x = 0 := fun x ↦ by
      rw [h0]; simp
    rw [show (∫ x in (0 : ℝ)..π,
        (lacTimeCoeff k t * intervalCosineMode 0 π (lacIdx k) x *
            iteratedDeriv 2 (fun s ↦ φ (s, x)) t +
          1 ^ 2 * ((-(lacTimeCoeff k t * lacFreq k)) •
            intervalCosineModeLp 0 π (lacIdx k)) x *
            iteratedDeriv 2 (fun y ↦ φ (t, y)) x)) = ∫ _ in (0 : ℝ)..π, (0 : ℝ) from
      intervalIntegral.integral_congr fun x _ ↦ by rw [(hvan t ht x).2.2, hd2y x]; ring,
      intervalIntegral.integral_zero]
  rw [← setIntegral_Ioi_eq_intervalIntegral_of_vanish hR hvan_k]
  have hLHS : ∫ t in Ioi (0 : ℝ), ∫ x in (0 : ℝ)..π,
      (lacTimeCoeff k t * intervalCosineMode 0 π (lacIdx k) x *
          iteratedDeriv 2 (fun s ↦ φ (s, x)) t +
        1 ^ 2 * ((-(lacTimeCoeff k t * lacFreq k)) •
          intervalCosineModeLp 0 π (lacIdx k)) x *
          iteratedDeriv 2 (fun y ↦ φ (t, y)) x) =
      ∫ t in Ioi (0 : ℝ), ∫ x in (0 : ℝ)..π,
        (lacTimeCoeff k t * intervalCosineMode 0 π (lacIdx k) x *
            iteratedDeriv 2 (fun s ↦ φ (s, x)) t +
          1 ^ 2 * TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2
            (lacTimeCoeff k t • w k)) x * iteratedDeriv 2 (fun y ↦ φ (t, y)) x +
          ((0 : ℝ) * intervalCosineMode 0 π (lacIdx k) x) * φ (t, x)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hgk : (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2
        (lacTimeCoeff k t • w k)) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 π)]
        (((-(lacTimeCoeff k t * lacFreq k)) •
          intervalCosineModeLp 0 π (lacIdx k)) :
          Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) π))) := by
      have hm := map_smul (TauCeti.W1p.gradientL (mu := volume)
        (Omega := ⟨Ioo (0 : ℝ) π, isOpen_Ioo⟩) (p := 2)) (lacTimeCoeff k t)
        (TauCeti.Wkp.derivW1pL 0 π 2 (w k))
      have hdm := map_smul (TauCeti.Wkp.derivW1pL 0 π 2) (lacTimeCoeff k t) (w k)
      rw [TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradientL_apply] at hm
      filter_upwards [Lp.coeFn_smul (lacTimeCoeff k t)
        (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2 (w k))), hw_grad k,
        Lp.coeFn_smul (-(lacTimeCoeff k t * lacFreq k))
          (intervalCosineModeLp 0 π (lacIdx k)),
        coeFn_intervalCosineModeLp 0 π (lacIdx k)] with x hs1 hg hs2 he
      rw [hdm, hm, hs1, Pi.smul_apply, smul_eq_mul, hg, hs2, Pi.smul_apply, smul_eq_mul, he,
        waveNumber_lacIdx_sq]
      ring
    rw [intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_of_le Real.pi_pos.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hgk] with x hx
    rw [hx]; ring
  have ha0 : lacTimeCoeff k 0 = 0 := by simp [lacTimeCoeff]
  have hda0 : deriv (lacTimeCoeff k) 0 = (1 / 2 : ℝ) ^ (k + 1) := by
    simpa [lacTimeVel] using (hasDerivAt_lacTimeCoeff k 0).deriv
  rw [hLHS, hsm, ha0, hda0]
  simp

private def lacPartialUxx (N : ℕ) (t : ℝ) : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) π)) :=
  ∑ k ∈ Finset.range N, (-(lacTimeCoeff k t * lacFreq k)) •
    intervalCosineModeLp 0 π (lacIdx k)

private def lacPartialV₁ (N : ℕ) : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) π)) :=
  ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) • intervalCosineModeLp 0 π (lacIdx k)

private lemma lac_weak_partial_sum
    (w : ℕ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) π, isOpen_Ioo⟩ 2 2)
    (hw_grad : ∀ k,
      (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2 (w k)) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo 0 π)]
      fun x ↦ -(intervalCosineWaveNumber 0 π (lacIdx k) ^ 2) *
        intervalCosineMode 0 π (lacIdx k) x)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hbc : ∀ t : ℝ, deriv (fun x ↦ φ (t, x)) 0 = 0 ∧ deriv (fun x ↦ φ (t, x)) π = 0)
    {R : ℝ} (hR : 0 < R) (hvan : ∀ t ≥ R, ∀ x : ℝ,
      φ (t, x) = 0 ∧ deriv (fun s ↦ φ (s, x)) t = 0 ∧
        iteratedDeriv 2 (fun s ↦ φ (s, x)) t = 0)
    (N : ℕ) :
    (∫ t in (0 : ℝ)..R, ∫ x in (0 : ℝ)..π,
      (lacPartialU N t x * iteratedDeriv 2 (fun s ↦ φ (s, x)) t +
        1 ^ 2 * lacPartialUxx N t x * iteratedDeriv 2 (fun y ↦ φ (t, y)) x)) =
      (∫ x in (0 : ℝ)..π, lacPartialV₁ N x * φ (0, x)) -
        (∫ x in (0 : ℝ)..π, TauCeti.Wkp.value 2 (constWkp π 10) x *
          deriv (fun s ↦ φ (s, x)) 0) := by
  obtain ⟨_, hd2t_c, hd2x_c⟩ := continuous_partial_time_derivs hφ
  have hcont_x0 : ∀ t : ℝ, IntervalIntegrable
      (fun x ↦ 10 * iteratedDeriv 2 (fun s ↦ φ (s, x)) t) volume 0 π := fun t ↦
    (continuous_const.mul (hd2t_c.comp (continuous_const.prodMk continuous_id))).intervalIntegrable
      _ _
  have hcont_xk : ∀ k : ℕ, ∀ t : ℝ, IntervalIntegrable
      (fun x ↦ lacTimeCoeff k t * intervalCosineMode 0 π (lacIdx k) x *
          iteratedDeriv 2 (fun s ↦ φ (s, x)) t +
        1 ^ 2 * ((-(lacTimeCoeff k t * lacFreq k)) •
          intervalCosineModeLp 0 π (lacIdx k)) x *
          iteratedDeriv 2 (fun y ↦ φ (t, y)) x) volume 0 π := fun k t ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le]
    have hcont_t : ContDiff ℝ ∞ (fun y ↦ φ (t, y)) := hφ.comp (contDiff_const.prodMk contDiff_id)
    have hc : Continuous fun x ↦
        lacTimeCoeff k t * intervalCosineMode 0 π (lacIdx k) x *
            iteratedDeriv 2 (fun s ↦ φ (s, x)) t +
          (-(lacTimeCoeff k t * lacFreq k) * intervalCosineMode 0 π (lacIdx k) x) *
            iteratedDeriv 2 (fun y ↦ φ (t, y)) x :=
      ((continuous_const.mul (continuous_intervalCosineMode 0 π (lacIdx k))).mul
        (hd2t_c.comp (continuous_const.prodMk continuous_id))).add
        ((continuous_const.mul (continuous_intervalCosineMode 0 π (lacIdx k))).mul
          (hcont_t.continuous_iteratedDeriv 2 (by simp)))
    refine (hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr ?_
    filter_upwards [Lp.coeFn_smul (-(lacTimeCoeff k t * lacFreq k))
        (intervalCosineModeLp 0 π (lacIdx k)),
      coeFn_intervalCosineModeLp 0 π (lacIdx k)] with x hs he
    rw [hs, Pi.smul_apply, smul_eq_mul, he, one_pow, one_mul]
  have hsplit_t : ∀ t : ℝ, (∫ x in (0 : ℝ)..π,
        (lacPartialU N t x * iteratedDeriv 2 (fun s ↦ φ (s, x)) t +
          1 ^ 2 * lacPartialUxx N t x * iteratedDeriv 2 (fun y ↦ φ (t, y)) x)) =
      (∫ x in (0 : ℝ)..π, 10 * iteratedDeriv 2 (fun s ↦ φ (s, x)) t) +
      ∑ k ∈ Finset.range N, ∫ x in (0 : ℝ)..π,
        (lacTimeCoeff k t * intervalCosineMode 0 π (lacIdx k) x *
            iteratedDeriv 2 (fun s ↦ φ (s, x)) t +
          1 ^ 2 * ((-(lacTimeCoeff k t * lacFreq k)) •
            intervalCosineModeLp 0 π (lacIdx k)) x *
            iteratedDeriv 2 (fun y ↦ φ (t, y)) x) := fun t ↦ by
    have hcongr : (∫ x in (0 : ℝ)..π,
        (lacPartialU N t x * iteratedDeriv 2 (fun s ↦ φ (s, x)) t +
          1 ^ 2 * lacPartialUxx N t x * iteratedDeriv 2 (fun y ↦ φ (t, y)) x)) =
        ∫ x in (0 : ℝ)..π,
          (10 * iteratedDeriv 2 (fun s ↦ φ (s, x)) t +
            ∑ k ∈ Finset.range N,
              (lacTimeCoeff k t * intervalCosineMode 0 π (lacIdx k) x *
                  iteratedDeriv 2 (fun s ↦ φ (s, x)) t +
                1 ^ 2 * ((-(lacTimeCoeff k t * lacFreq k)) •
                  intervalCosineModeLp 0 π (lacIdx k)) x *
                  iteratedDeriv 2 (fun y ↦ φ (t, y)) x)) := by
      dsimp only [lacPartialU, lacPartialUxx]
      rw [intervalIntegral.integral_of_le Real.pi_pos.le,
        intervalIntegral.integral_of_le Real.pi_pos.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      have hsum_smul := ae_coeFn_finset_sum_smul (N := N) (fun k ↦ -(lacTimeCoeff k t * lacFreq k))
        (fun k ↦ intervalCosineModeLp 0 π (lacIdx k))
        (fun k ↦ intervalCosineMode 0 π (lacIdx k))
        (fun k ↦ coeFn_intervalCosineModeLp 0 π (lacIdx k))
      have hterm_ae : ∀ k : ℕ, ((-(lacTimeCoeff k t * lacFreq k) •
            intervalCosineModeLp 0 π (lacIdx k) :
            Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) π))) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 π)]
          fun x ↦ -(lacTimeCoeff k t * lacFreq k) *
            intervalCosineMode 0 π (lacIdx k) x := fun k ↦ by
        filter_upwards [Lp.coeFn_smul (-(lacTimeCoeff k t * lacFreq k))
            (intervalCosineModeLp 0 π (lacIdx k)),
          coeFn_intervalCosineModeLp 0 π (lacIdx k)] with x hs he
        rw [hs, Pi.smul_apply, smul_eq_mul, he]
      filter_upwards [hsum_smul, ae_all_iff.mpr hterm_ae] with x hss htae
      rw [hss, one_pow, one_mul, add_mul, Finset.sum_mul, Finset.sum_mul, add_assoc,
        ← Finset.sum_add_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by rw [htae k]; ring)
    have hi_sum := IntervalIntegrable.sum (Finset.range N) fun k _ ↦ hcont_xk k t
    have hi_sum' : IntervalIntegrable (fun x ↦ ∑ k ∈ Finset.range N,
        (lacTimeCoeff k t * intervalCosineMode 0 π (lacIdx k) x *
            iteratedDeriv 2 (fun s ↦ φ (s, x)) t +
          1 ^ 2 * ((-(lacTimeCoeff k t * lacFreq k)) •
            intervalCosineModeLp 0 π (lacIdx k)) x *
            iteratedDeriv 2 (fun y ↦ φ (t, y)) x)) volume 0 π := by
      convert hi_sum using 1; ext x; simp
    rw [hcongr, intervalIntegral.integral_add (hcont_x0 t) hi_sum',
      intervalIntegral.integral_finsetSum fun k _ ↦ hcont_xk k t]
  have hi_t0 : IntervalIntegrable
      (fun t ↦ ∫ x in (0 : ℝ)..π, (10 * iteratedDeriv 2 (fun s ↦ φ (s, x)) t)) volume 0 R :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_const.mul hd2t_c) 0 π).intervalIntegrable 0 R
  have hi_tk : ∀ k ∈ Finset.range N, IntervalIntegrable (fun t ↦ ∫ x in (0 : ℝ)..π,
      (lacTimeCoeff k t * intervalCosineMode 0 π (lacIdx k) x *
          iteratedDeriv 2 (fun s ↦ φ (s, x)) t +
        1 ^ 2 * ((-(lacTimeCoeff k t * lacFreq k)) •
          intervalCosineModeLp 0 π (lacIdx k)) x *
          iteratedDeriv 2 (fun y ↦ φ (t, y)) x)) volume 0 R := fun k _ ↦ by
    have hcongr_t : (fun t ↦ ∫ x in (0 : ℝ)..π,
        (lacTimeCoeff k t * intervalCosineMode 0 π (lacIdx k) x *
            iteratedDeriv 2 (fun s ↦ φ (s, x)) t +
          1 ^ 2 * ((-(lacTimeCoeff k t * lacFreq k)) •
            intervalCosineModeLp 0 π (lacIdx k)) x *
            iteratedDeriv 2 (fun y ↦ φ (t, y)) x)) =
        fun t ↦ ∫ x in (0 : ℝ)..π,
          (lacTimeCoeff k t * intervalCosineMode 0 π (lacIdx k) x *
              iteratedDeriv 2 (fun s ↦ φ (s, x)) t +
            (-(lacTimeCoeff k t * lacFreq k) * intervalCosineMode 0 π (lacIdx k) x) *
              iteratedDeriv 2 (fun y ↦ φ (t, y)) x) := by
      ext t
      rw [intervalIntegral.integral_of_le Real.pi_pos.le,
        intervalIntegral.integral_of_le Real.pi_pos.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul (-(lacTimeCoeff k t * lacFreq k))
          (intervalCosineModeLp 0 π (lacIdx k)),
        coeFn_intervalCosineModeLp 0 π (lacIdx k)] with x hs he
      rw [hs, Pi.smul_apply, smul_eq_mul, he, one_pow, one_mul]
    rw [hcongr_t]
    have ha := continuous_lacTimeCoeff k
    have hct : Continuous fun p : ℝ × ℝ ↦
        lacTimeCoeff k p.1 * intervalCosineMode 0 π (lacIdx k) p.2 *
            iteratedDeriv 2 (fun s ↦ φ (s, p.2)) p.1 +
          (-(lacTimeCoeff k p.1 * lacFreq k) *
            intervalCosineMode 0 π (lacIdx k) p.2) *
            iteratedDeriv 2 (fun y ↦ φ (p.1, y)) p.2 :=
      (((ha.comp continuous_fst).mul
        ((continuous_intervalCosineMode 0 π (lacIdx k)).comp continuous_snd)).mul
          hd2t_c).add
        ((((ha.comp continuous_fst).mul continuous_const).neg.mul
          ((continuous_intervalCosineMode 0 π (lacIdx k)).comp continuous_snd)).mul
          hd2x_c)
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hct 0 π
      ).intervalIntegrable 0 R
  have hi_sum_t : IntervalIntegrable (fun t ↦ ∑ k ∈ Finset.range N, ∫ x in (0 : ℝ)..π,
      (lacTimeCoeff k t * intervalCosineMode 0 π (lacIdx k) x *
          iteratedDeriv 2 (fun s ↦ φ (s, x)) t +
        1 ^ 2 * ((-(lacTimeCoeff k t * lacFreq k)) •
          intervalCosineModeLp 0 π (lacIdx k)) x *
          iteratedDeriv 2 (fun y ↦ φ (t, y)) x)) volume 0 R := by
    convert IntervalIntegrable.sum (Finset.range N) hi_tk using 1; ext t; simp
  have hcongr_F : (∫ t in (0 : ℝ)..R, ∫ x in (0 : ℝ)..π,
      (lacPartialU N t x * iteratedDeriv 2 (fun s ↦ φ (s, x)) t +
        1 ^ 2 * lacPartialUxx N t x * iteratedDeriv 2 (fun y ↦ φ (t, y)) x)) =
      (∫ t in (0 : ℝ)..R, ∫ x in (0 : ℝ)..π, (10 * iteratedDeriv 2 (fun s ↦ φ (s, x)) t)) +
      ∑ k ∈ Finset.range N, ∫ t in (0 : ℝ)..R, ∫ x in (0 : ℝ)..π,
        (lacTimeCoeff k t * intervalCosineMode 0 π (lacIdx k) x *
            iteratedDeriv 2 (fun s ↦ φ (s, x)) t +
          1 ^ 2 * ((-(lacTimeCoeff k t * lacFreq k)) •
            intervalCosineModeLp 0 π (lacIdx k)) x *
            iteratedDeriv 2 (fun y ↦ φ (t, y)) x) := by
    simp_rw [hsplit_t]
    rw [intervalIntegral.integral_add hi_t0 hi_sum_t, intervalIntegral.integral_finsetSum hi_tk]
  rw [hcongr_F, lac_weak_zero_mode hφ hR hvan]
  simp_rw [lac_weak_single_mode w hw_grad hφ hbc hR hvan]
  have hv₁_int : ∫ x in (0 : ℝ)..π, lacPartialV₁ N x * φ (0, x) =
      ∑ k ∈ Finset.range N, ∫ x in (0 : ℝ)..π,
        ((1 / 2 : ℝ) ^ (k + 1) * intervalCosineMode 0 π (lacIdx k) x) * φ (0, x) := by
    have hi_v : ∀ k ∈ Finset.range N, IntervalIntegrable (fun x ↦
        ((1 / 2 : ℝ) ^ (k + 1) * intervalCosineMode 0 π (lacIdx k) x) * φ (0, x))
        volume 0 π := fun k _ ↦
      ((continuous_const.mul (continuous_intervalCosineMode 0 π (lacIdx k))).mul
        (hφ.continuous.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
    rw [← intervalIntegral.integral_finsetSum hi_v,
      intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_of_le Real.pi_pos.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    have hss := ae_coeFn_finset_sum_smul (N := N) (fun k ↦ (1 / 2 : ℝ) ^ (k + 1))
      (fun k ↦ intervalCosineModeLp 0 π (lacIdx k))
      (fun k ↦ intervalCosineMode 0 π (lacIdx k))
      (fun k ↦ coeFn_intervalCosineModeLp 0 π (lacIdx k))
    filter_upwards [hss] with x hx
    dsimp only [lacPartialV₁]; rw [hx, Finset.sum_mul]
  rw [hv₁_int]; ring

private lemma norm_lacGrad_sub_partial_le
    (w : ℕ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) π, isOpen_Ioo⟩ 2 2)
    (hw_val : ∀ k, (TauCeti.Wkp.value 2 (w k) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 π)]
      intervalCosineMode 0 π (lacIdx k))
    (hw_d1 : ∀ k,
      (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (w k)) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo 0 π)]
      deriv (intervalCosineMode 0 π (lacIdx k)))
    (hw_d2 : ∀ k,
      (fun x ↦ TauCeti.Wkp.iteratedGradient 1 (w k) x 1) =ᵐ[volume.restrict (Ioo 0 π)]
      iteratedDeriv 2 (intervalCosineMode 0 π (lacIdx k)))
    (hw_grad : ∀ k,
      (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2 (w k)) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo 0 π)]
      fun x ↦ -(intervalCosineWaveNumber 0 π (lacIdx k) ^ 2) *
        intervalCosineMode 0 π (lacIdx k) x)
    (N : ℕ) (t : ℝ) :
    ‖TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2 (lacUH2 w t)) - lacPartialUxx N t‖ ≤
      (1 / 2 : ℝ) ^ N := by
  have hgrad_eq := lacUH2_grad_eq w hw_val hw_d1 hw_d2 hw_grad t
  have hs_g : Summable fun k : ℕ ↦ (-(lacTimeCoeff k t * lacFreq k)) •
      intervalCosineModeLp 0 π (lacIdx k) :=
    .of_norm_bounded hasSum_half_succ.summable fun k ↦ norm_lacGrad_term_le k t
  have hdiff_eq : TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2 (lacUH2 w t)) -
      lacPartialUxx N t =
      ∑' k : ℕ, (-(lacTimeCoeff (k + N) t * lacFreq (k + N))) •
        intervalCosineModeLp 0 π (lacIdx (k + N)) := by
    rw [hgrad_eq]; dsimp only [lacPartialUxx]
    exact sub_eq_of_eq_add' (hs_g.sum_add_tsum_nat_add N).symm
  rw [hdiff_eq]
  exact tsum_of_norm_bounded (hasSum_half_succ_shift N) fun k ↦ by
    simpa only [add_assoc] using norm_lacGrad_term_le (k + N) t

private lemma intervalIntegrable_lp_mul_continuous (g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) π)))
    {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (fun x ↦ 1 ^ 2 * g x * f x) volume 0 π := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) π)) := ⟨by simp⟩
  have hl : IntervalIntegrable g volume 0 π :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).mpr
      ((Lp.memLp g).integrable one_le_two)
  have hm := (hl.mul_continuousOn hf.continuousOn).const_mul (1 ^ 2)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le] at hm ⊢
  exact hm.congr (ae_of_all _ fun x ↦ by ring)

private lemma lac_weak_diff_split
    (g h : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) π)))
    {f₁ f₂ φ₀ : ℝ → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hh : (h : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) π)] f₂) (N : ℕ) (t : ℝ) :
    (∫ x in (0 : ℝ)..π,
        (lacU t x * f₁ x + 1 ^ 2 * g x * f₂ x + (0 : ℝ) * φ₀ x)) -
      (∫ x in (0 : ℝ)..π,
        (lacPartialU N t x * f₁ x + 1 ^ 2 * lacPartialUxx N t x * f₂ x)) =
      (∫ x in (0 : ℝ)..π, (lacU t x - lacPartialU N t x) * f₁ x) +
      ⟪g - lacPartialUxx N t, h⟫ := by
  have hu_c := continuous_lacU_slice t
  have huN_c := continuous_lacPartialU_slice N t
  have hi_inf : IntervalIntegrable (fun x ↦ lacU t x * f₁ x + 1 ^ 2 * g x * f₂ x) volume 0 π :=
    ((hu_c.mul hf₁).intervalIntegrable 0 π).add (intervalIntegrable_lp_mul_continuous g hf₂)
  have hi_N : IntervalIntegrable
      (fun x ↦ lacPartialU N t x * f₁ x + 1 ^ 2 * lacPartialUxx N t x * f₂ x) volume 0 π :=
    ((huN_c.mul hf₁).intervalIntegrable 0 π).add
      (intervalIntegrable_lp_mul_continuous (lacPartialUxx N t) hf₂)
  have hFinf : (∫ x in (0 : ℝ)..π, (lacU t x * f₁ x + 1 ^ 2 * g x * f₂ x + (0 : ℝ) * φ₀ x)) =
      ∫ x in (0 : ℝ)..π, (lacU t x * f₁ x + 1 ^ 2 * g x * f₂ x) :=
    intervalIntegral.integral_congr fun x _ ↦ by ring
  have hiA : IntervalIntegrable (fun x ↦ (lacU t x - lacPartialU N t x) * f₁ x) volume 0 π :=
    ((hu_c.sub huN_c).mul hf₁).intervalIntegrable 0 π
  have hiB : IntervalIntegrable
      (fun x ↦ (g - lacPartialUxx N t : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) π))) x * f₂ x)
      volume 0 π := by
    simpa only [one_pow, one_mul] using
      intervalIntegrable_lp_mul_continuous (g - lacPartialUxx N t) hf₂
  rw [hFinf, ← intervalIntegral.integral_sub hi_inf hi_N,
    ← intervalIntegral_lp_mul_ae (g - lacPartialUxx N t) h hh,
    ← intervalIntegral.integral_add hiA hiB,
    intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_of_le Real.pi_pos.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub g (lacPartialUxx N t)] with x hsub
  rw [hsub, Pi.sub_apply]; ring

private lemma lac_weak_unif_bound_of_grad
    (g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) π))) {N : ℕ} {t : ℝ}
    (hg : ‖g - lacPartialUxx N t‖ ≤ (1 / 2 : ℝ) ^ N)
    {φ₀ f₁ f₂ : ℝ → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    {Mφ : ℝ} (hMφ_nn : 0 ≤ Mφ)
    (hMφ₁ : ∀ x ∈ Icc (0 : ℝ) π, |f₁ x| ≤ Mφ)
    (hMφ₂ : ∀ x ∈ Icc (0 : ℝ) π, |f₂ x| ≤ Mφ) :
    |(∫ x in (0 : ℝ)..π, (lacU t x * f₁ x + 1 ^ 2 * g x * f₂ x + (0 : ℝ) * φ₀ x)) -
      (∫ x in (0 : ℝ)..π, (lacPartialU N t x * f₁ x + 1 ^ 2 * lacPartialUxx N t x * f₂ x))| ≤
      (π * Mφ + Real.sqrt π * Mφ) * (1 / 2 : ℝ) ^ N := by
  obtain ⟨hLp, hh_ae⟩ := exists_lp_of_continuous hf₂
  have hh_norm : ‖hLp‖ ≤ Real.sqrt π * Mφ := by
    refine norm_Lp_le_of_ae_bound hMφ_nn ?_
    filter_upwards [hh_ae, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [hx]; exact hMφ₂ x (Ioo_subset_Icc_self hxI)
  rw [lac_weak_diff_split g hLp hf₁ hf₂ hh_ae N t]
  have hpt1_bd : ∀ x ∈ Ι (0 : ℝ) π, ‖(lacU t x - lacPartialU N t x) * f₁ x‖ ≤
      Mφ * (1 / 2 : ℝ) ^ N := fun x hx ↦ by
    rw [uIoc_of_le Real.pi_pos.le] at hx
    have hle_u : |lacU t x - lacPartialU N t x| ≤ (1 / 2 : ℝ) ^ N := by
      rw [abs_sub_comm]; exact lacU_partial_sub_le N t x
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul hle_u (hMφ₁ x (Ioc_subset_Icc_self hx)) (abs_nonneg _)
      (by positivity)).trans_eq (mul_comm _ _)
  have hint1_bd : |∫ x in (0 : ℝ)..π, (lacU t x - lacPartialU N t x) * f₁ x| ≤
      π * Mφ * (1 / 2 : ℝ) ^ N := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt1_bd
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg Real.pi_pos.le] at h1
    linarith
  have hint2_bd : |⟪g - lacPartialUxx N t, hLp⟫| ≤ Real.sqrt π * Mφ * (1 / 2 : ℝ) ^ N :=
    (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul hg hh_norm (norm_nonneg _) (by positivity)).trans_eq (by ring))
  exact (abs_add_le _ _).trans (by linarith)

private lemma lac_weak_F_N_continuousOn {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {R : ℝ} (N : ℕ) :
    ContinuousOn (fun t ↦ ∫ x in (0 : ℝ)..π,
      (lacPartialU N t x * iteratedDeriv 2 (fun s ↦ φ (s, x)) t +
        1 ^ 2 * lacPartialUxx N t x * iteratedDeriv 2 (fun y ↦ φ (t, y)) x)) (Icc 0 R) := by
  obtain ⟨_, hd2t_c, hd2x_c⟩ := continuous_partial_time_derivs hφ
  have hcongr : (fun t ↦ ∫ x in (0 : ℝ)..π,
      (lacPartialU N t x * iteratedDeriv 2 (fun s ↦ φ (s, x)) t +
        1 ^ 2 * lacPartialUxx N t x * iteratedDeriv 2 (fun y ↦ φ (t, y)) x)) =
      fun t ↦ ∫ x in (0 : ℝ)..π,
        (lacPartialU N t x * iteratedDeriv 2 (fun s ↦ φ (s, x)) t +
          (∑ k ∈ Finset.range N, (-(lacTimeCoeff k t * lacFreq k)) *
            intervalCosineMode 0 π (lacIdx k) x) *
            iteratedDeriv 2 (fun y ↦ φ (t, y)) x) := by
    ext t
    rw [intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_of_le Real.pi_pos.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    have hss := ae_coeFn_finset_sum_smul (N := N) (fun k ↦ -(lacTimeCoeff k t * lacFreq k))
      (fun k ↦ intervalCosineModeLp 0 π (lacIdx k))
      (fun k ↦ intervalCosineMode 0 π (lacIdx k))
      (fun k ↦ coeFn_intervalCosineModeLp 0 π (lacIdx k))
    filter_upwards [hss] with x hx
    dsimp only [lacPartialUxx]; rw [hx]; ring
  rw [hcongr]
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (((continuous_lacPartialU_uncurry N).mul hd2t_c).add
      ((continuous_lacPartialUxx_uncurry N).mul hd2x_c)) 0 π).continuousOn

private lemma lac_weak_eq
    (w : ℕ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) π, isOpen_Ioo⟩ 2 2)
    (hw_val : ∀ k, (TauCeti.Wkp.value 2 (w k) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 π)]
      intervalCosineMode 0 π (lacIdx k))
    (hw_d1 : ∀ k,
      (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (w k)) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo 0 π)]
      deriv (intervalCosineMode 0 π (lacIdx k)))
    (hw_d2 : ∀ k,
      (fun x ↦ TauCeti.Wkp.iteratedGradient 1 (w k) x 1) =ᵐ[volume.restrict (Ioo 0 π)]
      iteratedDeriv 2 (intervalCosineMode 0 π (lacIdx k)))
    (hw_grad : ∀ k,
      (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2 (w k)) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo 0 π)]
      fun x ↦ -(intervalCosineWaveNumber 0 π (lacIdx k) ^ 2) *
        intervalCosineMode 0 π (lacIdx k) x)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hbc : ∀ t : ℝ, deriv (fun x ↦ φ (t, x)) 0 = 0 ∧ deriv (fun x ↦ φ (t, x)) π = 0) :
    (∫ t in Ioi (0 : ℝ), ∫ x in (0 : ℝ)..π,
      (lacU t x * iteratedDeriv 2 (fun s ↦ φ (s, x)) t +
        1 ^ 2 * TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2 (lacUH2 w t)) x *
          iteratedDeriv 2 (fun y ↦ φ (t, y)) x +
        (0 : ℝ) * φ (t, x))) -
      (∫ x in (0 : ℝ)..π, lacUt 0 x * φ (0, x)) +
      (∫ x in (0 : ℝ)..π, TauCeti.Wkp.value 2 (constWkp π 10) x *
        deriv (fun s ↦ φ (s, x)) 0) = 0 := by
  obtain ⟨R, hR, hvan⟩ := hasCompactSupport_time_cutoff hφc
  obtain ⟨_, hd2t_c, hd2x_c⟩ := continuous_partial_time_derivs hφ
  let F_N : ℕ → ℝ → ℝ := fun N t ↦ ∫ x in (0 : ℝ)..π,
    (lacPartialU N t x * iteratedDeriv 2 (fun s ↦ φ (s, x)) t +
      1 ^ 2 * lacPartialUxx N t x * iteratedDeriv 2 (fun y ↦ φ (t, y)) x)
  let F_inf : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..π,
    (lacU t x * iteratedDeriv 2 (fun s ↦ φ (s, x)) t +
      1 ^ 2 * TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2 (lacUH2 w t)) x *
        iteratedDeriv 2 (fun y ↦ φ (t, y)) x +
      (0 : ℝ) * φ (t, x))
  have hvan_F : ∀ t ≥ R, F_inf t = 0 := fun t ht ↦ by
    have h0 : (fun y : ℝ ↦ φ (t, y)) = 0 := funext fun y ↦ (hvan t ht y).1
    have hd2y : ∀ x : ℝ, iteratedDeriv 2 (fun y ↦ φ (t, y)) x = 0 := fun x ↦ by rw [h0]; simp
    dsimp only [F_inf]
    rw [show (∫ x in (0 : ℝ)..π,
        (lacU t x * iteratedDeriv 2 (fun s ↦ φ (s, x)) t +
          1 ^ 2 * TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2 (lacUH2 w t)) x *
            iteratedDeriv 2 (fun y ↦ φ (t, y)) x +
          (0 : ℝ) * φ (t, x))) = ∫ _ in (0 : ℝ)..π, (0 : ℝ) from
      intervalIntegral.integral_congr fun x _ ↦ by
        rw [(hvan t ht x).1, (hvan t ht x).2.2, hd2y x]; ring,
      intervalIntegral.integral_zero]
  have hK : IsCompact (Icc (0 : ℝ) R ×ˢ Icc (0 : ℝ) π) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨pM, _, hpM⟩ := hK.exists_isMaxOn
    ⟨(0, 0), ⟨⟨le_rfl, hR.le⟩, ⟨le_rfl, Real.pi_pos.le⟩⟩⟩
    ((hd2t_c.abs.add hd2x_c.abs).continuousOn)
  let Mφ : ℝ := |iteratedDeriv 2 (fun s ↦ φ (s, pM.2)) pM.1| +
    |iteratedDeriv 2 (fun y ↦ φ (pM.1, y)) pM.2| + 1
  have hMφ_bd : ∀ t ∈ Icc (0 : ℝ) R, ∀ x ∈ Icc (0 : ℝ) π,
      |iteratedDeriv 2 (fun s ↦ φ (s, x)) t| ≤ Mφ ∧
      |iteratedDeriv 2 (fun y ↦ φ (t, y)) x| ≤ Mφ := fun t ht x hx ↦ by
    have h1 : |iteratedDeriv 2 (fun s ↦ φ (s, x)) t| +
        |iteratedDeriv 2 (fun y ↦ φ (t, y)) x| ≤
        |iteratedDeriv 2 (fun s ↦ φ (s, pM.2)) pM.1| +
        |iteratedDeriv 2 (fun y ↦ φ (pM.1, y)) pM.2| := @hpM (t, x) ⟨ht, hx⟩
    exact ⟨by linarith [abs_nonneg (iteratedDeriv 2 (fun y ↦ φ (t, y)) x)],
      by linarith [abs_nonneg (iteratedDeriv 2 (fun s ↦ φ (s, x)) t)]⟩
  have hunif_F : ∀ N : ℕ, ∀ t ∈ Icc (0 : ℝ) R,
      |F_inf t - F_N N t| ≤ (π * Mφ + Real.sqrt π * Mφ) * (1 / 2 : ℝ) ^ N := fun N t ht ↦
    lac_weak_unif_bound_of_grad _ (norm_lacGrad_sub_partial_le w hw_val hw_d1 hw_d2 hw_grad N t)
      (hd2t_c.comp (continuous_const.prodMk continuous_id))
      (hd2x_c.comp (continuous_const.prodMk continuous_id))
      (by positivity) (fun x hx ↦ (hMφ_bd t ht x hx).1) (fun x hx ↦ (hMφ_bd t ht x hx).2)
  have hunif : TendstoUniformlyOn F_N F_inf atTop (Icc 0 R) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hpow0 : Tendsto (fun N : ℕ ↦ (π * Mφ + Real.sqrt π * Mφ) * (1 / 2 : ℝ) ^ N) atTop
        (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul
        (π * Mφ + Real.sqrt π * Mφ)
    filter_upwards [(tendsto_order.1 hpow0).2 ε hε] with N hN t ht
    rw [Real.dist_eq]
    exact (hunif_F N t ht).trans_lt hN
  have hF_N_cont : ∀ N : ℕ, ContinuousOn (F_N N) (Icc 0 R) := lac_weak_F_N_continuousOn hφ
  have hF_inf_cont : ContinuousOn F_inf (Icc 0 R) :=
    hunif.continuousOn (Frequently.of_forall hF_N_cont)
  have htend_int : Tendsto (fun N : ℕ ↦ ∫ t in (0 : ℝ)..R, F_N N t) atTop
      (𝓝 (∫ t in (0 : ℝ)..R, F_inf t)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have hbd : ∀ N : ℕ, ‖(∫ t in (0 : ℝ)..R, F_N N t) - ∫ t in (0 : ℝ)..R, F_inf t‖ ≤
        R * (π * Mφ + Real.sqrt π * Mφ) * (1 / 2 : ℝ) ^ N := fun N ↦ by
      rw [← intervalIntegral.integral_sub ((hF_N_cont N).intervalIntegrable_of_Icc hR.le)
        (hF_inf_cont.intervalIntegrable_of_Icc hR.le)]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := R)
        (C := (π * Mφ + Real.sqrt π * Mφ) * (1 / 2 : ℝ) ^ N) fun t ht ↦ by
          rw [uIoc_of_le hR.le] at ht
          rw [Real.norm_eq_abs, abs_sub_comm]
          exact hunif_F N t (Ioc_subset_Icc_self ht)
      rw [sub_zero, abs_of_nonneg hR.le] at hle
      linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ ↦ norm_nonneg _) hbd
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul
      (R * (π * Mφ + Real.sqrt π * Mφ))
  have hφ0_c : Continuous fun x ↦ φ (0, x) :=
    hφ.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨φ0Lp, hφ0_ae⟩ := exists_lp_of_continuous hφ0_c
  have hs_v₁ : Summable fun k : ℕ ↦
      (1 / 2 : ℝ) ^ (k + 1) • intervalCosineModeLp 0 π (lacIdx k) := by
    refine .of_norm_bounded hasSum_half_succ.summable fun k ↦ ?_
    have h0 := norm_lacTimeVel_smul_le k 0
    rwa [lacTimeVel, mul_zero, Real.cos_zero, mul_one] at h0
  have hv₁_eq : lacUt 0 =
      ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) • intervalCosineModeLp 0 π (lacIdx k) := by
    rw [lacUt]
    refine tsum_congr fun k ↦ ?_
    rw [lacTimeVel, mul_zero, Real.cos_zero, mul_one]
  have htend_v₁ : Tendsto lacPartialV₁ atTop (𝓝 (lacUt 0)) := by
    rw [hv₁_eq]; exact hs_v₁.hasSum.tendsto_sum_nat
  have htend_rhs : Tendsto (fun N : ℕ ↦ (∫ x in (0 : ℝ)..π, lacPartialV₁ N x * φ (0, x)) -
      (∫ x in (0 : ℝ)..π, TauCeti.Wkp.value 2 (constWkp π 10) x *
        deriv (fun s ↦ φ (s, x)) 0)) atTop
      (𝓝 ((∫ x in (0 : ℝ)..π, lacUt 0 x * φ (0, x)) -
        (∫ x in (0 : ℝ)..π, TauCeti.Wkp.value 2 (constWkp π 10) x *
          deriv (fun s ↦ φ (s, x)) 0))) := by
    rw [intervalIntegral_lp_mul_ae (lacUt 0) φ0Lp hφ0_ae]
    have hc : Continuous fun f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) π)) ↦ ⟪f, φ0Lp⟫ :=
      continuous_id.inner continuous_const
    exact ((hc.tendsto (lacUt 0) |>.comp htend_v₁).sub_const _).congr fun N ↦
      congrArg (· - _) (intervalIntegral_lp_mul_ae (lacPartialV₁ N) φ0Lp hφ0_ae).symm
  have heq_lim : ∫ t in (0 : ℝ)..R, F_inf t =
      (∫ x in (0 : ℝ)..π, lacUt 0 x * φ (0, x)) -
        (∫ x in (0 : ℝ)..π, TauCeti.Wkp.value 2 (constWkp π 10) x *
          deriv (fun s ↦ φ (s, x)) 0) :=
    tendsto_nhds_unique htend_int (htend_rhs.congr fun N ↦
      (lac_weak_partial_sum w hw_grad hφ hbc hR hvan N).symm)
  rw [setIntegral_Ioi_eq_intervalIntegral_of_vanish hR hvan_F]
  change (∫ t in (0 : ℝ)..R, F_inf t) - (∫ x in (0 : ℝ)..π, lacUt 0 x * φ (0, x)) +
      (∫ x in (0 : ℝ)..π, TauCeti.Wkp.value 2 (constWkp π 10) x *
        deriv (fun s ↦ φ (s, x)) 0) = 0
  linarith [heq_lim]

end LacunaryWeakPDE

section LacunaryEnergyAndModes

private lemma inner_lac_tsum_lacIdx {c : ℕ → ℝ}
    (hs : Summable fun j : ℕ ↦ c j • intervalCosineModeLp 0 π (lacIdx j)) (k : ℕ) :
    ⟪intervalCosineModeLp 0 π (lacIdx k),
      ∑' j : ℕ, c j • intervalCosineModeLp 0 π (lacIdx j)⟫ = c k := by
  have hts : ⟪intervalCosineModeLp 0 π (lacIdx k),
      ∑' j : ℕ, c j • intervalCosineModeLp 0 π (lacIdx j)⟫ =
      ∑' j : ℕ, (innerSL ℝ (intervalCosineModeLp 0 π (lacIdx k)))
        (c j • intervalCosineModeLp 0 π (lacIdx j)) := by
    simpa only [innerSL_apply_apply] using
      ((innerSL ℝ (intervalCosineModeLp 0 π (lacIdx k))).hasSum hs.hasSum).tsum_eq.symm
  have hterm : (fun j : ℕ ↦ (innerSL ℝ (intervalCosineModeLp 0 π (lacIdx k)))
      (c j • intervalCosineModeLp 0 π (lacIdx j))) =
      fun j : ℕ ↦ if j = k then c k else 0 := by
    ext j
    rw [innerSL_apply_apply, real_inner_smul_right,
      inner_intervalCosineModeLp Real.pi_pos (lacIdx k) (lacIdx j)]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, lacIdx_strictMono.injective.ne (Ne.symm hjk)]
  rw [hts, hterm, tsum_ite_eq]

private lemma inner_lac_tsum_ne {c : ℕ → ℝ}
    (hs : Summable fun j : ℕ ↦ c j • intervalCosineModeLp 0 π (lacIdx j))
    {n : ℕ} (hne : ∀ k, n ≠ lacIdx k) :
    ⟪intervalCosineModeLp 0 π n,
      ∑' j : ℕ, c j • intervalCosineModeLp 0 π (lacIdx j)⟫ = 0 := by
  have hts : ⟪intervalCosineModeLp 0 π n,
      ∑' j : ℕ, c j • intervalCosineModeLp 0 π (lacIdx j)⟫ =
      ∑' j : ℕ, (innerSL ℝ (intervalCosineModeLp 0 π n))
        (c j • intervalCosineModeLp 0 π (lacIdx j)) := by
    simpa only [innerSL_apply_apply] using
      ((innerSL ℝ (intervalCosineModeLp 0 π n)).hasSum hs.hasSum).tsum_eq.symm
  have hterm : (fun j : ℕ ↦ (innerSL ℝ (intervalCosineModeLp 0 π n))
      (c j • intervalCosineModeLp 0 π (lacIdx j))) = fun _ ↦ 0 := by
    ext j
    rw [innerSL_apply_apply, real_inner_smul_right,
      inner_intervalCosineModeLp Real.pi_pos n (lacIdx j)]
    simp [hne j]
  rw [hts, hterm, tsum_zero]

private lemma lacUt_repr_eq_lacIdx (t : ℝ) (k : ℕ) :
    (intervalCosineBasis Real.pi_pos).repr (lacUt t) (lacIdx k) = lacTimeVel k t := by
  rw [(intervalCosineBasis Real.pi_pos).repr_apply_apply,
    intervalCosineBasis_apply, lacUt]
  exact inner_lac_tsum_lacIdx
    (.of_norm_bounded hasSum_half_succ.summable fun j ↦ norm_lacTimeVel_smul_le j t) k

private lemma lacUt_repr_eq_zero_of_ne (t : ℝ) {n : ℕ} (hne : ∀ k, n ≠ lacIdx k) :
    (intervalCosineBasis Real.pi_pos).repr (lacUt t) n = 0 := by
  rw [(intervalCosineBasis Real.pi_pos).repr_apply_apply,
    intervalCosineBasis_apply, lacUt]
  exact inner_lac_tsum_ne
    (.of_norm_bounded hasSum_half_succ.summable fun j ↦ norm_lacTimeVel_smul_le j t) hne

private lemma lacU_repr_eq_lacIdx (w : ℕ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) π, isOpen_Ioo⟩ 2 2)
    (hw_val : ∀ k, (TauCeti.Wkp.value 2 (w k) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 π)]
      intervalCosineMode 0 π (lacIdx k))
    (hw_d1 : ∀ k,
      (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (w k)) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo 0 π)]
      deriv (intervalCosineMode 0 π (lacIdx k)))
    (hw_d2 : ∀ k,
      (fun x ↦ TauCeti.Wkp.iteratedGradient 1 (w k) x 1) =ᵐ[volume.restrict (Ioo 0 π)]
      iteratedDeriv 2 (intervalCosineMode 0 π (lacIdx k))) (t : ℝ) (k : ℕ) :
    (intervalCosineBasis Real.pi_pos).repr (TauCeti.Wkp.value 2 (lacUH2 w t)) (lacIdx k) =
      lacTimeCoeff k t := by
  have hk_ne : lacIdx k ≠ 0 := by have := one_lt_lacIdx k; omega
  have h0 : ⟪intervalCosineModeLp 0 π (lacIdx k), constLp π 10⟫ = 0 := by
    have hr := intervalCosineBasis_repr_constLp Real.pi_pos 10 (lacIdx k)
    rw [(intervalCosineBasis Real.pi_pos).repr_apply_apply,
      intervalCosineBasis_apply] at hr
    simpa [hk_ne] using hr
  rw [lacUH2_value_eq w hw_val hw_d1 hw_d2 t,
    (intervalCosineBasis Real.pi_pos).repr_apply_apply,
    intervalCosineBasis_apply, inner_add_right, h0, zero_add]
  exact inner_lac_tsum_lacIdx (summable_lacTimeCoeff_smul_modeLp t) k

private lemma lacU_repr_eq_zero_of_ne (w : ℕ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) π, isOpen_Ioo⟩ 2 2)
    (hw_val : ∀ k, (TauCeti.Wkp.value 2 (w k) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 π)]
      intervalCosineMode 0 π (lacIdx k))
    (hw_d1 : ∀ k,
      (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (w k)) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo 0 π)]
      deriv (intervalCosineMode 0 π (lacIdx k)))
    (hw_d2 : ∀ k,
      (fun x ↦ TauCeti.Wkp.iteratedGradient 1 (w k) x 1) =ᵐ[volume.restrict (Ioo 0 π)]
      iteratedDeriv 2 (intervalCosineMode 0 π (lacIdx k)))
    (t : ℝ) {n : ℕ} (hn : 0 < n) (hne : ∀ k, n ≠ lacIdx k) :
    (intervalCosineBasis Real.pi_pos).repr (TauCeti.Wkp.value 2 (lacUH2 w t)) n = 0 := by
  have h0 : ⟪intervalCosineModeLp 0 π n, constLp π 10⟫ = 0 := by
    have hr := intervalCosineBasis_repr_constLp Real.pi_pos 10 n
    rw [(intervalCosineBasis Real.pi_pos).repr_apply_apply,
      intervalCosineBasis_apply] at hr
    simpa [hn.ne'] using hr
  rw [lacUH2_value_eq w hw_val hw_d1 hw_d2 t,
    (intervalCosineBasis Real.pi_pos).repr_apply_apply,
    intervalCosineBasis_apply, inner_add_right, h0, zero_add]
  exact inner_lac_tsum_ne (summable_lacTimeCoeff_smul_modeLp t) hne

private def lacEnergyTerm (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, if n = lacIdx k then (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (k + 1) else 0

private lemma lacEnergyTerm_lacIdx (k : ℕ) :
    lacEnergyTerm (lacIdx k) = (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (k + 1) := by
  rw [lacEnergyTerm, Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [lacIdx_strictMono.injective.ne hjk.symm]
  · intro hk; exact absurd (Finset.mem_range.mpr (lt_lacIdx k)) hk

private lemma lacEnergyTerm_eq_zero_of_ne {n : ℕ} (hne : ∀ k, n ≠ lacIdx k) :
    lacEnergyTerm n = 0 :=
  Finset.sum_eq_zero fun k _ ↦ by simp [hne k]

private lemma lac_energy_eq
    (w : ℕ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) π, isOpen_Ioo⟩ 2 2)
    (hw_val : ∀ k, (TauCeti.Wkp.value 2 (w k) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 π)]
      intervalCosineMode 0 π (lacIdx k))
    (hw_d1 : ∀ k,
      (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (w k)) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo 0 π)]
      deriv (intervalCosineMode 0 π (lacIdx k)))
    (hw_d2 : ∀ k,
      (fun x ↦ TauCeti.Wkp.iteratedGradient 1 (w k) x 1) =ᵐ[volume.restrict (Ioo 0 π)]
      iteratedDeriv 2 (intervalCosineMode 0 π (lacIdx k)))
    (hbc : ∀ t : ℝ,
      TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos (lacUH2 w t)
          ⟨0, left_mem_Icc.2 Real.pi_pos.le⟩ = 0 ∧
      TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos (lacUH2 w t)
          ⟨π, right_mem_Icc.2 Real.pi_pos.le⟩ = 0) (t : ℝ) :
    beamEnergy π 1 1 (lacUt t)
        (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2 (lacUH2 w t))) (lacU t) =
      π / 2 + 1 / 6 := by
  have hphi_int : IntervalIntegrable (fun x ↦ phiPotential 1 (lacU t x)) volume 0 π :=
    ((continuous_phiPotential 1).comp (continuous_lacU_slice t)).intervalIntegrable _ _
  have hphi_eq : ∫ x in (0 : ℝ)..π, phiPotential 1 (lacU t x) = π / 2 := by
    have hcongr : ∫ x in (0 : ℝ)..π, phiPotential 1 (lacU t x) = ∫ _ in (0 : ℝ)..π, (1 / 2 : ℝ) :=
      intervalIntegral.integral_congr fun x _ ↦ by
        simp [phiPotential_of_one_lt_abs (lacU_one_lt_abs t x)]
    rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  have hkb := hasSum_kinetic_plus_bending (κ₁ := 1) Real.pi_pos (lacUH2 w t)
    (hbc t).1 (hbc t).2 (lacUt t)
  have hterm : ∀ n : ℕ,
      ((intervalCosineBasis Real.pi_pos).repr (lacUt t) n ^ 2 +
        1 ^ 2 * intervalCosineWaveNumber 0 π n ^ 4 *
          (intervalCosineBasis Real.pi_pos).repr
            (TauCeti.Wkp.value 2 (lacUH2 w t)) n ^ 2) / 2 = lacEnergyTerm n := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0
      have hne : ∀ k, 0 ≠ lacIdx k := fun k hk ↦ by have := one_lt_lacIdx k; omega
      rw [lacUt_repr_eq_zero_of_ne t hne, lacEnergyTerm_eq_zero_of_ne hne]
      simp [intervalCosineWaveNumber_zero]
    · by_cases hex : ∃ k, n = lacIdx k
      · obtain ⟨k, rfl⟩ := hex
        rw [lacUt_repr_eq_lacIdx t k, lacU_repr_eq_lacIdx w hw_val hw_d1 hw_d2 t k,
          lacEnergyTerm_lacIdx k, show intervalCosineWaveNumber 0 π (lacIdx k) ^ 4 =
            lacFreq k ^ 2 by rw [← waveNumber_lacIdx_sq]; ring]
        dsimp only [lacTimeVel, lacTimeCoeff]
        calc
          (((1 / 2 : ℝ) ^ (k + 1) * Real.cos (lacFreq k * t)) ^ 2 +
              1 ^ 2 * lacFreq k ^ 2 * (lacAmp k * Real.sin (lacFreq k * t)) ^ 2) / 2
              = (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ (k + 1)) ^ 2 * Real.cos (lacFreq k * t) ^ 2 +
                  (lacAmp k * lacFreq k) ^ 2 * Real.sin (lacFreq k * t) ^ 2) := by ring
          _ = (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ (k + 1)) ^ 2 *
                (Real.sin (lacFreq k * t) ^ 2 + Real.cos (lacFreq k * t) ^ 2)) := by
                rw [lacAmp_mul_lacFreq]; ring
          _ = (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (k + 1) := by
                rw [Real.sin_sq_add_cos_sq, mul_one, ← pow_mul, mul_comm (k + 1) 2, pow_mul]
                norm_num
      · have hne : ∀ k, n ≠ lacIdx k := fun k hk ↦ hex ⟨k, hk⟩
        rw [lacUt_repr_eq_zero_of_ne t hne,
          lacU_repr_eq_zero_of_ne w hw_val hw_d1 hw_d2 t (Nat.pos_of_ne_zero hn0) hne,
          lacEnergyTerm_eq_zero_of_ne hne]; simp
  have hkb' := hkb.congr_fun fun n ↦ (hterm n).symm
  have hsum_quarter : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (k + 1)) (1 / 6) := by
    convert hasSum_quarter_succ.mul_left (1 / 2) using 1; norm_num
  have hinj_sum := (lacIdx_strictMono.injective.hasSum_iff (f := lacEnergyTerm) (a := 1 / 6)
    fun n hn ↦ lacEnergyTerm_eq_zero_of_ne fun k hk ↦ hn ⟨k, hk.symm⟩).mp
    (hsum_quarter.congr_fun fun k ↦ lacEnergyTerm_lacIdx k)
  rw [beamEnergy_eq_split Real.pi_pos (lacUt t)
    (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2 (lacUH2 w t))) hphi_int, hphi_eq,
    hkb'.unique hinj_sum]; ring

/-- Exact modal coordinate of `lacU` at the lacunary mode index `lacIdx k`. -/
theorem lacU_modeCoeff_eq (k : ℕ) (t : ℝ) :
    modeCoeff π lacU (lacIdx k) t = lacAmp k * Real.sin (lacFreq k * t) := by
  choose w hw_val hw_d1 hw_d2 _ _ _ using fun j ↦ intervalCosineMode_wkp Real.pi_pos (lacIdx j)
  rw [modeCoeff_eq_repr_of_ae Real.pi_pos (lacUH2_value_ae w hw_val hw_d1 hw_d2 t) (lacIdx k),
    lacU_repr_eq_lacIdx w hw_val hw_d1 hw_d2 t k]; rfl

/-- `lacU` is a globally detached dissipative weak solution on `(0, π)` with `κ₁ = κ₂ = 1`. -/
theorem lac_isDissipativeSolution_witness :
    ∃ (v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) π, isOpen_Ioo⟩ 2 2)
      (v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) π)))
      (uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) π, isOpen_Ioo⟩ 2 2)
      (u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) π))) (h_u : ℝ → ℝ → ℝ),
      IsDissipativeSolution π 1 1 Real.pi_pos v₀ v₁ lacU uH2 u_t h_u := by
  choose w hw_val hw_d1 hw_d2 hw_grad hw_bc0 hw_bcL using
    fun j ↦ intervalCosineMode_wkp Real.pi_pos (lacIdx j)
  obtain ⟨hmem_ut, hmem_uxx, hmem_uH2, hbc⟩ :=
    lac_memLp_and_neumann w hw_val hw_d1 hw_d2 hw_grad hw_bc0 hw_bcL
  have hE0 : beamInitialEnergy π 1 1 (constWkp π 10) (lacUt 0) = π / 2 + 1 / 6 := by
    have h0_eq : lacUH2 w 0 = constWkp π 10 := by
      rw [lacUH2, show (fun k ↦ lacTimeCoeff k 0 • w k) = fun _ ↦ 0 by ext1; simp [lacTimeCoeff],
        tsum_zero, add_zero]
    have hu0_eq : lacU 0 = fun _ ↦ 10 := by
      ext x; rw [lacU, show (fun k ↦ lacTimeCoeff k 0 *
        intervalCosineMode 0 π (lacIdx k) x) = fun _ ↦ 0 by ext1; simp [lacTimeCoeff],
        tsum_zero, add_zero]
    rw [show beamInitialEnergy π 1 1 (constWkp π 10) (lacUt 0) = beamEnergy π 1 1 (lacUt 0)
        (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 π 2 (lacUH2 w 0))) (lacU 0) by
      rw [beamInitialEnergy_def, h0_eq, beamEnergy_def, beamEnergy_def,
        intervalIntegral.integral_of_le Real.pi_pos.le,
        intervalIntegral.integral_of_le Real.pi_pos.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, value_constWkp]
      refine integral_congr_ae ?_; filter_upwards [coeFn_constLp π 10] with x hx; rw [hx, hu0_eq],
      lac_energy_eq w hw_val hw_d1 hw_d2 hbc 0]
  refine ⟨constWkp π 10, lacUt 0, lacUH2 w, lacUt, fun _ _ ↦ 0, ?_⟩
  rw [isDissipativeSolution_iff]
  exact ⟨lacU_continuous.continuousOn, ae_of_all _ (lacUH2_value_ae w hw_val hw_d1 hw_d2),
    lacUH2_hasWeakLineDerivOn w hw_val hw_d1 hw_d2, hmem_ut, hmem_uxx, hmem_uH2,
    ae_of_all _ hbc, (continuous_const : Continuous fun _ : ℝ × ℝ ↦ (0 : ℝ)).aestronglyMeasurable,
    ae_of_all _ fun ⟨t, x⟩ ↦
      (inFilippovSubdiffPhiPrime_of_one_lt_abs (lacU_one_lt_abs t x)).mpr rfl,
    fun φ hφ hφc hbcφ ↦ lac_weak_eq w hw_val hw_d1 hw_d2 hw_grad hφ hφc hbcφ,
    ae_of_all _ fun t ↦ by rw [lac_energy_eq w hw_val hw_d1 hw_d2 hbc t, hE0]⟩

end LacunaryEnergyAndModes

end Papers.arxiv_2011_05246

end
