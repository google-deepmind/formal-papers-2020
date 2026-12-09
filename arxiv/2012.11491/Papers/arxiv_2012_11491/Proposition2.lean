module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid Berezansky, Elena Braverman,
   "Solution estimates and stability tests for linear neutral differential equations",
   arXiv:2012.11491v1, https://arxiv.org/abs/2012.11491, DOI:
===
   https://doi.org/10.1016/j.aml.2020.106515. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_11491.Defs
public import Papers.arxiv_2012_11491.WellPosedness
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Proposition 2: Neumann-Series Exponential Stability Test

This module proves Proposition 2 (Section 1) of Berezansky and Braverman's
paper *Solution estimates and stability tests for linear neutral differential equations*
(`arXiv:2012.11491`), unconditionally under standard Lean axioms, together with a non-vacuity
witness on a genuine neutral equation (`proposition5_2_hypotheses_inhabited`).

The proof establishes a local Bohl–Perron exponential stability principle from uniform a priori
bounds, expands the neutral equation via the Neumann inverse `(I - S)⁻¹`, bounds solutions on an
initial strip by subinterval stepping, and closes a contraction estimate via the integrating factor
associated with `c = (I - S)⁻¹ b`.
-/

public section

namespace Papers.arxiv_2012_11491

open MeasureTheory Set Filter
open scoped Topology ENNReal

/-! ### Measure, continuity, integrating-factor, and Neumann-series helpers -/

private lemma essBoundedOn_sub {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : EssBoundedOn f S) (hg : EssBoundedOn g S) : EssBoundedOn (f - g) S :=
  essBoundedOn_of_ae_le (C := essSupNorm f S + essSupNorm g S) <| by
    filter_upwards [ae_abs_le_essSupNorm hf, ae_abs_le_essSupNorm hg] with t hft hgt
    exact (abs_sub (f t) (g t)).trans (add_le_add hft hgt)

private lemma essBoundedOn_of_continuousOn_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) : EssBoundedOn f (Icc a b) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine essBoundedOn_of_ae_le (C := C) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  simpa only [Real.norm_eq_abs] using hC t ht

private lemma abs_le_essSupNorm_of_continuousOn {f : ℝ → ℝ} {a b u : ℝ}
    (hab : a < b) (hf : ContinuousOn f (Icc a b)) (hu : u ∈ Icc a b) :
    |f u| ≤ essSupNorm f (Icc a b) := by
  by_contra hlt
  push Not at hlt
  set M := essSupNorm f (Icc a b)
  have hopen : ∀ᶠ x in 𝓝[Icc a b] u, M < |f x| :=
    (continuous_abs.comp_continuousOn hf).continuousWithinAt hu (Ioi_mem_nhds hlt)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hopen
  obtain ⟨δ, hδ, hball⟩ := hopen
  have hpos_meas : 0 < volume.restrict (Icc a b) {x | M < |f x|} := by
    rw [Measure.restrict_apply' measurableSet_Icc]
    by_cases hub : u < b
    · have hur : u < min b (u + δ) := lt_min hub (by linarith)
      have hsub : Ioo u (min b (u + δ)) ⊆ {x | M < |f x|} ∩ Icc a b := fun x hx => by
        have hIcc : x ∈ Icc a b := ⟨hu.1.trans hx.1.le, hx.2.le.trans (min_le_left _ _)⟩
        refine ⟨hball ?_ hIcc, hIcc⟩
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
        linarith [hx.2, min_le_right b (u + δ)]
      exact lt_of_lt_of_le
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hur))
        (measure_mono hsub)
    · have hueq : u = b := le_antisymm hu.2 (not_lt.mp hub)
      have hlb : max a (b - δ) < b := max_lt hab (by linarith)
      have hsub : Ioo (max a (b - δ)) b ⊆ {x | M < |f x|} ∩ Icc a b := fun x hx => by
        have hIcc : x ∈ Icc a b := ⟨(le_max_left _ _).trans hx.1.le, hx.2.le⟩
        refine ⟨hball ?_ hIcc, hIcc⟩
        rw [hueq, Real.dist_eq, abs_of_neg (sub_neg.mpr hx.2)]
        linarith [hx.1, le_max_right a (b - δ)]
      exact lt_of_lt_of_le
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlb))
        (measure_mono hsub)
  have hzero : volume.restrict (Icc a b) {x | M < |f x|} = 0 := by
    have : {x | M < |f x|} = {x | ¬(|f x| ≤ M)} := by ext x; simp [not_le]
    rw [this]
    exact ae_iff.mp (ae_abs_le_essSupNorm (essBoundedOn_of_continuousOn_Icc hf))
  exact hpos_meas.ne' hzero

private lemma intervalIntegrable_of_essBoundedOn' {u : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hm : AEStronglyMeasurable u (volume.restrict (Icc a b))) (hb : EssBoundedOn u (Icc a b)) :
    IntervalIntegrable u volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hle : volume.restrict (Ioc a b) ≤ volume.restrict (Icc a b) :=
    Measure.restrict_mono Ioc_subset_Icc_self le_rfl
  refine Integrable.mono' (integrableOn_const (C := essSupNorm u (Icc a b))
    (hs := measure_Ioc_lt_top.ne)) (hm.mono_measure hle) ?_
  filter_upwards [ae_mono hle (ae_abs_le_essSupNorm hb)] with t ht
  simpa [Real.norm_eq_abs] using ht

private lemma integral_exp_primitive_mul_eq' {q : ℝ → ℝ} {s u : ℝ}
    (hq : IntervalIntegrable q volume s u) :
    ∫ ξ in s..u, Real.exp (∫ r in u..ξ, q r) * q ξ = 1 - Real.exp (∫ r in u..s, q r) := by
  let P : ℝ → ℝ := fun ξ => ∫ r in u..ξ, q r
  let E : ℝ → ℝ := fun ξ => Real.exp (P ξ)
  have hE_ac : AbsolutelyContinuousOnInterval E s u :=
    (hq.absolutelyContinuousOnInterval_intervalIntegral right_mem_uIcc).comp_of_contDiffAt
      (fun _ _ => Real.contDiff_exp.contDiffAt)
  have hE_deriv : ∀ᵐ ξ, ξ ∈ uIoc s u → HasDerivAt E (E ξ * q ξ) ξ := by
    filter_upwards [hq.ae_hasDerivAt_integral] with ξ hξ hmem
    exact (hξ (Ioc_subset_Icc_self hmem) u right_mem_uIcc).exp
  have hEu : E u = 1 := by simp [E, P]
  simpa [E, P, hEu] using hE_ac.integral_eq_sub_of_ae_hasDerivAt hE_deriv

private lemma neutralShiftOp_iter_sub' {a g : ℝ → ℝ} {t₀ : ℝ} (f₁ f₂ : ℝ → ℝ) :
    ∀ n : ℕ, ∀ t : ℝ, (neutralShiftOp a g t₀)^[n] (f₁ - f₂) t =
      (neutralShiftOp a g t₀)^[n] f₁ t - (neutralShiftOp a g t₀)^[n] f₂ t
  | 0, _ => rfl
  | n + 1, t => by
    simp only [Function.iterate_succ_apply']
    rw [show (neutralShiftOp a g t₀)^[n] (f₁ - f₂) =
        (neutralShiftOp a g t₀)^[n] f₁ - (neutralShiftOp a g t₀)^[n] f₂ from
        funext (neutralShiftOp_iter_sub' f₁ f₂ n), neutralShiftOp_sub]

private lemma ae_neumannSeries_sub {a g f₁ f₂ : ℝ → ℝ} {t₀ t₁ : ℝ}
    (ha_bdd : EssBoundedOn a (Ici t₀)) (ha_lt : essSupNorm a (Ici t₀) < 1)
    (hg_qmp : QuasiMeasurePreserving g (volume.restrict (Ici t₀)) volume)
    (hg_le : ∀ t ≥ t₀, g t ≤ t)
    (hf₁ : EssBoundedOn f₁ (Icc t₀ t₁)) (hf₂ : EssBoundedOn f₂ (Icc t₀ t₁)) :
    ∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
      neumannSeries a g t₀ (f₁ - f₂) t =
        neumannSeries a g t₀ f₁ t - neumannSeries a g t₀ f₂ t := by
  have hs₁ := (ae_summable_and_abs_neumannSeries_le ha_bdd ha_lt hg_qmp hg_le hf₁).mono
    fun _ h => h.1.of_abs
  have hs₂ := (ae_summable_and_abs_neumannSeries_le ha_bdd ha_lt hg_qmp hg_le hf₂).mono
    fun _ h => h.1.of_abs
  filter_upwards [hs₁, hs₂] with t h₁ h₂
  simp only [neumannSeries_def, neutralShiftOp_iter_sub']
  exact h₁.tsum_sub h₂

private lemma ae_neumannSeries_congr_ae {a g f₁ f₂ : ℝ → ℝ} {t₀ t₁ : ℝ}
    (ha_bdd : EssBoundedOn a (Ici t₀)) (ha_lt : essSupNorm a (Ici t₀) < 1)
    (hg_qmp : QuasiMeasurePreserving g (volume.restrict (Ici t₀)) volume)
    (hg_le : ∀ t ≥ t₀, g t ≤ t)
    (hf₁ : EssBoundedOn f₁ (Icc t₀ t₁)) (hf₂ : EssBoundedOn f₂ (Icc t₀ t₁))
    (heq : f₁ =ᵐ[volume.restrict (Icc t₀ t₁)] f₂) :
    neumannSeries a g t₀ f₁ =ᵐ[volume.restrict (Icc t₀ t₁)] neumannSeries a g t₀ f₂ := by
  have hdiff_bdd : EssBoundedOn (f₁ - f₂) (Icc t₀ t₁) :=
    essBoundedOn_of_ae_le (C := 0) (heq.mono fun t ht => by simp [ht])
  have hdiff_zero : essSupNorm (f₁ - f₂) (Icc t₀ t₁) = 0 :=
    le_antisymm (essSupNorm_le_of_ae_le le_rfl (heq.mono fun t ht => by simp [ht]))
      (essSupNorm_nonneg _ _)
  filter_upwards [ae_neumannSeries_sub ha_bdd ha_lt hg_qmp hg_le hf₁ hf₂,
    ae_summable_and_abs_neumannSeries_le ha_bdd ha_lt hg_qmp hg_le hdiff_bdd] with t hsub hle
  have h0 : neumannSeries a g t₀ (f₁ - f₂) t = 0 :=
    abs_nonpos_iff.mp (by simpa [hdiff_zero] using hle.2)
  linarith

private lemma ae_neumannSeries_left_inv {a g v : ℝ → ℝ} {t₀ t₁ : ℝ}
    (ha_bdd : EssBoundedOn a (Ici t₀)) (ha_lt : essSupNorm a (Ici t₀) < 1)
    (hg_qmp : QuasiMeasurePreserving g (volume.restrict (Ici t₀)) volume)
    (hg_le : ∀ t ≥ t₀, g t ≤ t) (hv : EssBoundedOn v (Icc t₀ t₁)) :
    neumannSeries a g t₀ (v - neutralShiftOp a g t₀ v) =ᵐ[volume.restrict (Icc t₀ t₁)] v := by
  set f : ℝ → ℝ := v - neutralShiftOp a g t₀ v
  have hf : EssBoundedOn f (Icc t₀ t₁) :=
    essBoundedOn_sub hv (essBoundedOn_neutralShiftOp ha_bdd hg_qmp hg_le hv)
  set w : ℝ → ℝ := neumannSeries a g t₀ f - v
  have hw_bdd : EssBoundedOn w (Icc t₀ t₁) :=
    essBoundedOn_sub (essBoundedOn_neumannSeries ha_bdd ha_lt hg_qmp hg_le hf) hv
  have hw_eq : w =ᵐ[volume.restrict (Icc t₀ t₁)] neutralShiftOp a g t₀ w := by
    filter_upwards [ae_neumannSeries_sub_shift ha_bdd ha_lt hg_qmp hg_le hf] with t ht
    have hsub := neutralShiftOp_sub a g t₀ (neumannSeries a g t₀ f) v t
    simp only [w, f, Pi.sub_apply] at ht hsub ⊢
    linarith
  have hnorm_le : essSupNorm w (Icc t₀ t₁) ≤ essSupNorm a (Ici t₀) * essSupNorm w (Icc t₀ t₁) :=
    calc essSupNorm w (Icc t₀ t₁)
        = essSupNorm (neutralShiftOp a g t₀ w) (Icc t₀ t₁) := essSupNorm_congr_ae hw_eq
      _ ≤ essSupNorm a (Ici t₀) * essSupNorm w (Icc t₀ t₁) :=
          essSupNorm_neutralShiftOp_le ha_bdd hg_qmp hg_le hw_bdd
  have hnorm0 : essSupNorm w (Icc t₀ t₁) = 0 := by
    have := essSupNorm_nonneg w (Icc t₀ t₁); nlinarith
  filter_upwards [ae_abs_le_essSupNorm hw_bdd] with t ht
  rw [hnorm0] at ht
  exact sub_eq_zero.mp (abs_nonpos_iff.mp ht)

/-! ### Exponential stability from fundamental estimate and Bohl–Perron perturbation -/

private lemma neutralShiftOp_iter_eq_zero_of_support {a g r : ℝ → ℝ} {t₀ σ d : ℝ}
    (hσ : 0 ≤ σ) (hd : 0 ≤ d)
    (hg_sub : ∀ t ≥ t₀, t - g t ≤ σ) (hr : ∀ u ≥ t₀ + d, r u = 0) :
    ∀ n : ℕ, ∀ s : ℝ, t₀ + n * σ + d ≤ s → (neutralShiftOp a g t₀)^[n] r s = 0
  | 0, s, hs => hr s (by simpa using hs)
  | n + 1, s, hs => by
    rw [Function.iterate_succ_apply', neutralShiftOp_apply]
    split_ifs with hge
    · have hts : t₀ ≤ s := by
        have : (0 : ℝ) ≤ (n + 1 : ℕ) * σ := mul_nonneg (Nat.cast_nonneg _) hσ
        linarith
      have hgs : t₀ + n * σ + d ≤ g s := by
        have := hg_sub s hts; push_cast at hs; linarith
      rw [neutralShiftOp_iter_eq_zero_of_support hσ hd hg_sub hr n (g s) hgs, mul_zero]
    · rfl

private lemma ae_abs_neumannSeries_exp_decay {m : ℕ} {E : NeutralEq m} {tBase t₀ t d R α : ℝ}
    {r : ℝ → ℝ} (hE : E.Admissible tBase) (ht₀ : tBase ≤ t₀) (hd : 0 ≤ d) (hR : 0 ≤ R)
    (hα : 0 < α) (hAα : essSupNorm E.a (Ici tBase) * Real.exp (α * E.σ) < 1)
    (hr_supp : ∀ u ≥ t₀ + d, r u = 0)
    (hr_bdd : ∀ᵐ u ∂volume.restrict (Icc t₀ t), |r u| ≤ R) :
    ∀ᵐ s ∂volume.restrict (Icc t₀ t),
      |neumannSeries E.a E.g t₀ r s| ≤
        Real.exp (-α * (s - t₀)) *
          ((Real.exp (α * d) / (1 - essSupNorm E.a (Ici tBase) * Real.exp (α * E.σ))) * R) := by
  have hEt₀ := hE.mono ht₀
  have hg_le : ∀ u ≥ t₀, E.g u ≤ u := fun u hu => by linarith [(hEt₀.g_bounds u hu).1]
  have hg_sub : ∀ u ≥ t₀, u - E.g u ≤ E.σ := fun u hu => (hEt₀.g_bounds u hu).2
  set A := essSupNorm E.a (Ici tBase)
  have hA_mono : essSupNorm E.a (Ici t₀) ≤ A :=
    essSupNorm_mono_set (Ici_subset_Ici.mpr ht₀) hE.bdd_a
  have hr_eb : EssBoundedOn r (Icc t₀ t) := essBoundedOn_of_ae_le hr_bdd
  have hr_norm : essSupNorm r (Icc t₀ t) ≤ R := essSupNorm_le_of_ae_le hR hr_bdd
  set q := A * Real.exp (α * E.σ)
  have hq0 : 0 ≤ q := mul_nonneg (essSupNorm_nonneg _ _) (Real.exp_pos _).le
  have hgeom : Summable (fun n : ℕ => q ^ n * (Real.exp (α * d) * R)) :=
    (summable_geometric_of_lt_one hq0 hAα).mul_right _
  have hall : ∀ n : ℕ, ∀ᵐ s ∂volume.restrict (Icc t₀ t),
      |(neutralShiftOp E.a E.g t₀)^[n] r s| ≤ A ^ n * R := fun n => by
    filter_upwards [ae_abs_le_essSupNorm
      (essBoundedOn_neutralShiftOp_iter hEt₀.bdd_a hEt₀.qmp_g hg_le hr_eb n)] with s hs
    exact hs.trans ((essSupNorm_neutralShiftOp_iter_le hEt₀.bdd_a hEt₀.qmp_g hg_le hr_eb n).trans
      (mul_le_mul (pow_le_pow_left₀ (essSupNorm_nonneg _ _) hA_mono n) hr_norm
        (essSupNorm_nonneg _ _) (pow_nonneg (essSupNorm_nonneg _ _) n)))
  filter_upwards [ae_summable_and_abs_neumannSeries_le hEt₀.bdd_a hEt₀.norm_a_lt_one
    hEt₀.qmp_g hg_le hr_eb, ae_all_iff.mpr hall] with s hsum hiter
  have hterm : ∀ n : ℕ,
      Real.exp (α * (s - t₀)) * |(neutralShiftOp E.a E.g t₀)^[n] r s| ≤
        q ^ n * (Real.exp (α * d) * R) := fun n => by
    by_cases hbig : t₀ + n * E.σ + d ≤ s
    · rw [neutralShiftOp_iter_eq_zero_of_support hE.σ_pos.le hd hg_sub hr_supp n s hbig,
        abs_zero, mul_zero]
      exact mul_nonneg (pow_nonneg hq0 n) (mul_nonneg (Real.exp_pos _).le hR)
    · push Not at hbig
      have hexp : Real.exp (α * (s - t₀)) ≤ Real.exp (α * E.σ) ^ n * Real.exp (α * d) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith)
      calc Real.exp (α * (s - t₀)) * |(neutralShiftOp E.a E.g t₀)^[n] r s|
          ≤ (Real.exp (α * E.σ) ^ n * Real.exp (α * d)) * (A ^ n * R) :=
            mul_le_mul hexp (hiter n) (abs_nonneg _)
              (mul_nonneg (pow_nonneg (Real.exp_pos _).le n) (Real.exp_pos _).le)
        _ = (A * Real.exp (α * E.σ)) ^ n * (Real.exp (α * d) * R) := by rw [mul_pow]; ring
  have hnorm_sum : |neumannSeries E.a E.g t₀ r s| ≤
      ∑' n, |(neutralShiftOp E.a E.g t₀)^[n] r s| := by
    have hns : Summable (fun n => ‖(neutralShiftOp E.a E.g t₀)^[n] r s‖) := by
      simpa only [Real.norm_eq_abs] using hsum.1
    simpa only [neumannSeries_def, Real.norm_eq_abs] using norm_tsum_le_tsum_norm hns
  have hmul_sum : Real.exp (α * (s - t₀)) * |neumannSeries E.a E.g t₀ r s| ≤
      (Real.exp (α * d) / (1 - q)) * R :=
    calc Real.exp (α * (s - t₀)) * |neumannSeries E.a E.g t₀ r s|
        ≤ Real.exp (α * (s - t₀)) * ∑' n, |(neutralShiftOp E.a E.g t₀)^[n] r s| :=
          mul_le_mul_of_nonneg_left hnorm_sum (Real.exp_pos _).le
      _ = ∑' n, Real.exp (α * (s - t₀)) * |(neutralShiftOp E.a E.g t₀)^[n] r s| :=
          tsum_mul_left.symm
      _ ≤ ∑' n, q ^ n * (Real.exp (α * d) * R) :=
          Summable.tsum_le_tsum hterm (hsum.1.mul_left _) hgeom
      _ = (∑' n, q ^ n) * (Real.exp (α * d) * R) := tsum_mul_right
      _ = (1 - q)⁻¹ * (Real.exp (α * d) * R) := by rw [tsum_geometric_of_lt_one hq0 hAα]
      _ = (Real.exp (α * d) / (1 - q)) * R := by ring
  have hinv : Real.exp (-α * (s - t₀)) * Real.exp (α * (s - t₀)) = 1 := by
    rw [← Real.exp_add, show -α * (s - t₀) + α * (s - t₀) = 0 by ring, Real.exp_zero]
  calc |neumannSeries E.a E.g t₀ r s|
      = Real.exp (-α * (s - t₀)) * (Real.exp (α * (s - t₀)) * |neumannSeries E.a E.g t₀ r s|) := by
        rw [← mul_assoc, hinv, one_mul]
    _ ≤ Real.exp (-α * (s - t₀)) * ((Real.exp (α * d) / (1 - q)) * R) :=
        mul_le_mul_of_nonneg_left hmul_sum (Real.exp_pos _).le

private lemma isUniformlyExpStable_of_hasExpEstimate {m : ℕ} {E : NeutralEq m} {tBase : ℝ}
    (hE : E.Admissible tBase)
    (hX_exp : HasExpEstimate (fundamentalFunc E tBase) tBase) :
    IsUniformlyExpStable E tBase := by
  obtain ⟨M₀, hM₀, γ₀, hγ₀, hX_le⟩ := (hasExpEstimate_iff _ _).mp hX_exp
  set X := fundamentalFunc E tBase
  have hX_fund := (isFundamentalFunction_iff _ _ _).mp (isFundamentalFunction_fundamentalFunc hE)
  set A := essSupNorm E.a (Ici tBase)
  have hA0 : 0 ≤ A := essSupNorm_nonneg _ _
  have hex_α : ∃ α > 0, A * Real.exp (α * E.σ) < 1 := by
    have hcont : ContinuousAt (fun α : ℝ => A * Real.exp (α * E.σ)) 0 := by fun_prop
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      (hcont.eventually (Iio_mem_nhds (by simpa using hE.norm_a_lt_one)))
    refine ⟨δ / 2, half_pos hδ, hball ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith
  obtain ⟨α, hα, hAα⟩ := hex_α
  set γ := min (γ₀ / 2) α
  have hγ : 0 < γ := lt_min (half_pos hγ₀) hα
  have hγ_lt : γ < γ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hγ₀)
  have hγ_le_α : γ ≤ α := min_le_right _ _
  set q := A * Real.exp (α * E.σ)
  have h1q : 0 < 1 - q := sub_pos.mpr hAα
  set K_ψ := M₀ * (Real.exp (α * E.σ) / (1 - q)) * A / (γ₀ - γ)
  set K_φ : Fin m → ℝ := fun k =>
    M₀ * (Real.exp (α * E.τ k) / (1 - q)) * essSupNorm (E.b k) (Ici tBase) / (γ₀ - γ)
  set M := M₀ + K_ψ + ∑ k : Fin m, K_φ k
  have hM_pos : 0 < M := by
    have h1 : 0 ≤ K_ψ := by positivity
    have h2 : 0 ≤ ∑ k : Fin m, K_φ k := Finset.sum_nonneg fun k _ => by
      have := essSupNorm_nonneg (E.b k) (Ici tBase); positivity
    linarith
  rw [isUniformlyExpStable_iff]
  refine ⟨M, hM_pos, γ, hγ, fun t₀ ht₀ φ ψ hD x hx t ht => ?_⟩
  set S₀ := sSup ((fun s => |φ s| + |ψ s|) '' Iic t₀)
  have hBdd : BddAbove ((fun s => |φ s| + |ψ s|) '' Iic t₀) := by
    obtain ⟨Cφ, hCφ⟩ := hD.bdd_φ; obtain ⟨Cψ, hCψ⟩ := hD.bdd_ψ
    refine ⟨max Cφ 0 + max (max Cψ 0) |ψ t₀|, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have h1 : |φ s| ≤ max Cφ 0 := (hCφ s hs).trans (le_max_left _ _)
    have h2 : |ψ s| ≤ max (max Cψ 0) |ψ t₀| := by
      rcases eq_or_lt_of_le hs with rfl | hlt
      · exact le_max_right _ _
      · exact ((hCψ s hlt).trans (le_max_left _ _)).trans (le_max_left _ _)
    linarith
  have hmem_le : ∀ s ≤ t₀, |φ s| + |ψ s| ≤ S₀ := fun s hs => le_csSup hBdd ⟨s, hs, rfl⟩
  have hS₀_nn : 0 ≤ S₀ := le_trans (add_nonneg (abs_nonneg _) (abs_nonneg _)) (hmem_le t₀ le_rfl)
  have hφ_le : ∀ s ≤ t₀, |φ s| ≤ S₀ := fun s hs => by linarith [hmem_le s hs, abs_nonneg (ψ s)]
  have hψ_le : ∀ s ≤ t₀, |ψ s| ≤ S₀ := fun s hs => by linarith [hmem_le s hs, abs_nonneg (φ s)]
  have hX_fund_t₀ : IsFundamentalFunction E t₀ X :=
    (isFundamentalFunction_iff _ _ _).mpr fun s hs => hX_fund s (ht₀.trans hs)
  have hrep := cauchy_representation (hE.mono ht₀) hD hx hX_fund_t₀ ht
  have h0_neu : ∀ s : ℝ, neumannSeries E.a E.g t₀ 0 s = 0 := fun s => by
    have hi : ∀ n : ℕ, (neutralShiftOp E.a E.g t₀)^[n] 0 s = 0 := fun n => by
      induction n generalizing s with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', neutralShiftOp_apply]
        split_ifs <;> simp [ih]
    simp [neumannSeries_def, hi]
  have hint_exp : ∀ c : ℝ, 0 ≤ c → ∀ r : ℝ → ℝ,
      (∀ᵐ s ∂volume.restrict (Icc t₀ t),
        |neumannSeries E.a E.g t₀ r s| ≤ Real.exp (-α * (s - t₀)) * c) →
      |∫ s in t₀..t, X t s * neumannSeries E.a E.g t₀ r s| ≤
        (M₀ * c / (γ₀ - γ)) * Real.exp (-γ * (t - t₀)) := by
    intro c hc r hr
    have h1 : ∀ᵐ s ∂volume.restrict (Ioc t₀ t),
        |neumannSeries E.a E.g t₀ r s| ≤ Real.exp (-α * (s - t₀)) * c :=
      ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hr
    rw [ae_restrict_iff' measurableSet_Ioc] at h1
    have hae : ∀ᵐ s ∂volume, s ∈ Ioc t₀ t →
        ‖X t s * neumannSeries E.a E.g t₀ r s‖ ≤
          (M₀ * c * Real.exp (-γ * (t - t₀))) * Real.exp (-(γ₀ - γ) * (t - s)) := by
      filter_upwards [h1] with s hs hm
      rw [Real.norm_eq_abs, abs_mul]
      have hXs := hX_le s (ht₀.trans hm.1.le) t hm.2
      have hα_to_γ : Real.exp (-α * (s - t₀)) ≤ Real.exp (-γ * (s - t₀)) :=
        Real.exp_le_exp.mpr (by nlinarith [hm.1.le])
      have hprod := mul_le_mul hXs ((hs hm).trans (mul_le_mul_of_nonneg_right hα_to_γ hc))
        (abs_nonneg _) (mul_nonneg hM₀.le (Real.exp_pos _).le)
      have hexp_eq : Real.exp (-γ₀ * (t - s)) * Real.exp (-γ * (s - t₀)) =
          Real.exp (-γ * (t - t₀)) * Real.exp (-(γ₀ - γ) * (t - s)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc |X t s| * |neumannSeries E.a E.g t₀ r s|
          ≤ M₀ * Real.exp (-γ₀ * (t - s)) * (Real.exp (-γ * (s - t₀)) * c) := hprod
        _ = M₀ * c * (Real.exp (-γ₀ * (t - s)) * Real.exp (-γ * (s - t₀))) := by ring
        _ = (M₀ * c * Real.exp (-γ * (t - t₀))) * Real.exp (-(γ₀ - γ) * (t - s)) := by
            rw [hexp_eq]; ring
    have hni := intervalIntegral.norm_integral_le_of_norm_le ht hae
      (Continuous.intervalIntegrable (by fun_prop) t₀ t)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at hni
    have hδ : 0 < γ₀ - γ := sub_pos.mpr hγ_lt
    have hd : ∀ s ∈ uIcc t₀ t,
        HasDerivAt (fun τ => Real.exp (-(γ₀ - γ) * (t - τ)) / (γ₀ - γ))
          (Real.exp (-(γ₀ - γ) * (t - s))) s := fun s _ => by
      have h1' : HasDerivAt (fun τ => -(γ₀ - γ) * (t - τ)) (γ₀ - γ) s := by
        simpa using ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-(γ₀ - γ))
      simpa [mul_div_cancel_right₀ _ hδ.ne'] using h1'.exp.div_const (γ₀ - γ)
    have hint_le : ∫ s in t₀..t, Real.exp (-(γ₀ - γ) * (t - s)) ≤ 1 / (γ₀ - γ) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) t₀ t), sub_self, mul_zero, Real.exp_zero,
        ← sub_div]
      exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-(γ₀ - γ) * (t - t₀))]) hδ.le
    calc |∫ s in t₀..t, X t s * neumannSeries E.a E.g t₀ r s|
        ≤ M₀ * c * Real.exp (-γ * (t - t₀)) * (1 / (γ₀ - γ)) :=
          hni.trans (mul_le_mul_of_nonneg_left hint_le (by positivity))
      _ = (M₀ * c / (γ₀ - γ)) * Real.exp (-γ * (t - t₀)) := by ring
  have hsub_base : Icc t₀ t ⊆ Ici tBase := Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht₀)
  have hterm_ψ : |∫ s in t₀..t, X t s * neumannSeries E.a E.g t₀
      (fun τ => if E.g τ < t₀ then E.a τ * ψ (E.g τ) else 0) s| ≤
      K_ψ * Real.exp (-γ * (t - t₀)) * S₀ := by
    have hle : ∀ᵐ u ∂volume.restrict (Icc t₀ t),
        |(if E.g u < t₀ then E.a u * ψ (E.g u) else 0)| ≤ A * S₀ := by
      filter_upwards [ae_mono (Measure.restrict_mono hsub_base le_rfl)
        (ae_abs_le_essSupNorm hE.bdd_a)] with u hau
      split_ifs with hlt
      · rw [abs_mul]; exact mul_le_mul hau (hψ_le _ hlt.le) (abs_nonneg _) hA0
      · rw [abs_zero]; exact mul_nonneg hA0 hS₀_nn
    have hsupp : ∀ u ≥ t₀ + E.σ, (if E.g u < t₀ then E.a u * ψ (E.g u) else 0) = 0 :=
      fun u hu => by
        simp [not_lt.mpr (show t₀ ≤ E.g u by linarith [(hE.g_bounds u (by linarith [hE.σ_pos])).2])]
    exact (hint_exp ((Real.exp (α * E.σ) / (1 - q)) * (A * S₀)) (by positivity) _
      (ae_abs_neumannSeries_exp_decay hE ht₀ hE.σ_pos.le (mul_nonneg hA0 hS₀_nn) hα hAα hsupp
        hle)).trans_eq (by simp only [K_ψ]; ring)
  have hterm_φ : |∑ k : Fin m, ∫ s in t₀..t, X t s * neumannSeries E.a E.g t₀
      (fun τ => if E.h k τ < t₀ then E.b k τ * φ (E.h k τ) else 0) s| ≤
      (∑ k : Fin m, K_φ k) * Real.exp (-γ * (t - t₀)) * S₀ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun k _ => ?_).trans_eq (by rw [← Finset.sum_mul, ← Finset.sum_mul])
    set Bk := essSupNorm (E.b k) (Ici tBase)
    have hBk0 : 0 ≤ Bk := essSupNorm_nonneg _ _
    have hle : ∀ᵐ u ∂volume.restrict (Icc t₀ t),
        |(if E.h k u < t₀ then E.b k u * φ (E.h k u) else 0)| ≤ Bk * S₀ := by
      filter_upwards [ae_mono (Measure.restrict_mono hsub_base le_rfl)
        (ae_abs_le_essSupNorm (hE.bdd_b k))] with u hbu
      split_ifs with hlt
      · rw [abs_mul]; exact mul_le_mul hbu (hφ_le _ hlt.le) (abs_nonneg _) hBk0
      · rw [abs_zero]; exact mul_nonneg hBk0 hS₀_nn
    have hsupp : ∀ u ≥ t₀ + E.τ k,
        (if E.h k u < t₀ then E.b k u * φ (E.h k u) else 0) = 0 := fun u hu => by
      simp [not_lt.mpr
        (show t₀ ≤ E.h k u by linarith [(hE.h_bounds k u (by linarith [hE.τ_pos k])).2])]
    exact (hint_exp ((Real.exp (α * E.τ k) / (1 - q)) * (Bk * S₀)) (by positivity) _
      (ae_abs_neumannSeries_exp_decay hE ht₀ (hE.τ_pos k).le (mul_nonneg hBk0 hS₀_nn) hα hAα hsupp
        hle)).trans_eq (by simp only [K_φ, Bk]; ring)
  have hterm0 : |X t t₀ * φ t₀| ≤ M₀ * Real.exp (-γ * (t - t₀)) * S₀ := by
    rw [abs_mul]
    have he : Real.exp (-γ₀ * (t - t₀)) ≤ Real.exp (-γ * (t - t₀)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact mul_le_mul ((hX_le t₀ ht₀ t ht).trans (mul_le_mul_of_nonneg_left he hM₀.le))
      (hφ_le t₀ le_rfl) (abs_nonneg _) (by positivity)
  have hrep0 : x t = X t t₀ * φ t₀ +
      (∫ s in t₀..t, X t s * neumannSeries E.a E.g t₀
        (fun τ => if E.g τ < t₀ then E.a τ * ψ (E.g τ) else 0) s) -
      ∑ k : Fin m, ∫ s in t₀..t, X t s * neumannSeries E.a E.g t₀
        (fun τ => if E.h k τ < t₀ then E.b k τ * φ (E.h k τ) else 0) s := by
    simpa [h0_neu] using hrep
  rw [hrep0]
  set Iψ := ∫ s in t₀..t, X t s * neumannSeries E.a E.g t₀
    (fun τ => if E.g τ < t₀ then E.a τ * ψ (E.g τ) else 0) s
  set Iφ := ∑ k : Fin m, ∫ s in t₀..t, X t s * neumannSeries E.a E.g t₀
    (fun τ => if E.h k τ < t₀ then E.b k τ * φ (E.h k τ) else 0) s
  have h1 := abs_sub (X t t₀ * φ t₀ + Iψ) Iφ
  have h2 := abs_add_le (X t t₀ * φ t₀) Iψ
  calc |X t t₀ * φ t₀ + Iψ - Iφ|
      ≤ M₀ * Real.exp (-γ * (t - t₀)) * S₀ + K_ψ * Real.exp (-γ * (t - t₀)) * S₀ +
          (∑ k : Fin m, K_φ k) * Real.exp (-γ * (t - t₀)) * S₀ := by linarith
    _ = M * Real.exp (-γ * (t - t₀)) * S₀ := by simp only [M]; ring

/-- Local Bohl–Perron exponential stability principle: a uniform a priori bound for perturbed
fundamental equations yields an exponential bound on `fundamentalFunc E tBase`. -/
private lemma hasExpEstimate_of_apriori_bound {E : NeutralEq 1} {tBase C : ℝ}
    (hE : E.Admissible tBase) (hC : 0 < C)
    (hapriori : ∀ (s t₁ : ℝ) (f z : ℝ → ℝ),
      tBase ≤ s → s < t₁ → EssBoundedOn f (Icc s t₁) →
      ODE.IsLocallyACOnIci z s → EssBoundedOn (deriv z) (Icc s t₁) →
      (∀ t < s, z t = 0) → z s = 1 →
      (∀ᵐ t ∂volume.restrict (Icc s t₁),
        deriv z t - neutralShiftOp E.a E.g s (deriv z) t + E.b 0 t * z (E.h 0 t) = f t) →
      essSupNorm z (Icc s t₁) ≤ C * (1 + essSupNorm f (Icc s t₁))) :
    HasExpEstimate (fundamentalFunc E tBase) tBase := by
  set A := essSupNorm E.a (Ici tBase); set B := essSupNorm (E.b 0) (Ici tBase)
  have hA0 : 0 ≤ A := essSupNorm_nonneg _ _; have hB0 : 0 ≤ B := essSupNorm_nonneg _ _
  let Dcoef : ℝ → ℝ := fun lam =>
    (lam + lam * A * Real.exp (lam * E.σ) + B * Real.exp (lam * E.τ 0)) /
      (1 - A * Real.exp (lam * E.σ))
  let eps : ℝ → ℝ := fun lam =>
    lam * (1 + A * Real.exp (lam * E.σ)) + B * (Real.exp (lam * E.τ 0) - 1) +
      A * (Real.exp (lam * E.σ) - 1) * Dcoef lam
  have hex_lam : ∃ lam > 0, A * Real.exp (lam * E.σ) < 1 ∧ C * eps lam ≤ 1 / 2 := by
    have hcont1 : ContinuousAt (fun lam : ℝ => A * Real.exp (lam * E.σ)) 0 := by fun_prop
    have hden0 : 1 - A * Real.exp ((0 : ℝ) * E.σ) ≠ 0 := by
      simpa using (sub_pos.mpr hE.norm_a_lt_one).ne'
    have hcontD : ContinuousAt Dcoef 0 := ContinuousAt.div (by fun_prop) (by fun_prop) hden0
    have hcontE : ContinuousAt (fun lam : ℝ => C * eps lam) 0 :=
      continuousAt_const.mul <|
        ((by fun_prop : ContinuousAt (fun lam : ℝ => lam * (1 + A * Real.exp (lam * E.σ)) +
          B * (Real.exp (lam * E.τ 0) - 1)) 0).add
          ((by fun_prop : ContinuousAt (fun lam : ℝ => A * (Real.exp (lam * E.σ) - 1)) 0).mul
            hcontD))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp <|
      (hcont1.eventually (Iio_mem_nhds (by simpa using hE.norm_a_lt_one))).and
        (hcontE.eventually (Iio_mem_nhds (show C * eps 0 < 1 / 2 by simp [eps, Dcoef])))
    obtain ⟨h1, h2⟩ := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)
    exact ⟨δ / 2, half_pos hδ, h1, h2.le⟩
  obtain ⟨lam, hlam, hA_exp, hCeps⟩ := hex_lam
  rw [hasExpEstimate_iff]
  refine ⟨2 * C, by linarith, lam, hlam, fun s hs t hst => ?_⟩
  set x : ℝ → ℝ := fun τ => fundamentalFunc E tBase τ s
  have hx_sol : IsSolution E s 0 (fundInit s) 0 x :=
    (isFundamentalFunction_iff _ _ _).mp (isFundamentalFunction_fundamentalFunc hE) s hs
  obtain ⟨hx_ac, hx_dbdd, hx_init, hx_eq⟩ := (isSolution_iff _ _ _ _ _ _).mp hx_sol
  let z : ℝ → ℝ := fun τ => if τ < s then 0 else Real.exp (lam * (τ - s)) * x τ
  have hz_zero : ∀ τ < s, z τ = 0 := fun τ hτ => by simp [z, hτ]
  have hz_one : z s = 1 := by simp [z, hx_init s le_rfl]
  have hz_ac : ODE.IsLocallyACOnIci z s := by
    rw [ODE.isLocallyACOnIci_iff]; intro a b ha hab
    have hlin : AbsolutelyContinuousOnInterval (fun τ => lam * (τ - s)) a b := by
      refine ((intervalIntegrable_const (c := lam) (a := a) (b := b) (μ := volume)
        |>.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).add
        ((ODE.isLocallyACOnIci_const (lam * (a - s)) a).absolutelyContinuousOnInterval
          le_rfl hab)).congr fun τ _ => ?_
      simp only [Pi.add_apply, intervalIntegral.integral_const, smul_eq_mul]; ring
    exact ((hlin.comp_of_contDiffAt (fun _ _ => Real.contDiff_exp.contDiffAt)).mul
      (hx_ac.absolutelyContinuousOnInterval ha (ha.trans hab))).congr fun τ hτ => by
        rw [uIcc_of_le hab] at hτ; simp [z, not_lt.mpr (ha.trans hτ.1)]
  have hz_deriv_Ici : ∀ᵐ τ ∂volume.restrict (Ici s),
      deriv z τ = lam * z τ + Real.exp (lam * (τ - s)) * deriv x τ := by
    have hIoi : ∀ᵐ τ ∂volume.restrict (Ici s), τ ∈ Ioi s := by
      rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]; exact ae_restrict_mem measurableSet_Ioi
    filter_upwards [hIoi, hx_ac.ae_differentiableAt] with τ hτ hdx
    have hev : z =ᶠ[𝓝 τ] fun u => Real.exp (lam * (u - s)) * x u :=
      Filter.eventually_of_mem (Ioi_mem_nhds hτ) fun u hu => by simp [z, not_lt.mpr hu.le]
    have hd_exp : HasDerivAt (fun u => Real.exp (lam * (u - s)))
        (Real.exp (lam * (τ - s)) * lam) τ := by
      simpa using (((hasDerivAt_id τ).sub_const s).const_mul lam).exp
    rw [((hd_exp.mul hdx.hasDerivAt).congr_of_eventuallyEq hev).deriv]
    simp only [z, not_lt.mpr hτ.le, ↓reduceIte]; ring
  set t₁ := t + 1; have hst₁ : s < t₁ := by linarith
  have hz_cont : ContinuousOn z (Icc s t₁) := hz_ac.continuousOn.mono Icc_subset_Ici_self
  have hz_dbdd : EssBoundedOn (deriv z) (Icc s t₁) := by
    refine essBoundedOn_of_ae_le
      (C := lam * essSupNorm z (Icc s t₁) +
        Real.exp (lam * (t₁ - s)) * essSupNorm (deriv x) (Icc s t₁)) ?_
    filter_upwards [ae_mono (Measure.restrict_mono Icc_subset_Ici_self le_rfl) hz_deriv_Ici,
      ae_abs_le_essSupNorm (essBoundedOn_of_continuousOn_Icc hz_cont),
      ae_abs_le_essSupNorm (hx_dbdd t₁ hst₁.le), ae_restrict_mem measurableSet_Icc] with
        τ hτ hzb hdb hm
    rw [hτ]
    have he : Real.exp (lam * (τ - s)) ≤ Real.exp (lam * (t₁ - s)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hm.2]) hlam.le)
    calc |lam * z τ + Real.exp (lam * (τ - s)) * deriv x τ|
        ≤ |lam * z τ| + |Real.exp (lam * (τ - s)) * deriv x τ| := abs_add_le _ _
      _ = lam * |z τ| + Real.exp (lam * (τ - s)) * |deriv x τ| := by
          rw [abs_mul, abs_mul, abs_of_pos hlam, abs_of_pos (Real.exp_pos _)]
      _ ≤ lam * essSupNorm z (Icc s t₁) +
            Real.exp (lam * (t₁ - s)) * essSupNorm (deriv x) (Icc s t₁) := by gcongr
  let f_lam : ℝ → ℝ := fun τ =>
    lam * z τ + (if s ≤ E.g τ then
      E.a τ * (Real.exp (lam * (τ - E.g τ)) - 1) * deriv z (E.g τ) -
        lam * E.a τ * Real.exp (lam * (τ - E.g τ)) * z (E.g τ) else 0) -
      E.b 0 τ * (Real.exp (lam * (τ - E.h 0 τ)) - 1) * z (E.h 0 τ)
  have hsub_base : Icc s t₁ ⊆ Ici tBase := Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs)
  have hqmp : QuasiMeasurePreserving E.g (volume.restrict (Icc s t₁)) volume :=
    hE.qmp_g.mono_left (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hsub_base le_rfl))
  have hz_eq_f : ∀ᵐ τ ∂volume.restrict (Icc s t₁),
      deriv z τ - neutralShiftOp E.a E.g s (deriv z) τ + E.b 0 τ * z (E.h 0 τ) = f_lam τ := by
    filter_upwards [ae_mono (Measure.restrict_mono Icc_subset_Ici_self le_rfl) hx_eq,
      ae_mono (Measure.restrict_mono Icc_subset_Ici_self le_rfl) hz_deriv_Ici,
      ae_comp_of_qmp hqmp measurableSet_Ici hz_deriv_Ici] with τ hxeq hdz hdg
    simp only [Fin.sum_univ_one, Fin.isValue, Pi.zero_apply] at hxeq
    have hmul_eq := congrArg (Real.exp (lam * (τ - s)) * ·) hxeq
    simp only [mul_zero] at hmul_eq
    have hterm_h : Real.exp (lam * (τ - s)) * (E.b 0 τ * x (E.h 0 τ)) =
        E.b 0 τ * Real.exp (lam * (τ - E.h 0 τ)) * z (E.h 0 τ) := by
      by_cases hlt : E.h 0 τ < s
      · simp [z, hlt, hx_init _ hlt.le, fundInit_of_ne hlt.ne]
      · simp only [z, hlt, ↓reduceIte]
        rw [show Real.exp (lam * (τ - s)) = Real.exp (lam * (τ - E.h 0 τ)) *
          Real.exp (lam * (E.h 0 τ - s)) by rw [← Real.exp_add]; congr 1; ring]; ring
    have hterm_g : Real.exp (lam * (τ - s)) *
        (E.a τ * if E.g τ < s then (0 : ℝ) else deriv x (E.g τ)) =
        if s ≤ E.g τ then
          E.a τ * Real.exp (lam * (τ - E.g τ)) * (deriv z (E.g τ) - lam * z (E.g τ)) else 0 := by
      by_cases hlt : E.g τ < s
      · simp [hlt, not_le.mpr hlt]
      · have hge := not_lt.mp hlt; simp only [hlt, ↓reduceIte, hge]
        rw [show Real.exp (lam * (τ - s)) = Real.exp (lam * (τ - E.g τ)) *
          Real.exp (lam * (E.g τ - s)) by rw [← Real.exp_add]; congr 1; ring]
        linear_combination -E.a τ * Real.exp (lam * (τ - E.g τ)) * (hdg hge)
    simp only [f_lam, neutralShiftOp_apply]
    by_cases hlt : E.g τ < s
    · simp only [hlt, not_le.mpr hlt, ↓reduceIte] at hmul_eq hterm_g ⊢
      linear_combination hmul_eq + hdz - hterm_g - hterm_h
    · have hge := not_lt.mp hlt
      simp only [hlt, hge, ↓reduceIte] at hmul_eq hterm_g ⊢
      linear_combination hmul_eq + hdz + hterm_g - hterm_h
  set Z := essSupNorm z (Icc s t₁); set D := essSupNorm (deriv z) (Icc s t₁)
  have hZ0 : 0 ≤ Z := essSupNorm_nonneg _ _; have hD0 : 0 ≤ D := essSupNorm_nonneg _ _
  have hz_le_Z : ∀ u ≤ t₁, |z u| ≤ Z := fun u hu => by
    by_cases hlt : u < s
    · rw [hz_zero u hlt, abs_zero]; exact hZ0
    · exact abs_le_essSupNorm_of_continuousOn hst₁ hz_cont ⟨not_lt.mp hlt, hu⟩
  have hD_le_Z : D ≤ Dcoef lam * Z := by
    have hD_step : D ≤ A * Real.exp (lam * E.σ) * D +
        (lam + lam * A * Real.exp (lam * E.σ) + B * Real.exp (lam * E.τ 0)) * Z := by
      refine essSupNorm_le_of_ae_le (by positivity) ?_
      filter_upwards [hz_eq_f, ae_mono (Measure.restrict_mono hsub_base le_rfl)
          (ae_abs_le_essSupNorm hE.bdd_a),
        ae_mono (Measure.restrict_mono hsub_base le_rfl) (ae_abs_le_essSupNorm (hE.bdd_b 0)),
        ae_comp_of_qmp hqmp measurableSet_Icc (ae_abs_le_essSupNorm hz_dbdd),
        ae_restrict_mem measurableSet_Icc] with τ hEq haτ hbτ hdg hτm
      have hg_b := hE.g_bounds τ (hs.trans hτm.1); have hh_b := hE.h_bounds 0 τ (hs.trans hτm.1)
      have heg : Real.exp (lam * (τ - E.g τ)) ≤ Real.exp (lam * E.σ) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hg_b.2 hlam.le)
      have heh : Real.exp (lam * (τ - E.h 0 τ)) ≤ Real.exp (lam * E.τ 0) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh_b.2 hlam.le)
      have hdz_eq : deriv z τ = lam * z τ + (if s ≤ E.g τ then
          E.a τ * Real.exp (lam * (τ - E.g τ)) * deriv z (E.g τ) -
            lam * E.a τ * Real.exp (lam * (τ - E.g τ)) * z (E.g τ) else 0) -
          E.b 0 τ * Real.exp (lam * (τ - E.h 0 τ)) * z (E.h 0 τ) := by
        simp only [f_lam, neutralShiftOp_apply] at hEq; split_ifs at hEq ⊢ <;> linarith
      have ht1 : |lam * z τ| ≤ lam * Z := by
        rw [abs_mul, abs_of_pos hlam]; exact mul_le_mul_of_nonneg_left (hz_le_Z τ hτm.2) hlam.le
      have ht2 : |if s ≤ E.g τ then
            E.a τ * Real.exp (lam * (τ - E.g τ)) * deriv z (E.g τ) -
              lam * E.a τ * Real.exp (lam * (τ - E.g τ)) * z (E.g τ) else 0| ≤
          A * Real.exp (lam * E.σ) * D + lam * A * Real.exp (lam * E.σ) * Z := by
        split_ifs with hge
        · have hgm : E.g τ ∈ Icc s t₁ := ⟨hge, by linarith [hg_b.1, hτm.2]⟩
          have hae : |E.a τ * Real.exp (lam * (τ - E.g τ))| ≤ A * Real.exp (lam * E.σ) := by
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul haτ heg (Real.exp_pos _).le hA0
          have hp1 : |E.a τ * Real.exp (lam * (τ - E.g τ)) * deriv z (E.g τ)| ≤
              A * Real.exp (lam * E.σ) * D := by
            rw [abs_mul]; exact mul_le_mul hae (hdg hgm) (abs_nonneg _) (by positivity)
          have hp2 : |lam * E.a τ * Real.exp (lam * (τ - E.g τ)) * z (E.g τ)| ≤
              lam * A * Real.exp (lam * E.σ) * Z := by
            rw [show lam * E.a τ * Real.exp (lam * (τ - E.g τ)) * z (E.g τ) =
              lam * ((E.a τ * Real.exp (lam * (τ - E.g τ))) * z (E.g τ)) by ring,
              abs_mul, abs_mul, abs_of_pos hlam]
            have := mul_le_mul hae (hz_le_Z _ hgm.2) (abs_nonneg _) (by positivity); nlinarith
          exact (abs_sub _ _).trans (add_le_add hp1 hp2)
        · rw [abs_zero]; positivity
      have ht3 : |E.b 0 τ * Real.exp (lam * (τ - E.h 0 τ)) * z (E.h 0 τ)| ≤
          B * Real.exp (lam * E.τ 0) * Z := by
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (mul_le_mul hbτ heh (Real.exp_pos _).le hB0)
          (hz_le_Z _ (by linarith [hh_b.1, hτm.2])) (abs_nonneg _) (by positivity)
      rw [hdz_eq]
      have htri1 := abs_sub (lam * z τ + if s ≤ E.g τ then
          E.a τ * Real.exp (lam * (τ - E.g τ)) * deriv z (E.g τ) -
            lam * E.a τ * Real.exp (lam * (τ - E.g τ)) * z (E.g τ) else 0)
        (E.b 0 τ * Real.exp (lam * (τ - E.h 0 τ)) * z (E.h 0 τ))
      have htri2 := abs_add_le (lam * z τ) (if s ≤ E.g τ then
        E.a τ * Real.exp (lam * (τ - E.g τ)) * deriv z (E.g τ) -
          lam * E.a τ * Real.exp (lam * (τ - E.g τ)) * z (E.g τ) else 0)
      linarith
    have h1A : 0 < 1 - A * Real.exp (lam * E.σ) := sub_pos.mpr hA_exp
    have hmul : (1 - A * Real.exp (lam * E.σ)) * D ≤
        (lam + lam * A * Real.exp (lam * E.σ) + B * Real.exp (lam * E.τ 0)) * Z := by linarith
    calc D = ((1 - A * Real.exp (lam * E.σ)) * D) / (1 - A * Real.exp (lam * E.σ)) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hmul h1A.le
      _ = Dcoef lam * Z := by simp only [Dcoef]; ring
  have hf_ae_le : ∀ᵐ τ ∂volume.restrict (Icc s t₁), |f_lam τ| ≤ eps lam * Z := by
    have heσ1 : 0 ≤ Real.exp (lam * E.σ) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hlam.le hE.σ_pos.le))
    have heτ1 : 0 ≤ Real.exp (lam * E.τ 0) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hlam.le (hE.τ_pos 0).le))
    filter_upwards [ae_mono (Measure.restrict_mono hsub_base le_rfl)
        (ae_abs_le_essSupNorm hE.bdd_a),
      ae_mono (Measure.restrict_mono hsub_base le_rfl) (ae_abs_le_essSupNorm (hE.bdd_b 0)),
      ae_comp_of_qmp hqmp measurableSet_Icc (ae_abs_le_essSupNorm hz_dbdd),
      ae_restrict_mem measurableSet_Icc] with τ haτ hbτ hdg hτm
    have hg_b := hE.g_bounds τ (hs.trans hτm.1); have hh_b := hE.h_bounds 0 τ (hs.trans hτm.1)
    have heg_ge1 : 1 ≤ Real.exp (lam * (τ - E.g τ)) := Real.one_le_exp (mul_nonneg hlam.le hg_b.1)
    have heh_ge1 : 1 ≤ Real.exp (lam * (τ - E.h 0 τ)) := Real.one_le_exp (mul_nonneg hlam.le hh_b.1)
    have heg : Real.exp (lam * (τ - E.g τ)) ≤ Real.exp (lam * E.σ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hg_b.2 hlam.le)
    have heh : Real.exp (lam * (τ - E.h 0 τ)) ≤ Real.exp (lam * E.τ 0) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh_b.2 hlam.le)
    have ht1 : |lam * z τ| ≤ lam * Z := by
      rw [abs_mul, abs_of_pos hlam]; exact mul_le_mul_of_nonneg_left (hz_le_Z τ hτm.2) hlam.le
    have ht2 : |if s ≤ E.g τ then
          E.a τ * (Real.exp (lam * (τ - E.g τ)) - 1) * deriv z (E.g τ) -
            lam * E.a τ * Real.exp (lam * (τ - E.g τ)) * z (E.g τ) else 0| ≤
        A * (Real.exp (lam * E.σ) - 1) * D + lam * A * Real.exp (lam * E.σ) * Z := by
      split_ifs with hge
      · have hgm : E.g τ ∈ Icc s t₁ := ⟨hge, by linarith [hg_b.1, hτm.2]⟩
        have hp1 : |E.a τ * (Real.exp (lam * (τ - E.g τ)) - 1) * deriv z (E.g τ)| ≤
            A * (Real.exp (lam * E.σ) - 1) * D := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr heg_ge1)]
          exact mul_le_mul (mul_le_mul haτ (by linarith) (sub_nonneg.mpr heg_ge1) hA0)
            (hdg hgm) (abs_nonneg _) (mul_nonneg hA0 heσ1)
        have hp2 : |lam * E.a τ * Real.exp (lam * (τ - E.g τ)) * z (E.g τ)| ≤
            lam * A * Real.exp (lam * E.σ) * Z := by
          rw [show lam * E.a τ * Real.exp (lam * (τ - E.g τ)) * z (E.g τ) =
            lam * ((E.a τ * Real.exp (lam * (τ - E.g τ))) * z (E.g τ)) by ring,
            abs_mul, abs_mul, abs_mul, abs_of_pos hlam, abs_of_pos (Real.exp_pos _)]
          have := mul_le_mul (mul_le_mul haτ heg (Real.exp_pos _).le hA0) (hz_le_Z _ hgm.2)
            (abs_nonneg _) (by positivity); nlinarith
        exact (abs_sub _ _).trans (add_le_add hp1 hp2)
      · rw [abs_zero]; positivity
    have ht3 : |E.b 0 τ * (Real.exp (lam * (τ - E.h 0 τ)) - 1) * z (E.h 0 τ)| ≤
        B * (Real.exp (lam * E.τ 0) - 1) * Z := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr heh_ge1)]
      exact mul_le_mul (mul_le_mul hbτ (by linarith) (sub_nonneg.mpr heh_ge1) hB0)
        (hz_le_Z _ (by linarith [hh_b.1, hτm.2])) (abs_nonneg _) (mul_nonneg hB0 heτ1)
    have hD_term := mul_le_mul_of_nonneg_left hD_le_Z (mul_nonneg hA0 heσ1)
    have := abs_sub (lam * z τ + if s ≤ E.g τ then
        E.a τ * (Real.exp (lam * (τ - E.g τ)) - 1) * deriv z (E.g τ) -
          lam * E.a τ * Real.exp (lam * (τ - E.g τ)) * z (E.g τ) else 0)
      (E.b 0 τ * (Real.exp (lam * (τ - E.h 0 τ)) - 1) * z (E.h 0 τ))
    have := abs_add_le (lam * z τ) (if s ≤ E.g τ then
      E.a τ * (Real.exp (lam * (τ - E.g τ)) - 1) * deriv z (E.g τ) -
        lam * E.a τ * Real.exp (lam * (τ - E.g τ)) * z (E.g τ) else 0)
    have hlin : |f_lam τ| ≤ lam * Z +
        (A * (Real.exp (lam * E.σ) - 1) * (Dcoef lam * Z) + lam * A * Real.exp (lam * E.σ) * Z) +
        B * (Real.exp (lam * E.τ 0) - 1) * Z := by simp only [f_lam]; linarith
    exact hlin.trans_eq (by simp only [eps]; ring)
  have heps0 : 0 ≤ eps lam := by
    have h1 : 0 ≤ Real.exp (lam * E.τ 0) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hlam.le (hE.τ_pos 0).le))
    have h2 : 0 ≤ Real.exp (lam * E.σ) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hlam.le hE.σ_pos.le))
    have h1A : 0 < 1 - A * Real.exp (lam * E.σ) := sub_pos.mpr hA_exp
    have hD0' : 0 ≤ Dcoef lam := by simp only [Dcoef]; positivity
    simp only [eps]; positivity
  have hZ_le_2C : Z ≤ 2 * C := by
    have hZ_bound := hapriori s t₁ f_lam z hs hst₁ (essBoundedOn_of_ae_le hf_ae_le) hz_ac hz_dbdd
      hz_zero hz_one hz_eq_f
    have hf_norm := essSupNorm_le_of_ae_le (mul_nonneg heps0 hZ0) hf_ae_le
    have h1 : Z ≤ C + (C * eps lam) * Z := by
      calc Z ≤ C * (1 + essSupNorm f_lam (Icc s t₁)) := hZ_bound
        _ ≤ C * (1 + eps lam * Z) := by gcongr
        _ = C + (C * eps lam) * Z := by ring
    nlinarith
  have hzt : |z t| ≤ 2 * C := (hz_le_Z t (by linarith)).trans hZ_le_2C
  simp only [z, not_lt.mpr hst, ↓reduceIte, abs_mul, abs_of_pos (Real.exp_pos _)] at hzt
  have hinv : Real.exp (-lam * (t - s)) * Real.exp (lam * (t - s)) = 1 := by
    rw [← Real.exp_add, show -lam * (t - s) + lam * (t - s) = 0 by ring, Real.exp_zero]
  calc |x t| = Real.exp (-lam * (t - s)) * (Real.exp (lam * (t - s)) * |x t|) := by
        rw [← mul_assoc, hinv, one_mul]
    _ ≤ Real.exp (-lam * (t - s)) * (2 * C) := mul_le_mul_of_nonneg_left hzt (Real.exp_pos _).le
    _ = 2 * C * Real.exp (-lam * (t - s)) := by ring

/-! ### Neumann coefficient estimates and a priori bound for Proposition 2 -/

private lemma neutralShiftOp_iter_mul_b {E : NeutralEq 1} (s : ℝ) (w : ℝ → ℝ) :
    ∀ n : ℕ, ∀ ξ : ℝ,
      (neutralShiftOp E.a E.g s)^[n] (fun t => E.b 0 t * w t) ξ =
        ((neutralShiftOp E.a E.g s)^[n] (E.b 0) ξ) * w (E.g^[n] ξ)
  | 0, _ => rfl
  | n + 1, ξ => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      neutralShiftOp_apply, neutralShiftOp_apply, Function.iterate_succ_apply]
    split_ifs with hge
    · rw [neutralShiftOp_iter_mul_b s w n (E.g ξ)]; ring
    · simp

private lemma coeff_nonneg_le {E : NeutralEq 1} {tBase s a₀ A₀ b₀ B₀ : ℝ}
    (hs : tBase ≤ s) (ha₀ : 0 ≤ a₀)
    (ha_bounds : ∀ t ≥ tBase, a₀ ≤ E.a t ∧ E.a t ≤ A₀)
    (hb₀ : 0 < b₀) (hb_bounds : ∀ t ≥ tBase, b₀ ≤ E.b 0 t ∧ E.b 0 t ≤ B₀) :
    ∀ n : ℕ, ∀ ξ ≥ s,
      0 ≤ (neutralShiftOp E.a E.g s)^[n] (E.b 0) ξ ∧
        (neutralShiftOp E.a E.g s)^[n] (E.b 0) ξ ≤ A₀ ^ n * B₀
  | 0, ξ, hξ => by
    have hb := hb_bounds ξ (hs.trans hξ)
    simp only [Function.iterate_zero_apply, pow_zero, one_mul]; exact ⟨by linarith, hb.2⟩
  | n + 1, ξ, hξ => by
    have ha := ha_bounds ξ (hs.trans hξ)
    have hA₀_nn : 0 ≤ A₀ := ha₀.trans (ha.1.trans ha.2)
    have hB₀_nn : 0 ≤ B₀ := by linarith [(hb_bounds tBase le_rfl).1, (hb_bounds tBase le_rfl).2]
    rw [Function.iterate_succ_apply', neutralShiftOp_apply]
    split_ifs with hge
    · obtain ⟨h0, h1⟩ := coeff_nonneg_le hs ha₀ ha_bounds hb₀ hb_bounds n (E.g ξ) hge
      refine ⟨mul_nonneg (ha₀.trans ha.1) h0, ?_⟩
      rw [pow_succ', mul_assoc]; exact mul_le_mul ha.2 h1 h0 hA₀_nn
    · exact ⟨le_rfl, mul_nonneg (pow_nonneg hA₀_nn _) hB₀_nn⟩

private lemma coeff_ge_of_shift {E : NeutralEq 1} {tBase s a₀ A₀ b₀ B₀ : ℝ}
    (hE : E.Admissible tBase) (hs : tBase ≤ s) (ha₀ : 0 ≤ a₀)
    (ha_bounds : ∀ t ≥ tBase, a₀ ≤ E.a t ∧ E.a t ≤ A₀)
    (hb₀ : 0 < b₀) (hb_bounds : ∀ t ≥ tBase, b₀ ≤ E.b 0 t ∧ E.b 0 t ≤ B₀) :
    ∀ n : ℕ, ∀ ξ : ℝ, s + n * E.σ ≤ ξ →
      a₀ ^ n * b₀ ≤ (neutralShiftOp E.a E.g s)^[n] (E.b 0) ξ
  | 0, ξ, hξ => by
    simp only [Nat.cast_zero, zero_mul, add_zero] at hξ
    simpa using (hb_bounds ξ (hs.trans hξ)).1
  | n + 1, ξ, hξ => by
    have hξs : s ≤ ξ := by
      have : (0 : ℝ) ≤ (n + 1 : ℕ) * E.σ := mul_nonneg (Nat.cast_nonneg _) hE.σ_pos.le; linarith
    have hg_ge : s + n * E.σ ≤ E.g ξ := by
      have := (hE.g_bounds ξ (hs.trans hξs)).2; push_cast at hξ; linarith
    have hgs : s ≤ E.g ξ := by
      have : (0 : ℝ) ≤ (n : ℝ) * E.σ := mul_nonneg (Nat.cast_nonneg _) hE.σ_pos.le; linarith
    rw [Function.iterate_succ_apply', neutralShiftOp_apply,
      ite_eq_left_iff.mpr fun h => absurd hgs h]
    have ih := coeff_ge_of_shift hE hs ha₀ ha_bounds hb₀ hb_bounds n (E.g ξ) hg_ge
    have ha := (ha_bounds ξ (hs.trans hξs)).1
    rw [pow_succ', mul_assoc]
    exact mul_le_mul ha ih (mul_nonneg (pow_nonneg ha₀ n) hb₀.le) (ha₀.trans ha)

private lemma coeff_ne_zero_g_bounds {E : NeutralEq 1} {tBase s : ℝ}
    (hE : E.Admissible tBase) (hs : tBase ≤ s) :
    ∀ n : ℕ, ∀ ξ ≥ s, (neutralShiftOp E.a E.g s)^[n] (E.b 0) ξ ≠ 0 →
      s ≤ E.g^[n] ξ ∧ E.g^[n] ξ ≤ ξ ∧ ξ - E.g^[n] ξ ≤ n * E.σ
  | 0, ξ, hξ, _ => by simp [hξ]
  | n + 1, ξ, hξ, hne => by
    rw [Function.iterate_succ_apply', neutralShiftOp_apply] at hne
    have hge : s ≤ E.g ξ := by by_contra h; exact hne (by simp [h])
    have hne' : (neutralShiftOp E.a E.g s)^[n] (E.b 0) (E.g ξ) ≠ 0 :=
      fun h0 => hne (by simp [hge, h0])
    obtain ⟨h1, h2, h3⟩ := coeff_ne_zero_g_bounds hE hs n (E.g ξ) hge hne'
    have hg := hE.g_bounds ξ (hs.trans hξ)
    rw [Function.iterate_succ_apply]; refine ⟨h1, by linarith, ?_⟩; push_cast; linarith

private lemma deriv_essSupNorm_le_of_eq {E : NeutralEq 1} {tBase s t₁ u a₀ A₀ b₀ B₀ : ℝ}
    {f z : ℝ → ℝ} (hE : E.Admissible tBase) (hs : tBase ≤ s) (hsu : s < u) (hut₁ : u ≤ t₁)
    (ha₀ : 0 ≤ a₀) (ha_bounds : ∀ t ≥ tBase, a₀ ≤ E.a t ∧ E.a t ≤ A₀) (hA₀ : A₀ < 1)
    (hb₀ : 0 < b₀) (hb_bounds : ∀ t ≥ tBase, b₀ ≤ E.b 0 t ∧ E.b 0 t ≤ B₀)
    (hf : EssBoundedOn f (Icc s t₁)) (hz_ac : ODE.IsLocallyACOnIci z s)
    (hz_dbdd : EssBoundedOn (deriv z) (Icc s t₁)) (hz_zero : ∀ t < s, z t = 0)
    (hz_eq : ∀ᵐ t ∂volume.restrict (Icc s t₁),
      deriv z t - neutralShiftOp E.a E.g s (deriv z) t + E.b 0 t * z (E.h 0 t) = f t) :
    essSupNorm (deriv z) (Icc s u) ≤
      (B₀ * essSupNorm z (Icc s u) + essSupNorm f (Icc s t₁)) / (1 - A₀) := by
  have hA₀_nn : 0 ≤ A₀ := ha₀.trans ((ha_bounds tBase le_rfl).1.trans (ha_bounds tBase le_rfl).2)
  have hB₀_nn : 0 ≤ B₀ := by linarith [(hb_bounds tBase le_rfl).1, (hb_bounds tBase le_rfl).2]
  have h1A : 0 < 1 - A₀ := sub_pos.mpr hA₀
  set Du := essSupNorm (deriv z) (Icc s u); set Zu := essSupNorm z (Icc s u)
  set F := essSupNorm f (Icc s t₁)
  have hsub_u : Icc s u ⊆ Icc s t₁ := Icc_subset_Icc_right hut₁
  have hsub_base : Icc s u ⊆ Ici tBase := Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs)
  have hqmp : QuasiMeasurePreserving E.g (volume.restrict (Icc s u)) volume :=
    hE.qmp_g.mono_left (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hsub_base le_rfl))
  have hz_cont_u : ContinuousOn z (Icc s u) := hz_ac.continuousOn.mono Icc_subset_Ici_self
  have hD_step : Du ≤ A₀ * Du + (B₀ * Zu + F) := by
    refine essSupNorm_le_of_ae_le
      (add_nonneg (mul_nonneg hA₀_nn (essSupNorm_nonneg _ _))
        (add_nonneg (mul_nonneg hB₀_nn (essSupNorm_nonneg _ _)) (essSupNorm_nonneg _ _))) ?_
    filter_upwards [ae_mono (Measure.restrict_mono hsub_u le_rfl) hz_eq,
      ae_mono (Measure.restrict_mono hsub_u le_rfl) (ae_abs_le_essSupNorm hf),
      ae_comp_of_qmp hqmp measurableSet_Icc
        (ae_abs_le_essSupNorm (essBoundedOn_mono_set hsub_u hz_dbdd)),
      ae_restrict_mem measurableSet_Icc] with t hteq hft hdg ht
    have ha := ha_bounds t (hs.trans ht.1); have hb := hb_bounds t (hs.trans ht.1)
    have hta : |E.a t| ≤ A₀ := abs_le.mpr ⟨by linarith, ha.2⟩
    have htb : |E.b 0 t| ≤ B₀ := abs_le.mpr ⟨by linarith, hb.2⟩
    have hneut : |neutralShiftOp E.a E.g s (deriv z) t| ≤ A₀ * Du := by
      rw [neutralShiftOp_apply]; split_ifs with hge
      · rw [abs_mul]; exact mul_le_mul hta
          (hdg ⟨hge, by linarith [(hE.g_bounds t (hs.trans ht.1)).1, ht.2]⟩) (abs_nonneg _) hA₀_nn
      · rw [abs_zero]; exact mul_nonneg hA₀_nn (essSupNorm_nonneg _ _)
    have hzh : |z (E.h 0 t)| ≤ Zu := by
      by_cases hlt : E.h 0 t < s
      · rw [hz_zero _ hlt, abs_zero]; exact essSupNorm_nonneg _ _
      · exact abs_le_essSupNorm_of_continuousOn hsu hz_cont_u
          ⟨not_lt.mp hlt, by linarith [(hE.h_bounds 0 t (hs.trans ht.1)).1, ht.2]⟩
    have hdel : |E.b 0 t * z (E.h 0 t)| ≤ B₀ * Zu := by
      rw [abs_mul]; exact mul_le_mul htb hzh (abs_nonneg _) hB₀_nn
    rw [show deriv z t = neutralShiftOp E.a E.g s (deriv z) t - E.b 0 t * z (E.h 0 t) + f t by
      linarith]
    have := abs_add_le (neutralShiftOp E.a E.g s (deriv z) t - E.b 0 t * z (E.h 0 t)) (f t)
    have := abs_sub (neutralShiftOp E.a E.g s (deriv z) t) (E.b 0 t * z (E.h 0 t))
    linarith
  have hmul : (1 - A₀) * Du ≤ B₀ * Zu + F := by linarith
  calc Du = ((1 - A₀) * Du) / (1 - A₀) := by field_simp
    _ ≤ (B₀ * Zu + F) / (1 - A₀) := div_le_div_of_nonneg_right hmul h1A.le

private noncomputable def stripCoeff (B₀ : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => 2 * stripCoeff B₀ k + 1 / B₀

/-- Subinterval-stepping bound on the initial strip `[s, min t₁ (s + N * σ)]`, independent of
`s, t₁, f, z`. -/
private lemma initial_strip_bound {E : NeutralEq 1} {tBase a₀ A₀ b₀ B₀ : ℝ}
    (hE : E.Admissible tBase) (ha₀ : 0 ≤ a₀)
    (ha_bounds : ∀ t ≥ tBase, a₀ ≤ E.a t ∧ E.a t ≤ A₀) (hA₀ : A₀ < 1)
    (hb₀ : 0 < b₀) (hb_bounds : ∀ t ≥ tBase, b₀ ≤ E.b 0 t ∧ E.b 0 t ≤ B₀) (N : ℕ) :
    ∃ C_N > 0, ∀ (s t₁ : ℝ) (f z : ℝ → ℝ),
      tBase ≤ s → s ≤ t₁ → EssBoundedOn f (Icc s t₁) →
      ODE.IsLocallyACOnIci z s → EssBoundedOn (deriv z) (Icc s t₁) →
      (∀ t < s, z t = 0) → z s = 1 →
      (∀ᵐ t ∂volume.restrict (Icc s t₁),
        deriv z t - neutralShiftOp E.a E.g s (deriv z) t + E.b 0 t * z (E.h 0 t) = f t) →
      ∀ u ∈ Icc s (min t₁ (s + N * E.σ)), |z u| ≤ C_N * (1 + essSupNorm f (Icc s t₁)) := by
  have hB₀ : 0 < B₀ :=
    lt_of_lt_of_le hb₀ ((hb_bounds tBase le_rfl).1.trans (hb_bounds tBase le_rfl).2)
  have h1A : 0 < 1 - A₀ := sub_pos.mpr hA₀
  set δ := (1 - A₀) / (2 * B₀); have hδ : 0 < δ := by positivity
  have hM_pos : ∀ k : ℕ, 0 < stripCoeff B₀ k := fun k => by
    induction k with
    | zero => norm_num [stripCoeff]
    | succ k ih => simp only [stripCoeff]; positivity
  have hstep : ∀ k : ℕ, ∀ (s t₁ : ℝ) (f z : ℝ → ℝ),
      tBase ≤ s → s ≤ t₁ → EssBoundedOn f (Icc s t₁) →
      ODE.IsLocallyACOnIci z s → EssBoundedOn (deriv z) (Icc s t₁) →
      (∀ t < s, z t = 0) → z s = 1 →
      (∀ᵐ t ∂volume.restrict (Icc s t₁),
        deriv z t - neutralShiftOp E.a E.g s (deriv z) t + E.b 0 t * z (E.h 0 t) = f t) →
      ∀ u ∈ Icc s (min t₁ (s + k * δ)),
        |z u| ≤ stripCoeff B₀ k * (1 + essSupNorm f (Icc s t₁)) := by
    intro k; induction k with
    | zero =>
      intro s t₁ f z _ _ _ _ _ _ hz1 _ u hu
      obtain ⟨_, hu0⟩ := le_min_iff.mp hu.2
      have hus : u = s := le_antisymm (by simpa using hu0) hu.1
      subst hus; rw [hz1, abs_one, stripCoeff]; linarith [essSupNorm_nonneg f (Icc u t₁)]
    | succ k ih =>
      intro s t₁ f z hs hst₁ hf hz_ac hz_dbdd hz0 hz1 hzeq u hu
      obtain ⟨hut₁, huk1⟩ := le_min_iff.mp hu.2
      set F := essSupNorm f (Icc s t₁); have hF : 0 ≤ F := essSupNorm_nonneg _ _
      by_cases hle : u ≤ s + k * δ
      · have h1 := ih s t₁ f z hs hst₁ hf hz_ac hz_dbdd hz0 hz1 hzeq u ⟨hu.1, le_min hut₁ hle⟩
        have hM_le : stripCoeff B₀ k ≤ stripCoeff B₀ (k + 1) := by
          simp only [stripCoeff]; linarith [hM_pos k, show (0 : ℝ) < 1 / B₀ by positivity]
        exact h1.trans (mul_le_mul_of_nonneg_right hM_le (by linarith))
      · push Not at hle
        set a := s + k * δ
        have hsa : s ≤ a := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hδ.le]
        have hsu : s < u := hsa.trans_lt hle
        have hu_sub_a : u - a ≤ δ := by push_cast at huk1; linarith
        have hza := ih s t₁ f z hs hst₁ hf hz_ac hz_dbdd hz0 hz1 hzeq a
          ⟨hsa, le_min (hle.le.trans hut₁) le_rfl⟩
        set Zu := essSupNorm z (Icc s u); set Du := essSupNorm (deriv z) (Icc s u)
        have hDu_le := deriv_essSupNorm_le_of_eq hE hs hsu hut₁ ha₀ ha_bounds hA₀ hb₀ hb_bounds hf
          hz_ac hz_dbdd hz0 hzeq
        have hv_le : ∀ v ∈ Icc s u, |z v| ≤ stripCoeff B₀ k * (1 + F) + Zu / 2 + F / (2 * B₀) := by
          intro v hv
          by_cases hva : v ≤ a
          · have h1 := ih s t₁ f z hs hst₁ hf hz_ac hz_dbdd hz0 hz1 hzeq v
              ⟨hv.1, le_min (hv.2.trans hut₁) hva⟩
            linarith [essSupNorm_nonneg z (Icc s u), show (0 : ℝ) ≤ F / (2 * B₀) by positivity]
          · push Not at hva
            have hftc := hz_ac.integral_deriv_eq_sub hsa (hsa.trans hva.le)
            have h1 : ∀ᵐ ξ ∂volume.restrict (Ioc a v), |deriv z ξ| ≤ Du :=
              ae_mono (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc hsa hv.2))
                le_rfl) (ae_abs_le_essSupNorm (essBoundedOn_mono_set (Icc_subset_Icc_right hut₁)
                  hz_dbdd))
            rw [ae_restrict_iff' measurableSet_Ioc] at h1
            have hae : ∀ᵐ ξ ∂volume, ξ ∈ uIoc a v → ‖deriv z ξ‖ ≤ Du :=
              h1.mono fun ξ hξ hm => by
                rw [uIoc_of_le hva.le] at hm; simpa [Real.norm_eq_abs] using hξ hm
            have hni := intervalIntegral.norm_integral_le_of_norm_le_const_ae hae
            rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hva.le)] at hni
            have htri := abs_add_le (z a) (∫ ξ in a..v, deriv z ξ)
            have hzv : |z v| ≤ |z a| + Du * (v - a) := by
              rw [show z v = z a + ∫ ξ in a..v, deriv z ξ by linarith]; linarith
            have hδD : Du * (v - a) ≤ Zu / 2 + F / (2 * B₀) :=
              calc Du * (v - a) ≤ ((B₀ * Zu + F) / (1 - A₀)) * δ :=
                    mul_le_mul hDu_le (by linarith [hv.2]) (sub_nonneg.mpr hva.le)
                      (div_nonneg
                        (add_nonneg (mul_nonneg hB₀.le (essSupNorm_nonneg _ _)) hF) h1A.le)
                _ = Zu / 2 + F / (2 * B₀) := by simp only [δ]; field_simp
            linarith
        have hZu_step : Zu ≤ stripCoeff B₀ k * (1 + F) + Zu / 2 + F / (2 * B₀) := by
          have hnn : 0 ≤ stripCoeff B₀ k * (1 + F) + Zu / 2 + F / (2 * B₀) := by
            have := hM_pos k; have := essSupNorm_nonneg z (Icc s u); positivity
          refine essSupNorm_le_of_ae_le hnn ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv; exact hv_le v hv
        have hZu_le : Zu ≤ stripCoeff B₀ (k + 1) * (1 + F) := by
          have h2 : F / B₀ ≤ (1 / B₀) * (1 + F) := by
            rw [show (1 / B₀) * (1 + F) = 1 / B₀ + F / B₀ by ring]
            linarith [show (0 : ℝ) < 1 / B₀ by positivity]
          have h3 : 2 * (F / (2 * B₀)) = F / B₀ := by ring
          simp only [stripCoeff]; linarith
        exact (abs_le_essSupNorm_of_continuousOn hsu (hz_ac.continuousOn.mono Icc_subset_Ici_self)
          ⟨hsu.le, le_rfl⟩).trans hZu_le
  set K := Nat.ceil ((N : ℝ) * E.σ / δ)
  have hK : (N : ℝ) * E.σ ≤ K * δ := (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  refine ⟨stripCoeff B₀ K, hM_pos K, fun s t₁ f z hs hst₁ hf hz_ac hz_dbdd hz0 hz1 hzeq u hu => ?_⟩
  obtain ⟨hut₁, huN⟩ := le_min_iff.mp hu.2
  exact hstep K s t₁ f z hs hst₁ hf hz_ac hz_dbdd hz0 hz1 hzeq u ⟨hu.1, le_min hut₁ (by linarith)⟩

/-- Neumann-expanded differential equation a.e. on `[s, t₁]`. -/
private lemma neumann_expanded_eq {E : NeutralEq 1} {tBase s t₁ a₀ A₀ b₀ B₀ : ℝ} {f z : ℝ → ℝ}
    (hE : E.Admissible tBase) (hs : tBase ≤ s) (hst₁ : s < t₁) (ha₀ : 0 ≤ a₀)
    (ha_bounds : ∀ t ≥ tBase, a₀ ≤ E.a t ∧ E.a t ≤ A₀) (hA₀ : A₀ < 1)
    (hb₀ : 0 < b₀) (hb_bounds : ∀ t ≥ tBase, b₀ ≤ E.b 0 t ∧ E.b 0 t ≤ B₀)
    (hf : EssBoundedOn f (Icc s t₁)) (hz_ac : ODE.IsLocallyACOnIci z s)
    (hz_dbdd : EssBoundedOn (deriv z) (Icc s t₁)) (hz0 : ∀ t < s, z t = 0)
    (hzeq : ∀ᵐ t ∂volume.restrict (Icc s t₁),
      deriv z t - neutralShiftOp E.a E.g s (deriv z) t + E.b 0 t * z (E.h 0 t) = f t) :
    ∀ᵐ ξ ∂volume.restrict (Icc s t₁),
      deriv z ξ + neumannSeries E.a E.g s (E.b 0) ξ * z ξ =
        (∑' n : ℕ, (neutralShiftOp E.a E.g s)^[n] (E.b 0) ξ * (z ξ - z (E.h 0 (E.g^[n] ξ)))) +
          neumannSeries E.a E.g s f ξ := by
  have hA₀_nn : 0 ≤ A₀ := ha₀.trans ((ha_bounds tBase le_rfl).1.trans (ha_bounds tBase le_rfl).2)
  have hB₀_pos : 0 < B₀ := lt_of_lt_of_le hb₀
    ((hb_bounds tBase le_rfl).1.trans (hb_bounds tBase le_rfl).2)
  have hEs := hE.mono hs
  have hg_le : ∀ u ≥ s, E.g u ≤ u := fun u hu => by linarith [(hEs.g_bounds u hu).1]
  set Z := essSupNorm z (Icc s t₁); have hZ0 : 0 ≤ Z := essSupNorm_nonneg _ _
  have hbz_bdd : EssBoundedOn (fun ξ => E.b 0 ξ * z (E.h 0 ξ)) (Icc s t₁) := by
    refine essBoundedOn_of_ae_le (C := B₀ * Z) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
    have hb := hb_bounds ξ (hs.trans hξ.1)
    have hzh : |z (E.h 0 ξ)| ≤ Z := by
      by_cases hlt : E.h 0 ξ < s
      · rw [hz0 _ hlt, abs_zero]; exact hZ0
      · exact abs_le_essSupNorm_of_continuousOn hst₁ (hz_ac.continuousOn.mono Icc_subset_Ici_self)
          ⟨not_lt.mp hlt, by linarith [(hE.h_bounds 0 ξ (hs.trans hξ.1)).1, hξ.2]⟩
    rw [abs_mul, abs_of_pos (lt_of_lt_of_le hb₀ hb.1)]
    exact mul_le_mul hb.2 hzh (abs_nonneg _) hB₀_pos.le
  have hdiff_eq : (deriv z - neutralShiftOp E.a E.g s (deriv z)) =ᵐ[volume.restrict (Icc s t₁)]
      (f - fun ξ => E.b 0 ξ * z (E.h 0 ξ)) :=
    hzeq.mono fun ξ hξ => by simp only [Pi.sub_apply]; linarith
  have hlhs_bdd := essBoundedOn_sub hz_dbdd
    (essBoundedOn_neutralShiftOp hEs.bdd_a hEs.qmp_g hg_le hz_dbdd)
  have hrhs_bdd := essBoundedOn_sub hf hbz_bdd
  filter_upwards [ae_neumannSeries_congr_ae hEs.bdd_a hEs.norm_a_lt_one hEs.qmp_g hg_le
      hlhs_bdd hrhs_bdd hdiff_eq,
    ae_neumannSeries_left_inv hEs.bdd_a hEs.norm_a_lt_one hEs.qmp_g hg_le hz_dbdd,
    ae_neumannSeries_sub hEs.bdd_a hEs.norm_a_lt_one hEs.qmp_g hg_le hf hbz_bdd,
    ae_restrict_mem measurableSet_Icc] with ξ hcg hli hsb hξ
  have hdz_eq : deriv z ξ = neumannSeries E.a E.g s f ξ -
      neumannSeries E.a E.g s (fun u => E.b 0 u * z (E.h 0 u)) ξ := by rw [← hli, hcg, hsb]
  have hc_sum : Summable (fun n : ℕ => (neutralShiftOp E.a E.g s)^[n] (E.b 0) ξ) :=
    Summable.of_nonneg_of_le (fun n => (coeff_nonneg_le hs ha₀ ha_bounds hb₀ hb_bounds n ξ hξ.1).1)
      (fun n => (coeff_nonneg_le hs ha₀ ha_bounds hb₀ hb_bounds n ξ hξ.1).2)
      ((summable_geometric_of_lt_one hA₀_nn hA₀).mul_right B₀)
  have hsum2 : Summable (fun n : ℕ =>
      (neutralShiftOp E.a E.g s)^[n] (E.b 0) ξ * z (E.h 0 (E.g^[n] ξ))) := by
    refine (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_)
      (((summable_geometric_of_lt_one hA₀_nn hA₀).mul_right B₀).mul_right Z)).of_abs
    have hcn := coeff_nonneg_le hs ha₀ ha_bounds hb₀ hb_bounds n ξ hξ.1
    by_cases hcn0 : (neutralShiftOp E.a E.g s)^[n] (E.b 0) ξ = 0
    · simp only [hcn0, zero_mul, abs_zero]
      exact mul_nonneg (mul_nonneg (pow_nonneg hA₀_nn n) hB₀_pos.le) hZ0
    · obtain ⟨hg1, _, _⟩ := coeff_ne_zero_g_bounds hE hs n ξ hξ.1 hcn0
      have hzh : |z (E.h 0 (E.g^[n] ξ))| ≤ Z := by
        by_cases hlt : E.h 0 (E.g^[n] ξ) < s
        · rw [hz0 _ hlt, abs_zero]; exact hZ0
        · exact abs_le_essSupNorm_of_continuousOn hst₁ (hz_ac.continuousOn.mono Icc_subset_Ici_self)
            ⟨not_lt.mp hlt, by linarith [(hE.h_bounds 0 (E.g^[n] ξ) (hs.trans hg1)).1, hξ.2]⟩
      rw [abs_mul, abs_of_nonneg hcn.1]
      exact mul_le_mul hcn.2 hzh (abs_nonneg _) (mul_nonneg (pow_nonneg hA₀_nn n) hB₀_pos.le)
  have hmul_b : neumannSeries E.a E.g s (fun u => E.b 0 u * z (E.h 0 u)) ξ =
      ∑' n, (neutralShiftOp E.a E.g s)^[n] (E.b 0) ξ * z (E.h 0 (E.g^[n] ξ)) := by
    rw [neumannSeries_def]; congr 1; ext n
    exact neutralShiftOp_iter_mul_b s (fun u => z (E.h 0 u)) n ξ
  have hcz : neumannSeries E.a E.g s (E.b 0) ξ * z ξ =
      ∑' n, (neutralShiftOp E.a E.g s)^[n] (E.b 0) ξ * z ξ := by
    rw [neumannSeries_def]; exact tsum_mul_right.symm
  have htsub : (∑' n, (neutralShiftOp E.a E.g s)^[n] (E.b 0) ξ * (z ξ - z (E.h 0 (E.g^[n] ξ)))) =
      (∑' n, (neutralShiftOp E.a E.g s)^[n] (E.b 0) ξ * z ξ) -
        ∑' n, (neutralShiftOp E.a E.g s)^[n] (E.b 0) ξ * z (E.h 0 (E.g^[n] ξ)) := by
    simp_rw [mul_sub]; exact (hc_sum.mul_right (z ξ)).tsum_sub hsum2
  rw [hdz_eq, hmul_b, hcz, htsub]; ring

/-- Integrating-factor tail estimate on `[s₁, t]` where `s₁ = s + N * σ`. -/
private lemma integrating_factor_tail_bound {s s₁ t K : ℝ}
    {c z : ℝ → ℝ} (hss₁ : s ≤ s₁) (hs₁t : s₁ ≤ t) (hK : 0 ≤ K)
    (hz_ac : ODE.IsLocallyACOnIci z s)
    (hc_meas : AEStronglyMeasurable c (volume.restrict (Icc s₁ t)))
    (hc_bdd : EssBoundedOn c (Icc s₁ t))
    (hc_nn : ∀ ξ ∈ Icc s₁ t, 0 ≤ c ξ)
    (hrhs_ae : ∀ᵐ ξ ∂volume.restrict (Icc s₁ t), |deriv z ξ + c ξ * z ξ| ≤ c ξ * K) :
    |z t| ≤ |z s₁| + K := by
  have hc_int : IntervalIntegrable c volume s₁ t :=
    intervalIntegrable_of_essBoundedOn' hs₁t hc_meas hc_bdd
  let P : ℝ → ℝ := fun ξ => ∫ r in t..ξ, c r
  let E_int : ℝ → ℝ := fun ξ => Real.exp (P ξ)
  have hE_ac : AbsolutelyContinuousOnInterval E_int s₁ t :=
    (hc_int.absolutelyContinuousOnInterval_intervalIntegral right_mem_uIcc).comp_of_contDiffAt
      (fun _ _ => Real.contDiff_exp.contDiffAt)
  have hEz_ac : AbsolutelyContinuousOnInterval (fun ξ => E_int ξ * z ξ) s₁ t :=
    hE_ac.mul (hz_ac.absolutelyContinuousOnInterval hss₁ (hss₁.trans hs₁t))
  have hEz_deriv : ∀ᵐ ξ, ξ ∈ uIoc s₁ t →
      HasDerivAt (fun r => E_int r * z r) (E_int ξ * (deriv z ξ + c ξ * z ξ)) ξ := by
    filter_upwards [hc_int.ae_hasDerivAt_integral,
      (ae_restrict_iff' measurableSet_Ici).mp hz_ac.ae_differentiableAt] with ξ hPξ hzD hmem
    have hIci : ξ ∈ Ici s := hss₁.trans ((uIoc_of_le hs₁t ▸ hmem) : ξ ∈ Ioc s₁ t).1.le
    convert ((hPξ (Ioc_subset_Icc_self hmem) t right_mem_uIcc).exp).mul (hzD hIci).hasDerivAt
      using 1; ring
  have hftc := hEz_ac.integral_eq_sub_of_ae_hasDerivAt hEz_deriv
  rw [show E_int t = 1 by simp [E_int, P], one_mul] at hftc
  have hEs₁_le1 : E_int s₁ ≤ 1 := by
    rw [show E_int s₁ = Real.exp (-(∫ r in s₁..t, c r)) by
      simp only [E_int, P, intervalIntegral.integral_symm s₁ t]]
    refine Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_)
    rw [intervalIntegral.integral_of_le hs₁t]
    exact setIntegral_nonneg_of_ae_restrict
      ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => hc_nn r ⟨hr.1.le, hr.2⟩)
  have hEc_int : IntervalIntegrable (fun ξ => E_int ξ * (c ξ * K)) volume s₁ t := by
    have hE_cont : ContinuousOn E_int (Icc s₁ t) := by
      simpa [uIcc_of_le hs₁t] using hE_ac.continuousOn
    exact intervalIntegrable_of_essBoundedOn' hs₁t
      ((hE_cont.aestronglyMeasurable measurableSet_Icc).mul (hc_meas.mul_const K))
      (essBoundedOn_mul (essBoundedOn_of_continuousOn_Icc hE_cont)
        (essBoundedOn_mul hc_bdd (essBoundedOn_of_ae_le (C := K)
          (Filter.Eventually.of_forall fun _ => by rw [abs_of_nonneg hK]))))
  have hae_sub : ∀ᵐ ξ ∂volume.restrict (Ioc s₁ t), |deriv z ξ + c ξ * z ξ| ≤ c ξ * K :=
    ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hrhs_ae
  rw [ae_restrict_iff' measurableSet_Ioc] at hae_sub
  have hni := intervalIntegral.norm_integral_le_of_norm_le
    (f := fun ξ => E_int ξ * (deriv z ξ + c ξ * z ξ)) hs₁t
    (hae_sub.mono fun ξ hξ hm => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hξ hm) (Real.exp_pos _).le) hEc_int
  rw [Real.norm_eq_abs] at hni
  have heval : ∫ ξ in s₁..t, E_int ξ * (c ξ * K) = (1 - E_int s₁) * K :=
    calc ∫ ξ in s₁..t, E_int ξ * (c ξ * K)
        = ∫ ξ in s₁..t, (E_int ξ * c ξ) * K := intervalIntegral.integral_congr fun _ _ => by ring
      _ = (∫ ξ in s₁..t, E_int ξ * c ξ) * K := intervalIntegral.integral_mul_const _ _
      _ = (1 - E_int s₁) * K := by rw [integral_exp_primitive_mul_eq' hc_int]
  have hzt_eq : z t = E_int s₁ * z s₁ + ∫ ξ in s₁..t, E_int ξ * (deriv z ξ + c ξ * z ξ) := by
    linarith
  have htri := abs_add_le (E_int s₁ * z s₁) (∫ ξ in s₁..t, E_int ξ * (deriv z ξ + c ξ * z ξ))
  rw [abs_mul, abs_of_pos (Real.exp_pos _)] at htri
  have hE0 : 0 ≤ E_int s₁ := (Real.exp_pos _).le
  have h1 : E_int s₁ * |z s₁| ≤ |z s₁| := by nlinarith [abs_nonneg (z s₁)]
  have h2 : (1 - E_int s₁) * K ≤ K := by nlinarith
  rw [hzt_eq]; linarith

/-- Uniform a priori bound under the hypotheses of Proposition 2. -/
private lemma prop52_apriori_bound {E : NeutralEq 1} {tBase a₀ A₀ b₀ B₀ : ℝ}
    (hE : E.Admissible tBase) (ha₀ : 0 ≤ a₀)
    (ha_bounds : ∀ t ≥ tBase, a₀ ≤ E.a t ∧ E.a t ≤ A₀) (hA₀ : A₀ < 1)
    (hb₀ : 0 < b₀) (hb_bounds : ∀ t ≥ tBase, b₀ ≤ E.b 0 t ∧ E.b 0 t ≤ B₀)
    (hcond : E.τ 0 * B₀ + (E.σ * A₀ * B₀ ^ 2 * (1 - a₀)) / ((1 - A₀) ^ 2 * b₀) < 1 - A₀) :
    ∃ C > 0, ∀ (s t₁ : ℝ) (f z : ℝ → ℝ),
      tBase ≤ s → s < t₁ → EssBoundedOn f (Icc s t₁) →
      ODE.IsLocallyACOnIci z s → EssBoundedOn (deriv z) (Icc s t₁) →
      (∀ t < s, z t = 0) → z s = 1 →
      (∀ᵐ t ∂volume.restrict (Icc s t₁),
        deriv z t - neutralShiftOp E.a E.g s (deriv z) t + E.b 0 t * z (E.h 0 t) = f t) →
      essSupNorm z (Icc s t₁) ≤ C * (1 + essSupNorm f (Icc s t₁)) := by
  have ha₀_le_A₀ : a₀ ≤ A₀ := (ha_bounds tBase le_rfl).1.trans (ha_bounds tBase le_rfl).2
  have ha₀_lt1 : a₀ < 1 := ha₀_le_A₀.trans_lt hA₀
  have hA₀_nn : 0 ≤ A₀ := ha₀.trans ha₀_le_A₀
  have hB₀_pos : 0 < B₀ := lt_of_lt_of_le hb₀
    ((hb_bounds tBase le_rfl).1.trans (hb_bounds tBase le_rfl).2)
  have h1A : 0 < 1 - A₀ := sub_pos.mpr hA₀; have h1a : 0 < 1 - a₀ := sub_pos.mpr ha₀_lt1
  let rhoFun : ℕ → ℝ := fun N =>
    (E.τ 0 * B₀ + (E.σ * A₀ * B₀ ^ 2 * (1 - a₀)) /
      ((1 - A₀) ^ 2 * b₀ * (1 - a₀ ^ (N + 1)))) / (1 - A₀)
  have hex_N : ∃ N : ℕ, rhoFun N < 1 := by
    have hpow : Tendsto (fun N : ℕ => a₀ ^ (N + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one ha₀ ha₀_lt1).comp (tendsto_add_atTop_nat 1)
    have hden_lim : Tendsto (fun N : ℕ => (1 - A₀) ^ 2 * b₀ * (1 - a₀ ^ (N + 1))) atTop
        (𝓝 ((1 - A₀) ^ 2 * b₀ * (1 - 0))) := tendsto_const_nhds.mul (tendsto_const_nhds.sub hpow)
    have hlim : Tendsto rhoFun atTop (𝓝 ((E.τ 0 * B₀ + (E.σ * A₀ * B₀ ^ 2 * (1 - a₀)) /
        ((1 - A₀) ^ 2 * b₀ * (1 - 0))) / (1 - A₀))) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.div hden_lim (by positivity))).div_const _
    have hlt : (E.τ 0 * B₀ + (E.σ * A₀ * B₀ ^ 2 * (1 - a₀)) /
        ((1 - A₀) ^ 2 * b₀ * (1 - (0 : ℝ)))) / (1 - A₀) < 1 := by
      rw [sub_zero, mul_one, div_lt_one h1A]; exact hcond
    exact (hlim.eventually (Iio_mem_nhds hlt)).exists
  obtain ⟨N, hρ_lt1⟩ := hex_N; set ρ := rhoFun N
  have h1aN : 0 < 1 - a₀ ^ (N + 1) := by
    have hle : a₀ ^ (N + 1) ≤ a₀ := by
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left (pow_le_one₀ ha₀ ha₀_lt1.le) ha₀).trans_eq (mul_one a₀)
    linarith
  set c_min := b₀ * (1 - a₀ ^ (N + 1)) / (1 - a₀); have hc_min_pos : 0 < c_min := by positivity
  set α_N := E.τ 0 + (E.σ * A₀ * B₀ * (1 - a₀)) / ((1 - A₀) ^ 2 * b₀ * (1 - a₀ ^ (N + 1)))
  have hα_N_nn : 0 ≤ α_N := by have := (hE.τ_pos 0).le; have := hE.σ_pos.le; positivity
  have hρ_eq : α_N * B₀ / (1 - A₀) = ρ := by simp only [α_N, ρ, rhoFun]; field_simp
  have hρ_nn : 0 ≤ ρ := by rw [← hρ_eq]; positivity
  obtain ⟨C_N, hCN_pos, hstrip⟩ := initial_strip_bound hE ha₀ ha_bounds hA₀ hb₀ hb_bounds N
  set C' := max (C_N + 1) (C_N + α_N / (1 - A₀) + 1 / (c_min * (1 - A₀)))
  have hC'_pos : 0 < C' := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt1
  refine ⟨C' / (1 - ρ), div_pos hC'_pos h1ρ,
    fun s t₁ f z hs hst₁ hf hz_ac hz_dbdd hz0 hz1 hzeq => ?_⟩
  set Z := essSupNorm z (Icc s t₁); set D := essSupNorm (deriv z) (Icc s t₁)
  set F := essSupNorm f (Icc s t₁)
  have hZ0 : 0 ≤ Z := essSupNorm_nonneg _ _; have hD0 : 0 ≤ D := essSupNorm_nonneg _ _
  have hF0 : 0 ≤ F := essSupNorm_nonneg _ _
  have hD_le : D ≤ (B₀ * Z + F) / (1 - A₀) :=
    deriv_essSupNorm_le_of_eq hE hs hst₁ le_rfl ha₀ ha_bounds hA₀ hb₀ hb_bounds hf hz_ac hz_dbdd
      hz0 hzeq
  set s₁ := s + N * E.σ
  have hss₁ : s ≤ s₁ := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hE.σ_pos.le]
  have hEs := hE.mono hs
  have hg_le : ∀ u ≥ s, E.g u ≤ u := fun u hu => by linarith [(hEs.g_bounds u hu).1]
  set cn : ℕ → ℝ → ℝ := fun n => (neutralShiftOp E.a E.g s)^[n] (E.b 0)
  set c : ℝ → ℝ := neumannSeries E.a E.g s (E.b 0)
  have hc_sum : ∀ ξ ≥ s, Summable (fun n : ℕ => cn n ξ) := fun ξ hξ =>
    Summable.of_nonneg_of_le (fun n => (coeff_nonneg_le hs ha₀ ha_bounds hb₀ hb_bounds n ξ hξ).1)
      (fun n => (coeff_nonneg_le hs ha₀ ha_bounds hb₀ hb_bounds n ξ hξ).2)
      ((summable_geometric_of_lt_one hA₀_nn hA₀).mul_right B₀)
  have hc_le_top : ∀ ξ ≥ s, 0 ≤ c ξ ∧ c ξ ≤ B₀ / (1 - A₀) := fun ξ hξ => by
    have hce : c ξ = ∑' n, cn n ξ := neumannSeries_def _ _ _ _ _
    rw [hce]
    refine ⟨tsum_nonneg fun n => (coeff_nonneg_le hs ha₀ ha_bounds hb₀ hb_bounds n ξ hξ).1, ?_⟩
    calc ∑' n, cn n ξ
        ≤ ∑' n, A₀ ^ n * B₀ := Summable.tsum_le_tsum
            (fun n => (coeff_nonneg_le hs ha₀ ha_bounds hb₀ hb_bounds n ξ hξ).2)
            (hc_sum ξ hξ) ((summable_geometric_of_lt_one hA₀_nn hA₀).mul_right B₀)
      _ = (∑' n, A₀ ^ n) * B₀ := tsum_mul_right
      _ = (1 - A₀)⁻¹ * B₀ := by rw [tsum_geometric_of_lt_one hA₀_nn hA₀]
      _ = B₀ / (1 - A₀) := by ring
  have hc_ge_min : ∀ ξ ≥ s₁, c_min ≤ c ξ := fun ξ hξ => by
    have hpart : ∑ n ∈ Finset.range (N + 1), a₀ ^ n * b₀ ≤
        ∑ n ∈ Finset.range (N + 1), cn n ξ :=
      Finset.sum_le_sum fun n hn => by
        have hnN : (n : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        exact coeff_ge_of_shift hE hs ha₀ ha_bounds hb₀ hb_bounds n ξ
          (by nlinarith [hE.σ_pos])
    have hgeom : ∑ n ∈ Finset.range (N + 1), a₀ ^ n * b₀ = c_min := by
      rw [← Finset.sum_mul, geom_sum_eq ha₀_lt1.ne]
      have hne : a₀ - 1 ≠ 0 := by linarith
      have h1 : (a₀ ^ (N + 1) - 1) / (a₀ - 1) = (1 - a₀ ^ (N + 1)) / (1 - a₀) := by
        field_simp; ring
      rw [h1]; simp only [c_min]; ring
    have hle_tsum : ∑ n ∈ Finset.range (N + 1), cn n ξ ≤ c ξ := by
      rw [show c ξ = ∑' n, cn n ξ from neumannSeries_def _ _ _ _ _]
      exact (hc_sum ξ (hss₁.trans hξ)).sum_le_tsum (Finset.range (N + 1))
        (fun n _ => (coeff_nonneg_le hs ha₀ ha_bounds hb₀ hb_bounds n ξ (hss₁.trans hξ)).1)
    linarith
  have hneq_exp := neumann_expanded_eq hE hs hst₁ ha₀ ha_bounds hA₀ hb₀ hb_bounds hf hz_ac
    hz_dbdd hz0 hzeq
  have hgeom_n : HasSum (fun n : ℕ => (n : ℝ) * A₀ ^ n) (A₀ / (1 - A₀) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one (by rwa [Real.norm_eq_abs, abs_of_nonneg hA₀_nn])
  set K_rhs := 1 + α_N * D + F / (c_min * (1 - A₀))
  have hKrhs_nn : 0 ≤ K_rhs := by positivity
  have hz_all_le : ∀ t ∈ Icc s t₁, |z t| ≤ C' * (1 + F) + ρ * Z := by
    intro t ht
    by_cases hts₁ : t ≤ s₁
    · have h1 := hstrip s t₁ f z hs hst₁.le hf hz_ac hz_dbdd hz0 hz1 hzeq t
        ⟨ht.1, le_min ht.2 hts₁⟩
      have hCN_le : C_N ≤ C' := le_trans (by linarith) (le_max_left _ _)
      have := mul_le_mul_of_nonneg_right hCN_le (by linarith : 0 ≤ 1 + F)
      nlinarith
    · push Not at hts₁
      have hs₁t : s₁ ≤ t := hts₁.le
      have hrhs_ae : ∀ᵐ ξ ∂volume.restrict (Icc s₁ t), |deriv z ξ + c ξ * z ξ| ≤ c ξ * K_rhs := by
        have hsub_s₁ : Icc s₁ t ⊆ Icc s t₁ := Icc_subset_Icc hss₁ ht.2
        have ha_le_A₀ : essSupNorm E.a (Ici s) ≤ A₀ := essSupNorm_le_of_ae_le hA₀_nn <|
          (ae_restrict_mem measurableSet_Ici).mono fun u hu => by
            have ha := ha_bounds u (hs.trans hu); exact abs_le.mpr ⟨by linarith, ha.2⟩
        have hinv_le : (1 - essSupNorm E.a (Ici s))⁻¹ ≤ (1 - A₀)⁻¹ := inv_anti₀ h1A (by linarith)
        filter_upwards [ae_mono (Measure.restrict_mono hsub_s₁ le_rfl) hneq_exp,
          ae_mono (Measure.restrict_mono hsub_s₁ le_rfl)
            (ae_summable_and_abs_neumannSeries_le hEs.bdd_a hEs.norm_a_lt_one hEs.qmp_g hg_le hf),
          ae_restrict_mem measurableSet_Icc] with ξ hEq hnf hξ
        have hξs : s ≤ ξ := hss₁.trans hξ.1; have hξt₁ : ξ ≤ t₁ := hξ.2.trans ht.2
        have hmaj : Summable (fun n : ℕ =>
            cn n ξ * (1 + E.τ 0 * D) + ((n : ℝ) * A₀ ^ n) * (E.σ * B₀ * D)) :=
          ((hc_sum ξ hξs).mul_right _).add (hgeom_n.summable.mul_right _)
        have hterm_le : ∀ n : ℕ, |cn n ξ * (z ξ - z (E.h 0 (E.g^[n] ξ)))| ≤
            cn n ξ * (1 + E.τ 0 * D) + ((n : ℝ) * A₀ ^ n) * (E.σ * B₀ * D) := fun n => by
          by_cases hcn0 : cn n ξ = 0
          · simp only [hcn0, zero_mul, abs_zero, zero_add]
            have := hE.σ_pos.le; positivity
          · have hcn := coeff_nonneg_le hs ha₀ ha_bounds hb₀ hb_bounds n ξ hξs
            obtain ⟨hg1, hg2, hg3⟩ := coeff_ne_zero_g_bounds hE hs n ξ hξs hcn0
            have hh := hE.h_bounds 0 (E.g^[n] ξ) (hs.trans hg1)
            set y := E.h 0 (E.g^[n] ξ)
            have hyξ : y ≤ ξ := by linarith [hh.1, hg2]
            have hξy : ξ - y ≤ n * E.σ + E.τ 0 := by linarith [hh.2, hg3]
            have hint_le : ∀ a : ℝ, s ≤ a → a ≤ ξ → |∫ r in a..ξ, deriv z r| ≤ (ξ - a) * D := by
              intro a hsa haξ
              have h1 : ∀ᵐ r ∂volume.restrict (Ioc a ξ), |deriv z r| ≤ D :=
                ae_mono (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc hsa hξt₁))
                  le_rfl) (ae_abs_le_essSupNorm hz_dbdd)
              rw [ae_restrict_iff' measurableSet_Ioc] at h1
              have hae : ∀ᵐ r ∂volume, r ∈ uIoc a ξ → ‖deriv z r‖ ≤ D :=
                h1.mono fun r hr hm => by
                  rw [uIoc_of_le haξ] at hm; simpa [Real.norm_eq_abs] using hr hm
              have hni := intervalIntegral.norm_integral_le_of_norm_le_const_ae hae
              rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr haξ)] at hni; linarith
            have hdiff : |z ξ - z y| ≤ 1 + (n * E.σ + E.τ 0) * D := by
              by_cases hys : s ≤ y
              · have hftc := hz_ac.integral_deriv_eq_sub hys (hys.trans hyξ)
                have := hint_le y hys hyξ
                have := mul_le_mul_of_nonneg_right hξy hD0
                rw [← hftc]; linarith
              · push Not at hys; rw [hz0 y hys, sub_zero]
                have hftc := hz_ac.integral_deriv_eq_sub le_rfl hξs; rw [hz1] at hftc
                have := hint_le s le_rfl hξs
                have := mul_le_mul_of_nonneg_right (show ξ - s ≤ n * E.σ + E.τ 0 by linarith) hD0
                have htri := abs_add_le (1 : ℝ) (∫ r in s..ξ, deriv z r); rw [abs_one] at htri
                rw [show z ξ = 1 + ∫ r in s..ξ, deriv z r by linarith]; linarith
            rw [abs_mul, abs_of_nonneg hcn.1]
            have hb1 := mul_le_mul_of_nonneg_left hdiff hcn.1
            have h2 := mul_le_mul_of_nonneg_right hcn.2
              (mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hE.σ_pos.le) hD0)
            linarith
        have hsum_abs : Summable (fun n => |cn n ξ * (z ξ - z (E.h 0 (E.g^[n] ξ)))|) :=
          Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm_le hmaj
        have htsum_bound : |∑' n, cn n ξ * (z ξ - z (E.h 0 (E.g^[n] ξ)))| ≤
            c ξ * (1 + E.τ 0 * D) + (A₀ / (1 - A₀) ^ 2) * (E.σ * B₀ * D) := by
          have h1 : |∑' n, cn n ξ * (z ξ - z (E.h 0 (E.g^[n] ξ)))| ≤
              ∑' n, |cn n ξ * (z ξ - z (E.h 0 (E.g^[n] ξ)))| := by
            have hns : Summable (fun n => ‖cn n ξ * (z ξ - z (E.h 0 (E.g^[n] ξ)))‖) := by
              simpa only [Real.norm_eq_abs] using hsum_abs
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hns
          have h2 := Summable.tsum_le_tsum hterm_le hsum_abs hmaj
          rw [((hc_sum ξ hξs).mul_right _).tsum_add (hgeom_n.summable.mul_right _),
            tsum_mul_right, tsum_mul_right, hgeom_n.tsum_eq,
            ← neumannSeries_def E.a E.g s (E.b 0) ξ] at h2
          exact h1.trans h2
        have hnf_le : |neumannSeries E.a E.g s f ξ| ≤ (1 - A₀)⁻¹ * F :=
          hnf.2.trans (mul_le_mul_of_nonneg_right hinv_le hF0)
        have h1_le_c : 1 ≤ c ξ / c_min := (one_le_div hc_min_pos).mpr (hc_ge_min ξ hξ.1)
        have hshift_term : (A₀ / (1 - A₀) ^ 2) * (E.σ * B₀ * D) ≤
            c ξ * ((E.σ * A₀ * B₀ * (1 - a₀)) / ((1 - A₀) ^ 2 * b₀ * (1 - a₀ ^ (N + 1))) * D) := by
          have hnn : 0 ≤ (A₀ / (1 - A₀) ^ 2) * (E.σ * B₀ * D) := by
            have := hE.σ_pos.le; positivity
          have hmul := mul_le_mul_of_nonneg_right h1_le_c hnn
          calc (A₀ / (1 - A₀) ^ 2) * (E.σ * B₀ * D)
              ≤ (c ξ / c_min) * ((A₀ / (1 - A₀) ^ 2) * (E.σ * B₀ * D)) := by linarith
            _ = c ξ * ((E.σ * A₀ * B₀ * (1 - a₀)) /
                  ((1 - A₀) ^ 2 * b₀ * (1 - a₀ ^ (N + 1))) * D) := by
                simp only [c_min]; field_simp
        have hforce_term : (1 - A₀)⁻¹ * F ≤ c ξ * (F / (c_min * (1 - A₀))) := by
          have hmul := mul_le_mul_of_nonneg_right h1_le_c (show 0 ≤ (1 - A₀)⁻¹ * F by positivity)
          calc (1 - A₀)⁻¹ * F ≤ (c ξ / c_min) * ((1 - A₀)⁻¹ * F) := by linarith
            _ = c ξ * (F / (c_min * (1 - A₀))) := by field_simp
        have htri := abs_add_le (∑' n, cn n ξ * (z ξ - z (E.h 0 (E.g^[n] ξ))))
          (neumannSeries E.a E.g s f ξ)
        have hfin : |deriv z ξ + c ξ * z ξ| ≤
            c ξ * (1 + E.τ 0 * D) +
              c ξ * ((E.σ * A₀ * B₀ * (1 - a₀)) /
                ((1 - A₀) ^ 2 * b₀ * (1 - a₀ ^ (N + 1))) * D) +
              c ξ * (F / (c_min * (1 - A₀))) := by rw [hEq]; linarith
        exact hfin.trans_eq (by simp only [K_rhs, α_N]; ring)
      have hc_meas_Icc : AEStronglyMeasurable c (volume.restrict (Icc s₁ t)) :=
        (aestronglyMeasurable_neumannSeries hEs.meas_a (hEs.meas_b 0) hEs.bdd_a
          hEs.norm_a_lt_one hEs.qmp_g hg_le
          (essBoundedOn_mono_set Icc_subset_Ici_self (hEs.bdd_b 0))).mono_measure
          (Measure.restrict_mono (Icc_subset_Icc hss₁ ht.2) le_rfl)
      have hc_bdd_Icc : EssBoundedOn c (Icc s₁ t) :=
        essBoundedOn_of_ae_le (C := B₀ / (1 - A₀))
          ((ae_restrict_mem measurableSet_Icc).mono fun ξ hξ => by
            have h := hc_le_top ξ (hss₁.trans hξ.1); rw [abs_of_nonneg h.1]; exact h.2)
      have hzt_le : |z t| ≤ |z s₁| + K_rhs :=
        integrating_factor_tail_bound hss₁ hs₁t hKrhs_nn hz_ac
          hc_meas_Icc hc_bdd_Icc (fun ξ hξ => (hc_le_top ξ (hss₁.trans hξ.1)).1) hrhs_ae
      have hzs₁ := hstrip s t₁ f z hs hst₁.le hf hz_ac hz_dbdd hz0 hz1 hzeq s₁
        ⟨hss₁, le_min (hs₁t.trans ht.2) le_rfl⟩
      have hKrhs_le : K_rhs ≤ 1 + (α_N / (1 - A₀) + 1 / (c_min * (1 - A₀))) * F + ρ * Z := by
        have h1 := mul_le_mul_of_nonneg_left hD_le hα_N_nn
        have h2 : α_N * ((B₀ * Z + F) / (1 - A₀)) = ρ * Z + (α_N / (1 - A₀)) * F := by
          rw [← hρ_eq]; ring
        have h3 : (α_N / (1 - A₀) + 1 / (c_min * (1 - A₀))) * F =
            (α_N / (1 - A₀)) * F + F / (c_min * (1 - A₀)) := by ring
        simp only [K_rhs]; linarith
      have hC1 : C_N + 1 ≤ C' := le_max_left _ _
      have hC2 : C_N + α_N / (1 - A₀) + 1 / (c_min * (1 - A₀)) ≤ C' := le_max_right _ _
      calc |z t| ≤ C_N * (1 + F) +
            (1 + (α_N / (1 - A₀) + 1 / (c_min * (1 - A₀))) * F + ρ * Z) := by linarith
        _ = (C_N + 1) + (C_N + α_N / (1 - A₀) + 1 / (c_min * (1 - A₀))) * F + ρ * Z := by ring
        _ ≤ C' + C' * F + ρ * Z := by nlinarith
        _ = C' * (1 + F) + ρ * Z := by ring
  have hZ_step : Z ≤ C' * (1 + F) + ρ * Z :=
    essSupNorm_le_of_ae_le (add_nonneg (mul_nonneg hC'_pos.le (by linarith)) (mul_nonneg hρ_nn hZ0))
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht => hz_all_le t ht)
  have hmul : (1 - ρ) * Z ≤ C' * (1 + F) := by linarith
  calc Z = ((1 - ρ) * Z) / (1 - ρ) := by field_simp
    _ ≤ (C' * (1 + F)) / (1 - ρ) := div_le_div_of_nonneg_right hmul h1ρ.le
    _ = (C' / (1 - ρ)) * (1 + F) := by ring

/-! ### Public Theorems -/

/-- **Proposition 2** (`[BB2, Theorem 1(a)]`): if
`0 ≤ a₀ ≤ a(t) ≤ A₀ < 1`, `0 < b₀ ≤ b(t) ≤ B₀`, and
`τ B₀ + σ A₀ B₀² (1 - a₀) / ((1 - A₀)² b₀) < 1 - A₀` on `[tBase, ∞)`, then the single-delay linear
neutral differential equation `E` is uniformly exponentially stable on `[tBase, ∞)`. -/
theorem proposition5_2 {E : NeutralEq 1} {tBase a₀ A₀ b₀ B₀ : ℝ}
    (hE : E.Admissible tBase)
    (ha₀ : 0 ≤ a₀) (ha_bounds : ∀ t ≥ tBase, a₀ ≤ E.a t ∧ E.a t ≤ A₀) (hA₀ : A₀ < 1)
    (hb₀ : 0 < b₀) (hb_bounds : ∀ t ≥ tBase, b₀ ≤ E.b 0 t ∧ E.b 0 t ≤ B₀)
    (hcond : E.τ 0 * B₀ + (E.σ * A₀ * B₀ ^ 2 * (1 - a₀)) / ((1 - A₀) ^ 2 * b₀) < 1 - A₀) :
    IsUniformlyExpStable E tBase := by
  obtain ⟨C, hC, hapriori⟩ :=
    prop52_apriori_bound hE ha₀ ha_bounds hA₀ hb₀ hb_bounds hcond
  exact isUniformlyExpStable_of_hasExpEstimate hE
    (hasExpEstimate_of_apriori_bound hE hC hapriori)

/-- Non-vacuity witness for `proposition5_2` on a genuine neutral differential equation with
nonzero neutral coefficient `a(t) = 1/4` and strictly delayed arguments `g(t) = h(t) = t - 1/4`. -/
theorem proposition5_2_hypotheses_inhabited :
    ∃ (E : NeutralEq 1) (tBase a₀ A₀ b₀ B₀ : ℝ),
      E.Admissible tBase ∧
      0 ≤ a₀ ∧ (∀ t ≥ tBase, a₀ ≤ E.a t ∧ E.a t ≤ A₀) ∧ A₀ < 1 ∧
      0 < b₀ ∧ (∀ t ≥ tBase, b₀ ≤ E.b 0 t ∧ E.b 0 t ≤ B₀) ∧
      E.τ 0 * B₀ + (E.σ * A₀ * B₀ ^ 2 * (1 - a₀)) / ((1 - A₀) ^ 2 * b₀) < 1 - A₀ ∧
      (∀ t : ℝ, E.a t ≠ 0) ∧ (∀ t : ℝ, E.g t < t) ∧ (∀ t : ℝ, E.h 0 t < t) := by
  let E : NeutralEq 1 :=
    { a := fun _ => (1 / 4 : ℝ), b := fun _ _ => (1 / 2 : ℝ),
      g := fun t => t - 1 / 4, h := fun _ t => t - 1 / 4,
      σ := 1 / 4, τ := fun _ => 1 / 4 }
  have hqmp : QuasiMeasurePreserving E.g (volume.restrict (Ici (0 : ℝ))) volume :=
    (measurePreserving_sub_right (volume : Measure ℝ) (1 / 4 : ℝ)).quasiMeasurePreserving.mono_left
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have hE : E.Admissible 0 :=
    { meas_a := measurable_const
      meas_b := fun _ => measurable_const
      meas_g := (measurable_id.sub measurable_const).nullMeasurable
      meas_h := fun _ => (measurable_id.sub measurable_const).nullMeasurable
      bdd_a := essBoundedOn_of_ae_le (C := 1 / 4)
        (Filter.Eventually.of_forall fun _ => by norm_num [E])
      norm_a_lt_one := lt_of_le_of_lt
        (essSupNorm_le_of_ae_le (C := 1 / 4) (by norm_num)
          (Filter.Eventually.of_forall fun _ => by norm_num [E]))
        (by norm_num)
      bdd_b := fun _ => essBoundedOn_of_ae_le (C := 1 / 2)
        (Filter.Eventually.of_forall fun _ => by norm_num [E])
      qmp_g := hqmp
      σ_pos := by norm_num [E]
      τ_pos := fun _ => by norm_num [E]
      g_bounds := fun t _ => by simp only [E]; constructor <;> linarith
      h_bounds := fun _ t _ => by simp only [E]; constructor <;> linarith }
  refine ⟨E, 0, 1 / 4, 1 / 4, 1 / 2, 1 / 2, hE, by norm_num,
    fun _ _ => by norm_num [E], by norm_num, by norm_num,
    fun _ _ => by norm_num [E], by norm_num [E],
    fun _ => by norm_num [E],
    fun t => by simp only [E]; linarith,
    fun t => by simp only [E]; linarith⟩

end Papers.arxiv_2012_11491
