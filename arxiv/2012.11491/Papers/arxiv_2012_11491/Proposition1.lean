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
import Papers.arxiv_2012_11491.MainTheorems
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Proposition 1: Exponential Stability Tests for Single-Delay Neutral Equations

This module proves Proposition 1 (conditions `(1.4)`, `(1.5)`, and `(1.6)`) of Berezansky and
Braverman's paper *Solution estimates and stability tests for linear neutral differential
equations* (`arXiv:2012.11491`) unconditionally under standard Lean axioms.

It establishes:
1. A unified Bohl–Perron exponential stability principle (`exp_stability_of_apriori_bound`)
   reducing uniform exponential stability to a uniform `L∞` a priori bound on normalized
   solutions of perturbed neutral equations.
2. Positivity and integral bounds for the fundamental function of non-oscillatory pure delay
   equations via monotone Riccati iteration.
3. The three exponential stability tests `proposition5_1_a`, `proposition5_1_b`,
   `proposition5_1_c`, their combined disjunction `proposition5_1`, and a non-vacuity witness
   `proposition5_1_hypotheses_inhabited`.
-/

public section

namespace Papers.arxiv_2012_11491

open MeasureTheory Set Filter
open scoped Topology ENNReal

/-! ### Auxiliary measure, continuity, and algebraic helpers -/

private lemma ae_Icc_of_Ici {tBase s t₁ : ℝ} {P : ℝ → Prop} (hs : tBase ≤ s)
    (hP : ∀ᵐ t ∂volume.restrict (Ici tBase), P t) : ∀ᵐ t ∂volume.restrict (Icc s t₁), P t :=
  ae_mono (Measure.restrict_mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs)) le_rfl) hP

private lemma ae_abs_le_of_Ici {f : ℝ → ℝ} {tBase s t₁ : ℝ} (hs : tBase ≤ s)
    (hf : EssBoundedOn f (Ici tBase)) :
    ∀ᵐ t ∂volume.restrict (Icc s t₁), |f t| ≤ essSupNorm f (Ici tBase) :=
  ae_Icc_of_Ici hs (ae_abs_le_essSupNorm hf)

private lemma qmp_Icc_of_admissible {m : ℕ} {E : NeutralEq m} {tBase s : ℝ} (t₁ : ℝ)
    (hE : E.Admissible tBase) (hs : tBase ≤ s) :
    QuasiMeasurePreserving E.g (volume.restrict (Icc s t₁)) volume :=
  (hE.mono hs).qmp_g.mono_left
    (Measure.absolutelyContinuous_of_le (Measure.restrict_mono Icc_subset_Ici_self le_rfl))

private lemma ae_Ici_of_ae_Icc_nat {t₀ : ℝ} {P : ℝ → Prop}
    (h : ∀ N : ℕ, ∀ᵐ t ∂volume.restrict (Icc t₀ (t₀ + N)), P t) :
    ∀ᵐ t ∂volume.restrict (Ici t₀), P t := by
  rw [show Ici t₀ = ⋃ N : ℕ, Icc t₀ (t₀ + N) from Subset.antisymm (fun t ht =>
    mem_iUnion.mpr (let ⟨N, hN⟩ := exists_nat_ge (t - t₀); ⟨N, ht, by linarith⟩))
    (iUnion_subset fun _ => Icc_subset_Ici_self), ae_restrict_iUnion_iff]; exact h

private lemma abs_le_essSupNorm_of_continuousOn {a b : ℝ} {z : ℝ → ℝ}
    (hab : a < b) (hcont : ContinuousOn z (Icc a b)) :
    ∀ t ∈ Icc a b, |z t| ≤ essSupNorm z (Icc a b) := by
  have hbdd : EssBoundedOn z (Icc a b) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    exact essBoundedOn_of_ae_le (C := C) ((ae_restrict_mem measurableSet_Icc).mono fun t ht => by
      simpa [Real.norm_eq_abs] using hC t ht)
  intro t ht; by_contra hgt; push Not at hgt
  set M := essSupNorm z (Icc a b)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hcont.abs t ht (isOpen_Ioi.mem_nhds hgt))
  have hlohi : max a (t - ε / 2) < min b (t + ε / 2) := lt_min
    (max_lt hab (by linarith [ht.2, hε])) (max_lt (by linarith [ht.1, hε]) (by linarith [hε]))
  have hsub : Ioo (max a (t - ε / 2)) (min b (t + ε / 2)) ⊆ Metric.ball t ε ∩ Icc a b :=
    fun τ hτ => ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;>
        linarith [lt_of_le_of_lt (le_max_right a _) hτ.1, lt_of_lt_of_le hτ.2 (min_le_right b _)],
      ⟨(le_max_left a _).trans hτ.1.le, hτ.2.le.trans (min_le_left b _)⟩⟩
  have hpos : 0 < volume (Metric.ball t ε ∩ Icc a b) :=
    lt_of_lt_of_le (by simp [Real.volume_Ioo, sub_pos.mpr hlohi]) (measure_mono hsub)
  have hzero : volume (Metric.ball t ε ∩ Icc a b) = 0 := by
    have h1 := (ae_restrict_iff' measurableSet_Icc).mp (ae_abs_le_essSupNorm hbdd)
    rw [ae_iff] at h1
    refine measure_mono_null ?_ h1
    intro τ hτ himp; exact (not_le_of_gt (hball hτ)) (himp hτ.2)
  exact hpos.ne' hzero

private lemma abs_z_le_of_le {s t₁ : ℝ} {z : ℝ → ℝ} (hst₁ : s < t₁)
    (hz_ac : ODE.IsLocallyACOnIci z s) (hz_lt : ∀ t < s, z t = 0) :
    ∀ τ ≤ t₁, |z τ| ≤ essSupNorm z (Icc s t₁) := by
  have hpt := abs_le_essSupNorm_of_continuousOn hst₁ (hz_ac.continuousOn.mono Icc_subset_Ici_self)
  intro τ hτ; by_cases hlt : τ < s
  · rw [hz_lt τ hlt, abs_zero]; exact essSupNorm_nonneg _ _
  · exact hpt τ ⟨not_lt.mp hlt, hτ⟩

private lemma aestronglyMeasurable_fundamentalFunc_snd {m : ℕ} {E : NeutralEq m} {t₀ t₁ : ℝ}
    {X : ℝ → ℝ → ℝ} (hE : E.Admissible t₀) (hX : IsFundamentalFunction E t₀ X)
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    AEStronglyMeasurable (fun s => X t s) (volume.restrict (Icc t₀ t)) := by
  obtain ⟨K, hKm, _, hXeq, _⟩ := exists_derivKernel_fundamentalFunction (t₁ := t₁) hE hX
  let F : ℝ → ℝ → ℝ := fun s τ => if s < τ then K τ s else 0
  have hint_sm : StronglyMeasurable (fun s => ∫ τ in Icc t₀ t, F s τ) :=
    (Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      (hKm.comp (measurable_snd.prodMk measurable_fst))
      measurable_const).stronglyMeasurable.integral_prod_right
  refine ((stronglyMeasurable_const : StronglyMeasurable fun _ : ℝ => (1 : ℝ)).add
    hint_sm).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  dsimp only [Pi.add_apply]
  rw [hXeq s ⟨hs.1, hs.2.trans ht.2⟩ t ⟨hs.2, ht.2⟩, intervalIntegral.integral_of_le hs.2]
  have hset : Ioc s t = Ioi s ∩ Icc t₀ t := by
    ext τ; simp only [mem_Ioc, mem_inter_iff, mem_Icc, mem_Ioi]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, ⟨hs.1.trans h1.le, h2⟩⟩, fun ⟨h1, ⟨_, h2⟩⟩ => ⟨h1, h2⟩⟩
  congr 1; rw [hset, ← Measure.restrict_restrict measurableSet_Ioi,
    ← integral_indicator measurableSet_Ioi]
  exact integral_congr_ae (Filter.Eventually.of_forall fun τ => by simp [Set.indicator, F])

private lemma intervalIntegrable_of_essBoundedOn {u : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hm : AEStronglyMeasurable u (volume.restrict (Icc a b))) (hb : EssBoundedOn u (Icc a b)) :
    IntervalIntegrable u volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hle : volume.restrict (Ioc a b) ≤ volume.restrict (Icc a b) :=
    Measure.restrict_mono Ioc_subset_Icc_self le_rfl
  refine Integrable.mono' (integrableOn_const (C := essSupNorm u (Icc a b))
    (hs := measure_Ioc_lt_top.ne)) (hm.mono_measure hle) ?_
  filter_upwards [ae_mono hle (ae_abs_le_essSupNorm hb)] with t ht
  simpa [Real.norm_eq_abs] using ht

private lemma ae_shift_mul_bound {m : ℕ} {E : NeutralEq m} {tBase s t₁ : ℝ} {w y : ℝ → ℝ}
    (hE : E.Admissible tBase) (hs : tBase ≤ s)
    (hw : EssBoundedOn w (Ici tBase)) (hy : EssBoundedOn y (Icc s t₁)) :
    ∀ᵐ t ∂volume.restrict (Icc s t₁),
      |if s ≤ E.g t then w t * y (E.g t) else 0| ≤
        essSupNorm w (Ici tBase) * essSupNorm y (Icc s t₁) := by
  have hEs := hE.mono hs
  have hyg := ae_comp_of_qmp (qmp_Icc_of_admissible t₁ hE hs) measurableSet_Icc
    (ae_abs_le_essSupNorm hy)
  filter_upwards [ae_abs_le_of_Ici hs hw, hyg, ae_restrict_mem measurableSet_Icc] with
    t hwt hygt htm
  split_ifs with hge
  · rw [abs_mul]
    exact mul_le_mul hwt (hygt ⟨hge, by linarith [(hEs.g_bounds t htm.1).1, htm.2]⟩)
      (abs_nonneg _) (essSupNorm_nonneg _ _)
  · rw [abs_zero]; exact mul_nonneg (essSupNorm_nonneg _ _) (essSupNorm_nonneg _ _)

/-! ### Part 1: Unified Bohl–Perron Perturbation Principle -/

private noncomputable def expTiltForcing (E : NeutralEq 1) (s lam : ℝ) (z : ℝ → ℝ) (τ : ℝ) : ℝ :=
  lam * z τ +
    (if s ≤ E.g τ then
      E.a τ * (Real.exp (lam * (τ - E.g τ)) - 1) * deriv z (E.g τ) -
        lam * E.a τ * Real.exp (lam * (τ - E.g τ)) * z (E.g τ)
    else 0) -
    E.b 0 τ * (Real.exp (lam * (τ - E.h 0 τ)) - 1) * z (E.h 0 τ)

private lemma exp_tilt_props {E : NeutralEq 1} {tBase s T lam : ℝ}
    (hE : E.Admissible tBase) (hs : tBase ≤ s) (hlam : 0 < lam) :
    let x : ℝ → ℝ := fun τ => fundamentalFunc E tBase τ s
    let z : ℝ → ℝ := fun τ => if τ < s then 0 else Real.exp (lam * (τ - s)) * x τ
    ODE.IsLocallyACOnIci z s ∧ (∀ u ≥ s, EssBoundedOn (deriv z) (Icc s u)) ∧
    (∀ τ < s, z τ = 0) ∧ z s = 1 ∧
    NullMeasurable (expTiltForcing E s lam z) (volume.restrict (Ici s)) ∧
    (∀ᵐ τ ∂volume.restrict (Icc s T),
      deriv z τ - (if s ≤ E.g τ then E.a τ * deriv z (E.g τ) else 0) +
        E.b 0 τ * z (E.h 0 τ) = expTiltForcing E s lam z τ) := by
  dsimp only; set x : ℝ → ℝ := fun τ => fundamentalFunc E tBase τ s
  obtain ⟨hx_ac, hx_dbdd, hx_init, hx_eq⟩ := (isSolution_iff _ _ _ _ _ _).mp
    ((isFundamentalFunction_iff _ _ _).mp (isFundamentalFunction_fundamentalFunc hE) s hs)
  let z : ℝ → ℝ := fun τ => if τ < s then 0 else Real.exp (lam * (τ - s)) * x τ
  have hz_lt : ∀ τ < s, z τ = 0 := fun τ hτ => by simp [z, hτ]
  have hz_s : z s = 1 := by
    have hxs : x s = 1 := by dsimp only [x]; rw [hx_init s le_rfl, fundInit_self]
    simp [z, hxs]
  have hz_ac : ODE.IsLocallyACOnIci z s := by
    have hmul_ac := (ODE.isLocallyACOnIci_of_contDiffOn (x := fun τ => Real.exp (lam * (τ - s)))
      (b := s) (by fun_prop)).mul hx_ac
    rw [ODE.isLocallyACOnIci_iff] at hmul_ac ⊢; intro a b ha hab
    refine (hmul_ac ha hab).congr fun τ hτ => ?_
    rw [uIcc_of_le hab] at hτ; simp [z, x, Pi.mul_apply, not_lt.mpr (ha.trans hτ.1)]
  have hz_deriv_ae : ∀ᵐ τ ∂volume.restrict (Ici s),
      deriv z τ = lam * z τ + Real.exp (lam * (τ - s)) * deriv x τ := by
    have hIoi : ∀ᵐ τ ∂volume.restrict (Ici s), τ ∈ Ioi s := by
      rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]; exact ae_restrict_mem measurableSet_Ioi
    filter_upwards [hIoi, hx_ac.ae_differentiableAt] with τ hτ hdx
    have hev : z =ᶠ[𝓝 τ] fun u => Real.exp (lam * (u - s)) * x u :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hτ) fun u hu => by simp [z, not_lt.mpr hu.le]
    have hlin : HasDerivAt (fun u => lam * (u - s)) lam τ := by
      simpa using ((hasDerivAt_id τ).sub_const s).const_mul lam
    have hd_prod : HasDerivAt (fun u => Real.exp (lam * (u - s)) * x u)
        (Real.exp (lam * (τ - s)) * lam * x τ + Real.exp (lam * (τ - s)) * deriv x τ) τ :=
      hlin.exp.mul hdx.hasDerivAt
    rw [hev.deriv_eq, hd_prod.deriv, show z τ = Real.exp (lam * (τ - s)) * x τ by
      simp [z, not_lt.mpr hτ.le]]; ring
  have hz_dbdd : ∀ u ≥ s, EssBoundedOn (deriv z) (Icc s u) := by
    intro u hu
    obtain ⟨Cx, hCx⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hz_ac.continuousOn.mono Icc_subset_Ici_self)
    refine essBoundedOn_of_ae_le
      (C := lam * Cx + Real.exp (lam * (u - s)) * essSupNorm (deriv x) (Icc s u)) ?_
    filter_upwards [ae_Icc_of_Ici le_rfl hz_deriv_ae,
      ae_abs_le_essSupNorm (hx_dbdd u hu), ae_restrict_mem measurableSet_Icc] with τ hdτ hdxτ hτm
    rw [hdτ]
    have h1 : |z τ| ≤ Cx := by simpa [Real.norm_eq_abs] using hCx τ hτm
    have h2 : Real.exp (lam * (τ - s)) ≤ Real.exp (lam * (u - s)) :=
      Real.exp_le_exp.mpr (by nlinarith [hτm.2])
    calc |lam * z τ + Real.exp (lam * (τ - s)) * deriv x τ|
        ≤ lam * |z τ| + Real.exp (lam * (τ - s)) * |deriv x τ| := by
          simpa [abs_mul, abs_of_pos hlam, abs_of_pos (Real.exp_pos _)] using
            abs_add_le (lam * z τ) (Real.exp (lam * (τ - s)) * deriv x τ)
      _ ≤ lam * Cx + Real.exp (lam * (u - s)) * essSupNorm (deriv x) (Icc s u) := by gcongr
  have hz_meas := measurable_of_zero_Iio_continuousOn_Ici hz_ac.continuousOn hz_lt
  have hf_meas : NullMeasurable (expTiltForcing E s lam z) (volume.restrict (Ici s)) := by
    have ha := (nullMeasurable_restrict_mono (Ici_subset_Ici.mpr hs) hE.meas_a).aemeasurable
    have hb := (nullMeasurable_restrict_mono (Ici_subset_Ici.mpr hs) (hE.meas_b 0)).aemeasurable
    have hg := nullMeasurable_restrict_mono (Ici_subset_Ici.mpr hs) hE.meas_g
    have hh := (nullMeasurable_restrict_mono (Ici_subset_Ici.mpr hs) (hE.meas_h 0)).aemeasurable
    have hexp_g : AEMeasurable (fun τ => Real.exp (lam * (τ - E.g τ)))
        (volume.restrict (Ici s)) := Real.continuous_exp.measurable.comp_aemeasurable
      (measurable_const.aemeasurable.mul (measurable_id.aemeasurable.sub hg.aemeasurable))
    have hexp_h : AEMeasurable (fun τ => Real.exp (lam * (τ - E.h 0 τ)))
        (volume.restrict (Ici s)) := Real.continuous_exp.measurable.comp_aemeasurable
      (measurable_const.aemeasurable.mul (measurable_id.aemeasurable.sub hh))
    have hite : NullMeasurable (fun τ => if s ≤ E.g τ then
        E.a τ * (Real.exp (lam * (τ - E.g τ)) - 1) * deriv z (E.g τ) -
          lam * E.a τ * Real.exp (lam * (τ - E.g τ)) * z (E.g τ) else 0)
        (volume.restrict (Ici s)) := nullMeasurable_ite_le_const_right hg
      (((ha.mul (hexp_g.sub measurable_const.aemeasurable)).mul
        ((measurable_deriv z).comp_aemeasurable hg.aemeasurable)).sub
        (((measurable_const.aemeasurable.mul ha).mul hexp_g).mul
          (hz_meas.comp_aemeasurable hg.aemeasurable))).nullMeasurable
      measurable_const.nullMeasurable
    exact (((measurable_const.aemeasurable.mul hz_meas.aemeasurable).add hite.aemeasurable).sub
      ((hb.mul (hexp_h.sub measurable_const.aemeasurable)).mul
        (hz_meas.comp_aemeasurable hh))).nullMeasurable
  have hz_eq_T : ∀ᵐ τ ∂volume.restrict (Icc s T),
      deriv z τ - (if s ≤ E.g τ then E.a τ * deriv z (E.g τ) else 0) +
        E.b 0 τ * z (E.h 0 τ) = expTiltForcing E s lam z τ := by
    filter_upwards [ae_Icc_of_Ici le_rfl hx_eq, ae_Icc_of_Ici le_rfl hz_deriv_ae,
      ae_comp_of_qmp (qmp_Icc_of_admissible T hE hs) measurableSet_Ici hz_deriv_ae] with
      τ hxτ hdzτ hdzgτ
    simp only [Fin.sum_univ_one, Pi.zero_apply] at hxτ
    have hterm_h : Real.exp (lam * (τ - s)) * x (E.h 0 τ) =
        Real.exp (lam * (τ - E.h 0 τ)) * z (E.h 0 τ) := by
      by_cases hh : E.h 0 τ < s
      · have hxh : x (E.h 0 τ) = 0 := by
          dsimp only [x]; rw [hx_init (E.h 0 τ) hh.le, fundInit_of_ne hh.ne]
        rw [hxh, hz_lt (E.h 0 τ) hh, mul_zero, mul_zero]
      · have hzh : z (E.h 0 τ) = Real.exp (lam * (E.h 0 τ - s)) * x (E.h 0 τ) := by simp [z, hh]
        rw [hzh, ← mul_assoc, ← Real.exp_add]; congr 2; ring
    have hterm_g : Real.exp (lam * (τ - s)) *
        (E.a τ * (if E.g τ < s then 0 else deriv x (E.g τ))) =
        if s ≤ E.g τ then
          E.a τ * Real.exp (lam * (τ - E.g τ)) * (deriv z (E.g τ) - lam * z (E.g τ))
        else 0 := by
      by_cases hg : E.g τ < s
      · simp [hg, not_le.mpr hg]
      · have hge := not_lt.mp hg; simp only [hg, ↓reduceIte, hge]
        have hd_g := hdzgτ hge
        have hexp_split : Real.exp (lam * (τ - s)) =
            Real.exp (lam * (τ - E.g τ)) * Real.exp (lam * (E.g τ - s)) := by
          rw [← Real.exp_add]; congr 1; ring
        have hdx_g : Real.exp (lam * (E.g τ - s)) * deriv x (E.g τ) =
            deriv z (E.g τ) - lam * z (E.g τ) := by linarith
        rw [← hdx_g, hexp_split]; ring
    have h1 : Real.exp (lam * (τ - s)) * deriv x τ -
        Real.exp (lam * (τ - s)) * (E.a τ * (if E.g τ < s then 0 else deriv x (E.g τ))) +
        E.b 0 τ * (Real.exp (lam * (τ - s)) * x (E.h 0 τ)) = 0 := by
      have : Real.exp (lam * (τ - s)) * ((deriv x τ - E.a τ *
          (if E.g τ < s then 0 else deriv x (E.g τ))) + E.b 0 τ * x (E.h 0 τ)) = 0 := by
        change Real.exp (lam * (τ - s)) * ((deriv (fun t => fundamentalFunc E tBase t s) τ -
          E.a τ * (if E.g τ < s then 0 else deriv (fun t => fundamentalFunc E tBase t s) (E.g τ))) +
          E.b 0 τ * fundamentalFunc E tBase (E.h 0 τ) s) = 0
        rw [hxτ, mul_zero]
      linarith
    have hterm_d : Real.exp (lam * (τ - s)) * deriv x τ = deriv z τ - lam * z τ := by linarith
    rw [hterm_d, hterm_g, hterm_h] at h1
    dsimp only [expTiltForcing]; split_ifs at h1 ⊢ <;> linarith
  exact ⟨hz_ac, hz_dbdd, hz_lt, hz_s, hf_meas, hz_eq_T⟩

private lemma exp_tilt_f_bound {E : NeutralEq 1} {tBase s T lam : ℝ} {z : ℝ → ℝ}
    (hE : E.Admissible tBase) (hs : tBase ≤ s) (hsT : s < T) (hlam : 0 < lam)
    (hAexp_lt : essSupNorm E.a (Ici tBase) * Real.exp (lam * E.σ) < 1)
    (hz_ac : ODE.IsLocallyACOnIci z s) (hz_dbdd : EssBoundedOn (deriv z) (Icc s T))
    (hz_lt : ∀ τ < s, z τ = 0)
    (hz_eq : ∀ᵐ τ ∂volume.restrict (Icc s T),
      deriv z τ - (if s ≤ E.g τ then E.a τ * deriv z (E.g τ) else 0) +
        E.b 0 τ * z (E.h 0 τ) = expTiltForcing E s lam z τ) :
    let A := essSupNorm E.a (Ici tBase); let B := essSupNorm (E.b 0) (Ici tBase)
    let D := (lam + lam * A * Real.exp (lam * E.σ) + B * Real.exp (lam * E.τ 0)) /
      (1 - A * Real.exp (lam * E.σ))
    let eps := lam + A * (Real.exp (lam * E.σ) - 1) * D +
      lam * A * Real.exp (lam * E.σ) + B * (Real.exp (lam * E.τ 0) - 1)
    EssBoundedOn (expTiltForcing E s lam z) (Icc s T) ∧
    essSupNorm (expTiltForcing E s lam z) (Icc s T) ≤ eps * essSupNorm z (Icc s T) := by
  dsimp only
  set A := essSupNorm E.a (Ici tBase); set B := essSupNorm (E.b 0) (Ici tBase)
  set Z := essSupNorm z (Icc s T); set Dz := essSupNorm (deriv z) (Icc s T)
  have hA0 : 0 ≤ A := essSupNorm_nonneg _ _; have hB0 : 0 ≤ B := essSupNorm_nonneg _ _
  have hZ0 : 0 ≤ Z := essSupNorm_nonneg _ _; have hDz0 : 0 ≤ Dz := essSupNorm_nonneg _ _
  have h1Aexp : 0 < 1 - A * Real.exp (lam * E.σ) := sub_pos.mpr hAexp_lt
  set D := (lam + lam * A * Real.exp (lam * E.σ) + B * Real.exp (lam * E.τ 0)) /
    (1 - A * Real.exp (lam * E.σ))
  set eps := lam + A * (Real.exp (lam * E.σ) - 1) * D +
    lam * A * Real.exp (lam * E.σ) + B * (Real.exp (lam * E.τ 0) - 1)
  have hD0 : 0 ≤ D := by simp only [D]; positivity
  have hσ_e : 0 ≤ Real.exp (lam * E.σ) - 1 := by
    linarith [Real.one_le_exp (mul_nonneg hlam.le hE.σ_pos.le)]
  have hτ_e : 0 ≤ Real.exp (lam * E.τ 0) - 1 := by
    linarith [Real.one_le_exp (mul_nonneg hlam.le (hE.τ_pos 0).le)]
  have hz_le := abs_z_le_of_le hsT hz_ac hz_lt; have hEs := hE.mono hs
  have hdz_g := ae_comp_of_qmp (qmp_Icc_of_admissible T hE hs) measurableSet_Icc
    (ae_abs_le_essSupNorm hz_dbdd)
  have hDz_le : Dz ≤ D * Z := by
    have hineq : Dz ≤ A * Real.exp (lam * E.σ) * Dz +
        (lam + lam * A * Real.exp (lam * E.σ) + B * Real.exp (lam * E.τ 0)) * Z := by
      refine essSupNorm_le_of_ae_le (by positivity) ?_
      filter_upwards [hz_eq, ae_abs_le_of_Ici hs hE.bdd_a, ae_abs_le_of_Ici hs (hE.bdd_b 0),
        hdz_g, ae_restrict_mem measurableSet_Icc] with τ heq haτ hbτ hdzg hτm
      have hg_b := hEs.g_bounds τ hτm.1; have hh_b := hEs.h_bounds 0 τ hτm.1
      rw [show deriv z τ = lam * z τ + (if s ≤ E.g τ then
          E.a τ * Real.exp (lam * (τ - E.g τ)) * deriv z (E.g τ) -
            lam * E.a τ * Real.exp (lam * (τ - E.g τ)) * z (E.g τ) else 0) -
          E.b 0 τ * Real.exp (lam * (τ - E.h 0 τ)) * z (E.h 0 τ) by
        dsimp only [expTiltForcing] at heq; split_ifs at heq ⊢ <;> linarith]
      have hsh : |if s ≤ E.g τ then
          E.a τ * Real.exp (lam * (τ - E.g τ)) * deriv z (E.g τ) -
            lam * E.a τ * Real.exp (lam * (τ - E.g τ)) * z (E.g τ)
        else 0| ≤ A * Real.exp (lam * E.σ) * Dz + lam * A * Real.exp (lam * E.σ) * Z := by
        split_ifs with hge
        · have hexp_g := Real.exp_le_exp.mpr (show lam * (τ - E.g τ) ≤ lam * E.σ by
            nlinarith [hg_b.2])
          have h1 : |E.a τ * Real.exp (lam * (τ - E.g τ)) * deriv z (E.g τ)| ≤
              A * Real.exp (lam * E.σ) * Dz := by
            rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul (mul_le_mul haτ hexp_g (Real.exp_pos _).le hA0)
              (hdzg ⟨hge, by linarith [hg_b.1, hτm.2]⟩) (abs_nonneg _) (by positivity)
          have h2 : |lam * E.a τ * Real.exp (lam * (τ - E.g τ)) * z (E.g τ)| ≤
              lam * A * Real.exp (lam * E.σ) * Z := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos hlam, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left haτ hlam.le)
              hexp_g (Real.exp_pos _).le (by positivity))
              (hz_le (E.g τ) (by linarith [hg_b.1, hτm.2])) (abs_nonneg _) (by positivity)
          exact (abs_sub _ _).trans (add_le_add h1 h2)
        · rw [abs_zero]; positivity
      have hb_t : |E.b 0 τ * Real.exp (lam * (τ - E.h 0 τ)) * z (E.h 0 τ)| ≤
          B * Real.exp (lam * E.τ 0) * Z := by
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (mul_le_mul hbτ (Real.exp_le_exp.mpr (by nlinarith [hh_b.2]))
          (Real.exp_pos _).le hB0) (hz_le (E.h 0 τ) (by linarith [hh_b.1, hτm.2]))
          (abs_nonneg _) (by positivity)
      have hl_t : |lam * z τ| ≤ lam * Z := by
        rw [abs_mul, abs_of_pos hlam]; exact mul_le_mul_of_nonneg_left (hz_le τ hτm.2) hlam.le
      set sh := if s ≤ E.g τ then
        E.a τ * Real.exp (lam * (τ - E.g τ)) * deriv z (E.g τ) -
          lam * E.a τ * Real.exp (lam * (τ - E.g τ)) * z (E.g τ) else 0
      linarith [abs_sub (lam * z τ + sh)
          (E.b 0 τ * Real.exp (lam * (τ - E.h 0 τ)) * z (E.h 0 τ)),
        abs_add_le (lam * z τ) sh]
    have hmul : (1 - A * Real.exp (lam * E.σ)) * Dz ≤
        (lam + lam * A * Real.exp (lam * E.σ) + B * Real.exp (lam * E.τ 0)) * Z := by linarith
    calc Dz = (1 - A * Real.exp (lam * E.σ)) * Dz / (1 - A * Real.exp (lam * E.σ)) := by field_simp
      _ ≤ (lam + lam * A * Real.exp (lam * E.σ) + B * Real.exp (lam * E.τ 0)) * Z /
            (1 - A * Real.exp (lam * E.σ)) := div_le_div_of_nonneg_right hmul h1Aexp.le
      _ = D * Z := by simp only [D]; ring
  have hf_ae : ∀ᵐ τ ∂volume.restrict (Icc s T), |expTiltForcing E s lam z τ| ≤ eps * Z := by
    filter_upwards [ae_abs_le_of_Ici hs hE.bdd_a, ae_abs_le_of_Ici hs (hE.bdd_b 0),
      hdz_g, ae_restrict_mem measurableSet_Icc] with τ haτ hbτ hdzg hτm
    have hg_b := hEs.g_bounds τ hτm.1; have hh_b := hEs.h_bounds 0 τ hτm.1
    have hsh : |if s ≤ E.g τ then
        E.a τ * (Real.exp (lam * (τ - E.g τ)) - 1) * deriv z (E.g τ) -
          lam * E.a τ * Real.exp (lam * (τ - E.g τ)) * z (E.g τ)
      else 0| ≤ A * (Real.exp (lam * E.σ) - 1) * (D * Z) +
        lam * A * Real.exp (lam * E.σ) * Z := by
      split_ifs with hge
      · have heg_nn : 0 ≤ Real.exp (lam * (τ - E.g τ)) - 1 := by
          linarith [Real.one_le_exp (mul_nonneg hlam.le hg_b.1)]
        have heg_le : Real.exp (lam * (τ - E.g τ)) - 1 ≤ Real.exp (lam * E.σ) - 1 := by
          linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hg_b.2 hlam.le)]
        have h1 : |E.a τ * (Real.exp (lam * (τ - E.g τ)) - 1) * deriv z (E.g τ)| ≤
            A * (Real.exp (lam * E.σ) - 1) * (D * Z) := by
          rw [abs_mul, abs_mul, abs_of_nonneg heg_nn]
          exact mul_le_mul (mul_le_mul haτ heg_le heg_nn hA0)
            ((hdzg ⟨hge, by linarith [hg_b.1, hτm.2]⟩).trans hDz_le)
            (abs_nonneg _) (mul_nonneg hA0 hσ_e)
        have h2 : |lam * E.a τ * Real.exp (lam * (τ - E.g τ)) * z (E.g τ)| ≤
            lam * A * Real.exp (lam * E.σ) * Z := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos hlam, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left haτ hlam.le)
            (Real.exp_le_exp.mpr (by nlinarith [hg_b.2])) (Real.exp_pos _).le (by positivity))
            (hz_le (E.g τ) (by linarith [hg_b.1, hτm.2])) (abs_nonneg _) (by positivity)
        exact (abs_sub _ _).trans (add_le_add h1 h2)
      · rw [abs_zero]; positivity
    have heh_nn : 0 ≤ Real.exp (lam * (τ - E.h 0 τ)) - 1 := by
      linarith [Real.one_le_exp (mul_nonneg hlam.le hh_b.1)]
    have hb_t : |E.b 0 τ * (Real.exp (lam * (τ - E.h 0 τ)) - 1) * z (E.h 0 τ)| ≤
        B * (Real.exp (lam * E.τ 0) - 1) * Z := by
      rw [abs_mul, abs_mul, abs_of_nonneg heh_nn]
      exact mul_le_mul (mul_le_mul hbτ
        (by linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh_b.2 hlam.le)])
        heh_nn hB0) (hz_le (E.h 0 τ) (by linarith [hh_b.1, hτm.2]))
        (abs_nonneg _) (mul_nonneg hB0 hτ_e)
    have hl_t : |lam * z τ| ≤ lam * Z := by
      rw [abs_mul, abs_of_pos hlam]; exact mul_le_mul_of_nonneg_left (hz_le τ hτm.2) hlam.le
    dsimp only [expTiltForcing]
    have hsum_eq : lam * Z + (A * (Real.exp (lam * E.σ) - 1) * (D * Z) +
        lam * A * Real.exp (lam * E.σ) * Z) + B * (Real.exp (lam * E.τ 0) - 1) * Z =
        eps * Z := by simp only [eps]; ring
    set sh := if s ≤ E.g τ then
      E.a τ * (Real.exp (lam * (τ - E.g τ)) - 1) * deriv z (E.g τ) -
        lam * E.a τ * Real.exp (lam * (τ - E.g τ)) * z (E.g τ) else 0
    linarith [abs_sub (lam * z τ + sh)
        (E.b 0 τ * (Real.exp (lam * (τ - E.h 0 τ)) - 1) * z (E.h 0 τ)),
      abs_add_le (lam * z τ) sh]
  exact ⟨essBoundedOn_of_ae_le hf_ae,
    essSupNorm_le_of_ae_le (mul_nonneg (by simp only [eps]; positivity) hZ0) hf_ae⟩

/-- Unified Bohl–Perron exponential stability principle: if every normalized solution of a
perturbed single-delay neutral equation on `[s, t₁]` satisfies a uniform `L∞` a priori bound
`‖z‖_[s,t₁] ≤ C (1 + ‖f‖_[s,t₁])`, then the homogeneous equation is uniformly exponentially
stable. -/
theorem exp_stability_of_apriori_bound {E : NeutralEq 1} {tBase : ℝ}
    (hE : E.Admissible tBase)
    (hbound : ∃ C > 0, ∀ s ≥ tBase, ∀ t₁ ≥ s, ∀ f : ℝ → ℝ,
      Measurable f → EssBoundedOn f (Icc s t₁) →
      ∀ z : ℝ → ℝ,
        ODE.IsLocallyACOnIci z s → (∀ u ≥ s, EssBoundedOn (deriv z) (Icc s u)) →
        (∀ t < s, z t = 0) → z s = 1 →
        (∀ᵐ t ∂volume.restrict (Icc s t₁),
          deriv z t - (if s ≤ E.g t then E.a t * deriv z (E.g t) else 0) +
            E.b 0 t * z (E.h 0 t) = f t) →
        essSupNorm z (Icc s t₁) ≤ C * (1 + essSupNorm f (Icc s t₁))) :
    IsUniformlyExpStable E tBase := by
  obtain ⟨C, hC_pos, hC⟩ := hbound
  set A := essSupNorm E.a (Ici tBase); set B := essSupNorm (E.b 0) (Ici tBase)
  let D : ℝ → ℝ := fun lam =>
    (lam + lam * A * Real.exp (lam * E.σ) + B * Real.exp (lam * E.τ 0)) /
      (1 - A * Real.exp (lam * E.σ))
  let eps : ℝ → ℝ := fun lam =>
    lam + A * (Real.exp (lam * E.σ) - 1) * D lam +
      lam * A * Real.exp (lam * E.σ) + B * (Real.exp (lam * E.τ 0) - 1)
  have h1A : 1 - A * Real.exp (0 * E.σ) ≠ 0 := by
    simp only [zero_mul, Real.exp_zero, mul_one]; linarith [hE.norm_a_lt_one]
  have hD_cont : ContinuousAt D 0 := ContinuousAt.div (by fun_prop) (by fun_prop) h1A
  have heps_cont : ContinuousAt eps 0 := by
    have hc1 : Continuous (fun lam : ℝ => A * (Real.exp (lam * E.σ) - 1)) := by fun_prop
    have hc2 : Continuous (fun lam : ℝ => lam * A * Real.exp (lam * E.σ)) := by fun_prop
    have hc3 : Continuous (fun lam : ℝ => B * (Real.exp (lam * E.τ 0) - 1)) := by fun_prop
    exact ((continuous_id.continuousAt.add (hc1.continuousAt.mul hD_cont)).add
      hc2.continuousAt).add hc3.continuousAt
  have hAe_cont : Continuous (fun lam : ℝ => A * Real.exp (lam * E.σ)) := by fun_prop
  have hnhds1 : ∀ᶠ lam in 𝓝 (0 : ℝ), A * Real.exp (lam * E.σ) < 1 := by
    have ht := hAe_cont.continuousAt.tendsto (x := (0 : ℝ))
    simp only [zero_mul, Real.exp_zero, mul_one] at ht
    exact ht.eventually (Iio_mem_nhds hE.norm_a_lt_one)
  have hnhds2 : ∀ᶠ lam in 𝓝 (0 : ℝ), C * eps lam < 1 / 2 := by
    have ht := heps_cont.tendsto.const_mul C
    rw [show eps 0 = 0 by simp [eps], mul_zero] at ht
    exact ht.eventually (Iio_mem_nhds (by norm_num))
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.eventually_nhds_iff.mp hnhds1
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.eventually_nhds_iff.mp hnhds2
  set lam := min (δ₁ / 2) (δ₂ / 2)
  have hlam : 0 < lam := lt_min (half_pos hδ₁) (half_pos hδ₂)
  have hAexp_lt : A * Real.exp (lam * E.σ) < 1 := h1 (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hlam]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ₁))
  have hCeps_lt : C * eps lam < 1 / 2 := h2 (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hlam]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ₂))
  refine isUniformlyExpStable_of_fundamental_exp_bound hE (show 0 < 2 * C by linarith) hlam ?_
  intro s hs t₁ ht₁
  set T := t₁ + 1; have hsT : s < T := by linarith
  obtain ⟨hz_ac, hz_dbdd, hz_lt, hz_s, hf_m, hz_eq⟩ := exp_tilt_props (T := T) hE hs hlam
  let z : ℝ → ℝ := fun τ =>
    if τ < s then 0 else Real.exp (lam * (τ - s)) * fundamentalFunc E tBase τ s
  obtain ⟨hf_bdd, hf_norm⟩ := exp_tilt_f_bound hE hs hsT hlam hAexp_lt hz_ac
    (hz_dbdd T hsT.le) hz_lt hz_eq
  let f₀ := borelFun (expTiltForcing E s lam z) s
  have hf₀_ae := borelFun_ae_eq hf_m
  have hZ_b := hC s hs T hsT.le f₀ (measurable_borelFun _ s)
    (essBoundedOn_of_abs_le_ae hf_bdd
      ((ae_Icc_of_Ici le_rfl hf₀_ae).mono fun τ h => by dsimp only [f₀]; rw [h]))
    z hz_ac hz_dbdd hz_lt hz_s
    (hz_eq.mp ((ae_Icc_of_Ici le_rfl hf₀_ae).mono fun τ h1 h2 => h2.trans h1.symm))
  rw [essSupNorm_congr_ae (ae_Icc_of_Ici le_rfl hf₀_ae)] at hZ_b
  have hZ0 : 0 ≤ essSupNorm z (Icc s T) := essSupNorm_nonneg _ _
  have hZ_le : essSupNorm z (Icc s T) ≤ 2 * C := by nlinarith
  have hzt₁ : |z t₁| ≤ 2 * C := (abs_z_le_of_le hsT hz_ac hz_lt t₁ (by linarith)).trans hZ_le
  rw [show z t₁ = Real.exp (lam * (t₁ - s)) * fundamentalFunc E tBase t₁ s by
    simp [z, not_lt.mpr ht₁], abs_mul, abs_of_pos (Real.exp_pos _)] at hzt₁
  have hexp_inv : Real.exp (-lam * (t₁ - s)) * Real.exp (lam * (t₁ - s)) = 1 := by
    rw [← Real.exp_add, show -lam * (t₁ - s) + lam * (t₁ - s) = 0 by ring, Real.exp_zero]
  have h1 := mul_le_mul_of_nonneg_left hzt₁ (Real.exp_pos (-lam * (t₁ - s))).le
  rw [← mul_assoc, hexp_inv, one_mul, mul_comm] at h1; exact h1

/-! ### Part 3: Non-Oscillation Positive Fundamental Function and Integral Bound -/

private def pureDelayEq (b h : ℝ → ℝ) (τ : ℝ) : NeutralEq 1 where
  a := 0; b := fun _ => b; g := id; h := fun _ => h; σ := 1; τ := fun _ => τ

private lemma admissible_pureDelay_of_bdd {s τ_t : ℝ} {b h : ℝ → ℝ}
    (hb_m : NullMeasurable b (volume.restrict (Ici s)))
    (hh_m : NullMeasurable h (volume.restrict (Ici s))) (hb_bdd : EssBoundedOn b (Ici s))
    (hτ : 0 < τ_t) (hh_bounds : ∀ r ≥ s, 0 ≤ r - h r ∧ r - h r ≤ τ_t) :
    (pureDelayEq b h τ_t).Admissible s where
  meas_a := measurable_const; meas_b := fun _ => hb_m; meas_g := measurable_id.nullMeasurable
  meas_h := fun _ => hh_m
  bdd_a := essBoundedOn_of_ae_le (C := 0)
    (Filter.Eventually.of_forall fun _ => by simp [pureDelayEq])
  norm_a_lt_one := by simp [pureDelayEq]
  bdd_b := fun _ => hb_bdd
  qmp_g := ⟨measurable_id.aemeasurable, by
    change Measure.map id (volume.restrict (Ici s)) ≪ volume
    rw [Measure.map_id]; exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self⟩
  σ_pos := zero_lt_one; τ_pos := fun _ => hτ
  g_bounds := fun _ _ => by simp [pureDelayEq]
  h_bounds := fun _ => hh_bounds

private lemma initialData_fundInit {s₀ : ℝ} {f : ℝ → ℝ}
    (hf_m : NullMeasurable f (volume.restrict (Ici s₀)))
    (hf_loc : ∀ u ≥ s₀, EssBoundedOn f (Icc s₀ u)) :
    InitialData s₀ f (fundInit s₀) 0 where
  meas_f := hf_m; locBdd_f := hf_loc; meas_φ := measurable_fundInit s₀
  bdd_φ := ⟨1, fun r _ => by
    by_cases h : r = s₀
    · rw [h, fundInit_self]; norm_num
    · rw [fundInit_of_ne h]; norm_num⟩
  meas_ψ := measurable_const; bdd_ψ := ⟨0, fun _ _ => by simp⟩

private lemma cauchy_pureDelay {b h f x : ℝ → ℝ} {X : ℝ → ℝ → ℝ} {τ_t s₀ t : ℝ}
    (hE : (pureDelayEq b h τ_t).Admissible s₀) (hD : InitialData s₀ f (fundInit s₀) 0)
    (hx : IsSolution (pureDelayEq b h τ_t) s₀ f (fundInit s₀) 0 x)
    (hX : IsFundamentalFunction (pureDelayEq b h τ_t) s₀ X) (ht : s₀ ≤ t) :
    x t = X t s₀ + ∫ ξ in s₀..t, X t ξ * f ξ := by
  have hc := cauchy_representation hE hD hx hX ht
  dsimp only [pureDelayEq] at hc
  simp only [Fin.sum_univ_one, Pi.zero_apply, ite_self, neumannSeries_zero_a, mul_zero,
    intervalIntegral.integral_zero, add_zero, fundInit_self, mul_one] at hc
  rw [hc, sub_eq_self, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun ξ _ => ?_,
    intervalIntegral.integral_zero]
  by_cases hlt : h ξ < s₀
  · simp [hlt, fundInit_of_ne hlt.ne]
  · simp [hlt]

private lemma intervalIntegrable_of_nonneg_le {u : ℝ → ℝ} {C : ℝ} (hm : Measurable u)
    (h0 : ∀ r, 0 ≤ u r) (hC : ∀ r, u r ≤ C) (a b : ℝ) : IntervalIntegrable u volume a b := by
  have hloc : ∀ c d : ℝ, c ≤ d → IntervalIntegrable u volume c d := fun c d hcd =>
    intervalIntegrable_of_essBoundedOn hcd hm.aestronglyMeasurable
      (essBoundedOn_of_ae_le (C := C) (Filter.Eventually.of_forall fun r => by
        rw [abs_of_nonneg (h0 r)]; exact hC r))
  rcases le_total a b with hab | hba
  · exact hloc a b hab
  · exact (hloc b a hba).symm

private lemma pure_delay_fund_pos_le_one {s B τ_t : ℝ} {b_c h_c : ℝ → ℝ}
    (hb_m : Measurable b_c) (hh_m : Measurable h_c)
    (hB : 0 ≤ B) (hτ : 0 < τ_t) (hBτ : B * τ_t ≤ (Real.exp 1)⁻¹)
    (hb_bounds : ∀ r ≥ s, 0 ≤ b_c r ∧ b_c r ≤ B)
    (hh_bounds : ∀ r ≥ s, 0 ≤ r - h_c r ∧ r - h_c r ≤ τ_t) :
    ∀ t ≥ s,
      0 < fundamentalFunc (pureDelayEq b_c h_c τ_t) s t s ∧
      fundamentalFunc (pureDelayEq b_c h_c τ_t) s t s ≤ 1 := by
  let E_c := pureDelayEq b_c h_c τ_t
  have hEc : E_c.Admissible s := admissible_pureDelay_of_bdd hb_m.nullMeasurable hh_m.nullMeasurable
    (essBoundedOn_of_ae_le (C := B) ((ae_restrict_mem measurableSet_Ici).mono fun r hr => by
      rw [abs_of_nonneg (hb_bounds r hr).1]; exact (hb_bounds r hr).2)) hτ hh_bounds
  let u : ℕ → ℝ → ℝ := Nat.rec (fun _ => 0) fun _ prev ξ =>
    if s ≤ h_c ξ ∧ s ≤ ξ then b_c ξ * Real.exp (∫ r in h_c ξ..ξ, prev r) else 0
  have hu_props : ∀ n : ℕ, Measurable (u n) ∧ (∀ ξ, 0 ≤ u n ξ) ∧
      (∀ ξ, u n ξ ≤ Real.exp 1 * B) := by
    intro n; induction n with
    | zero => exact ⟨measurable_const, fun _ => le_rfl, fun _ => by positivity⟩
    | succ n ih =>
      obtain ⟨hm_n, h0_n, hB_n⟩ := ih
      have hint_n := intervalIntegrable_of_nonneg_le hm_n h0_n hB_n
      have hF_cont := intervalIntegral.continuous_primitive (fun a b => hint_n a b) s
      have hint_eq : ∀ ξ, ∫ r in h_c ξ..ξ, u n r =
          (∫ r in s..ξ, u n r) - (∫ r in s..h_c ξ, u n r) := fun ξ => by
        linarith [intervalIntegral.integral_add_adjacent_intervals
          (hint_n s (h_c ξ)) (hint_n (h_c ξ) ξ)]
      refine ⟨?_, ?_, ?_⟩
      · have hset : MeasurableSet {ξ : ℝ | s ≤ h_c ξ ∧ s ≤ ξ} :=
          (measurableSet_le measurable_const hh_m).inter
            (measurableSet_le measurable_const measurable_id)
        have hbody : Measurable (fun ξ => b_c ξ * Real.exp (∫ r in h_c ξ..ξ, u n r)) := by
          simp_rw [hint_eq]
          exact hb_m.mul (Real.continuous_exp.measurable.comp
            (hF_cont.measurable.sub (hF_cont.measurable.comp hh_m)))
        exact Measurable.ite hset hbody measurable_const
      · intro ξ; dsimp only [u]; split_ifs with hc
        · exact mul_nonneg (hb_bounds ξ hc.2).1 (Real.exp_pos _).le
        · exact le_rfl
      · intro ξ; dsimp only [u]; split_ifs with hc
        · have hh := hh_bounds ξ hc.2
          have hle_int : ∫ r in h_c ξ..ξ, u n r ≤ 1 := by
            have h1 := intervalIntegral.integral_mono_on (by linarith [hh.1])
              (hint_n (h_c ξ) ξ) (intervalIntegrable_const (c := Real.exp 1 * B))
              (fun r _ => hB_n r)
            rw [intervalIntegral.integral_const, smul_eq_mul] at h1
            have h2 := mul_le_mul_of_nonneg_right hh.2 (show 0 ≤ Real.exp 1 * B by positivity)
            have h3 : Real.exp 1 * (B * τ_t) ≤ 1 :=
              (mul_le_mul_of_nonneg_left hBτ (Real.exp_pos 1).le).trans_eq
                (mul_inv_cancel₀ (Real.exp_pos 1).ne')
            linarith
          calc b_c ξ * Real.exp (∫ r in h_c ξ..ξ, u n r)
              ≤ B * Real.exp 1 := mul_le_mul (hb_bounds ξ hc.2).2
                (Real.exp_le_exp.mpr hle_int) (Real.exp_pos _).le hB
            _ = Real.exp 1 * B := mul_comm _ _
        · positivity
  have hu_mono : ∀ n : ℕ, ∀ ξ, u n ξ ≤ u (n + 1) ξ := by
    intro n; induction n with
    | zero => intro ξ; exact (hu_props 1).2.1 ξ
    | succ n ih =>
      intro ξ; dsimp only [u]; split_ifs with hc
      · have hh := hh_bounds ξ hc.2
        have hint : ∀ k, IntervalIntegrable (u k) volume (h_c ξ) ξ := fun k =>
          intervalIntegrable_of_nonneg_le (hu_props k).1 (hu_props k).2.1 (hu_props k).2.2 _ _
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (intervalIntegral.integral_mono_on (by linarith [hh.1]) (hint n) (hint (n + 1))
            fun r _ => ih r)) (hb_bounds ξ hc.2).1
      · exact le_rfl
  let u_lim : ℝ → ℝ := fun ξ => ⨆ n : ℕ, u n ξ
  have hu_tend : ∀ ξ, Tendsto (fun n => u n ξ) atTop (𝓝 (u_lim ξ)) := fun ξ =>
    tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => hu_mono n ξ)
      ⟨Real.exp 1 * B, by rintro _ ⟨n, rfl⟩; exact (hu_props n).2.2 ξ⟩
  have hu_lim_m : Measurable u_lim :=
    measurable_of_tendsto_metrizable (fun n => (hu_props n).1) (tendsto_pi_nhds.mpr hu_tend)
  have hu_lim_nn : ∀ ξ, 0 ≤ u_lim ξ := fun ξ =>
    ge_of_tendsto (hu_tend ξ) (Filter.Eventually.of_forall fun n => (hu_props n).2.1 ξ)
  have hu_lim_bdd : ∀ ξ, u_lim ξ ≤ Real.exp 1 * B := fun ξ =>
    le_of_tendsto (hu_tend ξ) (Filter.Eventually.of_forall fun n => (hu_props n).2.2 ξ)
  have hu_lim_int := intervalIntegrable_of_nonneg_le hu_lim_m hu_lim_nn hu_lim_bdd
  have hu_lim_eq : ∀ ξ ≥ s,
      u_lim ξ = if s ≤ h_c ξ then b_c ξ * Real.exp (∫ r in h_c ξ..ξ, u_lim r) else 0 := by
    intro ξ hξ; have ht_lhs := (hu_tend ξ).comp (tendsto_add_atTop_nat 1)
    by_cases hh : s ≤ h_c ξ
    · simp only [hh, ↓reduceIte]
      have hle : h_c ξ ≤ ξ := by linarith [(hh_bounds ξ hξ).1]
      have ht_int : Tendsto (fun n => ∫ r in h_c ξ..ξ, u n r) atTop
          (𝓝 (∫ r in h_c ξ..ξ, u_lim r)) := by
        simp_rw [intervalIntegral.integral_of_le hle]
        exact MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => Real.exp 1 * B)
          (fun n => (hu_props n).1.aestronglyMeasurable)
          (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          (fun n => Filter.Eventually.of_forall fun r => by
            rw [Real.norm_eq_abs, abs_of_nonneg ((hu_props n).2.1 r)]; exact (hu_props n).2.2 r)
          (Filter.Eventually.of_forall fun r => hu_tend r)
      have ht_rhs : Tendsto (fun n => u (n + 1) ξ) atTop
          (𝓝 (b_c ξ * Real.exp (∫ r in h_c ξ..ξ, u_lim r))) := by
        simp_rw [show ∀ n, u (n + 1) ξ = b_c ξ * Real.exp (∫ r in h_c ξ..ξ, u n r) from
          fun n => by dsimp only [u]; simp [hh, hξ]]
        exact (Real.continuous_exp.continuousAt.tendsto.comp ht_int).const_mul (b_c ξ)
      exact tendsto_nhds_unique ht_lhs ht_rhs
    · simp only [hh, ↓reduceIte]
      have h0 : ∀ n, u (n + 1) ξ = 0 := fun n => by
        dsimp only [u]; exact ite_eq_right_iff.mpr fun h => absurd h.1 hh
      have ht0 : Tendsto (fun n => u (n + 1) ξ) atTop (𝓝 0) := by
        simp_rw [h0]; exact tendsto_const_nhds
      exact tendsto_nhds_unique ht_lhs ht0
  have hU_nonneg : ∀ t ≥ s, 0 ≤ ∫ r in s..t, u_lim r := fun t ht =>
    intervalIntegral.integral_nonneg ht fun r _ => hu_lim_nn r
  let y : ℝ → ℝ := fun t => if t < s then 0 else Real.exp (- ∫ r in s..t, u_lim r)
  have hy_ac : ODE.IsLocallyACOnIci y s := by
    rw [ODE.isLocallyACOnIci_iff]; intro a b ha hab
    have hlip : LipschitzOnWith 1 Real.exp (Iic 0) :=
      Convex.lipschitzOnWith_of_nnNorm_deriv_le (fun _ _ => Real.differentiableAt_exp)
        (fun x hx => by
          rw [Real.deriv_exp]; change ‖Real.exp x‖₊ ≤ 1
          rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, abs_of_pos (Real.exp_pos x),
            NNReal.coe_one]
          exact Real.exp_le_one_iff.mpr hx) (convex_Iic 0)
    have hU_ac : AbsolutelyContinuousOnInterval (fun t => - ∫ r in s..t, u_lim r) a b :=
      (((hu_lim_int s b).absolutelyContinuousOnInterval_intervalIntegral
        (by rw [uIcc_of_le (ha.trans hab)]; exact ⟨le_rfl, ha.trans hab⟩)).mono
        (by rw [uIcc_of_le hab, uIcc_of_le (ha.trans hab)]; exact Icc_subset_Icc ha le_rfl)).neg
    have hmap : MapsTo (fun t => - ∫ r in s..t, u_lim r) (uIcc a b) (Iic 0) := fun t ht => by
      rw [uIcc_of_le hab] at ht; exact neg_nonpos.mpr (hU_nonneg t (ha.trans ht.1))
    refine (hlip.comp_absolutelyContinuousOnInterval hmap hU_ac).congr fun t ht => ?_
    rw [uIcc_of_le hab] at ht; simp [y, not_lt.mpr (ha.trans ht.1)]
  have hy_deriv_ae : ∀ᵐ t ∂volume.restrict (Ici s), deriv y t = - u_lim t * y t := by
    refine ae_Ici_of_ae_Icc_nat fun N => ?_
    have hIoo : ∀ᵐ t ∂volume.restrict (Icc s (s + N)), t ∈ Ioo s (s + (N + 1 : ℕ)) := by
      have hae : ∀ᵐ t ∂volume.restrict (Icc s (s + N)), t ∈ Ioc s (s + N) := by
        rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]; exact ae_restrict_mem measurableSet_Ioc
      exact hae.mono fun t ht => ⟨ht.1, by push_cast; linarith [ht.2]⟩
    filter_upwards [hIoo, ae_restrict_of_ae (hu_lim_int s (s + (N + 1 : ℕ))).ae_hasDerivAt_integral
      (s := Icc s (s + N))] with t ht hdt
    have ht_u : t ∈ uIcc s (s + (N + 1 : ℕ)) := by
      rw [uIcc_of_le (show s ≤ s + (N + 1 : ℕ) by linarith [Nat.cast_nonneg (α := ℝ) (N + 1)])]
      exact ⟨ht.1.le, ht.2.le⟩
    have hd_exp : HasDerivAt (fun τ => Real.exp (- ∫ r in s..τ, u_lim r))
        (Real.exp (- ∫ r in s..t, u_lim r) * (- u_lim t)) t := (hdt ht_u s left_mem_uIcc).neg.exp
    have hev : y =ᶠ[𝓝 t] fun τ => Real.exp (- ∫ r in s..τ, u_lim r) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht.1) fun τ hτ => by simp [y, not_lt.mpr hτ.le]
    rw [hev.deriv_eq, hd_exp.deriv, show y t = Real.exp (- ∫ r in s..t, u_lim r) by
      simp [y, not_lt.mpr ht.1.le]]; ring
  have hy_sol : IsSolution E_c s 0 (fundInit s) 0 y := by
    rw [isSolution_iff]; refine ⟨hy_ac, ?_, ?_, ?_⟩
    · intro t₁ _; refine essBoundedOn_of_ae_le (C := Real.exp 1 * B) ?_
      filter_upwards [ae_Icc_of_Ici le_rfl hy_deriv_ae, ae_restrict_mem measurableSet_Icc] with
        t hdt htm
      rw [hdt, abs_mul, abs_neg, abs_of_nonneg (hu_lim_nn t)]
      have hyt_le : |y t| ≤ 1 := by
        simp only [y, not_lt.mpr htm.1, ↓reduceIte, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hU_nonneg t htm.1))
      exact (mul_le_mul (hu_lim_bdd t) hyt_le (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    · intro t ht; rcases lt_or_eq_of_le ht with hlt | rfl
      · rw [fundInit_of_ne hlt.ne]; simp [y, hlt]
      · simp [y]
    · filter_upwards [hy_deriv_ae, ae_restrict_mem measurableSet_Ici] with t hdt ht
      simp only [E_c, pureDelayEq, Fin.sum_univ_one, Pi.zero_apply, zero_mul, sub_zero]
      rw [hdt, hu_lim_eq t ht]
      by_cases hh : s ≤ h_c t
      · simp only [hh, ↓reduceIte]
        have hyt : y t = Real.exp (- ∫ r in s..t, u_lim r) := by simp [y, not_lt.mpr ht]
        have hyh : y (h_c t) = Real.exp (- ∫ r in s..h_c t, u_lim r) := by simp [y, not_lt.mpr hh]
        have hexp_eq : Real.exp (∫ r in h_c t..t, u_lim r) * y t = y (h_c t) := by
          rw [hyt, hyh, ← Real.exp_add]; congr 1
          linarith [intervalIntegral.integral_add_adjacent_intervals
            (hu_lim_int s (h_c t)) (hu_lim_int (h_c t) t)]
        calc -(b_c t * Real.exp (∫ r in h_c t..t, u_lim r)) * y t + b_c t * y (h_c t)
            = - b_c t * (Real.exp (∫ r in h_c t..t, u_lim r) * y t) + b_c t * y (h_c t) := by ring
          _ = 0 := by rw [hexp_eq]; ring
      · simp only [hh, ↓reduceIte, neg_zero, zero_mul, zero_add]; simp [y, lt_of_not_ge hh]
  have hfund := (isFundamentalFunction_iff _ _ _).mp
    (isFundamentalFunction_fundamentalFunc hEc) s le_rfl
  intro t ht
  rw [isSolution_unique hEc hfund hy_sol t]; simp only [y, not_lt.mpr ht, ↓reduceIte]
  exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hU_nonneg t ht))⟩

private lemma pure_delay_pos_and_integral {tBase b₀_t τ_t : ℝ} {b_tilde h_tilde : ℝ → ℝ}
    (hb_m : Measurable b_tilde) (hh_m : Measurable h_tilde)
    (hb₀ : 0 < b₀_t) (hb_ge : ∀ r ≥ tBase, b₀_t ≤ b_tilde r)
    (hb_bdd : EssBoundedOn b_tilde (Ici tBase))
    (hτ : 0 < τ_t) (hh_bounds : ∀ r ≥ tBase, 0 ≤ r - h_tilde r ∧ r - h_tilde r ≤ τ_t)
    (hnonosc : essSupNorm b_tilde (Ici tBase) * τ_t ≤ (Real.exp 1)⁻¹) :
    let Y := fundamentalFunc (pureDelayEq b_tilde h_tilde τ_t) tBase
    (∀ r ≥ tBase, ∀ t ≥ r, 0 < Y t r ∧ Y t r ≤ 1) ∧
    (∀ s ≥ tBase, ∀ t ≥ s, ∫ ξ in s..t, Y t ξ * b_tilde ξ ≤ 1) := by
  dsimp only; set B := essSupNorm b_tilde (Ici tBase); have hB0 : 0 ≤ B := essSupNorm_nonneg _ _
  let b_cap : ℝ → ℝ := fun r => if tBase ≤ r then min (b_tilde r) B else 0
  have hb_cap_m : Measurable b_cap :=
    Measurable.ite (measurableSet_le measurable_const measurable_id)
      (hb_m.min measurable_const) measurable_const
  have hb_cap_b : ∀ r ≥ tBase, 0 ≤ b_cap r ∧ b_cap r ≤ B := fun r hr => by
    dsimp only [b_cap]; rw [ite_eq_left_iff.mpr fun h => absurd hr h]
    exact ⟨le_min (hb₀.le.trans (hb_ge r hr)) hB0, min_le_right _ _⟩
  have hb_cap_ae : b_cap =ᵐ[volume.restrict (Ici tBase)] b_tilde := by
    filter_upwards [ae_abs_le_essSupNorm hb_bdd, ae_restrict_mem measurableSet_Ici] with r hbr hr
    dsimp only [b_cap]; rw [ite_eq_left_iff.mpr fun h => absurd (show tBase ≤ r from hr) h]
    exact min_eq_left ((le_abs_self _).trans hbr)
  let E_pure := pureDelayEq b_tilde h_tilde τ_t
  have hEp : E_pure.Admissible tBase :=
    admissible_pureDelay_of_bdd hb_m.nullMeasurable hh_m.nullMeasurable hb_bdd hτ hh_bounds
  have hY_fund := isFundamentalFunction_fundamentalFunc hEp
  refine ⟨fun r hr t ht => ?_, fun s hs t ht => ?_⟩
  · let E_cap := pureDelayEq b_cap h_tilde τ_t
    have hEcap : E_cap.Admissible r :=
      admissible_pureDelay_of_bdd hb_cap_m.nullMeasurable hh_m.nullMeasurable
        (essBoundedOn_of_ae_le (C := B) ((ae_restrict_mem measurableSet_Ici).mono fun u hu => by
          rw [abs_of_nonneg (hb_cap_b u (hr.trans hu)).1]; exact (hb_cap_b u (hr.trans hu)).2))
        hτ (fun u hu => hh_bounds u (hr.trans hu))
    have hsol_cap := (isFundamentalFunction_iff _ _ _).mp
      (isFundamentalFunction_fundamentalFunc hEcap) r le_rfl
    have hsol_pure : IsSolution E_pure r 0 (fundInit r) 0
        (fun τ => fundamentalFunc E_cap r τ r) := by
      rw [isSolution_iff] at hsol_cap ⊢
      refine ⟨hsol_cap.1, hsol_cap.2.1, hsol_cap.2.2.1, ?_⟩
      filter_upwards [hsol_cap.2.2.2,
        ae_mono (Measure.restrict_mono (Ici_subset_Ici.mpr hr) le_rfl) hb_cap_ae] with τ hτ hbe
      simpa only [E_pure, E_cap, pureDelayEq, Fin.sum_univ_one, Pi.zero_apply, hbe] using hτ
    rw [isSolution_unique (hEp.mono hr) ((isFundamentalFunction_iff _ _ _).mp hY_fund r hr)
      hsol_pure t]
    exact pure_delay_fund_pos_le_one hb_cap_m hh_m hB0 hτ hnonosc
      (fun u hu => hb_cap_b u (hr.trans hu)) (fun u hu => hh_bounds u (hr.trans hu)) t ht
  · set s₀ := s - τ_t
    let b_ext : ℝ → ℝ := fun r => if s ≤ r then b_cap r else 0
    let h_ext : ℝ → ℝ := fun r => if s ≤ r then h_tilde r else r
    have hb_ext_m : Measurable b_ext :=
      Measurable.ite (measurableSet_le measurable_const measurable_id) hb_cap_m measurable_const
    have hh_ext_m : Measurable h_ext :=
      Measurable.ite (measurableSet_le measurable_const measurable_id) hh_m measurable_id
    have hb_ext_b : ∀ r ≥ s₀, 0 ≤ b_ext r ∧ b_ext r ≤ B := fun r _ => by
      dsimp only [b_ext]; split_ifs with hr
      · exact hb_cap_b r (hs.trans hr)
      · exact ⟨le_rfl, hB0⟩
    have hh_ext_b : ∀ r ≥ s₀, 0 ≤ r - h_ext r ∧ r - h_ext r ≤ τ_t := fun r _ => by
      dsimp only [h_ext]; split_ifs with hr
      · exact hh_bounds r (hs.trans hr)
      · exact ⟨by linarith, by linarith [hτ]⟩
    let E_ext := pureDelayEq b_ext h_ext τ_t
    have hEext : E_ext.Admissible s₀ :=
      admissible_pureDelay_of_bdd hb_ext_m.nullMeasurable hh_ext_m.nullMeasurable
        (essBoundedOn_of_ae_le (C := B) ((ae_restrict_mem measurableSet_Ici).mono fun r hr => by
          rw [abs_of_nonneg (hb_ext_b r hr).1]; exact (hb_ext_b r hr).2)) hτ hh_ext_b
    have hYext_pos : 0 < fundamentalFunc E_ext s₀ t s₀ :=
      (pure_delay_fund_pos_le_one hb_ext_m hh_ext_m hB0 hτ hnonosc hb_ext_b hh_ext_b t
        (by linarith)).1
    have hYext_eq : ∀ ξ ≥ s, fundamentalFunc E_ext s₀ t ξ = fundamentalFunc E_pure tBase t ξ := by
      intro ξ hξ
      have hsol1 := (isFundamentalFunction_iff _ _ _).mp
        (isFundamentalFunction_fundamentalFunc hEext) ξ (by linarith)
      have hsol2 : IsSolution E_pure ξ 0 (fundInit ξ) 0
          (fun τ => fundamentalFunc E_ext s₀ τ ξ) := by
        rw [isSolution_iff] at hsol1 ⊢
        refine ⟨hsol1.1, hsol1.2.1, hsol1.2.2.1, ?_⟩
        filter_upwards [hsol1.2.2.2,
          ae_mono (Measure.restrict_mono (Ici_subset_Ici.mpr (hs.trans hξ)) le_rfl) hb_cap_ae,
          ae_restrict_mem measurableSet_Ici] with τ hτ hbe hτξ
        have hτs : s ≤ τ := hξ.trans hτξ
        simpa only [E_pure, E_ext, pureDelayEq, Fin.sum_univ_one, Pi.zero_apply, b_ext, h_ext,
          hτs, ↓reduceIte, hbe] using hτ
      exact isSolution_unique (hEp.mono (hs.trans hξ)) hsol2
        ((isFundamentalFunction_iff _ _ _).mp hY_fund ξ (hs.trans hξ)) t
    let v : ℝ → ℝ := fun r => if s₀ ≤ r then 1 else 0
    have hv_ac : ODE.IsLocallyACOnIci v s₀ := by
      rw [ODE.isLocallyACOnIci_iff]; intro a b ha hab
      refine ((ODE.isLocallyACOnIci_const 1 s₀).absolutelyContinuousOnInterval ha
        (ha.trans hab)).congr fun r hr => ?_
      rw [uIcc_of_le hab] at hr; simp [v, ha.trans hr.1]
    have hv_deriv_ae : ∀ᵐ r ∂volume.restrict (Ici s₀), deriv v r = 0 := by
      have hIoi : ∀ᵐ r ∂volume.restrict (Ici s₀), r ∈ Ioi s₀ := by
        rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]; exact ae_restrict_mem measurableSet_Ioi
      filter_upwards [hIoi] with r hr
      have hev : v =ᶠ[𝓝 r] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hr) fun u hu => by simp [v, hu.le]
      rw [hev.deriv_eq, deriv_const]
    have hv_sol : IsSolution E_ext s₀ b_ext (fundInit s₀) 0 v := by
      rw [isSolution_iff]
      refine ⟨hv_ac, fun u _ => essBoundedOn_of_ae_le (C := 0)
        ((ae_Icc_of_Ici le_rfl hv_deriv_ae).mono fun r hr => by simp [hr]), ?_, ?_⟩
      · intro r hr; rcases lt_or_eq_of_le hr with hlt | rfl
        · rw [fundInit_of_ne hlt.ne]; simp [v, not_le.mpr hlt]
        · simp [v]
      · filter_upwards [hv_deriv_ae] with r hdr
        simp only [E_ext, pureDelayEq, Fin.sum_univ_one, Pi.zero_apply, zero_mul, sub_zero, hdr,
          zero_add]
        dsimp only [b_ext, h_ext]; split_ifs with hrs
        · simp [v, show s₀ ≤ h_tilde r by linarith [(hh_bounds r (hs.trans hrs)).2]]
        · simp
    have hD_v := initialData_fundInit (f := b_ext) hb_ext_m.nullMeasurable fun u _ =>
      essBoundedOn_of_ae_le (C := B) ((ae_restrict_mem measurableSet_Icc).mono fun r hr => by
        rw [abs_of_nonneg (hb_ext_b r hr.1).1]; exact (hb_ext_b r hr.1).2)
    have hcauchy := cauchy_pureDelay hEext hD_v hv_sol
      (isFundamentalFunction_fundamentalFunc hEext) (t := t) (by linarith)
    rw [show v t = 1 by simp [v, show s₀ ≤ t by linarith]] at hcauchy
    obtain ⟨CX, hCX0, hCX⟩ := bdd_fundamentalFunction_on_Icc hEext
      (isFundamentalFunction_fundamentalFunc hEext) (t₁ := t) (by linarith)
    have hint_all : IntervalIntegrable (fun ξ => fundamentalFunc E_ext s₀ t ξ * b_ext ξ)
        volume s₀ t := by
      refine intervalIntegrable_of_essBoundedOn (by linarith)
        ((aestronglyMeasurable_fundamentalFunc_snd hEext
          (isFundamentalFunction_fundamentalFunc hEext) (t := t) (t₁ := t)
          ⟨by linarith, le_rfl⟩).mul hb_ext_m.aestronglyMeasurable)
        (essBoundedOn_of_ae_le (C := CX * B) ?_)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
      rw [abs_mul, abs_of_nonneg (hb_ext_b ξ hξ.1).1]
      exact mul_le_mul (hCX t ⟨by linarith, le_rfl⟩ ξ hξ) (hb_ext_b ξ hξ.1).2
        (hb_ext_b ξ hξ.1).1 hCX0
    have hint1 : IntervalIntegrable (fun ξ => fundamentalFunc E_ext s₀ t ξ * b_ext ξ)
        volume s₀ s := hint_all.mono_set (uIcc_subset_uIcc left_mem_uIcc
      (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, ht⟩))
    have hint2 : IntervalIntegrable (fun ξ => fundamentalFunc E_ext s₀ t ξ * b_ext ξ)
        volume s t := hint_all.mono_set (uIcc_subset_uIcc
      (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, ht⟩) right_mem_uIcc)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2] at hcauchy
    have hzero1 : ∫ ξ in s₀..s, fundamentalFunc E_ext s₀ t ξ * b_ext ξ = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      have hIoo : ∀ᵐ ξ ∂volume.restrict (Ioc s₀ s), ξ ∈ Ioo s₀ s := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact ae_restrict_mem measurableSet_Ioo
      rw [integral_congr_ae (g := fun _ => (0 : ℝ))
        (hIoo.mono fun ξ hξ => by simp [b_ext, not_le.mpr hξ.2]), integral_zero]
    have heq2 : ∫ ξ in s..t, fundamentalFunc E_ext s₀ t ξ * b_ext ξ =
        ∫ ξ in s..t, fundamentalFunc E_pure tBase t ξ * b_tilde ξ := by
      rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
      have hae_b : b_cap =ᵐ[volume.restrict (Ioc s t)] b_tilde :=
        ae_mono (Measure.restrict_mono
          (Ioc_subset_Icc_self.trans (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs))) le_rfl)
          hb_cap_ae
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_b] with ξ hξ hbe
      rw [hYext_eq ξ hξ.1.le]; simp only [b_ext, hξ.1.le, ↓reduceIte, hbe]
    rw [hzero1, zero_add, heq2] at hcauchy; linarith

private lemma pure_delay_nonosc_bound {tBase b₀_t τ_t s t₁ : ℝ} {b_tilde h_tilde G z : ℝ → ℝ}
    (hb_m : NullMeasurable b_tilde (volume.restrict (Ici tBase)))
    (hh_m : NullMeasurable h_tilde (volume.restrict (Ici tBase)))
    (hb₀ : 0 < b₀_t) (hb_ge : ∀ t ≥ tBase, b₀_t ≤ b_tilde t)
    (hb_bdd : EssBoundedOn b_tilde (Ici tBase))
    (hτ : 0 < τ_t) (hh_bounds : ∀ t ≥ tBase, 0 ≤ t - h_tilde t ∧ t - h_tilde t ≤ τ_t)
    (hnonosc : essSupNorm b_tilde (Ici tBase) * τ_t ≤ (Real.exp 1)⁻¹)
    (hs : tBase ≤ s) (ht₁ : s ≤ t₁)
    (hG_m : NullMeasurable G (volume.restrict (Ici s))) (hG_bdd : EssBoundedOn G (Icc s t₁))
    (hz_ac : ODE.IsLocallyACOnIci z s) (hz_dbdd : ∀ u ≥ s, EssBoundedOn (deriv z) (Icc s u))
    (hz_lt : ∀ t < s, z t = 0) (hz_s : z s = 1)
    (hz_eq : ∀ᵐ t ∂volume.restrict (Icc s t₁), deriv z t + b_tilde t * z (h_tilde t) = G t) :
    essSupNorm z (Icc s t₁) ≤ 1 + essSupNorm (fun r => G r / b_tilde r) (Icc s t₁) := by
  let b_rep : ℝ → ℝ := fun r => max b₀_t (borelFun b_tilde tBase r)
  let h_rep : ℝ → ℝ := fun r => max (r - τ_t) (min r (borelFun h_tilde tBase r))
  have hb_rep_m : Measurable b_rep := measurable_const.max (measurable_borelFun b_tilde tBase)
  have hh_rep_m : Measurable h_rep :=
    (measurable_id.sub measurable_const).max (measurable_id.min (measurable_borelFun h_tilde tBase))
  have hb_rep_ge : ∀ r ≥ tBase, b₀_t ≤ b_rep r := fun _ _ => le_max_left _ _
  have hh_rep_bounds : ∀ r ≥ tBase, 0 ≤ r - h_rep r ∧ r - h_rep r ≤ τ_t := fun r _ =>
    ⟨sub_nonneg.mpr (max_le (by linarith [hτ]) (min_le_left _ _)),
      by linarith [le_max_left (r - τ_t) (min r (borelFun h_tilde tBase r))]⟩
  have hb_rep_ae : b_rep =ᵐ[volume.restrict (Ici tBase)] b_tilde := by
    filter_upwards [borelFun_ae_eq hb_m, ae_restrict_mem measurableSet_Ici] with r hr hm
    dsimp only [b_rep]; rw [hr, max_eq_right (hb_ge r hm)]
  have hh_rep_ae : h_rep =ᵐ[volume.restrict (Ici tBase)] h_tilde := by
    filter_upwards [borelFun_ae_eq hh_m, ae_restrict_mem measurableSet_Ici] with r hr hm
    dsimp only [h_rep]; rw [hr, min_eq_right (by linarith [(hh_bounds r hm).1]),
      max_eq_right (by linarith [(hh_bounds r hm).2])]
  have hb_rep_bdd : EssBoundedOn b_rep (Ici tBase) :=
    essBoundedOn_of_abs_le_ae hb_bdd (hb_rep_ae.mono fun _ h => by rw [h])
  have hnonosc_rep : essSupNorm b_rep (Ici tBase) * τ_t ≤ (Real.exp 1)⁻¹ := by
    rwa [essSupNorm_congr_ae hb_rep_ae]
  let E_pure := pureDelayEq b_rep h_rep τ_t
  have hEp : E_pure.Admissible tBase := admissible_pureDelay_of_bdd
    hb_rep_m.nullMeasurable hh_rep_m.nullMeasurable hb_rep_bdd hτ hh_rep_bounds
  obtain ⟨hY_pos_le, hY_int_le⟩ := pure_delay_pos_and_integral
    hb_rep_m hh_rep_m hb₀ hb_rep_ge hb_rep_bdd hτ hh_rep_bounds hnonosc_rep
  set Y := fundamentalFunc E_pure tBase
  have hz_meas := measurable_of_zero_Iio_continuousOn_Ici hz_ac.continuousOn hz_lt
  let G_all : ℝ → ℝ := fun r => if r ≤ t₁ then G r else deriv z r + b_rep r * z (h_rep r)
  have hGall_m : NullMeasurable G_all (volume.restrict (Ici s)) := by
    rw [show G_all = fun r => if -t₁ ≤ -r then G r else deriv z r + b_rep r * z (h_rep r) from
      funext fun r => by simp [G_all, neg_le_neg_iff]]
    exact nullMeasurable_ite_le_const_right measurable_id.neg.nullMeasurable hG_m
      ((measurable_deriv z).add (hb_rep_m.mul (hz_meas.comp hh_rep_m))).nullMeasurable
  have hD_z := initialData_fundInit (f := G_all) hGall_m fun u hu => by
    obtain ⟨Cz, hCz⟩ := (isCompact_Icc (a := s) (b := u)).exists_bound_of_continuousOn
      (hz_ac.continuousOn.mono Icc_subset_Ici_self)
    refine essBoundedOn_of_ae_le (C := max (essSupNorm G (Icc s t₁))
      (essSupNorm (deriv z) (Icc s u) + essSupNorm b_rep (Ici tBase) * max Cz 0)) ?_
    have hG_ae : ∀ᵐ r ∂volume.restrict (Icc s u), r ≤ t₁ → |G r| ≤ essSupNorm G (Icc s t₁) := by
      filter_upwards [ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Icc).mp
        (ae_abs_le_essSupNorm hG_bdd)), ae_restrict_mem measurableSet_Icc] with r hr hm hrt
      exact hr ⟨hm.1, hrt⟩
    filter_upwards [hG_ae, ae_abs_le_essSupNorm (hz_dbdd u hu), ae_abs_le_of_Ici hs hb_rep_bdd,
      ae_restrict_mem measurableSet_Icc] with r hGr hdzr hbr hrm
    dsimp only [G_all]; split_ifs with hrt₁
    · exact (hGr hrt₁).trans (le_max_left _ _)
    · have hzh : |z (h_rep r)| ≤ max Cz 0 := by
        by_cases hh : h_rep r < s
        · rw [hz_lt _ hh, abs_zero]; exact le_max_right _ _
        · have hcr := hCz (h_rep r) ⟨not_lt.mp hh,
            by linarith [(hh_rep_bounds r (hs.trans hrm.1)).1, hrm.2]⟩
          rw [Real.norm_eq_abs] at hcr; exact hcr.trans (le_max_left _ _)
      refine (abs_add_le _ _).trans ((add_le_add hdzr ?_).trans (le_max_right _ _))
      rw [abs_mul]; exact mul_le_mul hbr hzh (abs_nonneg _) (essSupNorm_nonneg _ _)
  have hz_sol : IsSolution E_pure s G_all (fundInit s) 0 z := by
    rw [isSolution_iff]; refine ⟨hz_ac, hz_dbdd, ?_, ?_⟩
    · intro r hr; rcases lt_or_eq_of_le hr with hlt | rfl
      · rw [fundInit_of_ne hlt.ne]; exact hz_lt r hlt
      · rw [fundInit_self]; exact hz_s
    · have hz_eq_rep : ∀ᵐ t ∂volume.restrict (Icc s t₁),
          deriv z t + b_rep t * z (h_rep t) = G t := by
        filter_upwards [hz_eq, ae_Icc_of_Ici hs hb_rep_ae,
          ae_Icc_of_Ici hs hh_rep_ae] with t ht hbt hht
        rw [hbt, hht]; exact ht
      filter_upwards [ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Icc).mp hz_eq_rep),
        ae_restrict_mem measurableSet_Ici] with r hr hrm
      simp only [E_pure, pureDelayEq, Fin.sum_univ_one, Pi.zero_apply, zero_mul, sub_zero, G_all]
      split_ifs with hrt₁
      · exact hr ⟨hrm, hrt₁⟩
      · rfl
  have hY_fund_s : IsFundamentalFunction E_pure s Y := by
    rw [isFundamentalFunction_iff]; intro r hr
    exact (isFundamentalFunction_iff _ _ _).mp (isFundamentalFunction_fundamentalFunc hEp)
      r (hs.trans hr)
  have hGb_bdd : EssBoundedOn (fun r => G r / b_rep r) (Icc s t₁) := by
    refine essBoundedOn_of_ae_le (C := essSupNorm G (Icc s t₁) / b₀_t) ?_
    filter_upwards [ae_abs_le_essSupNorm hG_bdd, ae_restrict_mem measurableSet_Icc] with r hGr hrm
    rw [abs_div, abs_of_pos (hb₀.trans_le (hb_rep_ge r (hs.trans hrm.1)))]
    exact div_le_div₀ (essSupNorm_nonneg _ _) hGr hb₀ (hb_rep_ge r (hs.trans hrm.1))
  set M_G := essSupNorm (fun r => G r / b_rep r) (Icc s t₁)
  have hMG_eq : M_G = essSupNorm (fun r => G r / b_tilde r) (Icc s t₁) :=
    essSupNorm_congr_ae ((ae_Icc_of_Ici hs hb_rep_ae).mono fun r hr => by dsimp only; rw [hr])
  rw [← hMG_eq]
  have hMG0 : 0 ≤ M_G := essSupNorm_nonneg _ _
  refine essSupNorm_le_of_ae_le (by linarith) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t htm
  have hcauchy := cauchy_pureDelay (hEp.mono hs) hD_z hz_sol hY_fund_s htm.1
  have hG_eq : ∫ ξ in s..t, Y t ξ * G_all ξ = ∫ ξ in s..t, Y t ξ * G ξ := by
    rw [intervalIntegral.integral_of_le htm.1, intervalIntegral.integral_of_le htm.1]
    exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono fun ξ hξ => by
      simp [G_all, hξ.2.trans htm.2])
  rw [hG_eq] at hcauchy
  have hYb_int : IntervalIntegrable (fun ξ => M_G * (Y t ξ * b_rep ξ)) volume s t := by
    refine (intervalIntegrable_of_essBoundedOn htm.1
      ((aestronglyMeasurable_fundamentalFunc_snd (hEp.mono hs) hY_fund_s
        (t := t) (t₁ := t) ⟨htm.1, le_rfl⟩).mul hb_rep_m.aestronglyMeasurable)
      (essBoundedOn_of_ae_le (C := essSupNorm b_rep (Ici tBase)) ?_)).const_mul M_G
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_abs_le_of_Ici hs hb_rep_bdd] with
      ξ hξ hbξ
    have hYp := hY_pos_le ξ (hs.trans hξ.1) t hξ.2
    dsimp only [Pi.mul_apply]; rw [abs_mul, abs_of_pos hYp.1]
    exact (mul_le_mul hYp.2 hbξ (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le htm.1 (μ := volume)
    (f := fun ξ => Y t ξ * G ξ) (g := fun ξ => M_G * (Y t ξ * b_rep ξ)) ?_ hYb_int
  · rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at hnorm_int
    have hYts := hY_pos_le s hs t htm.1; rw [hcauchy]
    have h1 := mul_le_mul_of_nonneg_left (hY_int_le s hs t htm.1) hMG0
    linarith [abs_add_le (Y t s) (∫ ξ in s..t, Y t ξ * G ξ), abs_of_pos hYts.1]
  · have hGb_ae : ∀ᵐ ξ ∂volume.restrict (Ioc s t), |G ξ / b_rep ξ| ≤ M_G :=
      ae_mono (Measure.restrict_mono (Ioc_subset_Icc_self.trans
        (Icc_subset_Icc le_rfl htm.2)) le_rfl) (ae_abs_le_essSupNorm hGb_bdd)
    rw [ae_restrict_iff' measurableSet_Ioc] at hGb_ae
    filter_upwards [hGb_ae] with ξ hξ hmem
    have hYp := (hY_pos_le ξ (hs.trans hmem.1.le) t hmem.2).1
    have hbp : 0 < b_rep ξ := hb₀.trans_le (hb_rep_ge ξ (hs.trans hmem.1.le))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hYp]
    have hG_le : |G ξ| ≤ M_G * b_rep ξ := by
      have hdiv := hξ hmem; rwa [abs_div, abs_of_pos hbp, div_le_iff₀ hbp] at hdiv
    calc Y t ξ * |G ξ| ≤ Y t ξ * (M_G * b_rep ξ) := mul_le_mul_of_nonneg_left hG_le hYp.le
      _ = M_G * (Y t ξ * b_rep ξ) := by ring

/-! ### Part 3: Shared derivative estimate and Proposition 1 (`(1.4)`, `(1.5)`, `(1.6)`) -/

private lemma deriv_essSupNorm_le_of_eq {E : NeutralEq 1} {tBase s t₁ : ℝ} {f z : ℝ → ℝ}
    (hE : E.Admissible tBase) (hs : tBase ≤ s) (hst₁ : s < t₁)
    (hf_bdd : EssBoundedOn f (Icc s t₁)) (hz_ac : ODE.IsLocallyACOnIci z s)
    (hz_dbdd : EssBoundedOn (deriv z) (Icc s t₁)) (hz_lt : ∀ t < s, z t = 0)
    (hz_eq : ∀ᵐ t ∂volume.restrict (Icc s t₁),
      deriv z t - (if s ≤ E.g t then E.a t * deriv z (E.g t) else 0) +
        E.b 0 t * z (E.h 0 t) = f t) :
    essSupNorm (deriv z) (Icc s t₁) ≤
      (essSupNorm (E.b 0) (Ici tBase) * essSupNorm z (Icc s t₁) +
        essSupNorm f (Icc s t₁)) / (1 - essSupNorm E.a (Ici tBase)) := by
  set A := essSupNorm E.a (Ici tBase); set B := essSupNorm (E.b 0) (Ici tBase)
  set Z := essSupNorm z (Icc s t₁); set F := essSupNorm f (Icc s t₁)
  set Dz := essSupNorm (deriv z) (Icc s t₁)
  have h1A : 0 < 1 - A := sub_pos.mpr hE.norm_a_lt_one
  have hz_le := abs_z_le_of_le hst₁ hz_ac hz_lt
  have hDz_ineq : Dz ≤ A * Dz + B * Z + F := by
    refine essSupNorm_le_of_ae_le (by
      have := essSupNorm_nonneg E.a (Ici tBase); have := essSupNorm_nonneg (E.b 0) (Ici tBase)
      have := essSupNorm_nonneg z (Icc s t₁); have := essSupNorm_nonneg f (Icc s t₁)
      have := essSupNorm_nonneg (deriv z) (Icc s t₁); positivity) ?_
    filter_upwards [hz_eq, ae_shift_mul_bound hE hs hE.bdd_a hz_dbdd,
      ae_abs_le_of_Ici hs (hE.bdd_b 0), ae_abs_le_essSupNorm hf_bdd,
      ae_restrict_mem measurableSet_Icc] with t heq hsh hbt hft htm
    have hbtz : |E.b 0 t * z (E.h 0 t)| ≤ B * Z := by
      rw [abs_mul]
      exact mul_le_mul hbt
        (hz_le (E.h 0 t) (by linarith [(hE.h_bounds 0 t (hs.trans htm.1)).1, htm.2]))
        (abs_nonneg _) (essSupNorm_nonneg _ _)
    rw [show deriv z t = (if s ≤ E.g t then E.a t * deriv z (E.g t) else 0) -
        E.b 0 t * z (E.h 0 t) + f t by linarith]
    linarith [abs_add_le ((if s ≤ E.g t then E.a t * deriv z (E.g t) else 0) -
        E.b 0 t * z (E.h 0 t)) (f t),
      abs_sub (if s ≤ E.g t then E.a t * deriv z (E.g t) else 0) (E.b 0 t * z (E.h 0 t))]
  rw [le_div_iff₀ h1A]; linarith

private lemma exp_stability_of_contraction {E : NeutralEq 1} {tBase c₀ q K : ℝ}
    (hE : E.Admissible tBase) (hc₀ : 0 < c₀) (hq : q < 1)
    (hineq : ∀ s ≥ tBase, ∀ t₁ > s, ∀ f : ℝ → ℝ,
      Measurable f → EssBoundedOn f (Icc s t₁) →
      ∀ z : ℝ → ℝ,
        ODE.IsLocallyACOnIci z s → (∀ u ≥ s, EssBoundedOn (deriv z) (Icc s u)) →
        (∀ t < s, z t = 0) → z s = 1 →
        (∀ᵐ t ∂volume.restrict (Icc s t₁),
          deriv z t - (if s ≤ E.g t then E.a t * deriv z (E.g t) else 0) +
            E.b 0 t * z (E.h 0 t) = f t) →
        essSupNorm (deriv z) (Icc s t₁) ≤
          (essSupNorm (E.b 0) (Ici tBase) * essSupNorm z (Icc s t₁) +
            essSupNorm f (Icc s t₁)) / (1 - essSupNorm E.a (Ici tBase)) →
        essSupNorm z (Icc s t₁) ≤
          c₀ + q * essSupNorm z (Icc s t₁) + K * essSupNorm f (Icc s t₁)) :
    IsUniformlyExpStable E tBase := by
  have hCpos : 0 < max c₀ K / (1 - q) :=
    div_pos (lt_of_lt_of_le hc₀ (le_max_left c₀ K)) (sub_pos.mpr hq)
  refine exp_stability_of_apriori_bound hE ⟨max c₀ K / (1 - q), hCpos, ?_⟩
  intro s hs t₁ ht₁ f hf_m hf_bdd z hz_ac hz_dbdd hz_lt hz_s hz_eq
  rcases eq_or_lt_of_le ht₁ with rfl | hst₁
  · rw [essSupNorm_Icc_self]; have := essSupNorm_nonneg f (Icc s s); positivity
  exact contraction_apriori (essSupNorm_nonneg _ _) hq
    (hineq s hs t₁ hst₁ f hf_m hf_bdd z hz_ac hz_dbdd hz_lt hz_s hz_eq
      (deriv_essSupNorm_le_of_eq hE hs hst₁ hf_bdd hz_ac (hz_dbdd t₁ ht₁) hz_lt hz_eq))

private lemma nullMeasurable_ite_shift_deriv {E : NeutralEq 1} {tBase s : ℝ} {z : ℝ → ℝ}
    (hE : E.Admissible tBase) (hs : tBase ≤ s) :
    NullMeasurable (fun t => if s ≤ E.g t then E.a t * deriv z (E.g t) else 0)
      (volume.restrict (Ici s)) :=
  have hg := nullMeasurable_restrict_mono (Ici_subset_Ici.mpr hs) hE.meas_g
  have ha := nullMeasurable_restrict_mono (Ici_subset_Ici.mpr hs) hE.meas_a
  nullMeasurable_ite_le_const_right hg
    (ha.aemeasurable.mul ((measurable_deriv z).comp_aemeasurable hg.aemeasurable)).nullMeasurable
    measurable_const.nullMeasurable

/-- Proposition 1, condition `(1.4)`: if `0 < b₀ ≤ b(t)`, `‖b‖ τ ≤ e⁻¹`, and
`‖a‖ + ‖b‖ ‖a / b‖ < 1`, then the single-delay neutral equation is uniformly exponentially
stable. -/
theorem proposition5_1_a {E : NeutralEq 1} {tBase b₀ : ℝ}
    (hE : E.Admissible tBase) (hb₀ : 0 < b₀) (hb_ge : ∀ t ≥ tBase, b₀ ≤ E.b 0 t)
    (hbτ : essSupNorm (E.b 0) (Ici tBase) * E.τ 0 ≤ (Real.exp 1)⁻¹)
    (hcond : essSupNorm E.a (Ici tBase) +
      essSupNorm (E.b 0) (Ici tBase) *
        essSupNorm (fun t => E.a t / E.b 0 t) (Ici tBase) < 1) :
    IsUniformlyExpStable E tBase := by
  set A := essSupNorm E.a (Ici tBase); set B := essSupNorm (E.b 0) (Ici tBase)
  set R_ab := essSupNorm (fun t => E.a t / E.b 0 t) (Ici tBase)
  have h1A : 0 < 1 - A := sub_pos.mpr hE.norm_a_lt_one
  have hRab_bdd := essBoundedOn_div_of_ge hb₀ hb_ge hE.bdd_a
  set q := R_ab * B / (1 - A); set K := R_ab / (1 - A) + 1 / b₀
  have hq_lt : q < 1 := by rw [div_lt_one h1A]; linarith
  refine exp_stability_of_contraction (K := K) hE zero_lt_one hq_lt
    fun s hs t₁ hst₁ f hf_m hf_bdd z hz_ac hz_dbdd hz_lt hz_s hz_eq hDz_le => ?_
  set Z := essSupNorm z (Icc s t₁); set F := essSupNorm f (Icc s t₁)
  set Dz := essSupNorm (deriv z) (Icc s t₁)
  let G : ℝ → ℝ := fun t => (if s ≤ E.g t then E.a t * deriv z (E.g t) else 0) + f t
  have hG_m : NullMeasurable G (volume.restrict (Ici s)) :=
    ((nullMeasurable_ite_shift_deriv hE hs).aemeasurable.add hf_m.aemeasurable).nullMeasurable
  have hG_bdd : EssBoundedOn G (Icc s t₁) := essBoundedOn_of_ae_le (C := A * Dz + F) (by
    filter_upwards [ae_shift_mul_bound hE hs hE.bdd_a (hz_dbdd t₁ hst₁.le),
      ae_abs_le_essSupNorm hf_bdd] with t hsh hft
    exact (abs_add_le _ _).trans (add_le_add hsh hft))
  have hZ_nonosc := pure_delay_nonosc_bound (hE.meas_b 0) (hE.meas_h 0) hb₀ hb_ge (hE.bdd_b 0)
    (hE.τ_pos 0) (hE.h_bounds 0) hbτ hs hst₁.le hG_m hG_bdd hz_ac hz_dbdd hz_lt hz_s
    (hz_eq.mono fun t ht => by dsimp only [G]; linarith)
  have hGb_le : essSupNorm (fun t => G t / E.b 0 t) (Icc s t₁) ≤ R_ab * Dz + F / b₀ := by
    refine essSupNorm_le_of_ae_le (by
      have := essSupNorm_nonneg (fun t => E.a t / E.b 0 t) (Ici tBase)
      have := essSupNorm_nonneg (deriv z) (Icc s t₁); have := essSupNorm_nonneg f (Icc s t₁)
      positivity) ?_
    filter_upwards [ae_shift_mul_bound hE hs hRab_bdd (hz_dbdd t₁ hst₁.le),
      ae_abs_le_essSupNorm hf_bdd, ae_restrict_mem measurableSet_Icc] with t hsh hft htm
    have hbp : 0 < E.b 0 t := hb₀.trans_le (hb_ge t (hs.trans htm.1))
    dsimp only [G]
    rw [add_div, show (if s ≤ E.g t then E.a t * deriv z (E.g t) else 0) / E.b 0 t =
      if s ≤ E.g t then (E.a t / E.b 0 t) * deriv z (E.g t) else 0 by split_ifs <;> ring]
    refine (abs_add_le _ _).trans (add_le_add hsh ?_)
    rw [abs_div, abs_of_pos hbp]
    exact div_le_div₀ (essSupNorm_nonneg _ _) hft hb₀ (hb_ge t (hs.trans htm.1))
  have h1 := mul_le_mul_of_nonneg_left hDz_le
    (essSupNorm_nonneg (fun t => E.a t / E.b 0 t) (Ici tBase))
  have h2 : R_ab * ((B * Z + F) / (1 - A)) + F / b₀ = q * Z + K * F := by simp only [q, K]; ring
  linarith

/-- Proposition 1, condition `(1.5)`: truncation test with `b₁(t) = min(b(t), (τ e)⁻¹)`. -/
theorem proposition5_1_b {E : NeutralEq 1} {tBase b₀ : ℝ}
    (hE : E.Admissible tBase) (hb₀ : 0 < b₀) (hb_ge : ∀ t ≥ tBase, b₀ ≤ E.b 0 t)
    (hcond :
      let b₁ : ℝ → ℝ := fun t => min (E.b 0 t) ((E.τ 0 * Real.exp 1)⁻¹)
      essSupNorm (fun t => E.a t / b₁ t) (Ici tBase) *
          (essSupNorm (E.b 0) (Ici tBase) / (1 - essSupNorm E.a (Ici tBase))) +
        essSupNorm (fun t => (E.b 0 t - b₁ t) / b₁ t) (Ici tBase) < 1) :
    IsUniformlyExpStable E tBase := by
  dsimp only at hcond
  let b₁ : ℝ → ℝ := fun t => min (E.b 0 t) ((E.τ 0 * Real.exp 1)⁻¹)
  set A := essSupNorm E.a (Ici tBase); set B := essSupNorm (E.b 0) (Ici tBase)
  set R₁ := essSupNorm (fun t => E.a t / b₁ t) (Ici tBase)
  set R₂ := essSupNorm (fun t => (E.b 0 t - b₁ t) / b₁ t) (Ici tBase)
  have h1A : 0 < 1 - A := sub_pos.mpr hE.norm_a_lt_one; have hτ0 : 0 < E.τ 0 := hE.τ_pos 0
  set b₀₁ := min b₀ ((E.τ 0 * Real.exp 1)⁻¹)
  have hb₀₁ : 0 < b₀₁ := lt_min hb₀ (inv_pos.mpr (mul_pos hτ0 (Real.exp_pos 1)))
  have hb₁_m : NullMeasurable b₁ (volume.restrict (Ici tBase)) :=
    ((hE.meas_b 0).aemeasurable.min measurable_const.aemeasurable).nullMeasurable
  have hb₁_ge : ∀ t ≥ tBase, b₀₁ ≤ b₁ t := fun t ht => min_le_min_right _ (hb_ge t ht)
  have hb₁_ae_cap : ∀ᵐ t ∂volume.restrict (Ici tBase), |b₁ t| ≤ (E.τ 0 * Real.exp 1)⁻¹ :=
    (ae_restrict_mem measurableSet_Ici).mono fun t ht => by
      rw [abs_of_pos (hb₀₁.trans_le (hb₁_ge t ht))]; exact min_le_right _ _
  have hb₁_bdd : EssBoundedOn b₁ (Ici tBase) := essBoundedOn_of_ae_le hb₁_ae_cap
  have hb₁_nonosc : essSupNorm b₁ (Ici tBase) * E.τ 0 ≤ (Real.exp 1)⁻¹ :=
    (mul_le_mul_of_nonneg_right (essSupNorm_le_of_ae_le (by positivity) hb₁_ae_cap)
      hτ0.le).trans_eq (by field_simp)
  have hR₁_bdd := essBoundedOn_div_of_ge hb₀₁ hb₁_ge hE.bdd_a
  have hdiff_bdd : EssBoundedOn (fun t => E.b 0 t - b₁ t) (Ici tBase) := by
    refine essBoundedOn_of_ae_le (C := B) ?_
    filter_upwards [ae_abs_le_essSupNorm (hE.bdd_b 0),
      ae_restrict_mem measurableSet_Ici] with t hbt ht
    rw [abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
    linarith [(le_abs_self (E.b 0 t)).trans hbt, hb₀₁.trans_le (hb₁_ge t ht)]
  have hR₂_bdd := essBoundedOn_div_of_ge hb₀₁ hb₁_ge hdiff_bdd
  set q := R₁ * (B / (1 - A)) + R₂; set K := R₁ / (1 - A) + 1 / b₀₁
  refine exp_stability_of_contraction (K := K) hE zero_lt_one hcond
    fun s hs t₁ hst₁ f hf_m hf_bdd z hz_ac hz_dbdd hz_lt hz_s hz_eq hDz_le => ?_
  set Z := essSupNorm z (Icc s t₁); set F := essSupNorm f (Icc s t₁)
  set Dz := essSupNorm (deriv z) (Icc s t₁)
  have hz_le := abs_z_le_of_le hst₁ hz_ac hz_lt
  have hz_meas := measurable_of_zero_Iio_continuousOn_Ici hz_ac.continuousOn hz_lt
  let G : ℝ → ℝ := fun t =>
    (if s ≤ E.g t then E.a t * deriv z (E.g t) else 0) - (E.b 0 t - b₁ t) * z (E.h 0 t) + f t
  have hG_m : NullMeasurable G (volume.restrict (Ici s)) := by
    have hb_s := (nullMeasurable_restrict_mono (Ici_subset_Ici.mpr hs) (hE.meas_b 0)).aemeasurable
    have hb₁_s := (nullMeasurable_restrict_mono (Ici_subset_Ici.mpr hs) hb₁_m).aemeasurable
    have hh_s := (nullMeasurable_restrict_mono (Ici_subset_Ici.mpr hs) (hE.meas_h 0)).aemeasurable
    exact (((nullMeasurable_ite_shift_deriv hE hs).aemeasurable.sub
      ((hb_s.sub hb₁_s).mul (hz_meas.comp_aemeasurable hh_s))).add
        hf_m.aemeasurable).nullMeasurable
  have hG_bdd : EssBoundedOn G (Icc s t₁) := essBoundedOn_of_ae_le
    (C := A * Dz + essSupNorm (fun t => E.b 0 t - b₁ t) (Ici tBase) * Z + F) (by
    filter_upwards [ae_shift_mul_bound hE hs hE.bdd_a (hz_dbdd t₁ hst₁.le),
      ae_abs_le_of_Ici hs hdiff_bdd, ae_abs_le_essSupNorm hf_bdd,
      ae_restrict_mem measurableSet_Icc] with t hsh hdt hft htm
    have hdz : |(E.b 0 t - b₁ t) * z (E.h 0 t)| ≤
        essSupNorm (fun t => E.b 0 t - b₁ t) (Ici tBase) * Z := by
      rw [abs_mul]
      exact mul_le_mul hdt
        (hz_le (E.h 0 t) (by linarith [(hE.h_bounds 0 t (hs.trans htm.1)).1, htm.2]))
        (abs_nonneg _) (essSupNorm_nonneg _ _)
    dsimp only [G]
    linarith [abs_add_le ((if s ≤ E.g t then E.a t * deriv z (E.g t) else 0) -
        (E.b 0 t - b₁ t) * z (E.h 0 t)) (f t),
      abs_sub (if s ≤ E.g t then E.a t * deriv z (E.g t) else 0) ((E.b 0 t - b₁ t) * z (E.h 0 t))])
  have hZ_nonosc := pure_delay_nonosc_bound hb₁_m (hE.meas_h 0) hb₀₁ hb₁_ge hb₁_bdd
    hτ0 (hE.h_bounds 0) hb₁_nonosc hs hst₁.le hG_m hG_bdd hz_ac hz_dbdd hz_lt hz_s
    (hz_eq.mono fun t ht => by dsimp only [G]; linarith)
  have hGb_le : essSupNorm (fun t => G t / b₁ t) (Icc s t₁) ≤ R₁ * Dz + R₂ * Z + F / b₀₁ := by
    refine essSupNorm_le_of_ae_le (by
      have := essSupNorm_nonneg (fun t => E.a t / b₁ t) (Ici tBase)
      have := essSupNorm_nonneg (fun t => (E.b 0 t - b₁ t) / b₁ t) (Ici tBase)
      have := essSupNorm_nonneg (deriv z) (Icc s t₁); have := essSupNorm_nonneg z (Icc s t₁)
      have := essSupNorm_nonneg f (Icc s t₁); positivity) ?_
    filter_upwards [ae_shift_mul_bound hE hs hR₁_bdd (hz_dbdd t₁ hst₁.le),
      ae_abs_le_of_Ici hs hR₂_bdd, ae_abs_le_essSupNorm hf_bdd,
      ae_restrict_mem measurableSet_Icc] with t hsh hr₂ hft htm
    have hbp : 0 < b₁ t := hb₀₁.trans_le (hb₁_ge t (hs.trans htm.1))
    have h2 : |((E.b 0 t - b₁ t) * z (E.h 0 t)) / b₁ t| ≤ R₂ * Z := by
      rw [mul_div_right_comm, abs_mul]
      exact mul_le_mul hr₂
        (hz_le (E.h 0 t) (by linarith [(hE.h_bounds 0 t (hs.trans htm.1)).1, htm.2]))
        (abs_nonneg _) (essSupNorm_nonneg _ _)
    have h3 : |f t / b₁ t| ≤ F / b₀₁ := by
      rw [abs_div, abs_of_pos hbp]
      exact div_le_div₀ (essSupNorm_nonneg _ _) hft hb₀₁ (hb₁_ge t (hs.trans htm.1))
    dsimp only [G]
    rw [add_div, sub_div, show (if s ≤ E.g t then E.a t * deriv z (E.g t) else 0) / b₁ t =
      if s ≤ E.g t then (E.a t / b₁ t) * deriv z (E.g t) else 0 by split_ifs <;> ring]
    linarith [abs_add_le ((if s ≤ E.g t then (E.a t / b₁ t) * deriv z (E.g t) else 0) -
        (E.b 0 t - b₁ t) * z (E.h 0 t) / b₁ t) (f t / b₁ t),
      abs_sub (if s ≤ E.g t then (E.a t / b₁ t) * deriv z (E.g t) else 0)
        ((E.b 0 t - b₁ t) * z (E.h 0 t) / b₁ t)]
  have h1 := mul_le_mul_of_nonneg_left hDz_le
    (essSupNorm_nonneg (fun t => E.a t / b₁ t) (Ici tBase))
  have h2 : R₁ * ((B * Z + F) / (1 - A)) + R₂ * Z + F / b₀₁ = q * Z + K * F := by
    simp only [q, K]; ring
  linarith

/-- Proposition 1, condition `(1.6)`: delay-truncation test comparing `t - h(t)` with
`(‖b‖ e)⁻¹`. -/
theorem proposition5_1_c {E : NeutralEq 1} {tBase b₀ : ℝ}
    (hE : E.Admissible tBase) (hb₀ : 0 < b₀) (hb_ge : ∀ t ≥ tBase, b₀ ≤ E.b 0 t)
    (hcond :
      essSupNorm (E.b 0) (Ici tBase) *
        (essSupNorm (fun t => E.a t / E.b 0 t) (Ici tBase) +
          essSupNorm
            (fun t => max (t - E.h 0 t - (essSupNorm (E.b 0) (Ici tBase) * Real.exp 1)⁻¹) 0)
            (Ici tBase)) <
        1 - essSupNorm E.a (Ici tBase)) :
    IsUniformlyExpStable E tBase := by
  set A := essSupNorm E.a (Ici tBase); set B := essSupNorm (E.b 0) (Ici tBase)
  have h1A : 0 < 1 - A := sub_pos.mpr hE.norm_a_lt_one
  have hB_pos : 0 < B := by
    have hc : b₀ = essSupNorm (fun _ => b₀) (Ici tBase) := by
      rw [essSupNorm_const b₀ (by rw [Real.volume_Ici]; exact ENNReal.top_ne_zero), abs_of_pos hb₀]
    refine hb₀.trans_le (hc.trans_le (essSupNorm_mono_ae (hE.bdd_b 0) ?_))
    exact (ae_restrict_mem measurableSet_Ici).mono fun t ht => by
      rw [abs_of_pos hb₀, abs_of_pos (hb₀.trans_le (hb_ge t ht))]; exact hb_ge t ht
  set τ_t := (B * Real.exp 1)⁻¹
  have hτ_pos : 0 < τ_t := inv_pos.mpr (mul_pos hB_pos (Real.exp_pos 1))
  have hnonosc : B * τ_t ≤ (Real.exp 1)⁻¹ := by
    simp only [τ_t]; rw [show B * (B * Real.exp 1)⁻¹ = (Real.exp 1)⁻¹ by field_simp]
  let h_tilde : ℝ → ℝ := fun t => max (E.h 0 t) (t - τ_t)
  have hh_m : NullMeasurable h_tilde (volume.restrict (Ici tBase)) :=
    ((hE.meas_h 0).aemeasurable.max
      (measurable_id.sub measurable_const).aemeasurable).nullMeasurable
  have hh_bounds : ∀ t ≥ tBase, 0 ≤ t - h_tilde t ∧ t - h_tilde t ≤ τ_t := fun t ht => by
    dsimp only [h_tilde]
    exact ⟨sub_nonneg.mpr (max_le (by linarith [(hE.h_bounds 0 t ht).1]) (by linarith)),
      by linarith [le_max_right (E.h 0 t) (t - τ_t)]⟩
  let d_plus : ℝ → ℝ := fun t => max (t - E.h 0 t - τ_t) 0
  set R_ab := essSupNorm (fun t => E.a t / E.b 0 t) (Ici tBase)
  set R_d := essSupNorm d_plus (Ici tBase)
  have hRab_bdd := essBoundedOn_div_of_ge hb₀ hb_ge hE.bdd_a
  have hRd_bdd : EssBoundedOn d_plus (Ici tBase) :=
    essBoundedOn_of_ae_le (C := E.τ 0) ((ae_restrict_mem measurableSet_Ici).mono fun t ht => by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [(hE.h_bounds 0 t ht).2]) (hE.τ_pos 0).le)
  set q := B * (R_ab + R_d) / (1 - A); set K := (R_ab + R_d) / (1 - A) + 1 / b₀
  have hq_lt : q < 1 := by rw [div_lt_one h1A]; exact hcond
  refine exp_stability_of_contraction (K := K) hE two_pos hq_lt
    fun s hs t₁ hst₁ f hf_m hf_bdd z hz_ac hz_dbdd hz_lt hz_s hz_eq hDz_le => ?_
  set Z := essSupNorm z (Icc s t₁); set F := essSupNorm f (Icc s t₁)
  set Dz := essSupNorm (deriv z) (Icc s t₁)
  have hz_le := abs_z_le_of_le hst₁ hz_ac hz_lt
  have hz_meas := measurable_of_zero_Iio_continuousOn_Ici hz_ac.continuousOn hz_lt
  let G : ℝ → ℝ := fun t =>
    (if s ≤ E.g t then E.a t * deriv z (E.g t) else 0) +
      E.b 0 t * (z (h_tilde t) - z (E.h 0 t)) + f t
  have hG_m : NullMeasurable G (volume.restrict (Ici s)) := by
    have hb_s := (nullMeasurable_restrict_mono (Ici_subset_Ici.mpr hs) (hE.meas_b 0)).aemeasurable
    have hh_s := (nullMeasurable_restrict_mono (Ici_subset_Ici.mpr hs) (hE.meas_h 0)).aemeasurable
    have hht_s := (nullMeasurable_restrict_mono (Ici_subset_Ici.mpr hs) hh_m).aemeasurable
    exact (((nullMeasurable_ite_shift_deriv hE hs).aemeasurable.add
      (hb_s.mul ((hz_meas.comp_aemeasurable hht_s).sub (hz_meas.comp_aemeasurable hh_s)))).add
        hf_m.aemeasurable).nullMeasurable
  have hG_bdd : EssBoundedOn G (Icc s t₁) := essBoundedOn_of_ae_le (C := A * Dz + B * (2 * Z) + F)
    (by
      filter_upwards [ae_shift_mul_bound hE hs hE.bdd_a (hz_dbdd t₁ hst₁.le),
        ae_abs_le_of_Ici hs (hE.bdd_b 0), ae_abs_le_essSupNorm hf_bdd,
        ae_restrict_mem measurableSet_Icc] with t hsh hbt hft htm
      have h1 := hz_le (h_tilde t) (by linarith [(hh_bounds t (hs.trans htm.1)).1, htm.2])
      have h2 := hz_le (E.h 0 t) (by linarith [(hE.h_bounds 0 t (hs.trans htm.1)).1, htm.2])
      have hdz : |E.b 0 t * (z (h_tilde t) - z (E.h 0 t))| ≤ B * (2 * Z) := by
        rw [abs_mul]
        exact mul_le_mul hbt ((abs_sub _ _).trans (by linarith))
          (abs_nonneg _) (essSupNorm_nonneg _ _)
      dsimp only [G]
      linarith [abs_add_le ((if s ≤ E.g t then E.a t * deriv z (E.g t) else 0) +
          E.b 0 t * (z (h_tilde t) - z (E.h 0 t))) (f t),
        abs_add_le (if s ≤ E.g t then E.a t * deriv z (E.g t) else 0)
          (E.b 0 t * (z (h_tilde t) - z (E.h 0 t)))])
  have hZ_nonosc := pure_delay_nonosc_bound (hE.meas_b 0) hh_m hb₀ hb_ge (hE.bdd_b 0)
    hτ_pos hh_bounds hnonosc hs hst₁.le hG_m hG_bdd hz_ac hz_dbdd hz_lt hz_s
    (hz_eq.mono fun t ht => by dsimp only [G]; linarith)
  have hdiff_z : ∀ t ∈ Icc s t₁, |z (h_tilde t) - z (E.h 0 t)| ≤ 1 + d_plus t * Dz := by
    intro t htm
    have hgap : h_tilde t - E.h 0 t = d_plus t := by
      dsimp only [h_tilde, d_plus]
      rcases le_total (E.h 0 t) (t - τ_t) with hle | hle
      · rw [max_eq_right hle, max_eq_left (by linarith)]; ring
      · rw [max_eq_left hle, max_eq_right (by linarith)]; ring
    have hint_le : ∀ a b : ℝ, s ≤ a → a ≤ b → b ≤ t₁ → |z b - z a| ≤ (b - a) * Dz := by
      intro a b hsa hab hbt₁
      rw [← hz_ac.integral_deriv_eq_sub hsa (hsa.trans hab)]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le hab (μ := volume)
        (f := deriv z) (g := fun _ => Dz) ?_ intervalIntegrable_const
      · simpa [Real.norm_eq_abs, intervalIntegral.integral_const, smul_eq_mul] using hnorm
      · have hae : ∀ᵐ r ∂volume.restrict (Ioc a b), |deriv z r| ≤ Dz :=
          ae_mono (Measure.restrict_mono
            (Ioc_subset_Icc_self.trans (Icc_subset_Icc hsa hbt₁)) le_rfl)
            (ae_abs_le_essSupNorm (hz_dbdd t₁ hst₁.le))
        rw [ae_restrict_iff' measurableSet_Ioc] at hae
        exact hae.mono fun r hr hm => by simpa [Real.norm_eq_abs] using hr hm
    have hht_le : h_tilde t ≤ t := by linarith [(hh_bounds t (hs.trans htm.1)).1]
    by_cases h1 : h_tilde t < s
    · rw [hz_lt _ h1, hz_lt _ (lt_of_le_of_lt (le_max_left _ _) h1), sub_self, abs_zero]
      have : 0 ≤ d_plus t := le_max_right _ _; have := essSupNorm_nonneg (deriv z) (Icc s t₁)
      positivity
    · have hht_ge := not_lt.mp h1
      by_cases h2 : E.h 0 t < s
      · rw [hz_lt _ h2, sub_zero]
        have hstep := hint_le s (h_tilde t) le_rfl hht_ge (hht_le.trans htm.2); rw [hz_s] at hstep
        have hDz0 : 0 ≤ Dz := essSupNorm_nonneg _ _
        have hdp := mul_le_mul_of_nonneg_right (show h_tilde t - s ≤ d_plus t by linarith) hDz0
        linarith [abs_sub_abs_le_abs_sub (z (h_tilde t)) 1, (abs_one : |(1 : ℝ)| = 1)]
      · have hstep := hint_le (E.h 0 t) (h_tilde t) (not_lt.mp h2) (le_max_left _ _)
          (hht_le.trans htm.2)
        rw [hgap] at hstep; linarith
  have hGb_le : essSupNorm (fun t => G t / E.b 0 t) (Icc s t₁) ≤
      1 + (R_ab + R_d) * Dz + F / b₀ := by
    refine essSupNorm_le_of_ae_le (by
      have := essSupNorm_nonneg (fun t => E.a t / E.b 0 t) (Ici tBase)
      have := essSupNorm_nonneg d_plus (Ici tBase)
      have := essSupNorm_nonneg (deriv z) (Icc s t₁); have := essSupNorm_nonneg f (Icc s t₁)
      positivity) ?_
    filter_upwards [ae_shift_mul_bound hE hs hRab_bdd (hz_dbdd t₁ hst₁.le),
      ae_abs_le_of_Ici hs hRd_bdd, ae_abs_le_essSupNorm hf_bdd,
      ae_restrict_mem measurableSet_Icc] with t hsh hrd hft htm
    have hbp : 0 < E.b 0 t := hb₀.trans_le (hb_ge t (hs.trans htm.1))
    have h2 : |(E.b 0 t * (z (h_tilde t) - z (E.h 0 t))) / E.b 0 t| ≤ 1 + R_d * Dz := by
      rw [mul_div_cancel_left₀ _ hbp.ne']
      have hd_le : d_plus t ≤ R_d := by rwa [abs_of_nonneg (le_max_right _ _)] at hrd
      linarith [hdiff_z t htm,
        mul_le_mul_of_nonneg_right hd_le (essSupNorm_nonneg (deriv z) (Icc s t₁))]
    have h3 : |f t / E.b 0 t| ≤ F / b₀ := by
      rw [abs_div, abs_of_pos hbp]
      exact div_le_div₀ (essSupNorm_nonneg _ _) hft hb₀ (hb_ge t (hs.trans htm.1))
    dsimp only [G]
    rw [add_div, add_div, show (if s ≤ E.g t then E.a t * deriv z (E.g t) else 0) / E.b 0 t =
      if s ≤ E.g t then (E.a t / E.b 0 t) * deriv z (E.g t) else 0 by split_ifs <;> ring]
    linarith [abs_add_le ((if s ≤ E.g t then (E.a t / E.b 0 t) * deriv z (E.g t) else 0) +
        E.b 0 t * (z (h_tilde t) - z (E.h 0 t)) / E.b 0 t) (f t / E.b 0 t),
      abs_add_le (if s ≤ E.g t then (E.a t / E.b 0 t) * deriv z (E.g t) else 0)
        (E.b 0 t * (z (h_tilde t) - z (E.h 0 t)) / E.b 0 t)]
  have h1 := mul_le_mul_of_nonneg_left hDz_le
    (add_nonneg (essSupNorm_nonneg (fun t => E.a t / E.b 0 t) (Ici tBase))
      (essSupNorm_nonneg d_plus (Ici tBase)))
  have h2 : (R_ab + R_d) * ((B * Z + F) / (1 - A)) + F / b₀ = q * Z + K * F := by
    simp only [q, K]; ring
  linarith

/-- Proposition 1: if at least one of conditions `(1.4)`, `(1.5)`, or `(1.6)` holds, then the
single-delay linear neutral equation is uniformly exponentially stable. -/
theorem proposition5_1 {E : NeutralEq 1} {tBase b₀ : ℝ}
    (hE : E.Admissible tBase) (hb₀ : 0 < b₀) (hb_ge : ∀ t ≥ tBase, b₀ ≤ E.b 0 t)
    (hcond :
      (essSupNorm (E.b 0) (Ici tBase) * E.τ 0 ≤ (Real.exp 1)⁻¹ ∧
        essSupNorm E.a (Ici tBase) +
          essSupNorm (E.b 0) (Ici tBase) *
            essSupNorm (fun t => E.a t / E.b 0 t) (Ici tBase) < 1) ∨
      (essSupNorm (fun t => E.a t / min (E.b 0 t) ((E.τ 0 * Real.exp 1)⁻¹)) (Ici tBase) *
          (essSupNorm (E.b 0) (Ici tBase) / (1 - essSupNorm E.a (Ici tBase))) +
        essSupNorm
          (fun t => (E.b 0 t - min (E.b 0 t) ((E.τ 0 * Real.exp 1)⁻¹)) /
            min (E.b 0 t) ((E.τ 0 * Real.exp 1)⁻¹))
          (Ici tBase) < 1) ∨
      (essSupNorm (E.b 0) (Ici tBase) *
          (essSupNorm (fun t => E.a t / E.b 0 t) (Ici tBase) +
            essSupNorm
              (fun t => max (t - E.h 0 t - (essSupNorm (E.b 0) (Ici tBase) * Real.exp 1)⁻¹) 0)
              (Ici tBase)) <
          1 - essSupNorm E.a (Ici tBase))) :
    IsUniformlyExpStable E tBase := by
  rcases hcond with ⟨hbτ, h1⟩ | h2 | h3
  · exact proposition5_1_a hE hb₀ hb_ge hbτ h1
  · exact proposition5_1_b hE hb₀ hb_ge h2
  · exact proposition5_1_c hE hb₀ hb_ge h3

/-- Non-vacuity witness for Proposition 1: a genuine linear neutral differential equation with
nonzero neutral coefficient `a(t) = 1/4` and strict delays `g(t) = h(t) = t - 1` satisfies
admissibility and all three stability conditions `(1.4)`, `(1.5)`, and `(1.6)` simultaneously. -/
theorem proposition5_1_hypotheses_inhabited :
    ∃ E : NeutralEq 1, ∃ tBase b₀ : ℝ,
      E.Admissible tBase ∧ (∃ t ≥ tBase, E.a t ≠ 0) ∧
      (∀ t ≥ tBase, E.g t < t) ∧ (∀ t ≥ tBase, E.h 0 t < t) ∧
      0 < b₀ ∧ (∀ t ≥ tBase, b₀ ≤ E.b 0 t) ∧
      (essSupNorm (E.b 0) (Ici tBase) * E.τ 0 ≤ (Real.exp 1)⁻¹ ∧
        essSupNorm E.a (Ici tBase) +
          essSupNorm (E.b 0) (Ici tBase) *
            essSupNorm (fun t => E.a t / E.b 0 t) (Ici tBase) < 1) ∧
      (essSupNorm (fun t => E.a t / min (E.b 0 t) ((E.τ 0 * Real.exp 1)⁻¹)) (Ici tBase) *
          (essSupNorm (E.b 0) (Ici tBase) / (1 - essSupNorm E.a (Ici tBase))) +
        essSupNorm
          (fun t => (E.b 0 t - min (E.b 0 t) ((E.τ 0 * Real.exp 1)⁻¹)) /
            min (E.b 0 t) ((E.τ 0 * Real.exp 1)⁻¹))
          (Ici tBase) < 1) ∧
      (essSupNorm (E.b 0) (Ici tBase) *
          (essSupNorm (fun t => E.a t / E.b 0 t) (Ici tBase) +
            essSupNorm
              (fun t => max (t - E.h 0 t - (essSupNorm (E.b 0) (Ici tBase) * Real.exp 1)⁻¹) 0)
              (Ici tBase)) <
          1 - essSupNorm E.a (Ici tBase)) := by
  let E : NeutralEq 1 :=
    { a := fun _ => (1 / 4 : ℝ), b := fun _ _ => (1 / 4 : ℝ),
      g := fun t => t - 1, h := fun _ t => t - 1, σ := 1, τ := fun _ => 1 }
  have hvol : volume (Ici (0 : ℝ)) ≠ 0 := by rw [Real.volume_Ici]; exact ENNReal.top_ne_zero
  have hna : essSupNorm E.a (Ici 0) = 1 / 4 := by
    rw [show E.a = fun _ => (1 / 4 : ℝ) from rfl, essSupNorm_const _ hvol]; norm_num
  have hnb : essSupNorm (E.b 0) (Ici 0) = 1 / 4 := hna
  have hnab : essSupNorm (fun t => E.a t / E.b 0 t) (Ici 0) = 1 := by
    rw [show (fun t => E.a t / E.b 0 t) = fun _ => (1 : ℝ) by ext; simp [E],
      essSupNorm_const _ hvol]; norm_num
  have h4_le : (1 / 4 : ℝ) ≤ (Real.exp 1)⁻¹ := by
    rw [one_div]
    exact (inv_le_inv₀ (by norm_num) (Real.exp_pos 1)).mpr (by linarith [Real.exp_one_lt_d9])
  have hE : E.Admissible 0 :=
    { meas_a := measurable_const, meas_b := fun _ => measurable_const,
      meas_g := (measurable_id.sub measurable_const).nullMeasurable,
      meas_h := fun _ => (measurable_id.sub measurable_const).nullMeasurable,
      bdd_a := essBoundedOn_of_ae_le (C := 1 / 4) (Eventually.of_forall fun _ => by norm_num [E]),
      norm_a_lt_one := by rw [hna]; norm_num,
      bdd_b := fun _ => essBoundedOn_of_ae_le (C := 1 / 4)
        (Eventually.of_forall fun _ => by norm_num [E]),
      qmp_g := (measurePreserving_sub_right volume (1 : ℝ)).quasiMeasurePreserving.mono_left
        (Measure.absolutelyContinuous_of_le Measure.restrict_le_self),
      σ_pos := zero_lt_one, τ_pos := fun _ => zero_lt_one,
      g_bounds := fun t _ => by dsimp only [E]; constructor <;> linarith,
      h_bounds := fun _ t _ => by dsimp only [E]; constructor <;> linarith }
  have hb₁ : ∀ t : ℝ, min (E.b 0 t) ((E.τ 0 * Real.exp 1)⁻¹) = 1 / 4 := fun _ => by
    dsimp only [E]; rw [one_mul]; exact min_eq_left h4_le
  refine ⟨E, 0, 1 / 4, hE, ⟨0, le_rfl, by norm_num [E]⟩,
    fun t _ => by dsimp only [E]; linarith, fun t _ => by dsimp only [E]; linarith,
    by norm_num, fun _ _ => le_rfl,
    ⟨by rw [hnb]; simpa [E] using h4_le, by simp only [hna, hnb, hnab]; norm_num⟩, ?_, ?_⟩
  · rw [show (fun t => E.a t / min (E.b 0 t) ((E.τ 0 * Real.exp 1)⁻¹)) = fun _ => (1 : ℝ) by
        ext t; rw [hb₁ t]; norm_num [E],
      show (fun t => (E.b 0 t - min (E.b 0 t) ((E.τ 0 * Real.exp 1)⁻¹)) /
        min (E.b 0 t) ((E.τ 0 * Real.exp 1)⁻¹)) = fun _ => (0 : ℝ) by
        ext t; rw [hb₁ t]; norm_num [E],
      essSupNorm_const _ hvol, essSupNorm_fun_zero, hna]; norm_num
  · have hgt1 : (1 : ℝ) ≤ (1 / 4 * Real.exp 1)⁻¹ := by
      rw [le_inv_comm₀ zero_lt_one (by positivity), inv_one]; linarith [Real.exp_one_lt_d9]
    rw [hna, hnab,
      show (fun t => max (t - E.h 0 t - (1 / 4 * Real.exp 1)⁻¹) 0) = fun _ => (0 : ℝ) by
        ext t; dsimp only [E]; exact max_eq_right (by linarith), essSupNorm_fun_zero]; norm_num

end Papers.arxiv_2012_11491
