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
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Auxiliary Fundamental Solution Bound (Lemma 1)

This module proves the derivative essential-supremum estimate `(2.9)` (`aux_deriv_essSupNorm_le`),
Lemma 1 (`lemma3_1`) bounding the fundamental solution of the auxiliary neutral equation `(2.7)`
with rigorous handling of the jump discontinuity at `t = s`, and a non-vacuity witness
(`lemma3_1_hypotheses_inhabited`). All results depend only on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2012_11491

open MeasureTheory Set Filter
open scoped Topology ENNReal

/-! ### Continuity and essential supremum helpers -/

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
      exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hur))
        (measure_mono hsub)
    · have hueq : u = b := le_antisymm hu.2 (not_lt.mp hub)
      have hlb : max a (b - δ) < b := max_lt hab (by linarith)
      have hsub : Ioo (max a (b - δ)) b ⊆ {x | M < |f x|} ∩ Icc a b := fun x hx => by
        have hIcc : x ∈ Icc a b := ⟨(le_max_left _ _).trans hx.1.le, hx.2.le⟩
        refine ⟨hball ?_ hIcc, hIcc⟩
        rw [hueq, Real.dist_eq, abs_of_neg (sub_neg.mpr hx.2)]
        linarith [hx.1, le_max_right a (b - δ)]
      exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlb))
        (measure_mono hsub)
  have hzero : volume.restrict (Icc a b) {x | M < |f x|} = 0 := by
    have : {x | M < |f x|} = {x | ¬(|f x| ≤ M)} := by ext x; simp [not_le]
    rw [this]
    exact ae_iff.mp (ae_abs_le_essSupNorm (essBoundedOn_of_continuousOn_Icc hf))
  exact hpos_meas.ne' hzero

private lemma aux_y_abs_le_essSupNorm {m : ℕ} {A : AuxNeutralEq m} {t₀ s t₁ : ℝ} {y : ℝ → ℝ}
    (hA : A.Admissible t₀) (hs : t₀ ≤ s) (hst₁ : s < t₁)
    (hy : IsAuxFundamentalSol A s y) :
    (∀ u ∈ Icc s t₁, |y u| ≤ essSupNorm y (Icc s t₁)) ∧
    (∀ k : Fin (m + 1), ∀ u ∈ Icc s t₁, |y (A.h k u)| ≤ essSupNorm y (Icc s t₁)) := by
  obtain ⟨hy_ac, _, hy_zero, _, _⟩ := (isAuxFundamentalSol_iff A s y).mp hy
  have h1 : ∀ u ∈ Icc s t₁, |y u| ≤ essSupNorm y (Icc s t₁) := fun u hu =>
    abs_le_essSupNorm_of_continuousOn hst₁ (hy_ac.continuousOn.mono Icc_subset_Ici_self) hu
  refine ⟨h1, fun k u hu => ?_⟩
  by_cases hlt : A.h k u < s
  · rw [hy_zero _ hlt, abs_zero]; exact essSupNorm_nonneg _ _
  · exact h1 (A.h k u) ⟨not_lt.mp hlt,
      (by linarith [(hA.h_bounds k u (hs.trans hu.1)).1] : A.h k u ≤ u).trans hu.2⟩

/-! ### Derivative essential-supremum estimate `(2.9)` -/

/-- Derivative bound `(2.9)`: for any fundamental solution `y` of the auxiliary equation `(2.7)`
starting at `s ≥ t₀`, the essential supremum of `y'` on `[s, t₁]` is controlled by that of `y`. -/
theorem aux_deriv_essSupNorm_le {m : ℕ} {A : AuxNeutralEq m} {t₀ s t₁ : ℝ} {y : ℝ → ℝ}
    (hA : A.Admissible t₀) (hs : t₀ ≤ s) (hst₁ : s ≤ t₁)
    (hy : IsAuxFundamentalSol A s y) :
    essSupNorm (deriv y) (Icc s t₁) ≤
      ((essSupNorm A.c (Ici t₀) + ∑ k : Fin (m + 1), essSupNorm (A.d k) (Ici t₀)) /
        (1 - essSupNorm A.a₀ (Ici t₀))) * essSupNorm y (Icc s t₁) := by
  obtain ⟨_, hy_deriv_bdd, _, _, hy_eq⟩ := (isAuxFundamentalSol_iff A s y).mp hy
  have hden_pos : 0 < 1 - essSupNorm A.a₀ (Ici t₀) := sub_pos.mpr hA.norm_a₀_lt_one
  have hnum_nonneg : 0 ≤ essSupNorm A.c (Ici t₀) +
      ∑ k : Fin (m + 1), essSupNorm (A.d k) (Ici t₀) :=
    add_nonneg (essSupNorm_nonneg _ _) (Finset.sum_nonneg fun _ _ => essSupNorm_nonneg _ _)
  rcases eq_or_lt_of_le hst₁ with rfl | hlt
  · have hzero : essSupNorm (deriv y) (Icc s s) = 0 := by simp [essSupNorm_def]
    rw [hzero]
    exact mul_nonneg (div_nonneg hnum_nonneg hden_pos.le) (essSupNorm_nonneg _ _)
  · set aNorm := essSupNorm A.a₀ (Ici t₀)
    set cNorm := essSupNorm A.c (Ici t₀)
    set dSum := ∑ k : Fin (m + 1), essSupNorm (A.d k) (Ici t₀)
    set Y := essSupNorm y (Icc s t₁)
    set D := essSupNorm (deriv y) (Icc s t₁)
    have hsub_t0 : Icc s t₁ ⊆ Ici t₀ := Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs)
    have hac_t0 : volume.restrict (Icc s t₁) ≪ volume.restrict (Ici t₀) :=
      Measure.absolutelyContinuous_of_le (Measure.restrict_mono hsub_t0 le_rfl)
    have hqmp : QuasiMeasurePreserving A.g (volume.restrict (Icc s t₁)) volume :=
      QuasiMeasurePreserving.mono_left hA.qmp_g hac_t0
    have hae_d : ∀ᵐ t ∂volume.restrict (Icc s t₁),
        ∀ k : Fin (m + 1), |A.d k t| ≤ essSupNorm (A.d k) (Ici t₀) :=
      ae_all_iff.mpr fun k =>
        ae_mono (Measure.restrict_mono hsub_t0 le_rfl) (ae_abs_le_essSupNorm (hA.bdd_d k))
    obtain ⟨hy_bdd, hyh_bdd⟩ := aux_y_abs_le_essSupNorm hA hs hlt hy
    have hD_le : D ≤ aNorm * D + (cNorm + dSum) * Y := by
      refine essSupNorm_le_of_ae_le
        (add_nonneg (mul_nonneg (essSupNorm_nonneg _ _) (essSupNorm_nonneg _ _))
          (mul_nonneg hnum_nonneg (essSupNorm_nonneg _ _))) ?_
      filter_upwards [ae_mono (Measure.restrict_mono Icc_subset_Ici_self le_rfl) hy_eq,
        ae_mono (Measure.restrict_mono hsub_t0 le_rfl) (ae_abs_le_essSupNorm hA.bdd_a₀),
        ae_mono (Measure.restrict_mono hsub_t0 le_rfl) (ae_abs_le_essSupNorm hA.bdd_c),
        hae_d,
        ae_comp_of_qmp hqmp measurableSet_Icc (ae_abs_le_essSupNorm (hy_deriv_bdd t₁ hst₁)),
        ae_restrict_mem measurableSet_Icc] with t hteq hta0 htc htd htdg htmem
      have hderiv_eq : deriv y t =
          (if s ≤ A.g t then A.a₀ t * deriv y (A.g t) else 0) +
            (A.c t * y t - ∑ k : Fin (m + 1), A.d k t * y (A.h k t)) := by linarith
      have hneut : |if s ≤ A.g t then A.a₀ t * deriv y (A.g t) else 0| ≤ aNorm * D := by
        split_ifs with hge
        · have hgmem : A.g t ∈ Icc s t₁ :=
            ⟨hge, (by linarith [(hA.g_bounds t (hs.trans htmem.1)).1] : A.g t ≤ t).trans htmem.2⟩
          rw [abs_mul]
          exact mul_le_mul hta0 (htdg hgmem) (abs_nonneg _) (essSupNorm_nonneg _ _)
        · rw [abs_zero]; exact mul_nonneg (essSupNorm_nonneg _ _) (essSupNorm_nonneg _ _)
      have hct : |A.c t * y t| ≤ cNorm * Y := by
        rw [abs_mul]; exact mul_le_mul htc (hy_bdd t htmem) (abs_nonneg _) (essSupNorm_nonneg _ _)
      have hsum : |∑ k : Fin (m + 1), A.d k t * y (A.h k t)| ≤ dSum * Y :=
        (Finset.abs_sum_le_sum_abs _ _).trans <|
          (Finset.sum_le_sum fun k _ => by
            rw [abs_mul]
            exact mul_le_mul (htd k) (hyh_bdd k t htmem) (abs_nonneg _) (essSupNorm_nonneg _ _))
            |>.trans_eq (Finset.sum_mul _ _ _).symm
      calc |deriv y t|
          ≤ |if s ≤ A.g t then A.a₀ t * deriv y (A.g t) else 0| +
              |A.c t * y t - ∑ k : Fin (m + 1), A.d k t * y (A.h k t)| := by
            rw [hderiv_eq]; exact abs_add_le _ _
        _ ≤ |if s ≤ A.g t then A.a₀ t * deriv y (A.g t) else 0| +
              (|A.c t * y t| + |∑ k : Fin (m + 1), A.d k t * y (A.h k t)|) := by
            gcongr; exact abs_sub _ _
        _ ≤ aNorm * D + (cNorm + dSum) * Y := by linarith
    have hmul : (1 - aNorm) * D ≤ (cNorm + dSum) * Y := by linarith
    calc D = ((1 - aNorm) * D) / (1 - aNorm) := by field_simp
      _ ≤ ((cNorm + dSum) * Y) / (1 - aNorm) := div_le_div_of_nonneg_right hmul hden_pos.le
      _ = ((cNorm + dSum) / (1 - aNorm)) * Y := by ring

/-! ### Measurability, integrability, and variation-of-constants helpers -/

private lemma measurable_aux_sol {m : ℕ} {A : AuxNeutralEq m} {s : ℝ} {y : ℝ → ℝ}
    (hy : IsAuxFundamentalSol A s y) : Measurable y := by
  obtain ⟨hy_ac, _, hy_zero, _, _⟩ := (isAuxFundamentalSol_iff A s y).mp hy
  have hy_eq : y = Set.piecewise (Ici s) y (fun _ => (0 : ℝ)) := by
    ext t; by_cases ht : s ≤ t
    · simp only [Set.piecewise, mem_Ici, ht, ↓reduceIte]
    · simp only [Set.piecewise, mem_Ici, ht, ↓reduceIte]
      exact hy_zero t (not_le.mp ht)
  rw [hy_eq]
  intro U hU
  rw [Set.piecewise_preimage]
  have h1 : MeasurableSet (Ici s ∩ y ⁻¹' U) := by
    have hval : Subtype.val '' ((fun x : Ici s => y x) ⁻¹' U) = Ici s ∩ y ⁻¹' U := by
      ext x; simp [and_comm]
    rw [← hval]
    exact (MeasurableEmbedding.subtype_coe measurableSet_Ici).measurableSet_image.mpr
      ((continuousOn_iff_continuous_domRestrict.mp hy_ac.continuousOn).measurable hU)
  rw [Set.ite, inter_comm (y ⁻¹' U) (Ici s)]
  exact h1.union ((measurable_const hU).diff measurableSet_Ici)

private lemma integrableOn_of_ae_abs_le {f : ℝ → ℝ} {S : Set ℝ} {C : ℝ}
    (hS : volume S < ⊤) (hf : AEStronglyMeasurable f (volume.restrict S))
    (hbdd : ∀ᵐ ξ ∂volume.restrict S, |f ξ| ≤ C) : IntegrableOn f S volume := by
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa [Measure.restrict_apply_univ] using hS⟩
  refine Integrable.of_bound hf C ?_
  filter_upwards [hbdd] with ξ hξ
  simpa only [Real.norm_eq_abs] using hξ

private lemma intervalIntegrable_of_ae_abs_le {f : ℝ → ℝ} {a b C : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (uIoc a b)))
    (hbdd : ∀ᵐ ξ ∂volume.restrict (uIoc a b), |f ξ| ≤ C) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  exact integrableOn_of_ae_abs_le (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_lt_top) hf hbdd

private lemma integral_exp_primitive_mul_eq {q : ℝ → ℝ} {s u : ℝ}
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

/-- Variation-of-constants identity on `[s, u]` for a fundamental solution `y` of `(3.1)`. -/
private lemma aux_variation_of_constants {m : ℕ} {A : AuxNeutralEq m} {s u : ℝ} {y : ℝ → ℝ}
    (hsu : s ≤ u) (hy : IsAuxFundamentalSol A s y)
    (hq_int : IntervalIntegrable (fun ξ => A.totalD ξ - A.c ξ) volume s u)
    (hneut_int : IntervalIntegrable
      (fun ξ => Real.exp (∫ r in u..ξ, (A.totalD r - A.c r)) *
        (if s ≤ A.g ξ then A.a₀ ξ * deriv y (A.g ξ) else 0)) volume s u)
    (hdel_int : ∀ k : Fin (m + 1), IntervalIntegrable
      (fun ξ => Real.exp (∫ r in u..ξ, (A.totalD r - A.c r)) *
        A.d k ξ * (y ξ - y (A.h k ξ))) volume s u) :
    y u = Real.exp (∫ r in u..s, (A.totalD r - A.c r)) +
      (∫ ξ in s..u, Real.exp (∫ r in u..ξ, (A.totalD r - A.c r)) *
        (if s ≤ A.g ξ then A.a₀ ξ * deriv y (A.g ξ) else 0)) +
      ∑ k : Fin (m + 1), ∫ ξ in s..u,
        Real.exp (∫ r in u..ξ, (A.totalD r - A.c r)) * A.d k ξ * (y ξ - y (A.h k ξ)) := by
  obtain ⟨hy_ac, _, _, hy_one, hy_eq⟩ := (isAuxFundamentalSol_iff A s y).mp hy
  let q : ℝ → ℝ := fun ξ => A.totalD ξ - A.c ξ
  let P : ℝ → ℝ := fun ξ => ∫ r in u..ξ, q r
  let E : ℝ → ℝ := fun ξ => Real.exp (P ξ)
  have hE_ac : AbsolutelyContinuousOnInterval E s u :=
    (hq_int.absolutelyContinuousOnInterval_intervalIntegral right_mem_uIcc).comp_of_contDiffAt
      (fun _ _ => Real.contDiff_exp.contDiffAt)
  have hEy_ac : AbsolutelyContinuousOnInterval (fun ξ => E ξ * y ξ) s u :=
    hE_ac.mul (hy_ac.absolutelyContinuousOnInterval le_rfl hsu)
  have hP_deriv : ∀ᵐ ξ, ξ ∈ uIoc s u → HasDerivAt P (q ξ) ξ := by
    filter_upwards [hq_int.ae_hasDerivAt_integral] with ξ hξ hmem
    exact hξ (Ioc_subset_Icc_self hmem) u right_mem_uIcc
  have hEy_deriv : ∀ᵐ ξ, ξ ∈ uIoc s u →
      HasDerivAt (fun r => E r * y r)
        (E ξ * (if s ≤ A.g ξ then A.a₀ ξ * deriv y (A.g ξ) else 0) +
          ∑ k : Fin (m + 1), E ξ * A.d k ξ * (y ξ - y (A.h k ξ))) ξ := by
    filter_upwards [hP_deriv, (ae_restrict_iff' measurableSet_Ici).mp hy_ac.ae_differentiableAt,
      (ae_restrict_iff' measurableSet_Ici).mp hy_eq] with ξ hPξ hyD hyEq hmem
    have hIci : ξ ∈ Ici s := ((uIoc_of_le hsu ▸ hmem) : ξ ∈ Ioc s u).1.le
    have hmul : HasDerivAt (fun r => E r * y r) (E ξ * q ξ * y ξ + E ξ * deriv y ξ) ξ :=
      (hPξ hmem).exp.mul (hyD hIci).hasDerivAt
    have hval : E ξ * q ξ * y ξ + E ξ * deriv y ξ =
        E ξ * (if s ≤ A.g ξ then A.a₀ ξ * deriv y (A.g ξ) else 0) +
          ∑ k : Fin (m + 1), E ξ * A.d k ξ * (y ξ - y (A.h k ξ)) := by
      have hsum_eq : ∑ k : Fin (m + 1), E ξ * A.d k ξ * (y ξ - y (A.h k ξ)) =
          E ξ * ((∑ k : Fin (m + 1), A.d k ξ) * y ξ -
            ∑ k : Fin (m + 1), A.d k ξ * y (A.h k ξ)) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hsum_eq]
      have hq_def : q ξ = (∑ k : Fin (m + 1), A.d k ξ) - A.c ξ := by
        simp only [q, AuxNeutralEq.totalD_apply]
      rw [hq_def]
      linarith [congrArg (E ξ * ·) (hyEq hIci)]
    rwa [hval] at hmul
  have hftc := hEy_ac.integral_eq_sub_of_ae_hasDerivAt hEy_deriv
  have hsum_pair : ∀ (S : Finset (Fin (m + 1))),
      IntervalIntegrable (fun ξ => ∑ k ∈ S, E ξ * A.d k ξ * (y ξ - y (A.h k ξ))) volume s u ∧
      (∫ ξ in s..u, ∑ k ∈ S, E ξ * A.d k ξ * (y ξ - y (A.h k ξ))) =
        ∑ k ∈ S, ∫ ξ in s..u, E ξ * A.d k ξ * (y ξ - y (A.h k ξ)) := by
    classical
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨by simp, by simp⟩
    | insert a S ha ih =>
      have h1 : IntervalIntegrable
          (fun ξ => E ξ * A.d a ξ * (y ξ - y (A.h a ξ)) +
            ∑ k ∈ S, E ξ * A.d k ξ * (y ξ - y (A.h k ξ))) volume s u :=
        (hdel_int a).add ih.1
      refine ⟨by simpa [Finset.sum_insert ha] using h1, ?_⟩
      simp_rw [Finset.sum_insert ha]
      rw [intervalIntegral.integral_add (hdel_int a) ih.1, ih.2]
  have hsum_int := (hsum_pair Finset.univ).1
  have hsum_eq := (hsum_pair Finset.univ).2
  rw [intervalIntegral.integral_add hneut_int hsum_int, hsum_eq] at hftc
  have hEu : E u = 1 := by simp [E, P]
  simp only [hEu, hy_one, one_mul, mul_one] at hftc
  linarith

/-! ### Key exponential weight inequality for the jump region `A_k` -/

private lemma key_jump_weight_bound {q : ℝ → ℝ} {s u τ M : ℝ} {A_k : Set ℝ}
    (hsu : s ≤ u) (hτ : 0 ≤ τ) (hM : 0 ≤ M)
    (hAk_meas : MeasurableSet A_k)
    (hAk_sub : A_k ⊆ Icc s (min u (s + τ)))
    (hq_int : IntervalIntegrable q volume s u)
    (hq_bounds : ∀ᵐ ξ ∂volume.restrict (Icc s u), 0 ≤ q ξ ∧ q ξ ≤ M) :
    (∫ ξ in A_k, Real.exp (∫ r in u..ξ, q r) * q ξ) ≤
      (Real.exp (∫ r in u..s, q r) + ∫ ξ in A_k, Real.exp (∫ r in u..ξ, q r) * q ξ) *
        (M * τ) := by
  let E : ℝ → ℝ := fun ξ => Real.exp (∫ r in u..ξ, q r)
  set wA := ∫ ξ in A_k, E ξ * q ξ
  have hsk_le_u : min u (s + τ) ≤ u := min_le_left _ _
  have hs_le_sk : s ≤ min u (s + τ) := le_min hsu (by linarith)
  have hAk_sub_Icc : A_k ⊆ Icc s u := hAk_sub.trans (Icc_subset_Icc_right hsk_le_u)
  have hwA_nonneg : 0 ≤ wA := by
    refine setIntegral_nonneg_of_ae_restrict ?_
    filter_upwards [ae_mono (Measure.restrict_mono hAk_sub_Icc le_rfl) hq_bounds] with ξ hξ
    exact mul_nonneg (Real.exp_pos _).le hξ.1
  by_cases hMτ : 1 ≤ M * τ
  · have hEs_nonneg : 0 ≤ E s := (Real.exp_pos _).le
    change wA ≤ (E s + wA) * (M * τ)
    nlinarith
  · push Not at hMτ
    set s_k := min u (s + τ)
    have hsk_mem : s_k ∈ uIcc s u := by simp [uIcc_of_le hsu, hs_le_sk, hsk_le_u]
    have hq_sk_u : IntervalIntegrable q volume s_k u :=
      hq_int.mono_set (uIcc_subset_uIcc hsk_mem right_mem_uIcc)
    have hq_s_sk : IntervalIntegrable q volume s s_k :=
      hq_int.mono_set (uIcc_subset_uIcc left_mem_uIcc hsk_mem)
    set Q₂ := ∫ r in s_k..u, q r
    let P₁ : ℝ → ℝ := fun ξ => ∫ r in s_k..ξ, q r
    set x := ∫ r in s..s_k, q r
    set z := ∫ ξ in A_k, Real.exp (P₁ ξ) * q ξ
    have hE_split : ∀ ξ ∈ Icc s s_k, E ξ = Real.exp (-Q₂) * Real.exp (P₁ ξ) := fun ξ hξ => by
      have hq_sk_ξ : IntervalIntegrable q volume s_k ξ :=
        hq_s_sk.mono_set (uIcc_subset_uIcc right_mem_uIcc
          (by simp [uIcc_of_le hs_le_sk, hξ.1, hξ.2]))
      have hadd := intervalIntegral.integral_add_adjacent_intervals hq_sk_u.symm hq_sk_ξ
      simp only [E, ← hadd, Real.exp_add]
      rw [intervalIntegral.integral_symm s_k u]
    have hwA_eq : wA = Real.exp (-Q₂) * z := by
      calc wA = ∫ ξ in A_k, Real.exp (-Q₂) * (Real.exp (P₁ ξ) * q ξ) :=
            setIntegral_congr_fun hAk_meas fun ξ hξ => by rw [hE_split ξ (hAk_sub hξ), mul_assoc]
        _ = Real.exp (-Q₂) * z := integral_const_mul _ _
    have hEs_eq : E s = Real.exp (-Q₂) * Real.exp (-x) := by
      rw [hE_split s ⟨le_rfl, hs_le_sk⟩]
      congr 2; exact intervalIntegral.integral_symm s s_k
    have hx_nonneg : 0 ≤ x := by
      change 0 ≤ ∫ r in s..s_k, q r
      rw [intervalIntegral.integral_of_le hs_le_sk]
      refine setIntegral_nonneg_of_ae_restrict ?_
      have hsub : Ioc s s_k ⊆ Icc s u := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hsk_le_u)
      filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hq_bounds] with ξ hξ
      exact hξ.1
    have hx_le : x ≤ M * τ := by
      have hx_le' : x ≤ ∫ _ in s..s_k, M := by
        refine intervalIntegral.integral_mono_ae_restrict hs_le_sk hq_s_sk
          intervalIntegrable_const ?_
        have hsub : Icc s s_k ⊆ Icc s u := Icc_subset_Icc_right hsk_le_u
        filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hq_bounds] with ξ hξ
        exact hξ.2
      rw [intervalIntegral.integral_const, smul_eq_mul] at hx_le'
      calc x ≤ M * (s_k - s) := by linarith
        _ ≤ M * τ := mul_le_mul_of_nonneg_left (by linarith [min_le_right u (s + τ)]) hM
    have hP1_cont : ContinuousOn P₁ (Icc s s_k) := by
      simpa [uIcc_of_le hs_le_sk] using
        (hq_s_sk.absolutelyContinuousOnInterval_intervalIntegral right_mem_uIcc).continuousOn
    have hexp_int : IntegrableOn (fun ξ => Real.exp (P₁ ξ) * q ξ) (Icc s s_k) volume := by
      have hq_Icc : IntegrableOn q (Icc s s_k) volume :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hs_le_sk).mp hq_s_sk
      obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (Real.continuous_exp.comp_continuousOn hP1_cont)
      refine integrableOn_of_ae_abs_le (C := max C₁ 0 * M)
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
        (((Real.continuous_exp.comp_continuousOn hP1_cont).aestronglyMeasurable
          measurableSet_Icc).mul hq_Icc.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_mono (Measure.restrict_mono (Icc_subset_Icc_right hsk_le_u) le_rfl) hq_bounds] with
        ξ hξ hqξ
      rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hqξ.1]
      have hE1 : Real.exp (P₁ ξ) ≤ max C₁ 0 := by
        have h := hC₁ ξ hξ
        simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h
        exact h.trans (le_max_left _ _)
      exact mul_le_mul hE1 hqξ.2 hqξ.1 (le_max_right _ _)
    have hz_le : z ≤ 1 - Real.exp (-x) := by
      have hmono : z ≤ ∫ ξ in Icc s s_k, Real.exp (P₁ ξ) * q ξ := by
        refine setIntegral_mono_set hexp_int ?_ hAk_sub.eventuallySubset
        filter_upwards [ae_mono (Measure.restrict_mono (Icc_subset_Icc_right hsk_le_u) le_rfl)
          hq_bounds] with ξ hξ
        exact mul_nonneg (Real.exp_pos _).le hξ.1
      have heval : ∫ ξ in Icc s s_k, Real.exp (P₁ ξ) * q ξ = 1 - Real.exp (-x) := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs_le_sk]
        have h := integral_exp_primitive_mul_eq hq_s_sk
        rw [intervalIntegral.integral_symm s s_k] at h
        exact h
      exact hmono.trans_eq heval
    have hexp_ineq : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have h1_sub_exp : 0 ≤ 1 - Real.exp (-x) := by
      linarith [Real.exp_le_exp.mpr (show -x ≤ 0 by linarith), Real.exp_zero]
    have hcore : z ≤ (Real.exp (-x) + z) * (M * τ) := by
      have h1 : z * (1 - M * τ) ≤ (1 - Real.exp (-x)) * (1 - M * τ) :=
        mul_le_mul_of_nonneg_right hz_le (by linarith)
      have h2 : (1 - Real.exp (-x)) * (1 - M * τ) ≤ (1 - Real.exp (-x)) * (1 - x) :=
        mul_le_mul_of_nonneg_left (by linarith) h1_sub_exp
      have h3 : (1 - Real.exp (-x)) * (1 - x) ≤ x * Real.exp (-x) := by nlinarith
      have h4 : x * Real.exp (-x) ≤ (M * τ) * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right hx_le (Real.exp_pos _).le
      nlinarith
    change wA ≤ (E s + wA) * (M * τ)
    rw [hwA_eq, hEs_eq, ← mul_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left hcore (Real.exp_pos _).le

/-! ### Main Theorem: Lemma 1 -/

/-- Lemma 1: Under the standing admissibility assumptions for `(3.1)`, if `d(t) - c(t) ≥ α₀ > 0`
almost everywhere on `[t₀, ∞)` and the contraction constant `K₀ < 1`, then every fundamental
solution `y = Y(·, s)` (`s ≥ t₀`) satisfies `|y(t)| ≤ (1 - K₀)⁻¹` for all `t ≥ s`. -/
theorem lemma3_1 {m : ℕ} {A : AuxNeutralEq m} {t₀ α₀ s t : ℝ} {y : ℝ → ℝ}
    (hA : A.Admissible t₀) (hα₀ : 0 < α₀)
    (hα : ∀ᵐ ξ ∂volume.restrict (Ici t₀), α₀ ≤ A.totalD ξ - A.c ξ)
    (hK0 : A.K0 t₀ < 1) (hs : t₀ ≤ s)
    (hy : IsAuxFundamentalSol A s y) (ht : s ≤ t) :
    |y t| ≤ (1 - A.K0 t₀)⁻¹ := by
  obtain ⟨hy_ac, hy_deriv_bdd, hy_zero, hy_one, _⟩ := (isAuxFundamentalSol_iff A s y).mp hy
  have hden_pos : 0 < 1 - essSupNorm A.a₀ (Ici t₀) := sub_pos.mpr hA.norm_a₀_lt_one
  set C₀ := essSupNorm A.c (Ici t₀) + ∑ k : Fin (m + 1), essSupNorm (A.d k) (Ici t₀)
  set M := C₀ / (1 - essSupNorm A.a₀ (Ici t₀))
  have hC₀_nonneg : 0 ≤ C₀ :=
    add_nonneg (essSupNorm_nonneg _ _) (Finset.sum_nonneg fun _ _ => essSupNorm_nonneg _ _)
  have hM_nonneg : 0 ≤ M := div_nonneg hC₀_nonneg hden_pos.le
  have hC₀_le_M : C₀ ≤ M := by
    rw [le_div_iff₀ hden_pos]; nlinarith [essSupNorm_nonneg A.a₀ (Ici t₀)]
  have hK0_nonneg : 0 ≤ A.K0 t₀ := by
    rw [AuxNeutralEq.K0_def]
    exact mul_nonneg hM_nonneg (add_nonneg (essSupNorm_nonneg _ _)
      (Finset.sum_nonneg fun k _ => mul_nonneg (hA.τ_nonneg k) (essSupNorm_nonneg _ _)))
  have h1K0_pos : 0 < 1 - A.K0 t₀ := sub_pos.mpr hK0
  rcases eq_or_lt_of_le ht with rfl | hst
  · rw [hy_one, abs_one]
    exact (one_le_inv₀ h1K0_pos).mpr (by linarith)
  · set q : ℝ → ℝ := fun ξ => A.totalD ξ - A.c ξ
    set Y := essSupNorm y (Icc s t)
    set aQ := essSupNorm (fun ξ => A.a₀ ξ / q ξ) (Ici t₀)
    set dQ : Fin (m + 1) → ℝ := fun k => essSupNorm (fun ξ => A.d k ξ / q ξ) (Ici t₀)
    have hY_nonneg : 0 ≤ Y := essSupNorm_nonneg _ _
    have hq_meas : NullMeasurable q (volume.restrict (Ici t₀)) := by
      have hq_eq : q = fun ξ => (∑ k : Fin (m + 1), A.d k ξ) - A.c ξ := by
        ext ξ; simp only [q, AuxNeutralEq.totalD_apply]
      rw [hq_eq]
      exact ((nullMeasurable_finset_sum Finset.univ fun k _ => hA.meas_d k).aemeasurable.sub
        hA.meas_c.aemeasurable).nullMeasurable
    have hae_q_le : ∀ᵐ ξ ∂volume.restrict (Ici t₀), |q ξ| ≤ C₀ := by
      have hae_d : ∀ᵐ ξ ∂volume.restrict (Ici t₀),
          ∀ k : Fin (m + 1), |A.d k ξ| ≤ essSupNorm (A.d k) (Ici t₀) :=
        ae_all_iff.mpr fun k => ae_abs_le_essSupNorm (hA.bdd_d k)
      filter_upwards [ae_abs_le_essSupNorm hA.bdd_c, hae_d] with ξ hc hd
      have htd : |A.totalD ξ| ≤ ∑ k : Fin (m + 1), essSupNorm (A.d k) (Ici t₀) := by
        rw [AuxNeutralEq.totalD_apply]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => hd k)
      exact (abs_sub _ _).trans (by linarith)
    have hae_q_bounds : ∀ᵐ ξ ∂volume.restrict (Ici t₀), α₀ ≤ q ξ ∧ q ξ ≤ M := by
      filter_upwards [hα, hae_q_le] with ξ h1 h2
      exact ⟨h1, (le_abs_self _).trans (h2.trans hC₀_le_M)⟩
    have haQ_bdd : EssBoundedOn (fun ξ => A.a₀ ξ / q ξ) (Ici t₀) := by
      refine essBoundedOn_of_ae_le (C := essSupNorm A.a₀ (Ici t₀) / α₀) ?_
      filter_upwards [ae_abs_le_essSupNorm hA.bdd_a₀, hα] with ξ ha hqξ
      rw [abs_div, abs_of_pos (hα₀.trans_le hqξ)]
      exact div_le_div₀ (essSupNorm_nonneg _ _) ha hα₀ hqξ
    have hdQ_bdd : ∀ k : Fin (m + 1), EssBoundedOn (fun ξ => A.d k ξ / q ξ) (Ici t₀) := fun k => by
      refine essBoundedOn_of_ae_le (C := essSupNorm (A.d k) (Ici t₀) / α₀) ?_
      filter_upwards [ae_abs_le_essSupNorm (hA.bdd_d k), hα] with ξ hd hqξ
      rw [abs_div, abs_of_pos (hα₀.trans_le hqξ)]
      exact div_le_div₀ (essSupNorm_nonneg _ _) hd hα₀ hqξ
    have hae_a0_div : ∀ᵐ ξ ∂volume.restrict (Ici t₀), |A.a₀ ξ| ≤ q ξ * aQ := by
      filter_upwards [ae_abs_le_essSupNorm haQ_bdd, hα] with ξ h1 hqξ
      have hqpos : 0 < q ξ := hα₀.trans_le hqξ
      rw [abs_div, abs_of_pos hqpos, div_le_iff₀ hqpos] at h1
      linarith [mul_comm (q ξ) aQ]
    have hae_dk_div : ∀ k : Fin (m + 1),
        ∀ᵐ ξ ∂volume.restrict (Ici t₀), |A.d k ξ| ≤ q ξ * dQ k := fun k => by
      filter_upwards [ae_abs_le_essSupNorm (hdQ_bdd k), hα] with ξ h1 hqξ
      have hqpos : 0 < q ξ := hα₀.trans_le hqξ
      rw [abs_div, abs_of_pos hqpos, div_le_iff₀ hqpos] at h1
      linarith [mul_comm (q ξ) (dQ k)]
    have hD_le : essSupNorm (deriv y) (Icc s t) ≤ M * Y :=
      aux_deriv_essSupNorm_le hA hs hst.le hy
    obtain ⟨hy_bdd, hyh_bdd⟩ := aux_y_abs_le_essSupNorm hA hs hst hy
    have hy_meas : Measurable y := measurable_aux_sol hy
    have hpointwise : ∀ u ∈ Icc s t, |y u| ≤ 1 + A.K0 t₀ * Y := fun u hu => by
      have hsu : s ≤ u := hu.1
      have hut : u ≤ t := hu.2
      have hsub_t0 : Icc s u ⊆ Ici t₀ := Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs)
      have hsub_st : Icc s u ⊆ Icc s t := Icc_subset_Icc_right hut
      have hsub_uIoc : uIoc s u ⊆ Icc s u := by rw [uIoc_of_le hsu]; exact Ioc_subset_Icc_self
      have hq_int : IntervalIntegrable q volume s u :=
        intervalIntegrable_of_ae_abs_le
          (hq_meas.aemeasurable.mono_ac (Measure.absolutelyContinuous_of_le
            (Measure.restrict_mono (hsub_uIoc.trans hsub_t0) le_rfl))).aestronglyMeasurable
          (ae_mono (Measure.restrict_mono (hsub_uIoc.trans hsub_t0) le_rfl) hae_q_le)
      let E : ℝ → ℝ := fun ξ => Real.exp (∫ r in u..ξ, q r)
      have hE_cont : ContinuousOn E (Icc s u) := by
        have hP := (hq_int.absolutelyContinuousOnInterval_intervalIntegral
          right_mem_uIcc).continuousOn
        rw [uIcc_of_le hsu] at hP
        exact Real.continuous_exp.comp_continuousOn hP
      have hE_le_one : ∀ ξ ∈ Icc s u, E ξ ≤ 1 := fun ξ hξ => by
        have hnonneg : 0 ≤ ∫ r in ξ..u, q r := by
          rw [intervalIntegral.integral_of_le hξ.2]
          refine setIntegral_nonneg_of_ae_restrict ?_
          have hsub : Ioc ξ u ⊆ Ici t₀ :=
            Ioc_subset_Icc_self.trans ((Icc_subset_Icc_left hξ.1).trans hsub_t0)
          filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hae_q_bounds] with r hr
          exact hα₀.le.trans hr.1
        have hle0 : (∫ r in u..ξ, q r) ≤ 0 := by
          rw [intervalIntegral.integral_symm ξ u]; linarith
        exact (Real.exp_le_exp.mpr hle0).trans_eq Real.exp_zero
      have hE_int_eq : ∫ ξ in s..u, E ξ * q ξ = 1 - E s := integral_exp_primitive_mul_eq hq_int
      have hEq_int : IntegrableOn (fun ξ => E ξ * q ξ) (Icc s u) volume := by
        refine integrableOn_of_ae_abs_le (C := M)
          (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
          ((hE_cont.aestronglyMeasurable measurableSet_Icc).mul
            (hq_meas.aemeasurable.mono_ac (Measure.absolutelyContinuous_of_le
              (Measure.restrict_mono hsub_t0 le_rfl))).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc,
          ae_mono (Measure.restrict_mono hsub_t0 le_rfl) hae_q_bounds] with ξ hξ hqξ
        rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (hα₀.trans_le hqξ.1)]
        exact (mul_le_mul (hE_le_one ξ hξ) hqξ.2 (hα₀.trans_le hqξ.1).le zero_le_one).trans_eq
          (one_mul M)
      have hqmp : QuasiMeasurePreserving A.g (volume.restrict (Icc s u)) volume :=
        QuasiMeasurePreserving.mono_left hA.qmp_g
          (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hsub_t0 le_rfl))
      have hae_dg : ∀ᵐ ξ ∂volume.restrict (Icc s u),
          A.g ξ ∈ Icc s t → |deriv y (A.g ξ)| ≤ M * Y := by
        filter_upwards [ae_comp_of_qmp hqmp measurableSet_Icc
          (ae_abs_le_essSupNorm (hy_deriv_bdd t hst.le))] with ξ hξ hmem
        exact (hξ hmem).trans hD_le
      have hneut_meas : AEStronglyMeasurable
          (fun ξ => if s ≤ A.g ξ then A.a₀ ξ * deriv y (A.g ξ) else 0)
          (volume.restrict (uIoc s u)) := by
        have ha₀_s : NullMeasurable A.a₀ (volume.restrict (Ici s)) :=
          nullMeasurable_restrict_mono (Ici_subset_Ici.mpr hs) hA.meas_a₀
        have hg_qmp_s : QuasiMeasurePreserving A.g (volume.restrict (Ici s)) volume :=
          hA.qmp_g.mono_left (Measure.absolutelyContinuous_of_le
            (Measure.restrict_mono (Ici_subset_Ici.mpr hs) le_rfl))
        have hnm : NullMeasurable (neutralShiftOp A.a₀ A.g s (deriv y))
            (volume.restrict (Ici s)) :=
          nullMeasurable_neutralShiftOp ha₀_s hg_qmp_s (measurable_deriv y).nullMeasurable
        have heq : neutralShiftOp A.a₀ A.g s (deriv y) =
            fun ξ => if s ≤ A.g ξ then A.a₀ ξ * deriv y (A.g ξ) else 0 :=
          funext fun ξ => neutralShiftOp_apply _ _ _ _ _
        rw [← heq]
        exact (hnm.aemeasurable.mono_ac (Measure.absolutelyContinuous_of_le
          (Measure.restrict_mono (hsub_uIoc.trans Icc_subset_Ici_self)
            le_rfl))).aestronglyMeasurable
      have hneut_ae_bound : ∀ᵐ ξ ∂volume.restrict (Icc s u),
          |E ξ * (if s ≤ A.g ξ then A.a₀ ξ * deriv y (A.g ξ) else 0)| ≤
            (E ξ * q ξ) * (aQ * M * Y) := by
        filter_upwards [ae_restrict_mem measurableSet_Icc,
          ae_mono (Measure.restrict_mono hsub_t0 le_rfl) hae_a0_div,
          ae_mono (Measure.restrict_mono hsub_t0 le_rfl) hae_q_bounds, hae_dg] with
          ξ hξ ha0 hqξ hdg
        have hq0 : 0 ≤ q ξ := hα₀.le.trans hqξ.1
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        split_ifs with hge
        · have hgmem : A.g ξ ∈ Icc s t :=
            ⟨hge, (by linarith [(hA.g_bounds ξ (hs.trans hξ.1)).1] : A.g ξ ≤ ξ).trans
              (hξ.2.trans hut)⟩
          rw [abs_mul]
          calc E ξ * (|A.a₀ ξ| * |deriv y (A.g ξ)|)
              ≤ E ξ * (q ξ * aQ * (M * Y)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul ha0 (hdg hgmem) (abs_nonneg _)
                    (mul_nonneg hq0 (essSupNorm_nonneg _ _))) (Real.exp_pos _).le
            _ = (E ξ * q ξ) * (aQ * M * Y) := by ring
        · rw [abs_zero, mul_zero]
          exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hq0)
            (mul_nonneg (mul_nonneg (essSupNorm_nonneg _ _) hM_nonneg) hY_nonneg)
      have hneut_int : IntervalIntegrable
          (fun ξ => E ξ * (if s ≤ A.g ξ then A.a₀ ξ * deriv y (A.g ξ) else 0)) volume s u := by
        refine intervalIntegrable_of_ae_abs_le (C := M * (aQ * M * Y))
          (((hE_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
            (Measure.restrict_mono hsub_uIoc le_rfl)).mul hneut_meas) ?_
        filter_upwards [ae_mono (Measure.restrict_mono hsub_uIoc le_rfl) hneut_ae_bound,
          ae_mono (Measure.restrict_mono hsub_uIoc le_rfl) (ae_restrict_mem measurableSet_Icc),
          ae_mono (Measure.restrict_mono (hsub_uIoc.trans hsub_t0) le_rfl) hae_q_bounds] with
          ξ h1 hξ hqξ
        calc |E ξ * (if s ≤ A.g ξ then A.a₀ ξ * deriv y (A.g ξ) else 0)|
            ≤ (E ξ * q ξ) * (aQ * M * Y) := h1
          _ ≤ (1 * M) * (aQ * M * Y) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (hE_le_one ξ hξ) hqξ.2 (hα₀.le.trans hqξ.1) zero_le_one)
                (mul_nonneg (mul_nonneg (essSupNorm_nonneg _ _) hM_nonneg) hY_nonneg)
          _ = M * (aQ * M * Y) := by ring
      have hdel_int : ∀ k : Fin (m + 1), IntervalIntegrable
          (fun ξ => E ξ * A.d k ξ * (y ξ - y (A.h k ξ))) volume s u := fun k => by
        have h_ac : volume.restrict (uIoc s u) ≪ volume.restrict (Ici t₀) :=
          Measure.absolutelyContinuous_of_le
            (Measure.restrict_mono (hsub_uIoc.trans hsub_t0) le_rfl)
        have hdk_m : AEStronglyMeasurable (A.d k) (volume.restrict (uIoc s u)) :=
          ((hA.meas_d k).aemeasurable.mono_ac h_ac).aestronglyMeasurable
        have hyh_m : AEStronglyMeasurable (fun ξ => y ξ - y (A.h k ξ))
            (volume.restrict (uIoc s u)) :=
          hy_meas.aestronglyMeasurable.sub
            (hy_meas.comp_aemeasurable
              ((hA.meas_h k).aemeasurable.mono_ac h_ac)).aestronglyMeasurable
        refine intervalIntegrable_of_ae_abs_le (C := essSupNorm (A.d k) (Ici t₀) * (2 * Y))
          ((((hE_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
            (Measure.restrict_mono hsub_uIoc le_rfl)).mul hdk_m).mul hyh_m) ?_
        filter_upwards [ae_mono (Measure.restrict_mono hsub_uIoc le_rfl)
            (ae_restrict_mem measurableSet_Icc),
          ae_mono (Measure.restrict_mono (hsub_uIoc.trans hsub_t0) le_rfl)
            (ae_abs_le_essSupNorm (hA.bdd_d k))] with ξ hξ hdk
        have hdiff : |y ξ - y (A.h k ξ)| ≤ 2 * Y :=
          (abs_sub _ _).trans (by linarith [hy_bdd ξ (hsub_st hξ), hyh_bdd k ξ (hsub_st hξ)])
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc E ξ * |A.d k ξ| * |y ξ - y (A.h k ξ)|
            ≤ 1 * essSupNorm (A.d k) (Ici t₀) * (2 * Y) :=
              mul_le_mul (mul_le_mul (hE_le_one ξ hξ) hdk (abs_nonneg _) zero_le_one)
                hdiff (abs_nonneg _) (mul_nonneg zero_le_one (essSupNorm_nonneg _ _))
          _ = essSupNorm (A.d k) (Ici t₀) * (2 * Y) := by ring
      have hvoc := aux_variation_of_constants hsu hy hq_int hneut_int hdel_int
      have hneut_bound :
          |∫ ξ in s..u, E ξ * (if s ≤ A.g ξ then A.a₀ ξ * deriv y (A.g ξ) else 0)| ≤
            M * aQ * Y := by
        have h2 : (∫ ξ in s..u, |E ξ * (if s ≤ A.g ξ then A.a₀ ξ * deriv y (A.g ξ) else 0)|) ≤
            ∫ ξ in s..u, (E ξ * q ξ) * (aQ * M * Y) :=
          intervalIntegral.integral_mono_ae_restrict hsu hneut_int.abs
            (((intervalIntegrable_iff_integrableOn_Icc_of_le hsu).mpr hEq_int).mul_const _)
            hneut_ae_bound
        rw [intervalIntegral.integral_mul_const, hE_int_eq] at h2
        have h3 : (1 - E s) * (aQ * M * Y) ≤ 1 * (aQ * M * Y) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos (∫ r in u..s, q r)])
            (mul_nonneg (mul_nonneg (essSupNorm_nonneg _ _) hM_nonneg) hY_nonneg)
        calc |∫ ξ in s..u, E ξ * (if s ≤ A.g ξ then A.a₀ ξ * deriv y (A.g ξ) else 0)|
            ≤ (1 - E s) * (aQ * M * Y) :=
              (intervalIntegral.abs_integral_le_integral_abs hsu).trans h2
          _ ≤ M * aQ * Y := by linarith
      have hdel_bound : ∀ k : Fin (m + 1),
          |∫ ξ in s..u, E ξ * A.d k ξ * (y ξ - y (A.h k ξ))| ≤ M * (A.τ k * dQ k) * Y := fun k => by
        let hk₀ : ℝ → ℝ := fun ξ =>
          max (ξ - A.τ k) (min ξ ((hA.meas_h k).aemeasurable.mk (A.h k) ξ))
        have hhk₀_meas : Measurable hk₀ :=
          (measurable_id.sub measurable_const).max
            (measurable_id.min (hA.meas_h k).aemeasurable.measurable_mk)
        have hhk₀_ae : A.h k =ᵐ[volume.restrict (Ici t₀)] hk₀ := by
          filter_upwards [(hA.meas_h k).aemeasurable.ae_eq_mk,
            ae_restrict_mem measurableSet_Ici] with ξ hξ hmem
          have hb := hA.h_bounds k ξ hmem
          dsimp only [hk₀]
          rw [← hξ, min_eq_right (by linarith), max_eq_right (by linarith)]
        let A_k : Set ℝ := {ξ ∈ Icc s u | hk₀ ξ < s}
        let B_k : Set ℝ := {ξ ∈ Icc s u | s ≤ hk₀ ξ}
        have hAk_meas : MeasurableSet A_k :=
          measurableSet_Icc.inter (measurableSet_lt hhk₀_meas measurable_const)
        have hBk_meas : MeasurableSet B_k :=
          measurableSet_Icc.inter (measurableSet_le measurable_const hhk₀_meas)
        have hdisj : Disjoint A_k B_k := Set.disjoint_left.mpr fun ξ h1 h2 => not_lt.mpr h2.2 h1.2
        have hunion : A_k ∪ B_k = Icc s u := by
          ext ξ
          simp only [A_k, B_k, mem_union, mem_sep_iff]
          constructor
          · rintro (h | h) <;> exact h.1
          · intro h; rcases lt_or_ge (hk₀ ξ) s with hlt | hge
            · exact Or.inl ⟨h, hlt⟩
            · exact Or.inr ⟨h, hge⟩
        have hAk_sub : A_k ⊆ Icc s u := fun _ h => h.1
        have hBk_sub : B_k ⊆ Icc s u := fun _ h => h.1
        set wA := ∫ ξ in A_k, E ξ * q ξ
        set wB := ∫ ξ in B_k, E ξ * q ξ
        have hw_sum : wA + wB = 1 - E s := by
          rw [← setIntegral_union hdisj hBk_meas (hEq_int.mono_set hAk_sub)
            (hEq_int.mono_set hBk_sub), hunion, MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le hsu, hE_int_eq]
        have hdel_Icc : IntegrableOn
            (fun ξ => |E ξ * A.d k ξ * (y ξ - y (A.h k ξ))|) (Icc s u) volume :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hsu).mp (hdel_int k).abs
        have hsplit : |∫ ξ in s..u, E ξ * A.d k ξ * (y ξ - y (A.h k ξ))| ≤
            (∫ ξ in A_k, |E ξ * A.d k ξ * (y ξ - y (A.h k ξ))|) +
            (∫ ξ in B_k, |E ξ * A.d k ξ * (y ξ - y (A.h k ξ))|) := by
          calc |∫ ξ in s..u, E ξ * A.d k ξ * (y ξ - y (A.h k ξ))|
              ≤ ∫ ξ in Icc s u, |E ξ * A.d k ξ * (y ξ - y (A.h k ξ))| := by
                rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
                  ← intervalIntegral.integral_of_le hsu]
                exact intervalIntegral.abs_integral_le_integral_abs hsu
            _ = (∫ ξ in A_k, |E ξ * A.d k ξ * (y ξ - y (A.h k ξ))|) +
                (∫ ξ in B_k, |E ξ * A.d k ξ * (y ξ - y (A.h k ξ))|) := by
                rw [← hunion, setIntegral_union hdisj hBk_meas
                  (hdel_Icc.mono_set hAk_sub) (hdel_Icc.mono_set hBk_sub)]
        have hAk_int_le :
            (∫ ξ in A_k, |E ξ * A.d k ξ * (y ξ - y (A.h k ξ))|) ≤ wA * (dQ k * Y) := by
          have h1 : (∫ ξ in A_k, |E ξ * A.d k ξ * (y ξ - y (A.h k ξ))|) ≤
              ∫ ξ in A_k, (E ξ * q ξ) * (dQ k * Y) := by
            refine setIntegral_mono_ae_restrict (hdel_Icc.mono_set hAk_sub)
              ((hEq_int.mono_set hAk_sub).mul_const _) ?_
            filter_upwards [ae_restrict_mem hAk_meas,
              ae_mono (Measure.restrict_mono (hAk_sub.trans hsub_t0) le_rfl) (hae_dk_div k),
              ae_mono (Measure.restrict_mono (hAk_sub.trans hsub_t0) le_rfl) hhk₀_ae] with
              ξ hξ hdk hheq
            have hlt : A.h k ξ < s := hheq ▸ hξ.2
            rw [hy_zero _ hlt, sub_zero, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
            calc E ξ * |A.d k ξ| * |y ξ|
                ≤ E ξ * (q ξ * dQ k) * Y :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hdk (Real.exp_pos _).le)
                    (hy_bdd ξ (hsub_st hξ.1)) (abs_nonneg _)
                    (mul_nonneg (Real.exp_pos _).le ((abs_nonneg _).trans hdk))
              _ = (E ξ * q ξ) * (dQ k * Y) := by ring
          rwa [integral_mul_const] at h1
        have hBk_int_le :
            (∫ ξ in B_k, |E ξ * A.d k ξ * (y ξ - y (A.h k ξ))|) ≤
              wB * (M * (A.τ k * dQ k) * Y) := by
          have h1 : (∫ ξ in B_k, |E ξ * A.d k ξ * (y ξ - y (A.h k ξ))|) ≤
              ∫ ξ in B_k, (E ξ * q ξ) * (M * (A.τ k * dQ k) * Y) := by
            refine setIntegral_mono_ae_restrict (hdel_Icc.mono_set hBk_sub)
              ((hEq_int.mono_set hBk_sub).mul_const _) ?_
            filter_upwards [ae_restrict_mem hBk_meas,
              ae_mono (Measure.restrict_mono (hBk_sub.trans hsub_t0) le_rfl) (hae_dk_div k),
              ae_mono (Measure.restrict_mono (hBk_sub.trans hsub_t0) le_rfl) hhk₀_ae] with
              ξ hξ hdk hheq
            have hge : s ≤ A.h k ξ := hheq ▸ hξ.2
            have hhk_le : A.h k ξ ≤ ξ := by linarith [(hA.h_bounds k ξ (hs.trans hξ.1.1)).1]
            have hdiff_le : |y ξ - y (A.h k ξ)| ≤ A.τ k * (M * Y) := by
              rw [← hy_ac.integral_deriv_eq_sub hge hξ.1.1]
              have hsub_r : Icc (A.h k ξ) ξ ⊆ Icc s t := Icc_subset_Icc hge (hξ.1.2.trans hut)
              have hmono : |∫ r in A.h k ξ..ξ, deriv y r| ≤ ∫ _ in A.h k ξ..ξ, (M * Y) :=
                (intervalIntegral.abs_integral_le_integral_abs hhk_le).trans <|
                  intervalIntegral.integral_mono_ae_restrict hhk_le
                    (hy_ac.intervalIntegrable_deriv hge hξ.1.1).abs intervalIntegrable_const <| by
                    filter_upwards [ae_mono (Measure.restrict_mono hsub_r le_rfl)
                      (ae_abs_le_essSupNorm (hy_deriv_bdd t hst.le))] with r hr
                    exact hr.trans hD_le
              rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
              exact hmono.trans (mul_le_mul_of_nonneg_right
                (hA.h_bounds k ξ (hs.trans hξ.1.1)).2 (mul_nonneg hM_nonneg hY_nonneg))
            rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
            calc E ξ * |A.d k ξ| * |y ξ - y (A.h k ξ)|
                ≤ E ξ * (q ξ * dQ k) * (A.τ k * (M * Y)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hdk (Real.exp_pos _).le)
                    hdiff_le (abs_nonneg _)
                    (mul_nonneg (Real.exp_pos _).le ((abs_nonneg _).trans hdk))
              _ = (E ξ * q ξ) * (M * (A.τ k * dQ k) * Y) := by ring
          rwa [integral_mul_const] at h1
        have hAk_sub_min : A_k ⊆ Icc s (min u (s + A.τ k)) := fun ξ hξ =>
          ⟨hξ.1.1, le_min hξ.1.2 (by
            have hle : ξ - A.τ k ≤ hk₀ ξ := le_max_left _ _
            linarith [hle, hξ.2])⟩
        have hkey : wA ≤ (E s + wA) * (M * A.τ k) :=
          key_jump_weight_bound hsu (hA.τ_nonneg k) hM_nonneg hAk_meas hAk_sub_min hq_int
            (by filter_upwards [ae_mono (Measure.restrict_mono hsub_t0 le_rfl) hae_q_bounds] with
                  ξ hξ; exact ⟨hα₀.le.trans hξ.1, hξ.2⟩)
        have hAk_final : wA * (dQ k * Y) ≤ (E s + wA) * (M * (A.τ k * dQ k) * Y) := by
          calc wA * (dQ k * Y)
              ≤ ((E s + wA) * (M * A.τ k)) * (dQ k * Y) :=
                mul_le_mul_of_nonneg_right hkey (mul_nonneg (essSupNorm_nonneg _ _) hY_nonneg)
            _ = (E s + wA) * (M * (A.τ k * dQ k) * Y) := by ring
        calc |∫ ξ in s..u, E ξ * A.d k ξ * (y ξ - y (A.h k ξ))|
            ≤ (E s + wA) * (M * (A.τ k * dQ k) * Y) + wB * (M * (A.τ k * dQ k) * Y) :=
              hsplit.trans (add_le_add (hAk_int_le.trans hAk_final) hBk_int_le)
          _ = (E s + (wA + wB)) * (M * (A.τ k * dQ k) * Y) := by ring
          _ = M * (A.τ k * dQ k) * Y := by rw [hw_sum]; ring
      have hEs_le1 : E s ≤ 1 := hE_le_one s ⟨le_rfl, hsu⟩
      have hsum_del : |∑ k : Fin (m + 1), ∫ ξ in s..u, E ξ * A.d k ξ * (y ξ - y (A.h k ξ))| ≤
          ∑ k : Fin (m + 1), M * (A.τ k * dQ k) * Y :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => hdel_bound k)
      have hK0_expand : M * aQ * Y + ∑ k : Fin (m + 1), M * (A.τ k * dQ k) * Y = A.K0 t₀ * Y := by
        rw [AuxNeutralEq.K0_def]
        have hfact : ∑ k : Fin (m + 1), M * (A.τ k * dQ k) * Y =
            M * (∑ k : Fin (m + 1), A.τ k * dQ k) * Y := by rw [Finset.mul_sum, Finset.sum_mul]
        rw [hfact]; ring
      calc |y u|
          ≤ |E s + ∫ ξ in s..u, E ξ * (if s ≤ A.g ξ then A.a₀ ξ * deriv y (A.g ξ) else 0)| +
              |∑ k : Fin (m + 1), ∫ ξ in s..u, E ξ * A.d k ξ * (y ξ - y (A.h k ξ))| := by
            rw [hvoc]; exact abs_add_le _ _
        _ ≤ (|E s| + |∫ ξ in s..u, E ξ * (if s ≤ A.g ξ then A.a₀ ξ * deriv y (A.g ξ) else 0)|) +
              |∑ k : Fin (m + 1), ∫ ξ in s..u, E ξ * A.d k ξ * (y ξ - y (A.h k ξ))| := by
            gcongr; exact abs_add_le _ _
        _ ≤ (1 + M * aQ * Y) + ∑ k : Fin (m + 1), M * (A.τ k * dQ k) * Y := by
            rw [abs_of_pos (Real.exp_pos _)]; linarith
        _ = 1 + A.K0 t₀ * Y := by linarith
    have hY_le : Y ≤ 1 + A.K0 t₀ * Y := by
      refine essSupNorm_le_of_ae_le (by positivity) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      exact hpointwise u hu
    have hY_bound : Y ≤ (1 - A.K0 t₀)⁻¹ := by
      have hmul : (1 - A.K0 t₀) * Y ≤ 1 := by linarith
      calc Y = (1 - A.K0 t₀)⁻¹ * ((1 - A.K0 t₀) * Y) := by field_simp
        _ ≤ (1 - A.K0 t₀)⁻¹ * 1 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr h1K0_pos.le)
        _ = (1 - A.K0 t₀)⁻¹ := mul_one _
    exact (hy_bdd t ⟨hst.le, le_rfl⟩).trans hY_bound

/-! ### Non-vacuity witness for Lemma 1 -/

/-- Non-vacuity witness: the hypotheses of `lemma3_1` are jointly satisfied on a genuine
auxiliary neutral equation with nonzero `a₀(t) = 1/10`, nonzero `c(t) = 1/10`, `d₀(t) = 1`,
and strict delays `g(t) = h₀(t) = t - 1/5` (`K₀ = 11/27 < 1`). -/
theorem lemma3_1_hypotheses_inhabited :
    ∃ (A : AuxNeutralEq 0) (α₀ : ℝ),
      A.Admissible 0 ∧ 0 < α₀ ∧
      (∀ᵐ ξ ∂volume.restrict (Ici (0 : ℝ)), α₀ ≤ A.totalD ξ - A.c ξ) ∧
      A.K0 0 < 1 ∧
      (∃ t ≥ (0 : ℝ), A.a₀ t ≠ 0) ∧ (∃ t ≥ (0 : ℝ), A.c t ≠ 0) ∧
      (∀ t ≥ (0 : ℝ), A.g t < t) ∧ (∀ t ≥ (0 : ℝ), A.h 0 t < t) := by
  let A : AuxNeutralEq 0 :=
    { a₀ := fun _ => (1 / 10 : ℝ), c := fun _ => (1 / 10 : ℝ), d := fun _ _ => (1 : ℝ)
      g := fun t => t - 1 / 5, h := fun _ t => t - 1 / 5
      σ := 1 / 5, τ := fun _ => 1 / 5 }
  have hvol : volume (Ici (0 : ℝ)) ≠ 0 := by rw [Real.volume_Ici]; exact ENNReal.top_ne_zero
  have ha₀ : essSupNorm A.a₀ (Ici (0 : ℝ)) = 1 / 10 := by
    change essSupNorm (fun _ => (1 / 10 : ℝ)) (Ici 0) = 1 / 10
    rw [essSupNorm_const (1 / 10 : ℝ) hvol]; norm_num
  refine ⟨A, 9 / 10, ?_, by norm_num, ?_, ?_, ⟨0, le_rfl, by norm_num [A]⟩,
    ⟨0, le_rfl, by norm_num [A]⟩, fun t _ => by simp only [A]; linarith,
    fun t _ => by simp only [A]; linarith⟩
  · refine
      { meas_a₀ := measurable_const, meas_c := measurable_const
        meas_d := fun _ => measurable_const
        meas_g := (measurable_id.sub measurable_const).nullMeasurable
        meas_h := fun _ => (measurable_id.sub measurable_const).nullMeasurable
        bdd_a₀ := essBoundedOn_of_ae_le (C := 1 / 10)
          (Filter.Eventually.of_forall fun _ => by norm_num [A])
        norm_a₀_lt_one := by rw [ha₀]; norm_num
        bdd_c := essBoundedOn_of_ae_le (C := 1 / 10)
          (Filter.Eventually.of_forall fun _ => by norm_num [A])
        bdd_d := fun _ => essBoundedOn_of_ae_le (C := 1)
          (Filter.Eventually.of_forall fun _ => by norm_num [A])
        qmp_g := (measurePreserving_sub_right volume (1 / 5)).quasiMeasurePreserving.mono_left
          (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
        σ_pos := by norm_num [A], τ_nonneg := fun _ => by norm_num [A]
        g_bounds := fun t _ => by simp only [A]; constructor <;> linarith
        h_bounds := fun _ t _ => by simp only [A]; constructor <;> linarith }
  · exact Filter.Eventually.of_forall fun ξ => by
      simp only [AuxNeutralEq.totalD_apply, A]; norm_num
  · have hc : essSupNorm (fun _ : ℝ => (1 / 10 : ℝ)) (Ici (0 : ℝ)) = 1 / 10 := by
      rw [essSupNorm_const (1 / 10 : ℝ) hvol]; norm_num
    have hd : essSupNorm (fun _ : ℝ => (1 : ℝ)) (Ici (0 : ℝ)) = 1 := by
      rw [essSupNorm_const (1 : ℝ) hvol]; norm_num
    have haq : essSupNorm (fun ξ => A.a₀ ξ / (A.totalD ξ - A.c ξ)) (Ici (0 : ℝ)) = 1 / 9 := by
      rw [show (fun ξ => A.a₀ ξ / (A.totalD ξ - A.c ξ)) = fun _ => (1 / 9 : ℝ) by
        ext; simp only [AuxNeutralEq.totalD_apply, A]; norm_num,
        essSupNorm_const (1 / 9 : ℝ) hvol]; norm_num
    have hdq : essSupNorm (fun ξ => A.d 0 ξ / (A.totalD ξ - A.c ξ)) (Ici (0 : ℝ)) = 10 / 9 := by
      rw [show (fun ξ => A.d 0 ξ / (A.totalD ξ - A.c ξ)) = fun _ => (10 / 9 : ℝ) by
        ext; simp only [AuxNeutralEq.totalD_apply, A]; norm_num,
        essSupNorm_const (10 / 9 : ℝ) hvol]; norm_num
    rw [AuxNeutralEq.K0_def, Fin.sum_univ_one, Fin.sum_univ_one, haq, hdq]
    simp only [A, hc, hd]; norm_num

end Papers.arxiv_2012_11491
