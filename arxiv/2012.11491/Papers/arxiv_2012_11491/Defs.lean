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

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
public import PaperLib.Analysis.DelayDifferential.Basic

/-!
# Core Definitions for Linear Neutral Differential Equations

This module defines the canonical structures, function-space norms, neutral shift operator,
Neumann series inverse `(I - S)⁻¹`, initial value problem solutions, fundamental functions,
and stability notions for Berezansky and Braverman's paper *Solution estimates and stability
tests for linear neutral differential equations* (`arXiv:2012.11491`).
-/

public section

namespace Papers.arxiv_2012_11491

open MeasureTheory Set Filter
open scoped Topology ENNReal

/-! ### Essential supremum norm on subsets of `ℝ` -/

/-- Essential supremum norm `‖f‖_S = ess sup_{t ∈ S} |f(t)|` with respect to Lebesgue measure. -/
noncomputable def essSupNorm (f : ℝ → ℝ) (S : Set ℝ) : ℝ :=
  (eLpNormEssSup f (volume.restrict S)).toReal

lemma essSupNorm_def (f : ℝ → ℝ) (S : Set ℝ) :
    essSupNorm f S = (eLpNormEssSup f (volume.restrict S)).toReal := by
  rfl

/-- Predicate stating that `f` is essentially bounded on `S` with respect to Lebesgue measure. -/
def EssBoundedOn (f : ℝ → ℝ) (S : Set ℝ) : Prop :=
  eLpNormEssSup f (volume.restrict S) < ⊤

lemma essBoundedOn_iff (f : ℝ → ℝ) (S : Set ℝ) :
    EssBoundedOn f S ↔ eLpNormEssSup f (volume.restrict S) < ⊤ := by
  rfl

lemma essBoundedOn_of_ae_le {f : ℝ → ℝ} {S : Set ℝ} {C : ℝ}
    (h : ∀ᵐ t ∂volume.restrict S, |f t| ≤ C) : EssBoundedOn f S := by
  rw [essBoundedOn_iff]
  have hle : eLpNormEssSup f (volume.restrict S) ≤ ENNReal.ofReal (max C 0) := by
    refine eLpNormEssSup_le_of_ae_bound (C := max C 0) ?_
    filter_upwards [h] with t ht
    rw [Real.norm_eq_abs]
    exact ht.trans (le_max_left _ _)
  exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top

@[simp]
lemma essSupNorm_nonneg (f : ℝ → ℝ) (S : Set ℝ) : 0 ≤ essSupNorm f S := by
  exact ENNReal.toReal_nonneg

@[simp]
lemma essSupNorm_zero (S : Set ℝ) : essSupNorm 0 S = 0 := by
  simp [essSupNorm]

lemma essSupNorm_fun_zero (S : Set ℝ) : essSupNorm (fun _ => (0 : ℝ)) S = 0 := by
  exact essSupNorm_zero S

lemma essSupNorm_neg (f : ℝ → ℝ) (S : Set ℝ) : essSupNorm (-f) S = essSupNorm f S := by
  simp [essSupNorm, eLpNormEssSup]

lemma essSupNorm_congr_ae {f g : ℝ → ℝ} {S : Set ℝ}
    (h : f =ᵐ[volume.restrict S] g) : essSupNorm f S = essSupNorm g S := by
  simp [essSupNorm, eLpNormEssSup_congr_ae h]

lemma essSupNorm_const (c : ℝ) {S : Set ℝ} (hS : volume S ≠ 0) :
    essSupNorm (fun _ => c) S = |c| := by
  have hμ : volume.restrict S ≠ 0 := by
    intro h0
    apply hS
    have := congrArg (fun μ : Measure ℝ => μ Set.univ) h0
    simpa [Measure.restrict_apply_univ] using this
  simp [essSupNorm, eLpNormEssSup_const c hμ, Real.eNorm_eq_ofReal_abs,
    ENNReal.toReal_ofReal (abs_nonneg c)]

lemma essSupNorm_le_of_ae_le {f : ℝ → ℝ} {S : Set ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ t ∂volume.restrict S, |f t| ≤ C) : essSupNorm f S ≤ C := by
  rw [essSupNorm]
  have hle : eLpNormEssSup f (volume.restrict S) ≤ ENNReal.ofReal C := by
    refine eLpNormEssSup_le_of_ae_bound (C := C) ?_
    filter_upwards [h] with t ht
    rwa [Real.norm_eq_abs]
  exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hle).trans_eq (ENNReal.toReal_ofReal hC)

lemma ae_abs_le_essSupNorm {f : ℝ → ℝ} {S : Set ℝ} (hf : EssBoundedOn f S) :
    ∀ᵐ t ∂volume.restrict S, |f t| ≤ essSupNorm f S := by
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume.restrict S)] with t ht
  have hne : eLpNormEssSup f (volume.restrict S) ≠ ⊤ := hf.ne
  rw [essSupNorm, ← ENNReal.toReal_ofReal (abs_nonneg (f t))]
  refine ENNReal.toReal_mono hne ?_
  simpa [Real.eNorm_eq_ofReal_abs] using ht

lemma essBoundedOn_mono_set {f : ℝ → ℝ} {S T : Set ℝ} (hST : S ⊆ T) (hf : EssBoundedOn f T) :
    EssBoundedOn f S := by
  have hac : volume.restrict S ≪ volume.restrict T :=
    Measure.absolutelyContinuous_of_le (Measure.restrict_mono hST le_rfl)
  exact lt_of_le_of_lt (eLpNormEssSup_mono_measure f hac) hf

lemma essSupNorm_mono_set {f : ℝ → ℝ} {S T : Set ℝ} (hST : S ⊆ T) (hf : EssBoundedOn f T) :
    essSupNorm f S ≤ essSupNorm f T := by
  have hac : volume.restrict S ≪ volume.restrict T :=
    Measure.absolutelyContinuous_of_le (Measure.restrict_mono hST le_rfl)
  exact ENNReal.toReal_mono hf.ne (eLpNormEssSup_mono_measure f hac)

lemma essSupNorm_mono_ae {f g : ℝ → ℝ} {S : Set ℝ} (hg : EssBoundedOn g S)
    (h : ∀ᵐ t ∂volume.restrict S, |f t| ≤ |g t|) : essSupNorm f S ≤ essSupNorm g S := by
  refine ENNReal.toReal_mono hg.ne (eLpNormEssSup_mono_eNorm_ae ?_)
  filter_upwards [h] with t ht
  simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal ht

lemma essBoundedOn_of_abs_le_ae {f g : ℝ → ℝ} {S : Set ℝ} (hg : EssBoundedOn g S)
    (h : ∀ᵐ t ∂volume.restrict S, |f t| ≤ |g t|) : EssBoundedOn f S := by
  refine lt_of_le_of_lt (eLpNormEssSup_mono_eNorm_ae ?_) hg
  filter_upwards [h] with t ht
  simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal ht

lemma essBoundedOn_add {f g : ℝ → ℝ} {S : Set ℝ} (hf : EssBoundedOn f S) (hg : EssBoundedOn g S) :
    EssBoundedOn (fun t => f t + g t) S := by
  refine essBoundedOn_of_ae_le (C := essSupNorm f S + essSupNorm g S) ?_
  filter_upwards [ae_abs_le_essSupNorm hf, ae_abs_le_essSupNorm hg] with t hft hgt
  exact (abs_add_le (f t) (g t)).trans (add_le_add hft hgt)

lemma essSupNorm_add_le {f g : ℝ → ℝ} {S : Set ℝ} (hf : EssBoundedOn f S) (hg : EssBoundedOn g S) :
    essSupNorm (fun t => f t + g t) S ≤ essSupNorm f S + essSupNorm g S := by
  refine essSupNorm_le_of_ae_le (add_nonneg (essSupNorm_nonneg _ _) (essSupNorm_nonneg _ _)) ?_
  filter_upwards [ae_abs_le_essSupNorm hf, ae_abs_le_essSupNorm hg] with t hft hgt
  exact (abs_add_le (f t) (g t)).trans (add_le_add hft hgt)

lemma essBoundedOn_mul {f g : ℝ → ℝ} {S : Set ℝ} (hf : EssBoundedOn f S) (hg : EssBoundedOn g S) :
    EssBoundedOn (fun t => f t * g t) S := by
  refine essBoundedOn_of_ae_le (C := essSupNorm f S * essSupNorm g S) ?_
  filter_upwards [ae_abs_le_essSupNorm hf, ae_abs_le_essSupNorm hg] with t hft hgt
  rw [abs_mul]
  exact mul_le_mul hft hgt (abs_nonneg _) (essSupNorm_nonneg _ _)

lemma essSupNorm_mul_le {f g : ℝ → ℝ} {S : Set ℝ} (hf : EssBoundedOn f S) (hg : EssBoundedOn g S) :
    essSupNorm (fun t => f t * g t) S ≤ essSupNorm f S * essSupNorm g S := by
  refine essSupNorm_le_of_ae_le (mul_nonneg (essSupNorm_nonneg _ _) (essSupNorm_nonneg _ _)) ?_
  filter_upwards [ae_abs_le_essSupNorm hf, ae_abs_le_essSupNorm hg] with t hft hgt
  rw [abs_mul]
  exact mul_le_mul hft hgt (abs_nonneg _) (essSupNorm_nonneg _ _)

lemma essSupNorm_const_mul (c : ℝ) {f : ℝ → ℝ} {S : Set ℝ} (hf : EssBoundedOn f S) :
    essSupNorm (fun t => c * f t) S = |c| * essSupNorm f S := by
  by_cases hc : c = 0
  · subst hc
    simp only [zero_mul, abs_zero]
    exact essSupNorm_fun_zero S
  · refine le_antisymm ?_ ?_
    · refine essSupNorm_le_of_ae_le (mul_nonneg (abs_nonneg c) (essSupNorm_nonneg f S)) ?_
      filter_upwards [ae_abs_le_essSupNorm hf] with t ht
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ht (abs_nonneg c)
    · have hcf : EssBoundedOn (fun t => c * f t) S := by
        refine essBoundedOn_of_ae_le (C := |c| * essSupNorm f S) ?_
        filter_upwards [ae_abs_le_essSupNorm hf] with t ht
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ht (abs_nonneg c)
      have h1 : essSupNorm f S ≤ |c⁻¹| * essSupNorm (fun t => c * f t) S := by
        refine essSupNorm_le_of_ae_le (mul_nonneg (abs_nonneg _) (essSupNorm_nonneg _ _)) ?_
        filter_upwards [ae_abs_le_essSupNorm hcf] with t ht
        have hft : f t = c⁻¹ * (c * f t) := by field_simp
        rw [hft, abs_mul]
        exact mul_le_mul_of_nonneg_left ht (abs_nonneg c⁻¹)
      have hpos : 0 < |c| := abs_pos.mpr hc
      rw [abs_inv] at h1
      calc |c| * essSupNorm f S
          ≤ |c| * (|c|⁻¹ * essSupNorm (fun t => c * f t) S) :=
            mul_le_mul_of_nonneg_left h1 hpos.le
        _ = essSupNorm (fun t => c * f t) S := by field_simp

lemma essBoundedOn_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {S : Set ℝ}
    (hf : ∀ i ∈ s, EssBoundedOn (f i) S) : EssBoundedOn (fun t => ∑ i ∈ s, f i t) S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine essBoundedOn_of_ae_le (C := 0) (Filter.Eventually.of_forall ?_)
    intro t; simp
  | insert a s ha ih =>
    have ha' : EssBoundedOn (f a) S := hf a (Finset.mem_insert_self a s)
    have hs' : EssBoundedOn (fun t => ∑ i ∈ s, f i t) S :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hsum := essBoundedOn_add ha' hs'
    simpa [Finset.sum_insert ha] using hsum

lemma essSupNorm_finset_sum_le {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {S : Set ℝ}
    (hf : ∀ i ∈ s, EssBoundedOn (f i) S) :
    essSupNorm (fun t => ∑ i ∈ s, f i t) S ≤ ∑ i ∈ s, essSupNorm (f i) S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (essSupNorm_fun_zero S).le
  | insert a s ha ih =>
    have ha' : EssBoundedOn (f a) S := hf a (Finset.mem_insert_self a s)
    have hs' : EssBoundedOn (fun t => ∑ i ∈ s, f i t) S :=
      essBoundedOn_finset_sum s (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hadd := essSupNorm_add_le ha' hs'
    rw [Finset.sum_insert ha]
    refine le_trans ?_ (add_le_add le_rfl (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))))
    simpa [Finset.sum_insert ha] using hadd

/-- Pullback of an a.e. inequality under a quasi-measure-preserving delay map `g`. -/
lemma ae_comp_of_qmp {g : ℝ → ℝ} {S T : Set ℝ} {P : ℝ → Prop}
    (hg : QuasiMeasurePreserving g (volume.restrict S) volume)
    (hT : MeasurableSet T)
    (hP : ∀ᵐ y ∂volume.restrict T, P y) :
    ∀ᵐ t ∂volume.restrict S, g t ∈ T → P (g t) := by
  have hP' : ∀ᵐ y ∂volume, y ∈ T → P y := (ae_restrict_iff' hT).mp hP
  exact hg.ae hP'

/-! ### Neutral shift operator `S` and its Neumann inverse `(I - S)⁻¹` -/

/-- The neutral shift operator `(S y)(t) = a(t) y(g(t))` for `g(t) ≥ t₀` and `0` otherwise
(Section 2, lines 258–262). -/
noncomputable def neutralShiftOp (a g : ℝ → ℝ) (t₀ : ℝ) (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t₀ ≤ g t then a t * y (g t) else 0

@[simp]
lemma neutralShiftOp_apply (a g : ℝ → ℝ) (t₀ : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    neutralShiftOp a g t₀ y t = if t₀ ≤ g t then a t * y (g t) else 0 := by
  rfl

lemma neutralShiftOp_apply_of_ge {a g : ℝ → ℝ} {t₀ : ℝ} {y : ℝ → ℝ} {t : ℝ}
    (h : t₀ ≤ g t) : neutralShiftOp a g t₀ y t = a t * y (g t) := by
  simp [neutralShiftOp_apply, h]

lemma neutralShiftOp_apply_of_lt {a g : ℝ → ℝ} {t₀ : ℝ} {y : ℝ → ℝ} {t : ℝ}
    (h : g t < t₀) : neutralShiftOp a g t₀ y t = 0 := by
  simp [neutralShiftOp_apply, not_le.mpr h]

lemma nullMeasurable_restrict_mono {S T : Set ℝ} (hST : S ⊆ T) {f : ℝ → ℝ}
    (hf : NullMeasurable f (volume.restrict T)) :
    NullMeasurable f (volume.restrict S) :=
  (hf.aemeasurable.mono_ac
    (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hST le_rfl))).nullMeasurable

lemma nullMeasurable_indicator_Ici {t₀ : ℝ} {y : ℝ → ℝ}
    (hy : NullMeasurable y (volume.restrict (Ici t₀))) :
    NullMeasurable ((Ici t₀).indicator y) volume := by
  set y₀ := hy.aemeasurable.mk y
  have hy₀ : Measurable y₀ := hy.aemeasurable.measurable_mk
  have hae : ∀ᵐ t ∂volume.restrict (Ici t₀), y t = y₀ t := hy.aemeasurable.ae_eq_mk
  rw [ae_restrict_iff' measurableSet_Ici] at hae
  refine ((hy₀.indicator (measurableSet_Ici (a := t₀))).nullMeasurable).congr ?_
  filter_upwards [hae] with t ht
  by_cases hmem : t ∈ Ici t₀
  · simp [indicator_of_mem hmem, ht hmem]
  · simp [indicator_of_notMem hmem]

lemma nullMeasurable_ite_le_const_right {μ : Measure ℝ} {p f g : ℝ → ℝ} {c : ℝ}
    (hp : NullMeasurable p μ) (hf : NullMeasurable f μ) (hg : NullMeasurable g μ) :
    NullMeasurable (fun t => if c ≤ p t then f t else g t) μ := by
  have hset : NullMeasurableSet {t : ℝ | c ≤ p t} μ := hp measurableSet_Ici
  have h1 : NullMeasurable (Set.indicator {t : ℝ | c ≤ p t} f) μ := by
    intro s hs
    have hf1 := hf hs
    have h0 : NullMeasurableSet ((0 : ℝ → ℝ) ⁻¹' s) μ :=
      (measurable_const hs).nullMeasurableSet
    have hpre : Set.indicator {t : ℝ | c ≤ p t} f ⁻¹' s =
        ({t : ℝ | c ≤ p t} ∩ f ⁻¹' s) ∪ ({t : ℝ | c ≤ p t}ᶜ ∩ (0 : ℝ → ℝ) ⁻¹' s) := by
      ext t; by_cases ht : c ≤ p t <;> simp [ht]
    rw [hpre]
    exact (hset.inter hf1).union (hset.compl.inter h0)
  have h2 : NullMeasurable (Set.indicator {t : ℝ | c ≤ p t}ᶜ g) μ := by
    intro s hs
    have hg1 := hg hs
    have h0 : NullMeasurableSet ((0 : ℝ → ℝ) ⁻¹' s) μ :=
      (measurable_const hs).nullMeasurableSet
    have hpre : Set.indicator {t : ℝ | c ≤ p t}ᶜ g ⁻¹' s =
        ({t : ℝ | c ≤ p t}ᶜ ∩ g ⁻¹' s) ∪ ({t : ℝ | c ≤ p t} ∩ (0 : ℝ → ℝ) ⁻¹' s) := by
      ext t; by_cases ht : c ≤ p t <;> simp [ht]
    rw [hpre]
    exact (hset.compl.inter hg1).union (hset.inter h0)
  have heq : (fun t => if c ≤ p t then f t else g t) =
      fun t => Set.indicator {t : ℝ | c ≤ p t} f t +
        Set.indicator {t : ℝ | c ≤ p t}ᶜ g t := by
    ext t; by_cases ht : c ≤ p t <;> simp [ht]
  rw [heq]
  exact (h1.aemeasurable.add h2.aemeasurable).nullMeasurable

lemma nullMeasurable_ite_lt_const {μ : Measure ℝ} {p f g : ℝ → ℝ} {c : ℝ}
    (hp : NullMeasurable p μ) (hf : NullMeasurable f μ) (hg : NullMeasurable g μ) :
    NullMeasurable (fun t => if p t < c then f t else g t) μ := by
  have heq : (fun t => if p t < c then f t else g t) =
      fun t => if c ≤ p t then g t else f t := by
    ext t; by_cases ht : p t < c <;> simp [ht, not_lt.mp, not_le.mpr]
  rw [heq]
  exact nullMeasurable_ite_le_const_right hp hg hf

lemma measurable_neutralShiftOp {a g y : ℝ → ℝ} {t₀ : ℝ}
    (ha : Measurable a) (hg : Measurable g) (hy : Measurable y) :
    Measurable (neutralShiftOp a g t₀ y) :=
  Measurable.ite (measurableSet_le measurable_const hg) (ha.mul (hy.comp hg)) measurable_const

lemma nullMeasurable_neutralShiftOp {a g y : ℝ → ℝ} {t₀ : ℝ}
    (ha : NullMeasurable a (volume.restrict (Ici t₀)))
    (hg_qmp : QuasiMeasurePreserving g (volume.restrict (Ici t₀)) volume)
    (hy : NullMeasurable y (volume.restrict (Ici t₀))) :
    NullMeasurable (neutralShiftOp a g t₀ y) (volume.restrict (Ici t₀)) := by
  have hg : NullMeasurable g (volume.restrict (Ici t₀)) := hg_qmp.aemeasurable.nullMeasurable
  have hy_comp : NullMeasurable (fun t => (Ici t₀).indicator y (g t))
      (volume.restrict (Ici t₀)) :=
    (nullMeasurable_indicator_Ici hy).comp_quasiMeasurePreserving hg_qmp
  have heq : neutralShiftOp a g t₀ y =
      fun t => if t₀ ≤ g t then a t * (Ici t₀).indicator y (g t) else 0 := by
    ext t
    rw [neutralShiftOp_apply]
    split_ifs with hge
    · rw [indicator_of_mem hge]
    · rfl
  rw [heq]
  exact nullMeasurable_ite_le_const_right hg
    (ha.aemeasurable.mul hy_comp.aemeasurable).nullMeasurable measurable_const.nullMeasurable

lemma neutralShiftOp_add (a g : ℝ → ℝ) (t₀ : ℝ) (y z : ℝ → ℝ) (t : ℝ) :
    neutralShiftOp a g t₀ (y + z) t =
      neutralShiftOp a g t₀ y t + neutralShiftOp a g t₀ z t := by
  simp only [neutralShiftOp, Pi.add_apply]
  split_ifs <;> ring

lemma neutralShiftOp_sub (a g : ℝ → ℝ) (t₀ : ℝ) (y z : ℝ → ℝ) (t : ℝ) :
    neutralShiftOp a g t₀ (y - z) t =
      neutralShiftOp a g t₀ y t - neutralShiftOp a g t₀ z t := by
  simp only [neutralShiftOp, Pi.sub_apply]
  split_ifs <;> ring

lemma neutralShiftOp_smul (a g : ℝ → ℝ) (t₀ : ℝ) (c : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    neutralShiftOp a g t₀ (c • y) t = c * neutralShiftOp a g t₀ y t := by
  simp only [neutralShiftOp, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Pointwise Neumann series `∑_{n=0}^∞ (Sⁿ f)(t)` representing `(I - S)⁻¹ f`. -/
noncomputable def neumannSeries (a g : ℝ → ℝ) (t₀ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, (neutralShiftOp a g t₀)^[n] f t

lemma neumannSeries_def (a g : ℝ → ℝ) (t₀ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    neumannSeries a g t₀ f t = ∑' n : ℕ, (neutralShiftOp a g t₀)^[n] f t := by
  rfl

lemma measurable_neutralShiftOp_iter {a g f : ℝ → ℝ} {t₀ : ℝ}
    (ha : Measurable a) (hg : Measurable g) (hf : Measurable f) :
    ∀ n : ℕ, Measurable ((neutralShiftOp a g t₀)^[n] f)
  | 0 => hf
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact measurable_neutralShiftOp ha hg (measurable_neutralShiftOp_iter ha hg hf n)

lemma nullMeasurable_neutralShiftOp_iter {a g f : ℝ → ℝ} {t₀ : ℝ}
    (ha : NullMeasurable a (volume.restrict (Ici t₀)))
    (hg_qmp : QuasiMeasurePreserving g (volume.restrict (Ici t₀)) volume)
    (hf : NullMeasurable f (volume.restrict (Ici t₀))) :
    ∀ n : ℕ, NullMeasurable ((neutralShiftOp a g t₀)^[n] f) (volume.restrict (Ici t₀))
  | 0 => hf
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact nullMeasurable_neutralShiftOp ha hg_qmp
      (nullMeasurable_neutralShiftOp_iter ha hg_qmp hf n)

/-- Essential supremum bound for a single application of `neutralShiftOp` on `[t₀, t₁]`. -/
lemma ae_abs_neutralShiftOp_le {a g y : ℝ → ℝ} {t₀ t₁ : ℝ}
    (ha : EssBoundedOn a (Ici t₀))
    (hg_qmp : QuasiMeasurePreserving g (volume.restrict (Ici t₀)) volume)
    (hg_le : ∀ t ≥ t₀, g t ≤ t)
    (hy : EssBoundedOn y (Icc t₀ t₁)) :
    ∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
      |neutralShiftOp a g t₀ y t| ≤ essSupNorm a (Ici t₀) * essSupNorm y (Icc t₀ t₁) := by
  have hac : volume.restrict (Icc t₀ t₁) ≪ volume.restrict (Ici t₀) :=
    Measure.absolutelyContinuous_of_le (Measure.restrict_mono Icc_subset_Ici_self le_rfl)
  have hqmp_Icc : QuasiMeasurePreserving g (volume.restrict (Icc t₀ t₁)) volume :=
    QuasiMeasurePreserving.mono_left hg_qmp hac
  have h1 : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), |a t| ≤ essSupNorm a (Ici t₀) :=
    ae_mono (Measure.restrict_mono Icc_subset_Ici_self le_rfl) (ae_abs_le_essSupNorm ha)
  have h2 : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
      g t ∈ Icc t₀ t₁ → |y (g t)| ≤ essSupNorm y (Icc t₀ t₁) :=
    ae_comp_of_qmp hqmp_Icc measurableSet_Icc (ae_abs_le_essSupNorm hy)
  have h3 : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), t ∈ Icc t₀ t₁ :=
    ae_restrict_mem measurableSet_Icc
  filter_upwards [h1, h2, h3] with t hat hygt ht
  rw [neutralShiftOp_apply]
  split_ifs with hge
  · have hmem : g t ∈ Icc t₀ t₁ := ⟨hge, (hg_le t ht.1).trans ht.2⟩
    rw [abs_mul]
    exact mul_le_mul hat (hygt hmem) (abs_nonneg _) (essSupNorm_nonneg _ _)
  · rw [abs_zero]
    exact mul_nonneg (essSupNorm_nonneg _ _) (essSupNorm_nonneg _ _)

lemma essBoundedOn_neutralShiftOp {a g y : ℝ → ℝ} {t₀ t₁ : ℝ}
    (ha : EssBoundedOn a (Ici t₀))
    (hg_qmp : QuasiMeasurePreserving g (volume.restrict (Ici t₀)) volume)
    (hg_le : ∀ t ≥ t₀, g t ≤ t)
    (hy : EssBoundedOn y (Icc t₀ t₁)) :
    EssBoundedOn (neutralShiftOp a g t₀ y) (Icc t₀ t₁) :=
  essBoundedOn_of_ae_le (ae_abs_neutralShiftOp_le ha hg_qmp hg_le hy)

lemma essSupNorm_neutralShiftOp_le {a g y : ℝ → ℝ} {t₀ t₁ : ℝ}
    (ha : EssBoundedOn a (Ici t₀))
    (hg_qmp : QuasiMeasurePreserving g (volume.restrict (Ici t₀)) volume)
    (hg_le : ∀ t ≥ t₀, g t ≤ t)
    (hy : EssBoundedOn y (Icc t₀ t₁)) :
    essSupNorm (neutralShiftOp a g t₀ y) (Icc t₀ t₁) ≤
      essSupNorm a (Ici t₀) * essSupNorm y (Icc t₀ t₁) :=
  essSupNorm_le_of_ae_le (mul_nonneg (essSupNorm_nonneg _ _) (essSupNorm_nonneg _ _))
    (ae_abs_neutralShiftOp_le ha hg_qmp hg_le hy)

lemma essBoundedOn_neutralShiftOp_iter {a g f : ℝ → ℝ} {t₀ t₁ : ℝ}
    (ha : EssBoundedOn a (Ici t₀))
    (hg_qmp : QuasiMeasurePreserving g (volume.restrict (Ici t₀)) volume)
    (hg_le : ∀ t ≥ t₀, g t ≤ t)
    (hf : EssBoundedOn f (Icc t₀ t₁)) :
    ∀ n : ℕ, EssBoundedOn ((neutralShiftOp a g t₀)^[n] f) (Icc t₀ t₁)
  | 0 => hf
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact essBoundedOn_neutralShiftOp ha hg_qmp hg_le
      (essBoundedOn_neutralShiftOp_iter ha hg_qmp hg_le hf n)

lemma essSupNorm_neutralShiftOp_iter_le {a g f : ℝ → ℝ} {t₀ t₁ : ℝ}
    (ha : EssBoundedOn a (Ici t₀))
    (hg_qmp : QuasiMeasurePreserving g (volume.restrict (Ici t₀)) volume)
    (hg_le : ∀ t ≥ t₀, g t ≤ t)
    (hf : EssBoundedOn f (Icc t₀ t₁)) :
    ∀ n : ℕ, essSupNorm ((neutralShiftOp a g t₀)^[n] f) (Icc t₀ t₁) ≤
      (essSupNorm a (Ici t₀)) ^ n * essSupNorm f (Icc t₀ t₁)
  | 0 => by simp
  | n + 1 => by
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    calc essSupNorm (neutralShiftOp a g t₀ ((neutralShiftOp a g t₀)^[n] f)) (Icc t₀ t₁)
        ≤ essSupNorm a (Ici t₀) *
            essSupNorm ((neutralShiftOp a g t₀)^[n] f) (Icc t₀ t₁) :=
          essSupNorm_neutralShiftOp_le ha hg_qmp hg_le
            (essBoundedOn_neutralShiftOp_iter ha hg_qmp hg_le hf n)
      _ ≤ essSupNorm a (Ici t₀) *
            ((essSupNorm a (Ici t₀)) ^ n * essSupNorm f (Icc t₀ t₁)) :=
          mul_le_mul_of_nonneg_left
            (essSupNorm_neutralShiftOp_iter_le ha hg_qmp hg_le hf n)
            (essSupNorm_nonneg _ _)

/-- Almost everywhere on `[t₀, t₁]`, the Neumann series converges absolutely and satisfies
`|((I - S)⁻¹ f)(t)| ≤ (1 - ‖a‖_[t₀,∞))⁻¹ ‖f‖_[t₀,t₁]`. -/
lemma ae_summable_and_abs_neumannSeries_le {a g f : ℝ → ℝ} {t₀ t₁ : ℝ}
    (ha_bdd : EssBoundedOn a (Ici t₀))
    (ha_lt : essSupNorm a (Ici t₀) < 1)
    (hg_qmp : QuasiMeasurePreserving g (volume.restrict (Ici t₀)) volume)
    (hg_le : ∀ t ≥ t₀, g t ≤ t)
    (hf : EssBoundedOn f (Icc t₀ t₁)) :
    ∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
      Summable (fun n => |(neutralShiftOp a g t₀)^[n] f t|) ∧
      |neumannSeries a g t₀ f t| ≤
        (1 - essSupNorm a (Ici t₀))⁻¹ * essSupNorm f (Icc t₀ t₁) := by
  set A := essSupNorm a (Ici t₀)
  set F := essSupNorm f (Icc t₀ t₁)
  have hA0 : 0 ≤ A := essSupNorm_nonneg _ _
  have hall : ∀ n : ℕ, ∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
      |(neutralShiftOp a g t₀)^[n] f t| ≤ A ^ n * F := fun n => by
    filter_upwards [ae_abs_le_essSupNorm
      (essBoundedOn_neutralShiftOp_iter ha_bdd hg_qmp hg_le hf n)] with t ht
    exact ht.trans (essSupNorm_neutralShiftOp_iter_le ha_bdd hg_qmp hg_le hf n)
  rw [← ae_all_iff] at hall
  have hgeom0 : Summable (fun n : ℕ => A ^ n) := summable_geometric_of_lt_one hA0 ha_lt
  have hgeom : Summable (fun n : ℕ => A ^ n * F) := hgeom0.mul_right F
  have hts : ∑' n : ℕ, A ^ n = (1 - A)⁻¹ := tsum_geometric_of_lt_one hA0 ha_lt
  filter_upwards [hall] with t ht
  have hsum_abs : Summable (fun n => |(neutralShiftOp a g t₀)^[n] f t|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) ht hgeom
  refine ⟨hsum_abs, ?_⟩
  rw [neumannSeries_def]
  have hnorm : |∑' n, (neutralShiftOp a g t₀)^[n] f t| ≤
      ∑' n, |(neutralShiftOp a g t₀)^[n] f t| := by
    have hns : Summable (fun n => ‖(neutralShiftOp a g t₀)^[n] f t‖) := by
      simpa only [Real.norm_eq_abs] using hsum_abs
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hns
  have hle : ∑' n, |(neutralShiftOp a g t₀)^[n] f t| ≤ ∑' n, A ^ n * F :=
    Summable.tsum_le_tsum ht hsum_abs hgeom
  have hmul : ∑' n, A ^ n * F = (∑' n, A ^ n) * F := tsum_mul_right
  calc |∑' n, (neutralShiftOp a g t₀)^[n] f t|
      ≤ ∑' n, |(neutralShiftOp a g t₀)^[n] f t| := hnorm
    _ ≤ ∑' n, A ^ n * F := hle
    _ = (∑' n, A ^ n) * F := hmul
    _ = (1 - A)⁻¹ * F := by rw [hts]

lemma nullMeasurable_finset_sum {ι : Type*} {μ : Measure ℝ} (s : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, NullMeasurable (f i) μ) :
    NullMeasurable (fun t => ∑ i ∈ s, f i t) μ := by
  have heq : (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, f i := by ext t; simp
  rw [heq]
  exact (Finset.aemeasurable_sum s fun i hi => (hf i hi).aemeasurable).nullMeasurable

lemma aestronglyMeasurable_neutralShiftOp_iter {a g f : ℝ → ℝ} {t₀ : ℝ}
    (ha : NullMeasurable a (volume.restrict (Ici t₀)))
    (hg_qmp : QuasiMeasurePreserving g (volume.restrict (Ici t₀)) volume)
    (hf : NullMeasurable f (volume.restrict (Ici t₀))) (n : ℕ) :
    AEStronglyMeasurable ((neutralShiftOp a g t₀)^[n] f) (volume.restrict (Ici t₀)) :=
  (nullMeasurable_neutralShiftOp_iter ha hg_qmp hf n).aemeasurable.aestronglyMeasurable

/-- A.e. strong measurability of the Neumann series on `[t₀, t₁]`. -/
lemma aestronglyMeasurable_neumannSeries {a g f : ℝ → ℝ} {t₀ t₁ : ℝ}
    (ha_m : NullMeasurable a (volume.restrict (Ici t₀)))
    (hf_m : NullMeasurable f (volume.restrict (Ici t₀)))
    (ha_bdd : EssBoundedOn a (Ici t₀))
    (ha_lt : essSupNorm a (Ici t₀) < 1)
    (hg_qmp : QuasiMeasurePreserving g (volume.restrict (Ici t₀)) volume)
    (hg_le : ∀ t ≥ t₀, g t ≤ t)
    (hf : EssBoundedOn f (Icc t₀ t₁)) :
    AEStronglyMeasurable (neumannSeries a g t₀ f) (volume.restrict (Icc t₀ t₁)) := by
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun N t => ∑ n ∈ Finset.range N, (neutralShiftOp a g t₀)^[n] f t)
    (fun N => by
      have heq : (fun t => ∑ n ∈ Finset.range N, (neutralShiftOp a g t₀)^[n] f t) =
          ∑ n ∈ Finset.range N, (neutralShiftOp a g t₀)^[n] f := by ext t; simp
      rw [heq]
      exact Finset.aestronglyMeasurable_sum (Finset.range N) fun n _ =>
        (aestronglyMeasurable_neutralShiftOp_iter ha_m hg_qmp hf_m n).mono_measure
          (Measure.restrict_mono Icc_subset_Ici_self le_rfl)) ?_
  filter_upwards [ae_summable_and_abs_neumannSeries_le ha_bdd ha_lt hg_qmp hg_le hf] with t ht
  exact ht.1.of_abs.hasSum.tendsto_sum_nat

/-- Equation `(2.5)` (Section 2, line 287): operator norm bound
`‖(I - S)⁻¹ f‖_[t₀,t₁] ≤ (1 - ‖a‖_[t₀,∞))⁻¹ ‖f‖_[t₀,t₁]`. -/
theorem essSupNorm_neumannSeries_le {a g f : ℝ → ℝ} {t₀ t₁ : ℝ}
    (ha_bdd : EssBoundedOn a (Ici t₀))
    (ha_lt : essSupNorm a (Ici t₀) < 1)
    (hg_qmp : QuasiMeasurePreserving g (volume.restrict (Ici t₀)) volume)
    (hg_le : ∀ t ≥ t₀, g t ≤ t)
    (hf : EssBoundedOn f (Icc t₀ t₁)) :
    essSupNorm (neumannSeries a g t₀ f) (Icc t₀ t₁) ≤
      (1 - essSupNorm a (Ici t₀))⁻¹ * essSupNorm f (Icc t₀ t₁) := by
  refine essSupNorm_le_of_ae_le
    (mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr ha_lt.le)) (essSupNorm_nonneg _ _)) ?_
  filter_upwards [ae_summable_and_abs_neumannSeries_le ha_bdd ha_lt hg_qmp hg_le hf] with t ht
  exact ht.2

lemma essBoundedOn_neumannSeries {a g f : ℝ → ℝ} {t₀ t₁ : ℝ}
    (ha_bdd : EssBoundedOn a (Ici t₀))
    (ha_lt : essSupNorm a (Ici t₀) < 1)
    (hg_qmp : QuasiMeasurePreserving g (volume.restrict (Ici t₀)) volume)
    (hg_le : ∀ t ≥ t₀, g t ≤ t)
    (hf : EssBoundedOn f (Icc t₀ t₁)) :
    EssBoundedOn (neumannSeries a g t₀ f) (Icc t₀ t₁) := by
  refine essBoundedOn_of_ae_le (C := (1 - essSupNorm a (Ici t₀))⁻¹ * essSupNorm f (Icc t₀ t₁)) ?_
  filter_upwards [ae_summable_and_abs_neumannSeries_le ha_bdd ha_lt hg_qmp hg_le hf] with t ht
  exact ht.2

/-- Left/right inverse identity: `(I - S)((I - S)⁻¹ f) = f` a.e. on `[t₀, t₁]`. -/
lemma ae_neumannSeries_sub_shift {a g f : ℝ → ℝ} {t₀ t₁ : ℝ}
    (ha_bdd : EssBoundedOn a (Ici t₀))
    (ha_lt : essSupNorm a (Ici t₀) < 1)
    (hg_qmp : QuasiMeasurePreserving g (volume.restrict (Ici t₀)) volume)
    (hg_le : ∀ t ≥ t₀, g t ≤ t)
    (hf : EssBoundedOn f (Icc t₀ t₁)) :
    ∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
      neumannSeries a g t₀ f t -
        neutralShiftOp a g t₀ (neumannSeries a g t₀ f) t = f t := by
  have hsum := ae_summable_and_abs_neumannSeries_le ha_bdd ha_lt hg_qmp hg_le hf
  have hac : volume.restrict (Icc t₀ t₁) ≪ volume.restrict (Ici t₀) :=
    Measure.absolutelyContinuous_of_le (Measure.restrict_mono Icc_subset_Ici_self le_rfl)
  have hqmp_Icc : QuasiMeasurePreserving g (volume.restrict (Icc t₀ t₁)) volume :=
    QuasiMeasurePreserving.mono_left hg_qmp hac
  have hsum_g : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
      g t ∈ Icc t₀ t₁ →
        Summable (fun n => |(neutralShiftOp a g t₀)^[n] f (g t)|) :=
    ae_comp_of_qmp hqmp_Icc measurableSet_Icc (hsum.mono fun _ h => h.1)
  have hmem := ae_restrict_mem (μ := volume) measurableSet_Icc (s := Icc t₀ t₁)
  filter_upwards [hsum, hsum_g, hmem] with t ht hgt htm
  have hst : Summable (fun n => (neutralShiftOp a g t₀)^[n] f t) := ht.1.of_abs
  rw [neumannSeries_def, hst.tsum_eq_zero_add]
  simp only [Function.iterate_zero_apply]
  have hshift :
      ∑' n, (neutralShiftOp a g t₀)^[n + 1] f t =
        neutralShiftOp a g t₀ (neumannSeries a g t₀ f) t := by
    simp only [Function.iterate_succ_apply', neutralShiftOp_apply, neumannSeries_def]
    split_ifs with hge
    · have hgmem : g t ∈ Icc t₀ t₁ := ⟨hge, (hg_le t htm.1).trans htm.2⟩
      have _ := (hgt hgmem).of_abs
      rw [tsum_mul_left]
    · simp
  linarith

/-! ### Neutral differential equation structures and solution predicates -/

/-- A scalar linear neutral differential equation with `m` delay terms (equation (1.1)):
`x'(t) - a(t) x'(g(t)) = - ∑_{k=1}^m b_k(t) x(h_k(t))`. -/
structure NeutralEq (m : ℕ) where
  /-- Neutral coefficient `a(t)`. -/
  a : ℝ → ℝ
  /-- Delay coefficients `b_k(t)`. -/
  b : Fin m → ℝ → ℝ
  /-- Neutral delay argument `g(t)`. -/
  g : ℝ → ℝ
  /-- Non-neutral delay arguments `h_k(t)`. -/
  h : Fin m → ℝ → ℝ
  /-- Upper bound `σ > 0` on the neutral delay `t - g(t)`. -/
  σ : ℝ
  /-- Upper bounds `τ_k > 0` on the non-neutral delays `t - h_k(t)`. -/
  τ : Fin m → ℝ

/-- Constructor for the single-delay equation (1.1) / (4.5) (`m = 1`):
`x'(t) - a(t) x'(g(t)) = -b(t) x(h(t))`. -/
def NeutralEq.ofScalar (a b g h : ℝ → ℝ) (σ τ : ℝ) : NeutralEq 1 where
  a := a
  b := fun _ => b
  g := g
  h := fun _ => h
  σ := σ
  τ := fun _ => τ

/-- Standing admissibility hypotheses for equation (1.1) on `[t₀, ∞)` (Section 2, lines 183–192). -/
structure NeutralEq.Admissible {m : ℕ} (E : NeutralEq m) (t₀ : ℝ) : Prop where
  /-- `a` is Lebesgue measurable on `[t₀, ∞)`. -/
  meas_a : NullMeasurable E.a (volume.restrict (Ici t₀))
  /-- Each `b_k` is Lebesgue measurable on `[t₀, ∞)`. -/
  meas_b : ∀ k, NullMeasurable (E.b k) (volume.restrict (Ici t₀))
  /-- `g` is Lebesgue measurable on `[t₀, ∞)`. -/
  meas_g : NullMeasurable E.g (volume.restrict (Ici t₀))
  /-- Each `h_k` is Lebesgue measurable on `[t₀, ∞)`. -/
  meas_h : ∀ k, NullMeasurable (E.h k) (volume.restrict (Ici t₀))
  /-- `a` is essentially bounded on `[t₀, ∞)`. -/
  bdd_a : EssBoundedOn E.a (Ici t₀)
  /-- Essential supremum bound `‖a‖_[t₀,∞) < 1` (equation (1.2)). -/
  norm_a_lt_one : essSupNorm E.a (Ici t₀) < 1
  /-- Each `b_k` is essentially bounded on `[t₀, ∞)`. -/
  bdd_b : ∀ k, EssBoundedOn (E.b k) (Ici t₀)
  /-- Null-set preimage condition (1.3): `mes E = 0 → mes g⁻¹(E) = 0`. -/
  qmp_g : QuasiMeasurePreserving E.g (volume.restrict (Ici t₀)) volume
  /-- Positivity of the neutral delay bound `σ > 0`. -/
  σ_pos : 0 < E.σ
  /-- Positivity of the delay bounds `τ_k > 0`. -/
  τ_pos : ∀ k, 0 < E.τ k
  /-- Boundedness of the neutral delay: `0 ≤ t - g(t) ≤ σ` for `t ≥ t₀`. -/
  g_bounds : ∀ t ≥ t₀, 0 ≤ t - E.g t ∧ t - E.g t ≤ E.σ
  /-- Boundedness of the non-neutral delays: `0 ≤ t - h_k(t) ≤ τ_k` for `t ≥ t₀`. -/
  h_bounds : ∀ k, ∀ t ≥ t₀, 0 ≤ t - E.h k t ∧ t - E.h k t ≤ E.τ k

lemma NeutralEq.Admissible.mono {m : ℕ} {E : NeutralEq m} {t₀ s : ℝ}
    (hE : E.Admissible t₀) (hts : t₀ ≤ s) : E.Admissible s where
  meas_a := nullMeasurable_restrict_mono (Ici_subset_Ici.mpr hts) hE.meas_a
  meas_b := fun k => nullMeasurable_restrict_mono (Ici_subset_Ici.mpr hts) (hE.meas_b k)
  meas_g := nullMeasurable_restrict_mono (Ici_subset_Ici.mpr hts) hE.meas_g
  meas_h := fun k => nullMeasurable_restrict_mono (Ici_subset_Ici.mpr hts) (hE.meas_h k)
  bdd_a := essBoundedOn_mono_set (Ici_subset_Ici.mpr hts) hE.bdd_a
  norm_a_lt_one :=
    (essSupNorm_mono_set (Ici_subset_Ici.mpr hts) hE.bdd_a).trans_lt hE.norm_a_lt_one
  bdd_b := fun k => essBoundedOn_mono_set (Ici_subset_Ici.mpr hts) (hE.bdd_b k)
  qmp_g := QuasiMeasurePreserving.mono_left hE.qmp_g
    (Measure.absolutelyContinuous_of_le (Measure.restrict_mono (Ici_subset_Ici.mpr hts) le_rfl))
  σ_pos := hE.σ_pos
  τ_pos := hE.τ_pos
  g_bounds := fun t ht => hE.g_bounds t (hts.trans ht)
  h_bounds := fun k t ht => hE.h_bounds k t (hts.trans ht)

/-- Locally essentially bounded Lebesgue-measurable forcing `f` and bounded Borel initial
functions `φ, ψ` for the IVP (2.1)–(2.2) (Section 2, lines 209–211). -/
structure InitialData (t₀ : ℝ) (f φ ψ : ℝ → ℝ) : Prop where
  /-- `f` is Lebesgue measurable on `[t₀, ∞)`. -/
  meas_f : NullMeasurable f (volume.restrict (Ici t₀))
  /-- `f` is locally essentially bounded on `[t₀, ∞)`. -/
  locBdd_f : ∀ t₁ ≥ t₀, EssBoundedOn f (Icc t₀ t₁)
  /-- `φ` is Borel measurable. -/
  meas_φ : Measurable φ
  /-- `φ` is bounded on `(-∞, t₀]`. -/
  bdd_φ : ∃ C, ∀ t ≤ t₀, |φ t| ≤ C
  /-- `ψ` is Borel measurable. -/
  meas_ψ : Measurable ψ
  /-- `ψ` is bounded on `(-∞, t₀)`. -/
  bdd_ψ : ∃ C, ∀ t < t₀, |ψ t| ≤ C

/-- A solution `x : ℝ → ℝ` of the non-homogeneous IVP (2.1)–(2.2) (Definition 1, lines 216–222):
`x` is locally absolutely continuous on `[t₀, ∞)` with locally essentially bounded derivative,
`x(t) = φ(t)` for `t ≤ t₀`, and `(2.1)` holds for a.e. `t ≥ t₀` with `x'(g(t)) = ψ(g(t))`
whenever `g(t) < t₀`. -/
def IsSolution {m : ℕ} (E : NeutralEq m) (t₀ : ℝ) (f φ ψ x : ℝ → ℝ) : Prop :=
  ODE.IsLocallyACOnIci x t₀ ∧
  (∀ t₁ ≥ t₀, EssBoundedOn (deriv x) (Icc t₀ t₁)) ∧
  (∀ t ≤ t₀, x t = φ t) ∧
  (∀ᵐ t ∂volume.restrict (Ici t₀),
    deriv x t - E.a t * (if E.g t < t₀ then ψ (E.g t) else deriv x (E.g t)) +
      ∑ k : Fin m, E.b k t * x (E.h k t) = f t)

lemma isSolution_iff {m : ℕ} (E : NeutralEq m) (t₀ : ℝ) (f φ ψ x : ℝ → ℝ) :
    IsSolution E t₀ f φ ψ x ↔
      ODE.IsLocallyACOnIci x t₀ ∧
      (∀ t₁ ≥ t₀, EssBoundedOn (deriv x) (Icc t₀ t₁)) ∧
      (∀ t ≤ t₀, x t = φ t) ∧
      (∀ᵐ t ∂volume.restrict (Ici t₀),
        deriv x t - E.a t * (if E.g t < t₀ then ψ (E.g t) else deriv x (E.g t)) +
          ∑ k : Fin m, E.b k t * x (E.h k t) = f t) := by
  rfl

/-- Indicator initial function for the fundamental function `X(·, s)`: `1` at `s`, `0` elsewhere. -/
noncomputable def fundInit (s : ℝ) (t : ℝ) : ℝ := if t = s then 1 else 0

@[simp]
lemma fundInit_self (s : ℝ) : fundInit s s = 1 := by
  simp [fundInit]

lemma fundInit_of_ne {s t : ℝ} (h : t ≠ s) : fundInit s t = 0 := by
  simp [fundInit, h]

lemma measurable_fundInit (s : ℝ) : Measurable (fundInit s) :=
  Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
    measurable_const measurable_const

/-- Fundamental function `X(t, s)` of equation (1.1) (Definition 1, lines 226–232). -/
def IsFundamentalFunction {m : ℕ} (E : NeutralEq m) (t₀ : ℝ) (X : ℝ → ℝ → ℝ) : Prop :=
  ∀ s ≥ t₀, IsSolution E s 0 (fundInit s) 0 (fun t => X t s)

lemma isFundamentalFunction_iff {m : ℕ} (E : NeutralEq m) (t₀ : ℝ) (X : ℝ → ℝ → ℝ) :
    IsFundamentalFunction E t₀ X ↔
      ∀ s ≥ t₀, IsSolution E s 0 (fundInit s) 0 (fun t => X t s) := by
  rfl

/-! ### Borel-measurable representatives on `[t₀, ∞)` -/

/-- A Borel-measurable representative of `f` equal to `f` a.e. on `[t₀, ∞)`. -/
noncomputable def borelFun (f : ℝ → ℝ) (t₀ : ℝ) : ℝ → ℝ :=
  @dite _ (NullMeasurable f (volume.restrict (Ici t₀))) (Classical.propDecidable _)
    (fun hf => hf.aemeasurable.mk f) (fun _ => 0)

lemma measurable_borelFun (f : ℝ → ℝ) (t₀ : ℝ) : Measurable (borelFun f t₀) := by
  classical
  dsimp only [borelFun]
  split_ifs with hf
  · exact hf.aemeasurable.measurable_mk
  · exact measurable_const

lemma borelFun_ae_eq {f : ℝ → ℝ} {t₀ : ℝ}
    (hf : NullMeasurable f (volume.restrict (Ici t₀))) :
    borelFun f t₀ =ᵐ[volume.restrict (Ici t₀)] f := by
  classical
  dsimp only [borelFun]
  split_ifs
  exact hf.aemeasurable.ae_eq_mk.symm

/-- Borel-measurable representative of `E` preserving admissibility and `[t - σ, t]`/`[t - τ_k, t]`
delay bounds everywhere. -/
noncomputable def borelNeutralEq {m : ℕ} (E : NeutralEq m) (t₀ : ℝ) : NeutralEq m where
  a := borelFun E.a t₀
  b k := borelFun (E.b k) t₀
  g t := max (t - E.σ) (min t (borelFun E.g t₀ t))
  h k t := max (t - E.τ k) (min t (borelFun (E.h k) t₀ t))
  σ := E.σ
  τ := E.τ

lemma measurable_borelNeutralEq_a {m : ℕ} (E : NeutralEq m) (t₀ : ℝ) :
    Measurable (borelNeutralEq E t₀).a :=
  measurable_borelFun E.a t₀

lemma measurable_borelNeutralEq_b {m : ℕ} (E : NeutralEq m) (t₀ : ℝ) (k : Fin m) :
    Measurable ((borelNeutralEq E t₀).b k) :=
  measurable_borelFun (E.b k) t₀

lemma measurable_borelNeutralEq_g {m : ℕ} (E : NeutralEq m) (t₀ : ℝ) :
    Measurable (borelNeutralEq E t₀).g :=
  (measurable_id.sub measurable_const).max (measurable_id.min (measurable_borelFun E.g t₀))

lemma measurable_borelNeutralEq_h {m : ℕ} (E : NeutralEq m) (t₀ : ℝ) (k : Fin m) :
    Measurable ((borelNeutralEq E t₀).h k) :=
  (measurable_id.sub measurable_const).max (measurable_id.min (measurable_borelFun (E.h k) t₀))

lemma borelNeutralEq_a_ae {m : ℕ} {E : NeutralEq m} {t₀ : ℝ} (hE : E.Admissible t₀) :
    (borelNeutralEq E t₀).a =ᵐ[volume.restrict (Ici t₀)] E.a :=
  borelFun_ae_eq hE.meas_a

lemma borelNeutralEq_b_ae {m : ℕ} {E : NeutralEq m} {t₀ : ℝ} (hE : E.Admissible t₀)
    (k : Fin m) : (borelNeutralEq E t₀).b k =ᵐ[volume.restrict (Ici t₀)] E.b k :=
  borelFun_ae_eq (hE.meas_b k)

lemma borelNeutralEq_g_ae {m : ℕ} {E : NeutralEq m} {t₀ : ℝ} (hE : E.Admissible t₀) :
    (borelNeutralEq E t₀).g =ᵐ[volume.restrict (Ici t₀)] E.g := by
  filter_upwards [borelFun_ae_eq hE.meas_g, ae_restrict_mem measurableSet_Ici] with t ht hm
  have hb := hE.g_bounds t hm
  dsimp only [borelNeutralEq]
  rw [ht, min_eq_right (by linarith), max_eq_right (by linarith)]

lemma borelNeutralEq_h_ae {m : ℕ} {E : NeutralEq m} {t₀ : ℝ} (hE : E.Admissible t₀)
    (k : Fin m) : (borelNeutralEq E t₀).h k =ᵐ[volume.restrict (Ici t₀)] E.h k := by
  filter_upwards [borelFun_ae_eq (hE.meas_h k), ae_restrict_mem measurableSet_Ici] with t ht hm
  have hb := hE.h_bounds k t hm
  dsimp only [borelNeutralEq]
  rw [ht, min_eq_right (by linarith), max_eq_right (by linarith)]

lemma borelNeutralEq_admissible {m : ℕ} {E : NeutralEq m} {t₀ : ℝ} (hE : E.Admissible t₀) :
    (borelNeutralEq E t₀).Admissible t₀ where
  meas_a := (measurable_borelNeutralEq_a E t₀).nullMeasurable
  meas_b k := (measurable_borelNeutralEq_b E t₀ k).nullMeasurable
  meas_g := (measurable_borelNeutralEq_g E t₀).nullMeasurable
  meas_h k := (measurable_borelNeutralEq_h E t₀ k).nullMeasurable
  bdd_a := by
    refine essBoundedOn_of_abs_le_ae hE.bdd_a ?_
    filter_upwards [borelNeutralEq_a_ae hE] with t ht; rw [ht]
  norm_a_lt_one := by
    rw [essSupNorm_congr_ae (borelNeutralEq_a_ae hE)]; exact hE.norm_a_lt_one
  bdd_b k := by
    refine essBoundedOn_of_abs_le_ae (hE.bdd_b k) ?_
    filter_upwards [borelNeutralEq_b_ae hE k] with t ht; rw [ht]
  qmp_g := ⟨(measurable_borelNeutralEq_g E t₀).aemeasurable, by
    change Measure.map (borelNeutralEq E t₀).g (volume.restrict (Ici t₀)) ≪ volume
    rw [Measure.map_congr (borelNeutralEq_g_ae hE)]
    exact hE.qmp_g.absolutelyContinuous⟩
  σ_pos := hE.σ_pos
  τ_pos := hE.τ_pos
  g_bounds t _ := by
    dsimp only [borelNeutralEq]
    constructor
    · exact sub_nonneg.mpr (max_le (by linarith [hE.σ_pos]) (min_le_left _ _))
    · linarith [le_max_left (t - E.σ) (min t (borelFun E.g t₀ t))]
  h_bounds k t _ := by
    dsimp only [borelNeutralEq]
    constructor
    · exact sub_nonneg.mpr (max_le (by linarith [hE.τ_pos k]) (min_le_left _ _))
    · linarith [le_max_left (t - E.τ k) (min t (borelFun (E.h k) t₀ t))]

lemma isSolution_borelNeutralEq_iff {m : ℕ} {E : NeutralEq m} {t₀ s : ℝ}
    {f f' φ ψ x : ℝ → ℝ} (hE : E.Admissible t₀) (hs : t₀ ≤ s)
    (hf : f =ᵐ[volume.restrict (Ici s)] f') :
    IsSolution E s f φ ψ x ↔ IsSolution (borelNeutralEq E t₀) s f' φ ψ x := by
  have hac : volume.restrict (Ici s) ≤ volume.restrict (Ici t₀) :=
    Measure.restrict_mono (Ici_subset_Ici.mpr hs) le_rfl
  have ha := ae_mono hac (borelNeutralEq_a_ae hE)
  have hb : ∀ᵐ t ∂volume.restrict (Ici s),
      ∀ k : Fin m, (borelNeutralEq E t₀).b k t = E.b k t :=
    ae_all_iff.mpr fun k => ae_mono hac (borelNeutralEq_b_ae hE k)
  have hg := ae_mono hac (borelNeutralEq_g_ae hE)
  have hh : ∀ᵐ t ∂volume.restrict (Ici s),
      ∀ k : Fin m, (borelNeutralEq E t₀).h k t = E.h k t :=
    ae_all_iff.mpr fun k => ae_mono hac (borelNeutralEq_h_ae hE k)
  simp only [isSolution_iff]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨h1, h2, h3, ?_⟩
  · filter_upwards [h4, hf, ha, hb, hg, hh] with t ht hft hat hbt hgt hht
    simp only [hat, hgt]
    rw [← hft, ← ht]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hbt k, hht k]
  · filter_upwards [h4, hf, ha, hb, hg, hh] with t ht hft hat hbt hgt hht
    rw [← hat, ← hgt, hft, ← ht]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hbt k, hht k]

lemma isFundamentalFunction_borelNeutralEq_iff {m : ℕ} {E : NeutralEq m} {t₀ : ℝ}
    {X : ℝ → ℝ → ℝ} (hE : E.Admissible t₀) :
    IsFundamentalFunction E t₀ X ↔ IsFundamentalFunction (borelNeutralEq E t₀) t₀ X := by
  simp only [isFundamentalFunction_iff]
  constructor <;> intro h s hs
  · exact (isSolution_borelNeutralEq_iff hE hs Filter.EventuallyEq.rfl).mp (h s hs)
  · exact (isSolution_borelNeutralEq_iff hE hs Filter.EventuallyEq.rfl).mpr (h s hs)

lemma ae_neumannSeries_borelNeutralEq {m : ℕ} {E : NeutralEq m} {t₀ : ℝ} {r r' : ℝ → ℝ}
    (hE : E.Admissible t₀) (hr : r =ᵐ[volume.restrict (Ici t₀)] r') :
    neumannSeries E.a E.g t₀ r =ᵐ[volume.restrict (Ici t₀)]
      neumannSeries (borelNeutralEq E t₀).a (borelNeutralEq E t₀).g t₀ r' := by
  have ha := borelNeutralEq_a_ae hE
  have hg := borelNeutralEq_g_ae hE
  have hiter : ∀ n : ℕ, (neutralShiftOp E.a E.g t₀)^[n] r =ᵐ[volume.restrict (Ici t₀)]
      (neutralShiftOp (borelNeutralEq E t₀).a (borelNeutralEq E t₀).g t₀)^[n] r' := by
    intro n; induction n with
    | zero => exact hr
    | succ n ih =>
      have hcomp := ae_comp_of_qmp hE.qmp_g measurableSet_Ici ih
      filter_upwards [ha, hg, hcomp] with t hat hgt hyt
      simp only [Function.iterate_succ_apply', neutralShiftOp_apply]
      rw [hat, hgt]
      split_ifs with hge
      · rw [hyt hge]
      · rfl
  filter_upwards [ae_all_iff.mpr hiter] with t ht
  simp only [neumannSeries_def]
  exact tsum_congr ht

/-- Uniform exponential stability of equation (1.1) on `[tBase, ∞)`
(Definition 2, lines 234–245). -/
def IsUniformlyExpStable {m : ℕ} (E : NeutralEq m) (tBase : ℝ) : Prop :=
  ∃ M > 0, ∃ γ > 0, ∀ t₀ ≥ tBase, ∀ φ ψ : ℝ → ℝ,
    InitialData t₀ 0 φ ψ →
    ∀ x : ℝ → ℝ, IsSolution E t₀ 0 φ ψ x →
    ∀ t ≥ t₀,
      |x t| ≤ M * Real.exp (-γ * (t - t₀)) *
        sSup ((fun s => |φ s| + |ψ s|) '' Iic t₀)

lemma isUniformlyExpStable_iff {m : ℕ} (E : NeutralEq m) (tBase : ℝ) :
    IsUniformlyExpStable E tBase ↔
      ∃ M > 0, ∃ γ > 0, ∀ t₀ ≥ tBase, ∀ φ ψ : ℝ → ℝ,
        InitialData t₀ 0 φ ψ →
        ∀ x : ℝ → ℝ, IsSolution E t₀ 0 φ ψ x →
        ∀ t ≥ t₀,
          |x t| ≤ M * Real.exp (-γ * (t - t₀)) *
            sSup ((fun s => |φ s| + |ψ s|) '' Iic t₀) := by
  rfl

/-- Exponential estimate for a fundamental function `X(t, s)` (Definition 2, lines 246–248). -/
def HasExpEstimate (X : ℝ → ℝ → ℝ) (t₀ : ℝ) : Prop :=
  ∃ M₀ > 0, ∃ γ₀ > 0, ∀ s ≥ t₀, ∀ t ≥ s, |X t s| ≤ M₀ * Real.exp (-γ₀ * (t - s))

lemma hasExpEstimate_iff (X : ℝ → ℝ → ℝ) (t₀ : ℝ) :
    HasExpEstimate X t₀ ↔
      ∃ M₀ > 0, ∃ γ₀ > 0, ∀ s ≥ t₀, ∀ t ≥ s,
        |X t s| ≤ M₀ * Real.exp (-γ₀ * (t - s)) := by
  rfl

/-! ### Auxiliary equation (2.7) for Lemma 1 -/

/-- Auxiliary neutral equation with non-delay term (equation (2.7), lines 303–309):
`y'(t) - a₀(t) y'(g(t)) = c(t) y(t) - ∑_{k=0}^m d_k(t) y(h_k(t))`. -/
structure AuxNeutralEq (m : ℕ) where
  /-- Neutral coefficient `a₀(t)`. -/
  a₀ : ℝ → ℝ
  /-- Non-delay coefficient `c(t)`. -/
  c : ℝ → ℝ
  /-- Delay coefficients `d_k(t)` for `k = 0, …, m`. -/
  d : Fin (m + 1) → ℝ → ℝ
  /-- Neutral delay argument `g(t)`. -/
  g : ℝ → ℝ
  /-- Delay arguments `h_k(t)` for `k = 0, …, m`. -/
  h : Fin (m + 1) → ℝ → ℝ
  /-- Neutral delay bound `σ > 0`. -/
  σ : ℝ
  /-- Delay bounds `τ_k ≥ 0` (positive in standing assumptions). -/
  τ : Fin (m + 1) → ℝ

/-- Sum of delay coefficients `d(t) := ∑_{k=0}^m d_k(t)` (line 309). -/
def AuxNeutralEq.totalD {m : ℕ} (A : AuxNeutralEq m) (t : ℝ) : ℝ :=
  ∑ k : Fin (m + 1), A.d k t

@[simp]
lemma AuxNeutralEq.totalD_apply {m : ℕ} (A : AuxNeutralEq m) (t : ℝ) :
    A.totalD t = ∑ k : Fin (m + 1), A.d k t := by
  rfl

/-- Admissibility hypotheses for the auxiliary equation (3.1) on `[t₀, ∞)`. -/
structure AuxNeutralEq.Admissible {m : ℕ} (A : AuxNeutralEq m) (t₀ : ℝ) : Prop where
  /-- `a₀` is Lebesgue measurable on `[t₀, ∞)`. -/
  meas_a₀ : NullMeasurable A.a₀ (volume.restrict (Ici t₀))
  /-- `c` is Lebesgue measurable on `[t₀, ∞)`. -/
  meas_c : NullMeasurable A.c (volume.restrict (Ici t₀))
  /-- Each `d_k` is Lebesgue measurable on `[t₀, ∞)`. -/
  meas_d : ∀ k, NullMeasurable (A.d k) (volume.restrict (Ici t₀))
  /-- `g` is Lebesgue measurable on `[t₀, ∞)`. -/
  meas_g : NullMeasurable A.g (volume.restrict (Ici t₀))
  /-- Each `h_k` is Lebesgue measurable on `[t₀, ∞)`. -/
  meas_h : ∀ k, NullMeasurable (A.h k) (volume.restrict (Ici t₀))
  /-- `a₀` is essentially bounded on `[t₀, ∞)`. -/
  bdd_a₀ : EssBoundedOn A.a₀ (Ici t₀)
  /-- `‖a₀‖_[t₀,∞) < 1`. -/
  norm_a₀_lt_one : essSupNorm A.a₀ (Ici t₀) < 1
  /-- `c` is essentially bounded on `[t₀, ∞)`. -/
  bdd_c : EssBoundedOn A.c (Ici t₀)
  /-- Each `d_k` is essentially bounded on `[t₀, ∞)`. -/
  bdd_d : ∀ k, EssBoundedOn (A.d k) (Ici t₀)
  /-- Null-set preimage condition for `g`. -/
  qmp_g : QuasiMeasurePreserving A.g (volume.restrict (Ici t₀)) volume
  /-- `σ > 0`. -/
  σ_pos : 0 < A.σ
  /-- `τ_k ≥ 0`. -/
  τ_nonneg : ∀ k, 0 ≤ A.τ k
  /-- `0 ≤ t - g(t) ≤ σ` for `t ≥ t₀`. -/
  g_bounds : ∀ t ≥ t₀, 0 ≤ t - A.g t ∧ t - A.g t ≤ A.σ
  /-- `0 ≤ t - h_k(t) ≤ τ_k` for `t ≥ t₀`. -/
  h_bounds : ∀ k, ∀ t ≥ t₀, 0 ≤ t - A.h k t ∧ t - A.h k t ≤ A.τ k

/-- Fundamental solution `y = Y(·, s)` of the auxiliary equation (3.1) starting at `s`. -/
def IsAuxFundamentalSol {m : ℕ} (A : AuxNeutralEq m) (s : ℝ) (y : ℝ → ℝ) : Prop :=
  ODE.IsLocallyACOnIci y s ∧
  (∀ t₁ ≥ s, EssBoundedOn (deriv y) (Icc s t₁)) ∧
  (∀ t < s, y t = 0) ∧
  y s = 1 ∧
  (∀ᵐ t ∂volume.restrict (Ici s),
    deriv y t - (if s ≤ A.g t then A.a₀ t * deriv y (A.g t) else 0) =
      A.c t * y t - ∑ k : Fin (m + 1), A.d k t * y (A.h k t))

lemma isAuxFundamentalSol_iff {m : ℕ} (A : AuxNeutralEq m) (s : ℝ) (y : ℝ → ℝ) :
    IsAuxFundamentalSol A s y ↔
      ODE.IsLocallyACOnIci y s ∧
      (∀ t₁ ≥ s, EssBoundedOn (deriv y) (Icc s t₁)) ∧
      (∀ t < s, y t = 0) ∧
      y s = 1 ∧
      (∀ᵐ t ∂volume.restrict (Ici s),
        deriv y t - (if s ≤ A.g t then A.a₀ t * deriv y (A.g t) else 0) =
          A.c t * y t - ∑ k : Fin (m + 1), A.d k t * y (A.h k t)) := by
  rfl

/-- The contraction constant `K₀` of Lemma 1 (equation (2.8), lines 314–315). -/
noncomputable def AuxNeutralEq.K0 {m : ℕ} (A : AuxNeutralEq m) (t₀ : ℝ) : ℝ :=
  ((essSupNorm A.c (Ici t₀) + ∑ k : Fin (m + 1), essSupNorm (A.d k) (Ici t₀)) /
      (1 - essSupNorm A.a₀ (Ici t₀))) *
    (essSupNorm (fun t => A.a₀ t / (A.totalD t - A.c t)) (Ici t₀) +
      ∑ k : Fin (m + 1), A.τ k *
        essSupNorm (fun t => A.d k t / (A.totalD t - A.c t)) (Ici t₀))

lemma AuxNeutralEq.K0_def {m : ℕ} (A : AuxNeutralEq m) (t₀ : ℝ) :
    A.K0 t₀ =
      ((essSupNorm A.c (Ici t₀) + ∑ k : Fin (m + 1), essSupNorm (A.d k) (Ici t₀)) /
          (1 - essSupNorm A.a₀ (Ici t₀))) *
        (essSupNorm (fun t => A.a₀ t / (A.totalD t - A.c t)) (Ici t₀) +
          ∑ k : Fin (m + 1), A.τ k *
            essSupNorm (fun t => A.d k t / (A.totalD t - A.c t)) (Ici t₀)) := by
  rfl

/-! ### Constants for Theorem 1 and Theorem 2 -/

/-- Auxiliary function `p(t)` in Theorem 1 (equation (3.1), line 367). -/
noncomputable def thm41P {m : ℕ} (E : NeutralEq m) (lam : ℝ) (t : ℝ) : ℝ :=
  (∑ k : Fin m, Real.exp (lam * (t - E.h k t)) * E.b k t) +
    lam * E.a t * Real.exp (lam * (t - E.g t)) - lam

@[simp]
lemma thm41P_apply {m : ℕ} (E : NeutralEq m) (lam : ℝ) (t : ℝ) :
    thm41P E lam t =
      (∑ k : Fin m, Real.exp (lam * (t - E.h k t)) * E.b k t) +
        lam * E.a t * Real.exp (lam * (t - E.g t)) - lam := by
  rfl

/-- Constant `M₁` in Theorem 1 (equation (3.2), lines 372–375). -/
noncomputable def thm41M1 {m : ℕ} (E : NeutralEq m) (t₀ lam : ℝ) : ℝ :=
  ((lam + (∑ k : Fin m, Real.exp (lam * E.τ k) * essSupNorm (E.b k) (Ici t₀)) +
      lam * Real.exp (lam * E.σ) * essSupNorm E.a (Ici t₀)) /
    (1 - Real.exp (lam * E.σ) * essSupNorm E.a (Ici t₀))) *
  (essSupNorm (fun t => E.a t / thm41P E lam t) (Ici t₀) *
      (1 + lam * E.σ) * Real.exp (lam * E.σ) +
    ∑ k : Fin m,
      essSupNorm (fun t => E.b k t / thm41P E lam t) (Ici t₀) *
        Real.exp (lam * E.τ k) * E.τ k)

lemma thm41M1_def {m : ℕ} (E : NeutralEq m) (t₀ lam : ℝ) :
    thm41M1 E t₀ lam =
      ((lam + (∑ k : Fin m, Real.exp (lam * E.τ k) * essSupNorm (E.b k) (Ici t₀)) +
          lam * Real.exp (lam * E.σ) * essSupNorm E.a (Ici t₀)) /
        (1 - Real.exp (lam * E.σ) * essSupNorm E.a (Ici t₀))) *
      (essSupNorm (fun t => E.a t / thm41P E lam t) (Ici t₀) *
          (1 + lam * E.σ) * Real.exp (lam * E.σ) +
        ∑ k : Fin m,
          essSupNorm (fun t => E.b k t / thm41P E lam t) (Ici t₀) *
            Real.exp (lam * E.τ k) * E.τ k) := by
  rfl

/-- Constant `M₀ := (1 - M₁)⁻¹` in Theorem 1 (line 389). -/
noncomputable def thm41M0 {m : ℕ} (E : NeutralEq m) (t₀ lam : ℝ) : ℝ :=
  (1 - thm41M1 E t₀ lam)⁻¹

lemma thm41M0_def {m : ℕ} (E : NeutralEq m) (t₀ lam : ℝ) :
    thm41M0 E t₀ lam = (1 - thm41M1 E t₀ lam)⁻¹ := by
  rfl

/-- Total non-neutral coefficient `b(t) := ∑_{k=1}^m b_k(t)` in Theorem 2 (line 457). -/
def NeutralEq.totalB {m : ℕ} (E : NeutralEq m) (t : ℝ) : ℝ :=
  ∑ k : Fin m, E.b k t

@[simp]
lemma NeutralEq.totalB_apply {m : ℕ} (E : NeutralEq m) (t : ℝ) :
    E.totalB t = ∑ k : Fin m, E.b k t := by
  rfl

/-- The stability test quantity of Theorem 2 (lines 461–462). -/
noncomputable def thm42Test {m : ℕ} (E : NeutralEq m) (t₀ : ℝ) : ℝ :=
  ((∑ k : Fin m, essSupNorm (E.b k) (Ici t₀)) / (1 - essSupNorm E.a (Ici t₀))) *
    (essSupNorm (fun t => E.a t / E.totalB t) (Ici t₀) +
      ∑ k : Fin m, E.τ k * essSupNorm (fun t => E.b k t / E.totalB t) (Ici t₀))

lemma thm42Test_def {m : ℕ} (E : NeutralEq m) (t₀ : ℝ) :
    thm42Test E t₀ =
      ((∑ k : Fin m, essSupNorm (E.b k) (Ici t₀)) / (1 - essSupNorm E.a (Ici t₀))) *
        (essSupNorm (fun t => E.a t / E.totalB t) (Ici t₀) +
          ∑ k : Fin m, E.τ k *
            essSupNorm (fun t => E.b k t / E.totalB t) (Ici t₀)) := by
  rfl

lemma measurable_of_zero_Iio_continuousOn_Ici {s : ℝ} {z : ℝ → ℝ}
    (hcont : ContinuousOn z (Ici s)) (hzero : ∀ t < s, z t = 0) : Measurable z := by
  have hcont_ext : Continuous (fun t => z (max t s)) :=
    hcont.comp_continuous (continuous_id.max continuous_const) (fun _ => le_max_right _ _)
  rw [show z = fun t => if s ≤ t then z (max t s) else 0 by
    ext t; split_ifs with ht
    · rw [max_eq_left ht]
    · exact hzero t (lt_of_not_ge ht)]
  exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    hcont_ext.measurable measurable_const

lemma essSupNorm_Icc_self (z : ℝ → ℝ) (s : ℝ) : essSupNorm z (Icc s s) = 0 := by
  refine le_antisymm (essSupNorm_le_of_ae_le le_rfl ?_) (essSupNorm_nonneg _ _)
  rw [Measure.restrict_eq_zero.mpr (by rw [Icc_self, Real.volume_singleton])]; simp

lemma neumannSeries_zero_a (g : ℝ → ℝ) (t₀ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    neumannSeries (0 : ℝ → ℝ) g t₀ f t = f t := by
  rw [neumannSeries_def]
  have hiter : ∀ n : ℕ, (neutralShiftOp (0 : ℝ → ℝ) g t₀)^[n] f t = if n = 0 then f t else 0 := by
    intro n; cases n with
    | zero => simp
    | succ k => rw [Function.iterate_succ_apply', neutralShiftOp_apply]; simp
  simp_rw [hiter]; exact tsum_ite_eq (0 : ℕ) (fun _ => f t)

lemma essBoundedOn_div_of_ge {f d : ℝ → ℝ} {tBase c : ℝ}
    (hc : 0 < c) (hd : ∀ t ≥ tBase, c ≤ d t) (hf : EssBoundedOn f (Ici tBase)) :
    EssBoundedOn (fun t => f t / d t) (Ici tBase) := by
  refine essBoundedOn_of_ae_le (C := essSupNorm f (Ici tBase) / c) ?_
  filter_upwards [ae_abs_le_essSupNorm hf, ae_restrict_mem measurableSet_Ici] with t hft ht
  rw [abs_div, abs_of_pos (hc.trans_le (hd t ht))]
  exact div_le_div₀ (essSupNorm_nonneg _ _) hft hc (hd t ht)

lemma contraction_apriori {Z F c₀ q K : ℝ}
    (hF : 0 ≤ F) (hq : q < 1) (hZ : Z ≤ c₀ + q * Z + K * F) :
    Z ≤ max c₀ K / (1 - q) * (1 + F) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq
  have h1 : (1 - q) * Z ≤ max c₀ K * (1 + F) := by
    have := le_max_left c₀ K; have := le_max_right c₀ K; nlinarith
  calc Z = (1 - q) * Z / (1 - q) := by field_simp
    _ ≤ max c₀ K * (1 + F) / (1 - q) := div_le_div_of_nonneg_right h1 h1q.le
    _ = max c₀ K / (1 - q) * (1 + F) := by ring

end Papers.arxiv_2012_11491
