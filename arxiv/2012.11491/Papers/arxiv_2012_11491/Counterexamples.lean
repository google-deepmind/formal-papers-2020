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

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexamples and Non-Vacuity Witnesses

This module proves, under standard Lean axioms only:

1. `theorem4_1_literal_false`: a concrete disproof of the literal estimate `(3.3)` in Theorem 1
   on an admissible neutral equation with an explicit globally defined solution.
2. `theorem4_1_hypotheses_inhabited` and `theorem4_2_hypotheses_inhabited`: joint satisfiability
   witnesses for the standing and local hypotheses of Theorem 1 and Theorem 2 on non-degenerate
   neutral equations with nonzero neutral coefficient and nonzero delays.
3. `comparison_5_1_implies_cor4_2_false`: a concrete disproof of the Section 4 comparison prose
   claim that any of assumptions `(1.4)`–`(1.6)` implies the hypotheses of Corollary 2.
-/

public section

namespace Papers.arxiv_2012_11491

open MeasureTheory Set Filter
open scoped Topology ENNReal

/-! ### Literal Theorem 1 estimate RHS -/

/-- Literal right-hand side of equation `(3.3)` in Theorem 1. -/
noncomputable def thm41LiteralRHS {m : ℕ} (E : NeutralEq m) (t₀ lam : ℝ)
    (f φ ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  thm41M0 E t₀ lam * Real.exp (-lam * (t - t₀)) *
    (|φ t₀| +
      (Real.exp (lam * E.σ) - 1) / (lam * (1 - essSupNorm E.a (Ici t₀))) *
        essSupNorm E.a (Ici t₀) * essSupNorm ψ (Icc (t₀ - E.σ) t₀) +
      ∑ k : Fin m,
        (Real.exp (lam * E.τ k) - 1) / (lam * (1 - essSupNorm E.a (Ici t₀))) *
          essSupNorm (E.b k) (Ici t₀) * essSupNorm φ (Icc (t₀ - E.τ k) t₀)) +
  thm41M0 E t₀ lam / (lam * (1 - essSupNorm E.a (Ici t₀))) * essSupNorm f (Icc t₀ t)

/-- Definitional unfolding of `thm41LiteralRHS`. -/
lemma thm41LiteralRHS_def {m : ℕ} (E : NeutralEq m) (t₀ lam : ℝ)
    (f φ ψ : ℝ → ℝ) (t : ℝ) :
    thm41LiteralRHS E t₀ lam f φ ψ t =
      thm41M0 E t₀ lam * Real.exp (-lam * (t - t₀)) *
        (|φ t₀| +
          (Real.exp (lam * E.σ) - 1) / (lam * (1 - essSupNorm E.a (Ici t₀))) *
            essSupNorm E.a (Ici t₀) * essSupNorm ψ (Icc (t₀ - E.σ) t₀) +
          ∑ k : Fin m,
            (Real.exp (lam * E.τ k) - 1) / (lam * (1 - essSupNorm E.a (Ici t₀))) *
              essSupNorm (E.b k) (Ici t₀) * essSupNorm φ (Icc (t₀ - E.τ k) t₀)) +
      thm41M0 E t₀ lam / (lam * (1 - essSupNorm E.a (Ici t₀))) * essSupNorm f (Icc t₀ t) := by
  rfl

/-! ### Elementary measure, integrability, and exponential helpers -/

private lemma exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ (1 - x)⁻¹ := by
  have h1 : 1 - x ≤ (Real.exp x)⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-x)]
  simpa [inv_inv] using inv_anti₀ (sub_pos.mpr hx) h1

private lemma volume_preimage_sub_const (c : ℝ) (S : Set ℝ) :
    volume ((fun s : ℝ => s - c) ⁻¹' S) = volume S := by
  have hEq : (fun s : ℝ => s - c) = (fun s : ℝ => s + (-c)) := by ext s; ring
  rw [hEq]
  exact measure_preimage_add_right volume (-c) S

private lemma qmp_sub_const (c t₀ : ℝ) :
    QuasiMeasurePreserving (fun s : ℝ => s - c) (volume.restrict (Ici t₀)) volume := by
  have hm : Measurable (fun s : ℝ => s - c) := measurable_sub_const c
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun S hS hS0 => ?_⟩
  rw [Measure.map_apply hm hS]
  have h0 : volume ((fun s : ℝ => s - c) ⁻¹' S) = 0 := by rw [volume_preimage_sub_const, hS0]
  exact Measure.restrict_le_self.absolutelyContinuous h0

private lemma essSupNorm_const_Ici (c t₀ : ℝ) :
    essSupNorm (fun _ : ℝ => c) (Ici t₀) = |c| :=
  essSupNorm_const c (by simp [Real.volume_Ici])

private lemma essBoundedOn_const (c : ℝ) (S : Set ℝ) :
    EssBoundedOn (fun _ : ℝ => c) S :=
  essBoundedOn_of_ae_le (C := |c|) (Filter.Eventually.of_forall fun _ => le_rfl)

private lemma ae_not_mem_of_countable {S T : Set ℝ} (hS : S.Countable) :
    ∀ᵐ t ∂volume.restrict T, t ∉ S := by
  rw [ae_iff]
  have h0 : volume.restrict T S = 0 :=
    Measure.restrict_le_self.absolutelyContinuous (hS.measure_zero volume)
  exact measure_mono_null (fun _ ht => by simpa using ht) h0

private lemma integrableOn_Icc_of_split {f : ℝ → ℝ} {a c b C : ℝ} (hac : a < c) (hcb : c < b)
    (h1 : ContinuousOn f (Ioo a c)) (h2 : ContinuousOn f (Ioo c b))
    (hbdd : ∀ s ∈ Icc a b, |f s| ≤ C) :
    IntegrableOn f (Icc a b) volume := by
  have h1i : IntegrableOn f (Ioo a c) volume := by
    refine IntegrableOn.of_bound (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      (h1.aestronglyMeasurable measurableSet_Ioo) C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs]
    exact hbdd s ⟨hs.1.le, hs.2.le.trans hcb.le⟩
  have h2i : IntegrableOn f (Ioo c b) volume := by
    refine IntegrableOn.of_bound (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      (h2.aestronglyMeasurable measurableSet_Ioo) C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs]
    exact hbdd s ⟨hac.le.trans hs.1.le, hs.2.le⟩
  have hae : Icc a b =ᵐ[volume] (Ioo a c ∪ Ioo c b : Set ℝ) := by
    have hdiff : Icc a b \ (Ioo a c ∪ Ioo c b) ⊆ ({a, c, b} : Set ℝ) := by
      intro s ⟨hs, hnot⟩
      simp only [mem_union, mem_Ioo, not_or] at hnot
      simp only [mem_insert_iff, mem_singleton_iff]
      by_cases ha : s = a
      · exact Or.inl ha
      by_cases hc : s = c
      · exact Or.inr (Or.inl hc)
      by_cases hb : s = b
      · exact Or.inr (Or.inr hb)
      exfalso
      rcases lt_or_gt_of_ne hc with hlt | hgt
      · exact hnot.1 ⟨lt_of_le_of_ne hs.1 (Ne.symm ha), hlt⟩
      · exact hnot.2 ⟨hgt, lt_of_le_of_ne hs.2 hb⟩
    have hsub : (Ioo a c ∪ Ioo c b : Set ℝ) ⊆ Icc a b := by
      intro s hs
      rcases hs with hs | hs
      · exact ⟨hs.1.le, hs.2.le.trans hcb.le⟩
      · exact ⟨hac.le.trans hs.1.le, hs.2.le⟩
    have hnull : volume (Icc a b \ (Ioo a c ∪ Ioo c b)) = 0 :=
      measure_mono_null hdiff ((Set.to_countable _).measure_zero volume)
    refine Filter.eventuallyEqSet_iff.mpr ?_
    rw [ae_iff]
    refine measure_mono_null ?_ hnull
    intro s hs
    by_contra hnot
    apply hs
    constructor
    · intro hL; by_contra hR; exact hnot ⟨hL, hR⟩
    · exact fun hR => hsub hR
  exact (h1i.union h2i).congr_set_ae hae

/-! ### Counterexample construction for literal Theorem 1 estimate `(4.3)` -/

private noncomputable def ceG (s : ℝ) : ℝ :=
  if s < 1 / 100 then s - 1
  else if s ≤ 1 then (1 / 99 : ℝ) * (s - 1 / 100)
  else s - 1

private noncomputable def ceH (s : ℝ) : ℝ :=
  if s < 1 / 100 then s - 1 / 100 else s

private noncomputable def cePhi (s : ℝ) : ℝ :=
  if s < 0 then -1 else 0

private noncomputable def ceEq : NeutralEq 1 where
  a := fun _ => (1 / 10 : ℝ)
  b := fun _ _ => (1 : ℝ)
  g := ceG
  h := fun _ => ceH
  σ := 1
  τ := fun _ => 1 / 100

private lemma measurable_ceG : Measurable ceG := by
  unfold ceG
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    (measurable_id.sub measurable_const)
    (Measurable.ite (measurableSet_le measurable_id measurable_const)
      (measurable_const.mul (measurable_id.sub measurable_const))
      (measurable_id.sub measurable_const))

private lemma measurable_ceH : Measurable ceH := by
  unfold ceH
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    (measurable_id.sub measurable_const) measurable_id

private lemma measurable_cePhi : Measurable cePhi := by
  unfold cePhi
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    measurable_const measurable_const

private lemma qmp_ceG :
    QuasiMeasurePreserving ceG (volume.restrict (Ici 0)) volume := by
  refine ⟨measurable_ceG.aemeasurable, Measure.AbsolutelyContinuous.mk fun S hS hS0 => ?_⟩
  rw [Measure.map_apply measurable_ceG hS]
  have hsub : ceG ⁻¹' S ⊆
      ((fun s : ℝ => s - 1) ⁻¹' S) ∪
        ((fun s : ℝ => (1 / 99 : ℝ) * (s - 1 / 100)) ⁻¹' S) := by
    intro s hs
    simp only [mem_preimage, ceG] at hs
    split_ifs at hs
    · exact Or.inl hs
    · exact Or.inr hs
    · exact Or.inl hs
  have h1 : volume ((fun s : ℝ => s - 1) ⁻¹' S) = 0 := by rw [volume_preimage_sub_const, hS0]
  have h2 : volume ((fun s : ℝ => (1 / 99 : ℝ) * (s - 1 / 100)) ⁻¹' S) = 0 := by
    have hcomp : ((fun s : ℝ => (1 / 99 : ℝ) * (s - 1 / 100)) ⁻¹' S) =
        (fun s : ℝ => s - 1 / 100) ⁻¹' ((fun y : ℝ => (1 / 99 : ℝ) * y) ⁻¹' S) := rfl
    rw [hcomp, volume_preimage_sub_const,
      Real.volume_preimage_mul_left (by norm_num), hS0, mul_zero]
  exact Measure.restrict_le_self.absolutelyContinuous
    (measure_mono_null hsub (measure_union_null h1 h2))

private lemma ceG_bounds (s : ℝ) (_hs : 0 ≤ s) : 0 ≤ s - ceG s ∧ s - ceG s ≤ 1 := by
  unfold ceG
  split_ifs <;> constructor <;> linarith

private lemma ceH_bounds (s : ℝ) (_hs : 0 ≤ s) : 0 ≤ s - ceH s ∧ s - ceH s ≤ 1 / 100 := by
  unfold ceH
  split_ifs <;> constructor <;> linarith

private lemma ceEq_admissible : ceEq.Admissible 0 where
  meas_a := measurable_const
  meas_b _ := measurable_const
  meas_g := measurable_ceG.nullMeasurable
  meas_h _ := measurable_ceH.nullMeasurable
  bdd_a := essBoundedOn_const _ _
  norm_a_lt_one := by dsimp [ceEq]; rw [essSupNorm_const_Ici]; norm_num
  bdd_b _ := essBoundedOn_const _ _
  qmp_g := qmp_ceG
  σ_pos := by dsimp [ceEq]; norm_num
  τ_pos _ := by dsimp [ceEq]; norm_num
  g_bounds := ceG_bounds
  h_bounds _ := ceH_bounds

private lemma ce_initialData : InitialData 0 0 cePhi 0 where
  meas_f := measurable_const
  locBdd_f _ _ := essBoundedOn_const 0 _
  meas_φ := measurable_cePhi
  bdd_φ := ⟨1, fun t _ => by unfold cePhi; split_ifs <;> norm_num⟩
  meas_ψ := measurable_const
  bdd_ψ := ⟨0, fun _ _ => by simp⟩

private lemma essSupNorm_cePhi :
    essSupNorm cePhi (Icc (-(1 / 100 : ℝ)) 0) = 1 := by
  have hae : cePhi =ᵐ[volume.restrict (Icc (-(1 / 100 : ℝ)) 0)] fun _ => (-1 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_not_mem_of_countable (S := {(0 : ℝ)}) (countable_singleton 0)] with t ht htn
    have hlt : t < 0 := lt_of_le_of_ne ht.2 (by simpa using htn)
    simp [cePhi, hlt]
  rw [essSupNorm_congr_ae hae, essSupNorm_const (-1) (by rw [Real.volume_Icc]; norm_num)]
  norm_num

/-! ### Recursive construction of the exact global solution `ceX` -/

private noncomputable def ceUV : ℕ → (ℝ → ℝ) × (ℝ → ℝ)
  | 0 =>
    (fun s => if s < 1 / 100 then s
        else 1 / 10 + (1 / 100 - 1 / 10) * Real.exp (-(s - 1 / 100)),
      fun s => if s < 1 / 100 then 1
        else (1 / 10 - 1 / 100) * Real.exp (-(s - 1 / 100)))
  | n + 1 =>
    let uPrev := (ceUV n).1
    let vPrev := (ceUV n).2
    let uNext : ℝ → ℝ := fun s =>
      Real.exp (-s) * (uPrev 1 + (1 / 10 : ℝ) * ∫ r in (0 : ℝ)..s, Real.exp r * vPrev r)
    (uNext, fun s => (1 / 10 : ℝ) * vPrev s - uNext s)

private noncomputable def ceU (n : ℕ) (s : ℝ) : ℝ := (ceUV n).1 s

private noncomputable def ceV (n : ℕ) (s : ℝ) : ℝ := (ceUV n).2 s

private lemma ceU_zero (s : ℝ) :
    ceU 0 s = if s < 1 / 100 then s
      else 1 / 10 + (1 / 100 - 1 / 10) * Real.exp (-(s - 1 / 100)) := rfl

private lemma ceV_zero (s : ℝ) :
    ceV 0 s = if s < 1 / 100 then 1
      else (1 / 10 - 1 / 100) * Real.exp (-(s - 1 / 100)) := rfl

private lemma ceU_succ (n : ℕ) (s : ℝ) :
    ceU (n + 1) s = Real.exp (-s) *
      (ceU n 1 + (1 / 10 : ℝ) * ∫ r in (0 : ℝ)..s, Real.exp r * ceV n r) := rfl

private lemma ceV_succ (n : ℕ) (s : ℝ) :
    ceV (n + 1) s = (1 / 10 : ℝ) * ceV n s - ceU (n + 1) s := rfl

private lemma ceU_succ_zero (n : ℕ) : ceU (n + 1) 0 = ceU n 1 := by
  simp [ceU_succ]

private lemma ceUV_props (n : ℕ) :
    ContinuousOn (ceU n) (Icc 0 1) ∧
    ContinuousOn (ceV n) (Ioo 0 (1 / 100)) ∧
    ContinuousOn (ceV n) (Ioo (1 / 100) 1) ∧
    (∃ C : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, |ceV n s| ≤ C) ∧
    (∀ s ∈ Ioo (0 : ℝ) 1, s ≠ 1 / 100 → HasDerivAt (ceU n) (ceV n s) s) := by
  induction n with
  | zero =>
    have hcontU : ContinuousOn (ceU 0) (Icc 0 1) := by
      have hleft : ContinuousOn (ceU 0) (Icc 0 (1 / 100)) :=
        continuousOn_id.congr fun s hs => by
          rw [ceU_zero]; split_ifs with hlt
          · rfl
          · have : s = 1 / 100 := le_antisymm hs.2 (not_lt.mp hlt)
            subst this; norm_num
      have hright : ContinuousOn (ceU 0) (Icc (1 / 100) 1) := by
        have hc : Continuous (fun s : ℝ =>
            1 / 10 + (1 / 100 - 1 / 10) * Real.exp (-(s - 1 / 100))) := by fun_prop
        exact hc.continuousOn.congr fun s hs => by
          rw [ceU_zero]; split_ifs with hlt
          · linarith [hs.1]
          · rfl
      rw [← Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 100) (by norm_num)]
      exact hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc
    have hcontV1 : ContinuousOn (ceV 0) (Ioo 0 (1 / 100)) :=
      (continuousOn_const (c := (1 : ℝ))).congr fun s hs => by
        rw [ceV_zero]
        split_ifs with hlt
        · rfl
        · exact absurd hs.2 hlt
    have hcontV2 : ContinuousOn (ceV 0) (Ioo (1 / 100) 1) := by
      have hc : Continuous (fun s : ℝ => (1 / 10 - 1 / 100) * Real.exp (-(s - 1 / 100))) := by
        fun_prop
      exact hc.continuousOn.congr fun s hs => by
        rw [ceV_zero]
        split_ifs with hlt
        · linarith [hs.1]
        · rfl
    have hbddV : ∃ C : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, |ceV 0 s| ≤ C := by
      refine ⟨1, fun s _ => ?_⟩
      rw [ceV_zero]; split_ifs with hlt
      · norm_num
      · have hexp : Real.exp (-(s - 1 / 100)) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
        rw [abs_of_nonneg (by positivity)]
        nlinarith [Real.exp_pos (-(s - 1 / 100))]
    have hderiv : ∀ s ∈ Ioo (0 : ℝ) 1, s ≠ 1 / 100 → HasDerivAt (ceU 0) (ceV 0 s) s := by
      intro s _ hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hev : ceU 0 =ᶠ[𝓝 s] fun t => t := by
          filter_upwards [isOpen_Iio.mem_nhds hlt] with t ht
          rw [ceU_zero]
          split_ifs with h
          · rfl
          · exact absurd ht h
        rw [ceV_zero, ite_eq_left_iff.mpr fun h => absurd hlt h]
        exact (hasDerivAt_id s).congr_of_eventuallyEq hev
      · have hev : ceU 0 =ᶠ[𝓝 s] fun t =>
            1 / 10 + (1 / 100 - 1 / 10) * Real.exp (-(t - 1 / 100)) := by
          filter_upwards [isOpen_Ioi.mem_nhds hgt] with t ht
          rw [ceU_zero]
          split_ifs with h
          · linarith [mem_Ioi.mp ht]
          · rfl
        rw [ceV_zero, ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr hgt.le)]
        have hd1 : HasDerivAt (fun t : ℝ => -(t - 1 / 100)) (-1) s :=
          ((hasDerivAt_id s).sub_const (1 / 100 : ℝ)).neg
        have hd3 := (hd1.exp.const_mul (1 / 100 - 1 / 10 : ℝ)).const_add (1 / 10 : ℝ)
        exact (hd3.congr_deriv (by ring)).congr_of_eventuallyEq hev
    exact ⟨hcontU, hcontV1, hcontV2, hbddV, hderiv⟩
  | succ n ih =>
    rcases ih with ⟨_, hcontV1, hcontV2, ⟨C, hC⟩, _⟩
    let g : ℝ → ℝ := fun r => Real.exp r * ceV n r
    have hg1 : ContinuousOn g (Ioo 0 (1 / 100)) := Real.continuous_exp.continuousOn.mul hcontV1
    have hg2 : ContinuousOn g (Ioo (1 / 100) 1) := Real.continuous_exp.continuousOn.mul hcontV2
    have hgbdd : ∀ r ∈ Icc (0 : ℝ) 1, |g r| ≤ Real.exp 1 * C := fun r hr => by
      rw [abs_mul, abs_of_pos (Real.exp_pos r)]
      exact mul_le_mul (Real.exp_le_exp.mpr hr.2) (hC r hr) (abs_nonneg _) (Real.exp_pos 1).le
    have hg_int : IntegrableOn g (Icc 0 1) volume :=
      integrableOn_Icc_of_split (by norm_num) (by norm_num) hg1 hg2 hgbdd
    have hF_cont : ContinuousOn (fun s => ∫ r in (0 : ℝ)..s, g r) (Icc 0 1) := by
      have h' := intervalIntegral.continuousOn_primitive_interval
        (a := (0 : ℝ)) (b := (1 : ℝ)) (by rwa [uIcc_of_le (by norm_num)])
      simpa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using h'
    have hcontU : ContinuousOn (ceU (n + 1)) (Icc 0 1) := by
      have he : ContinuousOn (fun s : ℝ => Real.exp (-s)) (Icc 0 1) := by fun_prop
      exact (he.mul (continuousOn_const.add (continuousOn_const.mul hF_cont))).congr
        fun s _ => ceU_succ n s
    have hcontV1' : ContinuousOn (ceV (n + 1)) (Ioo 0 (1 / 100)) :=
      ((continuousOn_const.mul hcontV1).sub (hcontU.mono fun s hs =>
        ⟨hs.1.le, hs.2.le.trans (by norm_num)⟩)).congr fun s _ => ceV_succ n s
    have hcontV2' : ContinuousOn (ceV (n + 1)) (Ioo (1 / 100) 1) :=
      ((continuousOn_const.mul hcontV2).sub (hcontU.mono fun s hs =>
        ⟨(by norm_num : (0 : ℝ) ≤ 1 / 100).trans hs.1.le, hs.2.le⟩)).congr fun s _ => ceV_succ n s
    have hbddV' : ∃ C' : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, |ceV (n + 1) s| ≤ C' := by
      obtain ⟨Cu, hCu⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontU
      refine ⟨(1 / 10 : ℝ) * C + Cu, fun s hs => ?_⟩
      rw [ceV_succ]
      have h1 : |(1 / 10 : ℝ) * ceV n s| ≤ (1 / 10 : ℝ) * C := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
        exact mul_le_mul_of_nonneg_left (hC s hs) (by norm_num)
      have h2 : |ceU (n + 1) s| ≤ Cu := by simpa [Real.norm_eq_abs] using hCu s hs
      exact (abs_sub _ _).trans (add_le_add h1 h2)
    have hderiv' : ∀ s ∈ Ioo (0 : ℝ) 1, s ≠ 1 / 100 →
        HasDerivAt (ceU (n + 1)) (ceV (n + 1) s) s := by
      intro s hs hne
      have hg_ii : IntervalIntegrable g volume 0 s := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs.1.le]
        exact hg_int.mono_set (Icc_subset_Icc_right hs.2.le)
      have hmeas_cont : StronglyMeasurableAtFilter g (𝓝 s) volume ∧ ContinuousAt g s := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨hg1.stronglyMeasurableAtFilter isOpen_Ioo s ⟨hs.1, hlt⟩,
            hg1.continuousAt (isOpen_Ioo.mem_nhds ⟨hs.1, hlt⟩)⟩
        · exact ⟨hg2.stronglyMeasurableAtFilter isOpen_Ioo s ⟨hgt, hs.2⟩,
            hg2.continuousAt (isOpen_Ioo.mem_nhds ⟨hgt, hs.2⟩)⟩
      have hdF := intervalIntegral.integral_hasDerivAt_right hg_ii hmeas_cont.1 hmeas_cont.2
      have hdInner := (hdF.const_mul (1 / 10 : ℝ)).const_add (ceU n 1)
      have hdExp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-s)) s := by
        simpa using (hasDerivAt_id s).neg.exp
      refine ((hdExp.mul hdInner).congr_deriv ?_).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ceU_succ n t)
      have hexp_cancel : Real.exp (-s) * Real.exp s = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      rw [ceV_succ, ceU_succ]; dsimp only [g]
      calc
        -Real.exp (-s) * (ceU n 1 + (1 / 10 : ℝ) * ∫ r in (0 : ℝ)..s, Real.exp r * ceV n r) +
            Real.exp (-s) * ((1 / 10 : ℝ) * (Real.exp s * ceV n s))
            = (1 / 10 : ℝ) * ((Real.exp (-s) * Real.exp s) * ceV n s) -
                Real.exp (-s) *
                  (ceU n 1 + (1 / 10 : ℝ) * ∫ r in (0 : ℝ)..s, Real.exp r * ceV n r) := by ring
        _ = (1 / 10 : ℝ) * ceV n s -
              Real.exp (-s) *
                (ceU n 1 + (1 / 10 : ℝ) * ∫ r in (0 : ℝ)..s, Real.exp r * ceV n r) := by
            rw [hexp_cancel, one_mul]
    exact ⟨hcontU, hcontV1', hcontV2', hbddV', hderiv'⟩

private noncomputable def ceX (t : ℝ) : ℝ :=
  if t < 0 then -1 else ceU ⌊t⌋₊ (t - (⌊t⌋₊ : ℝ))

private noncomputable def ceXDeriv (t : ℝ) : ℝ :=
  if t < 0 then 0 else ceV ⌊t⌋₊ (t - (⌊t⌋₊ : ℝ))

private noncomputable def ceExceptSet : Set ℝ :=
  range (fun n : ℕ => (n : ℝ)) ∪ range (fun n : ℕ => (n : ℝ) + 1 / 100)

private lemma countable_ceExceptSet : ceExceptSet.Countable :=
  (countable_range _).union (countable_range _)

private lemma ceX_eq_ceU_on_Icc (n : ℕ) {t : ℝ} (ht : t ∈ Icc (n : ℝ) (n + 1)) :
    ceX t = ceU n (t - n) := by
  have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg n) ht.1
  rw [ceX, ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr ht0)]
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · have hfl : ⌊((n : ℝ) + 1)⌋₊ = n + 1 := by
      have : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [this, Nat.floor_natCast]
    rw [hfl]; push_cast
    rw [show (n : ℝ) + 1 - ((n : ℝ) + 1) = 0 by ring, show (n : ℝ) + 1 - (n : ℝ) = 1 by ring,
      ceU_succ_zero]
  · rw [(Nat.floor_eq_iff ht0).mpr ⟨ht.1, hlt⟩]

private lemma ceX_continuousOn_Ici : ContinuousOn ceX (Ici 0) := by
  have hIcc : ∀ N : ℕ, ContinuousOn ceX (Icc 0 (N : ℝ)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hpiece : ContinuousOn ceX (Icc (N : ℝ) (N + 1)) :=
        ((ceUV_props N).1.comp (continuous_sub_right (N : ℝ)).continuousOn
          fun t (ht : t ∈ Icc (N : ℝ) (N + 1)) => ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩).congr
          fun t ht => ceX_eq_ceU_on_Icc N ht
      have hunion : Icc (0 : ℝ) (N : ℝ) ∪ Icc (N : ℝ) (N + 1) = Icc 0 ((N + 1 : ℕ) : ℝ) := by
        push_cast; exact Icc_union_Icc_eq_Icc (Nat.cast_nonneg N) (by linarith)
      rw [← hunion]
      exact ih.union_of_isClosed hpiece isClosed_Icc isClosed_Icc
  intro t ht
  let N : ℕ := ⌊t⌋₊ + 1
  have htN : t < (N : ℝ) := by dsimp [N]; push_cast; exact Nat.lt_floor_add_one t
  have hmem : Icc (0 : ℝ) (N : ℝ) ∈ 𝓝[Ici 0] t := mem_nhdsWithin.mpr
    ⟨Iio (N : ℝ), isOpen_Iio, htN, fun _ ⟨hy1, hy2⟩ => ⟨hy2, hy1.le⟩⟩
  exact (hIcc N t ⟨ht, htN.le⟩).mono_left (nhdsWithin_le_iff.mpr hmem)

private lemma ceX_hasDerivAt_off_except {t : ℝ} (ht : t ∈ Ioi (0 : ℝ) \ ceExceptSet) :
    HasDerivAt ceX (ceXDeriv t) t := by
  have ht0 : 0 ≤ t := ht.1.le
  set n : ℕ := ⌊t⌋₊
  have hn_le : (n : ℝ) ≤ t := Nat.floor_le ht0
  have hn_lt : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
  have hlt_n : (n : ℝ) < t := lt_of_le_of_ne hn_le fun h => ht.2 (Or.inl ⟨n, h⟩)
  have hne_100 : t - (n : ℝ) ≠ 1 / 100 := fun h => ht.2 (Or.inr ⟨n, by linarith⟩)
  have hdu : HasDerivAt (ceU n) (ceV n (t - n)) (t - n) :=
    (ceUV_props n).2.2.2.2 (t - n) ⟨by linarith, by linarith⟩ hne_100
  have hcomp : HasDerivAt (fun s : ℝ => ceU n (s - n)) (ceV n (t - n)) t := by
    have h1 := hdu.comp t ((hasDerivAt_id t).sub_const (n : ℝ))
    rw [mul_one] at h1
    exact h1
  have hev : ceX =ᶠ[𝓝 t] fun s => ceU n (s - n) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hlt_n, hn_lt⟩] with s hs
    exact ceX_eq_ceU_on_Icc n ⟨hs.1.le, hs.2.le⟩
  rw [ceXDeriv, ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr ht0)]
  exact hcomp.congr_of_eventuallyEq hev

private lemma ceXDeriv_integrableOn_Icc_nat (N : ℕ) :
    IntegrableOn ceXDeriv (Icc 0 (N : ℝ)) volume ∧
      ∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) (N : ℝ), |ceXDeriv t| ≤ M := by
  induction N with
  | zero =>
    exact ⟨by simp [Icc_self], |ceXDeriv 0|, fun t ht => by
      have : t = 0 := le_antisymm (by simpa using ht.2) ht.1; subst this; exact le_rfl⟩
  | succ N ih =>
    rcases ih with ⟨hintN, M, hM⟩
    obtain ⟨_, hV1, hV2, ⟨C, hC⟩, _⟩ := ceUV_props N
    have hpiece_eq : ∀ t ∈ Ico (N : ℝ) (N + 1), ceXDeriv t = ceV N (t - N) := by
      intro t ht
      have ht0 : 0 ≤ t := (Nat.cast_nonneg N).trans ht.1
      rw [ceXDeriv, ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr ht0),
        (Nat.floor_eq_iff ht0).mpr ⟨ht.1, ht.2⟩]
    have hcont1 : ContinuousOn ceXDeriv (Ioo (N : ℝ) ((N : ℝ) + 1 / 100)) :=
      (hV1.comp (continuous_sub_right (N : ℝ)).continuousOn
        fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr fun t ht =>
        hpiece_eq t ⟨ht.1.le, by linarith [ht.2]⟩
    have hcont2 : ContinuousOn ceXDeriv (Ioo ((N : ℝ) + 1 / 100) ((N : ℝ) + 1)) :=
      (hV2.comp (continuous_sub_right (N : ℝ)).continuousOn
        fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr fun t ht =>
        hpiece_eq t ⟨by linarith [ht.1], ht.2⟩
    have hpiece_bdd : ∀ t ∈ Icc (N : ℝ) ((N : ℝ) + 1),
        |ceXDeriv t| ≤ max C |ceXDeriv ((N + 1 : ℕ) : ℝ)| := by
      intro t ht
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; rfl
        rw [← hcast]; exact le_max_right _ _
      · rw [hpiece_eq t ⟨ht.1, hlt⟩]
        exact (hC (t - N) ⟨by linarith [ht.1], by linarith⟩).trans (le_max_left _ _)
    have hpiece_int : IntegrableOn ceXDeriv (Icc (N : ℝ) ((N : ℝ) + 1)) volume :=
      integrableOn_Icc_of_split (by linarith) (by linarith) hcont1 hcont2 hpiece_bdd
    have hunion : Icc (0 : ℝ) (N : ℝ) ∪ Icc (N : ℝ) (N + 1) = Icc 0 ((N + 1 : ℕ) : ℝ) := by
      push_cast; exact Icc_union_Icc_eq_Icc (Nat.cast_nonneg N) (by linarith)
    refine ⟨by rw [← hunion]; exact hintN.union hpiece_int,
      max M (max C |ceXDeriv ((N + 1 : ℕ) : ℝ)|), fun t ht => ?_⟩
    push_cast at ht
    rcases le_or_gt t (N : ℝ) with hle | hgt
    · exact (hM t ⟨ht.1, hle⟩).trans (le_max_left _ _)
    · exact (hpiece_bdd t ⟨hgt.le, ht.2⟩).trans (le_max_right _ _)

private lemma ceX_isSolution : IsSolution ceEq 0 0 cePhi 0 ceX := by
  rw [isSolution_iff]
  have hac : ODE.IsLocallyACOnIci ceX 0 := by
    refine ODE.isLocallyACOnIci_of_hasDerivAt_off_countable_of_intervalIntegrable
      ceX_continuousOn_Ici countable_ceExceptSet
      (fun t ht => ceX_hasDerivAt_off_except ht) fun u v hu huv => ?_
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le huv]
    let N : ℕ := ⌊v⌋₊ + 1
    have hvN : v ≤ (N : ℝ) := by dsimp [N]; push_cast; exact (Nat.lt_floor_add_one v).le
    exact (ceXDeriv_integrableOn_Icc_nat N).1.mono_set (Icc_subset_Icc hu hvN)
  have hae_deriv : ∀ᵐ t ∂volume.restrict (Ici 0), t ∈ Ioi (0 : ℝ) \ ceExceptSet := by
    have hnot := ae_not_mem_of_countable (T := Ici (0 : ℝ))
      ((countable_singleton 0).union countable_ceExceptSet)
    filter_upwards [ae_restrict_mem measurableSet_Ici, hnot] with t ht htn
    simp only [mem_union, mem_singleton_iff, not_or] at htn
    exact ⟨lt_of_le_of_ne ht (Ne.symm htn.1), htn.2⟩
  have hbdd_deriv : ∀ t₁ ≥ (0 : ℝ), EssBoundedOn (deriv ceX) (Icc 0 t₁) := by
    intro t₁ _
    let N : ℕ := ⌊t₁⌋₊ + 1
    have ht₁N : t₁ ≤ (N : ℝ) := by dsimp [N]; push_cast; exact (Nat.lt_floor_add_one t₁).le
    obtain ⟨M, hM⟩ := (ceXDeriv_integrableOn_Icc_nat N).2
    refine essBoundedOn_of_ae_le (C := M) ?_
    have hae' : ∀ᵐ t ∂volume.restrict (Icc 0 t₁), t ∈ Ioi (0 : ℝ) \ ceExceptSet :=
      ae_mono (Measure.restrict_mono Icc_subset_Ici_self le_rfl) hae_deriv
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae'] with t ht htd
    rw [(ceX_hasDerivAt_off_except htd).deriv]
    exact hM t ⟨ht.1, ht.2.trans ht₁N⟩
  have hinit : ∀ t ≤ (0 : ℝ), ceX t = cePhi t := fun t ht => by
    rcases lt_or_eq_of_le ht with hlt | rfl
    · simp [ceX, cePhi, hlt]
    · simp [ceX, cePhi, ceU_zero]
  have hdde : ∀ᵐ t ∂volume.restrict (Ici 0),
      deriv ceX t - ceEq.a t * (if ceEq.g t < 0 then (0 : ℝ → ℝ) (ceEq.g t)
        else deriv ceX (ceEq.g t)) +
        ∑ k : Fin 1, ceEq.b k t * ceX (ceEq.h k t) = (0 : ℝ → ℝ) t := by
    filter_upwards [hae_deriv] with t ht
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Pi.zero_apply]
    change deriv ceX t - (1 / 10 : ℝ) * (if ceG t < 0 then 0 else deriv ceX (ceG t)) +
      1 * ceX (ceH t) = 0
    rw [(ceX_hasDerivAt_off_except ht).deriv]
    have ht0 : 0 < t := ht.1
    by_cases h1 : t < 1 / 100
    · have hfl : ⌊t⌋₊ = 0 :=
        (Nat.floor_eq_iff ht0.le).mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
      have hgt : ceG t < 0 := by simp only [ceG, h1, ↓reduceIte]; linarith
      have hht : ceH t < 0 := by simp only [ceH, h1, ↓reduceIte]; linarith
      rw [ite_eq_left_iff.mpr fun h => absurd hgt h, ceXDeriv,
        ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr ht0.le), hfl]
      simp only [Nat.cast_zero, sub_zero, ceV_zero, h1, ↓reduceIte, mul_zero, one_mul]
      rw [ceX, ite_eq_left_iff.mpr fun h => absurd hht h]
      norm_num
    · by_cases h2 : t ≤ 1
      · have ht1 : t < 1 := lt_of_le_of_ne h2 fun h => ht.2 (Or.inl ⟨1, by simpa using h.symm⟩)
        have h100lt : 1 / 100 < t := lt_of_le_of_ne (not_lt.mp h1) fun h =>
          ht.2 (Or.inr ⟨0, by simpa using h⟩)
        have hfl : ⌊t⌋₊ = 0 :=
          (Nat.floor_eq_iff ht0.le).mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
        have hgt_eq : ceG t = (1 / 99 : ℝ) * (t - 1 / 100) := by
          simp only [ceG, h1, h2, ↓reduceIte]
        have hgt_pos : 0 < ceG t := by rw [hgt_eq]; linarith
        have hgt_lt : ceG t < 1 / 100 := by rw [hgt_eq]; linarith
        have hgt_except : ceG t ∈ Ioi (0 : ℝ) \ ceExceptSet := by
          refine ⟨hgt_pos, ?_⟩
          rintro (⟨k, hk⟩ | ⟨k, hk⟩)
          · rcases k with _ | k
            · simp at hk; linarith
            · have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
              linarith
          · linarith [Nat.cast_nonneg (α := ℝ) k]
        have hfl_g : ⌊ceG t⌋₊ = 0 :=
          (Nat.floor_eq_iff hgt_pos.le).mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
        have hdg : deriv ceX (ceG t) = 1 := by
          rw [(ceX_hasDerivAt_off_except hgt_except).deriv, ceXDeriv,
            ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr hgt_pos.le), hfl_g,
            Nat.cast_zero, sub_zero, ceV_zero, ite_eq_left_iff.mpr fun h => absurd hgt_lt h]
        have hht : ceH t = t := by simp only [ceH, h1, ↓reduceIte]
        rw [ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr hgt_pos.le), hdg, hht, ceXDeriv,
          ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr ht0.le),
          ceX, ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr ht0.le), hfl]
        simp only [Nat.cast_zero, sub_zero, ceV_zero, ceU_zero, h1, ↓reduceIte]
        ring
      · have ht1 : 1 < t := not_le.mp h2
        have hgt_eq : ceG t = t - 1 := by simp only [ceG, h1, h2, ↓reduceIte]
        have hgt_pos : 0 < ceG t := by rw [hgt_eq]; linarith
        have hgt_except : ceG t ∈ Ioi (0 : ℝ) \ ceExceptSet := by
          refine ⟨hgt_pos, ?_⟩
          rw [hgt_eq]
          rintro (⟨k, hk⟩ | ⟨k, hk⟩)
          · exact ht.2 (Or.inl ⟨k + 1, by push_cast; linarith⟩)
          · exact ht.2 (Or.inr ⟨k + 1, by push_cast; linarith⟩)
        set m : ℕ := ⌊t - 1⌋₊
        have hfl_t : ⌊t⌋₊ = m + 1 := by
          refine (Nat.floor_eq_iff ht0.le).mpr ?_
          push_cast
          exact ⟨by linarith [Nat.floor_le (by linarith : 0 ≤ t - 1)],
            by linarith [Nat.lt_floor_add_one (t - 1)]⟩
        have hdg : deriv ceX (ceG t) = ceV m (t - 1 - m) := by
          rw [(ceX_hasDerivAt_off_except hgt_except).deriv, ceXDeriv,
            ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr hgt_pos.le), hgt_eq]
        have hht : ceH t = t := by simp only [ceH, h1, ↓reduceIte]
        rw [ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr hgt_pos.le), hdg, hht, ceXDeriv,
          ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr ht0.le),
          ceX, ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr ht0.le), hfl_t,
          show t - ((m + 1 : ℕ) : ℝ) = t - 1 - (m : ℝ) by push_cast; ring, ceV_succ]
        ring
  exact ⟨hac, hbdd_deriv, hinit, hdde⟩

/-! ### Numerical bounds and disproof of literal Theorem 1 estimate `(4.3)` -/

private lemma ce_thm41P_ge (s : ℝ) (hs : 0 ≤ s) :
    (9 / 10 : ℝ) ≤ thm41P ceEq (1 / 10) s := by
  rw [thm41P_apply]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ceEq]
  have h1 : 1 ≤ Real.exp ((1 / 10) * (s - ceH s)) :=
    Real.one_le_exp (mul_nonneg (by norm_num) (ceH_bounds s hs).1)
  have h2 : 1 ≤ Real.exp ((1 / 10) * (s - ceG s)) :=
    Real.one_le_exp (mul_nonneg (by norm_num) (ceG_bounds s hs).1)
  linarith

private lemma ce_exp_mul_norm_a_lt_one :
    Real.exp ((1 / 10 : ℝ) * ceEq.σ) * essSupNorm ceEq.a (Ici 0) < 1 := by
  dsimp [ceEq]
  rw [essSupNorm_const_Ici, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10), mul_one]
  have he : Real.exp (1 / 10 : ℝ) ≤ 10 / 9 :=
    (exp_le_inv_one_sub (x := (1 / 10 : ℝ)) (by norm_num)).trans_eq (by norm_num)
  linarith

private lemma ce_thm41M1_lt_quarter : thm41M1 ceEq 0 (1 / 10) < 1 / 4 := by
  rw [thm41M1_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  have ha : essSupNorm ceEq.a (Ici 0) = 1 / 10 := by
    dsimp [ceEq]; rw [essSupNorm_const_Ici]; norm_num
  have hb : essSupNorm (ceEq.b 0) (Ici 0) = 1 := by
    dsimp [ceEq]; rw [essSupNorm_const_Ici]; norm_num
  have hap : essSupNorm (fun s => ceEq.a s / thm41P ceEq (1 / 10) s) (Ici 0) ≤ 1 / 9 := by
    refine essSupNorm_le_of_ae_le (by norm_num) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    have hp := ce_thm41P_ge s hs
    have hpos : 0 < thm41P ceEq (1 / 10) s := lt_of_lt_of_le (by norm_num) hp
    change |(1 / 10 : ℝ) / thm41P ceEq (1 / 10) s| ≤ 1 / 9
    rw [abs_of_pos (div_pos (by norm_num) hpos), div_le_iff₀ hpos]; linarith
  have hbp : essSupNorm (fun s => ceEq.b 0 s / thm41P ceEq (1 / 10) s) (Ici 0) ≤ 10 / 9 := by
    refine essSupNorm_le_of_ae_le (by norm_num) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    have hp := ce_thm41P_ge s hs
    have hpos : 0 < thm41P ceEq (1 / 10) s := lt_of_lt_of_le (by norm_num) hp
    change |(1 : ℝ) / thm41P ceEq (1 / 10) s| ≤ 10 / 9
    rw [abs_of_pos (div_pos (by norm_num) hpos), div_le_iff₀ hpos]; linarith
  have hσ : ceEq.σ = 1 := rfl
  have hτ : ceEq.τ 0 = 1 / 100 := rfl
  rw [ha, hb, hσ, hτ, show (1 / 10 : ℝ) * 1 = 1 / 10 by norm_num,
    show (1 / 10 : ℝ) * (1 / 100) = 1 / 1000 by norm_num]
  have he1 : Real.exp (1 / 10 : ℝ) ≤ 10 / 9 :=
    (exp_le_inv_one_sub (x := (1 / 10 : ℝ)) (by norm_num)).trans_eq (by norm_num)
  have he2 : Real.exp (1 / 1000 : ℝ) ≤ 1000 / 999 :=
    (exp_le_inv_one_sub (x := (1 / 1000 : ℝ)) (by norm_num)).trans_eq (by norm_num)
  have hfac1 : ((1 / 10 : ℝ) + Real.exp (1 / 1000) * 1 +
      1 / 10 * Real.exp (1 / 10) * (1 / 10)) /
      (1 - Real.exp (1 / 10) * (1 / 10)) ≤ 63 / 50 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hfac2_nn : 0 ≤ essSupNorm (fun s => ceEq.a s / thm41P ceEq (1 / 10) s) (Ici 0) *
      (1 + 1 / 10) * Real.exp (1 / 10) +
      essSupNorm (fun s => ceEq.b 0 s / thm41P ceEq (1 / 10) s) (Ici 0) *
        Real.exp (1 / 1000) * (1 / 100) := by
    have hnn1 := essSupNorm_nonneg (fun s => ceEq.a s / thm41P ceEq (1 / 10) s) (Ici 0)
    have hnn2 := essSupNorm_nonneg (fun s => ceEq.b 0 s / thm41P ceEq (1 / 10) s) (Ici 0)
    positivity
  have hfac2 : essSupNorm (fun s => ceEq.a s / thm41P ceEq (1 / 10) s) (Ici 0) *
      (1 + 1 / 10) * Real.exp (1 / 10) +
      essSupNorm (fun s => ceEq.b 0 s / thm41P ceEq (1 / 10) s) (Ici 0) *
        Real.exp (1 / 1000) * (1 / 100) ≤ 1 / 6 := by
    have ht1 : essSupNorm (fun s => ceEq.a s / thm41P ceEq (1 / 10) s) (Ici 0) *
        (1 + 1 / 10) * Real.exp (1 / 10) ≤ (1 / 9) * (11 / 10) * (10 / 9) :=
      mul_le_mul (by linarith) he1 (Real.exp_pos _).le (by norm_num)
    have ht2 : essSupNorm (fun s => ceEq.b 0 s / thm41P ceEq (1 / 10) s) (Ici 0) *
        Real.exp (1 / 1000) * (1 / 100) ≤ (10 / 9) * (1000 / 999) * (1 / 100) := by
      have := mul_le_mul hbp he2 (Real.exp_pos _).le (by norm_num)
      linarith
    linarith
  have hprod := mul_le_mul hfac1 hfac2 hfac2_nn (by norm_num)
  linarith

/-- Disproof of the literal estimate `(3.3)` in Theorem 1: under all standing and local hypotheses
of Theorem 1 on a genuine admissible neutral equation with an explicit globally defined solution,
the literal bound `(3.3)` is strictly violated at `t = 1`. -/
theorem theorem4_1_literal_false :
    ∃ (E : NeutralEq 1) (t₀ lam α : ℝ) (f φ ψ x : ℝ → ℝ) (t : ℝ),
      0 ≤ t₀ ∧ 0 < lam ∧ 0 < α ∧
      E.Admissible t₀ ∧
      InitialData t₀ f φ ψ ∧
      (∀ s ≥ t₀, α ≤ thm41P E lam s) ∧
      Real.exp (lam * E.σ) * essSupNorm E.a (Ici t₀) < 1 ∧
      thm41M1 E t₀ lam < 1 ∧
      IsSolution E t₀ f φ ψ x ∧
      t₀ ≤ t ∧
      thm41LiteralRHS E t₀ lam f φ ψ t < |x t| := by
  refine ⟨ceEq, 0, 1 / 10, 9 / 10, 0, cePhi, 0, ceX, 1,
    le_rfl, by norm_num, by norm_num, ceEq_admissible, ce_initialData,
    ce_thm41P_ge, ce_exp_mul_norm_a_lt_one, ce_thm41M1_lt_quarter.trans (by norm_num),
    ceX_isSolution, by norm_num, ?_⟩
  have hM1 := ce_thm41M1_lt_quarter
  have hM0_le : thm41M0 ceEq 0 (1 / 10) ≤ 4 / 3 := by
    rw [thm41M0_def]
    simpa [inv_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 4) (by linarith)
  have hRHS_lt : thm41LiteralRHS ceEq 0 (1 / 10) 0 cePhi 0 1 < 1 / 50 := by
    rw [thm41LiteralRHS_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      essSupNorm_zero, mul_zero, add_zero, sub_zero]
    have ha : essSupNorm ceEq.a (Ici 0) = 1 / 10 := by
      dsimp [ceEq]; rw [essSupNorm_const_Ici]; norm_num
    have hb : essSupNorm (ceEq.b 0) (Ici 0) = 1 := by
      dsimp [ceEq]; rw [essSupNorm_const_Ici]; norm_num
    have hτ : ceEq.τ 0 = 1 / 100 := rfl
    rw [show cePhi 0 = 0 by simp [cePhi], abs_zero, zero_add, ha, hb, hτ, zero_sub,
      essSupNorm_cePhi]
    have hexp_neg : Real.exp (-(1 / 10 : ℝ) * 1) ≤ 1 := by
      rw [Real.exp_le_one_iff]; norm_num
    have hexp_small : Real.exp ((1 / 10 : ℝ) * (1 / 100)) ≤ 1000 / 999 := by
      rw [show (1 / 10 : ℝ) * (1 / 100) = 1 / 1000 by norm_num]
      exact (exp_le_inv_one_sub (x := (1 / 1000 : ℝ)) (by norm_num)).trans_eq (by norm_num)
    have hterm_nn : 0 ≤ (Real.exp ((1 / 10 : ℝ) * (1 / 100)) - 1) /
        ((1 / 10 : ℝ) * (1 - 1 / 10)) * 1 * 1 := by
      have h1 : 1 ≤ Real.exp ((1 / 10 : ℝ) * (1 / 100)) := Real.one_le_exp (by norm_num)
      have := div_nonneg (sub_nonneg.mpr h1) (by norm_num : (0 : ℝ) ≤ (1 / 10) * (1 - 1 / 10))
      linarith
    have hterm_le : (Real.exp ((1 / 10 : ℝ) * (1 / 100)) - 1) /
        ((1 / 10 : ℝ) * (1 - 1 / 10)) * 1 * 1 ≤ (1 / 999 : ℝ) / (9 / 100) := by
      rw [mul_one, mul_one, show (1 / 10 : ℝ) * (1 - 1 / 10) = 9 / 100 by norm_num]
      exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
    have hprod1 : thm41M0 ceEq 0 (1 / 10) * Real.exp (-(1 / 10 : ℝ) * 1) ≤ 4 / 3 := by
      simpa using mul_le_mul hM0_le hexp_neg (Real.exp_pos _).le (by norm_num)
    have hprod2 := mul_le_mul hprod1 hterm_le hterm_nn (by norm_num)
    linarith
  have hx1_eq : ceX 1 = 1 / 10 - (9 / 100 : ℝ) * Real.exp (-(99 / 100)) := by
    rw [ceX_eq_ceU_on_Icc 0 (t := 1) (by norm_num), Nat.cast_zero, sub_zero, ceU_zero,
      ite_eq_right_iff.mpr (by norm_num)]
    ring_nf
  have hexp_bound : Real.exp (-(99 / 100 : ℝ)) ≤ 100 / 199 := by
    rw [Real.exp_neg]
    simpa [inv_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 199 / 100)
      (by linarith [Real.add_one_le_exp (99 / 100 : ℝ)])
  have hx1_gt : (1 / 50 : ℝ) < ceX 1 := by rw [hx1_eq]; linarith
  exact hRHS_lt.trans (hx1_gt.trans_le (le_abs_self _))

/-! ### Non-vacuity witnesses for Theorem 1 and Theorem 2 -/

/-- The standing and local hypotheses of Theorem 1 are jointly inhabited on a genuine neutral
equation with nonzero neutral coefficient and nonzero delays, together with a global solution. -/
theorem theorem4_1_hypotheses_inhabited :
    ∃ (E : NeutralEq 1) (t₀ lam α : ℝ) (f φ ψ x : ℝ → ℝ),
      0 ≤ t₀ ∧ 0 < lam ∧ 0 < α ∧
      E.Admissible t₀ ∧
      InitialData t₀ f φ ψ ∧
      (∀ s ≥ t₀, α ≤ thm41P E lam s) ∧
      Real.exp (lam * E.σ) * essSupNorm E.a (Ici t₀) < 1 ∧
      thm41M1 E t₀ lam < 1 ∧
      IsSolution E t₀ f φ ψ x ∧
      (∃ t ≥ t₀, E.a t ≠ 0) ∧
      (∃ t ≥ t₀, E.g t < t) ∧
      (∃ t ≥ t₀, E.h 0 t < t) := by
  refine ⟨ceEq, 0, 1 / 10, 9 / 10, 0, cePhi, 0, ceX,
    le_rfl, by norm_num, by norm_num, ceEq_admissible, ce_initialData,
    ce_thm41P_ge, ce_exp_mul_norm_a_lt_one, ce_thm41M1_lt_quarter.trans (by norm_num),
    ceX_isSolution, ?_, ?_, ?_⟩
  · exact ⟨0, le_rfl, by dsimp [ceEq]; norm_num⟩
  · exact ⟨0, le_rfl, by dsimp [ceEq]; simp [ceG]⟩
  · exact ⟨0, le_rfl, by dsimp [ceEq]; simp [ceH]⟩

/-- The standing and local hypotheses of Theorem 2 are jointly inhabited on a genuine neutral
equation with nonzero neutral coefficient and nonzero delays. -/
theorem theorem4_2_hypotheses_inhabited :
    ∃ (E : NeutralEq 1) (t₀ α : ℝ),
      0 ≤ t₀ ∧ 0 < α ∧
      E.Admissible t₀ ∧
      (∀ s ≥ t₀, α ≤ E.totalB s) ∧
      thm42Test E t₀ < 1 ∧
      (∃ t ≥ t₀, E.a t ≠ 0) ∧
      (∃ t ≥ t₀, E.g t < t) ∧
      (∃ t ≥ t₀, E.h 0 t < t) := by
  let E : NeutralEq 1 := {
    a := fun _ => (1 / 10 : ℝ)
    b := fun _ _ => (1 : ℝ)
    g := fun t => t - 1
    h := fun _ t => t - 1 / 10
    σ := 1
    τ := fun _ => 1 / 10
  }
  have hAdm : E.Admissible 0 := {
    meas_a := measurable_const
    meas_b := fun _ => measurable_const
    meas_g := (measurable_id.sub measurable_const).nullMeasurable
    meas_h := fun _ => (measurable_id.sub measurable_const).nullMeasurable
    bdd_a := essBoundedOn_const _ _
    norm_a_lt_one := by dsimp [E]; rw [essSupNorm_const_Ici]; norm_num
    bdd_b := fun _ => essBoundedOn_const _ _
    qmp_g := qmp_sub_const 1 0
    σ_pos := by dsimp [E]; norm_num
    τ_pos := fun _ => by dsimp [E]; norm_num
    g_bounds := fun t _ => by dsimp [E]; constructor <;> linarith
    h_bounds := fun _ t _ => by dsimp [E]; constructor <;> linarith
  }
  have hB : ∀ s ≥ (0 : ℝ), (1 : ℝ) ≤ E.totalB s := fun _ _ => by
    simp [E, NeutralEq.totalB_apply]
  have hTest : thm42Test E 0 < 1 := by
    rw [thm42Test_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      NeutralEq.totalB_apply, E]
    rw [essSupNorm_const_Ici, essSupNorm_const_Ici, essSupNorm_const_Ici, essSupNorm_const_Ici]
    norm_num
  refine ⟨E, 0, 1, le_rfl, by norm_num, hAdm, hB, hTest, ?_, ?_, ?_⟩
  · exact ⟨0, le_rfl, by dsimp [E]; norm_num⟩
  · exact ⟨0, le_rfl, by dsimp [E]; norm_num⟩
  · exact ⟨0, le_rfl, by dsimp [E]; norm_num⟩

/-! ### Disproof of the Section 4 comparison prose claim -/

/-- Disproof of the Section 4 comparison claim that any of conditions `(1.4)`–`(1.6)` implies the
hypotheses of Corollary 2: the constant-coefficient admissible neutral
equation with `a = 2/5`, `b = 1`, `g(t) = t - 1`, `h(t) = t - exp (-1)` satisfies `(1.4)` while
strictly violating the Corollary 2 inequality `(‖a/b‖ + τ) * ‖b‖ < 1 - ‖a‖`. -/
theorem comparison_5_1_implies_cor4_2_false :
    ∃ (E : NeutralEq 1) (t₀ b₀ : ℝ),
      0 ≤ t₀ ∧ 0 < b₀ ∧
      E.Admissible t₀ ∧
      (∀ t ≥ t₀, b₀ ≤ E.b 0 t) ∧
      essSupNorm (E.b 0) (Ici t₀) * E.τ 0 ≤ (Real.exp 1)⁻¹ ∧
      essSupNorm E.a (Ici t₀) +
        essSupNorm (E.b 0) (Ici t₀) * essSupNorm (fun t => E.a t / E.b 0 t) (Ici t₀) < 1 ∧
      ¬ ((essSupNorm (fun t => E.a t / E.b 0 t) (Ici t₀) + E.τ 0) *
          essSupNorm (E.b 0) (Ici t₀) < 1 - essSupNorm E.a (Ici t₀)) := by
  let E : NeutralEq 1 := {
    a := fun _ => (2 / 5 : ℝ)
    b := fun _ _ => (1 : ℝ)
    g := fun t => t - 1
    h := fun _ t => t - Real.exp (-1)
    σ := 1
    τ := fun _ => Real.exp (-1)
  }
  have hAdm : E.Admissible 0 := {
    meas_a := measurable_const
    meas_b := fun _ => measurable_const
    meas_g := (measurable_id.sub measurable_const).nullMeasurable
    meas_h := fun _ => (measurable_id.sub measurable_const).nullMeasurable
    bdd_a := essBoundedOn_const _ _
    norm_a_lt_one := by dsimp [E]; rw [essSupNorm_const_Ici]; norm_num
    bdd_b := fun _ => essBoundedOn_const _ _
    qmp_g := qmp_sub_const 1 0
    σ_pos := by dsimp [E]; norm_num
    τ_pos := fun _ => Real.exp_pos (-1)
    g_bounds := fun t _ => by dsimp [E]; constructor <;> linarith
    h_bounds := fun _ t _ => by
      dsimp [E]; exact ⟨by linarith [Real.exp_pos (-1)], by linarith⟩
  }
  have ha : essSupNorm E.a (Ici 0) = 2 / 5 := by dsimp [E]; rw [essSupNorm_const_Ici]; norm_num
  have hb : essSupNorm (E.b 0) (Ici 0) = 1 := by dsimp [E]; rw [essSupNorm_const_Ici]; norm_num
  have hab : essSupNorm (fun t => E.a t / E.b 0 t) (Ici 0) = 2 / 5 := by
    dsimp [E]; rw [essSupNorm_const_Ici]; norm_num
  refine ⟨E, 0, 1, le_rfl, by norm_num, hAdm, fun _ _ => le_rfl, ?_, ?_, ?_⟩
  · rw [hb, one_mul]; dsimp [E]; rw [Real.exp_neg]
  · rw [ha, hb, hab]; norm_num
  · rw [ha, hb, hab, mul_one]; dsimp [E]; rw [Real.exp_neg]
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hinv : (1 / 3 : ℝ) < (Real.exp 1)⁻¹ := by
      simpa [one_div] using inv_strictAnti₀ (Real.exp_pos 1) he3
    linarith

end Papers.arxiv_2012_11491
