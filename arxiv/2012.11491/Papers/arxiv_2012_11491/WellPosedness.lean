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
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Well-Posedness, Fundamental Function, and Cauchy Representation

This module proves global existence and uniqueness of solutions to the linear neutral IVP
(2.1)–(2.2), constructs the canonical fundamental function `X(t, s)` and its jointly measurable
locally bounded `t`-derivative kernel, proves the repaired Cauchy representation formula
(correcting the upper integration limits in equation `(2.4)`), and disproves the literal
`(2.4)` formula under all standing assumptions of Section 2 using only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2012_11491

open MeasureTheory Set Filter
open scoped Topology ENNReal

/-! ### Auxiliary measure, calculus, and Bielecki norm helpers -/

private lemma ae_of_le {μ ν : Measure ℝ} (h : μ ≤ ν) {P : ℝ → Prop} (hP : ∀ᵐ x ∂ν, P x) :
    ∀ᵐ x ∂μ, P x :=
  ae_mono h hP

private lemma restrict_Icc_le_Ici {a b : ℝ} :
    volume.restrict (Icc a b) ≤ volume.restrict (Ici a) :=
  Measure.restrict_mono Icc_subset_Ici_self le_rfl

private lemma restrict_Ioc_le_Icc {a b c d : ℝ} (h1 : a ≤ c) (h2 : d ≤ b) :
    volume.restrict (Ioc c d) ≤ volume.restrict (Icc a b) :=
  Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc h1 h2)) le_rfl

private lemma ae_Ici_of_ae_Icc_nat {t₀ : ℝ} {P : ℝ → Prop}
    (h : ∀ N : ℕ, ∀ᵐ t ∂volume.restrict (Icc t₀ (t₀ + N)), P t) :
    ∀ᵐ t ∂volume.restrict (Ici t₀), P t := by
  have hunion : Ici t₀ = ⋃ N : ℕ, Icc t₀ (t₀ + N) := by
    ext t; simp only [mem_Ici, mem_iUnion, mem_Icc]
    refine ⟨fun ht => ?_, fun ⟨_, ht, _⟩ => ht⟩
    obtain ⟨N, hN⟩ := exists_nat_ge (t - t₀); exact ⟨N, ht, by linarith⟩
  rw [hunion, ae_restrict_iUnion_iff]; exact h

private lemma ioc_inter_ici {a b s : ℝ} (hs : a < s) : Ioc a b ∩ Ici s = Icc s b := by
  ext u; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
  exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨hs.trans_le h1, h2⟩, h1⟩⟩

private lemma ioc_inter_iic {a b u : ℝ} (hu : u ≤ b) : Ioc a b ∩ Iic u = Ioc a u := by
  ext s; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
  exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2.trans hu⟩, h2⟩⟩

private lemma icc_inter_iic {a b u : ℝ} (hu : u ≤ b) : Icc a b ∩ Iic u = Icc a u := by
  ext s; simp only [mem_inter_iff, mem_Icc, mem_Iic]
  exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2.trans hu⟩, h2⟩⟩

private lemma intervalIntegrable_of_essBoundedOn {u : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hm : AEStronglyMeasurable u (volume.restrict (Icc a b))) (hb : EssBoundedOn u (Icc a b)) :
    IntervalIntegrable u volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hle : volume.restrict (Ioc a b) ≤ volume.restrict (Icc a b) :=
    restrict_Ioc_le_Icc le_rfl le_rfl
  refine Integrable.mono' (integrableOn_const (C := essSupNorm u (Icc a b))
    (hs := measure_Ioc_lt_top.ne)) (hm.mono_measure hle) ?_
  filter_upwards [ae_of_le hle (ae_abs_le_essSupNorm hb)] with t ht
  simpa [Real.norm_eq_abs] using ht

private lemma integrable_Ioc_mul_essBdd {f g : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (hfm : AEStronglyMeasurable f (volume.restrict (Icc a b)))
    (hgm : AEStronglyMeasurable g (volume.restrict (Icc a b)))
    (hgb : EssBoundedOn g (Icc a b))
    (hfb : ∀ᵐ s ∂volume.restrict (Icc a b), |f s| ≤ C) :
    Integrable (fun s => f s * g s) (volume.restrict (Ioc a b)) := by
  change IntegrableOn _ (Ioc a b) volume
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine intervalIntegrable_of_essBoundedOn hab (hfm.mul hgm)
    (essBoundedOn_of_ae_le (C := C * essSupNorm g (Icc a b)) ?_)
  filter_upwards [hfb, ae_abs_le_essSupNorm hgb] with s hf hg
  rw [abs_mul]; exact mul_le_mul hf hg (abs_nonneg _) hC

private lemma isLocallyACOnIci_of_local_integral {t₀ c : ℝ} {x : ℝ → ℝ}
    (h : ∀ t₁ ≥ t₀, ∃ u : ℝ → ℝ,
      (∀ t ∈ Icc t₀ t₁, x t = c + ∫ ξ in t₀..t, u ξ) ∧ IntervalIntegrable u volume t₀ t₁) :
    ODE.IsLocallyACOnIci x t₀ := by
  rw [ODE.isLocallyACOnIci_iff]; intro a b ha hab
  obtain ⟨u, hxu, hui⟩ := h b (ha.trans hab)
  have hu_ab : IntervalIntegrable u volume a b := hui.mono_set
    (by rw [uIcc_of_le hab, uIcc_of_le (ha.trans hab)]; exact Icc_subset_Icc ha le_rfl)
  have hconst :=
    (ODE.isLocallyACOnIci_const (c + ∫ ξ in t₀..a, u ξ) a).absolutelyContinuousOnInterval
      le_rfl hab
  refine (hconst.add (hu_ab.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)).congr
    fun t ht => ?_
  rw [uIcc_of_le hab] at ht
  have h1 : IntervalIntegrable u volume t₀ a := hui.mono_set
    (by rw [uIcc_of_le ha, uIcc_of_le (ha.trans hab)]; exact Icc_subset_Icc le_rfl hab)
  have h2 : IntervalIntegrable u volume a t := hu_ab.mono_set
    (by rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc le_rfl ht.2)
  simp only [Pi.add_apply]
  rw [hxu t ⟨ha.trans ht.1, ht.2⟩, ← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    add_assoc]

private lemma ae_deriv_of_local_integral {t₀ t₁ c : ℝ} {u x : ℝ → ℝ} (ht₁ : t₀ ≤ t₁)
    (hu : IntervalIntegrable u volume t₀ (t₁ + 1))
    (hx : ∀ t ∈ Icc t₀ (t₁ + 1), x t = c + ∫ ξ in t₀..t, u ξ) :
    deriv x =ᵐ[volume.restrict (Icc t₀ t₁)] u := by
  have hmem : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), t ∈ Ioo t₀ (t₁ + 1) := by
    have hae : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), t ∈ Ioc t₀ t₁ := by
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]; exact ae_restrict_mem measurableSet_Ioc
    exact hae.mono fun t ht => ⟨ht.1, by linarith [ht.2]⟩
  filter_upwards [hmem, ae_restrict_of_ae hu.ae_hasDerivAt_integral] with t ht hdt
  have ht_u : t ∈ uIcc t₀ (t₁ + 1) := by rw [uIcc_of_le (by linarith)]; exact ⟨ht.1.le, ht.2.le⟩
  have heq : x =ᶠ[𝓝 t] fun τ => c + ∫ ξ in t₀..τ, u ξ := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ; exact hx τ ⟨hτ.1.le, hτ.2.le⟩
  exact (((hdt ht_u t₀ left_mem_uIcc).const_add c).congr_of_eventuallyEq heq).deriv

private lemma abs_integral_exp_le {β s y t C : ℝ} {v : ℝ → ℝ}
    (hβ : 0 < β) (hsy : s ≤ y) (hyt : y ≤ t) (hC : 0 ≤ C)
    (hv : ∀ᵐ ξ ∂volume.restrict (Ioc s y), |v ξ| ≤ Real.exp (β * (ξ - s)) * C) :
    |∫ ξ in s..y, v ξ| ≤ (Real.exp (β * (t - s)) / β) * C := by
  rw [ae_restrict_iff' measurableSet_Ioc] at hv
  have h1 : ‖∫ ξ in s..y, v ξ‖ ≤ ∫ ξ in s..y, Real.exp (β * (ξ - s)) * C :=
    intervalIntegral.norm_integral_le_of_norm_le hsy
      (hv.mono fun ξ hξ hm => by simpa [Real.norm_eq_abs] using hξ hm)
      (Continuous.intervalIntegrable (by fun_prop) s y)
  rw [Real.norm_eq_abs, intervalIntegral.integral_mul_const] at h1
  have hd : ∀ ξ ∈ uIcc s y,
      HasDerivAt (fun τ => Real.exp (β * (τ - s)) / β) (Real.exp (β * (ξ - s))) ξ := fun ξ _ => by
    simpa [mul_div_cancel_right₀ _ hβ.ne'] using
      (((hasDerivAt_id ξ).sub_const s).const_mul β).exp.div_const β
  have hint : ∫ ξ in s..y, Real.exp (β * (ξ - s)) ≤ Real.exp (β * (t - s)) / β := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) s y),
      show Real.exp (β * (s - s)) = 1 by simp, ← sub_div]
    have hexp : Real.exp (β * (y - s)) ≤ Real.exp (β * (t - s)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hβ.le)
    exact div_le_div_of_nonneg_right (by linarith) hβ.le
  exact h1.trans (mul_le_mul_of_nonneg_right hint hC)

private noncomputable def bieleckiNorm (t₀ t₁ β : ℝ) (v : ℝ → ℝ) : ℝ :=
  essSupNorm (fun t => Real.exp (-β * (t - t₀)) * v t) (Icc t₀ t₁)

private noncomputable def bieleckiBeta {m : ℕ} (E : NeutralEq m) (t₀ : ℝ) : ℝ :=
  2 * ((∑ k : Fin m, essSupNorm (E.b k) (Ici t₀)) + 1) / (1 - essSupNorm E.a (Ici t₀))

private noncomputable def bieleckiQ {m : ℕ} (E : NeutralEq m) (t₀ : ℝ) : ℝ :=
  essSupNorm E.a (Ici t₀) +
    (∑ k : Fin m, essSupNorm (E.b k) (Ici t₀)) / bieleckiBeta E t₀

private lemma bieleckiBeta_pos {m : ℕ} {E : NeutralEq m} {t₀ : ℝ} (hE : E.Admissible t₀) :
    0 < bieleckiBeta E t₀ := by
  have hB : 0 ≤ ∑ k : Fin m, essSupNorm (E.b k) (Ici t₀) :=
    Finset.sum_nonneg fun _ _ => essSupNorm_nonneg _ _
  have h1 : 0 < 1 - essSupNorm E.a (Ici t₀) := sub_pos.mpr hE.norm_a_lt_one
  unfold bieleckiBeta; positivity

private lemma bieleckiQ_nonneg {m : ℕ} {E : NeutralEq m} {t₀ : ℝ} (hE : E.Admissible t₀) :
    0 ≤ bieleckiQ E t₀ :=
  add_nonneg (essSupNorm_nonneg _ _)
    (div_nonneg (Finset.sum_nonneg fun _ _ => essSupNorm_nonneg _ _) (bieleckiBeta_pos hE).le)

private lemma bieleckiQ_lt_one {m : ℕ} {E : NeutralEq m} {t₀ : ℝ} (hE : E.Admissible t₀) :
    bieleckiQ E t₀ < 1 := by
  unfold bieleckiQ bieleckiBeta
  set A := essSupNorm E.a (Ici t₀); set B := ∑ k : Fin m, essSupNorm (E.b k) (Ici t₀)
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => essSupNorm_nonneg _ _
  have h1A : 0 < 1 - A := sub_pos.mpr hE.norm_a_lt_one
  have hdiv : B / (2 * (B + 1) / (1 - A)) ≤ (1 - A) / 2 := by
    rw [div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  linarith

private lemma ae_abs_b_le {m : ℕ} {E : NeutralEq m} {t₀ t₁ : ℝ} (hE : E.Admissible t₀) :
    ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), ∀ k : Fin m, |E.b k t| ≤ essSupNorm (E.b k) (Ici t₀) :=
  ae_all_iff.mpr fun k => ae_of_le restrict_Icc_le_Ici (ae_abs_le_essSupNorm (hE.bdd_b k))

/-! ### Uniqueness of IVP solutions -/

private lemma eqOn_Icc_of_local_solutions {m : ℕ} {E : NeutralEq m} {t₀ t₁ : ℝ}
    {f φ ψ x₁ x₂ : ℝ → ℝ} (hE : E.Admissible t₀)
    (hac₁ : ODE.IsLocallyACOnIci x₁ t₀) (hac₂ : ODE.IsLocallyACOnIci x₂ t₀)
    (hb₁ : EssBoundedOn (deriv x₁) (Icc t₀ t₁)) (hb₂ : EssBoundedOn (deriv x₂) (Icc t₀ t₁))
    (hinit₁ : ∀ t ≤ t₀, x₁ t = φ t) (hinit₂ : ∀ t ≤ t₀, x₂ t = φ t)
    (heq₁ : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
      deriv x₁ t - E.a t * (if E.g t < t₀ then ψ (E.g t) else deriv x₁ (E.g t)) +
        ∑ k : Fin m, E.b k t * x₁ (E.h k t) = f t)
    (heq₂ : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
      deriv x₂ t - E.a t * (if E.g t < t₀ then ψ (E.g t) else deriv x₂ (E.g t)) +
        ∑ k : Fin m, E.b k t * x₂ (E.h k t) = f t) :
    ∀ t ∈ Icc t₀ t₁, x₁ t = x₂ t := by
  set w : ℝ → ℝ := x₁ - x₂; set u : ℝ → ℝ := deriv w
  set β := bieleckiBeta E t₀; set V := bieleckiNorm t₀ t₁ β u
  have hβ := bieleckiBeta_pos hE; have hV0 : 0 ≤ V := essSupNorm_nonneg _ _
  have hw_ac : ODE.IsLocallyACOnIci w t₀ := hac₁.sub hac₂
  have hw_init : ∀ t ≤ t₀, w t = 0 := fun t ht => by simp [w, hinit₁ t ht, hinit₂ t ht]
  have hqmp := hE.qmp_g.mono_left
    (Measure.absolutelyContinuous_of_le (restrict_Icc_le_Ici (b := t₁)))
  have hd_sub_Ici : ∀ᵐ t ∂volume.restrict (Ici t₀), u t = deriv x₁ t - deriv x₂ t := by
    filter_upwards [hac₁.ae_differentiableAt, hac₂.ae_differentiableAt] with t h1 h2
    exact deriv_sub h1 h2
  have hd_sub := ae_of_le (restrict_Icc_le_Ici (b := t₁)) hd_sub_Ici
  have hneg2 : EssBoundedOn (fun t => -deriv x₂ t) (Icc t₀ t₁) :=
    essBoundedOn_of_abs_le_ae hb₂ (Filter.Eventually.of_forall fun _ => by simp)
  have hu_b : EssBoundedOn u (Icc t₀ t₁) := essBoundedOn_of_abs_le_ae
    (by simpa only [← sub_eq_add_neg] using essBoundedOn_add hb₁ hneg2)
    (hd_sub.mono fun _ ht => by rw [ht])
  have hu_wb : EssBoundedOn (fun t => Real.exp (-β * (t - t₀)) * u t) (Icc t₀ t₁) := by
    refine essBoundedOn_of_ae_le (C := essSupNorm u (Icc t₀ t₁)) ?_
    filter_upwards [ae_abs_le_essSupNorm hu_b, ae_restrict_mem measurableSet_Icc] with t ht hm
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have he1 : Real.exp (-β * (t - t₀)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hm.1])
    exact (mul_le_mul he1 ht (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hu_exp : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), |u t| ≤ Real.exp (β * (t - t₀)) * V := by
    filter_upwards [ae_abs_le_essSupNorm hu_wb] with t ht
    rw [abs_mul, abs_of_pos (Real.exp_pos _)] at ht
    change Real.exp (-β * (t - t₀)) * |u t| ≤ V at ht
    have h1 : Real.exp (β * (t - t₀)) * Real.exp (-β * (t - t₀)) = 1 := by
      rw [← Real.exp_add, show β * (t - t₀) + -β * (t - t₀) = 0 by ring, Real.exp_zero]
    have hmul := mul_le_mul_of_nonneg_left ht (Real.exp_pos (β * (t - t₀))).le
    linarith [show Real.exp (β * (t - t₀)) * (Real.exp (-β * (t - t₀)) * |u t|) = |u t| by
      rw [← mul_assoc, h1, one_mul]]
  have hgu_ae : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
      E.g t ∈ Icc t₀ t₁ → Real.exp (-β * (E.g t - t₀)) * |u (E.g t)| ≤ V :=
    (ae_comp_of_qmp hqmp measurableSet_Icc (ae_abs_le_essSupNorm hu_wb)).mono fun t ht hm => by
      simpa [abs_mul, abs_of_pos (Real.exp_pos _), V, bieleckiNorm] using ht hm
  have hle_V : V ≤ bieleckiQ E t₀ * V := by
    refine essSupNorm_le_of_ae_le (mul_nonneg (bieleckiQ_nonneg hE) hV0) ?_
    filter_upwards [heq₁, heq₂, hd_sub, ae_comp_of_qmp hqmp measurableSet_Ici hd_sub_Ici,
      ae_of_le restrict_Icc_le_Ici (ae_abs_le_essSupNorm hE.bdd_a), ae_abs_b_le hE, hgu_ae,
      ae_restrict_mem measurableSet_Icc] with t h1 h2 hdu hgdu hat hbt hgu htm
    have hu_eq : u t = neutralShiftOp E.a E.g t₀ u t -
        ∑ k : Fin m, E.b k t * (if t₀ ≤ E.h k t then ∫ ξ in t₀..E.h k t, u ξ else 0) := by
      have hsh : E.a t * ((if E.g t < t₀ then ψ (E.g t) else deriv x₁ (E.g t)) -
          (if E.g t < t₀ then ψ (E.g t) else deriv x₂ (E.g t))) =
          neutralShiftOp E.a E.g t₀ u t := by
        rw [neutralShiftOp_apply]
        by_cases hlt : E.g t < t₀
        · simp [hlt, not_le.mpr hlt]
        · have hge := not_lt.mp hlt; simp only [hlt, ↓reduceIte, hge, hgdu hge]
      have hsum : ∑ k : Fin m, E.b k t * (if t₀ ≤ E.h k t then ∫ ξ in t₀..E.h k t, u ξ else 0) =
          (∑ k : Fin m, E.b k t * x₁ (E.h k t)) - ∑ k : Fin m, E.b k t * x₂ (E.h k t) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← mul_sub]; congr 1; split_ifs with hk
        · simpa [u, w, hw_init t₀ le_rfl] using hw_ac.integral_deriv_eq_sub le_rfl hk
        · exact (hw_init (E.h k t) (le_of_not_ge hk)).symm
      linarith
    have ht1 : Real.exp (-β * (t - t₀)) * |neutralShiftOp E.a E.g t₀ u t| ≤
        essSupNorm E.a (Ici t₀) * V := by
      rw [neutralShiftOp_apply]; split_ifs with hge
      · have hg_le : E.g t ≤ t := by linarith [(hE.g_bounds t htm.1).1]
        have hsp : Real.exp (-β * (t - t₀)) =
            Real.exp (-β * (t - E.g t)) * Real.exp (-β * (E.g t - t₀)) := by
          rw [← Real.exp_add]; congr 1; ring
        have he1 : Real.exp (-β * (t - E.g t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        rw [abs_mul, hsp]
        have hmul := mul_le_mul (mul_le_mul he1 hat (abs_nonneg _) zero_le_one)
          (hgu ⟨hge, hg_le.trans htm.2⟩) (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
          (mul_nonneg zero_le_one (essSupNorm_nonneg _ _))
        linarith
      · simp only [abs_zero, mul_zero]; exact mul_nonneg (essSupNorm_nonneg _ _) hV0
    have ht2 : Real.exp (-β * (t - t₀)) *
        |∑ k : Fin m, E.b k t * (if t₀ ≤ E.h k t then ∫ ξ in t₀..E.h k t, u ξ else 0)| ≤
        ((∑ k : Fin m, essSupNorm (E.b k) (Ici t₀)) / β) * V := by
      have hk_le : ∀ k : Fin m, Real.exp (-β * (t - t₀)) *
          |E.b k t * (if t₀ ≤ E.h k t then ∫ ξ in t₀..E.h k t, u ξ else 0)| ≤
          (essSupNorm (E.b k) (Ici t₀) / β) * V := by
        intro k
        rw [abs_mul]; split_ifs with hk
        · have hh_le : E.h k t ≤ t := by linarith [(hE.h_bounds k t htm.1).1]
          have hi : |∫ ξ in t₀..E.h k t, u ξ| ≤ (Real.exp (β * (t - t₀)) / β) * V :=
            abs_integral_exp_le hβ hk hh_le hV0
              (ae_of_le (restrict_Ioc_le_Icc le_rfl (hh_le.trans htm.2)) hu_exp)
          have h1 : Real.exp (-β * (t - t₀)) * (Real.exp (β * (t - t₀)) / β) = 1 / β := by
            rw [mul_div_assoc', ← Real.exp_add,
              show -β * (t - t₀) + β * (t - t₀) = 0 by ring, Real.exp_zero]
          have h2 := mul_le_mul_of_nonneg_left
            (mul_le_mul (hbt k) hi (abs_nonneg _) (essSupNorm_nonneg _ _))
            (Real.exp_pos (-β * (t - t₀))).le
          calc _ ≤ _ := h2
            _ = essSupNorm (E.b k) (Ici t₀) *
                  (Real.exp (-β * (t - t₀)) * (Real.exp (β * (t - t₀)) / β)) * V := by ring
            _ = (essSupNorm (E.b k) (Ici t₀) / β) * V := by rw [h1]; ring
        · simp only [abs_zero, mul_zero]
          exact mul_nonneg (div_nonneg (essSupNorm_nonneg _ _) hβ.le) hV0
      calc _ ≤ ∑ k : Fin m, Real.exp (-β * (t - t₀)) *
              |E.b k t * (if t₀ ≤ E.h k t then ∫ ξ in t₀..E.h k t, u ξ else 0)| := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le
        _ ≤ ∑ k : Fin m, (essSupNorm (E.b k) (Ici t₀) / β) * V :=
            Finset.sum_le_sum fun k _ => hk_le k
        _ = ((∑ k : Fin m, essSupNorm (E.b k) (Ici t₀)) / β) * V := by
            rw [← Finset.sum_mul, Finset.sum_div]
    rw [abs_mul, abs_of_pos (Real.exp_pos _), hu_eq]
    have htri := abs_sub (neutralShiftOp E.a E.g t₀ u t)
      (∑ k : Fin m, E.b k t * (if t₀ ≤ E.h k t then ∫ ξ in t₀..E.h k t, u ξ else 0))
    have hq_def : bieleckiQ E t₀ = essSupNorm E.a (Ici t₀) +
        (∑ k : Fin m, essSupNorm (E.b k) (Ici t₀)) / β := rfl
    rw [hq_def]; nlinarith [Real.exp_pos (-β * (t - t₀))]
  have hV_eq : V = 0 := by have hq := bieleckiQ_lt_one hE; nlinarith
  have hu0 : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), u t = 0 :=
    hu_exp.mono fun t ht => abs_nonpos_iff.mp (by rwa [hV_eq, mul_zero] at ht)
  intro t ht
  have hint : ∫ ξ in t₀..t, u ξ = w t := by
    simpa [u, hw_init t₀ le_rfl] using hw_ac.integral_deriv_eq_sub le_rfl ht.1
  have hint0 : ∫ ξ in t₀..t, u ξ = 0 := by
    rw [intervalIntegral.integral_of_le ht.1,
      integral_congr_ae (ae_of_le (restrict_Ioc_le_Icc le_rfl ht.2) hu0), integral_zero]
  exact sub_eq_zero.mp (by linarith : w t = 0)

/-- Global uniqueness of solutions to the linear neutral IVP (2.1)–(2.2) (Section 2). -/
theorem isSolution_unique {m : ℕ} {E : NeutralEq m} {t₀ : ℝ} {f φ ψ x₁ x₂ : ℝ → ℝ}
    (hE : E.Admissible t₀) (hx₁ : IsSolution E t₀ f φ ψ x₁)
    (hx₂ : IsSolution E t₀ f φ ψ x₂) :
    ∀ t : ℝ, x₁ t = x₂ t := by
  rw [isSolution_iff] at hx₁ hx₂; intro t
  by_cases ht : t ≤ t₀
  · rw [hx₁.2.2.1 t ht, hx₂.2.2.1 t ht]
  · have ht0 := le_of_not_ge ht
    exact eqOn_Icc_of_local_solutions hE hx₁.1 hx₂.1 (hx₁.2.1 t ht0) (hx₂.2.1 t ht0)
      hx₁.2.2.1 hx₂.2.2.1 (ae_of_le restrict_Icc_le_Ici hx₁.2.2.2)
      (ae_of_le restrict_Icc_le_Ici hx₂.2.2.2) t ⟨ht0, le_rfl⟩

/-! ### Parametric derivative kernel and canonical fundamental function -/

private noncomputable def kernelIter {m : ℕ} (E : NeutralEq m) (t₁ : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, t, s => if t ∈ Icc s t₁ then - ∑ k : Fin m, (if s ≤ E.h k t then E.b k t else 0) else 0
  | n + 1, t, s =>
      if t ∈ Icc s t₁ then
        (if s ≤ E.g t then E.a t * kernelIter E t₁ n (E.g t) s else 0) -
          ∑ k : Fin m, E.b k t *
            (if s ≤ E.h k t then ∫ ξ in s..E.h k t, kernelIter E t₁ n ξ s else 0)
      else 0

private lemma measurable_kernelIter {m : ℕ} {E : NeutralEq m} {t₁ : ℝ}
    (ha_m : Measurable E.a) (hb_m : ∀ k, Measurable (E.b k))
    (hg_m : Measurable E.g) (hh_m : ∀ k, Measurable (E.h k)) :
    ∀ n : ℕ, Measurable (fun p : ℝ × ℝ => kernelIter E t₁ n p.1 p.2)
  | 0 =>
    Measurable.ite ((measurableSet_le measurable_snd measurable_fst).inter
        (measurableSet_le measurable_fst measurable_const))
      (Measurable.neg (Finset.measurable_sum Finset.univ fun k _ =>
        Measurable.ite (measurableSet_le measurable_snd ((hh_m k).comp measurable_fst))
          ((hb_m k).comp measurable_fst) measurable_const)) measurable_const
  | n + 1 => by
    have ih := measurable_kernelIter (t₁ := t₁) ha_m hb_m hg_m hh_m n
    refine Measurable.ite ((measurableSet_le measurable_snd measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)) (Measurable.sub ?_ ?_) measurable_const
    · exact Measurable.ite (measurableSet_le measurable_snd (hg_m.comp measurable_fst))
        ((ha_m.comp measurable_fst).mul
          (ih.comp ((hg_m.comp measurable_fst).prodMk measurable_snd))) measurable_const
    · refine Finset.measurable_sum Finset.univ fun k _ => ((hb_m k).comp measurable_fst).mul ?_
      have hG : Measurable (fun q : (ℝ × ℝ) × ℝ =>
          if q.1.2 < q.2 ∧ q.2 ≤ E.h k q.1.1 then kernelIter E t₁ n q.2 q.1.2 else 0) :=
        Measurable.ite
          ((measurableSet_lt (measurable_snd.comp measurable_fst) measurable_snd).inter
            (measurableSet_le measurable_snd
              ((hh_m k).comp (measurable_fst.comp measurable_fst))))
          (ih.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))) measurable_const
      rw [show (fun p : ℝ × ℝ => if p.2 ≤ E.h k p.1 then
            ∫ ξ in p.2..E.h k p.1, kernelIter E t₁ n ξ p.2 else 0) = fun p =>
            if p.2 ≤ E.h k p.1 then
              ∫ ξ, (if p.2 < ξ ∧ ξ ≤ E.h k p.1 then kernelIter E t₁ n ξ p.2 else 0) else 0 from
          funext fun ⟨t, s⟩ => by
            split_ifs with hk
            · rw [intervalIntegral.integral_of_le hk, ← integral_indicator measurableSet_Ioc]
              simp [Set.indicator, mem_Ioc]
            · rfl]
      exact Measurable.ite (measurableSet_le measurable_snd ((hh_m k).comp measurable_fst))
        hG.stronglyMeasurable.integral_prod_right'.measurable measurable_const

private lemma ae_abs_kernelIter_le {m : ℕ} {E : NeutralEq m} {t₀ t₁ : ℝ} (hE : E.Admissible t₀) :
    ∀ n : ℕ, ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), ∀ s ∈ Icc t₀ t₁,
      |kernelIter E t₁ n t s| ≤
        Real.exp (bieleckiBeta E t₀ * (t - s)) * bieleckiQ E t₀ ^ n *
          (∑ k : Fin m, essSupNorm (E.b k) (Ici t₀)) := by
  set β := bieleckiBeta E t₀; set q := bieleckiQ E t₀
  set B := ∑ k : Fin m, essSupNorm (E.b k) (Ici t₀)
  have hβ := bieleckiBeta_pos hE; have hq0 := bieleckiQ_nonneg hE
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => essSupNorm_nonneg _ _
  have ha_ae := ae_of_le (restrict_Icc_le_Ici (b := t₁)) (ae_abs_le_essSupNorm hE.bdd_a)
  have hqmp := hE.qmp_g.mono_left
    (Measure.absolutelyContinuous_of_le (restrict_Icc_le_Ici (b := t₁)))
  intro n; induction n with
  | zero =>
    filter_upwards [ae_abs_b_le hE] with t hbt s _
    simp only [kernelIter, pow_zero, mul_one]
    by_cases hts : t ∈ Icc s t₁
    · simp only [hts, ↓reduceIte, abs_neg]
      have h1 : |∑ k : Fin m, if s ≤ E.h k t then E.b k t else 0| ≤ B :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => by
          split_ifs
          · exact hbt k
          · simp [essSupNorm_nonneg])
      nlinarith [Real.one_le_exp (mul_nonneg hβ.le (sub_nonneg.mpr hts.1))]
    · simp only [hts, ↓reduceIte, abs_zero]; exact mul_nonneg (Real.exp_pos _).le hB0
  | succ n ih =>
    filter_upwards [ha_ae, ae_abs_b_le hE, ae_comp_of_qmp hqmp measurableSet_Icc ih,
      ae_restrict_mem measurableSet_Icc] with t hat hbt hgn htm s hs
    simp only [kernelIter]
    by_cases hts : t ∈ Icc s t₁
    · simp only [hts, ↓reduceIte]
      have hqnB : 0 ≤ q ^ n * B := mul_nonneg (pow_nonneg hq0 n) hB0
      have ht1 : |if s ≤ E.g t then E.a t * kernelIter E t₁ n (E.g t) s else 0| ≤
          essSupNorm E.a (Ici t₀) * (Real.exp (β * (t - s)) * q ^ n * B) := by
        split_ifs with hge
        · have hg_le : E.g t ≤ t := by linarith [(hE.g_bounds t htm.1).1]
          have he : Real.exp (β * (E.g t - s)) ≤ Real.exp (β * (t - s)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hβ.le)
          rw [abs_mul]
          refine (mul_le_mul hat (hgn ⟨hs.1.trans hge, hg_le.trans htm.2⟩ s hs)
            (abs_nonneg _) (essSupNorm_nonneg _ _)).trans ?_
          exact mul_le_mul_of_nonneg_left
            (by rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right he hqnB)
            (essSupNorm_nonneg _ _)
        · rw [abs_zero]
          exact mul_nonneg (essSupNorm_nonneg _ _)
            (by rw [mul_assoc]; exact mul_nonneg (Real.exp_pos _).le hqnB)
      have ht2 : |∑ k : Fin m, E.b k t *
            (if s ≤ E.h k t then ∫ ξ in s..E.h k t, kernelIter E t₁ n ξ s else 0)| ≤
          (B / β) * (Real.exp (β * (t - s)) * q ^ n * B) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hk_le : ∀ k : Fin m,
            |E.b k t * (if s ≤ E.h k t then ∫ ξ in s..E.h k t, kernelIter E t₁ n ξ s else 0)| ≤
            (essSupNorm (E.b k) (Ici t₀) / β) * (Real.exp (β * (t - s)) * q ^ n * B) := fun k => by
          rw [abs_mul]; split_ifs with hk
          · have hh_le : E.h k t ≤ t := by linarith [(hE.h_bounds k t htm.1).1]
            have hi := abs_integral_exp_le hβ hk hh_le hqnB
              ((ae_of_le (restrict_Ioc_le_Icc hs.1 (hh_le.trans htm.2)) ih).mono fun ξ hξ => by
                have := hξ s hs; linarith)
            exact (mul_le_mul (hbt k) hi (abs_nonneg _) (essSupNorm_nonneg _ _)).trans_eq (by ring)
          · simp only [abs_zero, mul_zero]
            exact mul_nonneg (div_nonneg (essSupNorm_nonneg _ _) hβ.le)
              (by rw [mul_assoc]; exact mul_nonneg (Real.exp_pos _).le hqnB)
        exact (Finset.sum_le_sum fun k _ => hk_le k).trans_eq
          (by rw [← Finset.sum_mul, Finset.sum_div])
      have htri := abs_sub (if s ≤ E.g t then E.a t * kernelIter E t₁ n (E.g t) s else 0)
        (∑ k : Fin m, E.b k t *
          (if s ≤ E.h k t then ∫ ξ in s..E.h k t, kernelIter E t₁ n ξ s else 0))
      calc _ ≤ essSupNorm E.a (Ici t₀) * (Real.exp (β * (t - s)) * q ^ n * B) +
              (B / β) * (Real.exp (β * (t - s)) * q ^ n * B) := by linarith
        _ = Real.exp (β * (t - s)) * q ^ (n + 1) * B := by simp only [q, bieleckiQ, pow_succ']; ring
    · simp only [hts, ↓reduceIte, abs_zero]
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hq0 (n + 1))) hB0

private noncomputable def kernelClip {m : ℕ} (E : NeutralEq m) (t₀ t₁ : ℝ) (n : ℕ) (t s : ℝ) : ℝ :=
  let M₀ := Real.exp (bieleckiBeta E t₀ * (t₁ - t₀)) *
    (∑ k : Fin m, essSupNorm (E.b k) (Ici t₀)) * bieleckiQ E t₀ ^ n
  max (-M₀) (min M₀ (kernelIter E t₁ n t s))

private noncomputable def derivKernel {m : ℕ} (E : NeutralEq m) (t₀ t₁ : ℝ) (t s : ℝ) : ℝ :=
  ∑' n : ℕ, kernelClip E t₀ t₁ n t s

private noncomputable def localFund {m : ℕ} (E : NeutralEq m) (t₀ t₁ : ℝ) (t s : ℝ) : ℝ :=
  if s ≤ t then 1 + ∫ τ in s..t, derivKernel E t₀ t₁ τ s else 0

private lemma derivKernel_core {m : ℕ} {E : NeutralEq m} {t₀ t₁ : ℝ} (hE : E.Admissible t₀)
    (ha_m : Measurable E.a) (hb_m : ∀ k, Measurable (E.b k))
    (hg_m : Measurable E.g) (hh_m : ∀ k, Measurable (E.h k)) :
    Measurable (fun p : ℝ × ℝ => derivKernel E t₀ t₁ p.1 p.2) ∧
    (∃ C ≥ 0, ∀ t s : ℝ, |derivKernel E t₀ t₁ t s| ≤ C) ∧
    (∀ᵐ u ∂volume.restrict (Icc t₀ t₁), ∀ s ∈ Icc t₀ u,
      derivKernel E t₀ t₁ u s =
        (if s ≤ E.g u then E.a u * derivKernel E t₀ t₁ (E.g u) s else 0) -
        ∑ k : Fin m, E.b k u * localFund E t₀ t₁ (E.h k u) s) := by
  set β := bieleckiBeta E t₀; set q := bieleckiQ E t₀
  set B := ∑ k : Fin m, essSupNorm (E.b k) (Ici t₀); set M := Real.exp (β * (t₁ - t₀)) * B
  have hβ := bieleckiBeta_pos hE; have hq0 := bieleckiQ_nonneg hE; have hq1 := bieleckiQ_lt_one hE
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => essSupNorm_nonneg _ _
  have hM0 : 0 ≤ M := mul_nonneg (Real.exp_pos _).le hB0
  have hclip_le : ∀ n t s, |kernelClip E t₀ t₁ n t s| ≤ M * q ^ n := fun n t s => by
    have hMn : 0 ≤ M * q ^ n := mul_nonneg hM0 (pow_nonneg hq0 n)
    simp only [kernelClip]; rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hgeom : Summable (fun n : ℕ => M * q ^ n) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left M
  have hsum_all : ∀ t s, Summable (fun n : ℕ => |kernelClip E t₀ t₁ n t s|) := fun t s =>
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => hclip_le n t s) hgeom
  have hK_meas : Measurable (fun p : ℝ × ℝ => derivKernel E t₀ t₁ p.1 p.2) :=
    measurable_of_tendsto_metrizable
      (f := fun N (p : ℝ × ℝ) => ∑ n ∈ Finset.range N, kernelClip E t₀ t₁ n p.1 p.2)
      (fun N => Finset.measurable_sum (Finset.range N) fun n _ =>
        measurable_const.max (measurable_const.min (measurable_kernelIter ha_m hb_m hg_m hh_m n)))
      (tendsto_pi_nhds.mpr fun p => (hsum_all p.1 p.2).of_abs.hasSum.tendsto_sum_nat)
  have hK_bdd : ∃ C ≥ 0, ∀ t s : ℝ, |derivKernel E t₀ t₁ t s| ≤ C := by
    refine ⟨M * (1 - q)⁻¹, mul_nonneg hM0 (inv_nonneg.mpr (sub_nonneg.mpr hq1.le)), fun t s => ?_⟩
    have h1 : |derivKernel E t₀ t₁ t s| ≤ ∑' n, |kernelClip E t₀ t₁ n t s| := by
      have hns : Summable (fun n => ‖kernelClip E t₀ t₁ n t s‖) := by
        simpa only [Real.norm_eq_abs] using hsum_all t s
      simpa only [derivKernel, Real.norm_eq_abs] using norm_tsum_le_tsum_norm hns
    have h2 := Summable.tsum_le_tsum (fun n => hclip_le n t s) (hsum_all t s) hgeom
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1] at h2; exact h1.trans h2
  have hclip_eq : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
      ∀ n : ℕ, ∀ s ∈ Icc t₀ t₁, kernelClip E t₀ t₁ n t s = kernelIter E t₁ n t s := by
    filter_upwards [ae_all_iff.mpr (ae_abs_kernelIter_le (t₁ := t₁) hE),
      ae_restrict_mem measurableSet_Icc] with t ht htm n s hs
    have hle_M : |kernelIter E t₁ n t s| ≤ M * q ^ n := by
      have hexp : Real.exp (β * (t - s)) ≤ Real.exp (β * (t₁ - t₀)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [htm.2, hs.1]) hβ.le)
      exact (ht n s hs).trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hexp (pow_nonneg hq0 n)) hB0).trans_eq (by ring))
    simp only [kernelClip]
    rw [min_eq_right (abs_le.mp hle_M).2, max_eq_right (abs_le.mp hle_M).1]
  have hint_tsum : ∀ s ∈ Icc t₀ t₁, ∀ y ∈ Icc s t₁,
      ∫ ξ in s..y, derivKernel E t₀ t₁ ξ s = ∑' n : ℕ, ∫ ξ in s..y, kernelIter E t₁ n ξ s := by
    intro s hs y hy
    have hFi : ∀ n : ℕ, Integrable (fun ξ => kernelClip E t₀ t₁ n ξ s)
        (volume.restrict (Ioc s y)) := fun n =>
      Integrable.mono' (integrableOn_const (C := M * q ^ n) (hs := measure_Ioc_lt_top.ne))
        ((measurable_const.max (measurable_const.min
          (measurable_kernelIter ha_m hb_m hg_m hh_m n))).comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ξ => by simpa [Real.norm_eq_abs] using hclip_le n ξ s)
    have hFsum : Summable fun n : ℕ => ∫ ξ in Ioc s y, ‖kernelClip E t₀ t₁ n ξ s‖ := by
      refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
        (fun n => ?_) (hgeom.mul_left (volume (Ioc s y)).toReal)
      simpa [setIntegral_const, smul_eq_mul, Measure.real_def] using
        integral_mono (hFi n).norm (integrableOn_const (C := M * q ^ n)
          (hs := measure_Ioc_lt_top.ne)) fun ξ => by simpa [Real.norm_eq_abs] using hclip_le n ξ s
    have hsw := integral_tsum_of_summable_integral_norm hFi hFsum
    rw [intervalIntegral.integral_of_le hy.1]
    simp_rw [derivKernel, ← hsw, intervalIntegral.integral_of_le hy.1]
    congr 1; ext n
    exact integral_congr_ae ((ae_of_le (restrict_Ioc_le_Icc hs.1 hy.2) hclip_eq).mono fun _ h =>
      h n s hs)
  have hg_clip := ae_comp_of_qmp (hE.qmp_g.mono_left
    (Measure.absolutelyContinuous_of_le (restrict_Icc_le_Ici (b := t₁)))) measurableSet_Icc hclip_eq
  refine ⟨hK_meas, hK_bdd, ?_⟩
  filter_upwards [hclip_eq, hg_clip, ae_restrict_mem measurableSet_Icc] with u hu hgu hum s hs
  have hs_Icc : s ∈ Icc t₀ t₁ := ⟨hs.1, hs.2.trans hum.2⟩
  have hu_Icc : u ∈ Icc s t₁ := ⟨hs.2, hum.2⟩
  rw [derivKernel, (hsum_all u s).of_abs.tsum_eq_zero_add,
    show kernelClip E t₀ t₁ 0 u s = - ∑ k : Fin m, (if s ≤ E.h k u then E.b k u else 0) by
      rw [hu 0 s hs_Icc]; simp [kernelIter, hu_Icc]]
  have hstep : ∀ n : ℕ, kernelClip E t₀ t₁ (n + 1) u s =
      (if s ≤ E.g u then E.a u * kernelClip E t₀ t₁ n (E.g u) s else 0) -
      ∑ k : Fin m, E.b k u *
        (if s ≤ E.h k u then ∫ ξ in s..E.h k u, kernelIter E t₁ n ξ s else 0) := fun n => by
    rw [hu (n + 1) s hs_Icc]; simp only [kernelIter, hu_Icc, ↓reduceIte]; congr 1
    split_ifs with hge
    · rw [hgu ⟨hs.1.trans hge, by linarith [(hE.g_bounds u hum.1).1, hum.2]⟩ n s hs_Icc]
    · rfl
  simp_rw [hstep]
  have hs1 : Summable (fun n => if s ≤ E.g u then
      E.a u * kernelClip E t₀ t₁ n (E.g u) s else 0) := by
    split_ifs
    · exact (hsum_all (E.g u) s).of_abs.mul_left (E.a u)
    · exact summable_zero
  have hs2_k : ∀ k : Fin m, Summable (fun n => E.b k u *
      (if s ≤ E.h k u then ∫ ξ in s..E.h k u, kernelIter E t₁ n ξ s else 0)) := fun k => by
    split_ifs with hk
    · have hh_le : E.h k u ≤ t₁ := by linarith [(hE.h_bounds k u hum.1).1, hum.2]
      refine (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_)
        (hgeom.mul_right (E.h k u - s))).of_abs.mul_left (E.b k u)
      have h1 := ae_of_le (restrict_Ioc_le_Icc hs.1 hh_le) hclip_eq
      rw [ae_restrict_iff' measurableSet_Ioc] at h1
      have hae : ∀ᵐ ξ ∂volume, ξ ∈ uIoc s (E.h k u) → ‖kernelIter E t₁ n ξ s‖ ≤ M * q ^ n :=
        h1.mono fun ξ hξ hm => by
          rw [uIoc_of_le hk] at hm; rw [Real.norm_eq_abs, ← hξ hm n s hs_Icc]; exact hclip_le n ξ s
      simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hk)] using
        intervalIntegral.norm_integral_le_of_norm_le_const_ae hae
    · simp [summable_zero]
  rw [hs1.tsum_sub (summable_sum fun k _ => hs2_k k), Summable.tsum_finsetSum (fun k _ => hs2_k k)]
  have hsh : (∑' n, if s ≤ E.g u then E.a u * kernelClip E t₀ t₁ n (E.g u) s else 0) =
      if s ≤ E.g u then E.a u * derivKernel E t₀ t₁ (E.g u) s else 0 := by
    split_ifs <;> simp [derivKernel, tsum_mul_left]
  have hdel : (∑ k : Fin m, if s ≤ E.h k u then E.b k u else 0) +
      (∑ k : Fin m, ∑' n, E.b k u *
        (if s ≤ E.h k u then ∫ ξ in s..E.h k u, kernelIter E t₁ n ξ s else 0)) =
      ∑ k : Fin m, E.b k u * localFund E t₀ t₁ (E.h k u) s := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [localFund]; split_ifs with hk
    · rw [tsum_mul_left, ← hint_tsum s hs_Icc (E.h k u)
        ⟨hk, by linarith [(hE.h_bounds k u hum.1).1, hum.2]⟩]; ring
    · simp
  rw [hsh]; linarith

private lemma measurable_localFund {m : ℕ} {E : NeutralEq m} {t₀ t₁ : ℝ} (hE : E.Admissible t₀)
    (ha_m : Measurable E.a) (hb_m : ∀ k, Measurable (E.b k))
    (hg_m : Measurable E.g) (hh_m : ∀ k, Measurable (E.h k)) :
    Measurable (fun p : ℝ × ℝ => localFund E t₀ t₁ p.1 p.2) := by
  obtain ⟨hKm, _, _⟩ := derivKernel_core (t₁ := t₁) hE ha_m hb_m hg_m hh_m
  have hG : Measurable (fun q : (ℝ × ℝ) × ℝ =>
      if q.1.2 < q.2 ∧ q.2 ≤ q.1.1 then derivKernel E t₀ t₁ q.2 q.1.2 else 0) :=
    Measurable.ite
      ((measurableSet_lt (measurable_snd.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst)))
      (hKm.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))) measurable_const
  rw [show (fun p : ℝ × ℝ => localFund E t₀ t₁ p.1 p.2) = fun p =>
      if p.2 ≤ p.1 then 1 + ∫ τ, (if p.2 < τ ∧ τ ≤ p.1 then derivKernel E t₀ t₁ τ p.2 else 0)
      else 0 from funext fun ⟨t, s⟩ => by
        simp only [localFund]; split_ifs with hst
        · rw [intervalIntegral.integral_of_le hst, ← integral_indicator measurableSet_Ioc]
          simp [Set.indicator, mem_Ioc]
        · rfl]
  exact Measurable.ite (measurableSet_le measurable_snd measurable_fst)
    (measurable_const.add hG.stronglyMeasurable.integral_prod_right'.measurable) measurable_const

private lemma abs_localFund_le {m : ℕ} {E : NeutralEq m} {t₀ t₁ C : ℝ} (ht₁ : t₀ ≤ t₁)
    (hC0 : 0 ≤ C) (hCK : ∀ t s : ℝ, |derivKernel E t₀ t₁ t s| ≤ C)
    {t s : ℝ} (ht : t ≤ t₁) (hs : t₀ ≤ s) :
    |localFund E t₀ t₁ t s| ≤ 1 + C * (t₁ - t₀) := by
  simp only [localFund]; split_ifs with hst
  · have hni := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t)
      (f := fun τ => derivKernel E t₀ t₁ τ s) (C := C)
      fun τ _ => by simpa [Real.norm_eq_abs] using hCK τ s
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] at hni
    have := abs_add_le (1 : ℝ) (∫ τ in s..t, derivKernel E t₀ t₁ τ s); rw [abs_one] at this
    nlinarith
  · rw [abs_zero]; nlinarith

private lemma localFund_isLocalSol {m : ℕ} {E : NeutralEq m} {t₀ t₁ s : ℝ}
    (hE : E.Admissible t₀)
    (ha_m : Measurable E.a) (hb_m : ∀ k, Measurable (E.b k))
    (hg_m : Measurable E.g) (hh_m : ∀ k, Measurable (E.h k))
    (hs : s ∈ Icc t₀ t₁) :
    ODE.IsLocallyACOnIci (fun t => localFund E t₀ t₁ t s) s ∧
    EssBoundedOn (deriv (fun t => localFund E t₀ t₁ t s)) (Icc s t₁) ∧
    (∀ t ≤ s, localFund E t₀ t₁ t s = fundInit s t) ∧
    (∀ᵐ t ∂volume.restrict (Icc s t₁),
      deriv (fun τ => localFund E t₀ t₁ τ s) t -
        E.a t * (if E.g t < s then (0 : ℝ → ℝ) (E.g t) else
          deriv (fun τ => localFund E t₀ t₁ τ s) (E.g t)) +
        ∑ k : Fin m, E.b k t * localFund E t₀ t₁ (E.h k t) s = (0 : ℝ → ℝ) t) := by
  obtain ⟨hKm, ⟨C, _, hCK⟩, hKeq⟩ := derivKernel_core (t₁ := t₁) hE ha_m hb_m hg_m hh_m
  have hKs_int : ∀ t' ≥ s, IntervalIntegrable (fun τ => derivKernel E t₀ t₁ τ s) volume s t' :=
    fun t' ht' => intervalIntegrable_of_essBoundedOn ht'
      (hKm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (essBoundedOn_of_ae_le (Filter.Eventually.of_forall fun τ => hCK τ s))
  have hy_ac := isLocallyACOnIci_of_local_integral (c := 1) (x := fun t => localFund E t₀ t₁ t s)
    fun t' ht' => ⟨_, fun t ht => by
      dsimp only [localFund]; exact ite_eq_left_iff.mpr fun h => absurd ht.1 h, hKs_int t' ht'⟩
  have hy_deriv : deriv (fun τ => localFund E t₀ t₁ τ s) =ᵐ[volume.restrict (Ici s)]
      (fun τ => derivKernel E t₀ t₁ τ s) := ae_Ici_of_ae_Icc_nat fun N =>
    ae_deriv_of_local_integral (by linarith [Nat.cast_nonneg (α := ℝ) N])
      (hKs_int _ (by linarith [Nat.cast_nonneg (α := ℝ) N]))
      fun t ht => by dsimp only [localFund]; exact ite_eq_left_iff.mpr fun h => absurd ht.1 h
  have hy_deriv_Icc := ae_of_le (restrict_Icc_le_Ici (b := t₁)) hy_deriv
  have hy_bdd : EssBoundedOn (deriv (fun τ => localFund E t₀ t₁ τ s)) (Icc s t₁) :=
    essBoundedOn_of_ae_le (C := C) (hy_deriv_Icc.mono fun t ht => by rw [ht]; exact hCK t s)
  have hy_init : ∀ t ≤ s, localFund E t₀ t₁ t s = fundInit s t := fun t ht => by
    by_cases heq : t = s
    · subst heq; simp [localFund]
    · simp [localFund, fundInit_of_ne heq, not_le.mpr (lt_of_le_of_ne ht heq)]
  have hgd_y := ae_comp_of_qmp ((hE.mono hs.1).qmp_g.mono_left
    (Measure.absolutelyContinuous_of_le (restrict_Icc_le_Ici (b := t₁)))) measurableSet_Ici hy_deriv
  refine ⟨hy_ac, hy_bdd, hy_init, ?_⟩
  filter_upwards [ae_of_le (Measure.restrict_mono (Icc_subset_Icc hs.1 le_rfl) le_rfl) hKeq,
    hy_deriv_Icc, hgd_y, ae_restrict_mem measurableSet_Icc] with t hKe hdt hgdt htm
  have hKu := hKe s ⟨hs.1, htm.1⟩
  simp only [Pi.zero_apply]; rw [hdt]
  have hsh : E.a t * (if E.g t < s then (0 : ℝ) else
      deriv (fun τ => localFund E t₀ t₁ τ s) (E.g t)) =
      if s ≤ E.g t then E.a t * derivKernel E t₀ t₁ (E.g t) s else 0 := by
    by_cases hlt : E.g t < s
    · simp [hlt, not_le.mpr hlt]
    · have hge := not_lt.mp hlt; simp only [hlt, ↓reduceIte, hge, hgdt hge]
  rw [hsh]; linarith

/-- Canonical fundamental function `X(t, s)` of equation (1.1) on `[t₀, ∞)`. -/
noncomputable def fundamentalFunc {m : ℕ} (E : NeutralEq m) (t₀ : ℝ) (t s : ℝ) : ℝ :=
  if t₀ ≤ s then
    if s ≤ t then localFund (borelNeutralEq E t₀) t₀ (t₀ + (Nat.ceil (t - t₀) + 1 : ℕ)) t s
    else 0
  else 0

/-- The canonical `fundamentalFunc E t₀` satisfies `IsFundamentalFunction E t₀`. -/
theorem isFundamentalFunction_fundamentalFunc {m : ℕ} {E : NeutralEq m} {t₀ : ℝ}
    (hE : E.Admissible t₀) :
    IsFundamentalFunction E t₀ (fundamentalFunc E t₀) := by
  let E' := borelNeutralEq E t₀
  have hE' : E'.Admissible t₀ := borelNeutralEq_admissible hE
  have ha_m := measurable_borelNeutralEq_a E t₀
  have hb_m := measurable_borelNeutralEq_b E t₀
  have hg_m := measurable_borelNeutralEq_g E t₀
  have hh_m := measurable_borelNeutralEq_h E t₀
  rw [isFundamentalFunction_iff]; intro s hs
  have hagree : ∀ M N : ℕ, M ≤ N → s ≤ t₀ + M →
      ∀ t ≤ t₀ + M, localFund E' t₀ (t₀ + M) t s = localFund E' t₀ (t₀ + N) t s := by
    intro M N hMN hsM t ht
    have h1 := localFund_isLocalSol (t₁ := t₀ + M) hE' ha_m hb_m hg_m hh_m ⟨hs, hsM⟩
    have h2 := localFund_isLocalSol (t₁ := t₀ + N) hE' ha_m hb_m hg_m hh_m
      ⟨hs, hsM.trans (by gcongr)⟩
    by_cases hts : t ≤ s
    · rw [h1.2.2.1 t hts, h2.2.2.1 t hts]
    · have hsub : Icc s (t₀ + M) ⊆ Icc s (t₀ + N) := Icc_subset_Icc le_rfl (by gcongr)
      exact eqOn_Icc_of_local_solutions (hE'.mono hs) h1.1 h2.1 h1.2.1
        (essBoundedOn_mono_set hsub h2.2.1) h1.2.2.1 h2.2.2.1 h1.2.2.2
        (ae_of_le (Measure.restrict_mono hsub le_rfl) h2.2.2.2) t ⟨le_of_not_ge hts, ht⟩
  have hx_eq : ∀ M : ℕ, s ≤ t₀ + M → ∀ t ≤ t₀ + M,
      fundamentalFunc E t₀ t s = localFund E' t₀ (t₀ + M) t s := by
    intro M hsM t ht; simp only [fundamentalFunc, hs, ↓reduceIte]
    by_cases hst : s ≤ t
    · simp only [hst, ↓reduceIte]
      set K := Nat.ceil (t - t₀) + 1; set P := max M K
      have htK : t ≤ t₀ + K := by have := Nat.le_ceil (t - t₀); push_cast [K]; linarith
      exact (hagree K P (le_max_right M K) (hst.trans htK) t htK).trans
        (hagree M P (le_max_left M K) hsM t ht).symm
    · simp only [hst, ↓reduceIte, localFund]
  have hx_deriv_eq : ∀ M : ℕ, s ≤ t₀ + M → ∀ t < t₀ + M,
      deriv (fun τ => fundamentalFunc E t₀ τ s) t =
        deriv (fun τ => localFund E' t₀ (t₀ + M) τ s) t := fun M hsM t ht =>
    Filter.EventuallyEq.deriv_eq <|
      Filter.eventually_of_mem (Iio_mem_nhds ht) fun τ hτ => hx_eq M hsM τ hτ.le
  refine (isSolution_borelNeutralEq_iff hE hs Filter.EventuallyEq.rfl).mpr ?_
  rw [isSolution_iff]; refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ODE.isLocallyACOnIci_iff]; intro a b ha hab
    set M := Nat.ceil (b - t₀); have hbM : b ≤ t₀ + M := by linarith [Nat.le_ceil (b - t₀)]
    refine ((localFund_isLocalSol (t₁ := t₀ + M) hE' ha_m hb_m hg_m hh_m
      ⟨hs, (ha.trans hab).trans hbM⟩).1.absolutelyContinuousOnInterval ha
      (ha.trans hab)).congr fun t ht => ?_
    rw [uIcc_of_le hab] at ht; exact (hx_eq M ((ha.trans hab).trans hbM) t (ht.2.trans hbM)).symm
  · intro t₁ ht₁
    set M := Nat.ceil (t₁ - t₀) + 1
    have ht₁M : t₁ < t₀ + M := by have := Nat.le_ceil (t₁ - t₀); push_cast [M]; linarith
    refine essBoundedOn_of_abs_le_ae (essBoundedOn_mono_set (Icc_subset_Icc le_rfl ht₁M.le)
      (localFund_isLocalSol (t₁ := t₀ + M) hE' ha_m hb_m hg_m hh_m
        ⟨hs, ht₁.trans ht₁M.le⟩).2.1) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [hx_deriv_eq M (ht₁.trans ht₁M.le) t (lt_of_le_of_lt ht.2 ht₁M)]
  · intro t ht
    set M := Nat.ceil (s - t₀); have hsM : s ≤ t₀ + M := by linarith [Nat.le_ceil (s - t₀)]
    rw [hx_eq M hsM t (ht.trans hsM)]
    exact (localFund_isLocalSol (t₁ := t₀ + M) hE' ha_m hb_m hg_m hh_m ⟨hs, hsM⟩).2.2.1 t ht
  · refine ae_Ici_of_ae_Icc_nat fun N => ?_
    set M := Nat.ceil (s + N - t₀) + 1
    have hlt : s + (N : ℝ) < t₀ + M := by have := Nat.le_ceil (s + N - t₀); push_cast [M]; linarith
    have hsM : s ≤ t₀ + M := by linarith [Nat.cast_nonneg (α := ℝ) N]
    filter_upwards [ae_of_le (Measure.restrict_mono (Icc_subset_Icc le_rfl hlt.le) le_rfl)
      (localFund_isLocalSol (t₁ := t₀ + M) hE' ha_m hb_m hg_m hh_m ⟨hs, hsM⟩).2.2.2,
      ae_restrict_mem measurableSet_Icc] with t ht htm
    simp only [Pi.zero_apply] at ht ⊢
    rw [hx_deriv_eq M hsM t (lt_of_le_of_lt htm.2 hlt)]
    have hsh : (if E'.g t < s then (0 : ℝ) else
          deriv (fun τ => fundamentalFunc E t₀ τ s) (E'.g t)) =
        if E'.g t < s then (0 : ℝ) else
          deriv (fun τ => localFund E' t₀ (t₀ + M) τ s) (E'.g t) := by
      split_ifs with hglt
      · rfl
      · exact hx_deriv_eq M hsM (E'.g t)
          (by linarith [(hE'.g_bounds t (hs.trans htm.1)).1, htm.2, hlt])
    have hsum : ∑ k : Fin m, E'.b k t * fundamentalFunc E t₀ (E'.h k t) s =
        ∑ k : Fin m, E'.b k t * localFund E' t₀ (t₀ + M) (E'.h k t) s :=
      Finset.sum_congr rfl fun k _ => by
        rw [hx_eq M hsM (E'.h k t)
          (by linarith [(hE'.h_bounds k t (hs.trans htm.1)).1, htm.2, hlt])]
    rw [hsh, hsum]; exact ht

/-- Uniqueness of the fundamental function `X(t, s)` for `s ≥ t₀`. -/
theorem fundamentalFunc_unique {m : ℕ} {E : NeutralEq m} {t₀ : ℝ} {X₁ X₂ : ℝ → ℝ → ℝ}
    (hE : E.Admissible t₀) (hX₁ : IsFundamentalFunction E t₀ X₁)
    (hX₂ : IsFundamentalFunction E t₀ X₂) :
    ∀ s ≥ t₀, ∀ t : ℝ, X₁ t s = X₂ t s := by
  rw [isFundamentalFunction_iff] at hX₁ hX₂
  exact fun s hs t => isSolution_unique (hE.mono hs) (hX₁ s hs) (hX₂ s hs) t

private lemma fundamentalFunction_eq_localFund_borel {m : ℕ} {E : NeutralEq m} {t₀ t₁ : ℝ}
    {X : ℝ → ℝ → ℝ} (hE : E.Admissible t₀)
    (ha_m : Measurable E.a) (hb_m : ∀ k, Measurable (E.b k))
    (hg_m : Measurable E.g) (hh_m : ∀ k, Measurable (E.h k))
    (hX : IsFundamentalFunction E t₀ X) :
    ∀ s ∈ Icc t₀ t₁, ∀ t ≤ t₁, X t s = localFund E t₀ t₁ t s := by
  rw [isFundamentalFunction_iff] at hX; intro s hs t ht
  have h1 := (isSolution_iff _ _ _ _ _ _).mp (hX s hs.1)
  have h2 := localFund_isLocalSol (t₁ := t₁) hE ha_m hb_m hg_m hh_m hs
  by_cases hts : t ≤ s
  · rw [h1.2.2.1 t hts, h2.2.2.1 t hts]
  · exact eqOn_Icc_of_local_solutions (hE.mono hs.1) h1.1 h2.1 (h1.2.1 t₁ hs.2) h2.2.1
      h1.2.2.1 h2.2.2.1 (ae_of_le restrict_Icc_le_Ici h1.2.2.2) h2.2.2.2 t
      ⟨le_of_not_ge hts, ht⟩

private lemma fundamentalFunction_eq_localFund {m : ℕ} {E : NeutralEq m} {t₀ t₁ : ℝ}
    {X : ℝ → ℝ → ℝ} (hE : E.Admissible t₀) (hX : IsFundamentalFunction E t₀ X) :
    ∀ s ∈ Icc t₀ t₁, ∀ t ≤ t₁, X t s = localFund (borelNeutralEq E t₀) t₀ t₁ t s :=
  fundamentalFunction_eq_localFund_borel (borelNeutralEq_admissible hE)
    (measurable_borelNeutralEq_a E t₀) (measurable_borelNeutralEq_b E t₀)
    (measurable_borelNeutralEq_g E t₀) (measurable_borelNeutralEq_h E t₀)
    ((isFundamentalFunction_borelNeutralEq_iff hE).mp hX)

/-- Existence of a jointly measurable, globally bounded `t`-derivative kernel `K(t, s)`
for any fundamental function `X(t, s)` on `[t₀, t₁] × [t₀, t₁]`. -/
theorem exists_derivKernel_fundamentalFunction {m : ℕ} {E : NeutralEq m} {t₀ t₁ : ℝ}
    {X : ℝ → ℝ → ℝ} (hE : E.Admissible t₀) (hX : IsFundamentalFunction E t₀ X) :
    ∃ K : ℝ → ℝ → ℝ,
      Measurable (fun p : ℝ × ℝ => K p.1 p.2) ∧
      (∃ C ≥ 0, ∀ t s : ℝ, |K t s| ≤ C) ∧
      (∀ s ∈ Icc t₀ t₁, ∀ t ∈ Icc s t₁, X t s = 1 + ∫ τ in s..t, K τ s) ∧
      (∀ s ∈ Icc t₀ t₁,
        deriv (fun t => X t s) =ᵐ[volume.restrict (Icc s t₁)] (fun t => K t s)) := by
  let E' := borelNeutralEq E t₀
  obtain ⟨hKm, hKb, _⟩ := derivKernel_core (t₁ := t₁) (borelNeutralEq_admissible hE)
    (measurable_borelNeutralEq_a E t₀) (measurable_borelNeutralEq_b E t₀)
    (measurable_borelNeutralEq_g E t₀) (measurable_borelNeutralEq_h E t₀)
  refine ⟨derivKernel E' t₀ t₁, hKm, hKb, fun s hs t ht => ?_, fun s hs => ?_⟩
  · rw [fundamentalFunction_eq_localFund hE hX s hs t ht.2]
    dsimp only [localFund]; exact ite_eq_left_iff.mpr fun h => absurd ht.1 h
  · obtain ⟨C, _, hCK⟩ := hKb
    have hy_deriv : deriv (fun τ => localFund E' t₀ t₁ τ s) =ᵐ[volume.restrict (Icc s t₁)]
        (fun τ => derivKernel E' t₀ t₁ τ s) := ae_deriv_of_local_integral hs.2
      (intervalIntegrable_of_essBoundedOn (by linarith [hs.2])
        (hKm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (essBoundedOn_of_ae_le (Filter.Eventually.of_forall fun τ => hCK τ s)))
      fun t ht => by dsimp only [localFund]; exact ite_eq_left_iff.mpr fun h => absurd ht.1 h
    have hae_Ioo : ∀ᵐ t ∂volume.restrict (Icc s t₁), t ∈ Ioo s t₁ := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]; exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hae_Ioo, hy_deriv] with t ht hdt
    have hev : (fun τ => X τ s) =ᶠ[𝓝 t] (fun τ => localFund E' t₀ t₁ τ s) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun τ hτ =>
        fundamentalFunction_eq_localFund hE hX s hs τ hτ.2.le
    rw [hev.deriv_eq, hdt]

/-- Joint measurability of `(t, s) ↦ X(t, s)` on `[t₀, t₁] × [t₀, t₁]`. -/
theorem aestronglyMeasurable_fundamentalFunction_prod {m : ℕ} {E : NeutralEq m} {t₀ t₁ : ℝ}
    {X : ℝ → ℝ → ℝ} (hE : E.Admissible t₀) (hX : IsFundamentalFunction E t₀ X) :
    AEStronglyMeasurable (fun p : ℝ × ℝ => X p.1 p.2)
      ((volume.restrict (Icc t₀ t₁)).prod (volume.restrict (Icc t₀ t₁))) := by
  have hm := measurable_localFund (t₁ := t₁) (borelNeutralEq_admissible hE)
    (measurable_borelNeutralEq_a E t₀) (measurable_borelNeutralEq_b E t₀)
    (measurable_borelNeutralEq_g E t₀) (measurable_borelNeutralEq_h E t₀)
  refine hm.aestronglyMeasurable.congr ?_
  let μ := volume.restrict (Icc t₀ t₁)
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae
      (ae_restrict_mem measurableSet_Icc),
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae
      (ae_restrict_mem measurableSet_Icc)] with ⟨t, s⟩ ht hs
  exact (fundamentalFunction_eq_localFund hE hX s hs t ht.2).symm

/-- Local uniform boundedness of any fundamental function `X(t, s)` on `[t₀, t₁] × [t₀, t₁]`. -/
theorem bdd_fundamentalFunction_on_Icc {m : ℕ} {E : NeutralEq m} {t₀ t₁ : ℝ}
    {X : ℝ → ℝ → ℝ} (hE : E.Admissible t₀) (hX : IsFundamentalFunction E t₀ X) (ht₁ : t₀ ≤ t₁) :
    ∃ C ≥ 0, ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, |X t s| ≤ C := by
  obtain ⟨_, ⟨CK, hCK0, hCK⟩, _⟩ := derivKernel_core (t₁ := t₁) (borelNeutralEq_admissible hE)
    (measurable_borelNeutralEq_a E t₀) (measurable_borelNeutralEq_b E t₀)
    (measurable_borelNeutralEq_g E t₀) (measurable_borelNeutralEq_h E t₀)
  refine ⟨1 + CK * (t₁ - t₀), by nlinarith, fun t ht s hs => ?_⟩
  rw [fundamentalFunction_eq_localFund hE hX s hs t ht.2]
  exact abs_localFund_le ht₁ hCK0 hCK ht.2 hs.1

/-! ### Existence of IVP solutions and repaired Cauchy representation formula -/

private lemma neutralShiftOp_iter_add {a g : ℝ → ℝ} {t₀ : ℝ} (f₁ f₂ : ℝ → ℝ) :
    ∀ n : ℕ, ∀ t : ℝ, (neutralShiftOp a g t₀)^[n] (f₁ + f₂) t =
      (neutralShiftOp a g t₀)^[n] f₁ t + (neutralShiftOp a g t₀)^[n] f₂ t
  | 0, _ => rfl
  | n + 1, t => by
    simp only [Function.iterate_succ_apply']
    rw [show (neutralShiftOp a g t₀)^[n] (f₁ + f₂) =
        (neutralShiftOp a g t₀)^[n] f₁ + (neutralShiftOp a g t₀)^[n] f₂ from
        funext (neutralShiftOp_iter_add f₁ f₂ n),
      neutralShiftOp_add]

private lemma neutralShiftOp_iter_sub {a g : ℝ → ℝ} {t₀ : ℝ} (f₁ f₂ : ℝ → ℝ) :
    ∀ n : ℕ, ∀ t : ℝ, (neutralShiftOp a g t₀)^[n] (f₁ - f₂) t =
      (neutralShiftOp a g t₀)^[n] f₁ t - (neutralShiftOp a g t₀)^[n] f₂ t
  | 0, _ => rfl
  | n + 1, t => by
    simp only [Function.iterate_succ_apply']
    rw [show (neutralShiftOp a g t₀)^[n] (f₁ - f₂) =
        (neutralShiftOp a g t₀)^[n] f₁ - (neutralShiftOp a g t₀)^[n] f₂ from
        funext (neutralShiftOp_iter_sub f₁ f₂ n),
      neutralShiftOp_sub]

private lemma neutralShiftOp_iter_finset_sum {ι : Type*} (s : Finset ι)
    {a g : ℝ → ℝ} {t₀ : ℝ} (f : ι → ℝ → ℝ) :
    ∀ n : ℕ, ∀ t : ℝ, (neutralShiftOp a g t₀)^[n] (fun τ => ∑ i ∈ s, f i τ) t =
      ∑ i ∈ s, (neutralShiftOp a g t₀)^[n] (f i) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro n; induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro t; simp only [Finset.sum_empty, Function.iterate_succ_apply']
      rw [show (neutralShiftOp a g t₀)^[n] (fun _ => (0 : ℝ)) = 0 from funext fun τ => by
        simpa using ih τ, neutralShiftOp_apply]; simp
  | insert i s hi ih =>
    intro n t
    rw [show (fun τ => ∑ j ∈ insert i s, f j τ) = f i + (fun τ => ∑ j ∈ s, f j τ) from
      funext fun τ => Finset.sum_insert hi, neutralShiftOp_iter_add, ih n t, Finset.sum_insert hi]

private lemma cutoff_mul_meas_bdd {t₀ t₁ : ℝ} {c p d : ℝ → ℝ}
    (hcm : Measurable c) (hcb : EssBoundedOn c (Ici t₀))
    (hpm : Measurable p) (hdm : Measurable d) (hdb : ∃ C : ℝ, ∀ τ < t₀, |d τ| ≤ C) :
    Measurable (fun τ => if p τ < t₀ then c τ * d (p τ) else 0) ∧
    EssBoundedOn (fun τ => if p τ < t₀ then c τ * d (p τ) else 0) (Icc t₀ t₁) := by
  refine ⟨Measurable.ite (measurableSet_lt hpm measurable_const)
    (hcm.mul (hdm.comp hpm)) measurable_const, ?_⟩
  obtain ⟨Cd, hCd⟩ := hdb
  refine essBoundedOn_of_ae_le (C := essSupNorm c (Ici t₀) * max Cd 0) ?_
  filter_upwards [ae_of_le restrict_Icc_le_Ici (ae_abs_le_essSupNorm hcb)] with τ hτ
  split_ifs with hlt
  · rw [abs_mul]; exact mul_le_mul hτ ((hCd (p τ) hlt).trans (le_max_left _ _))
      (abs_nonneg _) (essSupNorm_nonneg _ _)
  · rw [abs_zero]; exact mul_nonneg (essSupNorm_nonneg _ _) (le_max_right _ _)

private lemma isSolution_cauchySol_borel {m : ℕ} {E : NeutralEq m} {t₀ : ℝ} {f φ ψ : ℝ → ℝ}
    {X : ℝ → ℝ → ℝ} (hE : E.Admissible t₀)
    (ha_m : Measurable E.a) (hb_m : ∀ k, Measurable (E.b k))
    (hg_m : Measurable E.g) (hh_m : ∀ k, Measurable (E.h k))
    (hf_m : Measurable f)
    (hD : InitialData t₀ f φ ψ) (hX : IsFundamentalFunction E t₀ X) :
    let rPsi : ℝ → ℝ := fun τ => if E.g τ < t₀ then E.a τ * ψ (E.g τ) else 0
    let rPhi : Fin m → ℝ → ℝ := fun k τ => if E.h k τ < t₀ then E.b k τ * φ (E.h k τ) else 0
    let ξ : ℝ → ℝ := neumannSeries E.a E.g t₀ (fun τ => f τ + rPsi τ - ∑ k : Fin m, rPhi k τ)
    IsSolution E t₀ f φ ψ (fun τ =>
      if t₀ ≤ τ then X τ t₀ * φ t₀ + ∫ s in t₀..τ, X τ s * ξ s else φ τ) := by
  intro rPsi rPhi ξ
  set Ftot : ℝ → ℝ := fun τ => f τ + rPsi τ - ∑ k : Fin m, rPhi k τ
  let w : ℝ → ℝ := fun τ => if t₀ ≤ τ then X τ t₀ * φ t₀ + ∫ s in t₀..τ, X τ s * ξ s else φ τ
  have hg_le : ∀ τ ≥ t₀, E.g τ ≤ τ := fun τ hτ => by linarith [(hE.g_bounds τ hτ).1]
  have hrPsi : ∀ t₁, Measurable rPsi ∧ EssBoundedOn rPsi (Icc t₀ t₁) := fun _ =>
    cutoff_mul_meas_bdd ha_m hE.bdd_a hg_m hD.meas_ψ hD.bdd_ψ
  have hrPhi : ∀ t₁ k, Measurable (rPhi k) ∧ EssBoundedOn (rPhi k) (Icc t₀ t₁) := fun _ k =>
    cutoff_mul_meas_bdd (hb_m k) (hE.bdd_b k) (hh_m k) hD.meas_φ
      (let ⟨C, hC⟩ := hD.bdd_φ; ⟨C, fun τ h => hC τ h.le⟩)
  have hFtot_m : Measurable Ftot := (hf_m.add (hrPsi t₀).1).sub
    (Finset.measurable_sum Finset.univ fun k _ => (hrPhi t₀ k).1)
  have hFtot_b : ∀ t₁ ≥ t₀, EssBoundedOn Ftot (Icc t₀ t₁) := fun t₁ ht₁ => by
    have hsum_b := essBoundedOn_finset_sum Finset.univ fun k _ => (hrPhi t₁ k).2
    simpa only [Ftot, sub_eq_add_neg] using essBoundedOn_add
      (essBoundedOn_add (hD.locBdd_f t₁ ht₁) (hrPsi t₁).2)
      (essBoundedOn_of_abs_le_ae hsum_b (Filter.Eventually.of_forall fun _ => by simp [rPhi]))
  have hξ_m : ∀ t₁ ≥ t₀, AEStronglyMeasurable ξ (volume.restrict (Icc t₀ t₁)) := fun t₁ ht₁ =>
    aestronglyMeasurable_neumannSeries ha_m.nullMeasurable hFtot_m.nullMeasurable hE.bdd_a
      hE.norm_a_lt_one hE.qmp_g hg_le (hFtot_b t₁ ht₁)
  have hξ_b : ∀ t₁ ≥ t₀, EssBoundedOn ξ (Icc t₀ t₁) := fun t₁ ht₁ =>
    essBoundedOn_neumannSeries hE.bdd_a hE.norm_a_lt_one hE.qmp_g hg_le (hFtot_b t₁ ht₁)
  have hw_local : ∀ t₁ ≥ t₀, ∃ U : ℝ → ℝ,
      (∀ τ ∈ Icc t₀ t₁, w τ = φ t₀ + ∫ u in t₀..τ, U u) ∧
      AEStronglyMeasurable U (volume.restrict (Icc t₀ t₁)) ∧ EssBoundedOn U (Icc t₀ t₁) ∧
      (∀ᵐ u ∂volume.restrict (Icc t₀ t₁),
        U u - neutralShiftOp E.a E.g t₀ U u - rPsi u +
          ∑ k : Fin m, E.b k u * w (E.h k u) = f u) := by
    intro t₁ ht₁
    obtain ⟨hKm, ⟨CK, hCK0, hCK⟩, hKeq⟩ := derivKernel_core (t₁ := t₁) hE ha_m hb_m hg_m hh_m
    set K := derivKernel E t₀ t₁
    set U : ℝ → ℝ := fun u => K u t₀ * φ t₀ + ξ u + ∫ s in t₀..u, K u s * ξ s
    set Mξ := essSupNorm ξ (Icc t₀ t₁)
    have hMξ : 0 ≤ Mξ := essSupNorm_nonneg _ _
    have hX_eq := fundamentalFunction_eq_localFund_borel (t₁ := t₁) hE ha_m hb_m hg_m hh_m hX
    have hU_m : AEStronglyMeasurable U (volume.restrict (Icc t₀ t₁)) := by
      let μ₁ := volume.restrict (Icc t₀ t₁)
      have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => K p.1 p.2 * ξ p.2) (μ₁.prod μ₁) :=
        hKm.aestronglyMeasurable.mul ((hξ_m t₁ ht₁).comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd (μ := μ₁) (ν := μ₁)))
      have hmG : AEStronglyMeasurable (fun p : ℝ × ℝ =>
          if p.2 ≤ p.1 then K p.1 p.2 * ξ p.2 else 0) (μ₁.prod μ₁) := by
        rw [show (fun p : ℝ × ℝ => if p.2 ≤ p.1 then K p.1 p.2 * ξ p.2 else 0) =
            Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (fun p => K p.1 p.2 * ξ p.2) from
          funext fun ⟨_, _⟩ => by simp [Set.indicator]]
        exact h1.indicator (measurableSet_le measurable_snd measurable_fst)
      have hm3 : AEStronglyMeasurable (fun u => ∫ s in t₀..u, K u s * ξ s) μ₁ := by
        refine hmG.integral_prod_right'.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
        rw [intervalIntegral.integral_of_le hu.1,
          show (fun s => if s ≤ u then K u s * ξ s else 0) =
            Set.indicator (Iic u) (fun s => K u s * ξ s) from
              funext fun _ => by simp [Set.indicator],
          setIntegral_indicator measurableSet_Iic, icc_inter_iic hu.2]
        exact setIntegral_congr_set Ioc_ae_eq_Icc.symm
      exact (((hKm.comp (measurable_id.prodMk measurable_const)).mul
        measurable_const).aestronglyMeasurable.add (hξ_m t₁ ht₁)).add hm3
    have hU_b : EssBoundedOn U (Icc t₀ t₁) := by
      refine essBoundedOn_of_ae_le (C := CK * |φ t₀| + Mξ + CK * Mξ * (t₁ - t₀)) ?_
      filter_upwards [ae_abs_le_essSupNorm (hξ_b t₁ ht₁), ae_restrict_mem measurableSet_Icc] with
          u hu hum
      have h1 := ae_of_le (restrict_Ioc_le_Icc le_rfl hum.2) (ae_abs_le_essSupNorm (hξ_b t₁ ht₁))
      rw [ae_restrict_iff' measurableSet_Ioc] at h1
      have hni : ‖∫ s in t₀..u, K u s * ξ s‖ ≤ (CK * Mξ) * |u - t₀| :=
        intervalIntegral.norm_integral_le_of_norm_le_const_ae
          (h1.mono fun s hs hm => by
            rw [uIoc_of_le hum.1] at hm; rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hCK u s) (hs hm) (abs_nonneg _) hCK0)
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hum.1)] at hni
      have h1b : |K u t₀ * φ t₀| ≤ CK * |φ t₀| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hCK u t₀) (abs_nonneg _)
      have h2b : |∫ s in t₀..u, K u s * ξ s| ≤ CK * Mξ * (t₁ - t₀) :=
        hni.trans (mul_le_mul_of_nonneg_left (by linarith [hum.2]) (mul_nonneg hCK0 hMξ))
      change |ξ u| ≤ Mξ at hu
      have := abs_add_le (K u t₀ * φ t₀ + ξ u) (∫ s in t₀..u, K u s * ξ s)
      have := abs_add_le (K u t₀ * φ t₀) (ξ u)
      linarith
    have hw_rep : ∀ τ ∈ Icc t₀ t₁, w τ = φ t₀ + ∫ u in t₀..τ, U u := by
      intro τ hτ
      have hsub_τ := restrict_Ioc_le_Icc (a := t₀) (b := t₁) le_rfl hτ.2
      have hξ_int_τ : IntervalIntegrable ξ volume t₀ τ :=
        (intervalIntegrable_of_essBoundedOn ht₁ (hξ_m t₁ ht₁) (hξ_b t₁ ht₁)).mono_set
          (by rw [uIcc_of_le hτ.1, uIcc_of_le ht₁]; exact Icc_subset_Icc le_rfl hτ.2)
      let μτ := volume.restrict (Ioc t₀ τ)
      have : IsFiniteMeasure μτ := ⟨by simp [μτ]⟩
      let G : ℝ → ℝ → ℝ := fun s u => if s ≤ u then K u s * ξ s else 0
      have hG_int : Integrable (Function.uncurry G) (μτ.prod μτ) := by
        have hp : AEStronglyMeasurable (fun p : ℝ × ℝ => K p.2 p.1 * ξ p.1) (μτ.prod μτ) :=
          (hKm.comp measurable_swap).aestronglyMeasurable.mul
            (((hξ_m t₁ ht₁).mono_measure hsub_τ).comp_quasiMeasurePreserving
              (Measure.quasiMeasurePreserving_fst (μ := μτ) (ν := μτ)))
        have hG_m : AEStronglyMeasurable (Function.uncurry G) (μτ.prod μτ) := by
          rw [show Function.uncurry G = Set.indicator {p : ℝ × ℝ | p.1 ≤ p.2}
              (fun p => K p.2 p.1 * ξ p.1) from funext fun ⟨_, _⟩ => by
                simp [Function.uncurry, G, Set.indicator]]
          exact hp.indicator (measurableSet_le measurable_fst measurable_snd)
        refine Integrable.mono' (integrable_const (CK * Mξ)) hG_m ?_
        filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μτ) (ν := μτ)).ae
          (ae_of_le hsub_τ (ae_abs_le_essSupNorm (hξ_b t₁ ht₁)))] with ⟨s, u⟩ hξs
        simp only [Function.uncurry, G, Real.norm_eq_abs]; split_ifs
        · rw [abs_mul]; exact mul_le_mul (hCK u s) hξs (abs_nonneg _) hCK0
        · rw [abs_zero]; exact mul_nonneg hCK0 hMξ
      have hG_l : ∀ s ∈ Ioc t₀ τ, ∫ u in Ioc t₀ τ, G s u = (∫ u in s..τ, K u s) * ξ s :=
        fun s hs => by
          rw [show (fun u => G s u) = Set.indicator (Ici s) (fun u => K u s * ξ s) from
            funext fun _ => by simp [G, Set.indicator], setIntegral_indicator measurableSet_Ici,
            ioc_inter_ici hs.1, setIntegral_congr_set Ioc_ae_eq_Icc.symm,
            ← intervalIntegral.integral_of_le hs.2, intervalIntegral.integral_mul_const]
      have hG_r : ∀ u ∈ Ioc t₀ τ, ∫ s in Ioc t₀ τ, G s u = ∫ s in t₀..u, K u s * ξ s :=
        fun u hu => by
          rw [show (fun s => G s u) = Set.indicator (Iic u) (fun s => K u s * ξ s) from
            funext fun _ => by simp [G, Set.indicator], setIntegral_indicator measurableSet_Iic,
            ioc_inter_iic hu.2, ← intervalIntegral.integral_of_le hu.1.le]
      have hswap : ∫ s in t₀..τ, (∫ u in s..τ, K u s) * ξ s =
          ∫ u in t₀..τ, ∫ s in t₀..u, K u s * ξ s := by
        rw [intervalIntegral.integral_of_le hτ.1, intervalIntegral.integral_of_le hτ.1,
          ← setIntegral_congr_fun measurableSet_Ioc hG_l,
          ← setIntegral_congr_fun measurableSet_Ioc hG_r]
        exact integral_integral_swap hG_int
      have hint2 : IntervalIntegrable (fun s => (∫ u in s..τ, K u s) * ξ s) volume t₀ τ :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.1).mpr
          (hG_int.integral_prod_left.congr (ae_restrict_of_forall_mem measurableSet_Ioc hG_l))
      have hi3 : IntervalIntegrable (fun u => ∫ s in t₀..u, K u s * ξ s) volume t₀ τ :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.1).mpr
          (hG_int.integral_prod_right.congr (ae_restrict_of_forall_mem measurableSet_Ioc hG_r))
      have hi1 : IntervalIntegrable (fun u => K u t₀ * φ t₀) volume t₀ τ :=
        intervalIntegrable_of_essBoundedOn hτ.1
          ((hKm.comp (measurable_id.prodMk measurable_const)).mul
            measurable_const).aestronglyMeasurable
          (essBoundedOn_of_ae_le (C := CK * |φ t₀|) (Filter.Eventually.of_forall fun u => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hCK u t₀) (abs_nonneg _)))
      have hX_split : ∫ s in t₀..τ, X τ s * ξ s =
          (∫ s in t₀..τ, ξ s) + ∫ s in t₀..τ, (∫ u in s..τ, K u s) * ξ s := by
        rw [← intervalIntegral.integral_add hξ_int_τ hint2]
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le hτ.1] at hs; rw [hX_eq s ⟨hs.1, hs.2.trans hτ.2⟩ τ hτ.2]
        simp only [localFund, hs.2, ↓reduceIte]; ring
      have hXt₀ : X τ t₀ * φ t₀ = φ t₀ + ∫ u in t₀..τ, K u t₀ * φ t₀ := by
        rw [hX_eq t₀ ⟨le_rfl, ht₁⟩ τ hτ.2]
        simp only [localFund, hτ.1, ↓reduceIte, intervalIntegral.integral_mul_const]; ring
      simp only [w, hτ.1, ↓reduceIte]
      rw [hX_split, hswap, intervalIntegral.integral_add (hi1.add hξ_int_τ) hi3,
        intervalIntegral.integral_add hi1 hξ_int_τ, hXt₀]; ring
    refine ⟨U, hw_rep, hU_m, hU_b, ?_⟩
    filter_upwards [hKeq, ae_neumannSeries_sub_shift hE.bdd_a hE.norm_a_lt_one hE.qmp_g hg_le
      (hFtot_b t₁ ht₁), ae_restrict_mem measurableSet_Icc] with u hKu hξu hum
    have hle_u : volume.restrict (Icc t₀ u) ≤ volume.restrict (Icc t₀ t₁) :=
      Measure.restrict_mono (Icc_subset_Icc le_rfl hum.2) le_rfl
    have hξ_mu := (hξ_m t₁ ht₁).mono_measure hle_u
    have hξ_bu := essBoundedOn_mono_set (Icc_subset_Icc le_rfl hum.2) (hξ_b t₁ ht₁)
    have hshift_U : neutralShiftOp E.a E.g t₀ U u =
        (if t₀ ≤ E.g u then E.a u * K (E.g u) t₀ else 0) * φ t₀ +
          neutralShiftOp E.a E.g t₀ ξ u +
          ∫ s in t₀..u, (if s ≤ E.g u then E.a u * K (E.g u) s else 0) * ξ s := by
      rw [neutralShiftOp_apply, neutralShiftOp_apply]
      by_cases hge : t₀ ≤ E.g u
      · have hg_u : E.g u ≤ u := by linarith [(hE.g_bounds u hum.1).1]
        have hext : E.a u * ∫ s in t₀..E.g u, K (E.g u) s * ξ s =
            ∫ s in t₀..u, (if s ≤ E.g u then E.a u * K (E.g u) s else 0) * ξ s := by
          rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hge,
            intervalIntegral.integral_of_le hum.1,
            show (fun s => (if s ≤ E.g u then E.a u * K (E.g u) s else 0) * ξ s) =
              Set.indicator (Iic (E.g u)) (fun s => E.a u * (K (E.g u) s * ξ s)) from
                funext fun s => by simp only [Set.indicator, mem_Iic]; split_ifs <;> ring,
            setIntegral_indicator measurableSet_Iic, ioc_inter_iic hg_u]
        simp only [hge, ↓reduceIte, U]; rw [← hext]; ring
      · have hint0 : ∫ s in t₀..u, (if s ≤ E.g u then E.a u * K (E.g u) s else 0) * ξ s = 0 := by
          rw [intervalIntegral.integral_of_le hum.1]
          exact setIntegral_eq_zero_of_forall_eq_zero fun s hs => by
            simp [show ¬ s ≤ E.g u by linarith [hs.1, not_le.mp hge]]
        simp only [hge, ↓reduceIte, hint0]; ring
    have hdel_w : ∀ k : Fin m, E.b k u * w (E.h k u) =
        rPhi k u + (E.b k u * localFund E t₀ t₁ (E.h k u) t₀) * φ t₀ +
          ∫ s in t₀..u, (E.b k u * localFund E t₀ t₁ (E.h k u) s) * ξ s := fun k => by
      by_cases hk : t₀ ≤ E.h k u
      · have hh_u : E.h k u ≤ u := by linarith [(hE.h_bounds k u hum.1).1]
        have hext : E.b k u * ∫ s in t₀..E.h k u, X (E.h k u) s * ξ s =
            ∫ s in t₀..u, (E.b k u * localFund E t₀ t₁ (E.h k u) s) * ξ s := by
          rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hk,
            intervalIntegral.integral_of_le hum.1,
            show (fun s => (E.b k u * localFund E t₀ t₁ (E.h k u) s) * ξ s) =
              Set.indicator (Iic (E.h k u))
                (fun s => E.b k u * (localFund E t₀ t₁ (E.h k u) s * ξ s)) from
                  funext fun s => by
                    simp only [Set.indicator, mem_Iic, localFund]
                    by_cases hs : s ≤ E.h k u <;> simp [hs]; ring,
            setIntegral_indicator measurableSet_Iic, ioc_inter_iic hh_u]
          exact setIntegral_congr_fun measurableSet_Ioc fun s hs => by
            rw [hX_eq s ⟨hs.1.le, hs.2.trans (hh_u.trans hum.2)⟩ (E.h k u) (hh_u.trans hum.2)]
        simp only [w, hk, ↓reduceIte, rPhi, not_lt.mpr hk, zero_add]
        rw [hX_eq t₀ ⟨le_rfl, ht₁⟩ (E.h k u) (hh_u.trans hum.2), ← hext]; ring
      · have hint0 : ∫ s in t₀..u, (E.b k u * localFund E t₀ t₁ (E.h k u) s) * ξ s = 0 := by
          rw [intervalIntegral.integral_of_le hum.1]
          exact setIntegral_eq_zero_of_forall_eq_zero fun s hs => by
            simp [localFund, show ¬ s ≤ E.h k u by linarith [hs.1]]
        rw [hint0]; simp only [w, hk, ↓reduceIte, rPhi, lt_of_not_ge hk, localFund]; ring
    have hKξ_int : Integrable (fun s => K u s * ξ s) (volume.restrict (Ioc t₀ u)) :=
      integrable_Ioc_mul_essBdd hum.1 hCK0
        (hKm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable hξ_mu hξ_bu
        (Filter.Eventually.of_forall fun s => hCK u s)
    have hint_g : Integrable (fun s => (if s ≤ E.g u then E.a u * K (E.g u) s else 0) * ξ s)
        (volume.restrict (Ioc t₀ u)) :=
      integrable_Ioc_mul_essBdd hum.1 (mul_nonneg (abs_nonneg _) hCK0)
        (Measurable.ite (measurableSet_le measurable_id measurable_const)
          (measurable_const.mul (hKm.comp (measurable_const.prodMk measurable_id)))
          measurable_const).aestronglyMeasurable hξ_mu hξ_bu
        (Filter.Eventually.of_forall fun s => by
          split_ifs
          · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hCK (E.g u) s) (abs_nonneg _)
          · rw [abs_zero]; exact mul_nonneg (abs_nonneg _) hCK0)
    have hint_hk : ∀ k : Fin m, Integrable
        (fun s => (E.b k u * localFund E t₀ t₁ (E.h k u) s) * ξ s)
        (volume.restrict (Ioc t₀ u)) := fun k =>
      integrable_Ioc_mul_essBdd (C := |E.b k u| * (1 + CK * (t₁ - t₀))) hum.1
        (mul_nonneg (abs_nonneg _) (by nlinarith))
        (measurable_const.mul ((measurable_localFund (t₁ := t₁) hE ha_m hb_m hg_m hh_m).comp
          (measurable_const.prodMk measurable_id))).aestronglyMeasurable hξ_mu hξ_bu
        ((ae_restrict_mem measurableSet_Icc).mono fun s hsm => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_localFund_le ht₁ hCK0 hCK (t := E.h k u)
            (by linarith [(hE.h_bounds k u hum.1).1, hum.2]) hsm.1) (abs_nonneg _))
    have hcomb : (∫ s in t₀..u, K u s * ξ s) -
        (∫ s in t₀..u, (if s ≤ E.g u then E.a u * K (E.g u) s else 0) * ξ s) +
        ∑ k : Fin m, ∫ s in t₀..u, (E.b k u * localFund E t₀ t₁ (E.h k u) s) * ξ s = 0 := by
      simp_rw [intervalIntegral.integral_of_le hum.1]
      have hsub_int : Integrable (fun s =>
          K u s * ξ s - (if s ≤ E.g u then E.a u * K (E.g u) s else 0) * ξ s)
          (volume.restrict (Ioc t₀ u)) := hKξ_int.sub hint_g
      rw [← integral_finsetSum Finset.univ (fun k _ => hint_hk k),
        ← integral_sub hKξ_int hint_g,
        ← integral_add hsub_int (integrable_finsetSum _ fun k _ => hint_hk k)]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
      have hKs := hKu s ⟨hs.1.le, hs.2⟩
      have hfac : K u s * ξ s - (if s ≤ E.g u then E.a u * K (E.g u) s else 0) * ξ s +
          ∑ k : Fin m, (E.b k u * localFund E t₀ t₁ (E.h k u) s) * ξ s =
          (K u s - (if s ≤ E.g u then E.a u * K (E.g u) s else 0) +
            ∑ k : Fin m, E.b k u * localFund E t₀ t₁ (E.h k u) s) * ξ s := by
        rw [← Finset.sum_mul]; ring
      rw [hfac, show K u s - (if s ≤ E.g u then E.a u * K (E.g u) s else 0) +
        ∑ k : Fin m, E.b k u * localFund E t₀ t₁ (E.h k u) s = 0 by linarith, zero_mul]
    have hdel_sum : ∑ k : Fin m, E.b k u * w (E.h k u) =
        (∑ k : Fin m, rPhi k u) +
          (∑ k : Fin m, E.b k u * localFund E t₀ t₁ (E.h k u) t₀) * φ t₀ +
          ∑ k : Fin m, ∫ s in t₀..u, (E.b k u * localFund E t₀ t₁ (E.h k u) s) * ξ s := by
      simp_rw [hdel_w, Finset.sum_add_distrib, Finset.sum_mul]
    have hKt₀ := hKu t₀ ⟨le_rfl, hum.1⟩
    simp only [Ftot] at hξu; rw [hshift_U, hdel_sum]; simp only [U]
    have hφ0 : K u t₀ * φ t₀ - (if t₀ ≤ E.g u then E.a u * K (E.g u) t₀ else 0) * φ t₀ +
        (∑ k : Fin m, E.b k u * localFund E t₀ t₁ (E.h k u) t₀) * φ t₀ = 0 := by
      calc _ = (K u t₀ - (if t₀ ≤ E.g u then E.a u * K (E.g u) t₀ else 0) +
              ∑ k : Fin m, E.b k u * localFund E t₀ t₁ (E.h k u) t₀) * φ t₀ := by ring
        _ = 0 := by rw [show K u t₀ - (if t₀ ≤ E.g u then E.a u * K (E.g u) t₀ else 0) +
              ∑ k : Fin m, E.b k u * localFund E t₀ t₁ (E.h k u) t₀ = 0 by linarith, zero_mul]
    linarith
  have hw_deriv_local : ∀ t₁ ≥ t₀,
      ∃ U : ℝ → ℝ, deriv w =ᵐ[volume.restrict (Icc t₀ t₁)] U ∧ EssBoundedOn U (Icc t₀ t₁) ∧
        (∀ᵐ u ∂volume.restrict (Icc t₀ t₁),
          U u - neutralShiftOp E.a E.g t₀ U u - rPsi u +
            ∑ k : Fin m, E.b k u * w (E.h k u) = f u) := fun t₁ ht₁ => by
    obtain ⟨U, hwU, hUm, hUb, hUeq⟩ := hw_local (t₁ + 1) (by linarith)
    have hsub : Icc t₀ t₁ ⊆ Icc t₀ (t₁ + 1) := Icc_subset_Icc le_rfl (by linarith)
    exact ⟨U, ae_deriv_of_local_integral ht₁
      (intervalIntegrable_of_essBoundedOn (by linarith) hUm hUb) hwU,
      essBoundedOn_mono_set hsub hUb, ae_of_le (Measure.restrict_mono hsub le_rfl) hUeq⟩
  rw [isSolution_iff]; refine ⟨?_, ?_, ?_, ?_⟩
  · exact isLocallyACOnIci_of_local_integral fun t₁ ht₁ => by
      obtain ⟨U, hwU, hUm, hUb, _⟩ := hw_local t₁ ht₁
      exact ⟨U, hwU, intervalIntegrable_of_essBoundedOn ht₁ hUm hUb⟩
  · intro t₁ ht₁
    obtain ⟨U, hdw, hUb, _⟩ := hw_deriv_local t₁ ht₁
    exact essBoundedOn_of_abs_le_ae hUb (hdw.mono fun _ hu => by rw [hu])
  · intro τ hτ
    by_cases hlt : τ < t₀
    · simp only [not_le.mpr hlt, ↓reduceIte]
    · have heq : τ = t₀ := le_antisymm hτ (not_lt.mp hlt)
      have hXt₀ := (isSolution_iff _ _ _ _ _ _).mp
        ((isFundamentalFunction_iff _ _ _).mp hX t₀ le_rfl)
      rw [heq]; simp [hXt₀.2.2.1 t₀ le_rfl]
  · refine ae_Ici_of_ae_Icc_nat fun N => ?_
    obtain ⟨U, hdw, _, hUeq⟩ := hw_deriv_local (t₀ + N) (by linarith [Nat.cast_nonneg (α := ℝ) N])
    have hqmp := hE.qmp_g.mono_left
      (Measure.absolutelyContinuous_of_le (restrict_Icc_le_Ici (b := t₀ + N)))
    filter_upwards [hdw, ae_comp_of_qmp hqmp measurableSet_Icc hdw, hUeq,
      ae_restrict_mem measurableSet_Icc] with u hdu hgdu hUu hum
    rw [hdu]
    have hsh : E.a u * (if E.g u < t₀ then ψ (E.g u) else deriv w (E.g u)) =
        rPsi u + neutralShiftOp E.a E.g t₀ U u := by
      rw [neutralShiftOp_apply]
      by_cases hlt : E.g u < t₀
      · simp [rPsi, hlt, not_le.mpr hlt]
      · have hge := not_lt.mp hlt
        simp only [rPsi, hlt, ↓reduceIte, hge, zero_add]
        rw [hgdu ⟨hge, by linarith [(hE.g_bounds u hum.1).1, hum.2]⟩]
    rw [hsh]; linarith

private lemma initialData_borelFun {t₀ : ℝ} {f φ ψ : ℝ → ℝ}
    (hD : InitialData t₀ f φ ψ) : InitialData t₀ (borelFun f t₀) φ ψ where
  meas_f := (measurable_borelFun f t₀).nullMeasurable
  locBdd_f t₁ ht₁ := by
    refine essBoundedOn_of_abs_le_ae (hD.locBdd_f t₁ ht₁) ?_
    filter_upwards [ae_of_le (restrict_Icc_le_Ici (b := t₁)) (borelFun_ae_eq hD.meas_f)] with
      t ht
    rw [ht]
  meas_φ := hD.meas_φ
  bdd_φ := hD.bdd_φ
  meas_ψ := hD.meas_ψ
  bdd_ψ := hD.bdd_ψ

/-- Global existence of solutions to the linear neutral IVP (2.1)–(2.2) (Section 2). -/
theorem exists_isSolution {m : ℕ} {E : NeutralEq m} {t₀ : ℝ} {f φ ψ : ℝ → ℝ}
    (hE : E.Admissible t₀) (hD : InitialData t₀ f φ ψ) :
    ∃ x : ℝ → ℝ, IsSolution E t₀ f φ ψ x := by
  let E' := borelNeutralEq E t₀
  have hE' := borelNeutralEq_admissible hE
  have hX' := (isFundamentalFunction_borelNeutralEq_iff hE).mp
    (isFundamentalFunction_fundamentalFunc hE)
  have hsol' := isSolution_cauchySol_borel hE'
    (measurable_borelNeutralEq_a E t₀) (measurable_borelNeutralEq_b E t₀)
    (measurable_borelNeutralEq_g E t₀) (measurable_borelNeutralEq_h E t₀)
    (measurable_borelFun f t₀) (initialData_borelFun hD) hX'
  exact ⟨_, (isSolution_borelNeutralEq_iff hE le_rfl (borelFun_ae_eq hD.meas_f).symm).mpr hsol'⟩

private lemma cauchy_representation_borel {m : ℕ} {E : NeutralEq m} {t₀ : ℝ} {f φ ψ x : ℝ → ℝ}
    {X : ℝ → ℝ → ℝ} (hE : E.Admissible t₀)
    (ha_m : Measurable E.a) (hb_m : ∀ k, Measurable (E.b k))
    (hg_m : Measurable E.g) (hh_m : ∀ k, Measurable (E.h k))
    (hf_m : Measurable f) (hD : InitialData t₀ f φ ψ)
    (hx : IsSolution E t₀ f φ ψ x) (hX : IsFundamentalFunction E t₀ X)
    {t : ℝ} (ht : t₀ ≤ t) :
    x t = X t t₀ * φ t₀
      + (∫ s in t₀..t, X t s * neumannSeries E.a E.g t₀ f s)
      + (∫ s in t₀..t, X t s *
          neumannSeries E.a E.g t₀ (fun τ => if E.g τ < t₀ then E.a τ * ψ (E.g τ) else 0) s)
      - ∑ k : Fin m, ∫ s in t₀..t, X t s *
          neumannSeries E.a E.g t₀
            (fun τ => if E.h k τ < t₀ then E.b k τ * φ (E.h k τ) else 0) s := by
  set rPsi : ℝ → ℝ := fun τ => if E.g τ < t₀ then E.a τ * ψ (E.g τ) else 0
  set rPhi : Fin m → ℝ → ℝ := fun k τ => if E.h k τ < t₀ then E.b k τ * φ (E.h k τ) else 0
  set ξ : ℝ → ℝ := neumannSeries E.a E.g t₀ (fun τ => f τ + rPsi τ - ∑ k : Fin m, rPhi k τ)
  have hxw := isSolution_unique hE hx
    (isSolution_cauchySol_borel hE ha_m hb_m hg_m hh_m hf_m hD hX) t
  simp only [ht, ↓reduceIte] at hxw; rw [hxw]
  have hg_le : ∀ τ ≥ t₀, E.g τ ≤ τ := fun τ hτ => by linarith [(hE.g_bounds τ hτ).1]
  have hrPsi := cutoff_mul_meas_bdd (t₁ := t) ha_m hE.bdd_a hg_m hD.meas_ψ hD.bdd_ψ
  have hrPhi : ∀ k : Fin m, Measurable (rPhi k) ∧ EssBoundedOn (rPhi k) (Icc t₀ t) := fun k =>
    cutoff_mul_meas_bdd (hb_m k) (hE.bdd_b k) (hh_m k) hD.meas_φ
      (let ⟨C, hC⟩ := hD.bdd_φ; ⟨C, fun τ h => hC τ h.le⟩)
  have hsum_f := (ae_summable_and_abs_neumannSeries_le hE.bdd_a hE.norm_a_lt_one hE.qmp_g hg_le
    (hD.locBdd_f t ht)).mono fun _ h => h.1
  have hsum_ψ := (ae_summable_and_abs_neumannSeries_le hE.bdd_a hE.norm_a_lt_one hE.qmp_g hg_le
    hrPsi.2).mono fun _ h => h.1
  have hsum_φ := ae_all_iff.mpr fun k => (ae_summable_and_abs_neumannSeries_le hE.bdd_a
    hE.norm_a_lt_one hE.qmp_g hg_le (hrPhi k).2).mono fun _ h => h.1
  have hξ_lin : ∀ᵐ s ∂volume.restrict (Icc t₀ t),
      ξ s = neumannSeries E.a E.g t₀ f s + neumannSeries E.a E.g t₀ rPsi s -
        ∑ k : Fin m, neumannSeries E.a E.g t₀ (rPhi k) s := by
    filter_upwards [hsum_f, hsum_ψ, hsum_φ] with s hf hψ hφ
    have hF : (fun τ => f τ + rPsi τ - ∑ k : Fin m, rPhi k τ) =
        (f + rPsi) - (fun τ => ∑ k : Fin m, rPhi k τ) := rfl
    simp only [ξ, hF, neumannSeries_def, neutralShiftOp_iter_sub, neutralShiftOp_iter_add,
      neutralShiftOp_iter_finset_sum]
    rw [(hf.of_abs.add hψ.of_abs).tsum_sub (summable_sum fun k _ => (hφ k).of_abs),
      hf.of_abs.tsum_add hψ.of_abs, Summable.tsum_finsetSum (fun k _ => (hφ k).of_abs)]
  obtain ⟨CX, hCX0, hCX⟩ := bdd_fundamentalFunction_on_Icc hE hX ht
  have hX_meas : AEStronglyMeasurable (fun s => X t s) (volume.restrict (Icc t₀ t)) :=
    ((measurable_localFund (t₁ := t) hE ha_m hb_m hg_m hh_m).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs =>
        (fundamentalFunction_eq_localFund_borel hE ha_m hb_m hg_m hh_m hX s hs t le_rfl).symm)
  have hint_prod : ∀ g : ℝ → ℝ, Measurable g → EssBoundedOn g (Icc t₀ t) →
      Integrable (fun s => X t s * neumannSeries E.a E.g t₀ g s) (volume.restrict (Ioc t₀ t)) :=
    fun g hgm hgb => integrable_Ioc_mul_essBdd ht hCX0 hX_meas
      (aestronglyMeasurable_neumannSeries ha_m.nullMeasurable hgm.nullMeasurable
        hE.bdd_a hE.norm_a_lt_one hE.qmp_g hg_le hgb)
      (essBoundedOn_neumannSeries hE.bdd_a hE.norm_a_lt_one hE.qmp_g hg_le hgb)
      ((ae_restrict_mem measurableSet_Icc).mono fun s hsm => hCX t ⟨ht, le_rfl⟩ s hsm)
  have hi_f := hint_prod f hf_m (hD.locBdd_f t ht)
  have hi_ψ := hint_prod rPsi hrPsi.1 hrPsi.2
  have hi_φ : ∀ k : Fin m, Integrable (fun s => X t s * neumannSeries E.a E.g t₀ (rPhi k) s)
      (volume.restrict (Ioc t₀ t)) := fun k => hint_prod (rPhi k) (hrPhi k).1 (hrPhi k).2
  simp_rw [intervalIntegral.integral_of_le ht]
  have hcongr : ∫ s in Ioc t₀ t, X t s * ξ s =
      ∫ s in Ioc t₀ t, (X t s * neumannSeries E.a E.g t₀ f s +
        X t s * neumannSeries E.a E.g t₀ rPsi s -
        ∑ k : Fin m, X t s * neumannSeries E.a E.g t₀ (rPhi k) s) :=
    integral_congr_ae ((ae_of_le (restrict_Ioc_le_Icc le_rfl le_rfl) hξ_lin).mono fun s hs => by
      dsimp only; rw [hs, mul_sub, mul_add, Finset.mul_sum])
  have hadd_int : Integrable (fun s =>
      X t s * neumannSeries E.a E.g t₀ f s + X t s * neumannSeries E.a E.g t₀ rPsi s)
      (volume.restrict (Ioc t₀ t)) := hi_f.add hi_ψ
  rw [hcongr, integral_sub hadd_int (integrable_finsetSum _ fun k _ => hi_φ k),
    integral_add hi_f hi_ψ, integral_finsetSum _ fun k _ => hi_φ k]; ring

/-- Repaired Cauchy representation formula (correcting equation `(star1)`, lines 274–284, where
the upper integration limits of the initial-function integrals must be `t`, not `t₀ + σ` and
`t₀ + τ_k`). -/
theorem cauchy_representation {m : ℕ} {E : NeutralEq m} {t₀ : ℝ} {f φ ψ x : ℝ → ℝ}
    {X : ℝ → ℝ → ℝ} (hE : E.Admissible t₀) (hD : InitialData t₀ f φ ψ)
    (hx : IsSolution E t₀ f φ ψ x) (hX : IsFundamentalFunction E t₀ X)
    {t : ℝ} (ht : t₀ ≤ t) :
    x t = X t t₀ * φ t₀
      + (∫ s in t₀..t, X t s * neumannSeries E.a E.g t₀ f s)
      + (∫ s in t₀..t, X t s *
          neumannSeries E.a E.g t₀ (fun τ => if E.g τ < t₀ then E.a τ * ψ (E.g τ) else 0) s)
      - ∑ k : Fin m, ∫ s in t₀..t, X t s *
          neumannSeries E.a E.g t₀
            (fun τ => if E.h k τ < t₀ then E.b k τ * φ (E.h k τ) else 0) s := by
  let E' := borelNeutralEq E t₀
  have hE' := borelNeutralEq_admissible hE
  have hx' := (isSolution_borelNeutralEq_iff hE le_rfl (borelFun_ae_eq hD.meas_f).symm).mp hx
  have hX' := (isFundamentalFunction_borelNeutralEq_iff hE).mp hX
  have hrep := cauchy_representation_borel hE'
    (measurable_borelNeutralEq_a E t₀) (measurable_borelNeutralEq_b E t₀)
    (measurable_borelNeutralEq_g E t₀) (measurable_borelNeutralEq_h E t₀)
    (measurable_borelFun f t₀) (initialData_borelFun hD) hx' hX' ht
  have hac : volume.restrict (Ioc t₀ t) ≤ volume.restrict (Ici t₀) :=
    Measure.restrict_mono (Ioc_subset_Icc_self.trans Icc_subset_Ici_self) le_rfl
  have hf_ae : neumannSeries E.a E.g t₀ f =ᵐ[volume.restrict (Ioc t₀ t)]
      neumannSeries E'.a E'.g t₀ (borelFun f t₀) :=
    ae_of_le hac (ae_neumannSeries_borelNeutralEq hE (borelFun_ae_eq hD.meas_f).symm)
  have hrPsi_eq :
      (fun τ => if E.g τ < t₀ then E.a τ * ψ (E.g τ) else 0) =ᵐ[volume.restrict (Ici t₀)]
      (fun τ => if E'.g τ < t₀ then E'.a τ * ψ (E'.g τ) else 0) := by
    filter_upwards [borelNeutralEq_a_ae hE, borelNeutralEq_g_ae hE] with τ hat hgt
    rw [hat, hgt]
  have hψ_ae : neumannSeries E.a E.g t₀
        (fun τ => if E.g τ < t₀ then E.a τ * ψ (E.g τ) else 0) =ᵐ[volume.restrict (Ioc t₀ t)]
      neumannSeries E'.a E'.g t₀ (fun τ => if E'.g τ < t₀ then E'.a τ * ψ (E'.g τ) else 0) :=
    ae_of_le hac (ae_neumannSeries_borelNeutralEq hE hrPsi_eq)
  have hφ_ae : ∀ k : Fin m,
      neumannSeries E.a E.g t₀ (fun τ => if E.h k τ < t₀ then E.b k τ * φ (E.h k τ) else 0)
        =ᵐ[volume.restrict (Ioc t₀ t)]
      neumannSeries E'.a E'.g t₀
        (fun τ => if E'.h k τ < t₀ then E'.b k τ * φ (E'.h k τ) else 0) := fun k => by
    refine ae_of_le hac (ae_neumannSeries_borelNeutralEq hE ?_)
    filter_upwards [borelNeutralEq_b_ae hE k, borelNeutralEq_h_ae hE k] with τ hbt hht
    rw [hbt, hht]
  have int_eq : ∀ {u v : ℝ → ℝ}, u =ᵐ[volume.restrict (Ioc t₀ t)] v →
      ∫ s in t₀..t, X t s * u s = ∫ s in t₀..t, X t s * v s := fun huv => by
    rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
    exact integral_congr_ae (huv.mono fun s hs => by dsimp only; rw [hs])
  rw [hrep, int_eq hf_ae, int_eq hψ_ae]
  congr 1
  refine Finset.sum_congr rfl fun k _ => (int_eq (hφ_ae k)).symm

/-! ### Disproof of the literal Cauchy representation formula `(star1)` -/

/-- Counterexample refuting the literal Cauchy representation formula `(star1)` (Section 2,
lines 274–284) with upper integration limits `t₀ + σ` and `t₀ + τ_k` under all standing
assumptions of Section 2.

Witness: `t₀ = 0`, `m = 1`, `a(t) = 1/2`, `b₁(t) = 0`, `g(t) = h₁(t) = t - 1`, `σ = τ₁ = 1`,
`f = 0`, `φ = 0`, `ψ = 1`, `X(t, s) = 1_{[s, ∞)}(t)`, evaluated at `t = 2`: `x(2) = 3/4` whereas
the literal `(star1)` formula yields `1/2 ≠ 3/4`. -/
theorem cauchy_formula_literal_false :
    ∃ (E : NeutralEq 1) (t₀ : ℝ) (f φ ψ x : ℝ → ℝ) (X : ℝ → ℝ → ℝ) (t : ℝ),
      0 ≤ t₀ ∧ E.Admissible t₀ ∧ InitialData t₀ f φ ψ ∧ IsSolution E t₀ f φ ψ x ∧
      IsFundamentalFunction E t₀ X ∧ t₀ ≤ t ∧
      x t ≠ X t t₀ * φ t₀
        + (∫ s in t₀..t, X t s * neumannSeries E.a E.g t₀ f s)
        + (∫ s in t₀..t₀ + E.σ, X t s *
            neumannSeries E.a E.g t₀ (fun τ => if E.g τ < t₀ then E.a τ * ψ (E.g τ) else 0) s)
        - ∑ k : Fin 1, ∫ s in t₀..t₀ + E.τ k, X t s *
            neumannSeries E.a E.g t₀
              (fun τ => if E.h k τ < t₀ then E.b k τ * φ (E.h k τ) else 0) s := by
  let E : NeutralEq 1 :=
    { a := fun _ => (1 / 2 : ℝ), b := fun _ _ => (0 : ℝ),
      g := fun t => t - 1, h := fun _ t => t - 1, σ := 1, τ := fun _ => 1 }
  have hqmp : ∀ s : ℝ, QuasiMeasurePreserving E.g (volume.restrict (Ici s)) volume := fun _ =>
    (measurePreserving_sub_right (volume : Measure ℝ) (1 : ℝ)).quasiMeasurePreserving.mono_left
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have hE : E.Admissible 0 :=
    ⟨measurable_const, fun _ => measurable_const,
      (measurable_id.sub measurable_const).nullMeasurable,
      fun _ => (measurable_id.sub measurable_const).nullMeasurable,
      essBoundedOn_of_ae_le (C := 1 / 2) (Filter.Eventually.of_forall fun _ => by norm_num [E]),
      lt_of_le_of_lt (essSupNorm_le_of_ae_le (C := 1 / 2) (by norm_num)
        (Filter.Eventually.of_forall fun _ => by norm_num [E])) (by norm_num),
      fun _ => essBoundedOn_of_ae_le (C := 0) (Filter.Eventually.of_forall fun _ => by simp [E]),
      hqmp 0, by norm_num [E], fun _ => by norm_num [E],
      fun t _ => by simp only [E]; constructor <;> linarith,
      fun _ t _ => by simp only [E]; constructor <;> linarith⟩
  have hD : InitialData 0 0 0 (fun _ => (1 : ℝ)) :=
    ⟨measurable_const, fun _ _ => essBoundedOn_of_ae_le (C := 0)
      (Filter.Eventually.of_forall fun _ => by simp),
      measurable_const, ⟨0, fun _ _ => by simp⟩, measurable_const, ⟨1, fun _ _ => by norm_num⟩⟩
  let X : ℝ → ℝ → ℝ := fun t s => if s ≤ t then (1 : ℝ) else 0
  have hX : IsFundamentalFunction E 0 X := by
    rw [isFundamentalFunction_iff]; intro s _; rw [isSolution_iff]
    have hderiv_X : ∀ᵐ t ∂volume.restrict (Ici s), deriv (fun τ => X τ s) t = 0 := by
      have hIoi : ∀ᵐ t ∂volume.restrict (Ici s), t ∈ Ioi s := by
        rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]; exact ae_restrict_mem measurableSet_Ioi
      filter_upwards [hIoi] with t ht
      have hev : (fun τ => X τ s) =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds ht) fun τ hτ => by simp [X, hτ.le]
      rw [hev.deriv_eq, deriv_const]
    refine ⟨?_, fun t₁ _ => essBoundedOn_of_ae_le (C := 0)
        ((ae_of_le (restrict_Icc_le_Ici (b := t₁)) hderiv_X).mono fun _ ht => by simp [ht]),
      fun t ht => by
        by_cases heq : t = s
        · subst heq; simp [X]
        · simp [X, fundInit_of_ne heq, not_le.mpr (lt_of_le_of_ne ht heq)], ?_⟩
    · rw [ODE.isLocallyACOnIci_iff]; intro a b ha hab
      exact ((ODE.isLocallyACOnIci_const (1 : ℝ) s).absolutelyContinuousOnInterval ha
        (ha.trans hab)).congr fun τ hτ => by rw [uIcc_of_le hab] at hτ; simp [X, ha.trans hτ.1]
    · filter_upwards [hderiv_X, ae_comp_of_qmp (hqmp s) measurableSet_Ici hderiv_X] with t hdt hgdt
      simp only [E, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]; rw [hdt]
      split_ifs with hlt
      · ring
      · rw [hgdt (not_lt.mp hlt)]; ring
  obtain ⟨x, hx⟩ := exists_isSolution hE hD
  refine ⟨E, 0, 0, 0, fun _ => 1, x, X, 2, le_rfl, hE, hD, hx, hX, by norm_num, ?_⟩
  intro hbad
  have hrep := cauchy_representation hE hD hx hX (by norm_num : (0 : ℝ) ≤ 2)
  set rPsi : ℝ → ℝ := fun τ => if E.g τ < 0 then E.a τ * (1 : ℝ) else 0
  have hS0 : ∀ τ : ℝ, rPsi τ = if τ < 1 then (1 / 2 : ℝ) else 0 := fun τ => by
    simp only [rPsi, E, mul_one]
    congr 1; exact propext ⟨fun h => by linarith, fun h => by linarith⟩
  have hiter01 : ∀ s ∈ Ioo (0 : ℝ) 1, neumannSeries E.a E.g 0 rPsi s = (1 / 2 : ℝ) := fun s hs => by
    rw [neumannSeries_def, tsum_eq_single (0 : ℕ)]
    · simp [hS0, hs.2]
    · intro n hn; rcases n with _ | k
      · exact absurd rfl hn
      · rw [Function.iterate_succ_apply', neutralShiftOp_apply]
        simp [E, show ¬ (0 : ℝ) ≤ s - 1 by linarith [hs.2]]
  have hiter12 : ∀ s ∈ Ioo (1 : ℝ) 2, neumannSeries E.a E.g 0 rPsi s = (1 / 4 : ℝ) := fun s hs => by
    rw [neumannSeries_def, tsum_eq_single (1 : ℕ)]
    · simp only [Function.iterate_one, neutralShiftOp_apply, E, show (0 : ℝ) ≤ s - 1 by
        linarith [hs.1], ↓reduceIte, hS0, show s - 1 < 1 by linarith [hs.2]]; norm_num
    · intro n hn; rcases n with _ | _ | k
      · simp [hS0, not_lt.mpr hs.1.le]
      · exact absurd rfl hn
      · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', neutralShiftOp_apply]
        simp [E, show (0 : ℝ) ≤ s - 1 by linarith [hs.1], neutralShiftOp_apply,
          show ¬ (0 : ℝ) ≤ s - 1 - 1 by linarith [hs.2]]
  have hint_const : ∀ a b c : ℝ, a ≤ b → b ≤ 2 →
      (∀ s ∈ Ioo a b, neumannSeries E.a E.g 0 rPsi s = c) →
      IntervalIntegrable (fun s => X 2 s * neumannSeries E.a E.g 0 rPsi s) volume a b ∧
      ∫ s in a..b, X 2 s * neumannSeries E.a E.g 0 rPsi s = c * (b - a) := by
    intro a b c hab hb2 hev
    have hcongr : (fun s => X 2 s * neumannSeries E.a E.g 0 rPsi s) =ᵐ[volume.restrict (Ioc a b)]
        fun _ => c := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact (ae_restrict_mem measurableSet_Ioo).mono fun s hs => by
        dsimp only; rw [hev s hs]; simp [X, hs.2.le.trans hb2]
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (Integrable.congr (integrableOn_const (C := c) (hs := measure_Ioc_lt_top.ne)) hcongr.symm),
      ?_⟩
    rw [intervalIntegral.integral_of_le hab, integral_congr_ae hcongr, setIntegral_const,
      smul_eq_mul, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]; ring
  have hf0 : ∀ s : ℝ, neumannSeries E.a E.g 0 0 s = 0 := fun s => by
    have hi : ∀ n : ℕ, (neutralShiftOp E.a E.g 0)^[n] 0 s = 0 := fun n => by
      induction n generalizing s with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', neutralShiftOp_apply]; split_ifs <;> simp [ih]
    simp [neumannSeries_def, hi]
  have hf0' : ∀ s : ℝ, neumannSeries E.a E.g 0 (fun _ => 0) s = 0 := hf0
  obtain ⟨hi01, hval01⟩ := hint_const 0 1 (1 / 2) (by norm_num) (by norm_num) hiter01
  obtain ⟨hi12, hval12⟩ := hint_const 1 2 (1 / 4) (by norm_num) le_rfl hiter12
  have hrep' : x 2 = ∫ s in (0 : ℝ)..2, X 2 s * neumannSeries E.a E.g 0 rPsi s := by
    simpa [hf0, hf0', Pi.zero_apply] using hrep
  have hbad' : x 2 = ∫ s in (0 : ℝ)..1, X 2 s * neumannSeries E.a E.g 0 rPsi s := by
    rw [show (0 : ℝ) + E.σ = 1 by simp [E]] at hbad
    simpa [hf0, hf0', Pi.zero_apply] using hbad
  have hadj := intervalIntegral.integral_add_adjacent_intervals hi01 hi12
  linarith

end Papers.arxiv_2012_11491
