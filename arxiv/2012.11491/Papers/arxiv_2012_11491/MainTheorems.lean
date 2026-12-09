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
public import Papers.arxiv_2012_11491.AuxiliaryLemma

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Main Solution Estimates and Exponential Stability Tests

This module formalizes Section 3 of Berezansky and Braverman (`arXiv:2012.11491`):

- `theorem4_1_fundamental` and `theorem4_1_hasExpEstimate`: the exponential decay bound
  `|X(t, s)| ≤ M₀ exp(-λ (t - s))` for the fundamental function of `(1.1)` (Theorem 1).
- `neumann_exp_integral_bound`: the sharp exponential integral bound for the Neumann inverse
  `(I - S)⁻¹` acting on compactly supported initial-history cutoffs.
- `theorem4_1_repaired_with_min_delay`, `theorem4_1_repaired`, and
  `theorem4_1_repaired_const_delay`: the repaired solution estimates for `(2.1)`–`(2.2)`
  replacing the unshifted denominator `1 - ‖a‖` in literal `(3.3)` with the sharp Neumann-tail
  factor.
- `isUniformlyExpStable_of_fundamental_exp_bound`: the uniform exponential stability bridge
  from an exponential bound on the fundamental function.
- `theorem4_2`, `corollary4_1`, and `corollary4_2`: the explicit uniform exponential stability
  tests (Theorem 2, Corollary 1, and Corollary 2).

All results are proved under standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2012_11491

open MeasureTheory Set Filter
open scoped Topology ENNReal

/-! ### Private measure, integral, and auxiliary equation helpers -/

private lemma restrict_Icc_le_Ici {a b : ℝ} :
    volume.restrict (Icc a b) ≤ volume.restrict (Ici a) :=
  Measure.restrict_mono Icc_subset_Ici_self le_rfl

private lemma restrict_Ioc_le_Icc {a b c d : ℝ} (h1 : a ≤ c) (h2 : d ≤ b) :
    volume.restrict (Ioc c d) ≤ volume.restrict (Icc a b) :=
  Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc h1 h2)) le_rfl

private lemma essSupNorm_const_Ici (c t₀ : ℝ) :
    essSupNorm (fun _ : ℝ => c) (Ici t₀) = |c| :=
  essSupNorm_const c (by rw [Real.volume_Ici]; exact ENNReal.top_ne_zero)

private lemma intervalIntegral_exp_neg_mul {lam t a b : ℝ} (hlam : 0 < lam) :
    ∫ s in a..b, Real.exp (-lam * (t - s)) =
      (Real.exp (-lam * (t - b)) - Real.exp (-lam * (t - a))) / lam := by
  have hd : ∀ s ∈ uIcc a b,
      HasDerivAt (fun u => Real.exp (-lam * (t - u)) / lam)
        (Real.exp (-lam * (t - s))) s := fun s _ => by
    have h1 : HasDerivAt (fun u => -lam * (t - u)) lam s := by
      simpa using ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-lam)
    simpa [mul_div_cancel_right₀ _ hlam.ne'] using h1.exp.div_const lam
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) a b), sub_div]

private lemma integrable_Ioc_of_essBoundedOn {f : ℝ → ℝ} {a b : ℝ}
    (hm : AEStronglyMeasurable f (volume.restrict (Icc a b)))
    (hb : EssBoundedOn f (Icc a b)) :
    Integrable f (volume.restrict (Ioc a b)) := by
  have hle : volume.restrict (Ioc a b) ≤ volume.restrict (Icc a b) :=
    restrict_Ioc_le_Icc le_rfl le_rfl
  refine Integrable.mono' (integrableOn_const (C := essSupNorm f (Icc a b))
    (hs := measure_Ioc_lt_top.ne)) (hm.mono_measure hle) ?_
  filter_upwards [ae_mono hle (ae_abs_le_essSupNorm hb)] with s hs
  simpa [Real.norm_eq_abs] using hs

private lemma integrable_exp_mul_abs_neumannSeries {m : ℕ} {E : NeutralEq m}
    {t₀ lam t : ℝ} {r : ℝ → ℝ} (hE : E.Admissible t₀) (hlam : 0 < lam)
    (hrm : NullMeasurable r (volume.restrict (Ici t₀))) (hrb : EssBoundedOn r (Icc t₀ t)) :
    Integrable (fun s => Real.exp (-lam * (t - s)) * |neumannSeries E.a E.g t₀ r s|)
      (volume.restrict (Ioc t₀ t)) := by
  have hg_le : ∀ τ ≥ t₀, E.g τ ≤ τ := fun τ hτ => by linarith [(hE.g_bounds τ hτ).1]
  refine integrable_Ioc_of_essBoundedOn ?_ ?_
  · exact ((show Continuous (fun s => Real.exp (-lam * (t - s))) by fun_prop).continuousOn
      |>.aestronglyMeasurable measurableSet_Icc).mul
      (continuous_abs.comp_aestronglyMeasurable
        (aestronglyMeasurable_neumannSeries hE.meas_a hrm hE.bdd_a hE.norm_a_lt_one
          hE.qmp_g hg_le hrb))
  · refine essBoundedOn_of_ae_le
      (C := (1 - essSupNorm E.a (Ici t₀))⁻¹ * essSupNorm r (Icc t₀ t)) ?_
    filter_upwards [ae_summable_and_abs_neumannSeries_le hE.bdd_a hE.norm_a_lt_one hE.qmp_g
      hg_le hrb, ae_restrict_mem measurableSet_Icc] with s hs hsm
    rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_abs]
    have he1 : Real.exp (-lam * (t - s)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hsm.2])
    exact (mul_le_mul he1 hs.2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- Auxiliary equation `(3.4)` obtained from `(1.1)` by the substitution `z(t) = e^{λ(t-s)} x(t)`.
-/
private noncomputable def thm41AuxEq {m : ℕ} (E : NeutralEq m) (lam : ℝ) : AuxNeutralEq m where
  a₀ := fun t => E.a t * Real.exp (lam * (t - E.g t))
  c := fun _ => lam
  d := Fin.cons (fun t => lam * E.a t * Real.exp (lam * (t - E.g t)))
    (fun k t => Real.exp (lam * (t - E.h k t)) * E.b k t)
  g := E.g
  h := Fin.cons E.g E.h
  σ := E.σ
  τ := Fin.cons E.σ E.τ

private lemma thm41AuxEq_totalD_sub_c {m : ℕ} (E : NeutralEq m) (lam t : ℝ) :
    (thm41AuxEq E lam).totalD t - (thm41AuxEq E lam).c t = thm41P E lam t := by
  rw [AuxNeutralEq.totalD_apply, Fin.sum_univ_succ, thm41P_apply]
  simp only [thm41AuxEq, Fin.cons_zero, Fin.cons_succ]
  ring

private lemma thm41AuxEq_admissible {m : ℕ} {E : NeutralEq m} {t₀ lam : ℝ}
    (hE : E.Admissible t₀) (hlam : 0 < lam)
    (ha : Real.exp (lam * E.σ) * essSupNorm E.a (Ici t₀) < 1) :
    (thm41AuxEq E lam).Admissible t₀ := by
  have ha0_ae : ∀ᵐ t ∂volume.restrict (Ici t₀),
      |(thm41AuxEq E lam).a₀ t| ≤ Real.exp (lam * E.σ) * essSupNorm E.a (Ici t₀) := by
    filter_upwards [ae_abs_le_essSupNorm hE.bdd_a, ae_restrict_mem measurableSet_Ici] with t hat ht
    simp only [thm41AuxEq, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (lam * (t - E.g t)) ≤ Real.exp (lam * E.σ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hE.g_bounds t ht).2 hlam.le)
    calc |E.a t| * Real.exp (lam * (t - E.g t))
        ≤ essSupNorm E.a (Ici t₀) * Real.exp (lam * E.σ) :=
          mul_le_mul hat hexp (Real.exp_pos _).le (essSupNorm_nonneg _ _)
      _ = Real.exp (lam * E.σ) * essSupNorm E.a (Ici t₀) := mul_comm _ _
  refine
    { meas_a₀ := (hE.meas_a.aemeasurable.mul
        (Real.continuous_exp.measurable.comp_aemeasurable
          (measurable_const.aemeasurable.mul
            (measurable_id.aemeasurable.sub hE.meas_g.aemeasurable)))).nullMeasurable
      meas_c := measurable_const
      meas_d := Fin.cases
        (((measurable_const.aemeasurable.mul hE.meas_a.aemeasurable).mul
          (Real.continuous_exp.measurable.comp_aemeasurable
            (measurable_const.aemeasurable.mul
              (measurable_id.aemeasurable.sub hE.meas_g.aemeasurable)))).nullMeasurable)
        (fun k => ((Real.continuous_exp.measurable.comp_aemeasurable
          (measurable_const.aemeasurable.mul
            (measurable_id.aemeasurable.sub (hE.meas_h k).aemeasurable))).mul
          (hE.meas_b k).aemeasurable).nullMeasurable)
      meas_g := hE.meas_g
      meas_h := Fin.cases hE.meas_g hE.meas_h
      bdd_a₀ := essBoundedOn_of_ae_le ha0_ae
      norm_a₀_lt_one :=
        (essSupNorm_le_of_ae_le (mul_nonneg (Real.exp_pos _).le (essSupNorm_nonneg _ _))
          ha0_ae).trans_lt ha
      bdd_c := essBoundedOn_of_ae_le (C := lam)
        (Filter.Eventually.of_forall fun _ => by simp [thm41AuxEq, abs_of_pos hlam])
      bdd_d := Fin.cases
        (essBoundedOn_of_ae_le (C := lam * (Real.exp (lam * E.σ) * essSupNorm E.a (Ici t₀))) <| by
          filter_upwards [ha0_ae] with t ht
          simp only [thm41AuxEq, Fin.cons_zero] at ht ⊢
          rw [mul_assoc, abs_mul, abs_of_pos hlam]
          exact mul_le_mul_of_nonneg_left ht hlam.le)
        (fun k => essBoundedOn_of_ae_le
          (C := Real.exp (lam * E.τ k) * essSupNorm (E.b k) (Ici t₀)) <| by
          filter_upwards [ae_abs_le_essSupNorm (hE.bdd_b k),
            ae_restrict_mem measurableSet_Ici] with t hbt ht
          simp only [thm41AuxEq, Fin.cons_succ, abs_mul, abs_of_pos (Real.exp_pos _)]
          have hexp : Real.exp (lam * (t - E.h k t)) ≤ Real.exp (lam * E.τ k) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hE.h_bounds k t ht).2 hlam.le)
          exact mul_le_mul hexp hbt (abs_nonneg _) (Real.exp_pos _).le)
      qmp_g := hE.qmp_g
      σ_pos := hE.σ_pos
      τ_nonneg := Fin.cases hE.σ_pos.le (fun k => (hE.τ_pos k).le)
      g_bounds := hE.g_bounds
      h_bounds := Fin.cases hE.g_bounds hE.h_bounds }

private lemma thm41AuxEq_K0_le {m : ℕ} {E : NeutralEq m} {t₀ lam α : ℝ}
    (hE : E.Admissible t₀) (hlam : 0 < lam) (hα : 0 < α)
    (hp : ∀ᵐ t ∂volume.restrict (Ici t₀), α ≤ thm41P E lam t)
    (ha : Real.exp (lam * E.σ) * essSupNorm E.a (Ici t₀) < 1) :
    (thm41AuxEq E lam).K0 t₀ ≤ thm41M1 E t₀ lam := by
  set A := thm41AuxEq E lam
  set p := thm41P E lam
  have hp_eq : ∀ t, A.totalD t - A.c t = p t := thm41AuxEq_totalD_sub_c E lam
  have ha0_le : essSupNorm A.a₀ (Ici t₀) ≤ Real.exp (lam * E.σ) * essSupNorm E.a (Ici t₀) := by
    refine essSupNorm_le_of_ae_le (mul_nonneg (Real.exp_pos _).le (essSupNorm_nonneg _ _)) ?_
    filter_upwards [ae_abs_le_essSupNorm hE.bdd_a, ae_restrict_mem measurableSet_Ici] with t hat ht
    simp only [A, thm41AuxEq, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (lam * (t - E.g t)) ≤ Real.exp (lam * E.σ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hE.g_bounds t ht).2 hlam.le)
    calc |E.a t| * Real.exp (lam * (t - E.g t))
        ≤ essSupNorm E.a (Ici t₀) * Real.exp (lam * E.σ) :=
          mul_le_mul hat hexp (Real.exp_pos _).le (essSupNorm_nonneg _ _)
      _ = Real.exp (lam * E.σ) * essSupNorm E.a (Ici t₀) := mul_comm _ _
  have hc_le : essSupNorm A.c (Ici t₀) ≤ lam :=
    essSupNorm_le_of_ae_le hlam.le (Filter.Eventually.of_forall fun _ => by
      simp [A, thm41AuxEq, abs_of_pos hlam])
  have hd0_le : essSupNorm (A.d 0) (Ici t₀) ≤
      lam * Real.exp (lam * E.σ) * essSupNorm E.a (Ici t₀) := by
    refine essSupNorm_le_of_ae_le
      (mul_nonneg (mul_nonneg hlam.le (Real.exp_pos _).le) (essSupNorm_nonneg _ _)) ?_
    filter_upwards [ae_abs_le_essSupNorm hE.bdd_a, ae_restrict_mem measurableSet_Ici] with t hat ht
    simp only [A, thm41AuxEq, Fin.cons_zero]
    rw [abs_mul, abs_mul, abs_of_pos hlam, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (lam * (t - E.g t)) ≤ Real.exp (lam * E.σ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hE.g_bounds t ht).2 hlam.le)
    calc lam * |E.a t| * Real.exp (lam * (t - E.g t))
        ≤ lam * essSupNorm E.a (Ici t₀) * Real.exp (lam * E.σ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hat hlam.le) hexp
            (Real.exp_pos _).le (mul_nonneg hlam.le (essSupNorm_nonneg _ _))
      _ = lam * Real.exp (lam * E.σ) * essSupNorm E.a (Ici t₀) := by ring
  have hdk_le : ∀ k : Fin m, essSupNorm (A.d k.succ) (Ici t₀) ≤
      Real.exp (lam * E.τ k) * essSupNorm (E.b k) (Ici t₀) := fun k => by
    refine essSupNorm_le_of_ae_le (mul_nonneg (Real.exp_pos _).le (essSupNorm_nonneg _ _)) ?_
    filter_upwards [ae_abs_le_essSupNorm (hE.bdd_b k),
      ae_restrict_mem measurableSet_Ici] with t hbt ht
    simp only [A, thm41AuxEq, Fin.cons_succ, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (lam * (t - E.h k t)) ≤ Real.exp (lam * E.τ k) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hE.h_bounds k t ht).2 hlam.le)
    exact mul_le_mul hexp hbt (abs_nonneg _) (Real.exp_pos _).le
  have hap_bdd : EssBoundedOn (fun t => E.a t / p t) (Ici t₀) := by
    refine essBoundedOn_of_ae_le (C := essSupNorm E.a (Ici t₀) / α) ?_
    filter_upwards [ae_abs_le_essSupNorm hE.bdd_a, hp] with t hat hpt
    rw [abs_div, abs_of_pos (hα.trans_le hpt)]
    exact div_le_div₀ (essSupNorm_nonneg _ _) hat hα hpt
  have hbp_bdd : ∀ k : Fin m, EssBoundedOn (fun t => E.b k t / p t) (Ici t₀) := fun k => by
    refine essBoundedOn_of_ae_le (C := essSupNorm (E.b k) (Ici t₀) / α) ?_
    filter_upwards [ae_abs_le_essSupNorm (hE.bdd_b k), hp] with t hbt hpt
    rw [abs_div, abs_of_pos (hα.trans_le hpt)]
    exact div_le_div₀ (essSupNorm_nonneg _ _) hbt hα hpt
  have ha0p_le : essSupNorm (fun t => A.a₀ t / p t) (Ici t₀) ≤
      essSupNorm (fun t => E.a t / p t) (Ici t₀) * Real.exp (lam * E.σ) := by
    refine essSupNorm_le_of_ae_le (mul_nonneg (essSupNorm_nonneg _ _) (Real.exp_pos _).le) ?_
    filter_upwards [ae_abs_le_essSupNorm hap_bdd, ae_restrict_mem measurableSet_Ici] with t ht hmem
    have hrew : A.a₀ t / p t = (E.a t / p t) * Real.exp (lam * (t - E.g t)) := by
      simp only [A, thm41AuxEq]; ring
    rw [hrew, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (lam * (t - E.g t)) ≤ Real.exp (lam * E.σ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hE.g_bounds t hmem).2 hlam.le)
    exact mul_le_mul ht hexp (Real.exp_pos _).le (essSupNorm_nonneg _ _)
  have hd0p_le : essSupNorm (fun t => A.d 0 t / p t) (Ici t₀) ≤
      essSupNorm (fun t => E.a t / p t) (Ici t₀) * lam * Real.exp (lam * E.σ) := by
    refine essSupNorm_le_of_ae_le
      (mul_nonneg (mul_nonneg (essSupNorm_nonneg _ _) hlam.le) (Real.exp_pos _).le) ?_
    filter_upwards [ae_abs_le_essSupNorm hap_bdd, ae_restrict_mem measurableSet_Ici] with t ht hmem
    have hrew : A.d 0 t / p t = (E.a t / p t) * (lam * Real.exp (lam * (t - E.g t))) := by
      simp only [A, thm41AuxEq, Fin.cons_zero]; ring
    rw [hrew, abs_mul, abs_mul, abs_of_pos hlam, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (lam * (t - E.g t)) ≤ Real.exp (lam * E.σ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hE.g_bounds t hmem).2 hlam.le)
    calc |E.a t / p t| * (lam * Real.exp (lam * (t - E.g t)))
        ≤ essSupNorm (fun t => E.a t / p t) (Ici t₀) * (lam * Real.exp (lam * E.σ)) :=
          mul_le_mul ht (mul_le_mul_of_nonneg_left hexp hlam.le) (by positivity)
            (essSupNorm_nonneg _ _)
      _ = essSupNorm (fun t => E.a t / p t) (Ici t₀) * lam * Real.exp (lam * E.σ) := by ring
  have hdkp_le : ∀ k : Fin m, essSupNorm (fun t => A.d k.succ t / p t) (Ici t₀) ≤
      essSupNorm (fun t => E.b k t / p t) (Ici t₀) * Real.exp (lam * E.τ k) := fun k => by
    refine essSupNorm_le_of_ae_le (mul_nonneg (essSupNorm_nonneg _ _) (Real.exp_pos _).le) ?_
    filter_upwards [ae_abs_le_essSupNorm (hbp_bdd k),
      ae_restrict_mem measurableSet_Ici] with t ht hmem
    have hrew : A.d k.succ t / p t = (E.b k t / p t) * Real.exp (lam * (t - E.h k t)) := by
      simp only [A, thm41AuxEq, Fin.cons_succ]; ring
    rw [hrew, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (lam * (t - E.h k t)) ≤ Real.exp (lam * E.τ k) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hE.h_bounds k t hmem).2 hlam.le)
    exact mul_le_mul ht hexp (Real.exp_pos _).le (essSupNorm_nonneg _ _)
  rw [AuxNeutralEq.K0_def, thm41M1_def]
  simp_rw [hp_eq]
  have hfac1 :
      (essSupNorm A.c (Ici t₀) + ∑ k : Fin (m + 1), essSupNorm (A.d k) (Ici t₀)) /
        (1 - essSupNorm A.a₀ (Ici t₀)) ≤
      (lam + (∑ k : Fin m, Real.exp (lam * E.τ k) * essSupNorm (E.b k) (Ici t₀)) +
        lam * Real.exp (lam * E.σ) * essSupNorm E.a (Ici t₀)) /
        (1 - Real.exp (lam * E.σ) * essSupNorm E.a (Ici t₀)) := by
    have hnum_le : essSupNorm A.c (Ici t₀) + ∑ k : Fin (m + 1), essSupNorm (A.d k) (Ici t₀) ≤
        lam + (∑ k : Fin m, Real.exp (lam * E.τ k) * essSupNorm (E.b k) (Ici t₀)) +
          lam * Real.exp (lam * E.σ) * essSupNorm E.a (Ici t₀) := by
      rw [Fin.sum_univ_succ]
      have hsum : ∑ k : Fin m, essSupNorm (A.d k.succ) (Ici t₀) ≤
          ∑ k : Fin m, Real.exp (lam * E.τ k) * essSupNorm (E.b k) (Ici t₀) :=
        Finset.sum_le_sum fun k _ => hdk_le k
      linarith
    have hnum_nonneg : 0 ≤ essSupNorm A.c (Ici t₀) +
        ∑ k : Fin (m + 1), essSupNorm (A.d k) (Ici t₀) :=
      add_nonneg (essSupNorm_nonneg _ _) (Finset.sum_nonneg fun _ _ => essSupNorm_nonneg _ _)
    have hden_pos : 0 < 1 - Real.exp (lam * E.σ) * essSupNorm E.a (Ici t₀) := sub_pos.mpr ha
    exact div_le_div₀ (by linarith) hnum_le hden_pos (by linarith)
  have hfac2 :
      essSupNorm (fun t => A.a₀ t / p t) (Ici t₀) +
        ∑ k : Fin (m + 1), A.τ k * essSupNorm (fun t => A.d k t / p t) (Ici t₀) ≤
      essSupNorm (fun t => E.a t / p t) (Ici t₀) * (1 + lam * E.σ) * Real.exp (lam * E.σ) +
        ∑ k : Fin m,
          essSupNorm (fun t => E.b k t / p t) (Ici t₀) * Real.exp (lam * E.τ k) * E.τ k := by
    rw [Fin.sum_univ_succ]
    have hτ0 : A.τ 0 = E.σ := rfl
    have hτs : ∀ k : Fin m, A.τ k.succ = E.τ k := fun _ => rfl
    simp_rw [hτ0, hτs]
    have h0 : essSupNorm (fun t => A.a₀ t / p t) (Ici t₀) +
        E.σ * essSupNorm (fun t => A.d 0 t / p t) (Ici t₀) ≤
        essSupNorm (fun t => E.a t / p t) (Ici t₀) * (1 + lam * E.σ) * Real.exp (lam * E.σ) := by
      have hmul := mul_le_mul_of_nonneg_left hd0p_le hE.σ_pos.le
      linarith
    have hrest : ∑ k : Fin m, E.τ k * essSupNorm (fun t => A.d k.succ t / p t) (Ici t₀) ≤
        ∑ k : Fin m,
          essSupNorm (fun t => E.b k t / p t) (Ici t₀) * Real.exp (lam * E.τ k) * E.τ k :=
      Finset.sum_le_sum fun k _ => by
        have hm := mul_le_mul_of_nonneg_left (hdkp_le k) (hE.τ_pos k).le
        linarith
    linarith
  have hfac1_nonneg : 0 ≤ (essSupNorm A.c (Ici t₀) +
      ∑ k : Fin (m + 1), essSupNorm (A.d k) (Ici t₀)) / (1 - essSupNorm A.a₀ (Ici t₀)) :=
    div_nonneg (add_nonneg (essSupNorm_nonneg _ _)
      (Finset.sum_nonneg fun _ _ => essSupNorm_nonneg _ _))
      (sub_pos.mpr (ha0_le.trans_lt ha)).le
  have hfac2_nonneg : 0 ≤ essSupNorm (fun t => A.a₀ t / p t) (Ici t₀) +
      ∑ k : Fin (m + 1), A.τ k * essSupNorm (fun t => A.d k t / p t) (Ici t₀) :=
    add_nonneg (essSupNorm_nonneg _ _) (Finset.sum_nonneg fun k _ =>
      mul_nonneg (Fin.cases hE.σ_pos.le (fun j => (hE.τ_pos j).le) k) (essSupNorm_nonneg _ _))
  exact mul_le_mul hfac1 hfac2 hfac2_nonneg (hfac1_nonneg.trans hfac1)

private lemma isAuxFundamentalSol_exp_mul {m : ℕ} {E : NeutralEq m} {t₀ lam s : ℝ}
    {X : ℝ → ℝ → ℝ} (hE : E.Admissible t₀) (hX : IsFundamentalFunction E t₀ X) (hs : t₀ ≤ s) :
    IsAuxFundamentalSol (thm41AuxEq E lam) s
      (fun u => Real.exp (lam * (u - s)) * X u s) := by
  set x : ℝ → ℝ := fun u => X u s
  set z : ℝ → ℝ := fun u => Real.exp (lam * (u - s)) * x u
  obtain ⟨hx_ac, hx_dbdd, hx_init, hx_eq⟩ := (isSolution_iff _ _ _ _ _ _).mp
    ((isFundamentalFunction_iff _ _ _).mp hX s hs)
  have hexp_ac : ODE.IsLocallyACOnIci (fun u => Real.exp (lam * (u - s))) s := by
    have hcd : ContDiff ℝ 1 (fun u : ℝ => Real.exp (lam * (u - s))) := by fun_prop
    exact ODE.isLocallyACOnIci_of_contDiffOn hcd.contDiffOn
  have hz_ac : ODE.IsLocallyACOnIci z s := hexp_ac.mul hx_ac
  have hz_zero : ∀ u < s, z u = 0 := fun u hu => by
    simp [z, x, hx_init u hu.le, fundInit_of_ne hu.ne]
  have hz_one : z s = 1 := by
    simp [z, x, hx_init s le_rfl]
  have hderiv_z : ∀ᵐ u ∂volume.restrict (Ici s),
      deriv z u = lam * z u + Real.exp (lam * (u - s)) * deriv x u := by
    filter_upwards [hx_ac.ae_differentiableAt] with u hu
    have he : HasDerivAt (fun v => Real.exp (lam * (v - s)))
        (Real.exp (lam * (u - s)) * lam) u := by
      have h1 : HasDerivAt (fun v => lam * (v - s)) lam u := by
        simpa using ((hasDerivAt_id u).sub_const s).const_mul lam
      exact h1.exp
    have hmul : HasDerivAt z
        ((Real.exp (lam * (u - s)) * lam) * x u + Real.exp (lam * (u - s)) * deriv x u) u :=
      he.mul hu.hasDerivAt
    rw [hmul.deriv]; simp only [z]; ring
  have hz_dbdd : ∀ t₁ ≥ s, EssBoundedOn (deriv z) (Icc s t₁) := fun t₁ ht₁ => by
    obtain ⟨Cx, hCx⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hx_ac.continuousOn.mono (Icc_subset_Ici_self : Icc s t₁ ⊆ Ici s))
    obtain ⟨Ce, hCe⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (show ContinuousOn (fun u => Real.exp (lam * (u - s))) (Icc s t₁) by fun_prop)
    refine essBoundedOn_of_ae_le
      (C := |lam| * (max Ce 0 * max Cx 0) + max Ce 0 * essSupNorm (deriv x) (Icc s t₁)) ?_
    filter_upwards [ae_mono restrict_Icc_le_Ici hderiv_z,
      ae_abs_le_essSupNorm (hx_dbdd t₁ ht₁), ae_restrict_mem measurableSet_Icc] with u hdu hdx hu
    rw [hdu]
    have hexp_le : |Real.exp (lam * (u - s))| ≤ max Ce 0 :=
      le_trans (show |Real.exp (lam * (u - s))| ≤ Ce by simpa [Real.norm_eq_abs] using hCe u hu)
        (le_max_left _ _)
    have hx_le : |x u| ≤ max Cx 0 :=
      le_trans (show |x u| ≤ Cx by simpa [Real.norm_eq_abs] using hCx u hu)
        (le_max_left _ _)
    have h1 : |lam * z u| ≤ |lam| * (max Ce 0 * max Cx 0) := by
      simp only [z, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hexp_le hx_le (abs_nonneg _) (le_max_right _ _)) (abs_nonneg _)
    have h2 : |Real.exp (lam * (u - s)) * deriv x u| ≤
        max Ce 0 * essSupNorm (deriv x) (Icc s t₁) := by
      rw [abs_mul]
      exact mul_le_mul hexp_le hdx (abs_nonneg _) (le_max_right _ _)
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hderiv_zg : ∀ᵐ u ∂volume.restrict (Ici s),
      s ≤ E.g u → deriv z (E.g u) =
        lam * z (E.g u) + Real.exp (lam * (E.g u - s)) * deriv x (E.g u) :=
    ae_comp_of_qmp (hE.mono hs).qmp_g measurableSet_Ici hderiv_z
  rw [isAuxFundamentalSol_iff]
  refine ⟨hz_ac, hz_dbdd, hz_zero, hz_one, ?_⟩
  filter_upwards [hx_eq, hderiv_z, hderiv_zg] with u hxu hdu hdug
  simp only [Pi.zero_apply] at hxu
  rw [Fin.sum_univ_succ]
  simp only [thm41AuxEq, Fin.cons_zero, Fin.cons_succ]
  have hsum_eq : ∑ k : Fin m, Real.exp (lam * (u - E.h k u)) * E.b k u * z (E.h k u) =
      Real.exp (lam * (u - s)) * ∑ k : Fin m, E.b k u * x (E.h k u) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hexp : Real.exp (lam * (u - E.h k u)) * Real.exp (lam * (E.h k u - s)) =
        Real.exp (lam * (u - s)) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [z]
    calc Real.exp (lam * (u - E.h k u)) * E.b k u *
            (Real.exp (lam * (E.h k u - s)) * x (E.h k u))
        = (Real.exp (lam * (u - E.h k u)) * Real.exp (lam * (E.h k u - s))) *
            (E.b k u * x (E.h k u)) := by ring
      _ = Real.exp (lam * (u - s)) * (E.b k u * x (E.h k u)) := by rw [hexp]
  rw [hsum_eq, hdu]
  by_cases hge : s ≤ E.g u
  · have hnotlt : ¬E.g u < s := not_lt.mpr hge
    simp only [hge, hnotlt, ↓reduceIte] at hxu ⊢
    rw [hdug hge]
    have hexp : Real.exp (lam * (u - E.g u)) * Real.exp (lam * (E.g u - s)) =
        Real.exp (lam * (u - s)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hscale : Real.exp (lam * (u - s)) *
        (deriv x u - E.a u * deriv x (E.g u) + ∑ k : Fin m, E.b k u * x (E.h k u)) = 0 := by
      rw [hxu, mul_zero]
    have hterm : E.a u * Real.exp (lam * (u - E.g u)) *
        (Real.exp (lam * (E.g u - s)) * deriv x (E.g u)) =
        Real.exp (lam * (u - s)) * (E.a u * deriv x (E.g u)) := by
      calc E.a u * Real.exp (lam * (u - E.g u)) *
              (Real.exp (lam * (E.g u - s)) * deriv x (E.g u))
          = (Real.exp (lam * (u - E.g u)) * Real.exp (lam * (E.g u - s))) *
              (E.a u * deriv x (E.g u)) := by ring
        _ = Real.exp (lam * (u - s)) * (E.a u * deriv x (E.g u)) := by rw [hexp]
    linarith
  · have hlt : E.g u < s := not_le.mp hge
    simp only [hge, hlt, ↓reduceIte, mul_zero, sub_zero] at hxu ⊢
    rw [hz_zero (E.g u) hlt, mul_zero, zero_add]
    have hscale : Real.exp (lam * (u - s)) *
        (deriv x u + ∑ k : Fin m, E.b k u * x (E.h k u)) = 0 := by
      rw [hxu, mul_zero]
    linarith

/-! ### Theorem 1: Fundamental function exponential estimate -/

/-- Theorem 1 (fundamental function bound): under the hypotheses `(3.1)`–`(3.2)` of Theorem 1,
every fundamental function `X(t, s)` of `(1.1)` satisfies
`|X(t, s)| ≤ M₀ exp(-λ (t - s))` for all `t ≥ s ≥ t₀`. -/
theorem theorem4_1_fundamental {m : ℕ} {E : NeutralEq m} {t₀ lam α : ℝ} {X : ℝ → ℝ → ℝ}
    (hE : E.Admissible t₀) (hlam : 0 < lam) (hα : 0 < α)
    (hp : ∀ᵐ t ∂volume.restrict (Ici t₀), α ≤ thm41P E lam t)
    (ha : Real.exp (lam * E.σ) * essSupNorm E.a (Ici t₀) < 1)
    (hM1 : thm41M1 E t₀ lam < 1)
    (hX : IsFundamentalFunction E t₀ X) {s t : ℝ} (hs : t₀ ≤ s) (ht : s ≤ t) :
    |X t s| ≤ thm41M0 E t₀ lam * Real.exp (-lam * (t - s)) := by
  have hA := thm41AuxEq_admissible hE hlam ha
  have hK0_le := thm41AuxEq_K0_le hE hlam hα hp ha
  have hK0_lt : (thm41AuxEq E lam).K0 t₀ < 1 := hK0_le.trans_lt hM1
  have hp_aux : ∀ᵐ ξ ∂volume.restrict (Ici t₀),
      α ≤ (thm41AuxEq E lam).totalD ξ - (thm41AuxEq E lam).c ξ := by
    filter_upwards [hp] with ξ hξ
    rwa [thm41AuxEq_totalD_sub_c]
  have hz_sol := isAuxFundamentalSol_exp_mul (lam := lam) hE hX hs
  have hz_le := lemma3_1 hA hα hp_aux hK0_lt hs hz_sol ht
  have hinv_le : (1 - (thm41AuxEq E lam).K0 t₀)⁻¹ ≤ thm41M0 E t₀ lam := by
    rw [thm41M0_def]
    exact inv_anti₀ (sub_pos.mpr hM1) (by linarith)
  have hbound : Real.exp (lam * (t - s)) * |X t s| ≤ thm41M0 E t₀ lam := by
    simpa [abs_mul, abs_of_pos (Real.exp_pos _)] using hz_le.trans hinv_le
  have hmul := mul_le_mul_of_nonneg_right hbound (Real.exp_pos (-lam * (t - s))).le
  have hcancel : Real.exp (lam * (t - s)) * |X t s| * Real.exp (-lam * (t - s)) = |X t s| := by
    calc Real.exp (lam * (t - s)) * |X t s| * Real.exp (-lam * (t - s))
        = (Real.exp (lam * (t - s)) * Real.exp (-lam * (t - s))) * |X t s| := by ring
      _ = |X t s| := by
        rw [← Real.exp_add, show lam * (t - s) + -lam * (t - s) = 0 by ring, Real.exp_zero,
          one_mul]
  linarith

/-- Corollary of Theorem 1: under the hypotheses of `theorem4_1_fundamental`, the fundamental
function `X` has an exponential estimate on `[t₀, ∞)`. -/
theorem theorem4_1_hasExpEstimate {m : ℕ} {E : NeutralEq m} {t₀ lam α : ℝ} {X : ℝ → ℝ → ℝ}
    (hE : E.Admissible t₀) (hlam : 0 < lam) (hα : 0 < α)
    (hp : ∀ᵐ t ∂volume.restrict (Ici t₀), α ≤ thm41P E lam t)
    (ha : Real.exp (lam * E.σ) * essSupNorm E.a (Ici t₀) < 1)
    (hM1 : thm41M1 E t₀ lam < 1)
    (hX : IsFundamentalFunction E t₀ X) :
    HasExpEstimate X t₀ := by
  rw [hasExpEstimate_iff]
  refine ⟨thm41M0 E t₀ lam, ?_, lam, hlam, fun s hs t ht =>
    theorem4_1_fundamental hE hlam hα hp ha hM1 hX hs ht⟩
  rw [thm41M0_def]
  exact inv_pos.mpr (sub_pos.mpr hM1)

/-! ### Sharp Neumann-series exponential integral bound -/

private lemma neutralShiftOp_iter_eq_zero_of_not_mem {m : ℕ} {E : NeutralEq m}
    {t₀ δ σMin : ℝ} {r : ℝ → ℝ}
    (hE : E.Admissible t₀) (hσMin : ∀ τ ≥ t₀, σMin ≤ τ - E.g τ)
    (hr_supp : ∀ τ > t₀ + δ, r τ = 0) :
    ∀ n : ℕ, ∀ s ≥ t₀,
      (s < t₀ + (n : ℝ) * σMin ∨ t₀ + δ + (n : ℝ) * E.σ < s) →
        (neutralShiftOp E.a E.g t₀)^[n] r s = 0
  | 0, s, hs, hor => by
    rcases hor with hlt | hgt
    · simp only [Nat.cast_zero, zero_mul, add_zero] at hlt; linarith
    · simp only [Nat.cast_zero, zero_mul, add_zero, Function.iterate_zero_apply] at hgt ⊢
      exact hr_supp s hgt
  | n + 1, s, hs, hor => by
    rw [Function.iterate_succ_apply', neutralShiftOp_apply]
    split_ifs with hge
    · have ih := neutralShiftOp_iter_eq_zero_of_not_mem hE hσMin hr_supp n (E.g s) hge
      rcases hor with hlt | hgt
      · have hstep : E.g s < t₀ + (n : ℝ) * σMin := by
          have := hσMin s hs; push_cast at hlt; linarith
        rw [ih (Or.inl hstep), mul_zero]
      · have hstep : t₀ + δ + (n : ℝ) * E.σ < E.g s := by
          have := (hE.g_bounds s hs).2; push_cast at hgt; linarith
        rw [ih (Or.inr hstep), mul_zero]
    · rfl

/-- Sharp exponential integral bound for the Neumann inverse `(I - S)⁻¹` applied to a measurable
function `r` supported in `[t₀, t₀ + δ]` with a.e. bound `R`, assuming `σMin ≤ τ - g(τ) ≤ σ`. -/
theorem neumann_exp_integral_bound {m : ℕ} {E : NeutralEq m}
    {t₀ lam δ σMin R t : ℝ} {r : ℝ → ℝ}
    (hE : E.Admissible t₀) (hlam : 0 < lam) (hδ : 0 ≤ δ)
    (hσMin_le : σMin ≤ E.σ) (hσMin : ∀ τ ≥ t₀, σMin ≤ τ - E.g τ)
    (ha : Real.exp (lam * E.σ) * essSupNorm E.a (Ici t₀) < 1)
    (hr_meas : NullMeasurable r (volume.restrict (Ici t₀))) (hr_supp : ∀ τ > t₀ + δ, r τ = 0)
    (hR : 0 ≤ R) (hr_bdd : ∀ᵐ τ ∂volume.restrict (Icc t₀ (t₀ + δ)), |r τ| ≤ R)
    (ht : t₀ ≤ t) :
    ∫ s in t₀..t, Real.exp (-lam * (t - s)) * |neumannSeries E.a E.g t₀ r s| ≤
      R * Real.exp (-lam * (t - t₀)) *
        ((Real.exp (lam * δ) / (1 - Real.exp (lam * E.σ) * essSupNorm E.a (Ici t₀)) -
          1 / (1 - Real.exp (lam * σMin) * essSupNorm E.a (Ici t₀))) / lam) := by
  set A := essSupNorm E.a (Ici t₀)
  have hA0 : 0 ≤ A := essSupNorm_nonneg _ _
  have hg_le : ∀ τ ≥ t₀, E.g τ ≤ τ := fun τ hτ => by linarith [(hE.g_bounds τ hτ).1]
  have hr_ae_Ici : ∀ᵐ τ ∂volume.restrict (Ici t₀), |r τ| ≤ R := by
    have hunion : Ici t₀ = Icc t₀ (t₀ + δ) ∪ Ioi (t₀ + δ) := by
      ext τ; simp only [mem_Ici, mem_union, mem_Icc, mem_Ioi]
      exact ⟨fun h => (le_or_gt τ (t₀ + δ)).imp (fun h2 => ⟨h, h2⟩) id,
        fun h => h.elim (fun h1 => h1.1) (fun h2 => by linarith)⟩
    rw [hunion, ae_restrict_union_iff]
    refine ⟨hr_bdd, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    rw [hr_supp τ hτ, abs_zero]; exact hR
  have hr_bdd_Icc : EssBoundedOn r (Icc t₀ t) :=
    essBoundedOn_of_ae_le (ae_mono restrict_Icc_le_Ici hr_ae_Ici)
  have hr_norm_le : essSupNorm r (Icc t₀ t) ≤ R :=
    essSupNorm_le_of_ae_le hR (ae_mono restrict_Icc_le_Ici hr_ae_Ici)
  set S := neutralShiftOp E.a E.g t₀
  have hSn_ae : ∀ n : ℕ, ∀ᵐ s ∂volume.restrict (Icc t₀ t), |S^[n] r s| ≤ A ^ n * R := fun n => by
    filter_upwards [ae_abs_le_essSupNorm
      (essBoundedOn_neutralShiftOp_iter hE.bdd_a hE.qmp_g hg_le hr_bdd_Icc n)] with s hs
    exact hs.trans ((essSupNorm_neutralShiftOp_iter_le hE.bdd_a hE.qmp_g hg_le hr_bdd_Icc n).trans
      (mul_le_mul_of_nonneg_left hr_norm_le (pow_nonneg hA0 n)))
  have hSn_meas_Icc : ∀ n : ℕ, AEStronglyMeasurable
      (fun s => Real.exp (-lam * (t - s)) * |S^[n] r s|) (volume.restrict (Icc t₀ t)) := fun n =>
    ((show Continuous (fun s => Real.exp (-lam * (t - s))) by fun_prop).continuousOn
      |>.aestronglyMeasurable measurableSet_Icc).mul
      (continuous_abs.comp_aestronglyMeasurable
        ((aestronglyMeasurable_neutralShiftOp_iter hE.meas_a hE.qmp_g hr_meas n).mono_measure
          (Measure.restrict_mono Icc_subset_Ici_self le_rfl)))
  have hSn_meas : ∀ n : ℕ, AEStronglyMeasurable
      (fun s => Real.exp (-lam * (t - s)) * |S^[n] r s|) (volume.restrict (Ioc t₀ t)) := fun n =>
    (hSn_meas_Icc n).mono_measure (restrict_Ioc_le_Icc le_rfl le_rfl)
  set qMax := Real.exp (lam * E.σ) * A
  set qMin := Real.exp (lam * σMin) * A
  have hqMax0 : 0 ≤ qMax := by positivity
  have hqMin0 : 0 ≤ qMin := by positivity
  have hqMin_lt : qMin < 1 := by
    have hle : Real.exp (lam * σMin) ≤ Real.exp (lam * E.σ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hσMin_le hlam.le)
    exact (mul_le_mul_of_nonneg_right hle hA0).trans_lt ha
  set T : ℕ → ℝ := fun n =>
    (R * Real.exp (-lam * (t - t₀)) / lam) *
      (Real.exp (lam * δ) * qMax ^ n - qMin ^ n)
  have hT_nonneg : ∀ n : ℕ, 0 ≤ T n := fun n => by
    have h1 : qMin ^ n ≤ qMax ^ n :=
      pow_le_pow_left₀ hqMin0 (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hσMin_le hlam.le)) hA0) n
    have h2 : 1 ≤ Real.exp (lam * δ) := Real.one_le_exp (mul_nonneg hlam.le hδ)
    have h3 : qMin ^ n ≤ Real.exp (lam * δ) * qMax ^ n := by nlinarith [pow_nonneg hqMax0 n]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr h3)
  have hterm_le : ∀ n : ℕ,
      ∫ s in Ioc t₀ t, Real.exp (-lam * (t - s)) * |S^[n] r s| ≤ T n := fun n => by
    set a_n := t₀ + (n : ℝ) * σMin
    set b_n := t₀ + δ + (n : ℝ) * E.σ
    have hab : a_n ≤ b_n := by
      have : (n : ℝ) * σMin ≤ (n : ℝ) * E.σ :=
        mul_le_mul_of_nonneg_left hσMin_le (Nat.cast_nonneg n)
      linarith
    let G : ℝ → ℝ := fun s => Real.exp (-lam * (t - s)) * (A ^ n * R)
    have hG_int : IntegrableOn G (Icc a_n b_n) volume :=
      (show Continuous G by fun_prop).continuousOn.integrableOn_Icc
    have hSn_int : Integrable (fun s => Real.exp (-lam * (t - s)) * |S^[n] r s|)
        (volume.restrict (Ioc t₀ t)) := by
      refine integrable_Ioc_of_essBoundedOn (hSn_meas_Icc n) ?_
      · refine essBoundedOn_of_ae_le (C := A ^ n * R) ?_
        filter_upwards [hSn_ae n, ae_restrict_mem measurableSet_Icc] with s hs hsm
        rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_abs]
        have he1 : Real.exp (-lam * (t - s)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hsm.2])
        exact (mul_le_mul he1 hs (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hstep1 : ∫ s in Ioc t₀ t, Real.exp (-lam * (t - s)) * |S^[n] r s| ≤
        ∫ s in Ioc t₀ t, (Icc a_n b_n).indicator G s := by
      refine integral_mono_ae hSn_int
        ((Continuous.integrableOn_Ioc (f := G) (by fun_prop)).indicator measurableSet_Icc) ?_
      filter_upwards [ae_mono (restrict_Ioc_le_Icc le_rfl le_rfl) (hSn_ae n),
        ae_restrict_mem measurableSet_Ioc] with s hs hsm
      by_cases hmem : s ∈ Icc a_n b_n
      · rw [indicator_of_mem hmem]
        exact mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le
      · rw [indicator_of_notMem hmem]
        have hor : s < a_n ∨ b_n < s := by
          simp only [mem_Icc, not_and_or, not_le] at hmem; exact hmem
        rw [neutralShiftOp_iter_eq_zero_of_not_mem hE hσMin hr_supp n s hsm.1.le hor,
          abs_zero, mul_zero]
    have hstep2 : ∫ s in Ioc t₀ t, (Icc a_n b_n).indicator G s ≤ ∫ s in Icc a_n b_n, G s := by
      rw [setIntegral_indicator measurableSet_Icc]
      exact setIntegral_mono_set hG_int
        (ae_of_all _ fun s => mul_nonneg (Real.exp_pos _).le (by positivity))
        (Eventually.of_forall inter_subset_right)
    have hstep3 : ∫ s in Icc a_n b_n, G s = T n := by
      rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
        ← intervalIntegral.integral_of_le hab]
      change ∫ s in a_n..b_n, Real.exp (-lam * (t - s)) * (A ^ n * R) = T n
      rw [intervalIntegral.integral_mul_const, intervalIntegral_exp_neg_mul hlam]
      have he1 : Real.exp (-lam * (t - b_n)) * A ^ n =
          Real.exp (-lam * (t - t₀)) * Real.exp (lam * δ) * qMax ^ n := by
        rw [mul_pow, ← Real.exp_nat_mul]
        have hexp : Real.exp (-lam * (t - b_n)) =
            Real.exp (-lam * (t - t₀)) * Real.exp (lam * δ) * Real.exp (↑n * (lam * E.σ)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; simp only [b_n]; ring
        rw [hexp]; ring
      have he2 : Real.exp (-lam * (t - a_n)) * A ^ n =
          Real.exp (-lam * (t - t₀)) * qMin ^ n := by
        rw [mul_pow, ← Real.exp_nat_mul]
        have hexp : Real.exp (-lam * (t - a_n)) =
            Real.exp (-lam * (t - t₀)) * Real.exp (↑n * (lam * σMin)) := by
          rw [← Real.exp_add]; congr 1; simp only [a_n]; ring
        rw [hexp]; ring
      simp only [T]
      calc (Real.exp (-lam * (t - b_n)) - Real.exp (-lam * (t - a_n))) / lam * (A ^ n * R)
          = (R / lam) * (Real.exp (-lam * (t - b_n)) * A ^ n -
              Real.exp (-lam * (t - a_n)) * A ^ n) := by ring
        _ = (R / lam) * (Real.exp (-lam * (t - t₀)) * Real.exp (lam * δ) * qMax ^ n -
              Real.exp (-lam * (t - t₀)) * qMin ^ n) := by rw [he1, he2]
        _ = (R * Real.exp (-lam * (t - t₀)) / lam) *
              (Real.exp (lam * δ) * qMax ^ n - qMin ^ n) := by ring
    exact (hstep1.trans hstep2).trans_eq hstep3
  have hT_sum : Summable T :=
    (((summable_geometric_of_lt_one hqMax0 ha).mul_left (Real.exp (lam * δ))).sub
      (summable_geometric_of_lt_one hqMin0 hqMin_lt)).mul_left _
  have hT_tsum : ∑' n : ℕ, T n =
      R * Real.exp (-lam * (t - t₀)) *
        ((Real.exp (lam * δ) / (1 - qMax) - 1 / (1 - qMin)) / lam) := by
    simp only [T]
    rw [tsum_mul_left, Summable.tsum_sub
      ((summable_geometric_of_lt_one hqMax0 ha).mul_left _)
      (summable_geometric_of_lt_one hqMin0 hqMin_lt),
      tsum_mul_left, tsum_geometric_of_lt_one hqMax0 ha,
      tsum_geometric_of_lt_one hqMin0 hqMin_lt]
    ring
  rw [intervalIntegral.integral_of_le ht]
  let F : ℝ → ℝ := fun s => Real.exp (-lam * (t - s)) * ∑' n : ℕ, |S^[n] r s|
  let FN : ℕ → ℝ → ℝ := fun N s =>
    ∑ n ∈ Finset.range N, Real.exp (-lam * (t - s)) * |S^[n] r s|
  have hsum_ae := ae_mono (restrict_Ioc_le_Icc le_rfl le_rfl)
    (ae_summable_and_abs_neumannSeries_le hE.bdd_a hE.norm_a_lt_one hE.qmp_g hg_le hr_bdd_Icc)
  have hall_ae : ∀ᵐ s ∂volume.restrict (Ioc t₀ t), ∀ n : ℕ, |S^[n] r s| ≤ A ^ n * R :=
    ae_all_iff.mpr fun n => ae_mono (restrict_Ioc_le_Icc le_rfl le_rfl) (hSn_ae n)
  have hFN_tendsto : ∀ᵐ s ∂volume.restrict (Ioc t₀ t),
      Tendsto (fun N => FN N s) atTop (𝓝 (F s)) := by
    filter_upwards [hsum_ae] with s hs
    have hmul : Tendsto (fun N => Real.exp (-lam * (t - s)) *
        ∑ n ∈ Finset.range N, |S^[n] r s|) atTop (𝓝 (F s)) :=
      tendsto_const_nhds.mul hs.1.hasSum.tendsto_sum_nat
    simpa only [FN, Finset.mul_sum] using hmul
  have hFN_bdd : ∀ N : ℕ, ∀ᵐ s ∂volume.restrict (Ioc t₀ t),
      ‖FN N s‖ ≤ (1 - A)⁻¹ * R := fun N => by
    filter_upwards [hall_ae, ae_restrict_mem measurableSet_Ioc] with s hs hsm
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun n _ =>
      mul_nonneg (Real.exp_pos _).le (abs_nonneg _))]
    have he1 : Real.exp (-lam * (t - s)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hsm.2])
    have h1 : FN N s ≤ ∑ n ∈ Finset.range N, A ^ n * R :=
      Finset.sum_le_sum fun n _ =>
        (mul_le_mul he1 (hs n) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h2 : ∑ n ∈ Finset.range N, A ^ n * R ≤ ∑' n : ℕ, A ^ n * R :=
      Summable.sum_le_tsum (Finset.range N) (fun n _ => mul_nonneg (pow_nonneg hA0 n) hR)
        ((summable_geometric_of_lt_one hA0 hE.norm_a_lt_one).mul_right R)
    rw [tsum_mul_right, tsum_geometric_of_lt_one hA0 hE.norm_a_lt_one] at h2
    exact h1.trans h2
  have hFN_meas : ∀ N : ℕ, AEStronglyMeasurable (FN N) (volume.restrict (Ioc t₀ t)) := fun N => by
    have heq : FN N = ∑ n ∈ Finset.range N, fun s => Real.exp (-lam * (t - s)) * |S^[n] r s| := by
      ext s; simp [FN]
    rw [heq]
    exact Finset.aestronglyMeasurable_sum (Finset.range N) fun n _ => hSn_meas n
  have hint_tendsto : Tendsto (fun N => ∫ s in Ioc t₀ t, FN N s) atTop
      (𝓝 (∫ s in Ioc t₀ t, F s)) :=
    tendsto_integral_of_dominated_convergence (fun _ => (1 - A)⁻¹ * R)
      hFN_meas (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hFN_bdd hFN_tendsto
  have hint_FN_le : ∀ N : ℕ, ∫ s in Ioc t₀ t, FN N s ≤ ∑' n : ℕ, T n := fun N => by
    have hsplit : ∫ s in Ioc t₀ t, FN N s =
        ∑ n ∈ Finset.range N, ∫ s in Ioc t₀ t, Real.exp (-lam * (t - s)) * |S^[n] r s| := by
      refine integral_finsetSum (Finset.range N) fun n _ => ?_
      refine integrable_Ioc_of_essBoundedOn (hSn_meas_Icc n) ?_
      · refine essBoundedOn_of_ae_le (C := A ^ n * R) ?_
        filter_upwards [hSn_ae n, ae_restrict_mem measurableSet_Icc] with s hs hsm
        rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_abs]
        have he1 : Real.exp (-lam * (t - s)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hsm.2])
        exact (mul_le_mul he1 hs (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    rw [hsplit]
    exact (Finset.sum_le_sum fun n _ => hterm_le n).trans
      (hT_sum.sum_le_tsum (Finset.range N) fun n _ => hT_nonneg n)
  have hF_int_le : ∫ s in Ioc t₀ t, F s ≤ ∑' n : ℕ, T n :=
    le_of_tendsto hint_tendsto (Eventually.of_forall hint_FN_le)
  have hF_int : Integrable F (volume.restrict (Ioc t₀ t)) := by
    refine Integrable.mono' (integrableOn_const (C := (1 - A)⁻¹ * R)
      (hs := measure_Ioc_lt_top.ne))
      (aestronglyMeasurable_of_tendsto_ae atTop hFN_meas hFN_tendsto) ?_
    filter_upwards [hFN_tendsto, ae_all_iff.mpr hFN_bdd] with s hst hsb
    exact le_of_tendsto (tendsto_norm.comp hst) (Eventually.of_forall hsb)
  have hLHS_int := integrable_exp_mul_abs_neumannSeries hE hlam hr_meas hr_bdd_Icc
  have hmono : ∫ s in Ioc t₀ t, Real.exp (-lam * (t - s)) * |neumannSeries E.a E.g t₀ r s| ≤
      ∫ s in Ioc t₀ t, F s := by
    refine integral_mono_ae hLHS_int hF_int ?_
    filter_upwards [hsum_ae] with s hs
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [neumannSeries_def]
    have hns : Summable (fun n => ‖S^[n] r s‖) := by
      simpa only [Real.norm_eq_abs] using hs.1
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hns
  exact (hmono.trans hF_int_le).trans_eq hT_tsum

/-! ### Repaired Theorem 1 solution estimates and uniform stability bridge -/

private lemma abs_sol_le_of_fundamental_exp_bound {m : ℕ} {E : NeutralEq m}
    {t₀ M₀ lam σMin : ℝ} {f φ ψ x : ℝ → ℝ} {X : ℝ → ℝ → ℝ}
    (hE : E.Admissible t₀) (hD : InitialData t₀ f φ ψ) (hx : IsSolution E t₀ f φ ψ x)
    (hX : IsFundamentalFunction E t₀ X) (hM₀ : 0 < M₀) (hlam : 0 < lam)
    (ha : Real.exp (lam * E.σ) * essSupNorm E.a (Ici t₀) < 1)
    (hX_bdd : ∀ s ≥ t₀, ∀ t ≥ s, |X t s| ≤ M₀ * Real.exp (-lam * (t - s)))
    (hσMin_le : σMin ≤ E.σ) (hσMin : ∀ τ ≥ t₀, σMin ≤ τ - E.g τ)
    {t : ℝ} (ht : t₀ ≤ t) :
    |x t| ≤ M₀ * Real.exp (-lam * (t - t₀)) *
      (|φ t₀| +
        ((Real.exp (lam * E.σ) / (1 - Real.exp (lam * E.σ) * essSupNorm E.a (Ici t₀)) -
          1 / (1 - Real.exp (lam * σMin) * essSupNorm E.a (Ici t₀))) / lam) *
          essSupNorm E.a (Ici t₀) * essSupNorm ψ (Icc (t₀ - E.σ) t₀) +
        ∑ k : Fin m,
          ((Real.exp (lam * E.τ k) / (1 - Real.exp (lam * E.σ) * essSupNorm E.a (Ici t₀)) -
            1 / (1 - Real.exp (lam * σMin) * essSupNorm E.a (Ici t₀))) / lam) *
            essSupNorm (E.b k) (Ici t₀) *
            sSup ((fun u => |φ u|) '' Icc (t₀ - E.τ k) t₀)) +
      M₀ / (lam * (1 - essSupNorm E.a (Ici t₀))) * essSupNorm f (Icc t₀ t) := by
  have hg_le : ∀ τ ≥ t₀, E.g τ ≤ τ := fun τ hτ => by linarith [(hE.g_bounds τ hτ).1]
  set rPsi : ℝ → ℝ := fun τ => if E.g τ < t₀ then E.a τ * ψ (E.g τ) else 0
  set rPhi : Fin m → ℝ → ℝ := fun k τ => if E.h k τ < t₀ then E.b k τ * φ (E.h k τ) else 0
  have hrep := cauchy_representation hE hD hx hX ht
  have hint_exp_abs : ∀ r : ℝ → ℝ, NullMeasurable r (volume.restrict (Ici t₀)) →
      EssBoundedOn r (Icc t₀ t) →
      |∫ s in t₀..t, X t s * neumannSeries E.a E.g t₀ r s| ≤
        M₀ * ∫ s in t₀..t, Real.exp (-lam * (t - s)) * |neumannSeries E.a E.g t₀ r s| := by
    intro r hrm hrb
    have hi : IntervalIntegrable
        (fun s => M₀ * (Real.exp (-lam * (t - s)) * |neumannSeries E.a E.g t₀ r s|))
        volume t₀ t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
      exact (integrable_exp_mul_abs_neumannSeries hE hlam hrm hrb).const_mul M₀
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le ht
      (Filter.Eventually.of_forall fun s hs => by
        rw [Real.norm_eq_abs, abs_mul]
        calc |X t s| * |neumannSeries E.a E.g t₀ r s|
            ≤ (M₀ * Real.exp (-lam * (t - s))) * |neumannSeries E.a E.g t₀ r s| :=
              mul_le_mul_of_nonneg_right (hX_bdd s hs.1.le t hs.2) (abs_nonneg _)
          _ = M₀ * (Real.exp (-lam * (t - s)) * |neumannSeries E.a E.g t₀ r s|) := by ring) hi
    simpa only [Real.norm_eq_abs, intervalIntegral.integral_const_mul] using hnorm
  have hterm0 : |X t t₀ * φ t₀| ≤ M₀ * Real.exp (-lam * (t - t₀)) * |φ t₀| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hX_bdd t₀ le_rfl t ht) (abs_nonneg _)
  have hterm_f : |∫ s in t₀..t, X t s * neumannSeries E.a E.g t₀ f s| ≤
      M₀ / (lam * (1 - essSupNorm E.a (Ici t₀))) * essSupNorm f (Icc t₀ t) := by
    set C := (1 - essSupNorm E.a (Ici t₀))⁻¹ * essSupNorm f (Icc t₀ t)
    have hC0 : 0 ≤ C := mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hE.norm_a_lt_one).le)
      (essSupNorm_nonneg _ _)
    have h1 := hint_exp_abs f hD.meas_f (hD.locBdd_f t ht)
    have h2 : ∫ s in t₀..t, Real.exp (-lam * (t - s)) * |neumannSeries E.a E.g t₀ f s| ≤
        ∫ s in t₀..t, Real.exp (-lam * (t - s)) * C := by
      refine intervalIntegral.integral_mono_ae_restrict ht
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
          (integrable_exp_mul_abs_neumannSeries hE hlam hD.meas_f (hD.locBdd_f t ht)))
        (Continuous.intervalIntegrable (by fun_prop) t₀ t) ?_
      filter_upwards [ae_summable_and_abs_neumannSeries_le hE.bdd_a hE.norm_a_lt_one hE.qmp_g hg_le
        (hD.locBdd_f t ht)] with s hs
      exact mul_le_mul_of_nonneg_left hs.2 (Real.exp_pos _).le
    have h3 : ∫ s in t₀..t, Real.exp (-lam * (t - s)) * C ≤ C / lam := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral_exp_neg_mul hlam]
      have hsub : Real.exp (-lam * (t - t)) - Real.exp (-lam * (t - t₀)) ≤ 1 := by
        simp only [sub_self, mul_zero, Real.exp_zero]; linarith [Real.exp_pos (-lam * (t - t₀))]
      calc (Real.exp (-lam * (t - t)) - Real.exp (-lam * (t - t₀))) / lam * C
          ≤ (1 / lam) * C := mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hsub hlam.le) hC0
        _ = C / lam := by ring
    calc |∫ s in t₀..t, X t s * neumannSeries E.a E.g t₀ f s|
        ≤ M₀ * (C / lam) := h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) hM₀.le)
      _ = M₀ / (lam * (1 - essSupNorm E.a (Ici t₀))) * essSupNorm f (Icc t₀ t) := by
        simp only [C]; field_simp [(sub_pos.mpr hE.norm_a_lt_one).ne', hlam.ne']
  have hψ_bdd_Icc : EssBoundedOn ψ (Icc (t₀ - E.σ) t₀) := by
    obtain ⟨Cψ, hCψ⟩ := hD.bdd_ψ
    refine essBoundedOn_of_ae_le (C := Cψ) ?_
    have hIco : ∀ᵐ s ∂volume.restrict (Icc (t₀ - E.σ) t₀), s ∈ Ico (t₀ - E.σ) t₀ := by
      rw [← Measure.restrict_congr_set Ico_ae_eq_Icc]; exact ae_restrict_mem measurableSet_Ico
    filter_upwards [hIco] with s hs
    exact hCψ s hs.2
  have hrPsi_meas : NullMeasurable rPsi (volume.restrict (Ici t₀)) :=
    nullMeasurable_ite_lt_const hE.meas_g
      (hE.meas_a.aemeasurable.mul
        (hD.meas_ψ.comp_aemeasurable hE.meas_g.aemeasurable)).nullMeasurable
      measurable_const.nullMeasurable
  have hrPsi_supp : ∀ τ > t₀ + E.σ, rPsi τ = 0 := fun τ hτ => by
    have hge : t₀ ≤ E.g τ := by linarith [(hE.g_bounds τ (by linarith [hE.σ_pos])).2]
    simp [rPsi, not_lt.mpr hge]
  have hrPsi_ae : ∀ᵐ τ ∂volume.restrict (Icc t₀ (t₀ + E.σ)),
      |rPsi τ| ≤ essSupNorm E.a (Ici t₀) * essSupNorm ψ (Icc (t₀ - E.σ) t₀) := by
    have hqmp := hE.qmp_g.mono_left (Measure.absolutelyContinuous_of_le
      (restrict_Icc_le_Ici (a := t₀) (b := t₀ + E.σ)))
    filter_upwards [ae_mono restrict_Icc_le_Ici (ae_abs_le_essSupNorm hE.bdd_a),
      ae_comp_of_qmp hqmp measurableSet_Icc (ae_abs_le_essSupNorm hψ_bdd_Icc),
      ae_restrict_mem measurableSet_Icc] with τ haτ hψg hτ
    simp only [rPsi]
    split_ifs with hlt
    · have hmem : E.g τ ∈ Icc (t₀ - E.σ) t₀ :=
        ⟨by linarith [(hE.g_bounds τ hτ.1).2, hτ.1], hlt.le⟩
      rw [abs_mul]
      exact mul_le_mul haτ (hψg hmem) (abs_nonneg _) (essSupNorm_nonneg _ _)
    · rw [abs_zero]; exact mul_nonneg (essSupNorm_nonneg _ _) (essSupNorm_nonneg _ _)
  have hrPsi_bdd : EssBoundedOn rPsi (Icc t₀ t) := by
    obtain ⟨Cψ, hCψ⟩ := hD.bdd_ψ
    refine essBoundedOn_of_ae_le (C := essSupNorm E.a (Ici t₀) * max Cψ 0) ?_
    filter_upwards [ae_mono restrict_Icc_le_Ici (ae_abs_le_essSupNorm hE.bdd_a)] with τ haτ
    simp only [rPsi]
    split_ifs with hlt
    · rw [abs_mul]
      exact mul_le_mul haτ ((hCψ _ hlt).trans (le_max_left _ _)) (abs_nonneg _)
        (essSupNorm_nonneg _ _)
    · rw [abs_zero]; exact mul_nonneg (essSupNorm_nonneg _ _) (le_max_right _ _)
  have hterm_ψ : |∫ s in t₀..t, X t s * neumannSeries E.a E.g t₀ rPsi s| ≤
      M₀ * Real.exp (-lam * (t - t₀)) *
        (((Real.exp (lam * E.σ) / (1 - Real.exp (lam * E.σ) * essSupNorm E.a (Ici t₀)) -
          1 / (1 - Real.exp (lam * σMin) * essSupNorm E.a (Ici t₀))) / lam) *
          essSupNorm E.a (Ici t₀) * essSupNorm ψ (Icc (t₀ - E.σ) t₀)) := by
    have h1 := hint_exp_abs rPsi hrPsi_meas hrPsi_bdd
    have h2 := neumann_exp_integral_bound hE hlam hE.σ_pos.le hσMin_le hσMin ha
      hrPsi_meas hrPsi_supp (mul_nonneg (essSupNorm_nonneg _ _) (essSupNorm_nonneg _ _))
      hrPsi_ae ht
    calc |∫ s in t₀..t, X t s * neumannSeries E.a E.g t₀ rPsi s|
        ≤ M₀ * ((essSupNorm E.a (Ici t₀) * essSupNorm ψ (Icc (t₀ - E.σ) t₀)) *
            Real.exp (-lam * (t - t₀)) *
            ((Real.exp (lam * E.σ) / (1 - Real.exp (lam * E.σ) * essSupNorm E.a (Ici t₀)) -
              1 / (1 - Real.exp (lam * σMin) * essSupNorm E.a (Ici t₀))) / lam)) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hM₀.le)
      _ = _ := by ring
  have hterm_φ : ∀ k : Fin m,
      |∫ s in t₀..t, X t s * neumannSeries E.a E.g t₀ (rPhi k) s| ≤
      M₀ * Real.exp (-lam * (t - t₀)) *
        (((Real.exp (lam * E.τ k) / (1 - Real.exp (lam * E.σ) * essSupNorm E.a (Ici t₀)) -
          1 / (1 - Real.exp (lam * σMin) * essSupNorm E.a (Ici t₀))) / lam) *
          essSupNorm (E.b k) (Ici t₀) *
          sSup ((fun u => |φ u|) '' Icc (t₀ - E.τ k) t₀)) := fun k => by
    obtain ⟨Cφ, hCφ⟩ := hD.bdd_φ
    have hbdd_img : BddAbove ((fun u => |φ u|) '' Icc (t₀ - E.τ k) t₀) :=
      ⟨Cφ, fun _ ⟨u, hu, heq⟩ => heq ▸ hCφ u hu.2⟩
    have hsSup0 : 0 ≤ sSup ((fun u => |φ u|) '' Icc (t₀ - E.τ k) t₀) :=
      (abs_nonneg (φ t₀)).trans (le_csSup hbdd_img ⟨t₀, ⟨by linarith [hE.τ_pos k], le_rfl⟩, rfl⟩)
    have hrk_meas : NullMeasurable (rPhi k) (volume.restrict (Ici t₀)) :=
      nullMeasurable_ite_lt_const (hE.meas_h k)
        ((hE.meas_b k).aemeasurable.mul
          (hD.meas_φ.comp_aemeasurable (hE.meas_h k).aemeasurable)).nullMeasurable
        measurable_const.nullMeasurable
    have hrk_supp : ∀ τ > t₀ + E.τ k, rPhi k τ = 0 := fun τ hτ => by
      have hge : t₀ ≤ E.h k τ := by linarith [(hE.h_bounds k τ (by linarith [hE.τ_pos k])).2]
      simp [rPhi, not_lt.mpr hge]
    have hrk_ae : ∀ᵐ τ ∂volume.restrict (Icc t₀ (t₀ + E.τ k)),
        |rPhi k τ| ≤ essSupNorm (E.b k) (Ici t₀) *
          sSup ((fun u => |φ u|) '' Icc (t₀ - E.τ k) t₀) := by
      filter_upwards [ae_mono restrict_Icc_le_Ici (ae_abs_le_essSupNorm (hE.bdd_b k)),
        ae_restrict_mem measurableSet_Icc] with τ hbτ hτ
      simp only [rPhi]
      split_ifs with hlt
      · have hmem : E.h k τ ∈ Icc (t₀ - E.τ k) t₀ :=
          ⟨by linarith [(hE.h_bounds k τ hτ.1).2, hτ.1], hlt.le⟩
        rw [abs_mul]
        exact mul_le_mul hbτ (le_csSup hbdd_img ⟨E.h k τ, hmem, rfl⟩)
          (abs_nonneg _) (essSupNorm_nonneg _ _)
      · rw [abs_zero]; exact mul_nonneg (essSupNorm_nonneg _ _) hsSup0
    have hrk_bdd : EssBoundedOn (rPhi k) (Icc t₀ t) := by
      refine essBoundedOn_of_ae_le (C := essSupNorm (E.b k) (Ici t₀) * max Cφ 0) ?_
      filter_upwards [ae_mono restrict_Icc_le_Ici (ae_abs_le_essSupNorm (hE.bdd_b k))] with τ hbτ
      simp only [rPhi]
      split_ifs with hlt
      · rw [abs_mul]
        exact mul_le_mul hbτ ((hCφ _ hlt.le).trans (le_max_left _ _)) (abs_nonneg _)
          (essSupNorm_nonneg _ _)
      · rw [abs_zero]; exact mul_nonneg (essSupNorm_nonneg _ _) (le_max_right _ _)
    have h1 := hint_exp_abs (rPhi k) hrk_meas hrk_bdd
    have h2 := neumann_exp_integral_bound hE hlam (hE.τ_pos k).le hσMin_le hσMin ha
      hrk_meas hrk_supp (mul_nonneg (essSupNorm_nonneg _ _) hsSup0) hrk_ae ht
    calc |∫ s in t₀..t, X t s * neumannSeries E.a E.g t₀ (rPhi k) s|
        ≤ M₀ * ((essSupNorm (E.b k) (Ici t₀) *
              sSup ((fun u => |φ u|) '' Icc (t₀ - E.τ k) t₀)) *
            Real.exp (-lam * (t - t₀)) *
            ((Real.exp (lam * E.τ k) / (1 - Real.exp (lam * E.σ) * essSupNorm E.a (Ici t₀)) -
              1 / (1 - Real.exp (lam * σMin) * essSupNorm E.a (Ici t₀))) / lam)) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hM₀.le)
      _ = _ := by ring
  have hsum_φ :
      |∑ k : Fin m, ∫ s in t₀..t, X t s * neumannSeries E.a E.g t₀ (rPhi k) s| ≤
      M₀ * Real.exp (-lam * (t - t₀)) *
        ∑ k : Fin m,
          ((Real.exp (lam * E.τ k) / (1 - Real.exp (lam * E.σ) * essSupNorm E.a (Ici t₀)) -
            1 / (1 - Real.exp (lam * σMin) * essSupNorm E.a (Ici t₀))) / lam) *
            essSupNorm (E.b k) (Ici t₀) *
            sSup ((fun u => |φ u|) '' Icc (t₀ - E.τ k) t₀) := by
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => hterm_φ k)
  rw [hrep]
  have htri :
      |X t t₀ * φ t₀ + (∫ s in t₀..t, X t s * neumannSeries E.a E.g t₀ f s) +
          (∫ s in t₀..t, X t s * neumannSeries E.a E.g t₀ rPsi s) -
          ∑ k : Fin m, ∫ s in t₀..t, X t s * neumannSeries E.a E.g t₀ (rPhi k) s| ≤
      |X t t₀ * φ t₀| + |∫ s in t₀..t, X t s * neumannSeries E.a E.g t₀ f s| +
        |∫ s in t₀..t, X t s * neumannSeries E.a E.g t₀ rPsi s| +
        |∑ k : Fin m, ∫ s in t₀..t, X t s * neumannSeries E.a E.g t₀ (rPhi k) s| := by
    have h1 := abs_sub (X t t₀ * φ t₀ +
      (∫ s in t₀..t, X t s * neumannSeries E.a E.g t₀ f s) +
      (∫ s in t₀..t, X t s * neumannSeries E.a E.g t₀ rPsi s))
      (∑ k : Fin m, ∫ s in t₀..t, X t s * neumannSeries E.a E.g t₀ (rPhi k) s)
    have h2 := abs_add_le (X t t₀ * φ t₀ +
      (∫ s in t₀..t, X t s * neumannSeries E.a E.g t₀ f s))
      (∫ s in t₀..t, X t s * neumannSeries E.a E.g t₀ rPsi s)
    have h3 := abs_add_le (X t t₀ * φ t₀)
      (∫ s in t₀..t, X t s * neumannSeries E.a E.g t₀ f s)
    linarith
  linarith

/-- Repaired Theorem 1 solution estimate `(3.3)` with a uniform lower neutral delay bound
`σMin ≤ τ - g(τ) ≤ σ` (`σMin ≤ σ`). -/
theorem theorem4_1_repaired_with_min_delay {m : ℕ} {E : NeutralEq m} {t₀ lam α σMin : ℝ}
    {f φ ψ x : ℝ → ℝ}
    (hE : E.Admissible t₀) (hD : InitialData t₀ f φ ψ) (hx : IsSolution E t₀ f φ ψ x)
    (hlam : 0 < lam) (hα : 0 < α)
    (hp : ∀ᵐ t ∂volume.restrict (Ici t₀), α ≤ thm41P E lam t)
    (ha : Real.exp (lam * E.σ) * essSupNorm E.a (Ici t₀) < 1)
    (hM1 : thm41M1 E t₀ lam < 1)
    (hσMin_le : σMin ≤ E.σ) (hσMin : ∀ τ ≥ t₀, σMin ≤ τ - E.g τ)
    {t : ℝ} (ht : t₀ ≤ t) :
    |x t| ≤ thm41M0 E t₀ lam * Real.exp (-lam * (t - t₀)) *
      (|φ t₀| +
        ((Real.exp (lam * E.σ) / (1 - Real.exp (lam * E.σ) * essSupNorm E.a (Ici t₀)) -
          1 / (1 - Real.exp (lam * σMin) * essSupNorm E.a (Ici t₀))) / lam) *
          essSupNorm E.a (Ici t₀) * essSupNorm ψ (Icc (t₀ - E.σ) t₀) +
        ∑ k : Fin m,
          ((Real.exp (lam * E.τ k) / (1 - Real.exp (lam * E.σ) * essSupNorm E.a (Ici t₀)) -
            1 / (1 - Real.exp (lam * σMin) * essSupNorm E.a (Ici t₀))) / lam) *
            essSupNorm (E.b k) (Ici t₀) *
            sSup ((fun u => |φ u|) '' Icc (t₀ - E.τ k) t₀)) +
      thm41M0 E t₀ lam / (lam * (1 - essSupNorm E.a (Ici t₀))) * essSupNorm f (Icc t₀ t) := by
  have hX := isFundamentalFunction_fundamentalFunc hE
  have hM0_pos : 0 < thm41M0 E t₀ lam := by rw [thm41M0_def]; exact inv_pos.mpr (sub_pos.mpr hM1)
  exact abs_sol_le_of_fundamental_exp_bound hE hD hx hX hM0_pos hlam ha
    (fun s hs u hu => theorem4_1_fundamental hE hlam hα hp ha hM1 hX hs hu)
    hσMin_le hσMin ht

/-- Repaired Theorem 1 solution estimate `(3.3)` for general measurable neutral delays
`0 ≤ τ - g(τ) ≤ σ` (setting `σMin = 0`). -/
theorem theorem4_1_repaired {m : ℕ} {E : NeutralEq m} {t₀ lam α : ℝ}
    {f φ ψ x : ℝ → ℝ}
    (hE : E.Admissible t₀) (hD : InitialData t₀ f φ ψ) (hx : IsSolution E t₀ f φ ψ x)
    (hlam : 0 < lam) (hα : 0 < α)
    (hp : ∀ᵐ t ∂volume.restrict (Ici t₀), α ≤ thm41P E lam t)
    (ha : Real.exp (lam * E.σ) * essSupNorm E.a (Ici t₀) < 1)
    (hM1 : thm41M1 E t₀ lam < 1)
    {t : ℝ} (ht : t₀ ≤ t) :
    |x t| ≤ thm41M0 E t₀ lam * Real.exp (-lam * (t - t₀)) *
      (|φ t₀| +
        ((Real.exp (lam * E.σ) / (1 - Real.exp (lam * E.σ) * essSupNorm E.a (Ici t₀)) -
          1 / (1 - essSupNorm E.a (Ici t₀))) / lam) *
          essSupNorm E.a (Ici t₀) * essSupNorm ψ (Icc (t₀ - E.σ) t₀) +
        ∑ k : Fin m,
          ((Real.exp (lam * E.τ k) / (1 - Real.exp (lam * E.σ) * essSupNorm E.a (Ici t₀)) -
            1 / (1 - essSupNorm E.a (Ici t₀))) / lam) *
            essSupNorm (E.b k) (Ici t₀) *
            sSup ((fun u => |φ u|) '' Icc (t₀ - E.τ k) t₀)) +
      thm41M0 E t₀ lam / (lam * (1 - essSupNorm E.a (Ici t₀))) * essSupNorm f (Icc t₀ t) := by
  simpa only [mul_zero, Real.exp_zero, one_mul] using
    theorem4_1_repaired_with_min_delay hE hD hx hlam hα hp ha hM1
      hE.σ_pos.le (fun τ hτ => (hE.g_bounds τ hτ).1) ht

/-- Repaired Theorem 1 solution estimate `(3.3)` for constant neutral delay `g(τ) = τ - σ`:
the initial-function denominator `1 - ‖a‖` of literal `(3.3)` is replaced by
`1 - exp(λ σ) ‖a‖`. -/
theorem theorem4_1_repaired_const_delay {m : ℕ} {E : NeutralEq m} {t₀ lam α : ℝ}
    {f φ ψ x : ℝ → ℝ}
    (hE : E.Admissible t₀) (hD : InitialData t₀ f φ ψ) (hx : IsSolution E t₀ f φ ψ x)
    (hlam : 0 < lam) (hα : 0 < α)
    (hp : ∀ᵐ t ∂volume.restrict (Ici t₀), α ≤ thm41P E lam t)
    (ha : Real.exp (lam * E.σ) * essSupNorm E.a (Ici t₀) < 1)
    (hM1 : thm41M1 E t₀ lam < 1)
    (hg_const : ∀ τ ≥ t₀, E.g τ = τ - E.σ)
    {t : ℝ} (ht : t₀ ≤ t) :
    |x t| ≤ thm41M0 E t₀ lam * Real.exp (-lam * (t - t₀)) *
      (|φ t₀| +
        ((Real.exp (lam * E.σ) - 1) /
          (lam * (1 - Real.exp (lam * E.σ) * essSupNorm E.a (Ici t₀)))) *
          essSupNorm E.a (Ici t₀) * essSupNorm ψ (Icc (t₀ - E.σ) t₀) +
        ∑ k : Fin m,
          ((Real.exp (lam * E.τ k) - 1) /
            (lam * (1 - Real.exp (lam * E.σ) * essSupNorm E.a (Ici t₀)))) *
            essSupNorm (E.b k) (Ici t₀) *
            sSup ((fun u => |φ u|) '' Icc (t₀ - E.τ k) t₀)) +
      thm41M0 E t₀ lam / (lam * (1 - essSupNorm E.a (Ici t₀))) * essSupNorm f (Icc t₀ t) := by
  have hrep := theorem4_1_repaired_with_min_delay hE hD hx hlam hα hp ha hM1
    le_rfl (fun τ hτ => by rw [hg_const τ hτ]; linarith) ht
  have hsimp : ∀ δ : ℝ,
      (Real.exp (lam * δ) / (1 - Real.exp (lam * E.σ) * essSupNorm E.a (Ici t₀)) -
        1 / (1 - Real.exp (lam * E.σ) * essSupNorm E.a (Ici t₀))) / lam =
      (Real.exp (lam * δ) - 1) /
        (lam * (1 - Real.exp (lam * E.σ) * essSupNorm E.a (Ici t₀))) := fun δ => by
    rw [← sub_div, div_div, mul_comm _ lam]
  simpa only [hsimp] using hrep

/-- Bridge from an exponential estimate for the canonical fundamental function `X(t, s)` to
uniform exponential stability of equation `(1.1)` on `[tBase, ∞)`. -/
theorem isUniformlyExpStable_of_fundamental_exp_bound {m : ℕ} {E : NeutralEq m}
    {tBase M₀ lam : ℝ} (hE : E.Admissible tBase) (hM₀ : 0 < M₀) (hlam : 0 < lam)
    (hX : ∀ s ≥ tBase, ∀ t ≥ s, |fundamentalFunc E tBase t s| ≤ M₀ * Real.exp (-lam * (t - s))) :
    IsUniformlyExpStable E tBase := by
  set A := essSupNorm E.a (Ici tBase)
  have hA0 : 0 ≤ A := essSupNorm_nonneg _ _
  have hlam' : ∃ lam' > 0, lam' ≤ lam ∧ Real.exp (lam' * E.σ) * A < 1 := by
    by_cases hAz : A = 0
    · exact ⟨lam, hlam, le_rfl, by simp [hAz]⟩
    · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hAz)
      have hlog : 0 < Real.log (1 / A) :=
        Real.log_pos (by rw [one_lt_div hApos]; exact hE.norm_a_lt_one)
      set lam' := min lam (Real.log (1 / A) / (2 * E.σ))
      have hlam'_pos : 0 < lam' := lt_min hlam (div_pos hlog (by linarith [hE.σ_pos]))
      refine ⟨lam', hlam'_pos, min_le_left _ _, ?_⟩
      have hmul : lam' * E.σ < Real.log (1 / A) := by
        have h1 : lam' * E.σ ≤ (Real.log (1 / A) / (2 * E.σ)) * E.σ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hE.σ_pos.le
        have h2 : (Real.log (1 / A) / (2 * E.σ)) * E.σ = Real.log (1 / A) / 2 := by
          field_simp [hE.σ_pos.ne']
        linarith
      have hexp : Real.exp (lam' * E.σ) < 1 / A := by
        calc Real.exp (lam' * E.σ) < Real.exp (Real.log (1 / A)) := Real.exp_lt_exp.mpr hmul
          _ = 1 / A := Real.exp_log (div_pos one_pos hApos)
      calc Real.exp (lam' * E.σ) * A < (1 / A) * A := mul_lt_mul_of_pos_right hexp hApos
        _ = 1 := one_div_mul_cancel hApos.ne'
  obtain ⟨lam', hlam'_pos, hlam'_le, ha'⟩ := hlam'
  set D := lam' * (1 - Real.exp (lam' * E.σ) * A)
  have hD_pos : 0 < D := mul_pos hlam'_pos (sub_pos.mpr ha')
  set M := M₀ * (1 + (Real.exp (lam' * E.σ) / D) * A +
    ∑ k : Fin m, (Real.exp (lam' * E.τ k) / D) * essSupNorm (E.b k) (Ici tBase))
  have hM_pos : 0 < M := by
    have hsum0 : 0 ≤ ∑ k : Fin m,
        (Real.exp (lam' * E.τ k) / D) * essSupNorm (E.b k) (Ici tBase) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (div_nonneg (Real.exp_pos _).le hD_pos.le)
        (essSupNorm_nonneg _ _)
    have hterm0 : 0 ≤ (Real.exp (lam' * E.σ) / D) * A :=
      mul_nonneg (div_nonneg (Real.exp_pos _).le hD_pos.le) hA0
    exact mul_pos hM₀ (by linarith)
  rw [isUniformlyExpStable_iff]
  refine ⟨M, hM_pos, lam', hlam'_pos, fun t₀ ht₀ φ ψ hData x hx t ht => ?_⟩
  have hE₀ : E.Admissible t₀ := hE.mono ht₀
  have hA₀_le : essSupNorm E.a (Ici t₀) ≤ A :=
    essSupNorm_mono_set (Ici_subset_Ici.mpr ht₀) hE.bdd_a
  have hBk_le : ∀ k : Fin m, essSupNorm (E.b k) (Ici t₀) ≤ essSupNorm (E.b k) (Ici tBase) :=
    fun k => essSupNorm_mono_set (Ici_subset_Ici.mpr ht₀) (hE.bdd_b k)
  have ha₀' : Real.exp (lam' * E.σ) * essSupNorm E.a (Ici t₀) < 1 :=
    (mul_le_mul_of_nonneg_left hA₀_le (Real.exp_pos _).le).trans_lt ha'
  have hX₀ : IsFundamentalFunction E t₀ (fundamentalFunc E tBase) := by
    rw [isFundamentalFunction_iff]
    intro s hs
    exact (isFundamentalFunction_iff _ _ _).mp (isFundamentalFunction_fundamentalFunc hE) s
      (ht₀.trans hs)
  have hX₀_bdd : ∀ s ≥ t₀, ∀ u ≥ s,
      |fundamentalFunc E tBase u s| ≤ M₀ * Real.exp (-lam' * (u - s)) := fun s hs u hu => by
    refine (hX s (ht₀.trans hs) u hu).trans (mul_le_mul_of_nonneg_left ?_ hM₀.le)
    exact Real.exp_le_exp.mpr (by nlinarith [sub_nonneg.mpr hu])
  have hrep := abs_sol_le_of_fundamental_exp_bound hE₀ hData hx hX₀ hM₀ hlam'_pos ha₀' hX₀_bdd
    hE.σ_pos.le (fun τ hτ => (hE₀.g_bounds τ hτ).1) ht
  simp only [mul_zero, Real.exp_zero, one_mul, essSupNorm_zero, mul_zero, add_zero] at hrep
  set S_init := sSup ((fun s => |φ s| + |ψ s|) '' Iic t₀)
  have hbdd_init : BddAbove ((fun s => |φ s| + |ψ s|) '' Iic t₀) := by
    obtain ⟨Cφ, hCφ⟩ := hData.bdd_φ
    obtain ⟨Cψ, hCψ⟩ := hData.bdd_ψ
    refine ⟨Cφ + max Cψ |ψ t₀|, fun _ ⟨s, hs, heq⟩ => ?_⟩
    rw [← heq]
    have hψs : |ψ s| ≤ max Cψ |ψ t₀| := by
      rcases eq_or_lt_of_le hs with rfl | hlt
      · exact le_max_right _ _
      · exact (hCψ s hlt).trans (le_max_left _ _)
    exact add_le_add (hCφ s hs) hψs
  have hS0 : 0 ≤ S_init :=
    (add_nonneg (abs_nonneg (φ t₀)) (abs_nonneg (ψ t₀))).trans
      (le_csSup hbdd_init ⟨t₀, le_rfl, rfl⟩)
  have hφ0_le : |φ t₀| ≤ S_init :=
    (le_add_of_nonneg_right (abs_nonneg (ψ t₀))).trans (le_csSup hbdd_init ⟨t₀, le_rfl, rfl⟩)
  have hψ_le : essSupNorm ψ (Icc (t₀ - E.σ) t₀) ≤ S_init := by
    refine essSupNorm_le_of_ae_le hS0 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (le_add_of_nonneg_left (abs_nonneg (φ s))).trans
      (le_csSup hbdd_init ⟨s, hs.2, rfl⟩)
  have hφk_le : ∀ k : Fin m, sSup ((fun u => |φ u|) '' Icc (t₀ - E.τ k) t₀) ≤ S_init := fun k => by
    refine csSup_le ⟨|φ t₀|, t₀, ⟨by linarith [hE.τ_pos k], le_rfl⟩, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    exact (le_add_of_nonneg_right (abs_nonneg (ψ u))).trans
      (le_csSup hbdd_init ⟨u, hu.2, rfl⟩)
  have hfac_le : ∀ δ : ℝ,
      (Real.exp (lam' * δ) / (1 - Real.exp (lam' * E.σ) * essSupNorm E.a (Ici t₀)) -
        1 / (1 - essSupNorm E.a (Ici t₀))) / lam' ≤
      Real.exp (lam' * δ) / D := fun δ => by
    have h1 : 0 ≤ 1 / (1 - essSupNorm E.a (Ici t₀)) :=
      div_nonneg zero_le_one (sub_pos.mpr hE₀.norm_a_lt_one).le
    have h2 : Real.exp (lam' * δ) / (1 - Real.exp (lam' * E.σ) * essSupNorm E.a (Ici t₀)) ≤
        Real.exp (lam' * δ) / (1 - Real.exp (lam' * E.σ) * A) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le (sub_pos.mpr ha')
        (sub_le_sub_left (mul_le_mul_of_nonneg_left hA₀_le (Real.exp_pos _).le) 1)
    calc (Real.exp (lam' * δ) / (1 - Real.exp (lam' * E.σ) * essSupNorm E.a (Ici t₀)) -
            1 / (1 - essSupNorm E.a (Ici t₀))) / lam'
        ≤ (Real.exp (lam' * δ) / (1 - Real.exp (lam' * E.σ) * A)) / lam' :=
          div_le_div_of_nonneg_right (by linarith) hlam'_pos.le
      _ = Real.exp (lam' * δ) / D := by rw [div_div, mul_comm _ lam']
  have hpsi_bound :
      ((Real.exp (lam' * E.σ) / (1 - Real.exp (lam' * E.σ) * essSupNorm E.a (Ici t₀)) -
        1 / (1 - essSupNorm E.a (Ici t₀))) / lam') *
        essSupNorm E.a (Ici t₀) * essSupNorm ψ (Icc (t₀ - E.σ) t₀) ≤
      (Real.exp (lam' * E.σ) / D) * A * S_init := by
    have h1 : ((Real.exp (lam' * E.σ) / (1 - Real.exp (lam' * E.σ) * essSupNorm E.a (Ici t₀)) -
        1 / (1 - essSupNorm E.a (Ici t₀))) / lam') * essSupNorm E.a (Ici t₀) ≤
        (Real.exp (lam' * E.σ) / D) * A :=
      mul_le_mul (hfac_le E.σ) hA₀_le (essSupNorm_nonneg _ _)
        (div_nonneg (Real.exp_pos _).le hD_pos.le)
    exact mul_le_mul h1 hψ_le (essSupNorm_nonneg _ _)
      (mul_nonneg (div_nonneg (Real.exp_pos _).le hD_pos.le) hA0)
  have hphi_bound : ∀ k : Fin m,
      ((Real.exp (lam' * E.τ k) / (1 - Real.exp (lam' * E.σ) * essSupNorm E.a (Ici t₀)) -
        1 / (1 - essSupNorm E.a (Ici t₀))) / lam') *
        essSupNorm (E.b k) (Ici t₀) *
        sSup ((fun u => |φ u|) '' Icc (t₀ - E.τ k) t₀) ≤
      (Real.exp (lam' * E.τ k) / D) * essSupNorm (E.b k) (Ici tBase) * S_init := fun k => by
    have hsSup0 : 0 ≤ sSup ((fun u => |φ u|) '' Icc (t₀ - E.τ k) t₀) := by
      obtain ⟨Cφ, hCφ⟩ := hData.bdd_φ
      exact (abs_nonneg (φ t₀)).trans (le_csSup ⟨Cφ, fun _ ⟨u, hu, heq⟩ => heq ▸ hCφ u hu.2⟩
        ⟨t₀, ⟨by linarith [hE.τ_pos k], le_rfl⟩, rfl⟩)
    have h1 : ((Real.exp (lam' * E.τ k) / (1 - Real.exp (lam' * E.σ) * essSupNorm E.a (Ici t₀)) -
        1 / (1 - essSupNorm E.a (Ici t₀))) / lam') * essSupNorm (E.b k) (Ici t₀) ≤
        (Real.exp (lam' * E.τ k) / D) * essSupNorm (E.b k) (Ici tBase) :=
      mul_le_mul (hfac_le (E.τ k)) (hBk_le k) (essSupNorm_nonneg _ _)
        (div_nonneg (Real.exp_pos _).le hD_pos.le)
    exact mul_le_mul h1 (hφk_le k) hsSup0
      (mul_nonneg (div_nonneg (Real.exp_pos _).le hD_pos.le) (essSupNorm_nonneg _ _))
  have hinner :
      |φ t₀| +
        ((Real.exp (lam' * E.σ) / (1 - Real.exp (lam' * E.σ) * essSupNorm E.a (Ici t₀)) -
          1 / (1 - essSupNorm E.a (Ici t₀))) / lam') *
          essSupNorm E.a (Ici t₀) * essSupNorm ψ (Icc (t₀ - E.σ) t₀) +
        ∑ k : Fin m,
          ((Real.exp (lam' * E.τ k) / (1 - Real.exp (lam' * E.σ) * essSupNorm E.a (Ici t₀)) -
            1 / (1 - essSupNorm E.a (Ici t₀))) / lam') *
            essSupNorm (E.b k) (Ici t₀) *
            sSup ((fun u => |φ u|) '' Icc (t₀ - E.τ k) t₀) ≤
      (1 + (Real.exp (lam' * E.σ) / D) * A +
        ∑ k : Fin m, (Real.exp (lam' * E.τ k) / D) * essSupNorm (E.b k) (Ici tBase)) * S_init := by
    have hsum_le := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hphi_bound k
    rw [← Finset.sum_mul] at hsum_le
    linarith
  calc |x t|
      ≤ M₀ * Real.exp (-lam' * (t - t₀)) *
          ((1 + (Real.exp (lam' * E.σ) / D) * A +
            ∑ k : Fin m, (Real.exp (lam' * E.τ k) / D) * essSupNorm (E.b k) (Ici tBase)) *
            S_init) :=
        hrep.trans (mul_le_mul_of_nonneg_left hinner (mul_nonneg hM₀.le (Real.exp_pos _).le))
    _ = M * Real.exp (-lam' * (t - t₀)) * S_init := by simp only [M]; ring

/-! ### Theorem 2 and Corollaries 1–2: Uniform exponential stability tests -/

/-- Theorem 2: if `∑_{k=1}^m b_k(t) ≥ α > 0` for `t ≥ t₀` and `thm42Test E t₀ < 1`, then
equation `(1.1)` is uniformly exponentially stable on `[t₀, ∞)`. -/
theorem theorem4_2 {m : ℕ} {E : NeutralEq m} {t₀ α : ℝ}
    (hE : E.Admissible t₀) (hα : 0 < α)
    (hb : ∀ t ≥ t₀, α ≤ E.totalB t)
    (htest : thm42Test E t₀ < 1) :
    IsUniformlyExpStable E t₀ := by
  set A := essSupNorm E.a (Ici t₀)
  set B : Fin m → ℝ := fun k => essSupNorm (E.b k) (Ici t₀)
  set Qa := essSupNorm (fun t => E.a t / E.totalB t) (Ici t₀)
  set Qb : Fin m → ℝ := fun k => essSupNorm (fun t => E.b k t / E.totalB t) (Ici t₀)
  let δ : ℝ → ℝ := fun lam =>
    (∑ k : Fin m, (Real.exp (lam * E.τ k) - 1) * B k) + lam * A * Real.exp (lam * E.σ) + lam
  let U : ℝ → ℝ := fun lam =>
    ((lam + (∑ k : Fin m, Real.exp (lam * E.τ k) * B k) +
        lam * Real.exp (lam * E.σ) * A) /
      (1 - Real.exp (lam * E.σ) * A)) *
    ((1 - δ lam / α)⁻¹ *
      (Qa * (1 + lam * E.σ) * Real.exp (lam * E.σ) +
        ∑ k : Fin m, Qb k * Real.exp (lam * E.τ k) * E.τ k))
  have hδ0 : δ 0 = 0 := by simp [δ]
  have hU0 : U 0 = thm42Test E t₀ := by
    rw [thm42Test_def]
    simp only [U, hδ0, zero_div, sub_zero, inv_one, one_mul, zero_mul, Real.exp_zero, zero_add,
      add_zero, mul_one, A, B, Qa, Qb]
    congr 2
    exact Finset.sum_congr rfl fun k _ => by ring
  have hδ_cont : ContinuousAt δ 0 := (show Continuous δ by fun_prop).continuousAt
  have ha_cont : ContinuousAt (fun lam => Real.exp (lam * E.σ) * A) 0 :=
    (show Continuous (fun lam => Real.exp (lam * E.σ) * A) by fun_prop).continuousAt
  have hU_cont : ContinuousAt U 0 := by
    have hnum_cont : ContinuousAt
        (fun lam => lam + (∑ k : Fin m, Real.exp (lam * E.τ k) * B k) +
          lam * Real.exp (lam * E.σ) * A) 0 :=
      (show Continuous (fun lam => lam + (∑ k : Fin m, Real.exp (lam * E.τ k) * B k) +
        lam * Real.exp (lam * E.σ) * A) by fun_prop).continuousAt
    have hden_cont : ContinuousAt (fun lam => 1 - Real.exp (lam * E.σ) * A) 0 :=
      continuousAt_const.sub ha_cont
    have hden_ne : 1 - Real.exp (0 * E.σ) * A ≠ 0 := by
      simp only [zero_mul, Real.exp_zero, one_mul]
      exact (sub_pos.mpr hE.norm_a_lt_one).ne'
    have hinv_cont : ContinuousAt (fun lam => (1 - δ lam / α)⁻¹) 0 :=
      (continuousAt_const.sub (hδ_cont.div_const α)).inv₀ (by simp [hδ0])
    have hsum_cont : ContinuousAt
        (fun lam => Qa * (1 + lam * E.σ) * Real.exp (lam * E.σ) +
          ∑ k : Fin m, Qb k * Real.exp (lam * E.τ k) * E.τ k) 0 :=
      (show Continuous (fun lam => Qa * (1 + lam * E.σ) * Real.exp (lam * E.σ) +
        ∑ k : Fin m, Qb k * Real.exp (lam * E.τ k) * E.τ k) by fun_prop).continuousAt
    exact (hnum_cont.div hden_cont hden_ne).mul (hinv_cont.mul hsum_cont)
  have hev1 : ∀ᶠ lam in 𝓝 (0 : ℝ), δ lam < α / 2 :=
    hδ_cont.eventually (Iio_mem_nhds (by rw [hδ0]; linarith))
  have hev2 : ∀ᶠ lam in 𝓝 (0 : ℝ), Real.exp (lam * E.σ) * A < 1 :=
    ha_cont.eventually (Iio_mem_nhds (by simpa using hE.norm_a_lt_one))
  have hev3 : ∀ᶠ lam in 𝓝 (0 : ℝ), U lam < 1 :=
    hU_cont.eventually (Iio_mem_nhds (by rwa [hU0]))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp ((hev1.and hev2).and hev3)
  let lam := ε / 2
  have hlam : 0 < lam := by dsimp only [lam]; linarith
  have hmem : dist lam 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hlam]; dsimp only [lam]; linarith
  obtain ⟨⟨hδ_lt, ha_lt⟩, hU_lt⟩ := hball hmem
  have hae_b : ∀ᵐ t ∂volume.restrict (Ici t₀), ∀ k : Fin m, |E.b k t| ≤ B k :=
    ae_all_iff.mpr fun k => ae_abs_le_essSupNorm (hE.bdd_b k)
  have hp_ratio : ∀ᵐ t ∂volume.restrict (Ici t₀),
      E.totalB t * (1 - δ lam / α) ≤ thm41P E lam t := by
    filter_upwards [ae_abs_le_essSupNorm hE.bdd_a, hae_b,
      ae_restrict_mem measurableSet_Ici] with t hat hbt ht
    have hdiff : thm41P E lam t - E.totalB t =
        (∑ k : Fin m, (Real.exp (lam * (t - E.h k t)) - 1) * E.b k t) +
          lam * E.a t * Real.exp (lam * (t - E.g t)) - lam := by
      rw [thm41P_apply, NeutralEq.totalB_apply]
      have hsum : ∑ k : Fin m, (Real.exp (lam * (t - E.h k t)) - 1) * E.b k t =
          (∑ k : Fin m, Real.exp (lam * (t - E.h k t)) * E.b k t) - ∑ k : Fin m, E.b k t := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      linarith
    have hsum_abs : |∑ k : Fin m, (Real.exp (lam * (t - E.h k t)) - 1) * E.b k t| ≤
        ∑ k : Fin m, (Real.exp (lam * E.τ k) - 1) * B k := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      have h0 : 0 ≤ Real.exp (lam * (t - E.h k t)) - 1 :=
        sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hlam.le (hE.h_bounds k t ht).1))
      have h1 : Real.exp (lam * (t - E.h k t)) - 1 ≤ Real.exp (lam * E.τ k) - 1 :=
        sub_le_sub_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hE.h_bounds k t ht).2 hlam.le)) 1
      rw [abs_mul, abs_of_nonneg h0]
      exact mul_le_mul h1 (hbt k) (abs_nonneg _) (h0.trans h1)
    have ha_abs : |lam * E.a t * Real.exp (lam * (t - E.g t))| ≤
        lam * A * Real.exp (lam * E.σ) := by
      rw [abs_mul, abs_mul, abs_of_pos hlam, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (lam * (t - E.g t)) ≤ Real.exp (lam * E.σ) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hE.g_bounds t ht).2 hlam.le)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hat hlam.le) hexp
        (Real.exp_pos _).le (mul_nonneg hlam.le (essSupNorm_nonneg _ _))
    have hlow : E.totalB t - δ lam ≤ thm41P E lam t := by
      have h1 := neg_abs_le (∑ k : Fin m, (Real.exp (lam * (t - E.h k t)) - 1) * E.b k t)
      have h2 := neg_abs_le (lam * E.a t * Real.exp (lam * (t - E.g t)))
      simp only [δ]; linarith
    have hδ_nonneg : 0 ≤ δ lam := by
      have h1 : 0 ≤ ∑ k : Fin m, (Real.exp (lam * E.τ k) - 1) * B k :=
        Finset.sum_nonneg fun k _ => mul_nonneg
          (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hlam.le (hE.τ_pos k).le)))
          (essSupNorm_nonneg _ _)
      have h2 : 0 ≤ lam * A * Real.exp (lam * E.σ) :=
        mul_nonneg (mul_nonneg hlam.le (essSupNorm_nonneg _ _)) (Real.exp_pos _).le
      simp only [δ]; linarith
    have hdiv_le : δ lam / E.totalB t ≤ δ lam / α :=
      div_le_div_of_nonneg_left hδ_nonneg hα (hb t ht)
    have hbt_pos : 0 < E.totalB t := hα.trans_le (hb t ht)
    have hprod : E.totalB t * (1 - δ lam / α) ≤ E.totalB t - δ lam := by
      have hmul := mul_le_mul_of_nonneg_left hdiv_le hbt_pos.le
      rw [mul_div_cancel₀ _ hbt_pos.ne'] at hmul
      linarith
    exact hprod.trans hlow
  have h1m_pos : 0 < 1 - δ lam / α := by
    rw [sub_pos, div_lt_one hα]; linarith
  have hp_lb : ∀ᵐ t ∂volume.restrict (Ici t₀), α / 2 ≤ thm41P E lam t := by
    filter_upwards [hp_ratio, ae_restrict_mem measurableSet_Ici] with t hpt ht
    have h1 : α * (1 - δ lam / α) ≤ E.totalB t * (1 - δ lam / α) :=
      mul_le_mul_of_nonneg_right (hb t ht) h1m_pos.le
    have h2 : α * (1 - δ lam / α) = α - δ lam := by field_simp [hα.ne']
    linarith
  have hQa_bdd : EssBoundedOn (fun t => E.a t / E.totalB t) (Ici t₀) := by
    refine essBoundedOn_of_ae_le (C := A / α) ?_
    filter_upwards [ae_abs_le_essSupNorm hE.bdd_a, ae_restrict_mem measurableSet_Ici] with t hat ht
    rw [abs_div, abs_of_pos (hα.trans_le (hb t ht))]
    exact div_le_div₀ (essSupNorm_nonneg _ _) hat hα (hb t ht)
  have hQb_bdd : ∀ k : Fin m, EssBoundedOn (fun t => E.b k t / E.totalB t) (Ici t₀) := fun k => by
    refine essBoundedOn_of_ae_le (C := B k / α) ?_
    filter_upwards [ae_abs_le_essSupNorm (hE.bdd_b k),
      ae_restrict_mem measurableSet_Ici] with t hbt ht
    rw [abs_div, abs_of_pos (hα.trans_le (hb t ht))]
    exact div_le_div₀ (essSupNorm_nonneg _ _) hbt hα (hb t ht)
  have hQa_le : essSupNorm (fun t => E.a t / thm41P E lam t) (Ici t₀) ≤
      (1 - δ lam / α)⁻¹ * Qa := by
    refine essSupNorm_le_of_ae_le
      (mul_nonneg (inv_nonneg.mpr h1m_pos.le) (essSupNorm_nonneg _ _)) ?_
    filter_upwards [ae_abs_le_essSupNorm hQa_bdd, hp_ratio,
      ae_restrict_mem measurableSet_Ici] with t ht hpr hmem
    have hbt_pos : 0 < E.totalB t := hα.trans_le (hb t hmem)
    have hp_pos : 0 < thm41P E lam t := lt_of_lt_of_le (mul_pos hbt_pos h1m_pos) hpr
    rw [abs_div, abs_of_pos hp_pos]
    rw [abs_div, abs_of_pos hbt_pos] at ht
    calc |E.a t| / thm41P E lam t
        ≤ |E.a t| / (E.totalB t * (1 - δ lam / α)) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hbt_pos h1m_pos) hpr
      _ = (1 - δ lam / α)⁻¹ * (|E.a t| / E.totalB t) := by
          field_simp [hbt_pos.ne', h1m_pos.ne']
      _ ≤ (1 - δ lam / α)⁻¹ * Qa := mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr h1m_pos.le)
  have hQb_le : ∀ k : Fin m, essSupNorm (fun t => E.b k t / thm41P E lam t) (Ici t₀) ≤
      (1 - δ lam / α)⁻¹ * Qb k := fun k => by
    refine essSupNorm_le_of_ae_le
      (mul_nonneg (inv_nonneg.mpr h1m_pos.le) (essSupNorm_nonneg _ _)) ?_
    filter_upwards [ae_abs_le_essSupNorm (hQb_bdd k), hp_ratio,
      ae_restrict_mem measurableSet_Ici] with t ht hpr hmem
    have hbt_pos : 0 < E.totalB t := hα.trans_le (hb t hmem)
    have hp_pos : 0 < thm41P E lam t := lt_of_lt_of_le (mul_pos hbt_pos h1m_pos) hpr
    rw [abs_div, abs_of_pos hp_pos]
    rw [abs_div, abs_of_pos hbt_pos] at ht
    calc |E.b k t| / thm41P E lam t
        ≤ |E.b k t| / (E.totalB t * (1 - δ lam / α)) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hbt_pos h1m_pos) hpr
      _ = (1 - δ lam / α)⁻¹ * (|E.b k t| / E.totalB t) := by
          field_simp [hbt_pos.ne', h1m_pos.ne']
      _ ≤ (1 - δ lam / α)⁻¹ * Qb k := mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr h1m_pos.le)
  have hM1_le : thm41M1 E t₀ lam ≤ U lam := by
    rw [thm41M1_def]
    simp only [U]
    have hpref_nonneg : 0 ≤ (lam + (∑ k : Fin m, Real.exp (lam * E.τ k) * B k) +
        lam * Real.exp (lam * E.σ) * A) / (1 - Real.exp (lam * E.σ) * A) :=
      div_nonneg (add_nonneg (add_nonneg hlam.le (Finset.sum_nonneg fun k _ =>
        mul_nonneg (Real.exp_pos _).le (essSupNorm_nonneg _ _)))
        (mul_nonneg (mul_nonneg hlam.le (Real.exp_pos _).le) (essSupNorm_nonneg _ _)))
        (sub_pos.mpr ha_lt).le
    refine mul_le_mul_of_nonneg_left ?_ hpref_nonneg
    have h1 : essSupNorm (fun t => E.a t / thm41P E lam t) (Ici t₀) *
        (1 + lam * E.σ) * Real.exp (lam * E.σ) ≤
        (1 - δ lam / α)⁻¹ * (Qa * (1 + lam * E.σ) * Real.exp (lam * E.σ)) := by
      have hpos : 0 ≤ (1 + lam * E.σ) * Real.exp (lam * E.σ) := by
        have := mul_nonneg hlam.le hE.σ_pos.le; positivity
      have hmul := mul_le_mul_of_nonneg_right hQa_le hpos
      linarith
    have h2 : ∑ k : Fin m,
        essSupNorm (fun t => E.b k t / thm41P E lam t) (Ici t₀) *
          Real.exp (lam * E.τ k) * E.τ k ≤
        (1 - δ lam / α)⁻¹ * ∑ k : Fin m, Qb k * Real.exp (lam * E.τ k) * E.τ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hpos : 0 ≤ Real.exp (lam * E.τ k) * E.τ k :=
        mul_nonneg (Real.exp_pos _).le (hE.τ_pos k).le
      have hmul := mul_le_mul_of_nonneg_right (hQb_le k) hpos
      linarith
    linarith
  have hM1_lt : thm41M1 E t₀ lam < 1 := hM1_le.trans_lt hU_lt
  have hM0_pos : 0 < thm41M0 E t₀ lam := by rw [thm41M0_def]; exact inv_pos.mpr (sub_pos.mpr hM1_lt)
  exact isUniformlyExpStable_of_fundamental_exp_bound hE hM0_pos hlam
    (fun s hs t ht => theorem4_1_fundamental hE hlam (by linarith) hp_lb ha_lt hM1_lt
      (isFundamentalFunction_fundamentalFunc hE) hs ht)

/-- Corollary 1: for constant positive delay coefficients `b_k > 0`, if `‖a‖_[t₀,∞) < 1/2` and
`∑_{k=1}^m b_k τ_k < 1 - 2 ‖a‖_[t₀,∞)`, then equation `(1.1)` is uniformly exponentially stable
on `[t₀, ∞)`. -/
theorem corollary4_1 {m : ℕ} (hm : 0 < m) {E : NeutralEq m} {t₀ : ℝ} {b : Fin m → ℝ}
    (hE : E.Admissible t₀) (hb_pos : ∀ k, 0 < b k) (hb_eq : ∀ k t, E.b k t = b k)
    (ha : essSupNorm E.a (Ici t₀) < 1 / 2)
    (hsum : ∑ k : Fin m, b k * E.τ k < 1 - 2 * essSupNorm E.a (Ici t₀)) :
    IsUniformlyExpStable E t₀ := by
  set B := ∑ k : Fin m, b k
  have hB_pos : 0 < B :=
    Finset.sum_pos (fun k _ => hb_pos k) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have htot : ∀ t : ℝ, E.totalB t = B := fun t => by
    rw [NeutralEq.totalB_apply]; exact Finset.sum_congr rfl fun k _ => hb_eq k t
  have hBk : ∀ k : Fin m, essSupNorm (E.b k) (Ici t₀) = b k := fun k => by
    have heq : E.b k = fun _ => b k := funext (hb_eq k)
    rw [heq, essSupNorm_const_Ici, abs_of_pos (hb_pos k)]
  have hQa : essSupNorm (fun t => E.a t / E.totalB t) (Ici t₀) =
      essSupNorm E.a (Ici t₀) / B := by
    have heq : (fun t => E.a t / E.totalB t) = fun t => B⁻¹ * E.a t := by
      ext t; rw [htot t, div_eq_inv_mul]
    rw [heq, essSupNorm_const_mul B⁻¹ hE.bdd_a, abs_of_pos (inv_pos.mpr hB_pos), div_eq_inv_mul]
  have hQb : ∀ k : Fin m, essSupNorm (fun t => E.b k t / E.totalB t) (Ici t₀) = b k / B :=
    fun k => by
      have heq : (fun t => E.b k t / E.totalB t) = fun _ => b k / B := by
        ext t; rw [hb_eq k t, htot t]
      rw [heq, essSupNorm_const_Ici, abs_of_pos (div_pos (hb_pos k) hB_pos)]
  have htest : thm42Test E t₀ < 1 := by
    rw [thm42Test_def]
    simp_rw [hBk, hQa, hQb]
    have hsum_eq : ∑ k : Fin m, E.τ k * (b k / B) = (∑ k : Fin m, b k * E.τ k) / B := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [hsum_eq]
    have h1A_pos : 0 < 1 - essSupNorm E.a (Ici t₀) := by linarith
    have hsimp : (B / (1 - essSupNorm E.a (Ici t₀))) *
        (essSupNorm E.a (Ici t₀) / B + (∑ k : Fin m, b k * E.τ k) / B) =
        (essSupNorm E.a (Ici t₀) + ∑ k : Fin m, b k * E.τ k) /
          (1 - essSupNorm E.a (Ici t₀)) := by
      field_simp [hB_pos.ne', h1A_pos.ne']
    rw [hsimp, div_lt_one h1A_pos]
    linarith
  exact theorem4_2 hE hB_pos (fun t _ => (htot t).ge) htest

/-- Corollary 2: for the single-delay equation `(4.5)` (`m = 1`), if `b(t) ≥ α > 0` for `t ≥ t₀`
and `(‖a/b‖_[t₀,∞) + τ) ‖b‖_[t₀,∞) < 1 - ‖a‖_[t₀,∞)`, then equation `(4.5)` is uniformly
exponentially stable on `[t₀, ∞)`. -/
theorem corollary4_2 {E : NeutralEq 1} {t₀ α : ℝ}
    (hE : E.Admissible t₀) (hα : 0 < α) (hb : ∀ t ≥ t₀, α ≤ E.b 0 t)
    (hcond : (essSupNorm (fun t => E.a t / E.b 0 t) (Ici t₀) + E.τ 0) *
      essSupNorm (E.b 0) (Ici t₀) < 1 - essSupNorm E.a (Ici t₀)) :
    IsUniformlyExpStable E t₀ := by
  have htot : ∀ t : ℝ, E.totalB t = E.b 0 t := fun t => by
    rw [NeutralEq.totalB_apply, Fin.sum_univ_one]
  have hQb : essSupNorm (fun t => E.b 0 t / E.totalB t) (Ici t₀) = 1 := by
    have hae : (fun t => E.b 0 t / E.totalB t) =ᵐ[volume.restrict (Ici t₀)] fun _ => (1 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      rw [htot t, div_self (hα.trans_le (hb t ht)).ne']
    rw [essSupNorm_congr_ae hae, essSupNorm_const_Ici, abs_one]
  have htest : thm42Test E t₀ < 1 := by
    rw [thm42Test_def, Fin.sum_univ_one, Fin.sum_univ_one, hQb, mul_one]
    simp_rw [htot]
    have h1A_pos : 0 < 1 - essSupNorm E.a (Ici t₀) := sub_pos.mpr hE.norm_a_lt_one
    rw [div_mul_eq_mul_div, mul_comm, div_lt_one h1A_pos]
    exact hcond
  exact theorem4_2 hE hα (fun t ht => by rw [htot t]; exact hb t ht) htest

end Papers.arxiv_2012_11491
