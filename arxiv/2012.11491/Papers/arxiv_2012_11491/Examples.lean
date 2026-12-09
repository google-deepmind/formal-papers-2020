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
public import Papers.arxiv_2012_11491.MainTheorems
public import Papers.arxiv_2012_11491.Proposition2

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Examples: Comparison of Stability Tests and Explicit Solution Estimates

This module formalizes Section 4 (Examples 1 and 2, equations `(4.1)`–`(4.5)`) of Berezansky and
Braverman's paper *Solution estimates and stability tests for linear neutral differential
equations* (`arXiv:2012.11491v1`):

- Example 1 (equation `(4.1)`): admissibility, uniform exponential stability
  via Corollary 1, failure of condition `(1.4)` and satisfaction of conditions `(1.5)` and `(1.6)`
  of Proposition 1 (documenting the erratum in Example 1's remark on Proposition 1), and sharp
  comparison with Proposition 2 for `σ < 2.165` versus `σ ≥ 2.2`.
- Example 2 Part (a) (equation `(4.2)`): explicit fundamental function bound
  `|X(t, s)| ≤ 25.61 exp(-0.1 (t - s))` and repaired solution bounds for constant neutral delay
  `σ = 0.5`.
- Example 2 Part (b) (equation `(4.4)`): quasi-measure-preserving variable
  neutral delay `g(t) = t - 2.7 - 0.3 cos t`, admissibility, explicit fundamental function bound
  `|X(t, s)| ≤ 25.5 exp(-0.06 (t - s))`, and repaired solution bounds (both with the minimum delay
  `σMin = 2.4` and the general delay bound).

All results are proved under standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2012_11491

open MeasureTheory Set Filter
open scoped Topology ENNReal

/-! ### Private numerical and measure-theoretic helpers -/

private lemma essSupNorm_const_Ici (c t₀ : ℝ) :
    essSupNorm (fun _ : ℝ => c) (Ici t₀) = |c| :=
  essSupNorm_const c (by rw [Real.volume_Ici]; exact ENNReal.top_ne_zero)

private lemma inv_exp_one_gt : (36787944 / 10 ^ 8 : ℝ) < (Real.exp 1)⁻¹ := by
  have hlt := Real.exp_one_lt_d9
  have hpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  rw [← mul_lt_mul_iff_right₀ hpos, mul_inv_cancel₀ hpos.ne']
  nlinarith

private lemma inv_exp_one_lt : (Real.exp 1)⁻¹ < (36787945 / 10 ^ 8 : ℝ) := by
  have hgt := Real.exp_one_gt_d9
  have hpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  rw [← mul_lt_mul_iff_right₀ hpos, mul_inv_cancel₀ hpos.ne']
  nlinarith

private lemma exp_ge_poly5 {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

private lemma exp_le_poly5 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 100 := by
  have h := Real.exp_bound' h0 h1 (n := 5) (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

private lemma thm41M1_le_of_bounds {E : NeutralEq 1} {lam pLo eLS eLT τHi : ℝ}
    (hlam : 0 < lam) (hpLo : 0 < pLo)
    (ha_eq : E.a = fun _ => 3 / 20) (hb_eq : E.b 0 = fun _ => 1)
    (hσ : 0 ≤ E.σ) (hτ0 : 0 ≤ E.τ 0) (hτHi : E.τ 0 ≤ τHi)
    (hp : ∀ t : ℝ, pLo ≤ thm41P E lam t)
    (heLS : Real.exp (lam * E.σ) ≤ eLS)
    (heLT : Real.exp (lam * E.τ 0) ≤ eLT)
    (hden : 0 < 1 - eLS * (3 / 20)) :
    thm41M1 E 0 lam ≤
      ((lam + eLT + lam * eLS * (3 / 20)) / (1 - eLS * (3 / 20))) *
        (((3 / 20) / pLo) * (1 + lam * E.σ) * eLS + (1 / pLo) * eLT * τHi) := by
  rw [thm41M1_def, Fin.sum_univ_one, Fin.sum_univ_one]
  have hnorm_a : essSupNorm E.a (Ici 0) = 3 / 20 := by
    rw [ha_eq, essSupNorm_const_Ici]; norm_num
  have hnorm_b : essSupNorm (E.b 0) (Ici 0) = 1 := by
    rw [hb_eq, essSupNorm_const_Ici]; norm_num
  have ha_p : essSupNorm (fun t => E.a t / thm41P E lam t) (Ici 0) ≤ (3 / 20) / pLo := by
    refine essSupNorm_le_of_ae_le (by positivity) (Filter.Eventually.of_forall fun t => ?_)
    have hpt : 0 < thm41P E lam t := hpLo.trans_le (hp t)
    rw [ha_eq, abs_div, abs_of_pos hpt, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 20)]
    exact div_le_div_of_nonneg_left (by norm_num) hpLo (hp t)
  have hb_p : essSupNorm (fun t => E.b 0 t / thm41P E lam t) (Ici 0) ≤ 1 / pLo := by
    refine essSupNorm_le_of_ae_le (by positivity) (Filter.Eventually.of_forall fun t => ?_)
    have hpt : 0 < thm41P E lam t := hpLo.trans_le (hp t)
    rw [hb_eq, abs_div, abs_of_pos hpt, abs_one]
    exact div_le_div_of_nonneg_left zero_le_one hpLo (hp t)
  rw [hnorm_a, hnorm_b, mul_one]
  have heLS_pos : 0 < eLS := (Real.exp_pos _).trans_le heLS
  have heLT_pos : 0 < eLT := (Real.exp_pos _).trans_le heLT
  have hfac1 :
      (lam + Real.exp (lam * E.τ 0) + lam * Real.exp (lam * E.σ) * (3 / 20)) /
          (1 - Real.exp (lam * E.σ) * (3 / 20)) ≤
        (lam + eLT + lam * eLS * (3 / 20)) / (1 - eLS * (3 / 20)) := by
    refine div_le_div₀ (by positivity) ?_ hden ?_ <;> nlinarith
  have hfac2_a :
      essSupNorm (fun t => E.a t / thm41P E lam t) (Ici 0) * (1 + lam * E.σ) *
          Real.exp (lam * E.σ) ≤
        ((3 / 20) / pLo) * (1 + lam * E.σ) * eLS :=
    mul_le_mul (mul_le_mul_of_nonneg_right ha_p (by positivity)) heLS
      (Real.exp_pos _).le (by positivity)
  have hfac2_b :
      essSupNorm (fun t => E.b 0 t / thm41P E lam t) (Ici 0) *
          Real.exp (lam * E.τ 0) * E.τ 0 ≤
        (1 / pLo) * eLT * τHi :=
    mul_le_mul (mul_le_mul hb_p heLT (Real.exp_pos _).le (by positivity)) hτHi hτ0 (by positivity)
  have hfac2_nn :
      0 ≤ essSupNorm (fun t => E.a t / thm41P E lam t) (Ici 0) * (1 + lam * E.σ) *
            Real.exp (lam * E.σ) +
          essSupNorm (fun t => E.b 0 t / thm41P E lam t) (Ici 0) *
            Real.exp (lam * E.τ 0) * E.τ 0 := by
    have ha0 := essSupNorm_nonneg (fun t => E.a t / thm41P E lam t) (Ici 0)
    have hb0 := essSupNorm_nonneg (fun t => E.b 0 t / thm41P E lam t) (Ici 0)
    have he1 := (Real.exp_pos (lam * E.σ)).le
    have he2 := (Real.exp_pos (lam * E.τ 0)).le
    have h1s : 0 ≤ 1 + lam * E.σ := by nlinarith
    positivity
  exact mul_le_mul hfac1 (add_le_add hfac2_a hfac2_b) hfac2_nn (by positivity)

/-! ### Section A: Example 1 (equation `(4.1)`) -/

/-- The neutral differential equation `(4.1)` of Example 1:
`x'(t) - (3/20) x'(t - σ) = -x(t - e⁻¹ - (1/10) sin t)`. -/
noncomputable def example51Eq (σ : ℝ) : NeutralEq 1 where
  a := fun _ => 3 / 20
  b := fun _ _ => 1
  g := fun t => t - σ
  h := fun _ t => t - (Real.exp 1)⁻¹ - (1 / 10) * Real.sin t
  σ := σ
  τ := fun _ => (Real.exp 1)⁻¹ + 1 / 10

@[simp]
lemma example51Eq_a (σ : ℝ) : (example51Eq σ).a = fun _ => 3 / 20 := by rfl

@[simp]
lemma example51Eq_b (σ : ℝ) (k : Fin 1) : (example51Eq σ).b k = fun _ => 1 := by rfl

@[simp]
lemma example51Eq_g (σ : ℝ) : (example51Eq σ).g = fun t => t - σ := by rfl

@[simp]
lemma example51Eq_h (σ : ℝ) (k : Fin 1) :
    (example51Eq σ).h k = fun t => t - (Real.exp 1)⁻¹ - (1 / 10) * Real.sin t := by rfl

@[simp]
lemma example51Eq_σ (σ : ℝ) : (example51Eq σ).σ = σ := by rfl

@[simp]
lemma example51Eq_τ (σ : ℝ) (k : Fin 1) : (example51Eq σ).τ k = (Real.exp 1)⁻¹ + 1 / 10 := by rfl

/-- Admissibility of equation `(4.1)` on `[0, ∞)` for every `σ > 0`. -/
theorem example5_1_admissible {σ : ℝ} (hσ : 0 < σ) : (example51Eq σ).Admissible 0 where
  meas_a := measurable_const
  meas_b := fun _ => measurable_const
  meas_g := (measurable_id.sub measurable_const).nullMeasurable
  meas_h := fun _ =>
    ((measurable_id.sub measurable_const).sub
      (measurable_const.mul Real.continuous_sin.measurable)).nullMeasurable
  bdd_a := essBoundedOn_of_ae_le (C := 3 / 20)
    (Filter.Eventually.of_forall fun _ => by simp only [example51Eq_a]; norm_num)
  norm_a_lt_one := by
    rw [example51Eq_a, essSupNorm_const_Ici]; norm_num
  bdd_b := fun _ => essBoundedOn_of_ae_le (C := 1)
    (Filter.Eventually.of_forall fun _ => by simp only [example51Eq_b]; norm_num)
  qmp_g :=
    (measurePreserving_sub_right (volume : Measure ℝ) σ).quasiMeasurePreserving.mono_left
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  σ_pos := hσ
  τ_pos := fun _ => by
    rw [example51Eq_τ]
    linarith [inv_exp_one_gt]
  g_bounds := fun t _ => by
    simp only [example51Eq_g, example51Eq_σ]
    constructor <;> linarith
  h_bounds := fun _ t _ => by
    simp only [example51Eq_h, example51Eq_τ]
    have hinv := inv_exp_one_gt
    constructor <;> linarith [Real.neg_one_le_sin t, Real.sin_le_one t]

/-- Example 1: equation `(4.1)` is uniformly exponentially stable on `[0, ∞)` for every `σ > 0`
by Corollary 1 (`corollary4_1`). -/
theorem example5_1_uniformly_exp_stable {σ : ℝ} (hσ : 0 < σ) :
    IsUniformlyExpStable (example51Eq σ) 0 := by
  refine corollary4_1 (by decide) (b := fun _ => 1) (example5_1_admissible hσ)
    (fun _ => zero_lt_one) (fun _ _ => rfl) ?_ ?_
  · rw [example51Eq_a, essSupNorm_const_Ici]; norm_num
  · rw [Fin.sum_univ_one, example51Eq_τ, example51Eq_a, essSupNorm_const_Ici]
    have hinv := inv_exp_one_lt
    norm_num
    linarith

/-- Example 1: condition `(1.4)` of Proposition 1 fails for equation `(4.1)` because
`‖b‖ · τ = e⁻¹ + 1/10 > e⁻¹`. -/
theorem example5_1_cond51_fails (σ : ℝ) :
    ¬ (essSupNorm ((example51Eq σ).b 0) (Ici 0) * (example51Eq σ).τ 0 ≤ (Real.exp 1)⁻¹) := by
  rw [example51Eq_b, essSupNorm_const_Ici, example51Eq_τ]
  norm_num

/-- Example 1 (erratum on Proposition 1): contrary to the remark in Example 1, condition `(1.5)`
of Proposition 1 holds for equation `(4.1)` for every `σ`. -/
theorem example5_1_cond52_holds (σ : ℝ) :
    let E := example51Eq σ
    let b₁ : ℝ → ℝ := fun t => min (E.b 0 t) ((E.τ 0 * Real.exp 1)⁻¹)
    essSupNorm (fun t => E.a t / b₁ t) (Ici 0) *
      (essSupNorm (E.b 0) (Ici 0) / (1 - essSupNorm E.a (Ici 0))) +
      essSupNorm (fun t => (E.b 0 t - b₁ t) / b₁ t) (Ici 0) < 1 := by
  dsimp only
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hτe : (example51Eq σ).τ 0 * Real.exp 1 = 1 + (1 / 10) * Real.exp 1 := by
    rw [example51Eq_τ, add_mul, inv_mul_cancel₀ he_pos.ne']
  have hτe_gt : 1 < (example51Eq σ).τ 0 * Real.exp 1 := by
    rw [hτe]; linarith [Real.exp_one_gt_d9]
  have hb1_eq :
      (fun t => min ((example51Eq σ).b 0 t) (((example51Eq σ).τ 0 * Real.exp 1)⁻¹)) =
        fun _ => (1 + (1 / 10) * Real.exp 1)⁻¹ := by
    ext t
    rw [example51Eq_b, min_eq_right, hτe]
    exact (inv_lt_one_of_one_lt₀ hτe_gt).le
  have hpos_c : 0 < 1 + (1 / 10) * Real.exp 1 := by positivity
  have hdiv1 :
      (fun t => (example51Eq σ).a t /
          min ((example51Eq σ).b 0 t) (((example51Eq σ).τ 0 * Real.exp 1)⁻¹)) =
        fun _ => (3 / 20) * (1 + (1 / 10) * Real.exp 1) := by
    ext t
    rw [show min ((example51Eq σ).b 0 t) (((example51Eq σ).τ 0 * Real.exp 1)⁻¹) =
      (1 + (1 / 10) * Real.exp 1)⁻¹ from congrFun hb1_eq t, example51Eq_a, div_inv_eq_mul]
  have hdiv2 :
      (fun t => ((example51Eq σ).b 0 t -
          min ((example51Eq σ).b 0 t) (((example51Eq σ).τ 0 * Real.exp 1)⁻¹)) /
          min ((example51Eq σ).b 0 t) (((example51Eq σ).τ 0 * Real.exp 1)⁻¹)) =
        fun _ => (1 / 10) * Real.exp 1 := by
    ext t
    rw [show min ((example51Eq σ).b 0 t) (((example51Eq σ).τ 0 * Real.exp 1)⁻¹) =
      (1 + (1 / 10) * Real.exp 1)⁻¹ from congrFun hb1_eq t, example51Eq_b]
    field_simp [hpos_c.ne']
    ring
  rw [hdiv1, hdiv2, example51Eq_a, example51Eq_b, essSupNorm_const_Ici, essSupNorm_const_Ici,
    essSupNorm_const_Ici, essSupNorm_const_Ici,
    abs_of_pos (by positivity), abs_of_pos (by positivity)]
  have he_lt := Real.exp_one_lt_d9
  norm_num
  linarith

/-- Example 1 (erratum on Proposition 1): contrary to the remark in Example 1, condition `(1.6)`
of Proposition 1 holds for equation `(4.1)` for every `σ`. -/
theorem example5_1_cond53_holds (σ : ℝ) :
    let E := example51Eq σ
    essSupNorm (E.b 0) (Ici 0) *
      (essSupNorm (fun t => E.a t / E.b 0 t) (Ici 0) +
        essSupNorm (fun t => max (t - E.h 0 t -
          (essSupNorm (E.b 0) (Ici 0) * Real.exp 1)⁻¹) 0) (Ici 0)) <
      1 - essSupNorm E.a (Ici 0) := by
  dsimp only
  have hnb : essSupNorm ((example51Eq σ).b 0) (Ici 0) = 1 := by
    rw [example51Eq_b, essSupNorm_const_Ici]; norm_num
  have hna : essSupNorm (example51Eq σ).a (Ici 0) = 3 / 20 := by
    rw [example51Eq_a, essSupNorm_const_Ici]; norm_num
  have hab :
      essSupNorm (fun t => (example51Eq σ).a t / (example51Eq σ).b 0 t) (Ici 0) = 3 / 20 := by
    have hfun : (fun t => (example51Eq σ).a t / (example51Eq σ).b 0 t) = fun _ => 3 / 20 := by
      ext t; simp [example51Eq_a, example51Eq_b]
    rw [hfun, essSupNorm_const_Ici]; norm_num
  have hmax :
      essSupNorm (fun t => max (t - (example51Eq σ).h 0 t -
        (1 * Real.exp 1)⁻¹) 0) (Ici 0) ≤ 1 / 10 := by
    refine essSupNorm_le_of_ae_le (by norm_num) (Filter.Eventually.of_forall fun t => ?_)
    rw [one_mul, example51Eq_h]
    have hsimp : t - (t - (Real.exp 1)⁻¹ - 1 / 10 * Real.sin t) - (Real.exp 1)⁻¹ =
        1 / 10 * Real.sin t := by ring
    rw [hsimp, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [Real.sin_le_one t]) (by norm_num)
  rw [hnb, hna, hab]
  linarith

/-- Example 1: the sufficient stability inequality of Proposition 2 holds for equation `(4.1)`
whenever `σ < 2.165`. -/
theorem example5_1_prop52_holds_of_lt {σ : ℝ} (hσ_lt : σ < 2165 / 1000) :
    (example51Eq σ).τ 0 * 1 +
      (σ * (3 / 20) * 1 ^ 2 * (1 - 3 / 20)) / ((1 - 3 / 20) ^ 2 * 1) < 1 - 3 / 20 := by
  rw [example51Eq_τ]
  have hinv := inv_exp_one_lt
  norm_num
  linarith

/-- Example 1: Proposition 2 directly implies uniform exponential stability of equation `(4.1)`
for `0 < σ < 2.165`. -/
theorem example5_1_stable_of_prop52 {σ : ℝ} (hσ : 0 < σ) (hσ_lt : σ < 2165 / 1000) :
    IsUniformlyExpStable (example51Eq σ) 0 :=
  proposition5_2 (example5_1_admissible hσ)
    (a₀ := 3 / 20) (A₀ := 3 / 20) (b₀ := 1) (B₀ := 1)
    (by norm_num) (fun _ _ => by simp) (by norm_num)
    zero_lt_one (fun _ _ => by simp)
    (example5_1_prop52_holds_of_lt hσ_lt)

/-- Example 1: the sufficient stability inequality of Proposition 2 fails for equation `(4.1)`
whenever `σ ≥ 2.2`. -/
theorem example5_1_prop52_fails_of_ge {σ : ℝ} (hσ : 22 / 10 ≤ σ) :
    ¬ ((example51Eq σ).τ 0 * 1 +
      (σ * (3 / 20) * 1 ^ 2 * (1 - 3 / 20)) / ((1 - 3 / 20) ^ 2 * 1) < 1 - 3 / 20) := by
  rw [example51Eq_τ]
  have hinv := inv_exp_one_gt
  norm_num
  linarith

/-! ### Section B: Example 2 Part (a) (equation `(4.2)`) -/

/-- Equation `(4.2)` of Example 2 Part (a): equation `(4.1)` with constant neutral delay
`σ = 1/2`. -/
noncomputable def example52aEq : NeutralEq 1 := example51Eq (1 / 2)

lemma example52aEq_def : example52aEq = example51Eq (1 / 2) := by rfl

/-- Initial function `φ(t) = cos t` in Example 2 (equations `(4.2)` and `(4.4)`). -/
noncomputable def example52Phi (t : ℝ) : ℝ := Real.cos t

@[simp]
lemma example52Phi_apply (t : ℝ) : example52Phi t = Real.cos t := by rfl

/-- Initial derivative function `ψ(t) = sin(2t) + 2` in Example 2 (equations `(4.2)` and `(4.4)`).
-/
noncomputable def example52Psi (t : ℝ) : ℝ := Real.sin (2 * t) + 2

@[simp]
lemma example52Psi_apply (t : ℝ) : example52Psi t = Real.sin (2 * t) + 2 := by rfl

/-- The initial data `f = 0`, `φ(t) = cos t`, `ψ(t) = sin(2t) + 2` satisfies `InitialData 0`. -/
theorem example5_2_initialData : InitialData 0 0 example52Phi example52Psi where
  meas_f := measurable_const
  locBdd_f := fun _ _ => essBoundedOn_of_ae_le (C := 0)
    (Filter.Eventually.of_forall fun _ => by simp)
  meas_φ := Real.continuous_cos.measurable
  bdd_φ := ⟨1, fun t _ => Real.abs_cos_le_one t⟩
  meas_ψ :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).add
      continuous_const).measurable
  bdd_ψ := ⟨3, fun t _ => by
    rw [example52Psi_apply, abs_le]
    constructor <;> linarith [Real.neg_one_le_sin (2 * t), Real.sin_le_one (2 * t)]⟩

private lemma sSup_abs_example52Phi_le {τ : ℝ} (hτ : 0 ≤ τ) :
    sSup ((fun u => |example52Phi u|) '' Icc (0 - τ) 0) ≤ 1 := by
  refine csSup_le ⟨|example52Phi 0|, 0, ⟨by linarith, le_rfl⟩, rfl⟩ ?_
  rintro _ ⟨u, _, rfl⟩
  exact Real.abs_cos_le_one u

private lemma essSupNorm_example52Psi_half_le :
    essSupNorm example52Psi (Icc (0 - 1 / 2) 0) ≤ 2 := by
  refine essSupNorm_le_of_ae_le (by norm_num) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [example52Psi_apply]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsin_le : Real.sin (2 * t) ≤ 0 :=
    Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.2]) (by linarith [ht.1, hpi])
  have hsin_ge : -1 ≤ Real.sin (2 * t) := Real.neg_one_le_sin (2 * t)
  rw [abs_of_nonneg (by linarith)]
  linarith

private lemma essSupNorm_example52Psi_three_le :
    essSupNorm example52Psi (Icc (0 - 3) 0) ≤ 3 := by
  refine essSupNorm_le_of_ae_le (by norm_num) (Filter.Eventually.of_forall fun t => ?_)
  rw [example52Psi_apply, abs_le]
  constructor <;> linarith [Real.neg_one_le_sin (2 * t), Real.sin_le_one (2 * t)]

private lemma example52_solution_bound {E : NeutralEq 1} {x : ℝ → ℝ}
    {lam α σMin M0Hi eLS eLM eLT psiHi C : ℝ}
    (hE : E.Admissible 0) (hx : IsSolution E 0 0 example52Phi example52Psi x)
    (hlam : 0 < lam) (hα : 0 < α)
    (hp : ∀ t : ℝ, α ≤ thm41P E lam t)
    (ha_eq : E.a = fun _ => 3 / 20) (hb_eq : E.b 0 = fun _ => 1)
    (hM1 : thm41M1 E 0 lam < 1) (hM0 : thm41M0 E 0 lam ≤ M0Hi)
    (hσMin_le : σMin ≤ E.σ) (hσMin : ∀ τ ≥ 0, σMin ≤ τ - E.g τ)
    (heLM : eLM ≤ Real.exp (lam * σMin))
    (heLS : Real.exp (lam * E.σ) ≤ eLS)
    (heLT : Real.exp (lam * E.τ 0) ≤ eLT)
    (hden : 0 < 1 - eLS * (3 / 20))
    (hpsi : essSupNorm example52Psi (Icc (0 - E.σ) 0) ≤ psiHi)
    (hM0Hi_nn : 0 ≤ M0Hi)
    (hC : M0Hi * (1 + ((eLS / (1 - eLS * (3 / 20)) - 1 / (1 - eLM * (3 / 20))) / lam) *
            (3 / 20) * psiHi +
          ((eLT / (1 - eLS * (3 / 20)) - 1 / (1 - eLM * (3 / 20))) / lam)) ≤ C)
    {t : ℝ} (ht : 0 ≤ t) :
    |x t| ≤ C * Real.exp (-lam * t) := by
  have hna : essSupNorm E.a (Ici 0) = 3 / 20 := by
    rw [ha_eq, essSupNorm_const_Ici]; norm_num
  have hnb : essSupNorm (E.b 0) (Ici 0) = 1 := by
    rw [hb_eq, essSupNorm_const_Ici]; norm_num
  have ha : Real.exp (lam * E.σ) * essSupNorm E.a (Ici 0) < 1 := by rw [hna]; nlinarith
  have hbase := theorem4_1_repaired_with_min_delay hE example5_2_initialData hx
    hlam hα (Filter.Eventually.of_forall hp) ha hM1 hσMin_le hσMin ht
  rw [Fin.sum_univ_one, essSupNorm_zero, mul_zero, add_zero, sub_zero, hna, hnb, mul_one] at hbase
  have hphi0 : |example52Phi 0| = 1 := by simp [example52Phi_apply]
  have hphi : sSup ((fun u => |example52Phi u|) '' Icc (0 - E.τ 0) 0) ≤ 1 :=
    sSup_abs_example52Phi_le (hE.τ_pos 0).le
  rw [hphi0] at hbase
  have heLS_pos : 0 < eLS := (Real.exp_pos _).trans_le heLS
  have heLT_pos : 0 < eLT := (Real.exp_pos _).trans_le heLT
  have hden_le : 1 - eLS * (3 / 20) ≤ 1 - Real.exp (lam * E.σ) * (3 / 20) := by nlinarith
  have hσ_exp_le : Real.exp (lam * σMin) ≤ Real.exp (lam * E.σ) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hσMin_le hlam.le)
  have hdenM_pos : 0 < 1 - Real.exp (lam * σMin) * (3 / 20) := by nlinarith
  have hdenM_le : 1 - Real.exp (lam * σMin) * (3 / 20) ≤ 1 - eLM * (3 / 20) := by nlinarith
  have hqM : 1 / (1 - eLM * (3 / 20)) ≤ 1 / (1 - Real.exp (lam * σMin) * (3 / 20)) :=
    div_le_div_of_nonneg_left zero_le_one hdenM_pos hdenM_le
  have hq1 : Real.exp (lam * E.σ) / (1 - Real.exp (lam * E.σ) * (3 / 20)) ≤
      eLS / (1 - eLS * (3 / 20)) :=
    div_le_div₀ heLS_pos.le heLS hden hden_le
  have hq2 : Real.exp (lam * E.τ 0) / (1 - Real.exp (lam * E.σ) * (3 / 20)) ≤
      eLT / (1 - eLS * (3 / 20)) :=
    div_le_div₀ heLT_pos.le heLT hden hden_le
  have hq1_ge : 1 / (1 - Real.exp (lam * σMin) * (3 / 20)) ≤
      Real.exp (lam * E.σ) / (1 - Real.exp (lam * E.σ) * (3 / 20)) :=
    div_le_div₀ (Real.exp_pos _).le (Real.one_le_exp (mul_nonneg hlam.le hE.σ_pos.le))
      (hden.trans_le hden_le) (by nlinarith)
  have hq2_ge : 1 / (1 - Real.exp (lam * σMin) * (3 / 20)) ≤
      Real.exp (lam * E.τ 0) / (1 - Real.exp (lam * E.σ) * (3 / 20)) :=
    div_le_div₀ (Real.exp_pos _).le (Real.one_le_exp (mul_nonneg hlam.le (hE.τ_pos 0).le))
      (hden.trans_le hden_le) (by nlinarith)
  have ht1 :
      (Real.exp (lam * E.σ) / (1 - Real.exp (lam * E.σ) * (3 / 20)) -
          1 / (1 - Real.exp (lam * σMin) * (3 / 20))) / lam ≤
        (eLS / (1 - eLS * (3 / 20)) - 1 / (1 - eLM * (3 / 20))) / lam :=
    div_le_div_of_nonneg_right (by linarith) hlam.le
  have ht2 :
      (Real.exp (lam * E.τ 0) / (1 - Real.exp (lam * E.σ) * (3 / 20)) -
          1 / (1 - Real.exp (lam * σMin) * (3 / 20))) / lam ≤
        (eLT / (1 - eLS * (3 / 20)) - 1 / (1 - eLM * (3 / 20))) / lam :=
    div_le_div_of_nonneg_right (by linarith) hlam.le
  have ht1_nn :
      0 ≤ (Real.exp (lam * E.σ) / (1 - Real.exp (lam * E.σ) * (3 / 20)) -
            1 / (1 - Real.exp (lam * σMin) * (3 / 20))) / lam :=
    div_nonneg (sub_nonneg.mpr hq1_ge) hlam.le
  have ht2_nn :
      0 ≤ (Real.exp (lam * E.τ 0) / (1 - Real.exp (lam * E.σ) * (3 / 20)) -
            1 / (1 - Real.exp (lam * σMin) * (3 / 20))) / lam :=
    div_nonneg (sub_nonneg.mpr hq2_ge) hlam.le
  have hphi_nn : 0 ≤ sSup ((fun u => |example52Phi u|) '' Icc (0 - E.τ 0) 0) :=
    Real.sSup_nonneg (by rintro _ ⟨u, _, rfl⟩; exact abs_nonneg _)
  have hpsi_act_nn : 0 ≤ essSupNorm example52Psi (Icc (0 - E.σ) 0) := essSupNorm_nonneg _ _
  have hbr :
      1 + ((Real.exp (lam * E.σ) / (1 - Real.exp (lam * E.σ) * (3 / 20)) -
              1 / (1 - Real.exp (lam * σMin) * (3 / 20))) / lam) * (3 / 20) *
            essSupNorm example52Psi (Icc (0 - E.σ) 0) +
          ((Real.exp (lam * E.τ 0) / (1 - Real.exp (lam * E.σ) * (3 / 20)) -
              1 / (1 - Real.exp (lam * σMin) * (3 / 20))) / lam) *
            sSup ((fun u => |example52Phi u|) '' Icc (0 - E.τ 0) 0) ≤
        1 + ((eLS / (1 - eLS * (3 / 20)) - 1 / (1 - eLM * (3 / 20))) / lam) * (3 / 20) * psiHi +
          ((eLT / (1 - eLS * (3 / 20)) - 1 / (1 - eLM * (3 / 20))) / lam) := by
    have hA :
        ((Real.exp (lam * E.σ) / (1 - Real.exp (lam * E.σ) * (3 / 20)) -
            1 / (1 - Real.exp (lam * σMin) * (3 / 20))) / lam) * (3 / 20) *
            essSupNorm example52Psi (Icc (0 - E.σ) 0) ≤
          ((eLS / (1 - eLS * (3 / 20)) - 1 / (1 - eLM * (3 / 20))) / lam) * (3 / 20) * psiHi :=
      mul_le_mul (mul_le_mul_of_nonneg_right ht1 (by norm_num : (0 : ℝ) ≤ 3 / 20))
        hpsi hpsi_act_nn (mul_nonneg (ht1_nn.trans ht1) (by norm_num))
    have hB :
        ((Real.exp (lam * E.τ 0) / (1 - Real.exp (lam * E.σ) * (3 / 20)) -
            1 / (1 - Real.exp (lam * σMin) * (3 / 20))) / lam) *
            sSup ((fun u => |example52Phi u|) '' Icc (0 - E.τ 0) 0) ≤
          ((eLT / (1 - eLS * (3 / 20)) - 1 / (1 - eLM * (3 / 20))) / lam) * 1 :=
      mul_le_mul ht2 hphi hphi_nn (ht2_nn.trans ht2)
    linarith
  have hbr_nn :
      0 ≤ 1 + ((Real.exp (lam * E.σ) / (1 - Real.exp (lam * E.σ) * (3 / 20)) -
                1 / (1 - Real.exp (lam * σMin) * (3 / 20))) / lam) * (3 / 20) *
            essSupNorm example52Psi (Icc (0 - E.σ) 0) +
          ((Real.exp (lam * E.τ 0) / (1 - Real.exp (lam * E.σ) * (3 / 20)) -
                1 / (1 - Real.exp (lam * σMin) * (3 / 20))) / lam) *
            sSup ((fun u => |example52Phi u|) '' Icc (0 - E.τ 0) 0) := by
    positivity
  calc |x t|
      ≤ thm41M0 E 0 lam * Real.exp (-lam * t) * _ := hbase
    _ = (thm41M0 E 0 lam * _) * Real.exp (-lam * t) := by ring
    _ ≤ (M0Hi *
          (1 + ((eLS / (1 - eLS * (3 / 20)) - 1 / (1 - eLM * (3 / 20))) / lam) *
                (3 / 20) * psiHi +
              ((eLT / (1 - eLS * (3 / 20)) - 1 / (1 - eLM * (3 / 20))) / lam))) *
          Real.exp (-lam * t) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hM0 hbr hbr_nn hM0Hi_nn) (Real.exp_pos _).le
    _ ≤ C * Real.exp (-lam * t) :=
        mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le

private lemma example52a_exp_bounds :
    (1027149 / 10 ^ 6 : ℝ) ≤ Real.exp ((1 / 10) * ((Real.exp 1)⁻¹ - 1 / 10)) ∧
    (1051271 / 10 ^ 6 : ℝ) ≤ Real.exp (1 / 20) ∧
    Real.exp (1 / 20) ≤ (1051272 / 10 ^ 6 : ℝ) ∧
    Real.exp ((1 / 10) * ((Real.exp 1)⁻¹ + 1 / 10)) ≤ (10478998 / 10 ^ 7 : ℝ) := by
  have hlo := inv_exp_one_gt
  have hhi := inv_exp_one_lt
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (1027149 / 10 ^ 6 : ℝ)
        ≤ 1 + ((1 / 10) * (36787944 / 10 ^ 8 - 1 / 10)) +
            ((1 / 10) * (36787944 / 10 ^ 8 - 1 / 10)) ^ 2 / 2 +
            ((1 / 10) * (36787944 / 10 ^ 8 - 1 / 10)) ^ 3 / 6 +
            ((1 / 10) * (36787944 / 10 ^ 8 - 1 / 10)) ^ 4 / 24 := by norm_num
      _ ≤ Real.exp ((1 / 10) * (36787944 / 10 ^ 8 - 1 / 10)) := exp_ge_poly5 (by norm_num)
      _ ≤ Real.exp ((1 / 10) * ((Real.exp 1)⁻¹ - 1 / 10)) :=
          Real.exp_le_exp.mpr (by linarith)
  · calc (1051271 / 10 ^ 6 : ℝ)
        ≤ 1 + (1 / 20) + (1 / 20 : ℝ) ^ 2 / 2 + (1 / 20 : ℝ) ^ 3 / 6 +
            (1 / 20 : ℝ) ^ 4 / 24 := by norm_num
      _ ≤ Real.exp (1 / 20) := exp_ge_poly5 (by norm_num)
  · calc Real.exp (1 / 20)
        ≤ 1 + (1 / 20) + (1 / 20 : ℝ) ^ 2 / 2 + (1 / 20 : ℝ) ^ 3 / 6 +
            (1 / 20 : ℝ) ^ 4 / 24 + (1 / 20 : ℝ) ^ 5 / 100 :=
          exp_le_poly5 (by norm_num) (by norm_num)
      _ ≤ (1051272 / 10 ^ 6 : ℝ) := by norm_num
  · calc Real.exp ((1 / 10) * ((Real.exp 1)⁻¹ + 1 / 10))
        ≤ Real.exp ((1 / 10) * (36787945 / 10 ^ 8 + 1 / 10)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1 + ((1 / 10) * (36787945 / 10 ^ 8 + 1 / 10)) +
            ((1 / 10) * (36787945 / 10 ^ 8 + 1 / 10)) ^ 2 / 2 +
            ((1 / 10) * (36787945 / 10 ^ 8 + 1 / 10)) ^ 3 / 6 +
            ((1 / 10) * (36787945 / 10 ^ 8 + 1 / 10)) ^ 4 / 24 +
            ((1 / 10) * (36787945 / 10 ^ 8 + 1 / 10)) ^ 5 / 100 :=
          exp_le_poly5 (by norm_num) (by norm_num)
      _ ≤ (10478998 / 10 ^ 7 : ℝ) := by norm_num

private lemma example52a_p_ge (t : ℝ) :
    (942918 / 10 ^ 6 : ℝ) ≤ thm41P example52aEq (1 / 10) t := by
  rw [example52aEq_def, thm41P_apply, Fin.sum_univ_one]
  simp only [example51Eq_h, example51Eq_b, example51Eq_a, example51Eq_g]
  obtain ⟨he1, he2, _, _⟩ := example52a_exp_bounds
  have h2 : Real.exp ((1 / 10) * ((Real.exp 1)⁻¹ - 1 / 10)) ≤
      Real.exp ((1 / 10) * (t - (t - (Real.exp 1)⁻¹ - 1 / 10 * Real.sin t))) :=
    Real.exp_le_exp.mpr (by linarith [Real.neg_one_le_sin t])
  have h3 : (1 / 10 : ℝ) * (t - (t - 1 / 2)) = 1 / 20 := by ring
  rw [h3, mul_one]
  linarith

private lemma example52a_ha :
    Real.exp ((1 / 10) * example52aEq.σ) * essSupNorm example52aEq.a (Ici 0) < 1 := by
  rw [example52aEq_def, example51Eq_σ, example51Eq_a, essSupNorm_const_Ici]
  obtain ⟨_, _, he2, _⟩ := example52a_exp_bounds
  rw [show (1 / 10 : ℝ) * (1 / 2) = 1 / 20 by norm_num]
  norm_num
  linarith

/-- Example 2 Part (a): for `λ = 1/10`, `M₁ < 1` and `M₀ ≤ 25.61`. -/
theorem example5_2a_M0_le :
    thm41M1 example52aEq 0 (1 / 10) < 1 ∧ thm41M0 example52aEq 0 (1 / 10) ≤ 2561 / 100 := by
  obtain ⟨_, _, heLS, heLT⟩ := example52a_exp_bounds
  have hM1_le : thm41M1 example52aEq 0 (1 / 10) ≤ 1 - 100 / 2561 := by
    have h1 := thm41M1_le_of_bounds (E := example52aEq) (lam := 1 / 10)
      (pLo := 942918 / 10 ^ 6) (eLS := 1051272 / 10 ^ 6) (eLT := 10478998 / 10 ^ 7)
      (τHi := 36787945 / 10 ^ 8 + 1 / 10) (by norm_num) (by norm_num)
      rfl rfl (by rw [example52aEq_def, example51Eq_σ]; norm_num)
      (by rw [example52aEq_def, example51Eq_τ]; linarith [inv_exp_one_gt])
      (by rw [example52aEq_def, example51Eq_τ]; linarith [inv_exp_one_lt])
      example52a_p_ge
      (by rw [example52aEq_def, example51Eq_σ, show (1 / 10 : ℝ) * (1 / 2) = 1 / 20 by norm_num];
          exact heLS)
      (by rw [example52aEq_def, example51Eq_τ]; exact heLT)
      (by norm_num)
    rw [example52aEq_def, example51Eq_σ] at h1
    exact h1.trans (by norm_num)
  refine ⟨by linarith, ?_⟩
  rw [thm41M0_def, inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

/-- Example 2 Part (a): exponential estimate `|X(t, s)| ≤ 25.61 exp(-0.1 (t - s))` for the
fundamental function of equation `(4.2)`. -/
theorem example5_2a_fundamental {X : ℝ → ℝ → ℝ}
    (hX : IsFundamentalFunction example52aEq 0 X) {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) :
    |X t s| ≤ (2561 / 100) * Real.exp (-(1 / 10) * (t - s)) := by
  obtain ⟨hM1, hM0⟩ := example5_2a_M0_le
  have hbase := theorem4_1_fundamental (example5_1_admissible (by norm_num))
    (lam := 1 / 10) (α := 942918 / 10 ^ 6) (by norm_num) (by norm_num)
    (Filter.Eventually.of_forall example52a_p_ge) example52a_ha hM1 hX hs ht
  exact hbase.trans (mul_le_mul_of_nonneg_right hM0 (Real.exp_pos _).le)

/-- Example 2 Part (a): repaired solution bound `|x(t)| ≤ 44.9 exp(-0.1 t)` for equation `(4.2)`
using the constant neutral delay `σMin = σ = 1/2`. -/
theorem example5_2a_solution_const_delay {x : ℝ → ℝ}
    (hx : IsSolution example52aEq 0 0 example52Phi example52Psi x) {t : ℝ} (ht : 0 ≤ t) :
    |x t| ≤ (449 / 10) * Real.exp (-(1 / 10) * t) := by
  obtain ⟨hM1, hM0⟩ := example5_2a_M0_le
  obtain ⟨_, heLM, heLS, heLT⟩ := example52a_exp_bounds
  have hadm : example52aEq.Admissible 0 := example5_1_admissible (by norm_num)
  exact example52_solution_bound hadm hx (lam := 1 / 10) (α := 942918 / 10 ^ 6)
    (σMin := 1 / 2) (M0Hi := 2561 / 100) (eLS := 1051272 / 10 ^ 6) (eLM := 1051271 / 10 ^ 6)
    (eLT := 10478998 / 10 ^ 7) (psiHi := 2) (by norm_num) (by norm_num) example52a_p_ge
    rfl rfl hM1 hM0 (by rw [example52aEq_def, example51Eq_σ])
    (fun τ _ => by rw [example52aEq_def, example51Eq_g]; linarith)
    (by rw [show (1 / 10 : ℝ) * (1 / 2) = 1 / 20 by norm_num]; exact heLM)
    (by rw [example52aEq_def, example51Eq_σ, show (1 / 10 : ℝ) * (1 / 2) = 1 / 20 by norm_num];
        exact heLS)
    (by rw [example52aEq_def, example51Eq_τ]; exact heLT)
    (by norm_num) essSupNorm_example52Psi_half_le (by norm_num) (by norm_num) ht

/-- Example 2 Part (a): repaired solution bound `|x(t)| ≤ 48.5 exp(-0.1 t)` for equation `(4.2)`
using the general repaired estimate (`σMin = 0`). -/
theorem example5_2a_solution_general {x : ℝ → ℝ}
    (hx : IsSolution example52aEq 0 0 example52Phi example52Psi x) {t : ℝ} (ht : 0 ≤ t) :
    |x t| ≤ (485 / 10) * Real.exp (-(1 / 10) * t) := by
  obtain ⟨hM1, hM0⟩ := example5_2a_M0_le
  obtain ⟨_, _, heLS, heLT⟩ := example52a_exp_bounds
  have hadm : example52aEq.Admissible 0 := example5_1_admissible (by norm_num)
  exact example52_solution_bound hadm hx (lam := 1 / 10) (α := 942918 / 10 ^ 6)
    (σMin := 0) (M0Hi := 2561 / 100) (eLS := 1051272 / 10 ^ 6) (eLM := 1)
    (eLT := 10478998 / 10 ^ 7) (psiHi := 2) (by norm_num) (by norm_num) example52a_p_ge
    rfl rfl hM1 hM0 (by rw [example52aEq_def, example51Eq_σ]; norm_num)
    (fun τ hτ => (hadm.g_bounds τ hτ).1)
    (by simp)
    (by rw [example52aEq_def, example51Eq_σ, show (1 / 10 : ℝ) * (1 / 2) = 1 / 20 by norm_num];
        exact heLS)
    (by rw [example52aEq_def, example51Eq_τ]; exact heLT)
    (by norm_num) essSupNorm_example52Psi_half_le (by norm_num) (by norm_num) ht

/-! ### Section C: Example 2 Part (b) (equation `(4.4)`) -/

/-- Equation `(4.4)` of Example 2 Part (b) with variable neutral delay
`g(t) = t - 27/10 - (3/10) cos t` (`2.4 ≤ t - g(t) ≤ 3`). -/
noncomputable def example52bEq : NeutralEq 1 where
  a := fun _ => 3 / 20
  b := fun _ _ => 1
  g := fun t => t - 27 / 10 - (3 / 10) * Real.cos t
  h := fun _ t => t - (Real.exp 1)⁻¹ - (1 / 10) * Real.sin t
  σ := 3
  τ := fun _ => (Real.exp 1)⁻¹ + 1 / 10

@[simp]
lemma example52bEq_a : example52bEq.a = fun _ => 3 / 20 := by rfl

@[simp]
lemma example52bEq_b (k : Fin 1) : example52bEq.b k = fun _ => 1 := by rfl

@[simp]
lemma example52bEq_g : example52bEq.g = fun t => t - 27 / 10 - (3 / 10) * Real.cos t := by rfl

@[simp]
lemma example52bEq_h (k : Fin 1) :
    example52bEq.h k = fun t => t - (Real.exp 1)⁻¹ - (1 / 10) * Real.sin t := by rfl

@[simp]
lemma example52bEq_σ : example52bEq.σ = 3 := by rfl

@[simp]
lemma example52bEq_τ (k : Fin 1) : example52bEq.τ k = (Real.exp 1)⁻¹ + 1 / 10 := by rfl

private lemma example52b_g_hasDerivAt (t : ℝ) :
    HasDerivAt example52bEq.g (1 + (3 / 10) * Real.sin t) t := by
  have h1 : HasDerivAt (fun x : ℝ => x - 27 / 10) 1 t := (hasDerivAt_id t).sub_const (27 / 10)
  have h2 : HasDerivAt (fun x : ℝ => (3 / 10) * Real.cos x) ((3 / 10) * (-Real.sin t)) t :=
    (Real.hasDerivAt_cos t).const_mul (3 / 10)
  have h3 := h1.sub h2
  have hfun :
      ((fun x : ℝ => x - 27 / 10) - fun x : ℝ => (3 / 10) * Real.cos x) = example52bEq.g := by
    funext x
    rw [Pi.sub_apply, example52bEq_g]
  rw [hfun] at h3
  have hval : 1 - (3 / 10) * (-Real.sin t) = 1 + (3 / 10) * Real.sin t := by ring
  rwa [hval] at h3

private lemma example52b_g_expand {x y : ℝ} (hxy : x ≤ y) :
    (7 / 10 : ℝ) * (y - x) ≤ example52bEq.g y - example52bEq.g x := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  · have hcont : ContinuousOn example52bEq.g (Icc x y) :=
      fun t _ => (example52b_g_hasDerivAt t).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Ioo x y, HasDerivAt example52bEq.g (1 + (3 / 10) * Real.sin t) t :=
      fun t _ => example52b_g_hasDerivAt t
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope example52bEq.g
      (fun t => 1 + (3 / 10) * Real.sin t) hlt hcont hdiff
    have hge : (7 / 10 : ℝ) ≤ 1 + (3 / 10) * Real.sin c := by linarith [Real.neg_one_le_sin c]
    have hsub : 0 < y - x := sub_pos.mpr hlt
    rw [eq_div_iff hsub.ne'] at hc
    nlinarith

private lemma example52b_g_bijective : Function.Bijective example52bEq.g := by
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := example52b_g_expand hlt.le; linarith
    · have := example52b_g_expand hgt.le; linarith
  · have hcont : ContinuousOn example52bEq.g (Icc (y + 2) (y + 4)) :=
      fun t _ => (example52b_g_hasDerivAt t).continuousAt.continuousWithinAt
    have hlo : example52bEq.g (y + 2) ≤ y := by
      simp only [example52bEq_g]
      linarith [Real.neg_one_le_cos (y + 2)]
    have hhi : y ≤ example52bEq.g (y + 4) := by
      simp only [example52bEq_g]
      linarith [Real.cos_le_one (y + 4)]
    have hmem : y ∈ Icc (example52bEq.g (y + 2)) (example52bEq.g (y + 4)) := ⟨hlo, hhi⟩
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by linarith : y + 2 ≤ y + 4) hcont hmem
    exact ⟨x, hx⟩

private lemma example52b_qmp_g :
    QuasiMeasurePreserving example52bEq.g (volume.restrict (Ici 0)) volume := by
  have hg_meas : Measurable example52bEq.g :=
    (measurable_id.sub measurable_const).sub (measurable_const.mul Real.continuous_cos.measurable)
  let gInv : ℝ → ℝ := Function.invFun example52bEq.g
  have hleft : Function.LeftInverse gInv example52bEq.g :=
    Function.leftInverse_invFun example52b_g_bijective.injective
  have hright : Function.RightInverse gInv example52bEq.g :=
    Function.rightInverse_invFun example52b_g_bijective.surjective
  have hlip : LipschitzWith (10 / 7 : NNReal) gInv := by
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    rw [Real.dist_eq, Real.dist_eq]
    have hcast : ((10 / 7 : NNReal) : ℝ) = 10 / 7 := by norm_num
    rw [hcast]
    have habs : (7 / 10 : ℝ) * |gInv u - gInv v| ≤ |u - v| := by
      rcases le_total (gInv u) (gInv v) with hle | hle
      · have h1 := example52b_g_expand hle
        rw [hright u, hright v] at h1
        rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_nonpos (by linarith)]
        linarith
      · have h1 := example52b_g_expand hle
        rw [hright u, hright v] at h1
        rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (by linarith)]
        linarith
    linarith
  have hqmp_vol : QuasiMeasurePreserving example52bEq.g volume volume := by
    refine ⟨hg_meas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
    rw [Measure.map_apply hg_meas hs]
    have hpre : example52bEq.g ⁻¹' s = gInv '' s := by
      ext x
      constructor
      · intro hx
        exact ⟨example52bEq.g x, hx, hleft x⟩
      · rintro ⟨y, hy, rfl⟩
        change example52bEq.g (gInv y) ∈ s
        rw [hright y]
        exact hy
    rw [hpre]
    exact hlip.lipschitzOnWith.addHaar_image_eq_zero volume volume le_rfl h0
  exact hqmp_vol.mono_left (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)

/-- Admissibility of equation `(4.4)` on `[0, ∞)`, including the null-set preimage condition
`QuasiMeasurePreserving` for the variable neutral delay `g(t) = t - 2.7 - 0.3 cos t`. -/
theorem example5_2b_admissible : example52bEq.Admissible 0 where
  meas_a := measurable_const
  meas_b := fun _ => measurable_const
  meas_g :=
    ((measurable_id.sub measurable_const).sub
      (measurable_const.mul Real.continuous_cos.measurable)).nullMeasurable
  meas_h := fun _ =>
    ((measurable_id.sub measurable_const).sub
      (measurable_const.mul Real.continuous_sin.measurable)).nullMeasurable
  bdd_a := essBoundedOn_of_ae_le (C := 3 / 20)
    (Filter.Eventually.of_forall fun _ => by simp only [example52bEq_a]; norm_num)
  norm_a_lt_one := by
    rw [example52bEq_a, essSupNorm_const_Ici]; norm_num
  bdd_b := fun _ => essBoundedOn_of_ae_le (C := 1)
    (Filter.Eventually.of_forall fun _ => by simp only [example52bEq_b]; norm_num)
  qmp_g := example52b_qmp_g
  σ_pos := by rw [example52bEq_σ]; norm_num
  τ_pos := fun _ => by rw [example52bEq_τ]; linarith [inv_exp_one_gt]
  g_bounds := fun t _ => by
    simp only [example52bEq_g, example52bEq_σ]
    constructor <;> linarith [Real.neg_one_le_cos t, Real.cos_le_one t]
  h_bounds := fun _ t _ => by
    simp only [example52bEq_h, example52bEq_τ]
    have hinv := inv_exp_one_gt
    constructor <;> linarith [Real.neg_one_le_sin t, Real.sin_le_one t]

private lemma example52b_exp_bounds :
    (10162026 / 10 ^ 7 : ℝ) ≤ Real.exp ((3 / 50) * ((Real.exp 1)⁻¹ - 1 / 10)) ∧
    (11548835 / 10 ^ 7 : ℝ) ≤ Real.exp ((3 / 50) * (12 / 5)) ∧
    Real.exp ((3 / 50) * 3) ≤ (11972177 / 10 ^ 7 : ℝ) ∧
    Real.exp ((3 / 50) * ((Real.exp 1)⁻¹ + 1 / 10)) ≤ (10284706 / 10 ^ 7 : ℝ) := by
  have hlo := inv_exp_one_gt
  have hhi := inv_exp_one_lt
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (10162026 / 10 ^ 7 : ℝ)
        ≤ 1 + ((3 / 50) * (36787944 / 10 ^ 8 - 1 / 10)) +
            ((3 / 50) * (36787944 / 10 ^ 8 - 1 / 10)) ^ 2 / 2 +
            ((3 / 50) * (36787944 / 10 ^ 8 - 1 / 10)) ^ 3 / 6 +
            ((3 / 50) * (36787944 / 10 ^ 8 - 1 / 10)) ^ 4 / 24 := by norm_num
      _ ≤ Real.exp ((3 / 50) * (36787944 / 10 ^ 8 - 1 / 10)) := exp_ge_poly5 (by norm_num)
      _ ≤ Real.exp ((3 / 50) * ((Real.exp 1)⁻¹ - 1 / 10)) :=
          Real.exp_le_exp.mpr (by linarith)
  · calc (11548835 / 10 ^ 7 : ℝ)
        ≤ 1 + ((3 / 50) * (12 / 5)) + ((3 / 50) * (12 / 5 : ℝ)) ^ 2 / 2 +
            ((3 / 50) * (12 / 5 : ℝ)) ^ 3 / 6 + ((3 / 50) * (12 / 5 : ℝ)) ^ 4 / 24 := by norm_num
      _ ≤ Real.exp ((3 / 50) * (12 / 5)) := exp_ge_poly5 (by norm_num)
  · calc Real.exp ((3 / 50) * 3)
        ≤ 1 + ((3 / 50) * 3) + ((3 / 50) * 3 : ℝ) ^ 2 / 2 +
            ((3 / 50) * 3 : ℝ) ^ 3 / 6 + ((3 / 50) * 3 : ℝ) ^ 4 / 24 +
            ((3 / 50) * 3 : ℝ) ^ 5 / 100 := exp_le_poly5 (by norm_num) (by norm_num)
      _ ≤ (11972177 / 10 ^ 7 : ℝ) := by norm_num
  · calc Real.exp ((3 / 50) * ((Real.exp 1)⁻¹ + 1 / 10))
        ≤ Real.exp ((3 / 50) * (36787945 / 10 ^ 8 + 1 / 10)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1 + ((3 / 50) * (36787945 / 10 ^ 8 + 1 / 10)) +
            ((3 / 50) * (36787945 / 10 ^ 8 + 1 / 10)) ^ 2 / 2 +
            ((3 / 50) * (36787945 / 10 ^ 8 + 1 / 10)) ^ 3 / 6 +
            ((3 / 50) * (36787945 / 10 ^ 8 + 1 / 10)) ^ 4 / 24 +
            ((3 / 50) * (36787945 / 10 ^ 8 + 1 / 10)) ^ 5 / 100 :=
          exp_le_poly5 (by norm_num) (by norm_num)
      _ ≤ (10284706 / 10 ^ 7 : ℝ) := by norm_num

private lemma example52b_p_ge (t : ℝ) :
    (96659655 / 10 ^ 8 : ℝ) ≤ thm41P example52bEq (3 / 50) t := by
  rw [thm41P_apply, Fin.sum_univ_one]
  simp only [example52bEq_h, example52bEq_b, example52bEq_a, example52bEq_g, mul_one]
  obtain ⟨he1, he2, _, _⟩ := example52b_exp_bounds
  have h1 : Real.exp ((3 / 50) * ((Real.exp 1)⁻¹ - 1 / 10)) ≤
      Real.exp ((3 / 50) * (t - (t - (Real.exp 1)⁻¹ - 1 / 10 * Real.sin t))) :=
    Real.exp_le_exp.mpr (by linarith [Real.neg_one_le_sin t])
  have h2 : Real.exp ((3 / 50) * (12 / 5)) ≤
      Real.exp ((3 / 50) * (t - (t - 27 / 10 - 3 / 10 * Real.cos t))) :=
    Real.exp_le_exp.mpr (by linarith [Real.neg_one_le_cos t])
  linarith

private lemma example52b_ha :
    Real.exp ((3 / 50) * example52bEq.σ) * essSupNorm example52bEq.a (Ici 0) < 1 := by
  rw [example52bEq_σ, example52bEq_a, essSupNorm_const_Ici]
  obtain ⟨_, _, he3, _⟩ := example52b_exp_bounds
  norm_num
  linarith

private lemma example52b_M0_le_sharp :
    thm41M1 example52bEq 0 (3 / 50) < 1 ∧ thm41M0 example52bEq 0 (3 / 50) ≤ 25485 / 1000 := by
  obtain ⟨_, _, heLS, heLT⟩ := example52b_exp_bounds
  have hM1_le : thm41M1 example52bEq 0 (3 / 50) ≤ 1 - 1000 / 25485 := by
    have h1 := thm41M1_le_of_bounds (E := example52bEq) (lam := 3 / 50)
      (pLo := 96659655 / 10 ^ 8) (eLS := 11972177 / 10 ^ 7) (eLT := 10284706 / 10 ^ 7)
      (τHi := 36787945 / 10 ^ 8 + 1 / 10) (by norm_num) (by norm_num)
      rfl rfl (by rw [example52bEq_σ]; norm_num)
      (by rw [example52bEq_τ]; linarith [inv_exp_one_gt])
      (by rw [example52bEq_τ]; linarith [inv_exp_one_lt])
      example52b_p_ge
      (by rw [example52bEq_σ]; exact heLS)
      (by rw [example52bEq_τ]; exact heLT)
      (by norm_num)
    rw [example52bEq_σ] at h1
    exact h1.trans (by norm_num)
  refine ⟨by linarith, ?_⟩
  rw [thm41M0_def, inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

/-- Example 2 Part (b): for `λ = 3/50`, `M₁ < 1` and `M₀ ≤ 25.5`. -/
theorem example5_2b_M0_le :
    thm41M1 example52bEq 0 (3 / 50) < 1 ∧ thm41M0 example52bEq 0 (3 / 50) ≤ 255 / 10 :=
  ⟨example52b_M0_le_sharp.1, example52b_M0_le_sharp.2.trans (by norm_num)⟩

/-- Example 2 Part (b): exponential estimate `|X(t, s)| ≤ 25.5 exp(-0.06 (t - s))` for the
fundamental function of equation `(4.4)`. -/
theorem example5_2b_fundamental {X : ℝ → ℝ → ℝ}
    (hX : IsFundamentalFunction example52bEq 0 X) {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) :
    |X t s| ≤ (255 / 10) * Real.exp (-(3 / 50) * (t - s)) := by
  obtain ⟨hM1, hM0⟩ := example5_2b_M0_le
  have hbase := theorem4_1_fundamental example5_2b_admissible
    (lam := 3 / 50) (α := 96659655 / 10 ^ 8) (by norm_num) (by norm_num)
    (Filter.Eventually.of_forall example52b_p_ge) example52b_ha hM1 hX hs ht
  exact hbase.trans (mul_le_mul_of_nonneg_right hM0 (Real.exp_pos _).le)

/-- Example 2 Part (b): repaired solution bound `|x(t)| ≤ 92 exp(-0.06 t)` for equation `(4.4)`
using the minimum neutral delay `σMin = 2.4`. -/
theorem example5_2b_solution_min_delay {x : ℝ → ℝ}
    (hx : IsSolution example52bEq 0 0 example52Phi example52Psi x) {t : ℝ} (ht : 0 ≤ t) :
    |x t| ≤ 92 * Real.exp (-(3 / 50) * t) := by
  obtain ⟨hM1, hM0⟩ := example52b_M0_le_sharp
  obtain ⟨_, heLM, heLS, heLT⟩ := example52b_exp_bounds
  exact example52_solution_bound example5_2b_admissible hx (lam := 3 / 50)
    (α := 96659655 / 10 ^ 8) (σMin := 12 / 5) (M0Hi := 25485 / 1000)
    (eLS := 11972177 / 10 ^ 7) (eLM := 11548835 / 10 ^ 7) (eLT := 10284706 / 10 ^ 7)
    (psiHi := 3) (by norm_num) (by norm_num) example52b_p_ge
    rfl rfl hM1 hM0 (by rw [example52bEq_σ]; norm_num)
    (fun τ _ => by simp only [example52bEq_g]; linarith [Real.neg_one_le_cos τ])
    heLM (by rw [example52bEq_σ]; exact heLS) (by rw [example52bEq_τ]; exact heLT)
    (by norm_num) essSupNorm_example52Psi_three_le (by norm_num) (by norm_num) ht

/-- Example 2 Part (b): repaired solution bound `|x(t)| ≤ 112.3 exp(-0.06 t)` for equation `(4.4)`
using the general repaired estimate (`σMin = 0`). -/
theorem example5_2b_solution_general {x : ℝ → ℝ}
    (hx : IsSolution example52bEq 0 0 example52Phi example52Psi x) {t : ℝ} (ht : 0 ≤ t) :
    |x t| ≤ (1123 / 10) * Real.exp (-(3 / 50) * t) := by
  obtain ⟨hM1, hM0⟩ := example52b_M0_le_sharp
  obtain ⟨_, _, heLS, heLT⟩ := example52b_exp_bounds
  exact example52_solution_bound example5_2b_admissible hx (lam := 3 / 50)
    (α := 96659655 / 10 ^ 8) (σMin := 0) (M0Hi := 25485 / 1000)
    (eLS := 11972177 / 10 ^ 7) (eLM := 1) (eLT := 10284706 / 10 ^ 7)
    (psiHi := 3) (by norm_num) (by norm_num) example52b_p_ge
    rfl rfl hM1 hM0 (by rw [example52bEq_σ]; norm_num)
    (fun τ hτ => (example5_2b_admissible.g_bounds τ hτ).1)
    (by simp) (by rw [example52bEq_σ]; exact heLS) (by rw [example52bEq_τ]; exact heLT)
    (by norm_num) essSupNorm_example52Psi_three_le (by norm_num) (by norm_num) ht

end Papers.arxiv_2012_11491
