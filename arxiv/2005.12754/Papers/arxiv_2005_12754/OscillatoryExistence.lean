module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toshio Nagano, Naoya Miyazaki, "Generalized
   Fresnel integrals as oscillatory integrals with positive real power phase functions and
   applications to asymptotic expansions", arXiv:2005.12754, https://arxiv.org/abs/2005.12754.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_12754.SchwartzCutoffAndFourier
public import Papers.arxiv_2005_12754.SymbolClass
public import Papers.arxiv_2005_12754.AdjointIBP

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Existence and Uniform Bounds for Oscillatory Integrals

This module formalizes the existence, integration-by-parts representations, linearity, scaling,
and parameter bounds for the half-line oscillatory integrals `tildeI` and full-line oscillatory
integrals `tildeJ` from Section 3 of Nagano and Miyazaki (`arXiv:2005.12754`), proved in Lean
with standard Lean axioms.

## Main declarations

- Oscillatory integral definitions and full-line adjoint operator: `tildeI`, `tildeJ`,
  `adjStepNat`, `iterate_adjStepNat_eq_adjStep_pos`, `iterate_adjStepNat_neg_eq_adjStep`.
- Half-line existence, bounds, and reduction (Theorem 3.3 (i)–(v)): `thm_Lax02_part1`,
  `thm_Lax02_part2`, `thm_Lax02_part3`, `hasOscillatoryIntegralOn_tildeI`,
  `tildeI_eq_cutoff_add_adjStep`, `norm_tildeI_le`, `norm_tildeI_le_of_one_le`,
  `tildeI_eq_sum_iteratedDeriv_of_lt`, `norm_tildeI_le_rpow_of_lt`.
- Linearity and scaling for `tildeI`: `tildeI_add`, `tildeI_sub`, `tildeI_const_mul`,
  `tildeI_sum`, `tildeI_const_one_scaling`.
- Full-line existence, bounds, splitting, and linearity (Theorem 3.4 (i)–(iii)):
  `hasOscillatoryIntegral_tildeJ_cutoff`, `tildeJ_cutoff_eq_integral`,
  `hasOscillatoryIntegral_tildeJ_psi`, `tildeJ_psi_eq_integral`, `norm_tildeJ_psi_le`,
  `hasOscillatoryIntegral_tildeJ`, `tildeJ_eq_cutoff_add_adjStepNat`,
  `tildeJ_eq_tildeI_add_tildeI_neg`, `tildeJ_add`, `tildeJ_sub`, `tildeJ_const_mul`,
  `tildeJ_sum`.

## Source correspondence

- Theorem 3.3 (i)–(v): `thm_Lax02_part1`, `thm_Lax02_part2`, `thm_Lax02_part3`,
  `hasOscillatoryIntegralOn_tildeI`, `tildeI_eq_cutoff_add_adjStep`, `norm_tildeI_le`,
  `norm_tildeI_le_of_one_le`, `tildeI_eq_sum_iteratedDeriv_of_lt`, `norm_tildeI_le_rpow_of_lt`.
- Theorem 3.4 (i)–(iii): `hasOscillatoryIntegral_tildeJ_cutoff`, `tildeJ_cutoff_eq_integral`,
  `hasOscillatoryIntegral_tildeJ_psi`, `tildeJ_psi_eq_integral`, `norm_tildeJ_psi_le`,
  `hasOscillatoryIntegral_tildeJ`, `tildeJ_eq_cutoff_add_adjStepNat`,
  `tildeJ_eq_tildeI_add_tildeI_neg`.

## Formalization notes

- Theorem 3.3 (iv): uniformity of `|\tilde{I}_{p,q}^\pm[a](\lambda)| \le C_l |a|^{(\tau)}_l`
  across `\lambda > 0` fails as `\lambda \to 0^+` because the `\psi`-part carries a `\lambda^{-l}`
  factor. Repaired here by `norm_tildeI_le` with factor `1 + \lambda^{-l}` for all `\lambda > 0`,
  and `norm_tildeI_le_of_one_le` uniformly for `\lambda \ge 1`.
-/

public section

namespace Papers.arxiv_2005_12754

open Filter MeasureTheory Real Set Topology
open scoped ContDiff SchwartzMap

noncomputable section

/-! ### Definitions: `tildeI`, `tildeJ`, and `adjStepNat` -/

/-- The half-line oscillatory integral $\tilde{I}_{p,q}^s[a](\lambda) :=
\mathrm{Os}\text{-}\int_0^\infty e^{s i \lambda x^p} x^{q-1} a(x)\,dx$. -/
@[expose] def tildeI (s p q : ℝ) (a : ℝ → ℂ) (lam : ℝ) : ℂ :=
  oscillatoryIntegralOn (Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ p)
    (fun x : ℝ ↦ ((x ^ (q - 1) : ℝ) : ℂ) * a x) (s * lam)

theorem tildeI_def (s p q : ℝ) (a : ℝ → ℂ) (lam : ℝ) :
    tildeI s p q a lam = oscillatoryIntegralOn (Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ p)
      (fun x : ℝ ↦ ((x ^ (q - 1) : ℝ) : ℂ) * a x) (s * lam) := rfl

/-- The full-line oscillatory integral $\tilde{J}_m^s[a](\lambda) :=
\mathrm{Os}\text{-}\int_{-\infty}^\infty e^{s i \lambda x^m} a(x)\,dx$. -/
@[expose] def tildeJ (s : ℝ) (m : ℕ) (a : ℝ → ℂ) (lam : ℝ) : ℂ :=
  oscillatoryIntegral (fun x : ℝ ↦ x ^ m) a (s * lam)

theorem tildeJ_def (s : ℝ) (m : ℕ) (a : ℝ → ℂ) (lam : ℝ) :
    tildeJ s m a lam = oscillatoryIntegral (fun x : ℝ ↦ x ^ m) a (s * lam) := rfl

/-- Formal adjoint step $s L^* f(x) := -\frac{s}{i\lambda} \frac{d}{dx} \frac{f(x)}{m x^{m-1}}$
for natural-power phases $x^m$ on the real line. -/
@[expose] def adjStepNat (s lam : ℝ) (m : ℕ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  -((s : ℂ) / (Complex.I * (lam : ℂ))) *
    deriv (fun t : ℝ ↦ f t / ((m : ℂ) * (t : ℂ) ^ (m - 1))) x

theorem adjStepNat_def (s lam : ℝ) (m : ℕ) (f : ℝ → ℂ) (x : ℝ) :
    adjStepNat s lam m f x = -((s : ℂ) / (Complex.I * (lam : ℂ))) *
      deriv (fun t : ℝ ↦ f t / ((m : ℂ) * (t : ℂ) ^ (m - 1))) x := rfl

private lemma exp_phase_eq (s lam phi : ℝ) :
    Complex.exp (Complex.I * (((s * lam : ℝ) : ℂ) * (phi : ℂ))) =
      Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * (phi : ℂ))) := by
  congr 1; push_cast; ring

private lemma norm_exp_phase_of_real (s lam phi : ℝ) :
    ‖Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * (phi : ℂ)))‖ = 1 := by
  rw [Complex.norm_exp]; simp [Complex.mul_re]

private lemma nhdsWithin_Ioo_zero_one_neBot : (𝓝[Ioo (0 : ℝ) 1] (0 : ℝ)).NeBot := by
  rw [← Set.Ioi_inter_Iio, nhdsWithin_inter_of_mem']
  · infer_instance
  · exact nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (zero_lt_one : (0 : ℝ) < 1))

private lemma continuousOn_exp_rpow_mul (s lam p q : ℝ) {g : ℝ → ℂ} (hg : ContinuousOn g (Ioi 0)) :
    ContinuousOn (fun x : ℝ ↦
      Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
        (((x ^ (q - 1) : ℝ) : ℂ) * g x)) (Ioi 0) :=
  (ContinuousOn.cexp (ContinuousOn.mul continuousOn_const (ContinuousOn.mul continuousOn_const
    (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_id.rpow_const fun _ hx ↦ Or.inl (ne_of_gt hx)))))).mul
    ((Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_id.rpow_const fun _ hx ↦ Or.inl (ne_of_gt hx))).mul hg)

private lemma contDiff_iteratedDeriv_dilated (χ : 𝓢(ℝ, ℂ)) (k : ℕ) (ε : ℝ) :
    ContDiff ℝ ∞ (iteratedDeriv k (fun y ↦ χ (ε * y))) := by
  refine contDiff_of_differentiable_iteratedDeriv fun v _ ↦ ?_
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
    ← iteratedDeriv_eq_iterate]
  exact (((χ.smooth ⊤).comp (contDiff_const.mul contDiff_id :
    ContDiff ℝ ∞ fun y : ℝ ↦ ε * y)).of_le (by simp)).differentiable_iteratedDeriv' (v + k)

private lemma adjStepNat_neg_apply (s lam : ℝ) {m : ℕ} (hm : 1 ≤ m) (f : ℝ → ℂ) (y : ℝ) :
    adjStepNat s lam m f (-y) =
      adjStepNat ((signPow m : ℝ) * s) lam m (fun t ↦ f (-t)) y := by
  rw [adjStepNat_def, adjStepNat_def]
  have hcomp : deriv (fun t : ℝ ↦ f t / ((m : ℂ) * (t : ℂ) ^ (m - 1))) (-y) =
      -deriv (fun t : ℝ ↦ f (-t) / ((m : ℂ) * ((-t : ℝ) : ℂ) ^ (m - 1))) y := by
    rw [deriv_comp_neg (fun t : ℝ ↦ f t / ((m : ℂ) * (t : ℂ) ^ (m - 1))) y, neg_neg]
  have hden : (fun t : ℝ ↦ f (-t) / ((m : ℂ) * ((-t : ℝ) : ℂ) ^ (m - 1))) =
      fun t : ℝ ↦ ((-1 : ℂ) ^ (m - 1)) * (f (-t) / ((m : ℂ) * (t : ℂ) ^ (m - 1))) := by
    ext t
    have hpow : ((-t : ℝ) : ℂ) ^ (m - 1) = (-1 : ℂ) ^ (m - 1) * (t : ℂ) ^ (m - 1) := by
      rw [Complex.ofReal_neg, neg_eq_neg_one_mul, mul_pow]
    have hinv : ((-1 : ℂ) ^ (m - 1))⁻¹ = (-1 : ℂ) ^ (m - 1) := by rw [← inv_pow, inv_neg_one]
    rw [hpow, div_eq_mul_inv, mul_inv, mul_inv, hinv, div_eq_mul_inv, mul_inv]; ring
  rw [hcomp, hden, deriv_const_mul_field]
  have hsign : ((signPow m : ℤ) : ℂ) = -((-1 : ℂ) ^ (m - 1)) := by
    rw [signPow_def]; push_cast
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    ring
  push_cast; rw [hsign]; ring

private lemma iterate_adjStepNat_neg_apply (s lam : ℝ) {m : ℕ} (hm : 1 ≤ m) (l : ℕ)
    (f : ℝ → ℂ) (y : ℝ) :
    (adjStepNat s lam m)^[l] f (-y) =
      (adjStepNat ((signPow m : ℝ) * s) lam m)^[l] (fun t ↦ f (-t)) y := by
  induction l generalizing f y with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', adjStepNat_neg_apply s lam hm]
    congr 2; ext t; exact ih f t

/-- On the positive half-line `(0, ∞)`, `adjStepNat` agrees pointwise with `adjStep`. -/
theorem iterate_adjStepNat_eq_adjStep_pos (s lam : ℝ) {m : ℕ} (hm : 1 ≤ m) (l : ℕ)
    (f : ℝ → ℂ) {x : ℝ} (hx : 0 < x) :
    (adjStepNat s lam m)^[l] f x = (adjStep s lam (m : ℝ))^[l] f x := by
  induction l generalizing x with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', adjStepNat_def, adjStep_def]
    have hloc : (fun t : ℝ ↦ (adjStepNat s lam m)^[l] f t / ((m : ℂ) * (t : ℂ) ^ (m - 1))) =ᶠ[𝓝 x]
        fun t : ℝ ↦ (adjStep s lam (m : ℝ))^[l] f t /
          (((m : ℝ) : ℂ) * ((t ^ ((m : ℝ) - 1) : ℝ) : ℂ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      rw [ih ht]; congr 2
      have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
      rw [← hsub, Real.rpow_natCast, Complex.ofReal_pow]
    rw [hloc.deriv_eq]

/-- Reflection `x = -y` conjugates `(adjStepNat s lam m)^[l]` into
`(adjStep ((signPow m : ℝ) * s) lam m)^[l]` on `(0, ∞)`. -/
theorem iterate_adjStepNat_neg_eq_adjStep (s lam : ℝ) {m : ℕ} (hm : 1 ≤ m) (l : ℕ)
    (f : ℝ → ℂ) {y : ℝ} (hy : 0 < y) :
    (adjStepNat s lam m)^[l] f (-y) =
      (adjStep ((signPow m : ℝ) * s) lam (m : ℝ))^[l] (fun t ↦ f (-t)) y := by
  rw [iterate_adjStepNat_neg_apply s lam hm l f y]
  exact iterate_adjStepNat_eq_adjStep_pos ((signPow m : ℝ) * s) lam hm l (fun t ↦ f (-t)) hy

/-! ### Theorem 3.3 (i)–(iii): Cutoff convergence on `(0, ∞)` -/

private lemma integrableOn_rpow_cutoff_Ioi {q τ δ r : ℝ} (hq : 0 < q) {a φ : ℝ → ℂ}
    (ha : InClassA τ δ a) (hφ : HasUnitCutoff r φ) :
    IntegrableOn (fun x : ℝ ↦
      (sSup ((fun y : ℝ ↦ jpBracket1D y ^ τ * ‖φ y‖) '' Icc 0 r) ⊔ 0) *
        symbolSeminorm τ δ 0 a * if x ≤ r then x ^ (q - 1) else 0) (Ioi 0) ∧
    (∀ x ∈ Ioi (0 : ℝ), ‖((x ^ (q - 1) : ℝ) : ℂ) * (a x * φ x)‖ ≤
      (sSup ((fun y : ℝ ↦ jpBracket1D y ^ τ * ‖φ y‖) '' Icc 0 r) ⊔ 0) *
        symbolSeminorm τ δ 0 a * if x ≤ r then x ^ (q - 1) else 0) ∧
    (∀ s lam p : ℝ, IntegrableOn (fun x : ℝ ↦
      Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
        (((x ^ (q - 1) : ℝ) : ℂ) * (a x * φ x))) (Ioi 0)) ∧
    (∀ s lam p : ℝ, ‖∫ x in Ioi 0,
      Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
        (((x ^ (q - 1) : ℝ) : ℂ) * (a x * φ x))‖ ≤
      ((sSup ((fun y : ℝ ↦ jpBracket1D y ^ τ * ‖φ y‖) '' Icc 0 r) ⊔ 0) *
        ∫ x in Ioc 0 r, x ^ (q - 1)) * symbolSeminorm τ δ 0 a) := by
  have hrpos : 0 < r := zero_lt_one.trans hφ.one_lt_r
  have hrpow : IntegrableOn (fun x : ℝ ↦ x ^ (q - 1)) (Ioc 0 r) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (intervalIntegral.integrableOn_Ioo_rpow_iff hrpos).2 (by linarith)
  have hcont_m : Continuous (fun x : ℝ ↦ jpBracket1D x ^ τ * ‖φ x‖) :=
    (jpBracket1D_contDiff.continuous.rpow_const fun x ↦ Or.inl (jpBracket1D_ne_zero x)).mul
      hφ.contDiff.continuous.norm
  have hbdd := (isCompact_Icc (a := 0) (b := r)).image hcont_m |>.bddAbove
  let K : ℝ := sSup ((fun y : ℝ ↦ jpBracket1D y ^ τ * ‖φ y‖) '' Icc 0 r) ⊔ 0
  have hK0 : 0 ≤ K := le_sup_right
  let B : ℝ := K * symbolSeminorm τ δ 0 a
  let dom : ℝ → ℝ := fun x ↦ B * if x ≤ r then x ^ (q - 1) else 0
  have hdom_ioc : IntegrableOn dom (Ioc 0 r) :=
    IntegrableOn.congr_fun (hrpow.const_mul B) (fun x hx ↦ by simp [dom, hx.2]) measurableSet_Ioc
  have hdom_ioi : IntegrableOn dom (Ioi r) :=
    IntegrableOn.congr_fun integrableOn_zero
      (fun x hx ↦ by simp [dom, not_le_of_gt hx]) measurableSet_Ioi
  have hdom : IntegrableOn dom (Ioi 0) :=
    (hdom_ioc.union hdom_ioi).mono_set fun x hx ↦ by
      rcases le_or_gt x r with hxr | hxr
      exacts [Or.inl ⟨hx, hxr⟩, Or.inr hxr]
  have hpt : ∀ x ∈ Ioi (0 : ℝ), ‖((x ^ (q - 1) : ℝ) : ℂ) * (a x * φ x)‖ ≤ dom x := by
    intro x hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx _),
      norm_mul]
    rcases le_or_gt x r with hxr | hxr
    · have hite : (if x ≤ r then x ^ (q - 1) else 0) = x ^ (q - 1) := by
        split_ifs
        · rfl
        · contradiction
      simp only [dom, hite, B]
      have ha0 : ‖a x‖ ≤ symbolSeminorm τ δ 0 a * jpBracket1D x ^ τ := by
        simpa using ha.norm_iteratedDeriv_le_symbolSeminorm (k := 0) (l := 0) le_rfl x
      have hM0 : jpBracket1D x ^ τ * ‖φ x‖ ≤ K :=
        (le_csSup hbdd (mem_image_of_mem _ ⟨hx.le, hxr⟩)).trans le_sup_left
      have hle : ‖a x‖ * ‖φ x‖ ≤ K * symbolSeminorm τ δ 0 a := by
        calc ‖a x‖ * ‖φ x‖
            ≤ (symbolSeminorm τ δ 0 a * jpBracket1D x ^ τ) * ‖φ x‖ :=
              mul_le_mul_of_nonneg_right ha0 (norm_nonneg _)
          _ = (jpBracket1D x ^ τ * ‖φ x‖) * symbolSeminorm τ δ 0 a := by ring
          _ ≤ K * symbolSeminorm τ δ 0 a :=
              mul_le_mul_of_nonneg_right hM0 (symbolSeminorm_nonneg _ _ _ _)
      exact (mul_le_mul_of_nonneg_left hle (Real.rpow_pos_of_pos hx _).le).trans_eq (by ring)
    · have hrx : r ≤ |x| := hxr.le.trans (le_abs_self x)
      simp [dom, not_le_of_gt hxr, hφ.eq_zero_of_le_abs x hrx]
  have hint_fn (s lam p : ℝ) : IntegrableOn (fun x : ℝ ↦
      Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
        (((x ^ (q - 1) : ℝ) : ℂ) * (a x * φ x))) (Ioi 0) := by
    refine hdom.mono' ((continuousOn_exp_rpow_mul s lam p q
      (ha.continuous.mul hφ.contDiff.continuous).continuousOn).aestronglyMeasurable
      measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_mul, norm_exp_phase_of_real, one_mul]; exact hpt x hx
  refine ⟨hdom, hpt, hint_fn, fun s lam p ↦ ?_⟩
  have hsplit : ∫ x in Ioi 0,
      Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
        (((x ^ (q - 1) : ℝ) : ℂ) * (a x * φ x)) =
      ∫ x in Ioc 0 r,
        Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
          (((x ^ (q - 1) : ℝ) : ℂ) * (a x * φ x)) := by
    rw [show Ioi (0 : ℝ) = Ioc 0 r ∪ Ioi r from (Ioc_union_Ioi_eq_Ioi hrpos.le).symm,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        ((hint_fn s lam p).mono_set Ioc_subset_Ioi_self)
        ((hint_fn s lam p).mono_set (Ioi_subset_Ioi hrpos.le))]
    have hzero : ∫ x in Ioi r,
        Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
          (((x ^ (q - 1) : ℝ) : ℂ) * (a x * φ x)) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        simp [hφ.eq_zero_of_le_abs x (hx.le.trans (le_abs_self x))]
    rw [hzero, add_zero]
  rw [hsplit]
  refine ((norm_integral_le_integral_norm _).trans (setIntegral_mono_on
    ((hint_fn s lam p).mono_set Ioc_subset_Ioi_self).norm (hrpow.const_mul B) measurableSet_Ioc
    fun x hx ↦ ?_)).trans_eq ?_
  · rw [norm_mul, norm_exp_phase_of_real, one_mul]
    simpa [dom, hx.2] using hpt x hx.1
  · rw [integral_const_mul]; simp only [B, K]; ring

private lemma tendsto_dilated_schwartz_iteratedDeriv (χ : 𝓢(ℝ, ℂ)) (hχ : χ 0 = 1) (k : ℕ)
    (x : ℝ) :
    Tendsto (fun ε : ℝ ↦ iteratedDeriv k (fun y ↦ χ (ε * y)) x) (𝓝[Ioo (0 : ℝ) 1] 0)
      (𝓝 (if k = 0 then (1 : ℂ) else 0)) := by
  by_cases hk : k = 0
  · subst hk; simp only [↓reduceIte, iteratedDeriv_zero]; rw [← hχ]
    exact (χ.continuous.continuousAt (x := 0)).tendsto.comp
      (((tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (α := ℝ))).mul
        (tendsto_const_nhds (x := x))).trans_eq (congrArg 𝓝 (zero_mul x)))
  · simp only [hk, ↓reduceIte]
    have hu := Metric.tendstoUniformly_iff.mp (tendstoUniformly_iteratedDeriv_comp_smul χ hk)
    rw [Metric.tendsto_nhds]; intro δ hδ
    filter_upwards [hu δ hδ] with ε hε
    rw [dist_comm]; exact hε x

private lemma tendsto_finset_sum' {ι α : Type*} (s : Finset ι) {f : ι → α → ℂ} {c : ι → ℂ}
    {l : Filter α} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a u ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a u)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Part (i) of Theorem 3.3: integrability and cutoff limit on `(0, ∞)` against the compact
cutoff `φ`. -/
theorem thm_Lax02_part1 {s lam p q τ δ r : ℝ} (hq : 0 < q) {a φ : ℝ → ℂ}
    (ha : InClassA τ δ a) (hφ : HasUnitCutoff r φ) (χ : 𝓢(ℝ, ℂ)) (hχ : χ 0 = 1) (k : ℕ) :
    (∀ ε ∈ Ioo (0 : ℝ) 1, IntegrableOn (fun x : ℝ ↦
      Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
        (((x ^ (q - 1) : ℝ) : ℂ) *
          (a x * φ x * iteratedDeriv k (fun y ↦ χ (ε * y)) x))) (Ioi 0)) ∧
    IntegrableOn (fun x : ℝ ↦
      Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
        (((x ^ (q - 1) : ℝ) : ℂ) * (a x * φ x))) (Ioi 0) ∧
    Tendsto (fun ε : ℝ ↦ ∫ x in Ioi 0,
      Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
        (((x ^ (q - 1) : ℝ) : ℂ) *
          (a x * φ x * iteratedDeriv k (fun y ↦ χ (ε * y)) x)))
      (𝓝[Ioo (0 : ℝ) 1] 0)
      (𝓝 (if k = 0 then ∫ x in Ioi 0,
        Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
          (((x ^ (q - 1) : ℝ) : ℂ) * (a x * φ x)) else 0)) := by
  obtain ⟨hdom, hpt, hint0, _⟩ := integrableOn_rpow_cutoff_Ioi (q := q) hq ha hφ
  obtain ⟨C₀, hC₀, hχbd⟩ := schwartz_dilated_iteratedDeriv_bound χ k
  have haes (ε : ℝ) : AEStronglyMeasurable (fun x : ℝ ↦
      Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
        (((x ^ (q - 1) : ℝ) : ℂ) * (a x * φ x * iteratedDeriv k (fun y ↦ χ (ε * y)) x)))
      (volume.restrict (Ioi 0)) :=
    (continuousOn_exp_rpow_mul s lam p q (((ha.continuous.mul hφ.contDiff.continuous).mul
      (contDiff_iteratedDeriv_dilated χ k ε).continuous).continuousOn)).aestronglyMeasurable
      measurableSet_Ioi
  have hbd_ae (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1) : ∀ᵐ x ∂(volume.restrict (Ioi 0)),
      ‖Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
        (((x ^ (q - 1) : ℝ) : ℂ) * (a x * φ x * iteratedDeriv k (fun y ↦ χ (ε * y)) x))‖ ≤
        C₀ * ((sSup ((fun y : ℝ ↦ jpBracket1D y ^ τ * ‖φ y‖) '' Icc 0 r) ⊔ 0) *
          symbolSeminorm τ δ 0 a * if x ≤ r then x ^ (q - 1) else 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [show Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
          (((x ^ (q - 1) : ℝ) : ℂ) * (a x * φ x * iteratedDeriv k (fun y ↦ χ (ε * y)) x)) =
        Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
          ((((x ^ (q - 1) : ℝ) : ℂ) * (a x * φ x)) *
            iteratedDeriv k (fun y ↦ χ (ε * y)) x) from by ring,
      norm_mul, norm_exp_phase_of_real, one_mul, norm_mul, mul_comm C₀]
    have hχle : ‖iteratedDeriv k (fun y ↦ χ (ε * y)) x‖ ≤ C₀ :=
      (hχbd ε hε x).trans (mul_le_of_le_one_right hC₀.le
        (Real.rpow_le_one_of_one_le_of_nonpos (one_le_jpBracket1D x) (by simp)))
    have hdom_nn : 0 ≤ (sSup ((fun y : ℝ ↦ jpBracket1D y ^ τ * ‖φ y‖) '' Icc 0 r) ⊔ 0) *
        symbolSeminorm τ δ 0 a * if x ≤ r then x ^ (q - 1) else 0 := by
      refine mul_nonneg (mul_nonneg le_sup_right (symbolSeminorm_nonneg _ _ _ _)) ?_
      split_ifs
      · exact (Real.rpow_pos_of_pos hx _).le
      · exact le_rfl
    exact mul_le_mul (hpt x hx) hχle (norm_nonneg _) hdom_nn
  refine ⟨fun ε hε ↦ (hdom.const_mul C₀).mono' (haes ε) (hbd_ae ε hε), hint0 s lam p, ?_⟩
  have hlim_pt (x : ℝ) : Tendsto (fun ε : ℝ ↦
      Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
        (((x ^ (q - 1) : ℝ) : ℂ) *
          (a x * φ x * iteratedDeriv k (fun y ↦ χ (ε * y)) x)))
      (𝓝[Ioo (0 : ℝ) 1] 0)
      (𝓝 (if k = 0 then
        Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
          (((x ^ (q - 1) : ℝ) : ℂ) * (a x * φ x)) else 0)) := by
    have ht := tendsto_dilated_schwartz_iteratedDeriv χ hχ k x
    by_cases hk : k = 0 <;> simp only [hk, ↓reduceIte] at ht ⊢
    · simpa using (tendsto_const_nhds.mul (tendsto_const_nhds.mul (tendsto_const_nhds.mul ht)))
    · simpa using (tendsto_const_nhds.mul (tendsto_const_nhds.mul (tendsto_const_nhds.mul ht)))
  have ht_dom := tendsto_integral_filter_of_dominated_convergence
    (fun x : ℝ ↦ C₀ * ((sSup ((fun y : ℝ ↦ jpBracket1D y ^ τ * ‖φ y‖) '' Icc 0 r) ⊔ 0) *
      symbolSeminorm τ δ 0 a * if x ≤ r then x ^ (q - 1) else 0))
    (eventually_of_mem self_mem_nhdsWithin fun ε _ ↦ haes ε)
    (eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ hbd_ae ε hε)
    (hdom.const_mul C₀) (Eventually.of_forall hlim_pt)
  by_cases hk : k = 0 <;> simp only [hk, ↓reduceIte, integral_zero] at ht_dom ⊢ <;> exact ht_dom

/-- Part (ii) of Theorem 3.3: cutoff limit on `(0, ∞)` against `ψ = 1 - φ` via `l ≥ l_{p,q}`
applications of the formal adjoint `adjStep`. -/
theorem thm_Lax02_part2 {s lam p q τ δ r : ℝ} (hs : s = 1 ∨ s = -1) (hlam : 0 < lam)
    (hp : 0 < p) (hq : 0 < q) (hδ : -1 ≤ δ) (hδp : δ < p - 1) {a φ : ℝ → ℂ}
    (ha : InClassA τ δ a) (hφ : HasUnitCutoff r φ) (χ : 𝓢(ℝ, ℂ)) (hχ : χ 0 = 1)
    (k : ℕ) {l : ℕ} (hl : indexLpq p q τ δ ≤ l) :
    Tendsto (fun ε : ℝ ↦ ∫ x in Ioi 0,
      Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
        (((x ^ (q - 1) : ℝ) : ℂ) *
          (a x * psiCutoff 1 φ x * iteratedDeriv k (fun y ↦ χ (ε * y)) x)))
      (𝓝[Ioo (0 : ℝ) 1] 0)
      (𝓝 (if k = 0 then ∫ x in Ioi 0,
        Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
          (adjStep s lam p)^[l]
            (fun t : ℝ ↦ ((t ^ (q - 1) : ℝ) : ℂ) * (a t * psiCutoff 1 φ t)) x else 0)) := by
  let G : ℝ → ℝ → ℂ := fun ε x ↦
    Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
      (adjStep s lam p)^[l] (fun t : ℝ ↦ ((t ^ (q - 1) : ℝ) : ℂ) *
        (a t * psiCutoff 1 φ t * iteratedDeriv k (fun y ↦ χ (ε * y)) t)) x
  obtain ⟨C, _, hbd⟩ :=
    norm_iterate_adjStep_rpow_mul_psi_cutoff_le (q := q) (τ := τ) hp hδ hφ χ k l
  let M : ℝ → ℝ := fun x ↦ (C * lam ^ (-(l : ℝ)) * symbolSeminorm τ δ l a) *
    jpBracket1D x ^ (posPart (q + τ) - 1 - (p - 1 - δ) * l)
  have hM_int : IntegrableOn M (Ioi 0) :=
    ((integrable_jpBracket1D_rpow
      (posPart_sub_one_sub_mul_indexLpq_lt_neg_one hδp hl)).const_mul _).integrableOn
  have hlim_pt : ∀ᵐ x ∂(volume.restrict (Ioi 0)),
      Tendsto (fun ε : ℝ ↦ G ε x) (𝓝[Ioo (0 : ℝ) 1] 0)
        (𝓝 (if k = 0 then
          Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
            (adjStep s lam p)^[l]
              (fun t : ℝ ↦ ((t ^ (q - 1) : ℝ) : ℂ) * (a t * psiCutoff 1 φ t)) x else 0)) := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    have hG_eq (ε : ℝ) : G ε x =
        Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
          (((s : ℂ) * Complex.I / ((lam : ℂ) * (p : ℂ))) ^ l *
            ∑ j ∈ Finset.range (l + 1), (adjCoeff p q l j : ℂ) *
              ((x ^ (q - 1 - p * l + j) : ℝ) : ℂ) *
              ∑ i ∈ Finset.range (j + 1), (j.choose i : ℂ) *
                iteratedDeriv i (fun t ↦ a t * psiCutoff 1 φ t) x *
                iteratedDeriv (k + (j - i)) (fun y ↦ χ (ε * y)) x) := by
      dsimp only [G]
      rw [iterate_adjStep_rpow_mul_cutoff hlam.ne' hp.ne' l ha.1 hφ 1 χ k ε hx]
      congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
      rw [show (fun t ↦ a t * psiCutoff 1 φ t * iteratedDeriv k (fun y ↦ χ (ε * y)) t) =
          fun t ↦ (a t * psiCutoff 1 φ t) * iteratedDeriv k (fun y ↦ χ (ε * y)) t from rfl,
        iteratedDeriv_fun_mul ((ha.1.mul (hφ.contDiff_psiCutoff 1)).contDiffAt.of_le (by simp))
          ((contDiff_iteratedDeriv_dilated χ k ε).contDiffAt.of_le (by simp))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [iteratedDeriv_eq_iterate (n := j - i), iteratedDeriv_eq_iterate (n := k),
        ← Function.iterate_add_apply, Nat.add_comm (j - i) k, ← iteratedDeriv_eq_iterate]
    simp_rw [hG_eq]
    have hinner (j : ℕ) :
        Tendsto (fun ε : ℝ ↦ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℂ) *
            iteratedDeriv i (fun t ↦ a t * psiCutoff 1 φ t) x *
            iteratedDeriv (k + (j - i)) (fun y ↦ χ (ε * y)) x)
          (𝓝[Ioo (0 : ℝ) 1] 0)
          (𝓝 (if k = 0 then iteratedDeriv j (fun t ↦ a t * psiCutoff 1 φ t) x else 0)) := by
      have ht := tendsto_finset_sum' (Finset.range (j + 1)) fun i _ ↦
        (tendsto_const_nhds (x := (j.choose i : ℂ) *
          iteratedDeriv i (fun t ↦ a t * psiCutoff 1 φ t) x)).mul
          (tendsto_dilated_schwartz_iteratedDeriv χ hχ (k + (j - i)) x)
      by_cases hk : k = 0
      · subst hk; simp only [↓reduceIte, zero_add] at ht ⊢
        have hsum_ite : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℂ) *
            iteratedDeriv i (fun t ↦ a t * psiCutoff 1 φ t) x *
            (if j - i = 0 then (1 : ℂ) else 0) =
            iteratedDeriv j (fun t ↦ a t * psiCutoff 1 φ t) x := by
          rw [Finset.sum_eq_single j]
          · simp [Nat.choose_self]
          · intro i hi hne
            have hij : i < j := lt_of_le_of_ne (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) hne
            simp [Nat.sub_ne_zero_of_lt hij]
          · intro hj; exfalso; exact hj (Finset.self_mem_range_succ j)
        rwa [hsum_ite] at ht
      · simp only [hk, ↓reduceIte]
        have hsum0 : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℂ) *
            iteratedDeriv i (fun t ↦ a t * psiCutoff 1 φ t) x *
            (if k + (j - i) = 0 then (1 : ℂ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hne0 : k + (j - i) ≠ 0 := by omega
          simp only [hne0, ↓reduceIte, mul_zero]
        rwa [hsum0] at ht
    have houter := (tendsto_const_nhds (x :=
        Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))))).mul
      ((tendsto_const_nhds (x :=
        ((s : ℂ) * Complex.I / ((lam : ℂ) * (p : ℂ))) ^ l)).mul
        (tendsto_finset_sum' (Finset.range (l + 1)) fun j _ ↦
          (tendsto_const_nhds (x := (adjCoeff p q l j : ℂ) *
            ((x ^ (q - 1 - p * l + j) : ℝ) : ℂ))).mul (hinner j)))
    by_cases hk : k = 0
    · simp only [hk, ↓reduceIte] at houter ⊢
      rw [iterate_adjStep_rpow_mul_no_chi hlam.ne' hp.ne' l ha.1 hφ 1 hx]
      exact houter
    · simp only [hk, ↓reduceIte] at houter ⊢
      simpa using houter
  have ht_dom := tendsto_integral_filter_of_dominated_convergence M
    (eventually_of_mem self_mem_nhdsWithin fun ε hε ↦
      (integrableOn_exp_iterate_adjStep_cutoff hs hlam hp hq hδ ha hφ 1 χ k l ε hε
        (Or.inr rfl)).1)
    (eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      dsimp only [G, M]; rw [norm_mul, norm_exp_phase_of_real, one_mul]
      exact hbd ha hs hlam hε hx)
    hM_int hlim_pt
  by_cases hk : k = 0 <;> simp only [hk, ↓reduceIte, integral_zero] at ht_dom ⊢
  · refine ht_dom.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioo (0 : ℝ) 1) (a := (0 : ℝ))] with ε hε
    exact (integral_exp_rpow_mul_cutoff_eq_iterate_adjStep hs hlam hp hq hδ ha hφ 1 χ 0 l ε hε
      (Or.inr rfl)).symm
  · refine ht_dom.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioo (0 : ℝ) 1) (a := (0 : ℝ))] with ε hε
    exact (integral_exp_rpow_mul_cutoff_eq_iterate_adjStep hs hlam hp hq hδ ha hφ 1 χ k l ε hε
      (Or.inr rfl)).symm

/-- Part (iii) of Theorem 3.3: for `k ≠ 0`, the full `(0, ∞)` cutoff integral converges to `0`. -/
theorem thm_Lax02_part3 {s lam p q τ δ : ℝ} (hs : s = 1 ∨ s = -1) (hlam : 0 < lam)
    (hp : 0 < p) (hq : 0 < q) (hδ : -1 ≤ δ) (hδp : δ < p - 1) {a : ℝ → ℂ}
    (ha : InClassA τ δ a) {k : ℕ} (hk : k ≠ 0) (χ : 𝓢(ℝ, ℂ)) (hχ : χ 0 = 1) :
    (∀ ε ∈ Ioo (0 : ℝ) 1, IntegrableOn (fun x : ℝ ↦
      Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
        (((x ^ (q - 1) : ℝ) : ℂ) *
          (a x * iteratedDeriv k (fun y ↦ χ (ε * y)) x))) (Ioi 0)) ∧
    Tendsto (fun ε : ℝ ↦ ∫ x in Ioi 0,
      Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
        (((x ^ (q - 1) : ℝ) : ℂ) *
          (a x * iteratedDeriv k (fun y ↦ χ (ε * y)) x)))
      (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 0) := by
  obtain ⟨φ, hφ⟩ := exists_hasUnitCutoff
  obtain ⟨hint1, _, ht1⟩ :=
    thm_Lax02_part1 (s := s) (lam := lam) (p := p) (q := q) hq ha hφ χ hχ k
  have ht2 := thm_Lax02_part2 hs hlam hp hq hδ hδp ha hφ χ hχ k (le_refl (indexLpq p q τ δ))
  have hint2 : ∀ ε ∈ Ioo (0 : ℝ) 1, IntegrableOn (fun x : ℝ ↦
      Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
        (((x ^ (q - 1) : ℝ) : ℂ) *
          (a x * psiCutoff 1 φ x * iteratedDeriv k (fun y ↦ χ (ε * y)) x))) (Ioi 0) :=
    fun ε hε ↦ by
      simpa using integrableOn_exp_iterate_adjStep_cutoff hs hlam hp hq hδ ha hφ 1 χ k 0 ε hε
        (Or.inr rfl)
  have hsum_fn (ε x : ℝ) :
      Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
          (((x ^ (q - 1) : ℝ) : ℂ) * (a x * iteratedDeriv k (fun y ↦ χ (ε * y)) x)) =
        Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
            (((x ^ (q - 1) : ℝ) : ℂ) *
              (a x * φ x * iteratedDeriv k (fun y ↦ χ (ε * y)) x)) +
          Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
            (((x ^ (q - 1) : ℝ) : ℂ) *
              (a x * psiCutoff 1 φ x * iteratedDeriv k (fun y ↦ χ (ε * y)) x)) := by
    rw [psiCutoff_one]; ring
  refine ⟨fun ε hε ↦ ((hint1 ε hε).add (hint2 ε hε)).congr_fun
    (fun x _ ↦ (hsum_fn ε x).symm) measurableSet_Ioi, ?_⟩
  simp only [hk, ↓reduceIte] at ht1 ht2
  have hadd : Tendsto (fun ε : ℝ ↦ ∫ x in Ioi 0,
      Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
        (((x ^ (q - 1) : ℝ) : ℂ) *
          (a x * iteratedDeriv k (fun y ↦ χ (ε * y)) x)))
      (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 (0 + 0)) := by
    refine (ht1.add ht2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [← integral_add (hint1 ε hε) (hint2 ε hε)]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ (hsum_fn ε x).symm
  rwa [add_zero] at hadd

/-! ### Theorem 3.3 (iv)–(v): Existence, representation, bounds, and reduction -/

private lemma hasOscillatoryIntegralOn_tildeI_of_cutoff {s lam p q τ δ r : ℝ}
    (hs : s = 1 ∨ s = -1) (hlam : 0 < lam) (hp : 0 < p) (hq : 0 < q) (hδ : -1 ≤ δ)
    (hδp : δ < p - 1) {a φ : ℝ → ℂ} (ha : InClassA τ δ a) (hφ : HasUnitCutoff r φ)
    {l : ℕ} (hl : indexLpq p q τ δ ≤ l) :
    HasOscillatoryIntegralOn (Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ p)
      (fun x : ℝ ↦ ((x ^ (q - 1) : ℝ) : ℂ) * a x) (s * lam)
      ((∫ x in Ioi 0,
        Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
          (((x ^ (q - 1) : ℝ) : ℂ) * (a x * φ x))) +
       (∫ x in Ioi 0,
        Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
          (adjStep s lam p)^[l]
            (fun t : ℝ ↦ ((t ^ (q - 1) : ℝ) : ℂ) * (a t * psiCutoff 1 φ t)) x)) := by
  have hint2 (χ : 𝓢(ℝ, ℂ)) (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1) : IntegrableOn (fun x : ℝ ↦
      Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
        (((x ^ (q - 1) : ℝ) : ℂ) *
          (a x * psiCutoff 1 φ x * iteratedDeriv 0 (fun y ↦ χ (ε * y)) x))) (Ioi 0) := by
    simpa using integrableOn_exp_iterate_adjStep_cutoff hs hlam hp hq hδ ha hφ 1 χ 0 0 ε hε
      (Or.inr rfl)
  refine ⟨fun χ hχ ε hε ↦ ?_, fun χ hχ ↦ ?_⟩
  · obtain ⟨hint1, _, _⟩ :=
      thm_Lax02_part1 (s := s) (lam := lam) (p := p) (q := q) hq ha hφ χ hχ 0
    refine ((hint1 ε hε).add (hint2 χ ε hε)).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp only [Pi.add_apply]
    rw [exp_phase_eq, smul_eq_mul, iteratedDeriv_zero, psiCutoff_one]; ring
  · obtain ⟨hint1, _, ht1⟩ :=
      thm_Lax02_part1 (s := s) (lam := lam) (p := p) (q := q) hq ha hφ χ hχ 0
    have ht2 := thm_Lax02_part2 hs hlam hp hq hδ hδp ha hφ χ hχ 0 hl
    simp only [↓reduceIte] at ht1 ht2
    refine (ht1.add ht2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [← integral_add (hint1 ε hε) (hint2 χ ε hε)]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [exp_phase_eq, smul_eq_mul, iteratedDeriv_zero, psiCutoff_one]; ring

/-- Cutoff-plus-adjoint representation in Theorem 3.3 (iv): for any unit cutoff `φ` and any
`l ≥ indexLpq p q τ δ`, `tildeI` splits into a compact cutoff integral plus an `l`-fold
`adjStep` integral on `(0, ∞)`. -/
theorem tildeI_eq_cutoff_add_adjStep {s lam p q τ δ r : ℝ} (hs : s = 1 ∨ s = -1)
    (hlam : 0 < lam) (hp : 0 < p) (hq : 0 < q) (hδ : -1 ≤ δ) (hδp : δ < p - 1)
    {a φ : ℝ → ℂ} (ha : InClassA τ δ a) (hφ : HasUnitCutoff r φ) {l : ℕ}
    (hl : indexLpq p q τ δ ≤ l) :
    tildeI s p q a lam =
      (∫ x in Ioi 0,
        Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
          (((x ^ (q - 1) : ℝ) : ℂ) * (a x * φ x))) +
      (∫ x in Ioi 0,
        Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
          (adjStep s lam p)^[l]
            (fun t : ℝ ↦ ((t ^ (q - 1) : ℝ) : ℂ) * (a t * psiCutoff 1 φ t)) x) := by
  rw [tildeI_def]
  exact (hasOscillatoryIntegralOn_tildeI_of_cutoff hs hlam hp hq hδ hδp ha hφ
    hl).oscillatoryIntegralOn_eq

/-- Existence of the half-line oscillatory integral `tildeI` (Theorem 3.3 (iv)). -/
theorem hasOscillatoryIntegralOn_tildeI {s lam p q τ δ : ℝ} (hs : s = 1 ∨ s = -1)
    (hlam : 0 < lam) (hp : 0 < p) (hq : 0 < q) (hδ : -1 ≤ δ) (hδp : δ < p - 1)
    {a : ℝ → ℂ} (ha : InClassA τ δ a) :
    HasOscillatoryIntegralOn (Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ p)
      (fun x : ℝ ↦ ((x ^ (q - 1) : ℝ) : ℂ) * a x) (s * lam) (tildeI s p q a lam) := by
  obtain ⟨φ, hφ⟩ := exists_hasUnitCutoff
  rw [tildeI_eq_cutoff_add_adjStep hs hlam hp hq hδ hδp ha hφ (le_refl (indexLpq p q τ δ))]
  exact hasOscillatoryIntegralOn_tildeI_of_cutoff hs hlam hp hq hδ hδp ha hφ le_rfl

/-- Repaired bound for Theorem 3.3 (iv): for any `l ≥ indexLpq p q τ δ`,
`‖tildeI s p q a lam‖ ≤ C * (1 + lam ^ (-l)) * symbolSeminorm τ δ l a` uniformly in
`a ∈ A^τ_δ(ℝ)`, `s = ± 1`, and `lam > 0`. -/
theorem norm_tildeI_le {p q τ δ : ℝ} (hp : 0 < p) (hq : 0 < q) (hδ : -1 ≤ δ)
    (hδp : δ < p - 1) {l : ℕ} (hl : indexLpq p q τ δ ≤ l) :
    ∃ C > 0, ∀ {a : ℝ → ℂ}, InClassA τ δ a → ∀ {s : ℝ}, s = 1 ∨ s = -1 →
      ∀ {lam : ℝ}, 0 < lam →
        ‖tildeI s p q a lam‖ ≤ C * (1 + lam ^ (-(l : ℝ))) * symbolSeminorm τ δ l a := by
  obtain ⟨φ, hφ⟩ := exists_hasUnitCutoff
  obtain ⟨C₀, _, hbd⟩ := norm_iterate_adjStep_rpow_mul_psi_le (q := q) (τ := τ) hp hδ hφ l
  let C₁ : ℝ := (sSup ((fun y : ℝ ↦ jpBracket1D y ^ τ * ‖φ y‖) '' Icc 0 2) ⊔ 0) *
    ∫ x in Ioc (0 : ℝ) 2, x ^ (q - 1)
  let I_jp : ℝ := ∫ x in Ioi (0 : ℝ), jpBracket1D x ^ (posPart (q + τ) - 1 - (p - 1 - δ) * l)
  let C₂ : ℝ := C₀ * I_jp
  let C : ℝ := max C₁ C₂ + 1
  have hC₁_nn : 0 ≤ C₁ := mul_nonneg le_sup_right
    (setIntegral_nonneg measurableSet_Ioc fun x hx ↦ (Real.rpow_pos_of_pos hx.1 _).le)
  have hC_pos : 0 < C := by
    have : 0 ≤ max C₁ C₂ := le_trans hC₁_nn (le_max_left C₁ C₂)
    linarith
  refine ⟨C, hC_pos, fun {a} ha {s} hs {lam} hlam ↦ ?_⟩
  rw [tildeI_eq_cutoff_add_adjStep hs hlam hp hq hδ hδp ha hφ hl]
  obtain ⟨_, _, _, hcut_le⟩ := integrableOn_rpow_cutoff_Ioi (q := q) hq ha hφ
  have hS : 0 ≤ symbolSeminorm τ δ l a := symbolSeminorm_nonneg τ δ l a
  have hI₁ : ‖∫ x in Ioi 0,
      Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
        (((x ^ (q - 1) : ℝ) : ℂ) * (a x * φ x))‖ ≤ C₁ * symbolSeminorm τ δ l a :=
    (hcut_le s lam p).trans
      (mul_le_mul_of_nonneg_left (symbolSeminorm_mono (τ := τ) (δ := δ) (Nat.zero_le l) a) hC₁_nn)
  have hI₂ : ‖∫ x in Ioi 0,
      Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
        (adjStep s lam p)^[l]
          (fun t : ℝ ↦ ((t ^ (q - 1) : ℝ) : ℂ) * (a t * psiCutoff 1 φ t)) x‖ ≤
      C₂ * lam ^ (-(l : ℝ)) * symbolSeminorm τ δ l a := by
    have hint_jp : IntegrableOn (fun x : ℝ ↦
        jpBracket1D x ^ (posPart (q + τ) - 1 - (p - 1 - δ) * l)) (Ioi 0) :=
      (integrable_jpBracket1D_rpow
        (posPart_sub_one_sub_mul_indexLpq_lt_neg_one hδp hl)).integrableOn
    have hint_psi := integrableOn_exp_iterate_adjStep_psi hs hlam hp hδ hδp ha hφ hl
    have hle := (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hint_psi.norm
      (hint_jp.const_mul (C₀ * lam ^ (-(l : ℝ)) * symbolSeminorm τ δ l a)) measurableSet_Ioi
      fun x hx ↦ by rw [norm_mul, norm_exp_phase_of_real, one_mul]; exact hbd ha hs hlam hx)
    refine hle.trans_eq ?_; rw [integral_const_mul]; dsimp only [C₂, I_jp]; ring
  have hlam_nn : 0 ≤ lam ^ (-(l : ℝ)) := (Real.rpow_pos_of_pos hlam _).le
  have hC₁C : C₁ ≤ C := (le_max_left C₁ C₂).trans (by linarith)
  have hC₂C : C₂ ≤ C := (le_max_right C₁ C₂).trans (by linarith)
  calc ‖_ + _‖
      ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ C₁ * symbolSeminorm τ δ l a + C₂ * lam ^ (-(l : ℝ)) * symbolSeminorm τ δ l a :=
        add_le_add hI₁ hI₂
    _ ≤ C * symbolSeminorm τ δ l a + C * lam ^ (-(l : ℝ)) * symbolSeminorm τ δ l a :=
        add_le_add (mul_le_mul_of_nonneg_right hC₁C hS)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₂C hlam_nn) hS)
    _ = C * (1 + lam ^ (-(l : ℝ))) * symbolSeminorm τ δ l a := by ring

/-- Uniform bound in Theorem 3.3 (iv) for `lam ≥ 1`:
`‖tildeI s p q a lam‖ ≤ C * symbolSeminorm τ δ l a`. -/
theorem norm_tildeI_le_of_one_le {p q τ δ : ℝ} (hp : 0 < p) (hq : 0 < q) (hδ : -1 ≤ δ)
    (hδp : δ < p - 1) {l : ℕ} (hl : indexLpq p q τ δ ≤ l) :
    ∃ C > 0, ∀ {a : ℝ → ℂ}, InClassA τ δ a → ∀ {s : ℝ}, s = 1 ∨ s = -1 →
      ∀ {lam : ℝ}, 1 ≤ lam → ‖tildeI s p q a lam‖ ≤ C * symbolSeminorm τ δ l a := by
  obtain ⟨C, _, hbd⟩ := norm_tildeI_le hp hq hδ hδp hl
  refine ⟨2 * C, by positivity, fun {a} ha {s} hs {lam} hlam ↦ ?_⟩
  have hpow : lam ^ (-(l : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hlam (by simp)
  refine (hbd ha hs (zero_lt_one.trans_le hlam)).trans ?_
  calc C * (1 + lam ^ (-(l : ℝ))) * symbolSeminorm τ δ l a
      ≤ C * (1 + 1) * symbolSeminorm τ δ l a := by
        gcongr; exact symbolSeminorm_nonneg τ δ l a
    _ = (2 * C) * symbolSeminorm τ δ l a := by ring

private lemma integrableOn_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {A : Set ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) A) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) A ∧
      ∫ x in A, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in A, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    have h1 := hf a (Finset.mem_insert_self a u)
    obtain ⟨h2_int, h2_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    refine ⟨h1.add h2_int, ?_⟩
    rw [integral_add h1 h2_int, h2_eq]

/-- Algebraic reduction in Theorem 3.3 (v) for `p < q`: integrating by parts `l₀ = [q / p)` times
expresses `tildeI s p q a lam` as a linear combination of `tildeI` on `iteratedDeriv j a`. -/
theorem tildeI_eq_sum_iteratedDeriv_of_lt {s lam p q τ δ : ℝ} (hs : s = 1 ∨ s = -1)
    (hlam : 0 < lam) (hp : 0 < p) (hpq : p < q) (hδ : -1 ≤ δ) (hδp : δ < p - 1)
    {a : ℝ → ℂ} (ha : InClassA τ δ a) :
    tildeI s p q a lam =
      ((s : ℂ) * Complex.I / ((lam : ℂ) * (p : ℂ))) ^ indexL0 p q *
        ∑ j ∈ Finset.range (indexL0 p q + 1), (adjCoeff p q (indexL0 p q) j : ℂ) *
          tildeI s p (q - p * (indexL0 p q : ℝ) + j) (iteratedDeriv j a) lam := by
  have hq : 0 < q := hp.trans hpq
  set l₀ : ℕ := indexL0 p q
  have hq_sub : 0 < q - p * (l₀ : ℝ) := q_sub_p_mul_indexL0_pos hp hq
  have hqj_pos (j : ℕ) : 0 < q - p * (l₀ : ℝ) + (j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
  obtain ⟨χ, hχ⟩ := exists_cutoff_schwartz ℝ
  obtain ⟨φ, hφ⟩ := exists_hasUnitCutoff
  have hLHS := (hasOscillatoryIntegralOn_tildeI hs hlam hp hq hδ hδp ha).tendsto_cutoff χ hχ
  have hRHS_lim :
      Tendsto (fun ε : ℝ ↦ ((s : ℂ) * Complex.I / ((lam : ℂ) * (p : ℂ))) ^ l₀ *
          ∑ j ∈ Finset.range (l₀ + 1), (adjCoeff p q l₀ j : ℂ) *
            ∑ i ∈ Finset.range (j + 1), (j.choose i : ℂ) * ∫ x in Ioi 0,
              Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
                (((x ^ (q - p * (l₀ : ℝ) + (j : ℝ) - 1) : ℝ) : ℂ) *
                  (iteratedDeriv i a x * iteratedDeriv (j - i) (fun y ↦ χ (ε * y)) x)))
        (𝓝[Ioo (0 : ℝ) 1] 0)
        (𝓝 (((s : ℂ) * Complex.I / ((lam : ℂ) * (p : ℂ))) ^ l₀ *
          ∑ j ∈ Finset.range (l₀ + 1), (adjCoeff p q l₀ j : ℂ) *
            tildeI s p (q - p * (l₀ : ℝ) + j) (iteratedDeriv j a) lam)) := by
    refine tendsto_const_nhds.mul (tendsto_finset_sum' _ fun j _ ↦ tendsto_const_nhds.mul ?_)
    have hterm (i : ℕ) (hi : i ∈ Finset.range (j + 1)) :
        Tendsto (fun ε : ℝ ↦ (j.choose i : ℂ) * ∫ x in Ioi 0,
            Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
              (((x ^ (q - p * (l₀ : ℝ) + (j : ℝ) - 1) : ℝ) : ℂ) *
                (iteratedDeriv i a x * iteratedDeriv (j - i) (fun y ↦ χ (ε * y)) x)))
          (𝓝[Ioo (0 : ℝ) 1] 0)
          (𝓝 (if i = j then tildeI s p (q - p * (l₀ : ℝ) + j) (iteratedDeriv j a) lam
            else 0)) := by
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
          iteratedDeriv_zero]
        have ht := (hasOscillatoryIntegralOn_tildeI hs hlam hp (hqj_pos i) hδ hδp
          (ha.iteratedDeriv i)).tendsto_cutoff χ hχ
        refine ht.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε _
        refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
        rw [exp_phase_eq, smul_eq_mul]; ring
      · simp only [hij, ↓reduceIte]
        have hij_lt : i < j := lt_of_le_of_ne (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) hij
        have ht := (thm_Lax02_part3 hs hlam hp (hqj_pos j) hδ hδp (ha.iteratedDeriv i)
          (Nat.sub_ne_zero_of_lt hij_lt) χ hχ).2
        simpa using (tendsto_const_nhds (x := (j.choose i : ℂ))).mul (ht.congr' (by
          filter_upwards [self_mem_nhdsWithin] with ε _
          refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
          rw [show q - p * (l₀ : ℝ) + (j : ℝ) - 1 = (q - p * (l₀ : ℝ) + (j : ℝ)) - 1 by ring]))
    have hsum := tendsto_finset_sum' (Finset.range (j + 1)) hterm
    rw [Finset.sum_ite_eq' (Finset.range (j + 1)) j] at hsum
    simpa [Finset.mem_range] using hsum
  have heq : (fun ε : ℝ ↦ ∫ x in Ioi 0,
        Complex.exp (Complex.I * (((s * lam : ℝ) : ℂ) * ((x ^ p : ℝ) : ℂ))) *
          (((x ^ (q - 1) : ℝ) : ℂ) * a x) * χ (ε • x)) =ᶠ[𝓝[Ioo (0 : ℝ) 1] 0]
      fun ε : ℝ ↦ ((s : ℂ) * Complex.I / ((lam : ℂ) * (p : ℂ))) ^ l₀ *
        ∑ j ∈ Finset.range (l₀ + 1), (adjCoeff p q l₀ j : ℂ) *
          ∑ i ∈ Finset.range (j + 1), (j.choose i : ℂ) * ∫ x in Ioi 0,
            Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
              (((x ^ (q - p * (l₀ : ℝ) + (j : ℝ) - 1) : ℝ) : ℂ) *
                (iteratedDeriv i a x * iteratedDeriv (j - i) (fun y ↦ χ (ε * y)) x)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hibp := integral_exp_rpow_mul_cutoff_eq_iterate_adjStep hs hlam hp hq hδ ha hφ 0 χ 0 l₀
      ε hε (Or.inl ⟨hpq, rfl, (indexL0_cast_eq hp hq).le⟩)
    have hlhs_eq : ∫ x in Ioi 0,
        Complex.exp (Complex.I * (((s * lam : ℝ) : ℂ) * ((x ^ p : ℝ) : ℂ))) *
          (((x ^ (q - 1) : ℝ) : ℂ) * a x) * χ (ε • x) =
        ∫ x in Ioi 0,
          Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
            (((x ^ (q - 1) : ℝ) : ℂ) *
              (a x * psiCutoff 0 φ x * iteratedDeriv 0 (fun y ↦ χ (ε * y)) x)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [exp_phase_eq, smul_eq_mul, psiCutoff_zero, mul_one, iteratedDeriv_zero]; ring
    rw [hlhs_eq, hibp]
    have hbody : ∫ x in Ioi 0,
        Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
          (adjStep s lam p)^[l₀] (fun t : ℝ ↦ ((t ^ (q - 1) : ℝ) : ℂ) *
            (a t * psiCutoff 0 φ t * iteratedDeriv 0 (fun y ↦ χ (ε * y)) t)) x =
        ((s : ℂ) * Complex.I / ((lam : ℂ) * (p : ℂ))) ^ l₀ *
          ∫ x in Ioi 0, ∑ j ∈ Finset.range (l₀ + 1), (adjCoeff p q l₀ j : ℂ) *
            ∑ i ∈ Finset.range (j + 1), (j.choose i : ℂ) *
              (Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
                (((x ^ (q - p * (l₀ : ℝ) + (j : ℝ) - 1) : ℝ) : ℂ) *
                  (iteratedDeriv i a x * iteratedDeriv (j - i) (fun y ↦ χ (ε * y)) x))) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      rw [iterate_adjStep_rpow_mul_cutoff hlam.ne' hp.ne' l₀ ha.1 hφ 0 χ 0 ε hx]
      have hfn : (fun t ↦ a t * psiCutoff 0 φ t * iteratedDeriv 0 (fun y ↦ χ (ε * y)) t) =
          fun t ↦ a t * iteratedDeriv 0 (fun y ↦ χ (ε * y)) t := by ext t; simp [psiCutoff_zero]
      rw [hfn, mul_left_comm]; congr 1
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [iteratedDeriv_fun_mul (ha.1.contDiffAt.of_le (by simp))
        ((contDiff_iteratedDeriv_dilated χ 0 ε).contDiffAt.of_le (by simp))]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [iteratedDeriv_zero]
      rw [show q - 1 - p * (l₀ : ℝ) + (j : ℝ) = q - p * (l₀ : ℝ) + (j : ℝ) - 1 by ring]; ring
    rw [hbody]; congr 1
    have hint_ij (j : ℕ) (i : ℕ) (hi : i ∈ Finset.range (j + 1)) :
        IntegrableOn (fun x : ℝ ↦ (j.choose i : ℂ) *
          (Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
            (((x ^ (q - p * (l₀ : ℝ) + (j : ℝ) - 1) : ℝ) : ℂ) *
              (iteratedDeriv i a x * iteratedDeriv (j - i) (fun y ↦ χ (ε * y)) x)))) (Ioi 0) := by
      refine Integrable.const_mul ?_ _
      by_cases hij : i = j
      · subst hij; simp only [Nat.sub_self, iteratedDeriv_zero]
        refine ((hasOscillatoryIntegralOn_tildeI hs hlam hp (hqj_pos i) hδ hδp
          (ha.iteratedDeriv i)).integrable_cutoff χ hχ ε hε).congr_fun (fun x _ ↦ ?_)
          measurableSet_Ioi
        dsimp only; rw [exp_phase_eq, smul_eq_mul]; ring
      · have hij_lt : i < j := lt_of_le_of_ne (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) hij
        refine ((thm_Lax02_part3 hs hlam hp (hqj_pos j) hδ hδp (ha.iteratedDeriv i)
          (Nat.sub_ne_zero_of_lt hij_lt) χ hχ).1 ε hε).congr_fun (fun _ _ ↦ rfl)
          measurableSet_Ioi
    have hint_j (j : ℕ) : IntegrableOn (fun x : ℝ ↦ (adjCoeff p q l₀ j : ℂ) *
        ∑ i ∈ Finset.range (j + 1), (j.choose i : ℂ) *
          (Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
            (((x ^ (q - p * (l₀ : ℝ) + (j : ℝ) - 1) : ℝ) : ℂ) *
              (iteratedDeriv i a x * iteratedDeriv (j - i) (fun y ↦ χ (ε * y)) x)))) (Ioi 0) :=
      (integrableOn_finset_sum' _ fun i hi ↦ hint_ij j i hi).1.const_mul _
    rw [(integrableOn_finset_sum' _ fun j _ ↦ hint_j j).2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, (integrableOn_finset_sum' _ fun i hi ↦ hint_ij j i hi).2]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [integral_const_mul]
  exact @tendsto_nhds_unique _ _ _ _ _ _ _ _ nhdsWithin_Ioo_zero_one_neBot
    (hLHS.congr' heq) hRHS_lim

/-- Decay bound in Theorem 3.3 (v) for `p < q` and `1 ≤ lam`:
`‖tildeI s p q a lam‖ ≤ C * symbolSeminorm τ δ (indexL0 p q + indexLpq p q τ δ) a *
lam ^ (-((q - p) / p))`. -/
theorem norm_tildeI_le_rpow_of_lt {p q τ δ : ℝ} (hp : 0 < p) (hpq : p < q) (hδ : -1 ≤ δ)
    (hδp : δ < p - 1) :
    ∃ C > 0, ∀ {a : ℝ → ℂ}, InClassA τ δ a → ∀ {s : ℝ}, s = 1 ∨ s = -1 →
      ∀ {lam : ℝ}, 1 ≤ lam →
        ‖tildeI s p q a lam‖ ≤
          C * symbolSeminorm τ δ (indexL0 p q + indexLpq p q τ δ) a * lam ^ (-((q - p) / p)) := by
  have hq : 0 < q := hp.trans hpq
  set l₀ : ℕ := indexL0 p q
  have hq_sub : 0 < q - p * (l₀ : ℝ) := q_sub_p_mul_indexL0_pos hp hq
  have hqj_pos (j : ℕ) : 0 < q - p * (l₀ : ℝ) + (j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
  let w : ℕ → ℕ := fun j ↦ indexLpq p (q - p * (l₀ : ℝ) + (j : ℝ)) (τ + δ * (j : ℝ)) δ
  have hw_le {j : ℕ} (hj : j ≤ l₀) : w j ≤ indexLpq p q τ δ := by
    dsimp only [w]; rw [indexLpq_def, indexLpq_def]
    refine Nat.add_le_add_right (Nat.floor_mono (div_le_div_of_nonneg_right ?_ (by linarith))) 1
    have h1δ : 0 ≤ 1 + δ := by linarith
    have hj_r : (j : ℝ) ≤ (l₀ : ℝ) := Nat.cast_le.2 hj
    have hsum : q - p * (l₀ : ℝ) + (j : ℝ) + (τ + δ * (j : ℝ)) ≤ q + τ := by
      calc q - p * (l₀ : ℝ) + (j : ℝ) + (τ + δ * (j : ℝ))
          = q + τ - p * (l₀ : ℝ) + (1 + δ) * (j : ℝ) := by ring
        _ ≤ q + τ - p * (l₀ : ℝ) + (1 + δ) * (l₀ : ℝ) := by gcongr
        _ = q + τ - (p - 1 - δ) * (l₀ : ℝ) := by ring
        _ ≤ q + τ := sub_le_self _ (mul_nonneg (by linarith) (Nat.cast_nonneg l₀))
    rw [posPart_def, posPart_def]; exact max_le_max hsum le_rfl
  choose Cj hCj_pos hCj_bd using fun j : ℕ ↦
    norm_tildeI_le_of_one_le (τ := τ + δ * (j : ℝ)) hp (hqj_pos j) hδ hδp (le_refl (w j))
  let C : ℝ := p ^ (-(l₀ : ℝ)) * (∑ j ∈ Finset.range (l₀ + 1), |adjCoeff p q l₀ j| * Cj j) + 1
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (l₀ + 1), |adjCoeff p q l₀ j| * Cj j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (hCj_pos j).le
  have hC_pos : 0 < C := by
    have : 0 ≤ p ^ (-(l₀ : ℝ)) * (∑ j ∈ Finset.range (l₀ + 1), |adjCoeff p q l₀ j| * Cj j) :=
      mul_nonneg (Real.rpow_pos_of_pos hp _).le hsum_nn
    linarith
  refine ⟨C, hC_pos, fun {a} ha {s} hs {lam} hlam ↦ ?_⟩
  have hlam0 : 0 < lam := zero_lt_one.trans_le hlam
  rw [tildeI_eq_sum_iteratedDeriv_of_lt hs hlam0 hp hpq hδ hδp ha, norm_mul, norm_pow]
  have hs_norm : ‖(s : ℂ)‖ = 1 := by rcases hs with rfl | rfl <;> simp
  have hpref : ‖(s : ℂ) * Complex.I / ((lam : ℂ) * (p : ℂ))‖ ^ l₀ =
      p ^ (-(l₀ : ℝ)) * lam ^ (-(l₀ : ℝ)) := by
    rw [norm_div, norm_mul, norm_mul, hs_norm, Complex.norm_I, mul_one, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlam0, abs_of_pos hp,
      one_div, mul_inv, mul_pow, inv_pow, inv_pow, ← Real.rpow_natCast p l₀, ← Real.rpow_neg hp.le,
      ← Real.rpow_natCast lam l₀, ← Real.rpow_neg hlam0.le, mul_comm]
  have hlam_pow : lam ^ (-(l₀ : ℝ)) ≤ lam ^ (-((q - p) / p)) := by
    refine Real.rpow_le_rpow_of_exponent_le hlam ?_
    linarith [(indexL0_spec hp hq).1, show q / p - 1 = (q - p) / p by field_simp]
  have hS : 0 ≤ symbolSeminorm τ δ (l₀ + indexLpq p q τ δ) a := symbolSeminorm_nonneg _ _ _ _
  have hsum_le : ‖∑ j ∈ Finset.range (l₀ + 1), (adjCoeff p q l₀ j : ℂ) *
        tildeI s p (q - p * (l₀ : ℝ) + j) (iteratedDeriv j a) lam‖ ≤
      (∑ j ∈ Finset.range (l₀ + 1), |adjCoeff p q l₀ j| * Cj j) *
        symbolSeminorm τ δ (l₀ + indexLpq p q τ δ) a := by
    refine (norm_sum_le _ _).trans ?_; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjl : j ≤ l₀ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h2 : symbolSeminorm (τ + δ * (j : ℝ)) δ (w j) (iteratedDeriv j a) ≤
        symbolSeminorm τ δ (l₀ + indexLpq p q τ δ) a :=
      (symbolSeminorm_iteratedDeriv_le τ δ j (w j) a).trans
        (symbolSeminorm_mono (Nat.add_le_add hjl (hw_le hjl)) a)
    calc |adjCoeff p q l₀ j| * ‖tildeI s p (q - p * (l₀ : ℝ) + ↑j) (iteratedDeriv j a) lam‖
        ≤ |adjCoeff p q l₀ j| * (Cj j * symbolSeminorm τ δ (l₀ + indexLpq p q τ δ) a) :=
          mul_le_mul_of_nonneg_left ((hCj_bd j (ha.iteratedDeriv j) hs hlam).trans
            (mul_le_mul_of_nonneg_left h2 (hCj_pos j).le)) (abs_nonneg _)
      _ = |adjCoeff p q l₀ j| * Cj j * symbolSeminorm τ δ (l₀ + indexLpq p q τ δ) a := by ring
  rw [hpref]
  calc p ^ (-(l₀ : ℝ)) * lam ^ (-(l₀ : ℝ)) *
        ‖∑ j ∈ Finset.range (l₀ + 1), (adjCoeff p q l₀ j : ℂ) *
          tildeI s p (q - p * (l₀ : ℝ) + ↑j) (iteratedDeriv j a) lam‖
      ≤ p ^ (-(l₀ : ℝ)) * lam ^ (-(l₀ : ℝ)) *
          ((∑ j ∈ Finset.range (l₀ + 1), |adjCoeff p q l₀ j| * Cj j) *
            symbolSeminorm τ δ (l₀ + indexLpq p q τ δ) a) :=
        mul_le_mul_of_nonneg_left hsum_le
          (mul_nonneg (Real.rpow_pos_of_pos hp _).le (by positivity))
    _ = (p ^ (-(l₀ : ℝ)) * (∑ j ∈ Finset.range (l₀ + 1), |adjCoeff p q l₀ j| * Cj j)) *
          symbolSeminorm τ δ (l₀ + indexLpq p q τ δ) a * lam ^ (-(l₀ : ℝ)) := by ring
    _ ≤ C * symbolSeminorm τ δ (l₀ + indexLpq p q τ δ) a * lam ^ (-((q - p) / p)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hS) hlam_pow
          (Real.rpow_pos_of_pos hlam0 _).le (mul_nonneg hC_pos.le hS)

/-! ### Linearity and scaling for `tildeI` -/

/-- Additivity of `tildeI` for oscillatory-integrable amplitudes. -/
theorem tildeI_add {s p q lam : ℝ} {a b : ℝ → ℂ}
    (ha : HasOscillatoryIntegralOn (Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ p)
      (fun x : ℝ ↦ ((x ^ (q - 1) : ℝ) : ℂ) * a x) (s * lam) (tildeI s p q a lam))
    (hb : HasOscillatoryIntegralOn (Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ p)
      (fun x : ℝ ↦ ((x ^ (q - 1) : ℝ) : ℂ) * b x) (s * lam) (tildeI s p q b lam)) :
    tildeI s p q (fun x ↦ a x + b x) lam = tildeI s p q a lam + tildeI s p q b lam := by
  rw [tildeI_def]
  have hsum : (fun x : ℝ ↦ ((x ^ (q - 1) : ℝ) : ℂ) * (a x + b x)) =
      (fun x : ℝ ↦ ((x ^ (q - 1) : ℝ) : ℂ) * a x) +
        (fun x : ℝ ↦ ((x ^ (q - 1) : ℝ) : ℂ) * b x) := by ext x; simp [mul_add]
  rw [hsum]; exact (ha.add hb).oscillatoryIntegralOn_eq

/-- Scalar homogeneity of `tildeI`. -/
theorem tildeI_const_mul {s p q lam : ℝ} (c : ℂ) {a : ℝ → ℂ}
    (ha : HasOscillatoryIntegralOn (Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ p)
      (fun x : ℝ ↦ ((x ^ (q - 1) : ℝ) : ℂ) * a x) (s * lam) (tildeI s p q a lam)) :
    tildeI s p q (fun x ↦ c * a x) lam = c * tildeI s p q a lam := by
  rw [tildeI_def]
  have hsm : (fun x : ℝ ↦ ((x ^ (q - 1) : ℝ) : ℂ) * (c * a x)) =
      c • (fun x : ℝ ↦ ((x ^ (q - 1) : ℝ) : ℂ) * a x) := by ext x; simp [smul_eq_mul]; ring
  rw [hsm]; exact (ha.const_smul c).oscillatoryIntegralOn_eq

/-- Subtractivity of `tildeI`. -/
theorem tildeI_sub {s p q lam : ℝ} {a b : ℝ → ℂ}
    (ha : HasOscillatoryIntegralOn (Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ p)
      (fun x : ℝ ↦ ((x ^ (q - 1) : ℝ) : ℂ) * a x) (s * lam) (tildeI s p q a lam))
    (hb : HasOscillatoryIntegralOn (Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ p)
      (fun x : ℝ ↦ ((x ^ (q - 1) : ℝ) : ℂ) * b x) (s * lam) (tildeI s p q b lam)) :
    tildeI s p q (fun x ↦ a x - b x) lam = tildeI s p q a lam - tildeI s p q b lam := by
  have hb' : HasOscillatoryIntegralOn (Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ p)
      (fun x : ℝ ↦ ((x ^ (q - 1) : ℝ) : ℂ) * (-1 * b x)) (s * lam)
      (-1 * tildeI s p q b lam) := by
    have h := hb.const_smul (-1)
    have heq : (-1 : ℂ) • (fun x : ℝ ↦ ((x ^ (q - 1) : ℝ) : ℂ) * b x) =
        fun x : ℝ ↦ ((x ^ (q - 1) : ℝ) : ℂ) * (-1 * b x) := by ext x; simp [smul_eq_mul]
    rwa [heq] at h
  have hneg := tildeI_const_mul (-1) hb
  have hsub : (fun x : ℝ ↦ a x - b x) = fun x : ℝ ↦ a x + -1 * b x := by ext x; ring
  rw [hsub, tildeI_add ha (hneg ▸ hb'), hneg]
  ring

private lemma hasOscillatoryIntegralOn_tildeI_zero (s p q lam : ℝ) :
    HasOscillatoryIntegralOn (Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ p)
      (fun x : ℝ ↦ ((x ^ (q - 1) : ℝ) : ℂ) * (0 : ℂ)) (s * lam) 0 :=
  ⟨fun _ _ _ _ ↦ by simp, fun _ _ ↦ by simp⟩

private lemma hasOscillatoryIntegralOn_tildeI_sum {ι : Type*} (t : Finset ι) {s p q lam : ℝ}
    {f : ι → ℝ → ℂ}
    (hf : ∀ k ∈ t, HasOscillatoryIntegralOn (Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ p)
      (fun x : ℝ ↦ ((x ^ (q - 1) : ℝ) : ℂ) * f k x) (s * lam) (tildeI s p q (f k) lam)) :
    HasOscillatoryIntegralOn (Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ p)
      (fun x : ℝ ↦ ((x ^ (q - 1) : ℝ) : ℂ) * ∑ k ∈ t, f k x) (s * lam)
      (tildeI s p q (fun x ↦ ∑ k ∈ t, f k x) lam) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have h0 := (hasOscillatoryIntegralOn_tildeI_zero s p q lam).oscillatoryIntegralOn_eq
    rw [← tildeI_def] at h0
    simp only [Finset.sum_empty, h0]
    exact hasOscillatoryIntegralOn_tildeI_zero s p q lam
  | insert k t hk ih =>
    have hf_t : ∀ j ∈ t, HasOscillatoryIntegralOn (Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ p)
        (fun x : ℝ ↦ ((x ^ (q - 1) : ℝ) : ℂ) * f j x) (s * lam) (tildeI s p q (f j) lam) :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have h1 := hf k (Finset.mem_insert_self k t)
    have h2 := ih hf_t
    have heq := tildeI_add h1 h2
    have hadd := h1.add h2
    simp only [Finset.sum_insert hk] at heq ⊢
    rw [heq]
    refine ⟨fun χ hχ ε hε ↦ (hadd.integrable_cutoff χ hχ ε hε).congr_fun
      (fun x _ ↦ by simp [mul_add]) measurableSet_Ioi, fun χ hχ ↦ ?_⟩
    refine (hadd.tendsto_cutoff χ hχ).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by simp [mul_add]

/-- Finite-sum linearity of `tildeI`. -/
theorem tildeI_sum {ι : Type*} (t : Finset ι) {s p q lam : ℝ} {f : ι → ℝ → ℂ}
    (hf : ∀ k ∈ t, HasOscillatoryIntegralOn (Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ p)
      (fun x : ℝ ↦ ((x ^ (q - 1) : ℝ) : ℂ) * f k x) (s * lam) (tildeI s p q (f k) lam)) :
    tildeI s p q (fun x ↦ ∑ k ∈ t, f k x) lam = ∑ k ∈ t, tildeI s p q (f k) lam := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]; rw [tildeI_def]
    exact (hasOscillatoryIntegralOn_tildeI_zero s p q lam).oscillatoryIntegralOn_eq
  | insert k t hk ih =>
    have hf_t : ∀ j ∈ t, HasOscillatoryIntegralOn (Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ p)
        (fun x : ℝ ↦ ((x ^ (q - 1) : ℝ) : ℂ) * f j x) (s * lam) (tildeI s p q (f j) lam) :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hk]
    rw [tildeI_add (hf k (Finset.mem_insert_self k t))
      (hasOscillatoryIntegralOn_tildeI_sum t hf_t), ih hf_t]

/-- Parameter scaling for `tildeI` with constant amplitude `1`:
$\tilde{I}_{p,q}^s[1](\lambda) = \lambda^{-q/p} \tilde{I}_{p,q}^s[1](1)$. -/
theorem tildeI_const_one_scaling {s p q lam : ℝ} (hs : s = 1 ∨ s = -1) (hlam : 0 < lam)
    (hp : 0 < p) (hq : 0 < q) :
    tildeI s p q (fun _ ↦ (1 : ℂ)) lam =
      ((lam ^ (-(q / p)) : ℝ) : ℂ) * tildeI s p q (fun _ ↦ (1 : ℂ)) 1 := by
  have h1 := hasOscillatoryIntegralOn_tildeI (τ := 0) (δ := -1) hs hlam hp hq le_rfl
    (by linarith) inClassA_one
  have h2 := hasOscillatoryIntegralOn_tildeI (τ := 0) (δ := -1) hs zero_lt_one hp hq le_rfl
    (by linarith) inClassA_one
  obtain ⟨χ, hχ⟩ := exists_cutoff_schwartz ℝ
  let c : ℝ := lam ^ (-(1 / p))
  have hc : 0 < c := Real.rpow_pos_of_pos hlam _
  let χ₁ : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne')) χ
  have hχ₁ : χ₁ 0 = 1 := by change χ (c • 0) = 1; simp [hχ]
  have ht_lhs := h1.tendsto_cutoff χ hχ
  have ht_rhs := (h2.tendsto_cutoff χ₁ hχ₁).const_mul ((lam ^ (-(q / p)) : ℝ) : ℂ)
  have heq : (fun ε : ℝ ↦ ∫ x in Ioi 0,
        Complex.exp (Complex.I * (((s * lam : ℝ) : ℂ) * ((x ^ p : ℝ) : ℂ))) *
          (((x ^ (q - 1) : ℝ) : ℂ) * 1) * χ (ε • x)) =
      fun ε : ℝ ↦ ((lam ^ (-(q / p)) : ℝ) : ℂ) * ∫ y in Ioi 0,
        Complex.exp (Complex.I * (((s * 1 : ℝ) : ℂ) * ((y ^ p : ℝ) : ℂ))) *
          (((y ^ (q - 1) : ℝ) : ℂ) * 1) * χ₁ (ε • y) := by
    ext ε
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    have hcov := Measure.integral_comp_smul (μ := volume)
      (fun x : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun z ↦
        Complex.exp (Complex.I * (((s * lam : ℝ) : ℂ) * ((z ^ p : ℝ) : ℂ))) *
          (((z ^ (q - 1) : ℝ) : ℂ) * 1) * χ (ε • z)) x) c
    simp only [Module.finrank_self, pow_one, abs_inv, abs_of_pos hc] at hcov
    have hcov' : ∫ x : ℝ, (Ioi (0 : ℝ)).indicator (fun z ↦
          Complex.exp (Complex.I * (((s * lam : ℝ) : ℂ) * ((z ^ p : ℝ) : ℂ))) *
            (((z ^ (q - 1) : ℝ) : ℂ) * 1) * χ (ε • z)) x =
        (c : ℂ) * ∫ y : ℝ, (Ioi (0 : ℝ)).indicator (fun z ↦
          Complex.exp (Complex.I * (((s * lam : ℝ) : ℂ) * ((z ^ p : ℝ) : ℂ))) *
            (((z ^ (q - 1) : ℝ) : ℂ) * 1) * χ (ε • z)) (c • y) := by
      have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
      rw [hcov, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
    rw [hcov', ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [smul_eq_mul (a := c)]
    by_cases hy : y ∈ Ioi (0 : ℝ)
    · have hcy : c * y ∈ Ioi (0 : ℝ) := mul_pos hc hy
      simp only [Set.indicator_of_mem hy, Set.indicator_of_mem hcy]
      have hcp : lam * (c * y) ^ p = y ^ p := by
        rw [Real.mul_rpow hc.le hy.le, ← mul_assoc,
          show lam * c ^ p = 1 from by
            dsimp only [c]; rw [← Real.rpow_mul hlam.le, show -(1 / p) * p = -1 by field_simp,
              Real.rpow_neg_one, mul_inv_cancel₀ hlam.ne'], one_mul]
      have hcq : c * (c * y) ^ (q - 1) = lam ^ (-(q / p)) * y ^ (q - 1) := by
        have h1 : c * c ^ (q - 1) = c ^ q := by
          have := (Real.rpow_add hc 1 (q - 1)).symm; rwa [Real.rpow_one, add_sub_cancel] at this
        have h2 : c ^ q = lam ^ (-(q / p)) := by
          rw [← Real.rpow_mul hlam.le]; ring_nf
        rw [Real.mul_rpow hc.le hy.le, ← mul_assoc, h1, h2]
      have hχ₁_y : χ₁ (ε • y) = χ (ε • (c * y)) := by
        change χ (c * (ε * y)) = χ (ε * (c * y)); ring_nf
      rw [hχ₁_y,
        show Complex.exp (Complex.I * (((s * lam : ℝ) : ℂ) * (((c * y) ^ p : ℝ) : ℂ))) =
          Complex.exp (Complex.I * (((s * 1 : ℝ) : ℂ) * ((y ^ p : ℝ) : ℂ))) from by
          congr 1; push_cast
          rw [show (s : ℂ) * (lam : ℂ) * (((c * y) ^ p : ℝ) : ℂ) =
              (s : ℂ) * ((lam * (c * y) ^ p : ℝ) : ℂ) from by push_cast; ring, hcp]; ring,
        show (c : ℂ) * (Complex.exp (Complex.I * (((s * 1 : ℝ) : ℂ) * ((y ^ p : ℝ) : ℂ))) *
            ((((c * y) ^ (q - 1) : ℝ) : ℂ) * 1) * χ (ε • (c * y))) =
          (((c * (c * y) ^ (q - 1) : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * (((s * 1 : ℝ) : ℂ) * ((y ^ p : ℝ) : ℂ))) *
              1 * χ (ε • (c * y))) from by push_cast; ring, hcq]
      push_cast; ring
    · have hcy : c * y ∉ Ioi (0 : ℝ) := fun h ↦ hy (pos_of_mul_pos_right h hc.le)
      simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem hcy]
  rw [heq] at ht_lhs
  exact @tendsto_nhds_unique _ _ _ _ _ _ _ _ nhdsWithin_Ioo_zero_one_neBot ht_lhs ht_rhs

/-! ### Theorem 3.4 (i)–(iii): Full-line oscillatory integrals `tildeJ` -/

private lemma integral_eq_Ioi_add_Iio_neg {f : ℝ → ℂ} (hpos : IntegrableOn f (Ioi 0))
    (hneg : IntegrableOn (fun y ↦ f (-y)) (Ioi 0)) :
    Integrable f ∧ ∫ x : ℝ, f x = (∫ x in Ioi 0, f x) + ∫ y in Ioi 0, f (-y) := by
  have hmp : MeasurePreserving (Homeomorph.neg ℝ) volume volume :=
    Measure.measurePreserving_neg volume
  have hpre : (Homeomorph.neg ℝ) ⁻¹' Iio (0 : ℝ) = Ioi 0 := by ext x; simp
  have hiio_int : IntegrableOn f (Iio 0) := by
    rw [← hmp.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding, hpre]; exact hneg
  have hiic_int : IntegrableOn f (Iic 0) := hiio_int.congr_set_ae Iio_ae_eq_Iic.symm
  refine ⟨by rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]; exact hiic_int.union hpos,
    ?_⟩
  have hsplit : ∫ x : ℝ, f x = (∫ x in Iic 0, f x) + ∫ x in Ioi 0, f x := by
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hiic_int hpos]
  have hiic_eq : ∫ x in Iic 0, f x = ∫ y in Ioi 0, f (-y) := by
    rw [setIntegral_congr_set Iio_ae_eq_Iic.symm]
    have hset := hmp.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding f (Iio 0)
    rw [hpre] at hset; exact hset.symm
  rw [hsplit, hiic_eq, add_comm]

private lemma signPow_mul_mem {s : ℝ} (hs : s = 1 ∨ s = -1) (m : ℕ) :
    (signPow m : ℝ) * s = 1 ∨ (signPow m : ℝ) * s = -1 := by
  have hsp : signPow m = 1 ∨ signPow m = -1 := sq_eq_one_iff.mp (signPow_sq m)
  rcases hsp with h1 | h1 <;> rcases hs with h2 | h2 <;> simp [h1, h2]

private lemma neg_pow_eq_signPow (y : ℝ) (m : ℕ) :
    (-y) ^ m = (signPow m : ℝ) * y ^ (m : ℝ) := by
  rw [neg_pow, signPow_def, Real.rpow_natCast]; push_cast; ring

/-- Part (i) of Theorem 3.4: existence and standard Lebesgue integral representation for
`tildeJ` against the compactly supported cutoff `φ`. -/
theorem hasOscillatoryIntegral_tildeJ_cutoff {s lam : ℝ} (m : ℕ) {τ δ r : ℝ}
    {a φ : ℝ → ℂ} (ha : InClassA τ δ a) (hφ : HasUnitCutoff r φ) :
    HasOscillatoryIntegral (fun x : ℝ ↦ x ^ m) (fun x ↦ a x * φ x) (s * lam)
      (∫ x : ℝ, Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ m : ℝ) : ℂ))) *
        (a x * φ x)) := by
  have hint : Integrable (fun x : ℝ ↦ a x * φ x) :=
    (ha.continuous.mul hφ.contDiff.continuous).integrable_of_hasCompactSupport
      hφ.hasCompactSupport.mul_left
  have hosc := hasOscillatoryIntegral_of_integrable (continuous_pow m) hint (s * lam)
  have heq : ∫ x : ℝ, Complex.exp (Complex.I * (((s * lam : ℝ) : ℂ) * ((x ^ m : ℝ) : ℂ))) *
        (a x * φ x) =
      ∫ x : ℝ, Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ m : ℝ) : ℂ))) *
        (a x * φ x) :=
    integral_congr_ae (Eventually.of_forall fun x ↦
      congrArg (fun z : ℂ ↦ Complex.exp z * (a x * φ x)) (by push_cast; ring))
  rwa [heq] at hosc

/-- Value identity for `tildeJ` on `a * φ` (Theorem 3.4 (i)). -/
theorem tildeJ_cutoff_eq_integral {s lam : ℝ} (m : ℕ) {τ δ r : ℝ}
    {a φ : ℝ → ℂ} (ha : InClassA τ δ a) (hφ : HasUnitCutoff r φ) :
    tildeJ s m (fun x ↦ a x * φ x) lam =
      ∫ x : ℝ, Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ m : ℝ) : ℂ))) *
        (a x * φ x) := by
  rw [tildeJ_def]
  exact (hasOscillatoryIntegral_tildeJ_cutoff m ha hφ).oscillatoryIntegral_eq

private lemma integrableOn_psi_nat_halfLines {s lam : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hs : s = 1 ∨ s = -1) (hlam : 0 < lam) {τ δ r : ℝ} (hδ : -1 ≤ δ) (hδm : δ < (m : ℝ) - 1)
    {a φ : ℝ → ℂ} (ha : InClassA τ δ a) (hφ : HasUnitCutoff r φ) {l : ℕ}
    (hl : indexLpq (m : ℝ) 1 τ δ ≤ l) :
    let H : ℝ → ℂ := fun x ↦
      Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ m : ℝ) : ℂ))) *
        (adjStepNat s lam m)^[l] (fun t ↦ a t * psiCutoff 1 φ t) x
    IntegrableOn H (Ioi 0) ∧ IntegrableOn (fun y ↦ H (-y)) (Ioi 0) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  refine ⟨?_, ?_⟩
  · refine (integrableOn_exp_iterate_adjStep_psi hs hlam hm_pos hδ hδm ha hφ hl).congr_fun
      (fun x hx ↦ ?_) measurableSet_Ioi
    dsimp only; rw [Real.rpow_natCast, iterate_adjStepNat_eq_adjStep_pos s lam hm l _ hx]
    rw [show (fun t : ℝ ↦ ((t ^ (1 - 1 : ℝ) : ℝ) : ℂ) * (a t * psiCutoff 1 φ t)) =
      fun t ↦ a t * psiCutoff 1 φ t from funext fun t ↦ by simp]
  · refine (integrableOn_exp_iterate_adjStep_psi (signPow_mul_mem hs m) hlam hm_pos hδ hδm
      ha.comp_neg hφ.comp_neg hl).congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
    dsimp only; rw [neg_pow_eq_signPow y m, iterate_adjStepNat_neg_eq_adjStep s lam hm l _ hy]
    rw [show (fun t : ℝ ↦ ((t ^ (1 - 1 : ℝ) : ℝ) : ℂ) *
        (a (-t) * psiCutoff 1 (fun u ↦ φ (-u)) t)) =
      fun t ↦ a (-t) * psiCutoff 1 φ (-t) from funext fun t ↦ by simp [psiCutoff_one]]
    congr 2; push_cast; ring

/-- Part (ii) of Theorem 3.4: existence and `adjStepNat` integral representation for `tildeJ` on
`a * (1 - φ)` for any `l ≥ indexLpq m 1 τ δ`. -/
theorem hasOscillatoryIntegral_tildeJ_psi {s lam : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hs : s = 1 ∨ s = -1) (hlam : 0 < lam) {τ δ r : ℝ} (hδ : -1 ≤ δ) (hδm : δ < (m : ℝ) - 1)
    {a φ : ℝ → ℂ} (ha : InClassA τ δ a) (hφ : HasUnitCutoff r φ) {l : ℕ}
    (hl : indexLpq (m : ℝ) 1 τ δ ≤ l) :
    HasOscillatoryIntegral (fun x : ℝ ↦ x ^ m) (fun x ↦ a x * psiCutoff 1 φ x) (s * lam)
      (∫ x : ℝ, Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ m : ℝ) : ℂ))) *
        (adjStepNat s lam m)^[l] (fun t ↦ a t * psiCutoff 1 φ t) x) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hs' := signPow_mul_mem hs m
  let s' : ℝ := (signPow m : ℝ) * s
  let a_neg : ℝ → ℂ := fun y ↦ a (-y)
  let φ_neg : ℝ → ℂ := fun y ↦ φ (-y)
  have ha_neg : InClassA τ δ a_neg := ha.comp_neg
  have hφ_neg : HasUnitCutoff r φ_neg := hφ.comp_neg
  let H : ℝ → ℂ := fun x ↦
    Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ m : ℝ) : ℂ))) *
      (adjStepNat s lam m)^[l] (fun t ↦ a t * psiCutoff 1 φ t) x
  obtain ⟨hH_pos, hH_neg⟩ := integrableOn_psi_nat_halfLines hm hs hlam hδ hδm ha hφ hl
  obtain ⟨_, hH_split⟩ := integral_eq_Ioi_add_Iio_neg hH_pos hH_neg
  rw [hasOscillatoryIntegral_iff]
  have h_eps (χ : 𝓢(ℝ, ℂ)) (hχ : χ 0 = 1) (ε : ℝ) (hε : ε ∈ Ioo 0 1) :
      let χ_neg : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (LinearIsometryEquiv.neg ℝ (E := ℝ)).toContinuousLinearEquiv χ
      IntegrableOn (fun x : ℝ ↦
        Complex.exp (Complex.I * (((s * lam : ℝ) : ℂ) * ((x ^ m : ℝ) : ℂ))) *
          (a x * psiCutoff 1 φ x) * χ (ε • x)) (Ioi 0) ∧
      IntegrableOn (fun y : ℝ ↦
        Complex.exp (Complex.I * (((s * lam : ℝ) : ℂ) * (((-y) ^ m : ℝ) : ℂ))) *
          (a (-y) * psiCutoff 1 φ (-y)) * χ (ε • (-y))) (Ioi 0) := by
    intro χ_neg
    have hχ_neg : χ_neg 0 = 1 := by change χ (-0) = 1; simp [hχ]
    refine ⟨?_, ?_⟩
    · refine (integrableOn_exp_iterate_adjStep_cutoff hs hlam hm_pos zero_lt_one hδ ha hφ 1 χ 0
        0 ε hε (Or.inr rfl)).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
      dsimp only; rw [exp_phase_eq, Real.rpow_natCast, smul_eq_mul, iteratedDeriv_zero]; simp; ring
    · refine (integrableOn_exp_iterate_adjStep_cutoff hs' hlam hm_pos zero_lt_one hδ ha_neg hφ_neg
        1 χ_neg 0 0 ε hε (Or.inr rfl)).congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
      simp only [Function.iterate_zero, id_eq, sub_self, Real.rpow_zero, Complex.ofReal_one,
        one_mul, iteratedDeriv_zero]
      have hχeq : χ_neg (ε * y) = χ (ε • (-y)) := by change χ (-(ε * y)) = χ (ε * (-y)); simp
      rw [exp_phase_eq, neg_pow_eq_signPow y m, hχeq]
      dsimp only [s', a_neg, φ_neg]
      simp only [psiCutoff_one, mul_assoc]
      congr 2; push_cast; ring
  refine ⟨fun χ hχ ε hε ↦ (integral_eq_Ioi_add_Iio_neg
    (h_eps χ hχ ε hε).1 (h_eps χ hχ ε hε).2).1, fun χ hχ ↦ ?_⟩
  let χ_neg : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearIsometryEquiv.neg ℝ (E := ℝ)).toContinuousLinearEquiv χ
  have hχ_neg : χ_neg 0 = 1 := by change χ (-0) = 1; simp [hχ]
  have ht_pos := thm_Lax02_part2 hs hlam hm_pos zero_lt_one hδ hδm ha hφ χ hχ 0 hl
  have ht_neg := thm_Lax02_part2 hs' hlam hm_pos zero_lt_one hδ hδm ha_neg hφ_neg χ_neg hχ_neg 0 hl
  simp only [↓reduceIte] at ht_pos ht_neg
  have ht_pos' : Tendsto (fun ε : ℝ ↦ ∫ x in Ioi 0,
      Complex.exp (Complex.I * (((s * lam : ℝ) : ℂ) * ((x ^ m : ℝ) : ℂ))) *
        (a x * psiCutoff 1 φ x) * χ (ε • x)) (𝓝[Ioo (0 : ℝ) 1] 0)
      (𝓝 (∫ x in Ioi 0, H x)) := by
    have hlim : (∫ x in Ioi 0,
        Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ (m : ℝ) : ℝ) : ℂ))) *
          (adjStep s lam (m : ℝ))^[l]
            (fun t : ℝ ↦ ((t ^ (1 - 1 : ℝ) : ℝ) : ℂ) * (a t * psiCutoff 1 φ t)) x) =
        ∫ x in Ioi 0, H x := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      dsimp only [H]; rw [Real.rpow_natCast, iterate_adjStepNat_eq_adjStep_pos s lam hm l _ hx]
      rw [show (fun t : ℝ ↦ ((t ^ (1 - 1 : ℝ) : ℝ) : ℂ) * (a t * psiCutoff 1 φ t)) =
        fun t ↦ a t * psiCutoff 1 φ t from funext fun t ↦ by simp]
    rw [hlim] at ht_pos
    refine ht_pos.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [exp_phase_eq, Real.rpow_natCast, smul_eq_mul, iteratedDeriv_zero]; simp; ring
  have ht_neg' : Tendsto (fun ε : ℝ ↦ ∫ y in Ioi 0,
      Complex.exp (Complex.I * (((s * lam : ℝ) : ℂ) * (((-y) ^ m : ℝ) : ℂ))) *
        (a (-y) * psiCutoff 1 φ (-y)) * χ (ε • (-y))) (𝓝[Ioo (0 : ℝ) 1] 0)
      (𝓝 (∫ y in Ioi 0, H (-y))) := by
    have hlim : (∫ x in Ioi 0,
        Complex.exp ((s' : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ (m : ℝ) : ℝ) : ℂ))) *
          (adjStep s' lam (m : ℝ))^[l]
            (fun t : ℝ ↦ ((t ^ (1 - 1 : ℝ) : ℝ) : ℂ) * (a_neg t * psiCutoff 1 φ_neg t)) x) =
        ∫ y in Ioi 0, H (-y) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      dsimp only [H, s']
      rw [neg_pow_eq_signPow y m, iterate_adjStepNat_neg_eq_adjStep s lam hm l _ hy]
      rw [show (fun t : ℝ ↦ ((t ^ (1 - 1 : ℝ) : ℝ) : ℂ) * (a_neg t * psiCutoff 1 φ_neg t)) =
        fun t ↦ a (-t) * psiCutoff 1 φ (-t) from funext fun t ↦ by
          simp [a_neg, φ_neg, psiCutoff_one]]
      congr 2; push_cast; ring
    rw [hlim] at ht_neg
    refine ht_neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    simp only [sub_self, Real.rpow_zero, Complex.ofReal_one, one_mul, iteratedDeriv_zero]
    have hχeq : χ_neg (ε * y) = χ (ε • (-y)) := by change χ (-(ε * y)) = χ (ε * (-y)); simp
    rw [exp_phase_eq, neg_pow_eq_signPow y m, hχeq]
    dsimp only [s', a_neg, φ_neg]
    simp only [psiCutoff_one, mul_assoc]
    congr 2; push_cast; ring
  rw [hH_split]
  refine (ht_pos'.add ht_neg').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (integral_eq_Ioi_add_Iio_neg (h_eps χ hχ ε hε).1 (h_eps χ hχ ε hε).2).2.symm

/-- Value identity for `tildeJ` on `a * (1 - φ)` (Theorem 3.4 (ii)). -/
theorem tildeJ_psi_eq_integral {s lam : ℝ} {m : ℕ} (hm : 1 ≤ m) (hs : s = 1 ∨ s = -1)
    (hlam : 0 < lam) {τ δ r : ℝ} (hδ : -1 ≤ δ) (hδm : δ < (m : ℝ) - 1) {a φ : ℝ → ℂ}
    (ha : InClassA τ δ a) (hφ : HasUnitCutoff r φ) {l : ℕ} (hl : indexLpq (m : ℝ) 1 τ δ ≤ l) :
    tildeJ s m (fun x ↦ a x * psiCutoff 1 φ x) lam =
      ∫ x : ℝ, Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ m : ℝ) : ℂ))) *
        (adjStepNat s lam m)^[l] (fun t ↦ a t * psiCutoff 1 φ t) x := by
  rw [tildeJ_def]
  exact (hasOscillatoryIntegral_tildeJ_psi hm hs hlam hδ hδm ha hφ hl).oscillatoryIntegral_eq

/-- Uniform `λ^{-l}` bound for the `ψ`-cutoff piece of `tildeJ` in Theorem 3.4 (ii) across all
`a ∈ A^τ_δ(ℝ)`, `s = ± 1`, and `lam > 0`. -/
theorem norm_tildeJ_psi_le {m : ℕ} (hm : 1 ≤ m) {τ δ r : ℝ} (hδ : -1 ≤ δ)
    (hδm : δ < (m : ℝ) - 1) {φ : ℝ → ℂ} (hφ : HasUnitCutoff r φ) {l : ℕ}
    (hl : indexLpq (m : ℝ) 1 τ δ ≤ l) :
    ∃ C > 0, ∀ {a : ℝ → ℂ}, InClassA τ δ a → ∀ {s : ℝ}, s = 1 ∨ s = -1 →
      ∀ {lam : ℝ}, 0 < lam →
        ‖tildeJ s m (fun x ↦ a x * psiCutoff 1 φ x) lam‖ ≤
          C * lam ^ (-(l : ℝ)) * symbolSeminorm τ δ l a := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  obtain ⟨C₁, _, hbd₁⟩ := norm_iterate_adjStep_rpow_mul_psi_le (p := (m : ℝ)) (q := 1) (τ := τ)
    hm_pos hδ hφ l
  obtain ⟨C₂, _, hbd₂⟩ := norm_iterate_adjStep_rpow_mul_psi_le (p := (m : ℝ)) (q := 1) (τ := τ)
    hm_pos hδ hφ.comp_neg l
  let I_jp : ℝ := ∫ x in Ioi (0 : ℝ),
    jpBracket1D x ^ (posPart (1 + τ) - 1 - ((m : ℝ) - 1 - δ) * l)
  let C : ℝ := (C₁ + C₂) * I_jp + 1
  have hI_nn : 0 ≤ I_jp :=
    setIntegral_nonneg measurableSet_Ioi fun x _ ↦ (jpBracket1D_rpow_pos x _).le
  refine ⟨C, by positivity, fun {a} ha {s} hs {lam} hlam ↦ ?_⟩
  rw [tildeJ_psi_eq_integral hm hs hlam hδ hδm ha hφ hl]
  let H : ℝ → ℂ := fun x ↦
    Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ m : ℝ) : ℂ))) *
      (adjStepNat s lam m)^[l] (fun t ↦ a t * psiCutoff 1 φ t) x
  obtain ⟨hH_pos, hH_neg⟩ := integrableOn_psi_nat_halfLines hm hs hlam hδ hδm ha hφ hl
  obtain ⟨_, hsplit⟩ := integral_eq_Ioi_add_Iio_neg hH_pos hH_neg
  have hint_jp : IntegrableOn (fun x : ℝ ↦
      jpBracket1D x ^ (posPart (1 + τ) - 1 - ((m : ℝ) - 1 - δ) * l)) (Ioi 0) :=
    (integrable_jpBracket1D_rpow
      (posPart_sub_one_sub_mul_indexLpq_lt_neg_one hδm hl)).integrableOn
  have hpos_bd :
      ‖∫ x in Ioi 0, H x‖ ≤ C₁ * lam ^ (-(l : ℝ)) * symbolSeminorm τ δ l a * I_jp := by
    refine ((norm_integral_le_integral_norm _).trans (setIntegral_mono_on hH_pos.norm
      (hint_jp.const_mul (C₁ * lam ^ (-(l : ℝ)) * symbolSeminorm τ δ l a)) measurableSet_Ioi
      fun x hx ↦ ?_)).trans_eq (integral_const_mul _ _)
    rw [norm_mul, norm_exp_phase_of_real, one_mul,
      iterate_adjStepNat_eq_adjStep_pos s lam hm l _ hx]
    have h1 := hbd₁ ha hs hlam hx
    simp only [sub_self, Real.rpow_zero, Complex.ofReal_one, one_mul] at h1
    exact h1
  have hneg_bd :
      ‖∫ y in Ioi 0, H (-y)‖ ≤ C₂ * lam ^ (-(l : ℝ)) * symbolSeminorm τ δ l a * I_jp := by
    refine ((norm_integral_le_integral_norm _).trans (setIntegral_mono_on hH_neg.norm
      (hint_jp.const_mul (C₂ * lam ^ (-(l : ℝ)) * symbolSeminorm τ δ l a)) measurableSet_Ioi
      fun y hy ↦ ?_)).trans_eq (integral_const_mul _ _)
    rw [norm_mul, norm_exp_phase_of_real, one_mul,
      iterate_adjStepNat_neg_eq_adjStep s lam hm l _ hy]
    have h1 := hbd₂ ha.comp_neg (signPow_mul_mem hs m) hlam hy
    rw [symbolSeminorm_comp_neg] at h1
    simp only [sub_self, Real.rpow_zero, Complex.ofReal_one, one_mul, psiCutoff_one] at h1
    exact h1
  rw [hsplit]
  have hlam_nn : 0 ≤ lam ^ (-(l : ℝ)) := (Real.rpow_pos_of_pos hlam _).le
  have hS : 0 ≤ symbolSeminorm τ δ l a := symbolSeminorm_nonneg τ δ l a
  calc ‖(∫ x in Ioi 0, H x) + ∫ y in Ioi 0, H (-y)‖
      ≤ ‖∫ x in Ioi 0, H x‖ + ‖∫ y in Ioi 0, H (-y)‖ := norm_add_le _ _
    _ ≤ C₁ * lam ^ (-(l : ℝ)) * symbolSeminorm τ δ l a * I_jp +
        C₂ * lam ^ (-(l : ℝ)) * symbolSeminorm τ δ l a * I_jp := add_le_add hpos_bd hneg_bd
    _ = ((C₁ + C₂) * I_jp) * lam ^ (-(l : ℝ)) * symbolSeminorm τ δ l a := by ring
    _ ≤ C * lam ^ (-(l : ℝ)) * symbolSeminorm τ δ l a := by gcongr; dsimp only [C]; linarith

private lemma hasOscillatoryIntegral_tildeJ_of_cutoff {s lam : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hs : s = 1 ∨ s = -1) (hlam : 0 < lam) {τ δ r : ℝ} (hδ : -1 ≤ δ) (hδm : δ < (m : ℝ) - 1)
    {a φ : ℝ → ℂ} (ha : InClassA τ δ a) (hφ : HasUnitCutoff r φ) {l : ℕ}
    (hl : indexLpq (m : ℝ) 1 τ δ ≤ l) :
    HasOscillatoryIntegral (fun x : ℝ ↦ x ^ m) a (s * lam)
      ((∫ x : ℝ, Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ m : ℝ) : ℂ))) *
          (a x * φ x)) +
       (∫ x : ℝ, Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ m : ℝ) : ℂ))) *
          (adjStepNat s lam m)^[l] (fun t ↦ a t * psiCutoff 1 φ t) x)) := by
  have h1 := hasOscillatoryIntegral_tildeJ_cutoff (s := s) (lam := lam) m ha hφ
  have h2 := hasOscillatoryIntegral_tildeJ_psi hm hs hlam hδ hδm ha hφ hl
  rw [hasOscillatoryIntegral_def] at h1 h2 ⊢
  have heq : (fun x : ℝ ↦ a x * φ x) + (fun x : ℝ ↦ a x * psiCutoff 1 φ x) = a := by
    ext x; simp [psiCutoff_one]; ring
  have hadd := h1.add h2
  rwa [heq] at hadd

/-- Cutoff-plus-adjoint representation in Theorem 3.4 (iii). -/
theorem tildeJ_eq_cutoff_add_adjStepNat {s lam : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hs : s = 1 ∨ s = -1) (hlam : 0 < lam) {τ δ r : ℝ} (hδ : -1 ≤ δ) (hδm : δ < (m : ℝ) - 1)
    {a φ : ℝ → ℂ} (ha : InClassA τ δ a) (hφ : HasUnitCutoff r φ) {l : ℕ}
    (hl : indexLpq (m : ℝ) 1 τ δ ≤ l) :
    tildeJ s m a lam =
      (∫ x : ℝ, Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ m : ℝ) : ℂ))) *
        (a x * φ x)) +
      (∫ x : ℝ, Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ m : ℝ) : ℂ))) *
        (adjStepNat s lam m)^[l] (fun t ↦ a t * psiCutoff 1 φ t) x) := by
  rw [tildeJ_def]
  exact (hasOscillatoryIntegral_tildeJ_of_cutoff hm hs hlam hδ hδm ha hφ hl).oscillatoryIntegral_eq

/-- Existence of the full-line oscillatory integral `tildeJ` (Theorem 3.4 (iii)). -/
theorem hasOscillatoryIntegral_tildeJ {s lam : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hs : s = 1 ∨ s = -1) (hlam : 0 < lam) {τ δ : ℝ} (hδ : -1 ≤ δ) (hδm : δ < (m : ℝ) - 1)
    {a : ℝ → ℂ} (ha : InClassA τ δ a) :
    HasOscillatoryIntegral (fun x : ℝ ↦ x ^ m) a (s * lam) (tildeJ s m a lam) := by
  obtain ⟨φ, hφ⟩ := exists_hasUnitCutoff
  rw [tildeJ_eq_cutoff_add_adjStepNat hm hs hlam hδ hδm ha hφ (le_refl (indexLpq (m : ℝ) 1 τ δ))]
  exact hasOscillatoryIntegral_tildeJ_of_cutoff hm hs hlam hδ hδm ha hφ le_rfl

/-- Splitting `tildeJ` over `ℝ` into two half-line oscillatory integrals `tildeI` on `(0, ∞)`
via `x = -y` on `(-∞, 0)`. -/
theorem tildeJ_eq_tildeI_add_tildeI_neg {s lam : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hs : s = 1 ∨ s = -1) (hlam : 0 < lam) {τ δ : ℝ} (hδ : -1 ≤ δ) (hδm : δ < (m : ℝ) - 1)
    {a : ℝ → ℂ} (ha : InClassA τ δ a) :
    tildeJ s m a lam = tildeI s (m : ℝ) 1 a lam +
      tildeI ((signPow m : ℝ) * s) (m : ℝ) 1 (fun y ↦ a (-y)) lam := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hJ := hasOscillatoryIntegral_tildeJ hm hs hlam hδ hδm ha
  have hI1 := hasOscillatoryIntegralOn_tildeI hs hlam hm_pos zero_lt_one hδ hδm ha
  have hI2 := hasOscillatoryIntegralOn_tildeI (signPow_mul_mem hs m) hlam hm_pos zero_lt_one hδ hδm
    ha.comp_neg
  obtain ⟨χ, hχ⟩ := exists_cutoff_schwartz ℝ
  let χ_neg : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearIsometryEquiv.neg ℝ (E := ℝ)).toContinuousLinearEquiv χ
  have hχ_neg : χ_neg 0 = 1 := by change χ (-0) = 1; simp [hχ]
  have htJ := ((hasOscillatoryIntegral_iff _ _ _ _).1 hJ).2 χ hχ
  have heq : (fun ε : ℝ ↦ ∫ x : ℝ,
        Complex.exp (Complex.I * (((s * lam : ℝ) : ℂ) * ((x ^ m : ℝ) : ℂ))) *
          a x * χ (ε • x)) =ᶠ[𝓝[Ioo (0 : ℝ) 1] 0]
      fun ε : ℝ ↦
        (∫ x in Ioi 0, Complex.exp (Complex.I * (((s * lam : ℝ) : ℂ) * ((x ^ (m : ℝ) : ℝ) : ℂ))) *
          (((x ^ (1 - 1 : ℝ) : ℝ) : ℂ) * a x) * χ (ε • x)) +
        (∫ y in Ioi 0, Complex.exp (Complex.I *
            ((((signPow m : ℝ) * s * lam : ℝ) : ℂ) * ((y ^ (m : ℝ) : ℝ) : ℂ))) *
          (((y ^ (1 - 1 : ℝ) : ℝ) : ℂ) * a (-y)) * χ_neg (ε • y)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hint1 : IntegrableOn (fun x : ℝ ↦
        Complex.exp (Complex.I * (((s * lam : ℝ) : ℂ) * ((x ^ m : ℝ) : ℂ))) *
          a x * χ (ε • x)) (Ioi 0) :=
      (hI1.integrable_cutoff χ hχ ε hε).congr_fun (fun x _ ↦ by
        dsimp only; rw [Real.rpow_natCast]; simp) measurableSet_Ioi
    have hint2 : IntegrableOn (fun y : ℝ ↦
        Complex.exp (Complex.I * (((s * lam : ℝ) : ℂ) * (((-y) ^ m : ℝ) : ℂ))) *
          a (-y) * χ (ε • (-y))) (Ioi 0) :=
      (hI2.integrable_cutoff χ_neg hχ_neg ε hε).congr_fun (fun y _ ↦ by
        dsimp only; rw [neg_pow_eq_signPow y m]
        have hχeq : χ_neg (ε • y) = χ (ε • (-y)) := by change χ (-(ε * y)) = χ (ε * (-y)); simp
        rw [hχeq]; simp only [sub_self, Real.rpow_zero, Complex.ofReal_one, one_mul]
        congr 2; congr 1; push_cast; ring) measurableSet_Ioi
    rw [(integral_eq_Ioi_add_Iio_neg hint1 hint2).2]
    congr 1
    · refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [Real.rpow_natCast]; simp
    · refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by
        rw [neg_pow_eq_signPow y m]
        have hχeq : χ_neg (ε • y) = χ (ε • (-y)) := by change χ (-(ε * y)) = χ (ε * (-y)); simp
        rw [hχeq]; simp only [sub_self, Real.rpow_zero, Complex.ofReal_one, one_mul]
        congr 2; congr 1; push_cast; ring
  exact @tendsto_nhds_unique _ _ _ _ _ _ _ _ nhdsWithin_Ioo_zero_one_neBot (htJ.congr' heq)
    ((hI1.tendsto_cutoff χ hχ).add (hI2.tendsto_cutoff χ_neg hχ_neg))

/-- Additivity of `tildeJ` for oscillatory-integrable amplitudes. -/
theorem tildeJ_add {s lam : ℝ} {m : ℕ} {a b : ℝ → ℂ}
    (ha : HasOscillatoryIntegral (fun x : ℝ ↦ x ^ m) a (s * lam) (tildeJ s m a lam))
    (hb : HasOscillatoryIntegral (fun x : ℝ ↦ x ^ m) b (s * lam) (tildeJ s m b lam)) :
    tildeJ s m (fun x ↦ a x + b x) lam = tildeJ s m a lam + tildeJ s m b lam := by
  rw [tildeJ_def, oscillatoryIntegral_def]; rw [hasOscillatoryIntegral_def] at ha hb
  exact (ha.add hb).oscillatoryIntegralOn_eq

/-- Scalar homogeneity of `tildeJ`. -/
theorem tildeJ_const_mul {s lam : ℝ} {m : ℕ} (c : ℂ) {a : ℝ → ℂ}
    (ha : HasOscillatoryIntegral (fun x : ℝ ↦ x ^ m) a (s * lam) (tildeJ s m a lam)) :
    tildeJ s m (fun x ↦ c * a x) lam = c * tildeJ s m a lam := by
  rw [tildeJ_def, oscillatoryIntegral_def]; rw [hasOscillatoryIntegral_def] at ha
  exact (ha.const_smul c).oscillatoryIntegralOn_eq

/-- Subtractivity of `tildeJ`. -/
theorem tildeJ_sub {s lam : ℝ} {m : ℕ} {a b : ℝ → ℂ}
    (ha : HasOscillatoryIntegral (fun x : ℝ ↦ x ^ m) a (s * lam) (tildeJ s m a lam))
    (hb : HasOscillatoryIntegral (fun x : ℝ ↦ x ^ m) b (s * lam) (tildeJ s m b lam)) :
    tildeJ s m (fun x ↦ a x - b x) lam = tildeJ s m a lam - tildeJ s m b lam := by
  have hb' : HasOscillatoryIntegral (fun x : ℝ ↦ x ^ m) (fun x ↦ -1 * b x) (s * lam)
      (-1 * tildeJ s m b lam) := by
    rw [hasOscillatoryIntegral_def] at hb ⊢; exact hb.const_smul (-1)
  have hneg := tildeJ_const_mul (-1) hb
  have hsub : (fun x : ℝ ↦ a x - b x) = fun x : ℝ ↦ a x + -1 * b x := by ext x; ring
  rw [hsub, tildeJ_add ha (hneg ▸ hb'), hneg]; ring

private lemma hasOscillatoryIntegral_tildeJ_sum {ι : Type*} (t : Finset ι) {s lam : ℝ} {m : ℕ}
    {f : ι → ℝ → ℂ}
    (hf : ∀ k ∈ t, HasOscillatoryIntegral (fun x : ℝ ↦ x ^ m) (f k) (s * lam)
      (tildeJ s m (f k) lam)) :
    HasOscillatoryIntegral (fun x : ℝ ↦ x ^ m) (fun x ↦ ∑ k ∈ t, f k x) (s * lam)
      (∑ k ∈ t, tildeJ s m (f k) lam) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [hasOscillatoryIntegral_iff]; simp only [Finset.sum_empty]
    exact ⟨fun _ _ _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  | insert k t hk ih =>
    have h1 := hf k (Finset.mem_insert_self k t)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [hasOscillatoryIntegral_def] at h1 h2 ⊢; simp only [Finset.sum_insert hk]; exact h1.add h2

/-- Finite-sum linearity of `tildeJ`. -/
theorem tildeJ_sum {ι : Type*} (t : Finset ι) {s lam : ℝ} {m : ℕ} {f : ι → ℝ → ℂ}
    (hf : ∀ k ∈ t, HasOscillatoryIntegral (fun x : ℝ ↦ x ^ m) (f k) (s * lam)
      (tildeJ s m (f k) lam)) :
    tildeJ s m (fun x ↦ ∑ k ∈ t, f k x) lam = ∑ k ∈ t, tildeJ s m (f k) lam := by
  rw [tildeJ_def, oscillatoryIntegral_def]
  exact (hasOscillatoryIntegral_tildeJ_sum t hf).oscillatoryIntegralOn_eq

end

end Papers.arxiv_2005_12754
