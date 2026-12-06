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

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Papers.arxiv_2005_12754.SymbolClass

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedDeriv.Within

/-!
# Cutoff Functions, Dilated Schwartz Bounds, and Formal Adjoint Integration by Parts

This module formalizes unit cutoff functions `HasUnitCutoff`, dilated Schwartz derivative bounds,
the formal adjoint operator `adjStep`, recurrence coefficients `adjCoeff`, integration indices
`indexL0` / `indexLpq`, and Lemma 3.2 (integrability, boundary vanishing, and repeated
integration by parts on $(0, \infty)$) from Section 3 of Nagano and Miyazaki (`arXiv:2005.12754`),
proved in Lean with standard Lean axioms.

## Main declarations

- Cutoff functions and dilated Schwartz bounds: `HasUnitCutoff`, `exists_hasUnitCutoff`,
  `psiCutoff`, `psiCutoffSeminorm`, `schwartz_dilated_iteratedDeriv_bound`.
- Formal adjoint differential operator and integration by parts on $(0, \infty)$: `adjCoeff`,
  `adjStep`, `indexL0`, `indexLpq`, `iterate_adjStep_rpow_mul`,
  `norm_iterate_adjStep_rpow_mul_cutoff_le`, `norm_iterate_adjStep_rpow_mul_psi_cutoff_le`,
  `norm_iterate_adjStep_rpow_mul_psi_le`, `integrableOn_exp_iterate_adjStep_cutoff`,
  `tendsto_boundary_nhdsGT_zero`, `tendsto_boundary_atTop`,
  `integral_exp_rpow_mul_cutoff_eq_iterate_adjStep`, and the cutoff-free `h = 1` analogues for
  orders at least `indexLpq p q τ δ`.

## Source correspondence

- Proposition 2.2 (ii): `schwartz_dilated_iteratedDeriv_bound`.
- Lemma 3.2: `adjCoeff`, `adjStep`, `iterate_adjStep_rpow_mul`,
  `norm_iterate_adjStep_rpow_mul_cutoff_le`, `integrableOn_exp_iterate_adjStep_cutoff`,
  `tendsto_boundary_nhdsGT_zero`, `tendsto_boundary_atTop`,
  `integral_exp_rpow_mul_cutoff_eq_iterate_adjStep`.
- Proof of Theorem 3.3 (ii) estimate: `norm_iterate_adjStep_rpow_mul_psi_cutoff_le`.
-/

public section

namespace Papers.arxiv_2005_12754

open Filter MeasureTheory Real Set Topology
open scoped ContDiff SchwartzMap

noncomputable section

/-! ### Cutoff functions and dilated Schwartz estimates -/

/-- Smooth compactly supported cutoff `φ` equal to `1` on `|x| ≤ 1` and `0` on `|x| ≥ r > 1`. -/
structure HasUnitCutoff (r : ℝ) (φ : ℝ → ℂ) : Prop where
  one_lt_r : 1 < r
  contDiff : ContDiff ℝ ∞ φ
  hasCompactSupport : HasCompactSupport φ
  eq_one_of_abs_le : ∀ x : ℝ, |x| ≤ 1 → φ x = 1
  eq_zero_of_le_abs : ∀ x : ℝ, r ≤ |x| → φ x = 0

theorem exists_hasUnitCutoff : ∃ φ : ℝ → ℂ, HasUnitCutoff 2 φ := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  refine ⟨fun x ↦ (b x : ℂ), one_lt_two, Complex.ofRealCLM.contDiff.comp b.contDiff,
    b.hasCompactSupport.comp_left Complex.ofReal_zero, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · simp [b.one_of_mem_closedBall (by simpa [b, Metric.mem_closedBall, Real.dist_eq] using hx)]
  · simp [Function.notMem_support.1 (by
      rw [b.support_eq]; simpa [b, Metric.mem_ball, Real.dist_eq] using hx)]
theorem HasUnitCutoff.comp_neg {r : ℝ} {φ : ℝ → ℂ} (hφ : HasUnitCutoff r φ) :
    HasUnitCutoff r (fun y ↦ φ (-y)) :=
  ⟨hφ.one_lt_r, hφ.contDiff.comp contDiff_neg,
    hφ.hasCompactSupport.comp_homeomorph (Homeomorph.neg ℝ),
    fun x hx ↦ hφ.eq_one_of_abs_le (-x) (by simpa using hx),
    fun x hx ↦ hφ.eq_zero_of_le_abs (-x) (by simpa using hx)⟩

/-- Auxiliary cutoff family `ψ_0 := 1` and `ψ_1 := 1 - φ` (`ψ_h := 1 - δ_{h1} φ`). -/
@[expose] def psiCutoff (h : Fin 2) (φ : ℝ → ℂ) (x : ℝ) : ℂ := if h = 0 then 1 else 1 - φ x
@[simp] theorem psiCutoff_zero (φ : ℝ → ℂ) (x : ℝ) : psiCutoff 0 φ x = 1 := rfl
@[simp] theorem psiCutoff_one (φ : ℝ → ℂ) (x : ℝ) : psiCutoff 1 φ x = 1 - φ x := rfl
theorem HasUnitCutoff.contDiff_psiCutoff {r : ℝ} {φ : ℝ → ℂ} (hφ : HasUnitCutoff r φ)
    (h : Fin 2) : ContDiff ℝ ∞ (psiCutoff h φ) := by
  fin_cases h; exacts [contDiff_const, contDiff_const.sub hφ.contDiff]
theorem HasUnitCutoff.psiCutoff_one_eq_zero_of_abs_le {r : ℝ} {φ : ℝ → ℂ}
    (hφ : HasUnitCutoff r φ) {x : ℝ} (hx : |x| ≤ 1) : psiCutoff 1 φ x = 0 := by
  simp [psiCutoff_one, hφ.eq_one_of_abs_le x hx]
theorem HasUnitCutoff.psiCutoff_eq_one_of_le_abs {r : ℝ} {φ : ℝ → ℂ} (hφ : HasUnitCutoff r φ)
    (h : Fin 2) {x : ℝ} (hx : r ≤ |x|) : psiCutoff h φ x = 1 := by
  fin_cases h; exacts [rfl, by simp [psiCutoff_one, hφ.eq_zero_of_le_abs x hx]]
theorem HasUnitCutoff.iteratedDeriv_psiCutoff_eq_zero_of_le_abs {r : ℝ} {φ : ℝ → ℂ}
    (hφ : HasUnitCutoff r φ) (h : Fin 2) {t : ℕ} (ht : 0 < t) {x : ℝ} (hx : r ≤ |x|) :
    iteratedDeriv t (psiCutoff h φ) x = 0 := by
  fin_cases h
  · change iteratedDeriv t (fun _ ↦ (1 : ℂ)) x = 0
    rw [iteratedDeriv_const, ite_eq_right]; exact fun h0 ↦ absurd h0 ht.ne'
  · have hEq : {y : ℝ | r < |y|} ⊆ {y : ℝ | iteratedDeriv t (psiCutoff 1 φ) y = 0} := fun y hy ↦ by
      have hloc : psiCutoff 1 φ =ᶠ[𝓝 y] fun _ ↦ 1 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hy] with z hz
        exact hφ.psiCutoff_eq_one_of_le_abs 1 hz.le
      rw [mem_ofPred_eq, hloc.iteratedDeriv_eq t, iteratedDeriv_const, ite_eq_right]
      exact fun h0 ↦ absurd h0 ht.ne'
    refine (isClosed_eq ((hφ.contDiff_psiCutoff 1).continuous_iteratedDeriv t (by simp))
      continuous_zero).closure_subset_iff.2 hEq (Metric.mem_closure_iff.2 fun ε hε ↦ ?_)
    rcases le_or_gt 0 x with hx0 | hx0
    · exact ⟨x + ε / 2, by
        simp only [mem_ofPred_eq]
        linarith [abs_of_nonneg hx0 ▸ hx, le_abs_self (x + ε / 2)], by
        rw [Real.dist_eq, sub_add_cancel_left, abs_neg, abs_div, abs_of_pos hε, abs_two]; linarith⟩
    · exact ⟨x - ε / 2, by
        simp only [mem_ofPred_eq]
        linarith [abs_of_neg hx0 ▸ hx, neg_le_abs (x - ε / 2)], by
        rw [Real.dist_eq, sub_sub_cancel, abs_div, abs_of_pos hε, abs_two]; linarith⟩
theorem HasUnitCutoff.iteratedDeriv_psiCutoff_one_eq_zero_of_abs_le {r : ℝ} {φ : ℝ → ℂ}
    (hφ : HasUnitCutoff r φ) (t : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    iteratedDeriv t (psiCutoff 1 φ) x = 0 := by
  have hEq : Ioo (-1 : ℝ) 1 ⊆ {y : ℝ | iteratedDeriv t (psiCutoff 1 φ) y = 0} := fun y hy ↦ by
    have hloc : psiCutoff 1 φ =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
      exact hφ.psiCutoff_one_eq_zero_of_abs_le (abs_le.2 ⟨hz.1.le, hz.2.le⟩)
    rw [mem_ofPred_eq, hloc.iteratedDeriv_eq t, iteratedDeriv_fun_const_zero]
  exact (isClosed_eq ((hφ.contDiff_psiCutoff 1).continuous_iteratedDeriv t (by simp))
    continuous_zero).closure_subset_iff.2 hEq (by rw [closure_Ioo (by norm_num)]; exact abs_le.1 hx)

/-- Cutoff seminorm `|ψ_h|^{(l)}_r := max_{t ≤ l} sup_{|x| ≤ r} ⟨x⟩^t |ψ_h^{(t)}(x)| + 1`. -/
@[expose] def psiCutoffSeminorm (r : ℝ) (l : ℕ) (ψ : ℝ → ℂ) : ℝ :=
  (Finset.range (l + 1)).sup' (by simp) (fun (t : ℕ) ↦
    sSup ((fun x : ℝ ↦ jpBracket1D x ^ (t : ℝ) * ‖iteratedDeriv t ψ x‖) '' Icc (-r) r)) + 1
theorem psiCutoffSeminorm_def (r : ℝ) (l : ℕ) (ψ : ℝ → ℂ) :
    psiCutoffSeminorm r l ψ = (Finset.range (l + 1)).sup' (by simp) (fun (t : ℕ) ↦
      sSup ((fun x : ℝ ↦ jpBracket1D x ^ (t : ℝ) * ‖iteratedDeriv t ψ x‖) '' Icc (-r) r)) + 1 := rfl
theorem one_le_psiCutoffSeminorm (r : ℝ) (l : ℕ) (ψ : ℝ → ℂ) : 1 ≤ psiCutoffSeminorm r l ψ := by
  rw [psiCutoffSeminorm_def]
  have h0 : 0 ≤ (Finset.range (l + 1)).sup' (by simp) fun (t : ℕ) ↦
      sSup ((fun x : ℝ ↦ jpBracket1D x ^ (t : ℝ) * ‖iteratedDeriv t ψ x‖) '' Icc (-r) r) := by
    refine le_trans (Real.sSup_nonneg ?_) (Finset.le_sup' (fun (t : ℕ) ↦ sSup ((fun x : ℝ ↦
      jpBracket1D x ^ (t : ℝ) * ‖iteratedDeriv t ψ x‖) '' Icc (-r) r))
      (Finset.mem_range.2 (Nat.zero_lt_succ l)))
    rintro _ ⟨x, _, rfl⟩; exact mul_nonneg (jpBracket1D_rpow_pos x _).le (norm_nonneg _)
  linarith
theorem HasUnitCutoff.norm_iteratedDeriv_psiCutoff_le {r : ℝ} {φ : ℝ → ℂ}
    (hφ : HasUnitCutoff r φ) (h : Fin 2) {t l : ℕ} (htl : t ≤ l) (x : ℝ) :
    ‖iteratedDeriv t (psiCutoff h φ) x‖ ≤
      psiCutoffSeminorm r l (psiCutoff h φ) * jpBracket1D x ^ (-(t : ℝ)) := by
  have hle_norm : jpBracket1D x ^ (t : ℝ) * ‖iteratedDeriv t (psiCutoff h φ) x‖ ≤
      psiCutoffSeminorm r l (psiCutoff h φ) := by
    rcases le_or_gt |x| r with hx | hx
    · have hcont_prod : Continuous (fun y : ℝ ↦
          jpBracket1D y ^ (t : ℝ) * ‖iteratedDeriv t (psiCutoff h φ) y‖) :=
        (jpBracket1D_contDiff.continuous.rpow_const fun y ↦ Or.inl (jpBracket1D_ne_zero y)).mul
          ((hφ.contDiff_psiCutoff h).continuous_iteratedDeriv t (by simp)).norm
      have hs := (le_csSup (isCompact_Icc.image hcont_prod).bddAbove
          (mem_image_of_mem _ (abs_le.1 hx))).trans
        (Finset.le_sup' (fun (s : ℕ) ↦ sSup ((fun y : ℝ ↦
          jpBracket1D y ^ (s : ℝ) * ‖iteratedDeriv s (psiCutoff h φ) y‖) '' Icc (-r) r))
          (Finset.mem_range.2 (Nat.lt_succ_of_le htl)))
      rw [psiCutoffSeminorm_def]; linarith
    · rcases eq_or_ne t 0 with rfl | ht0
      · rw [Nat.cast_zero, Real.rpow_zero, one_mul, iteratedDeriv_zero,
          hφ.psiCutoff_eq_one_of_le_abs h hx.le, norm_one]; exact one_le_psiCutoffSeminorm r l _
      · rw [hφ.iteratedDeriv_psiCutoff_eq_zero_of_le_abs h (Nat.pos_of_ne_zero ht0) hx.le,
          norm_zero, mul_zero]; exact le_trans zero_le_one (one_le_psiCutoffSeminorm r l _)
  have hmul := mul_le_mul_of_nonneg_right hle_norm (jpBracket1D_rpow_pos x (-(t : ℝ))).le
  refine hmul.trans' (le_of_eq ?_)
  rw [mul_right_comm, ← jpBracket1D_rpow_add, add_neg_cancel, Real.rpow_zero, one_mul]

/-- Uniform dilated Schwartz derivative decay bound: for `χ ∈ 𝓢(ℝ, ℂ)` and `n : ℕ`,
`‖∂_x^n (χ(ε x))‖ ≤ C_n ⟨x⟩^{-n}` uniformly in `0 < ε < 1` and `x ∈ ℝ`. -/
theorem schwartz_dilated_iteratedDeriv_bound (χ : 𝓢(ℝ, ℂ)) (n : ℕ) :
    ∃ C > 0, ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ x : ℝ,
      ‖iteratedDeriv n (fun y ↦ χ (ε * y)) x‖ ≤ C * jpBracket1D x ^ (-(n : ℝ)) := by
  obtain ⟨C, hC, h⟩ := (InClassA.of_schwartz χ (-(n : ℝ))).2 n
  refine ⟨C, hC, fun ε hε x ↦ ?_⟩
  rw [congrFun (iteratedDeriv_comp_const_smul ((χ.smooth ⊤).of_le (by simp)) ε) x, norm_smul,
    norm_pow, Real.norm_eq_abs, abs_of_pos hε.1]
  have h1 := h (ε * x); rw [zero_mul, add_zero] at h1
  refine (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left
    (jpBracket1D_mul_rpow_neg_le hε.1 hε.2.le (Nat.cast_nonneg n) x) hC.le))
    (pow_nonneg hε.1.le n)).trans_eq ?_
  rw [← Real.rpow_natCast ε n, mul_left_comm C (ε ^ (-(n : ℝ))), ← mul_assoc,
    ← Real.rpow_add hε.1, add_neg_cancel, Real.rpow_zero, one_mul]

/-- `ε`-dependent rapid-decay bound on `∂_x^n (χ(ε x))` of arbitrary polynomial order `m : ℕ`. -/
theorem schwartz_dilated_iteratedDeriv_rpow_bound (χ : 𝓢(ℝ, ℂ)) (n m : ℕ) :
    ∃ C > 0, ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ x : ℝ,
      ‖iteratedDeriv n (fun y ↦ χ (ε * y)) x‖ ≤
        C * ε ^ (-(m : ℝ)) * jpBracket1D x ^ (-(m : ℝ)) := by
  obtain ⟨C, hC, h⟩ := (InClassA.of_schwartz χ (-(m : ℝ))).2 n
  refine ⟨C, hC, fun ε hε x ↦ ?_⟩
  rw [congrFun (iteratedDeriv_comp_const_smul ((χ.smooth ⊤).of_le (by simp)) ε) x, norm_smul,
    norm_pow, Real.norm_eq_abs, abs_of_pos hε.1]
  have h1 := h (ε * x); rw [zero_mul, add_zero] at h1
  exact ((mul_le_mul (pow_le_one₀ hε.1.le hε.2.le) h1 (norm_nonneg _) zero_le_one).trans_eq
    (one_mul _)).trans ((mul_le_mul_of_nonneg_left (jpBracket1D_mul_rpow_neg_le hε.1 hε.2.le
    (Nat.cast_nonneg m) x) hC.le).trans_eq (mul_assoc _ _ _).symm)
private theorem contDiff_iteratedDeriv_dilated (χ : 𝓢(ℝ, ℂ)) (k : ℕ) (ε : ℝ) :
    ContDiff ℝ ∞ (iteratedDeriv k (fun y ↦ χ (ε * y))) := by
  refine contDiff_of_differentiable_iteratedDeriv fun v _ ↦ ?_
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
    ← iteratedDeriv_eq_iterate]
  exact (((χ.smooth ⊤).comp (contDiff_const.mul contDiff_id :
    ContDiff ℝ ∞ fun y : ℝ ↦ ε * y)).of_le (by simp)).differentiable_iteratedDeriv' (v + k)

/-! ### Formal adjoint operator `adjStep`, coefficients `adjCoeff`, and Lemma 3.2 -/

/-- Recurrence coefficients `C_{l,j}` in the expansion of `L^{*l} (x^{q-1} g(x))`, extended by `0`
for `j > l`. -/
@[expose] def adjCoeff (p q : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | l + 1, 0 => (q - p * ((l + 1 : ℕ) : ℝ)) * adjCoeff p q l 0
  | l + 1, j + 1 =>
      (q - p * ((l + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ)) * adjCoeff p q l (j + 1) +
        adjCoeff p q l j
@[simp] theorem adjCoeff_zero_zero (p q : ℝ) : adjCoeff p q 0 0 = 1 := rfl
@[simp] theorem adjCoeff_zero_succ (p q : ℝ) (j : ℕ) : adjCoeff p q 0 (j + 1) = 0 := rfl
theorem adjCoeff_eq_zero_of_lt {p q : ℝ} : ∀ {l j : ℕ}, l < j → adjCoeff p q l j = 0
  | 0, _ + 1, _ => rfl
  | l + 1, j + 1, h => by
    rw [adjCoeff, adjCoeff_eq_zero_of_lt (by omega), adjCoeff_eq_zero_of_lt (by omega)]; ring
@[simp] theorem adjCoeff_diag (p q : ℝ) : ∀ l : ℕ, adjCoeff p q l l = 1
  | 0 => rfl
  | l + 1 => by
    rw [adjCoeff, adjCoeff_eq_zero_of_lt (Nat.lt_succ_self l), adjCoeff_diag p q l]; ring
theorem adjCoeff_zero_right (p q : ℝ) :
    ∀ l : ℕ, adjCoeff p q l 0 = ∏ s ∈ Finset.Icc 1 l, (q - p * (s : ℝ))
  | 0 => by simp
  | l + 1 => by
    rw [adjCoeff, adjCoeff_zero_right p q l, Finset.prod_Icc_succ_top (Nat.succ_pos l)]; ring
theorem adjCoeff_recurrence (p q : ℝ) {l j : ℕ} (hl : 1 ≤ l) (hj1 : 1 ≤ j) (_hj2 : j ≤ l - 1) :
    adjCoeff p q l j =
      (q - p * (l : ℝ) + (j : ℝ)) * adjCoeff p q (l - 1) j + adjCoeff p q (l - 1) (j - 1) := by
  obtain ⟨_, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hl)
  obtain ⟨_, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hj1); rfl

/-- Formal adjoint step `(s L*) f (x) := -(s / (i λ)) (d/dx) (f(x) / (p x^{p-1}))`. With `s = 1`
this is `L*`; with `s = -1` this is `-L*`. -/
@[expose] def adjStep (s lam p : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  -((s : ℂ) / (Complex.I * (lam : ℂ))) *
    deriv (fun t : ℝ ↦ f t / ((p : ℂ) * ((t ^ (p - 1) : ℝ) : ℂ))) x
theorem adjStep_def (s lam p : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    adjStep s lam p f x = -((s : ℂ) / (Complex.I * (lam : ℂ))) *
      deriv (fun t : ℝ ↦ f t / ((p : ℂ) * ((t ^ (p - 1) : ℝ) : ℂ))) x := rfl
theorem adjStep_eq_smul_one (s lam p : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    adjStep s lam p f x = (s : ℂ) * adjStep 1 lam p f x := by
  simp only [adjStep_def, Complex.ofReal_one]; ring
theorem adjStep_const_mul (s lam p : ℝ) (c : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    adjStep s lam p (fun t ↦ c * f t) x = c * adjStep s lam p f x := by
  simp only [adjStep_def]
  rw [show (fun t : ℝ ↦ (c * f t) / ((p : ℂ) * ((t ^ (p - 1) : ℝ) : ℂ))) =
    fun t : ℝ ↦ c * (f t / ((p : ℂ) * ((t ^ (p - 1) : ℝ) : ℂ))) from by ext t; ring,
    deriv_const_mul_field]; ring
theorem iterate_adjStep_eq_pow_mul (s lam p : ℝ) (l : ℕ) (f : ℝ → ℂ) (x : ℝ) :
    (adjStep s lam p)^[l] f x = (s : ℂ) ^ l * (adjStep 1 lam p)^[l] f x := by
  induction l generalizing f x with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      show (adjStep s lam p)^[l] f = fun t ↦ (s : ℂ) ^ l * (adjStep 1 lam p)^[l] f t from
        funext (ih f), adjStep_const_mul, adjStep_eq_smul_one, pow_succ']; ring
private theorem hasDerivAt_ofReal_rpow {x α : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ ((t ^ α : ℝ) : ℂ)) (((α * x ^ (α - 1) : ℝ) : ℂ)) x := by
  simpa using (Real.hasDerivAt_rpow_const (p := α) (Or.inl hx)).ofReal_comp
private theorem contDiffOn_Ioi_iteratedDeriv {l : ℕ} {g : ℝ → ℂ}
    (hg : ContDiffOn ℝ (l + 1) g (Ioi 0)) {j : ℕ} (hj : j ≤ l) {x : ℝ} (hx : x ∈ Ioi (0 : ℝ)) :
    HasDerivAt (iteratedDeriv j g) (iteratedDeriv (j + 1) g x) x := by
  have h1 := hg.hasDerivAt_iteratedDerivWithin (by exact_mod_cast Nat.lt_succ_of_le hj)
    (isOpen_Ioi.mem_nhds hx)
  have hev (m : ℕ) : iteratedDerivWithin m g (Ioi 0) =ᶠ[𝓝 x] iteratedDeriv m g := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact iteratedDerivWithin_of_isOpen isOpen_Ioi hy
  rw [(hev (j + 1)).eq_of_nhds] at h1; exact h1.congr_of_eventuallyEq (hev j).symm

/-- Part (i) of Lemma 3.2: explicit expansion of `(s L^*)^l (x^{q-1} g(x))` on `(0, ∞)`
for any function `g` of class `C^l` on `(0, ∞)`. -/
theorem iterate_adjStep_rpow_mul {s lam p q : ℝ} (hlam : lam ≠ 0) (_hp : p ≠ 0)
    (l : ℕ) {g : ℝ → ℂ} (hg : ContDiffOn ℝ l g (Ioi 0)) {x : ℝ} (hx : x ∈ Ioi (0 : ℝ)) :
    (adjStep s lam p)^[l] (fun t : ℝ ↦ ((t ^ (q - 1) : ℝ) : ℂ) * g t) x =
      ((s : ℂ) * Complex.I / ((lam : ℂ) * (p : ℂ))) ^ l *
        ∑ j ∈ Finset.range (l + 1), (adjCoeff p q l j : ℂ) *
          ((x ^ (q - 1 - p * l + j) : ℝ) : ℂ) * iteratedDeriv j g x := by
  induction l generalizing x with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', adjStep_def]
    have hloc : (fun t : ℝ ↦ ((adjStep s lam p)^[m] (fun u : ℝ ↦ ((u ^ (q - 1) : ℝ) : ℂ) * g u) t) /
        ((p : ℂ) * ((t ^ (p - 1) : ℝ) : ℂ))) =ᶠ[𝓝 x]
        fun t : ℝ ↦ ((s : ℂ) * Complex.I / ((lam : ℂ) * (p : ℂ))) ^ m / (p : ℂ) *
          ∑ j ∈ Finset.range (m + 1), (adjCoeff p q m j : ℂ) *
            ((t ^ (q - p * ((m + 1 : ℕ) : ℝ) + j) : ℝ) : ℂ) * iteratedDeriv j g t := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      rw [ih (hg.of_le (Nat.cast_le.mpr m.le_succ)) ht, div_eq_mul_inv, mul_inv, Finset.mul_sum,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← show ((t ^ (q - 1 - p * m + j) : ℝ) : ℂ) / ((t ^ (p - 1) : ℝ) : ℂ) =
          ((t ^ (q - p * ((m + 1 : ℕ) : ℝ) + j) : ℝ) : ℂ) from by
        rw [← Complex.ofReal_div, ← Real.rpow_sub ht]; congr 2; push_cast; ring, div_eq_mul_inv]
      ring
    rw [hloc.deriv_eq, deriv_const_mul_field]
    have hsum_deriv : HasDerivAt (fun t : ℝ ↦ ∑ j ∈ Finset.range (m + 1), (adjCoeff p q m j : ℂ) *
        ((t ^ (q - p * ((m + 1 : ℕ) : ℝ) + j) : ℝ) : ℂ) * iteratedDeriv j g t)
        (∑ j ∈ Finset.range (m + 1), (adjCoeff p q m j : ℂ) *
          (((q - p * ((m + 1 : ℕ) : ℝ) + j : ℝ) : ℂ) *
              ((x ^ (q - 1 - p * ((m + 1 : ℕ) : ℝ) + j) : ℝ) : ℂ) * iteratedDeriv j g x +
            ((x ^ (q - 1 - p * ((m + 1 : ℕ) : ℝ) + (j + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
              iteratedDeriv (j + 1) g x)) x := by
      simpa only [Finset.sum_fn] using HasDerivAt.sum fun j hj ↦ by
        refine (((hasDerivAt_ofReal_rpow (α := q - p * ((m + 1 : ℕ) : ℝ) + j) hx.ne').const_mul
          (adjCoeff p q m j : ℂ)).mul (contDiffOn_Ioi_iteratedDeriv hg
            (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) hx)).congr_deriv ?_
        rw [show q - p * ((m + 1 : ℕ) : ℝ) + j - 1 = q - 1 - p * ((m + 1 : ℕ) : ℝ) + j by ring,
          ← show q - p * ((m + 1 : ℕ) : ℝ) + j =
            q - 1 - p * ((m + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) by push_cast; ring]
        push_cast; ring
    rw [hsum_deriv.deriv, ← mul_assoc,
      show -((s : ℂ) / (Complex.I * (lam : ℂ))) *
          (((s : ℂ) * Complex.I / ((lam : ℂ) * (p : ℂ))) ^ m / (p : ℂ)) =
          ((s : ℂ) * Complex.I / ((lam : ℂ) * (p : ℂ))) ^ (m + 1) from by
        have hlamc : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
        rw [show -((s : ℂ) / (Complex.I * (lam : ℂ))) = (s : ℂ) * Complex.I / (lam : ℂ) from by
          field_simp; simp [Complex.I_sq], pow_succ']; ring]; congr 1
    let T : ℕ → ℂ := fun j ↦
      ((x ^ (q - 1 - p * ((m + 1 : ℕ) : ℝ) + j) : ℝ) : ℂ) * iteratedDeriv j g x
    simp_rw [show ∀ j, (adjCoeff p q m j : ℂ) * (((q - p * ((m + 1 : ℕ) : ℝ) + j : ℝ) : ℂ) *
        ((x ^ (q - 1 - p * ((m + 1 : ℕ) : ℝ) + j) : ℝ) : ℂ) * iteratedDeriv j g x +
        ((x ^ (q - 1 - p * ((m + 1 : ℕ) : ℝ) + (j + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
        iteratedDeriv (j + 1) g x) =
        (adjCoeff p q m j : ℂ) * ((q - p * ((m + 1 : ℕ) : ℝ) + j : ℝ) : ℂ) * T j +
        (adjCoeff p q m j : ℂ) * T (j + 1) from fun j ↦ by simp only [T]; ring,
      Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' _ m, Finset.sum_range_succ _ m,
      show (∑ j ∈ Finset.range (m + 1 + 1), (adjCoeff p q (m + 1) j : ℂ) *
          ((x ^ (q - 1 - p * ((m + 1 : ℕ) : ℝ) + j) : ℝ) : ℂ) * iteratedDeriv j g x) =
        ∑ j ∈ Finset.range (m + 1 + 1), (adjCoeff p q (m + 1) j : ℂ) * T j from
        Finset.sum_congr rfl fun j _ ↦ by simp only [T]; ring,
      Finset.sum_range_succ _ (m + 1), Finset.sum_range_succ' _ m]
    simp only [Nat.cast_zero, add_zero, adjCoeff_diag, Complex.ofReal_one, one_mul]
    rw [show ∑ j ∈ Finset.range m, (adjCoeff p q (m + 1) (j + 1) : ℂ) * T (j + 1) =
        (∑ j ∈ Finset.range m, (adjCoeff p q m (j + 1) : ℂ) *
          ((q : ℂ) - (p : ℂ) * ((m : ℂ) + 1) + ((j : ℂ) + 1)) * T (j + 1)) +
        ∑ j ∈ Finset.range m, (adjCoeff p q m j : ℂ) * T (j + 1) from by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [adjCoeff]; push_cast; ring,
      show (adjCoeff p q (m + 1) 0 : ℂ) * T 0 = (adjCoeff p q m 0 : ℂ) *
        ((q : ℂ) - (p : ℂ) * ((m : ℂ) + 1)) * T 0 from by rw [adjCoeff]; push_cast; ring]
    push_cast; ring
theorem iterate_adjStep_rpow_mul_cutoff {s lam p q : ℝ} (hlam : lam ≠ 0) (hp : p ≠ 0)
    (l : ℕ) {a φ : ℝ → ℂ} (ha : ContDiff ℝ ∞ a) {r : ℝ} (hφ : HasUnitCutoff r φ)
    (h : Fin 2) (χ : 𝓢(ℝ, ℂ)) (k : ℕ) (ε : ℝ) {x : ℝ} (hx : x ∈ Ioi (0 : ℝ)) :
    (adjStep s lam p)^[l] (fun t : ℝ ↦ ((t ^ (q - 1) : ℝ) : ℂ) * (a t * psiCutoff h φ t *
        iteratedDeriv k (fun y ↦ χ (ε * y)) t)) x =
      ((s : ℂ) * Complex.I / ((lam : ℂ) * (p : ℂ))) ^ l *
        ∑ j ∈ Finset.range (l + 1), (adjCoeff p q l j : ℂ) *
          ((x ^ (q - 1 - p * l + j) : ℝ) : ℂ) * iteratedDeriv j (fun t ↦ a t * psiCutoff h φ t *
            iteratedDeriv k (fun y ↦ χ (ε * y)) t) x :=
  iterate_adjStep_rpow_mul hlam hp l (((ha.mul (hφ.contDiff_psiCutoff h)).mul
    (contDiff_iteratedDeriv_dilated χ k ε)).contDiffOn.of_le (by simp)) hx
theorem iterate_adjStep_rpow_mul_no_chi {s lam p q : ℝ} (hlam : lam ≠ 0) (hp : p ≠ 0)
    (l : ℕ) {a φ : ℝ → ℂ} (ha : ContDiff ℝ ∞ a) {r : ℝ} (hφ : HasUnitCutoff r φ)
    (h : Fin 2) {x : ℝ} (hx : x ∈ Ioi (0 : ℝ)) :
    (adjStep s lam p)^[l] (fun t : ℝ ↦ ((t ^ (q - 1) : ℝ) : ℂ) * (a t * psiCutoff h φ t)) x =
      ((s : ℂ) * Complex.I / ((lam : ℂ) * (p : ℂ))) ^ l *
        ∑ j ∈ Finset.range (l + 1), (adjCoeff p q l j : ℂ) *
          ((x ^ (q - 1 - p * l + j) : ℝ) : ℂ) *
            iteratedDeriv j (fun t ↦ a t * psiCutoff h φ t) x :=
  iterate_adjStep_rpow_mul hlam hp l
    ((ha.mul (hφ.contDiff_psiCutoff h)).contDiffOn.of_le (by simp)) hx
theorem iterate_adjStep_rpow_mul_psi_one_eq_zero {s lam p q : ℝ} (hlam : lam ≠ 0) (hp : p ≠ 0)
    (l : ℕ) {a φ : ℝ → ℂ} (ha : ContDiff ℝ ∞ a) {r : ℝ} (hφ : HasUnitCutoff r φ)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (adjStep s lam p)^[l]
      (fun t : ℝ ↦ ((t ^ (q - 1) : ℝ) : ℂ) * (a t * psiCutoff 1 φ t * f t)) x = 0 := by
  rw [iterate_adjStep_rpow_mul hlam hp l (((ha.mul (hφ.contDiff_psiCutoff 1)).mul
    hf).contDiffOn.of_le (by simp)) hx0, Finset.sum_eq_zero fun j _ ↦ ?_, mul_zero]
  rw [iteratedDeriv_fun_mul ((ha.mul (hφ.contDiff_psiCutoff 1)).contDiffAt.of_le (by simp))
    (hf.contDiffAt.of_le (by simp)), Finset.sum_eq_zero fun i _ ↦ ?_, mul_zero]
  rw [iteratedDeriv_fun_mul (ha.contDiffAt.of_le (by simp))
    ((hφ.contDiff_psiCutoff 1).contDiffAt.of_le (by simp)), Finset.sum_eq_zero fun m _ ↦ by
      rw [hφ.iteratedDeriv_psiCutoff_one_eq_zero_of_abs_le (i - m) (abs_le.2 ⟨by linarith, hx1⟩),
        mul_zero], mul_zero, zero_mul]

/-! ### Explicit `estimate_of_L_star` bounds -/

private theorem norm_iterate_adjStep_rpow_mul_general_le {p q τ δ r : ℝ} (hp : 0 < p) (hδ : -1 ≤ δ)
    {φ : ℝ → ℂ} (hφ : HasUnitCutoff r φ) (h : Fin 2) (l m : ℕ) {B : ℕ → ℝ} (hBpos : ∀ v, 0 < B v) :
    ∃ C > 0, ∀ {a : ℝ → ℂ}, InClassA τ δ a → ∀ {s : ℝ}, s = 1 ∨ s = -1 →
      ∀ {lam : ℝ}, 0 < lam → ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f → ∀ {M : ℝ}, 0 ≤ M →
        (∀ v ≤ l, ∀ y : ℝ, 1 ≤ y →
          ‖iteratedDeriv v f y‖ ≤ M * B v * jpBracket1D y ^ (-(m : ℝ) - v)) →
        ∀ {x : ℝ}, 1 ≤ x →
          ‖(adjStep s lam p)^[l]
            (fun t : ℝ ↦ ((t ^ (q - 1) : ℝ) : ℂ) * (a t * psiCutoff h φ t * f t)) x‖ ≤
            C * M * lam ^ (-(l : ℝ)) * symbolSeminorm τ δ l a *
              jpBracket1D x ^ (posPart (q + τ) - 1 - (p - 1 - δ) * l - m) := by
  let Bmax := (Finset.range (l + 1)).sup' (by simp) B
  have hBmax_pos : 0 < Bmax :=
    (hBpos 0).trans_le (Finset.le_sup' B (Finset.mem_range.2 (Nat.zero_lt_succ l)))
  let K := (4 : ℝ) ^ l * Bmax * psiCutoffSeminorm r l (psiCutoff h φ)
  let C := p ^ (-(l : ℝ)) *
    (∑ j ∈ Finset.range (l + 1), |adjCoeff p q l j| * 2 ^ (|q - 1 - p * l + j| / 2)) * K
  have hKpos : 0 < K := mul_pos (mul_pos (by positivity) hBmax_pos)
    (lt_of_lt_of_le zero_lt_one (one_le_psiCutoffSeminorm r l _))
  refine ⟨C, mul_pos (mul_pos (Real.rpow_pos_of_pos hp _) (lt_of_lt_of_le
    (by rw [adjCoeff_diag, abs_one, one_mul]; positivity) (Finset.single_le_sum (fun _ _ ↦ by
      positivity) (Finset.self_mem_range_succ l)))) hKpos, fun {a} ha {s} hs {lam} hlam
    {f} hf {M} hM hB {x} hx ↦ ?_⟩
  have hS := symbolSeminorm_nonneg τ δ l a
  have hψ1 : 0 ≤ psiCutoffSeminorm r l (psiCutoff h φ) := le_trans zero_le_one
    (one_le_psiCutoffSeminorm r l _)
  have hs_norm : ‖(s : ℂ)‖ = 1 := by rcases hs with rfl | rfl <;> simp
  rw [iterate_adjStep_rpow_mul hlam.ne' hp.ne' l
    (((ha.1.mul (hφ.contDiff_psiCutoff h)).mul hf).contDiffOn.of_le (by simp))
    (zero_lt_one.trans_le hx), norm_mul, norm_pow,
    show ‖(s : ℂ) * Complex.I / ((lam : ℂ) * (p : ℂ))‖ ^ l =
        p ^ (-(l : ℝ)) * lam ^ (-(l : ℝ)) from by
      rw [norm_div, norm_mul, norm_mul, hs_norm, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlam, abs_of_pos hp,
        one_div, mul_inv, mul_pow, inv_pow, inv_pow, ← Real.rpow_natCast p l, ← Real.rpow_neg hp.le,
        ← Real.rpow_natCast lam l, ← Real.rpow_neg hlam.le, mul_comm]]
  have hleib : ∀ j ≤ l, ‖iteratedDeriv j (fun t ↦ a t * psiCutoff h φ t * f t) x‖ ≤
      K * M * symbolSeminorm τ δ l a * jpBracket1D x ^ (τ + δ * j - m) := fun j hjl ↦ by
    have hpf : ∀ k ≤ j, ‖iteratedDeriv k (fun t ↦ psiCutoff h φ t * f t) x‖ ≤
        (2 : ℝ) ^ l * (psiCutoffSeminorm r l (psiCutoff h φ) * (M * Bmax)) *
          jpBracket1D x ^ (-(m : ℝ) + (-1 : ℝ) * k) := fun k hkj ↦
      ((norm_iteratedDeriv_mul_le (hφ.contDiff_psiCutoff h) hf hψ1 (mul_nonneg hM hBmax_pos.le)
        (le_refl (-1)) (fun i hik ↦ by
          rw [zero_add, neg_one_mul]
          exact hφ.norm_iteratedDeriv_psiCutoff_le h (hik.trans (hkj.trans hjl)) x)
        fun i hik ↦ (hB i (hik.trans (hkj.trans hjl)) x hx).trans <| by
          rw [show -(m : ℝ) - (i : ℝ) = -(m : ℝ) + (-1 : ℝ) * (i : ℝ) by ring]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Finset.le_sup' B
            (Finset.mem_range.2 (Nat.lt_succ_of_le (hik.trans (hkj.trans hjl))))) hM)
            (jpBracket1D_rpow_pos x _).le).trans_eq (by rw [zero_add])).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
          (hkj.trans hjl)) (by positivity)) (jpBracket1D_rpow_pos x _).le)
    rw [show (fun t ↦ a t * psiCutoff h φ t * f t) = fun t ↦ (psiCutoff h φ t * f t) * a t from by
      ext t; ring]
    refine (norm_iteratedDeriv_mul_le ((hφ.contDiff_psiCutoff h).mul hf) ha.1
      (mul_nonneg (by positivity) (mul_nonneg hψ1 (mul_nonneg hM hBmax_pos.le))) hS hδ hpf
      (fun k hk ↦ ha.norm_iteratedDeriv_le_symbolSeminorm (hk.trans hjl) x)).trans ?_
    rw [show -(m : ℝ) + τ + δ * j = τ + δ * j - m by ring]
    have hpow : (2 : ℝ) ^ j * (2 : ℝ) ^ l ≤ (4 : ℝ) ^ l :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hjl) (by positivity)).trans_eq
        (by rw [← mul_pow]; norm_num)
    have hcoeff : (2 : ℝ) ^ j *
        ((2 : ℝ) ^ l * (psiCutoffSeminorm r l (psiCutoff h φ) * (M * Bmax)) *
          symbolSeminorm τ δ l a) ≤ K * M * symbolSeminorm τ δ l a := by
      dsimp only [K]
      calc (2 : ℝ) ^ j * ((2 : ℝ) ^ l * (psiCutoffSeminorm r l (psiCutoff h φ) * (M * Bmax)) *
            symbolSeminorm τ δ l a)
          = ((2 : ℝ) ^ j * (2 : ℝ) ^ l) *
              (Bmax * psiCutoffSeminorm r l (psiCutoff h φ) * M * symbolSeminorm τ δ l a) := by
            ring
        _ ≤ (4 : ℝ) ^ l *
              (Bmax * psiCutoffSeminorm r l (psiCutoff h φ) * M * symbolSeminorm τ δ l a) :=
            mul_le_mul_of_nonneg_right hpow
              (mul_nonneg (mul_nonneg (mul_nonneg hBmax_pos.le hψ1) hM) hS)
        _ = _ := by ring
    exact mul_le_mul_of_nonneg_right hcoeff (jpBracket1D_rpow_pos x _).le
  have hsum_term : ∑ j ∈ Finset.range (l + 1),
      ‖(adjCoeff p q l j : ℂ) * ((x ^ (q - 1 - p * l + j) : ℝ) : ℂ) *
          iteratedDeriv j (fun t ↦ a t * psiCutoff h φ t * f t) x‖ ≤
      ∑ j ∈ Finset.range (l + 1),
        (|adjCoeff p q l j| * 2 ^ (|q - 1 - p * l + j| / 2)) * K * M * symbolSeminorm τ δ l a *
          jpBracket1D x ^ (posPart (q + τ) - 1 - (p - 1 - δ) * l - m) :=
    Finset.sum_le_sum fun j hj ↦ by
      have hjl : j ≤ l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hx) _)]
      have hjp : jpBracket1D x ^ (q - 1 - p * l + j) * jpBracket1D x ^ (τ + δ * j - m) ≤
          jpBracket1D x ^ (posPart (q + τ) - 1 - (p - 1 - δ) * l - m) := by
        rw [← jpBracket1D_rpow_add]; exact jpBracket1D_rpow_le_rpow_of_le
          (by have hqt := le_posPart (q + τ); have : (j : ℝ) ≤ l := Nat.cast_le.2 hjl; nlinarith)
      exact ((mul_le_mul (mul_le_mul_of_nonneg_left (rpow_le_two_pow_mul_jpBracket1D_rpow _ hx)
        (abs_nonneg _)) (hleib j hjl) (norm_nonneg _) (mul_nonneg (abs_nonneg _)
          (mul_nonneg (by positivity) (jpBracket1D_rpow_pos x _).le))).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left hjp (by positivity))
  exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (hsum_term.trans_eq
    (by rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul])))
    (by positivity)).trans_eq (by simp only [C]; ring)

/-- Concrete `ε`-dependent bound in the proof of Lemma 3.2 (ii): valid for `h = 0, 1`,
arbitrary `l, m : ℕ`, and `x ≥ 1`. -/
theorem norm_iterate_adjStep_rpow_mul_cutoff_le {p q τ δ r : ℝ} (hp : 0 < p) (hδ : -1 ≤ δ)
    {φ : ℝ → ℂ} (hφ : HasUnitCutoff r φ) (h : Fin 2) (χ : 𝓢(ℝ, ℂ)) (k l m : ℕ) :
    ∃ C > 0, ∀ {a : ℝ → ℂ}, InClassA τ δ a → ∀ {s : ℝ}, s = 1 ∨ s = -1 →
      ∀ {lam : ℝ}, 0 < lam → ∀ {ε : ℝ}, ε ∈ Ioo (0 : ℝ) 1 → ∀ {x : ℝ}, 1 ≤ x →
        ‖(adjStep s lam p)^[l]
          (fun t : ℝ ↦ ((t ^ (q - 1) : ℝ) : ℂ) * (a t * psiCutoff h φ t *
            iteratedDeriv k (fun y ↦ χ (ε * y)) t)) x‖ ≤
          C * ε ^ (-((m + l : ℕ) : ℝ)) * lam ^ (-(l : ℝ)) * symbolSeminorm τ δ l a *
            jpBracket1D x ^ (posPart (q + τ) - 1 - (p - 1 - δ) * l - m) := by
  choose B hBpos hBbd using fun v : ℕ ↦ schwartz_dilated_iteratedDeriv_rpow_bound χ (k + v) (m + v)
  obtain ⟨C, hCpos, hgen⟩ := norm_iterate_adjStep_rpow_mul_general_le (p := p) (q := q) (τ := τ)
    hp hδ hφ h l m hBpos
  refine ⟨C, hCpos, fun {a} ha {s} hs {lam} hlam {ε} hε {x} hx ↦
    hgen ha hs hlam (contDiff_iteratedDeriv_dilated χ k ε)
      (Real.rpow_pos_of_pos hε.1 _).le (fun v hvl y _ ↦ ?_) hx⟩
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
    Nat.add_comm v k, ← iteratedDeriv_eq_iterate]
  have hε_le : ε ^ (-((m + v : ℕ) : ℝ)) ≤ ε ^ (-((m + l : ℕ) : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2.le
      (by push_cast; linarith [show (v : ℝ) ≤ l from Nat.cast_le.2 hvl])
  rw [show -(m : ℝ) - (v : ℝ) = -((m + v : ℕ) : ℝ) by push_cast; ring]
  exact ((hBbd v ε hε y).trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hε_le (hBpos v).le) (jpBracket1D_rpow_pos y _).le)
private theorem norm_iterate_adjStep_psi_one_aux {p q τ δ r : ℝ} (hp : 0 < p) (hδ : -1 ≤ δ)
    {φ : ℝ → ℂ} (hφ : HasUnitCutoff r φ) (l : ℕ) {B : ℕ → ℝ} (hBpos : ∀ v, 0 < B v) :
    ∃ C > 0, ∀ {a : ℝ → ℂ}, InClassA τ δ a → ∀ {s : ℝ}, s = 1 ∨ s = -1 →
      ∀ {lam : ℝ}, 0 < lam → ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f →
        (∀ v ≤ l, ∀ y : ℝ, 1 ≤ y → ‖iteratedDeriv v f y‖ ≤ B v * jpBracket1D y ^ (-(v : ℝ))) →
        ∀ {x : ℝ}, 0 < x →
          ‖(adjStep s lam p)^[l]
            (fun t : ℝ ↦ ((t ^ (q - 1) : ℝ) : ℂ) * (a t * psiCutoff 1 φ t * f t)) x‖ ≤
            C * lam ^ (-(l : ℝ)) * symbolSeminorm τ δ l a *
              jpBracket1D x ^ (posPart (q + τ) - 1 - (p - 1 - δ) * l) := by
  obtain ⟨C, hCpos, hgen⟩ := norm_iterate_adjStep_rpow_mul_general_le (p := p) (q := q) (τ := τ)
    hp hδ hφ 1 l 0 hBpos
  refine ⟨C, hCpos, fun {a} ha {s} hs {lam} hlam {f} hf hB {x} hx ↦ ?_⟩
  rcases le_or_gt x 1 with hx1 | hx1
  · rw [iterate_adjStep_rpow_mul_psi_one_eq_zero hlam.ne' hp.ne' l ha.1 hφ hf hx hx1, norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hCpos.le (Real.rpow_pos_of_pos hlam _).le)
      (symbolSeminorm_nonneg τ δ l a)) (jpBracket1D_rpow_pos x _).le
  · simpa only [mul_one, Nat.cast_zero, sub_zero] using hgen ha hs hlam hf zero_le_one
      (fun v hv y hy ↦ by
        simpa only [one_mul, Nat.cast_zero, neg_zero, zero_sub] using hB v hv y hy) hx1.le

/-- Concrete `ε`-independent bound for `h = 1` (`ψ = 1 - φ`) and `x ∈ (0, ∞)` (used in Theorem 3.3
(ii)): `C` does not depend on `a`, `s`, `lam`, `ε`, or `x`. -/
theorem norm_iterate_adjStep_rpow_mul_psi_cutoff_le {p q τ δ r : ℝ} (hp : 0 < p) (hδ : -1 ≤ δ)
    {φ : ℝ → ℂ} (hφ : HasUnitCutoff r φ) (χ : 𝓢(ℝ, ℂ)) (k l : ℕ) :
    ∃ C > 0, ∀ {a : ℝ → ℂ}, InClassA τ δ a → ∀ {s : ℝ}, s = 1 ∨ s = -1 →
      ∀ {lam : ℝ}, 0 < lam → ∀ {ε : ℝ}, ε ∈ Ioo (0 : ℝ) 1 → ∀ {x : ℝ}, 0 < x →
        ‖(adjStep s lam p)^[l]
          (fun t : ℝ ↦ ((t ^ (q - 1) : ℝ) : ℂ) * (a t * psiCutoff 1 φ t *
            iteratedDeriv k (fun y ↦ χ (ε * y)) t)) x‖ ≤
          C * lam ^ (-(l : ℝ)) * symbolSeminorm τ δ l a *
            jpBracket1D x ^ (posPart (q + τ) - 1 - (p - 1 - δ) * l) := by
  choose B hBpos hBbd using fun v : ℕ ↦ schwartz_dilated_iteratedDeriv_bound χ (k + v)
  obtain ⟨C, hCpos, haux⟩ := norm_iterate_adjStep_psi_one_aux (q := q) (τ := τ) hp hδ hφ l hBpos
  refine ⟨C, hCpos, fun {a} ha {s} hs {lam} hlam {ε} hε {x} hx ↦
    haux ha hs hlam (contDiff_iteratedDeriv_dilated χ k ε) (fun v _ y _ ↦ ?_) hx⟩
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
    Nat.add_comm v k, ← iteratedDeriv_eq_iterate]
  exact (hBbd v ε hε y).trans (mul_le_mul_of_nonneg_left
    (jpBracket1D_rpow_le_rpow_of_le (by push_cast; linarith)) (hBpos v).le)

/-- Cutoff-free bound for `h = 1` (`ψ = 1 - φ`, without `χ_ε`) on `(0, ∞)`. -/
theorem norm_iterate_adjStep_rpow_mul_psi_le {p q τ δ r : ℝ} (hp : 0 < p) (hδ : -1 ≤ δ)
    {φ : ℝ → ℂ} (hφ : HasUnitCutoff r φ) (l : ℕ) :
    ∃ C > 0, ∀ {a : ℝ → ℂ}, InClassA τ δ a → ∀ {s : ℝ}, s = 1 ∨ s = -1 →
      ∀ {lam : ℝ}, 0 < lam → ∀ {x : ℝ}, 0 < x →
        ‖(adjStep s lam p)^[l]
          (fun t : ℝ ↦ ((t ^ (q - 1) : ℝ) : ℂ) * (a t * psiCutoff 1 φ t)) x‖ ≤
          C * lam ^ (-(l : ℝ)) * symbolSeminorm τ δ l a *
            jpBracket1D x ^ (posPart (q + τ) - 1 - (p - 1 - δ) * l) := by
  obtain ⟨C, hCpos, haux⟩ :=
    norm_iterate_adjStep_psi_one_aux (q := q) (τ := τ) hp hδ hφ l (fun _ ↦ zero_lt_one)
  refine ⟨C, hCpos, fun {a} ha {s} hs {lam} hlam {x} hx ↦ ?_⟩
  rw [show (fun t : ℝ ↦ ((t ^ (q - 1) : ℝ) : ℂ) * (a t * psiCutoff 1 φ t)) =
      fun t : ℝ ↦ ((t ^ (q - 1) : ℝ) : ℂ) * (a t * psiCutoff 1 φ t * (fun _ : ℝ ↦ (1 : ℂ)) t)
      from by ext t; simp]
  refine haux ha hs hlam contDiff_const (fun v _ y _ ↦ ?_) hx
  rw [iteratedDeriv_const]; split_ifs with hv
  · subst hv; simp
  · rw [norm_zero, one_mul]; exact (jpBracket1D_rpow_pos y _).le

/-! ### Integration indices `indexL0` and `indexLpq` -/

/-- Index `l_0 := [q / p)` as a natural number (positive when `0 < p < q`). -/
@[expose] def indexL0 (p q : ℝ) : ℕ := (strictFloor (q / p)).toNat
theorem indexL0_def (p q : ℝ) : indexL0 p q = (strictFloor (q / p)).toNat := rfl
theorem indexL0_cast_eq {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (indexL0 p q : ℤ) = strictFloor (q / p) :=
  Int.toNat_of_nonneg (strictFloor_nonneg_of_pos (div_pos hq hp))
theorem indexL0_pos {p q : ℝ} (hp : 0 < p) (hpq : p < q) : 0 < indexL0 p q := by
  have := one_le_strictFloor_of_one_lt ((one_lt_div hp).2 hpq); rw [indexL0_def]; omega
theorem indexL0_spec {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    q / p - 1 ≤ (indexL0 p q : ℝ) ∧ (indexL0 p q : ℝ) < q / p := by
  rw [show (indexL0 p q : ℝ) = (strictFloor (q / p) : ℝ) by exact_mod_cast indexL0_cast_eq hp hq]
  exact strictFloor_spec (q / p)
theorem q_sub_p_mul_indexL0_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 < q - p * (indexL0 p q : ℝ) := by
  linarith [(lt_div_iff₀ hp).1 (indexL0_spec hp hq).2]
theorem q_sub_p_mul_indexL0_le {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    q - p * (indexL0 p q : ℝ) ≤ p := by
  linarith [(div_le_iff₀ hp).1 (sub_le_iff_le_add.1 (indexL0_spec hp hq).1)]

/-- Decay integration-by-parts threshold `l_{p,q} := [(q + τ)⁺ / (p - 1 - δ)] + 1`. -/
@[expose] def indexLpq (p q τ δ : ℝ) : ℕ := Nat.floor (posPart (q + τ) / (p - 1 - δ)) + 1
theorem indexLpq_def (p q τ δ : ℝ) :
    indexLpq p q τ δ = Nat.floor (posPart (q + τ) / (p - 1 - δ)) + 1 := rfl
theorem indexLpq_pos (p q τ δ : ℝ) : 0 < indexLpq p q τ δ := Nat.succ_pos _
theorem posPart_div_lt_indexLpq {p q τ δ : ℝ} :
    posPart (q + τ) / (p - 1 - δ) < (indexLpq p q τ δ : ℝ) := by
  rw [indexLpq_def, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
theorem posPart_sub_one_sub_mul_indexLpq_lt_neg_one {p q τ δ : ℝ} (hδ : δ < p - 1) {l : ℕ}
    (hl : indexLpq p q τ δ ≤ l) : posPart (q + τ) - 1 - (p - 1 - δ) * (l : ℝ) < -1 := by
  linarith [mul_comm (p - 1 - δ) l ▸ (div_lt_iff₀ (by linarith)).1
    (posPart_div_lt_indexLpq.trans_le (Nat.cast_le.2 hl))]

/-! ### Lemma 3.2 (ii)–(iv): Integrability, boundary vanishing, and IBP on `(0, ∞)` -/

private theorem norm_exp_phase (s lam p x : ℝ) :
    ‖Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ)))‖ = 1 := by
  rw [Complex.norm_exp, show ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))).re = 0 by
    simp [Complex.mul_re], Real.exp_zero]
private theorem tendsto_jpBracket1D_rpow_neg_atTop (K : ℝ) {α : ℝ} (hα : α < 0) :
    Tendsto (fun x : ℝ ↦ K * jpBracket1D x ^ α) atTop (𝓝 0) := by
  simpa [neg_neg] using ((tendsto_rpow_neg_atTop (neg_pos.mpr hα)).comp (tendsto_atTop_mono
    (fun x ↦ le_trans (le_abs_self x) (abs_le_jpBracket1D x)) tendsto_id)).const_mul K
private theorem norm_boundary_Ioc_le {s lam p x : ℝ} (hlam : 0 < lam) (hp : 0 < p) (hx : 0 < x)
    (z : ℂ) :
    ‖Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
      (((s : ℂ) * Complex.I * (lam : ℂ) * (p : ℂ) * ((x ^ (p - 1) : ℝ) : ℂ))⁻¹ * z)‖ ≤
      (|s| * lam * p)⁻¹ * x ^ (-(p - 1)) * ‖z‖ := by
  rw [norm_mul, norm_mul, norm_exp_phase, one_mul, norm_inv, norm_mul, norm_mul, norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hlam, abs_of_pos hp, abs_of_pos (Real.rpow_pos_of_pos hx _),
    mul_inv, ← Real.rpow_neg hx.le]
private theorem norm_boundary_term_le {s lam p x : ℝ} (hs : s = 1 ∨ s = -1) (hlam : 0 < lam)
    (hp : 0 < p) (hx : 1 ≤ x) (z : ℂ) :
    ‖Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
      (((s : ℂ) * Complex.I * (lam : ℂ) * (p : ℂ) * ((x ^ (p - 1) : ℝ) : ℂ))⁻¹ * z)‖ ≤
      (lam * p)⁻¹ * 2 ^ (|-(p - 1)| / 2) * jpBracket1D x ^ (-(p - 1)) * ‖z‖ := by
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  refine (norm_boundary_Ioc_le hlam hp (zero_lt_one.trans_le hx) z).trans ?_; rw [hs_abs, one_mul]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (rpow_le_two_pow_mul_jpBracket1D_rpow _ hx) (by positivity)) (norm_nonneg z)).trans_eq (by ring)
private theorem norm_iterate_adjStep_Ioc_le {s lam p q : ℝ} (hlam : 0 < lam) (hp : 0 < p)
    {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (l : ℕ) :
    ∃ K ≥ 0, ∀ x ∈ Ioc (0 : ℝ) 1,
      ‖(adjStep s lam p)^[l] (fun t : ℝ ↦ ((t ^ (q - 1) : ℝ) : ℂ) * g t) x‖ ≤
        K * x ^ (q - 1 - p * l) := by
  have hM_ex : ∀ j : ℕ, ∃ M ≥ 0, ∀ x ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv j g x‖ ≤ M := fun j ↦
    let ⟨M, hM⟩ := (isCompact_Icc.image (hg.continuous_iteratedDeriv j (by simp)).norm).bddAbove
    ⟨max M 0, le_max_right _ _, fun x hx ↦ (hM (mem_image_of_mem _ hx)).trans (le_max_left _ _)⟩
  choose M hM0 hMbd using hM_ex
  let K := (|s| / (lam * p)) ^ l * ∑ j ∈ Finset.range (l + 1), |adjCoeff p q l j| * M j
  have hpref_nn : 0 ≤ (|s| / (lam * p)) ^ l :=
    pow_nonneg (div_nonneg (abs_nonneg _) (mul_nonneg hlam.le hp.le)) l
  refine ⟨K, mul_nonneg hpref_nn (Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (hM0 j)),
    fun x hx ↦ ?_⟩
  rw [iterate_adjStep_rpow_mul hlam.ne' hp.ne' l (hg.contDiffOn.of_le (by simp)) hx.1, norm_mul,
    norm_pow, norm_div, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Complex.norm_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hlam, abs_of_pos hp]
  have hterm : ∑ j ∈ Finset.range (l + 1), ‖(adjCoeff p q l j : ℂ) *
        ((x ^ (q - 1 - p * l + j) : ℝ) : ℂ) * iteratedDeriv j g x‖ ≤
      ∑ j ∈ Finset.range (l + 1), |adjCoeff p q l j| * M j * x ^ (q - 1 - p * l) :=
    Finset.sum_le_sum fun j _ ↦ by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx.1 _)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2
        (by linarith [j.cast_nonneg (α := ℝ)] : q - 1 - p * l ≤ q - 1 - p * l + j))
        (abs_nonneg _)) (hMbd j x ⟨hx.1.le, hx.2⟩) (norm_nonneg _)
        (mul_nonneg (abs_nonneg _) (Real.rpow_pos_of_pos hx.1 _).le)).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans hterm) hpref_nn).trans_eq
    (by rw [← Finset.sum_mul, mul_assoc])
private theorem continuousOn_Ioi_iterate_adjStep_cutoff {s lam p q : ℝ} (hlam : lam ≠ 0)
    (hp : p ≠ 0) (l : ℕ) {a φ : ℝ → ℂ} (ha : ContDiff ℝ ∞ a) {r : ℝ} (hφ : HasUnitCutoff r φ)
    (h : Fin 2) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContinuousOn (fun x : ℝ ↦
      Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
        (adjStep s lam p)^[l]
          (fun t : ℝ ↦ ((t ^ (q - 1) : ℝ) : ℂ) * (a t * psiCutoff h φ t * f t)) x) (Ioi 0) := by
  have hg := (ha.mul (hφ.contDiff_psiCutoff h)).mul hf
  have hcont_rhs : ContinuousOn (fun x : ℝ ↦
      Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
        (((s : ℂ) * Complex.I / ((lam : ℂ) * (p : ℂ))) ^ l *
          ∑ j ∈ Finset.range (l + 1), (adjCoeff p q l j : ℂ) *
            ((x ^ (q - 1 - p * l + j) : ℝ) : ℂ) * iteratedDeriv j (fun t ↦
              a t * psiCutoff h φ t * f t) x)) (Ioi 0) :=
    ContinuousOn.mul
      (ContinuousOn.cexp (ContinuousOn.mul continuousOn_const (ContinuousOn.mul continuousOn_const
        (Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_id.rpow_const fun _ hx ↦ Or.inl (ne_of_gt hx))))))
      (ContinuousOn.mul continuousOn_const (continuousOn_finsetSum _ fun j _ ↦
        ((Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_id.rpow_const fun _ hx ↦ Or.inl (ne_of_gt hx))).const_mul _).mul
          (hg.continuous_iteratedDeriv j (by simp)).continuousOn))
  exact hcont_rhs.congr fun x hx ↦
    congrArg (Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) * ·)
      (iterate_adjStep_rpow_mul hlam hp l (hg.contDiffOn.of_le (by simp)) hx)

/-- Part (ii) of Lemma 3.2: absolute convergence on `(0, ∞)` of the oscillatory integrand
after `l` applications of `± L*`, either for `h = 0` with `q > p` and `l ≤ [q / p)` or for
`h = 1` with arbitrary `l : ℕ`. -/
theorem integrableOn_exp_iterate_adjStep_cutoff {s lam p q τ δ r : ℝ} (hs : s = 1 ∨ s = -1)
    (hlam : 0 < lam) (hp : 0 < p) (_hq : 0 < q) (hδ : -1 ≤ δ) {a φ : ℝ → ℂ}
    (ha : InClassA τ δ a) (hφ : HasUnitCutoff r φ) (h : Fin 2) (χ : 𝓢(ℝ, ℂ)) (k l : ℕ)
    (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hl : (p < q ∧ h = 0 ∧ (l : ℤ) ≤ strictFloor (q / p)) ∨ h = 1) :
    IntegrableOn (fun x : ℝ ↦
      Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
        (adjStep s lam p)^[l]
          (fun t : ℝ ↦ ((t ^ (q - 1) : ℝ) : ℂ) * (a t * psiCutoff h φ t *
            iteratedDeriv k (fun y ↦ χ (ε * y)) t)) x) (Ioi 0) := by
  let F : ℝ → ℂ := fun x ↦
    Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
      (adjStep s lam p)^[l] (fun t : ℝ ↦ ((t ^ (q - 1) : ℝ) : ℂ) *
        (a t * psiCutoff h φ t * iteratedDeriv k (fun y ↦ χ (ε * y)) t)) x
  have hcont := continuousOn_Ioi_iterate_adjStep_cutoff (s := s) (q := q) hlam.ne' hp.ne'
    l ha.1 hφ h (contDiff_iteratedDeriv_dilated χ k ε)
  have hIoc : IntegrableOn F (Ioc 0 1) := by
    rcases hl with ⟨_, rfl, hle⟩ | rfl
    · have hexp_neg1 : -1 < q - 1 - p * l := by
        linarith [(lt_div_iff₀ hp).1 ((show (l : ℝ) ≤ (strictFloor (q / p) : ℝ) by
          exact_mod_cast hle).trans_lt (strictFloor_spec _).2)]
      obtain ⟨K, _, hKbd⟩ := norm_iterate_adjStep_Ioc_le (s := s) (q := q) hlam hp
        ((ha.1.mul (hφ.contDiff_psiCutoff 0)).mul (contDiff_iteratedDeriv_dilated χ k ε)) l
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      refine (((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2
        hexp_neg1).const_mul K).mono'
        ((hcont.mono Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      dsimp only [F]; rw [norm_mul, norm_exp_phase, one_mul]; exact hKbd x ⟨hx.1, hx.2.le⟩
    · exact (integrableOn_zero (μ := volume) (s := Ioc 0 1)).congr_fun (fun x hx ↦ by
        dsimp only [F]; rw [iterate_adjStep_rpow_mul_psi_one_eq_zero hlam.ne' hp.ne' l ha.1 hφ
          (contDiff_iteratedDeriv_dilated χ k ε) hx.1 hx.2, mul_zero]) measurableSet_Ioc
  have hIoi1 : IntegrableOn F (Ioi 1) := by
    let m := Nat.ceil (posPart (q + τ) + max 0 (-(p - 1 - δ) * l)) + 2
    obtain ⟨C, _, hbd⟩ := norm_iterate_adjStep_rpow_mul_cutoff_le (τ := τ) hp hδ hφ h χ k l m
    have hm : posPart (q + τ) + max 0 (-(p - 1 - δ) * l) + 2 ≤ (m : ℝ) := by
      have hceil := Nat.le_ceil (posPart (q + τ) + max 0 (-(p - 1 - δ) * l))
      dsimp only [m]; push_cast; linarith
    have hexp : posPart (q + τ) - 1 - (p - 1 - δ) * l - m < -1 := by
      linarith [le_max_right 0 (-(p - 1 - δ) * l)]
    refine (((integrable_jpBracket1D_rpow hexp).const_mul (C * ε ^ (-((m + l : ℕ) : ℝ)) *
        lam ^ (-(l : ℝ)) * symbolSeminorm τ δ l a)).integrableOn).mono'
      ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    dsimp only [F]; rw [norm_mul, norm_exp_phase, one_mul]; exact hbd ha hs hlam hε (le_of_lt hx)
  exact (hIoc.union hIoi1).mono_set Ioi_subset_Ioc_union_Ioi

/-- Cutoff-free version of Lemma 3.2 (ii) for `h = 1` (`ψ = 1 - φ`) and `l ≥ l_{p,q}`. -/
theorem integrableOn_exp_iterate_adjStep_psi {s lam p q τ δ r : ℝ} (hs : s = 1 ∨ s = -1)
    (hlam : 0 < lam) (hp : 0 < p) (hδ : -1 ≤ δ) (hδp : δ < p - 1) {a φ : ℝ → ℂ}
    (ha : InClassA τ δ a) (hφ : HasUnitCutoff r φ) {l : ℕ} (hl : indexLpq p q τ δ ≤ l) :
    IntegrableOn (fun x : ℝ ↦
      Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
        (adjStep s lam p)^[l]
          (fun t : ℝ ↦ ((t ^ (q - 1) : ℝ) : ℂ) * (a t * psiCutoff 1 φ t)) x) (Ioi 0) := by
  obtain ⟨C, _, hbd⟩ := norm_iterate_adjStep_rpow_mul_psi_le (q := q) (τ := τ) hp hδ hφ l
  have hcont : ContinuousOn (fun x : ℝ ↦
      Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
        (adjStep s lam p)^[l]
          (fun t : ℝ ↦ ((t ^ (q - 1) : ℝ) : ℂ) * (a t * psiCutoff 1 φ t)) x) (Ioi 0) := by
    simpa only [show (fun t : ℝ ↦ ((t ^ (q - 1) : ℝ) : ℂ) * (a t * psiCutoff 1 φ t)) =
      fun t : ℝ ↦ ((t ^ (q - 1) : ℝ) : ℂ) * (a t * psiCutoff 1 φ t * (fun _ : ℝ ↦ (1 : ℂ)) t)
      from by ext t; simp] using continuousOn_Ioi_iterate_adjStep_cutoff hlam.ne' hp.ne' l ha.1
      hφ 1 (contDiff_const (c := (1 : ℂ)))
  refine (((integrable_jpBracket1D_rpow
    (posPart_sub_one_sub_mul_indexLpq_lt_neg_one hδp hl)).const_mul
    (C * lam ^ (-(l : ℝ)) * symbolSeminorm τ δ l a)).integrableOn).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [norm_mul, norm_exp_phase, one_mul]; exact hbd ha hs hlam hx

/-- Part (iii) of Lemma 3.2 at `x → 0⁺`. -/
theorem tendsto_boundary_nhdsGT_zero {s lam p q τ δ r : ℝ} (hlam : 0 < lam) (hp : 0 < p)
    (_hq : 0 < q) {a φ : ℝ → ℂ} (ha : InClassA τ δ a) (hφ : HasUnitCutoff r φ) (h : Fin 2)
    (χ : 𝓢(ℝ, ℂ)) (k : ℕ) {l : ℕ} (hl1 : 1 ≤ l) (ε : ℝ)
    (hl : (p < q ∧ h = 0 ∧ (l : ℤ) ≤ strictFloor (q / p)) ∨ h = 1) :
    Tendsto (fun x : ℝ ↦
      Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
        (((s : ℂ) * Complex.I * (lam : ℂ) * (p : ℂ) * ((x ^ (p - 1) : ℝ) : ℂ))⁻¹ *
          (adjStep s lam p)^[l - 1]
            (fun t : ℝ ↦ ((t ^ (q - 1) : ℝ) : ℂ) * (a t * psiCutoff h φ t *
              iteratedDeriv k (fun y ↦ χ (ε * y)) t)) x)) (𝓝[>] 0) (𝓝 0) := by
  rcases hl with ⟨_, rfl, hle⟩ | rfl
  · rw [tendsto_zero_iff_norm_tendsto_zero]; rcases eq_or_ne s 0 with rfl | _; · simp
    obtain ⟨K, _, hKbd⟩ := norm_iterate_adjStep_Ioc_le (s := s) (q := q) hlam hp
      ((ha.1.mul (hφ.contDiff_psiCutoff 0)).mul (contDiff_iteratedDeriv_dilated χ k ε)) (l - 1)
    have hqpl : 0 < q - p * (l : ℝ) := by
      linarith [(lt_div_iff₀ hp).1 ((show (l : ℝ) ≤ (strictFloor (q / p) : ℝ) by
        exact_mod_cast hle).trans_lt (strictFloor_spec _).2)]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
      simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0)).rpow_const_nhds_zero hqpl).const_mul
        ((|s| * lam * p)⁻¹ * K)) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with x hx
    refine (norm_boundary_Ioc_le hlam hp hx.1 _).trans ((mul_le_mul_of_nonneg_left (hKbd x hx)
      (mul_nonneg (inv_nonneg.2 (mul_nonneg (mul_nonneg (abs_nonneg _) hlam.le) hp.le))
        (Real.rpow_pos_of_pos hx.1 _).le)).trans_eq ?_)
    rw [mul_assoc, mul_left_comm (x ^ _), ← mul_assoc, ← Real.rpow_add hx.1,
      show -(p - 1) + (q - 1 - p * ((l - 1 : ℕ) : ℝ)) = q - p * l by
        rw [Nat.cast_sub hl1]; push_cast; ring]
    ring
  · refine tendsto_const_nhds.congr' ?_; filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with x hx
    rw [iterate_adjStep_rpow_mul_psi_one_eq_zero hlam.ne' hp.ne' (l - 1) ha.1 hφ
      (contDiff_iteratedDeriv_dilated χ k ε) hx.1 hx.2, mul_zero, mul_zero]
private theorem tendsto_boundary_atTop_aux {s lam p α : ℝ} (hs : s = 1 ∨ s = -1) (hlam : 0 < lam)
    (hp : 0 < p) {g : ℝ → ℂ} {M : ℝ} (hα : -(p - 1) + α < 0)
    (hg : ∀ x : ℝ, 1 ≤ x → ‖g x‖ ≤ M * jpBracket1D x ^ α) :
    Tendsto (fun x : ℝ ↦
      Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
        (((s : ℂ) * Complex.I * (lam : ℂ) * (p : ℂ) * ((x ^ (p - 1) : ℝ) : ℂ))⁻¹ * g x))
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_jpBracket1D_rpow_neg_atTop ((lam * p)⁻¹ * 2 ^ (|-(p - 1)| / 2) * M) hα)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  refine (norm_boundary_term_le hs hlam hp hx (g x)).trans ((mul_le_mul_of_nonneg_left (hg x hx)
    (mul_nonneg (mul_nonneg (inv_nonneg.2 (mul_nonneg hlam.le hp.le)) (by positivity))
      (jpBracket1D_rpow_pos x _).le)).trans_eq ?_)
  rw [mul_assoc, mul_left_comm (jpBracket1D x ^ _), ← jpBracket1D_rpow_add]; ring

/-- Part (iii) of Lemma 3.2 at `x → +∞`. -/
theorem tendsto_boundary_atTop {s lam p q τ δ r : ℝ} (hs : s = 1 ∨ s = -1) (hlam : 0 < lam)
    (hp : 0 < p) (hδ : -1 ≤ δ) {a φ : ℝ → ℂ} (ha : InClassA τ δ a) (hφ : HasUnitCutoff r φ)
    (h : Fin 2) (χ : 𝓢(ℝ, ℂ)) (k : ℕ) {l : ℕ} (_hl1 : 1 ≤ l) (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun x : ℝ ↦
      Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
        (((s : ℂ) * Complex.I * (lam : ℂ) * (p : ℂ) * ((x ^ (p - 1) : ℝ) : ℂ))⁻¹ *
          (adjStep s lam p)^[l - 1]
            (fun t : ℝ ↦ ((t ^ (q - 1) : ℝ) : ℂ) * (a t * psiCutoff h φ t *
              iteratedDeriv k (fun y ↦ χ (ε * y)) t)) x)) atTop (𝓝 0) := by
  let m := Nat.ceil (posPart (q + τ) + max 0 (-(p - 1 - δ) * (l - 1 : ℕ)) + max 0 (-(p - 1))) + 2
  obtain ⟨C, _, hbd⟩ :=
    norm_iterate_adjStep_rpow_mul_cutoff_le (q := q) (τ := τ) hp hδ hφ h χ k (l - 1) m
  have hm : posPart (q + τ) + max 0 (-(p - 1 - δ) * (l - 1 : ℕ)) + max 0 (-(p - 1)) + 2 ≤
      (m : ℝ) := by
    have hceil := Nat.le_ceil
      (posPart (q + τ) + max 0 (-(p - 1 - δ) * (l - 1 : ℕ)) + max 0 (-(p - 1)))
    dsimp only [m]; push_cast; linarith
  have hexp : -(p - 1) + (posPart (q + τ) - 1 - (p - 1 - δ) * ((l - 1 : ℕ) : ℝ) - m) < 0 := by
    linarith [le_max_right 0 (-(p - 1 - δ) * ((l - 1 : ℕ) : ℝ)), le_max_right 0 (-(p - 1))]
  exact tendsto_boundary_atTop_aux hs hlam hp hexp fun _ hx ↦ hbd ha hs hlam hε hx

/-- Cutoff-free boundary limit at `0⁺` for `h = 1`. -/
theorem tendsto_boundary_psi_nhdsGT_zero {s lam p q r : ℝ} (hlam : 0 < lam) (hp : 0 < p)
    {a φ : ℝ → ℂ} (ha : ContDiff ℝ ∞ a) (hφ : HasUnitCutoff r φ) (l : ℕ) :
    Tendsto (fun x : ℝ ↦
      Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
        (((s : ℂ) * Complex.I * (lam : ℂ) * (p : ℂ) * ((x ^ (p - 1) : ℝ) : ℂ))⁻¹ *
          (adjStep s lam p)^[l]
            (fun t : ℝ ↦ ((t ^ (q - 1) : ℝ) : ℂ) * (a t * psiCutoff 1 φ t)) x))
      (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_; filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with x hx
  rw [show (fun t : ℝ ↦ ((t ^ (q - 1) : ℝ) : ℂ) * (a t * psiCutoff 1 φ t)) =
      fun t : ℝ ↦ ((t ^ (q - 1) : ℝ) : ℂ) * (a t * psiCutoff 1 φ t * (fun _ : ℝ ↦ (1 : ℂ)) t)
      from by ext t; simp,
    iterate_adjStep_rpow_mul_psi_one_eq_zero hlam.ne' hp.ne' l ha hφ contDiff_const hx.1 hx.2,
    mul_zero, mul_zero]

/-- Cutoff-free boundary limit at `+∞` for `h = 1` and `l ≥ indexLpq p q τ δ`. -/
theorem tendsto_boundary_psi_atTop {s lam p q τ δ r : ℝ} (hs : s = 1 ∨ s = -1) (hlam : 0 < lam)
    (hp : 0 < p) (hδ : -1 ≤ δ) (hδp : δ < p - 1) {a φ : ℝ → ℂ} (ha : InClassA τ δ a)
    (hφ : HasUnitCutoff r φ) {l : ℕ} (hl : indexLpq p q τ δ ≤ l) :
    Tendsto (fun x : ℝ ↦
      Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
        (((s : ℂ) * Complex.I * (lam : ℂ) * (p : ℂ) * ((x ^ (p - 1) : ℝ) : ℂ))⁻¹ *
          (adjStep s lam p)^[l - 1]
            (fun t : ℝ ↦ ((t ^ (q - 1) : ℝ) : ℂ) * (a t * psiCutoff 1 φ t)) x)) atTop (𝓝 0) := by
  obtain ⟨C, _, hbd⟩ := norm_iterate_adjStep_rpow_mul_psi_le (q := q) (τ := τ) hp hδ hφ (l - 1)
  have hα : -(p - 1) + (posPart (q + τ) - 1 - (p - 1 - δ) * ((l - 1 : ℕ) : ℝ)) < 0 := by
    have hlt := posPart_sub_one_sub_mul_indexLpq_lt_neg_one hδp hl
    linarith [show -(p - 1) + (posPart (q + τ) - 1 - (p - 1 - δ) * ((l - 1 : ℕ) : ℝ)) =
      (posPart (q + τ) - 1 - (p - 1 - δ) * (l : ℝ)) - δ by
      rw [show ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 by
        rw [Nat.cast_sub (le_trans (indexLpq_pos p q τ δ) hl)]; simp]; ring]
  exact tendsto_boundary_atTop_aux hs hlam hp hα fun x hx ↦ hbd ha hs hlam (zero_lt_one.trans_le hx)
private theorem hasDerivAt_adjStep_div {s lam p q : ℝ} (hs : s = 1 ∨ s = -1) (hlam : lam ≠ 0)
    (hp : p ≠ 0) (l : ℕ) {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) {x : ℝ} (hx : x ∈ Ioi (0 : ℝ)) :
    HasDerivAt (fun t : ℝ ↦
        ((adjStep s lam p)^[l] (fun u : ℝ ↦ ((u ^ (q - 1) : ℝ) : ℂ) * g u) t) /
          ((s : ℂ) * Complex.I * (lam : ℂ) * (p : ℂ) * ((t ^ (p - 1) : ℝ) : ℂ)))
      (-((adjStep s lam p)^[l + 1] (fun u : ℝ ↦ ((u ^ (q - 1) : ℝ) : ℂ) * g u) x)) x := by
  have hloc : (fun t : ℝ ↦ ((adjStep s lam p)^[l]
        (fun u : ℝ ↦ ((u ^ (q - 1) : ℝ) : ℂ) * g u) t) /
        ((s : ℂ) * Complex.I * (lam : ℂ) * (p : ℂ) * ((t ^ (p - 1) : ℝ) : ℂ))) =ᶠ[𝓝 x]
      fun t : ℝ ↦ (((s : ℂ) * Complex.I / ((lam : ℂ) * (p : ℂ))) ^ l *
        ∑ j ∈ Finset.range (l + 1), (adjCoeff p q l j : ℂ) *
          ((t ^ (q - 1 - p * l + j) : ℝ) : ℂ) * iteratedDeriv j g t) /
        ((s : ℂ) * Complex.I * (lam : ℂ) * (p : ℂ) * ((t ^ (p - 1) : ℝ) : ℂ)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
    rw [iterate_adjStep_rpow_mul hlam hp l (hg.contDiffOn.of_le (by simp)) ht]
  have hden0 : (s : ℂ) * Complex.I * (lam : ℂ) * (p : ℂ) * ((x ^ (p - 1) : ℝ) : ℂ) ≠ 0 := by
    rcases hs with rfl | rfl <;> simp [hlam, hp, (Real.rpow_pos_of_pos hx _).ne', Complex.I_ne_zero]
  refine (((DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun (j : ℕ) _ ↦
      (((hasDerivAt_ofReal_rpow (α := q - 1 - p * l + j) hx.ne').differentiableAt.const_mul _).mul
        ((hg.of_le (by simp)).differentiable_iteratedDeriv' j).differentiableAt)) _).fun_div
    ((hasDerivAt_ofReal_rpow (α := p - 1) hx.ne').differentiableAt.const_mul _)
      hden0).congr_of_eventuallyEq hloc).hasDerivAt.congr_deriv ?_
  rw [show (fun t : ℝ ↦ ((adjStep s lam p)^[l] (fun u : ℝ ↦ ((u ^ (q - 1) : ℝ) : ℂ) * g u) t) /
        ((s : ℂ) * Complex.I * (lam : ℂ) * (p : ℂ) * ((t ^ (p - 1) : ℝ) : ℂ))) =
      fun t : ℝ ↦ ((s : ℂ) * Complex.I * (lam : ℂ))⁻¹ * (((adjStep s lam p)^[l]
        (fun u : ℝ ↦ ((u ^ (q - 1) : ℝ) : ℂ) * g u) t) / ((p : ℂ) * ((t ^ (p - 1) : ℝ) : ℂ)))
      from by ext t; ring, deriv_const_mul_field, Function.iterate_succ_apply', adjStep_def,
    show ((s : ℂ) * Complex.I * (lam : ℂ))⁻¹ = (s : ℂ) / (Complex.I * (lam : ℂ)) from by
      rcases hs with rfl | rfl <;> field_simp [hlam] <;> norm_num]; ring
private theorem one_step_ibp_Ioi {s lam p q : ℝ} (hs : s = 1 ∨ s = -1) (hlam : 0 < lam)
    (hp : 0 < p) (l : ℕ) {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (hint0 : IntegrableOn (fun x : ℝ ↦
        Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
          (adjStep s lam p)^[l] (fun u : ℝ ↦ ((u ^ (q - 1) : ℝ) : ℂ) * g u) x) (Ioi 0))
    (hint1 : IntegrableOn (fun x : ℝ ↦
        Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
          (adjStep s lam p)^[l + 1] (fun u : ℝ ↦ ((u ^ (q - 1) : ℝ) : ℂ) * g u) x) (Ioi 0))
    (hb0 : Tendsto (fun x : ℝ ↦
        Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
          (((s : ℂ) * Complex.I * (lam : ℂ) * (p : ℂ) * ((x ^ (p - 1) : ℝ) : ℂ))⁻¹ *
            (adjStep s lam p)^[l] (fun u : ℝ ↦ ((u ^ (q - 1) : ℝ) : ℂ) * g u) x)) (𝓝[>] 0) (𝓝 0))
    (hbinf : Tendsto (fun x : ℝ ↦
        Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
          (((s : ℂ) * Complex.I * (lam : ℂ) * (p : ℂ) * ((x ^ (p - 1) : ℝ) : ℂ))⁻¹ *
            (adjStep s lam p)^[l] (fun u : ℝ ↦ ((u ^ (q - 1) : ℝ) : ℂ) * g u) x)) atTop (𝓝 0)) :
    ∫ x in Ioi 0,
        Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
          (adjStep s lam p)^[l] (fun u : ℝ ↦ ((u ^ (q - 1) : ℝ) : ℂ) * g u) x =
      ∫ x in Ioi 0,
        Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
          (adjStep s lam p)^[l + 1] (fun u : ℝ ↦ ((u ^ (q - 1) : ℝ) : ℂ) * g u) x := by
  let G : ℝ → ℂ := fun u ↦ ((u ^ (q - 1) : ℝ) : ℂ) * g u
  let u : ℝ → ℂ := fun x ↦ Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ)))
  let u' : ℝ → ℂ := fun x ↦
    ((s : ℂ) * Complex.I * (lam : ℂ) * (p : ℂ) * ((x ^ (p - 1) : ℝ) : ℂ)) * u x
  let v : ℝ → ℂ := fun x ↦ ((adjStep s lam p)^[l] G x) /
    ((s : ℂ) * Complex.I * (lam : ℂ) * (p : ℂ) * ((x ^ (p - 1) : ℝ) : ℂ))
  have hu'v_eq : ∀ x ∈ Ioi (0 : ℝ), u' x * v x = u x * (adjStep s lam p)^[l] G x := fun x hx ↦ by
    have hden0 : (s : ℂ) * Complex.I * (lam : ℂ) * (p : ℂ) * ((x ^ (p - 1) : ℝ) : ℂ) ≠ 0 := by
      rcases hs with rfl | rfl <;> simp [hlam.ne', hp.ne', (Real.rpow_pos_of_pos hx _).ne',
        Complex.I_ne_zero]
    rw [show u' x * v x = (adjStep s lam p)^[l] G x *
        (((s : ℂ) * Complex.I * (lam : ℂ) * (p : ℂ) * ((x ^ (p - 1) : ℝ) : ℂ))⁻¹ *
          ((s : ℂ) * Complex.I * (lam : ℂ) * (p : ℂ) * ((x ^ (p - 1) : ℝ) : ℂ))) * u x
        from by simp only [u', v, div_eq_mul_inv]; ring, inv_mul_cancel₀ hden0, mul_one, mul_comm]
  have hibp := MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul (fun x hx ↦
      (((hasDerivAt_ofReal_rpow (α := p) hx.ne').const_mul (lam : ℂ)).const_mul
        ((s : ℂ) * Complex.I)).cexp.congr_deriv (by simp only [u', u, Complex.ofReal_mul]; ring))
    (fun x hx ↦ hasDerivAt_adjStep_div hs hlam.ne' hp.ne' l hg hx)
    (hint1.neg.congr_fun (fun x _ ↦ by simp) measurableSet_Ioi)
    (hint0.congr_fun (fun x hx ↦ (hu'v_eq x hx).symm) measurableSet_Ioi)
    (hb0.congr fun x ↦ by dsimp only [Pi.mul_apply, u, v, G]; rw [div_eq_mul_inv]; ring)
    (hbinf.congr fun x ↦ by dsimp only [Pi.mul_apply, u, v, G]; rw [div_eq_mul_inv]; ring)
  simp only [sub_zero, zero_sub, mul_neg, MeasureTheory.integral_neg] at hibp
  rw [setIntegral_congr_fun measurableSet_Ioi hu'v_eq] at hibp; exact (neg_inj.1 hibp).symm

/-- Part (iv) of Lemma 3.2: repeated integration by parts on `(0, ∞)` with Schwartz cutoff
`χ_ε^{(k)}`, valid for `h = 0` (`p < q` and `l ≤ [q / p)`) and `h = 1` (`l : ℕ` arbitrary). -/
theorem integral_exp_rpow_mul_cutoff_eq_iterate_adjStep {s lam p q τ δ r : ℝ}
    (hs : s = 1 ∨ s = -1) (hlam : 0 < lam) (hp : 0 < p) (hq : 0 < q) (hδ : -1 ≤ δ)
    {a φ : ℝ → ℂ} (ha : InClassA τ δ a) (hφ : HasUnitCutoff r φ) (h : Fin 2) (χ : 𝓢(ℝ, ℂ))
    (k l : ℕ) (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hl : (p < q ∧ h = 0 ∧ (l : ℤ) ≤ strictFloor (q / p)) ∨ h = 1) :
    ∫ x in Ioi 0,
        Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
          (((x ^ (q - 1) : ℝ) : ℂ) * (a x * psiCutoff h φ x *
            iteratedDeriv k (fun y ↦ χ (ε * y)) x)) =
      ∫ x in Ioi 0,
        Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
          (adjStep s lam p)^[l]
            (fun t : ℝ ↦ ((t ^ (q - 1) : ℝ) : ℂ) * (a t * psiCutoff h φ t *
              iteratedDeriv k (fun y ↦ χ (ε * y)) t)) x := by
  induction l with
  | zero => simp
  | succ m ih =>
    have hm_cond : (p < q ∧ h = 0 ∧ (m : ℤ) ≤ strictFloor (q / p)) ∨ h = 1 := by
      rcases hl with ⟨hpq, hh, hle⟩ | hh
      exacts [Or.inl ⟨hpq, hh, le_trans (by omega) hle⟩, Or.inr hh]
    rw [ih hm_cond]
    exact one_step_ibp_Ioi hs hlam hp m
      ((ha.1.mul (hφ.contDiff_psiCutoff h)).mul (contDiff_iteratedDeriv_dilated χ k ε))
      (integrableOn_exp_iterate_adjStep_cutoff hs hlam hp hq hδ ha hφ h χ k m ε hε hm_cond)
      (integrableOn_exp_iterate_adjStep_cutoff hs hlam hp hq hδ ha hφ h χ k (m + 1) ε hε hl)
      (by simpa using tendsto_boundary_nhdsGT_zero hlam hp hq ha hφ h χ k (Nat.succ_pos m) ε hl)
      (by simpa using tendsto_boundary_atTop hs hlam hp hδ ha hφ h χ k (Nat.succ_pos m) ε hε)

/-- Cutoff-free integration by parts for `h = 1` between orders `l ≤ l'` with `l ≥ l_{p,q}`. -/
theorem integral_exp_iterate_adjStep_psi_eq_of_le {s lam p q τ δ r : ℝ} (hs : s = 1 ∨ s = -1)
    (hlam : 0 < lam) (hp : 0 < p) (hδ : -1 ≤ δ) (hδp : δ < p - 1) {a φ : ℝ → ℂ}
    (ha : InClassA τ δ a) (hφ : HasUnitCutoff r φ) {l l' : ℕ} (hl : indexLpq p q τ δ ≤ l)
    (hll' : l ≤ l') :
    ∫ x in Ioi 0,
        Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
          (adjStep s lam p)^[l]
            (fun t : ℝ ↦ ((t ^ (q - 1) : ℝ) : ℂ) * (a t * psiCutoff 1 φ t)) x =
      ∫ x in Ioi 0,
        Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
          (adjStep s lam p)^[l']
            (fun t : ℝ ↦ ((t ^ (q - 1) : ℝ) : ℂ) * (a t * psiCutoff 1 φ t)) x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hll'
  induction d with
  | zero => simp
  | succ d ih =>
    rw [ih (Nat.le_add_right l d), ← Nat.add_assoc]
    exact one_step_ibp_Ioi hs hlam hp (l + d) (ha.1.mul (hφ.contDiff_psiCutoff 1))
      (integrableOn_exp_iterate_adjStep_psi hs hlam hp hδ hδp ha hφ
        (hl.trans (Nat.le_add_right l d)))
      (integrableOn_exp_iterate_adjStep_psi hs hlam hp hδ hδp ha hφ
        ((hl.trans (Nat.le_add_right l d)).trans (Nat.le_succ _)))
      (tendsto_boundary_psi_nhdsGT_zero hlam hp ha.1 hφ (l + d))
      (by
        have htop := @tendsto_boundary_psi_atTop s lam p q τ δ r hs hlam hp hδ hδp a φ ha hφ
          (l + d + 1) ((hl.trans (Nat.le_add_right l d)).trans (Nat.le_succ _))
        simpa using htop)

end

end Papers.arxiv_2005_12754
