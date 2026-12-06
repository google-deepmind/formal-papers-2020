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

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic

/-!
# Amplitude Symbol Classes $\mathcal{A}^{\tau}_{\delta}(\mathbb{R})$

This module formalizes the foundational notation, 1D Japanese bracket estimates, amplitude symbol
spaces $\mathcal{A}^{\tau}_{\delta}(\mathbb{R})$, seminorms, Schwartz-space characterization,
derivative shift, and integral Taylor remainder preservation from Nagano and Miyazaki
(`arXiv:2005.12754`, §1 and §3), proved in Lean with standard Lean axioms.

## Main declarations

- Preliminary floor and weight primitives: `strictFloor`, `posPart`, `signPow`, `jpBracket1D`,
  and `abs_rpow_le_two_pow_mul_jpBracket1D_rpow`.
- Amplitude symbol class and seminorms: `InClassA`, `symbolSeminorm`, closure properties,
  integral remainder preservation `inClassA_integral_comp_mul`, Schwartz characterization
  `schwartz_iff_forall_inClassA_zero`, and derivative shift `symbolSeminorm_iteratedDeriv_le`.

## Source correspondence

- §1 notation: `strictFloor`, `posPart`, `signPow`, `jpBracket1D`.
- Definition 3.1: `InClassA`, `symbolSeminorm`, `InClassA.norm_iteratedDeriv_le_symbolSeminorm`.
- Remark 1: `InClassA.of_schwartz`, `InClassA.toSchwartz`, `schwartz_iff_forall_inClassA_zero`,
  `InClassA.iteratedDeriv`, `symbolSeminorm_iteratedDeriv_le`.
-/

public section

namespace Papers.arxiv_2005_12754

open Filter MeasureTheory Real Set Topology
open scoped ContDiff SchwartzMap

noncomputable section

/-! ### Preliminary floor, positive part, sign power, and 1D Japanese bracket -/

/-- Strict floor `[x) := ⌈x⌉ - 1`, the greatest integer strictly less than `x : ℝ`. -/
@[expose] def strictFloor (x : ℝ) : ℤ := ⌈x⌉ - 1
theorem strictFloor_def (x : ℝ) : strictFloor x = ⌈x⌉ - 1 := rfl
theorem strictFloor_spec (x : ℝ) : x - 1 ≤ (strictFloor x : ℝ) ∧ (strictFloor x : ℝ) < x := by
  rw [strictFloor_def, Int.cast_sub, Int.cast_one]
  exact ⟨by linarith [Int.le_ceil x], by linarith [Int.ceil_lt_add_one x]⟩
theorem strictFloor_nonneg_of_pos {x : ℝ} (hx : 0 < x) : 0 ≤ strictFloor x := by
  have hlt : ((-1 : ℤ) : ℝ) < (strictFloor x : ℝ) := by
    push_cast; linarith [(strictFloor_spec x).1]
  have hlt' : (-1 : ℤ) < strictFloor x := Int.cast_lt.1 hlt
  omega
theorem one_le_strictFloor_of_one_lt {x : ℝ} (hx : 1 < x) : 1 ≤ strictFloor x := by
  have hlt : ((0 : ℤ) : ℝ) < (strictFloor x : ℝ) := by
    push_cast; linarith [(strictFloor_spec x).1]
  have hlt' : (0 : ℤ) < strictFloor x := Int.cast_lt.1 hlt
  omega

/-- Positive part `τ⁺ := max τ 0` for `τ : ℝ`. -/
@[expose] def posPart (τ : ℝ) : ℝ := max τ 0
theorem posPart_def (τ : ℝ) : posPart τ = max τ 0 := rfl
@[simp] theorem posPart_nonneg (τ : ℝ) : 0 ≤ posPart τ := le_max_right τ 0
theorem le_posPart (τ : ℝ) : τ ≤ posPart τ := le_max_left τ 0
theorem posPart_eq_self {τ : ℝ} (hτ : 0 ≤ τ) : posPart τ = τ := max_eq_left hτ
theorem posPart_eq_zero {τ : ℝ} (hτ : τ ≤ 0) : posPart τ = 0 := max_eq_right hτ

/-- Sign factor `(-1)^m` for `m : ℕ`. -/
@[expose] def signPow (m : ℕ) : ℤ := (-1) ^ m
theorem signPow_def (m : ℕ) : signPow m = (-1) ^ m := rfl
@[simp] theorem signPow_zero : signPow 0 = 1 := by simp [signPow]
theorem signPow_succ (m : ℕ) : signPow (m + 1) = -signPow m := by simp [signPow, pow_succ]
@[simp] theorem signPow_sq (m : ℕ) : signPow m ^ 2 = 1 := by
  rw [signPow_def, ← pow_mul, mul_comm, pow_mul]; simp

/-- One-dimensional Japanese bracket `⟨x⟩ := (1 + x ^ 2) ^ (1 / 2 : ℝ)`. -/
@[expose] def jpBracket1D (x : ℝ) : ℝ := (1 + x ^ 2) ^ (1 / 2 : ℝ)
theorem jpBracket1D_def (x : ℝ) : jpBracket1D x = (1 + x ^ 2) ^ (1 / 2 : ℝ) := rfl
theorem jpBracket1D_eq_sqrt (x : ℝ) : jpBracket1D x = √(1 + x ^ 2) := by
  rw [jpBracket1D_def, Real.sqrt_eq_rpow]
theorem jpBracket1D_rpow (x s : ℝ) : jpBracket1D x ^ s = (1 + x ^ 2) ^ (s / 2) := by
  rw [jpBracket1D_def, ← Real.rpow_mul (by positivity), one_div, inv_mul_eq_div]
@[simp] theorem jpBracket1D_zero : jpBracket1D 0 = 1 := by simp [jpBracket1D_def]
@[simp] theorem jpBracket1D_neg (x : ℝ) : jpBracket1D (-x) = jpBracket1D x := by
  simp [jpBracket1D_def]
theorem jpBracket1D_pos (x : ℝ) : 0 < jpBracket1D x := Real.rpow_pos_of_pos (by positivity) _
theorem jpBracket1D_ne_zero (x : ℝ) : jpBracket1D x ≠ 0 := (jpBracket1D_pos x).ne'
theorem one_le_jpBracket1D (x : ℝ) : 1 ≤ jpBracket1D x := by
  rw [jpBracket1D_eq_sqrt]; exact Real.one_le_sqrt.2 (by linarith [sq_nonneg x])
theorem abs_le_jpBracket1D (x : ℝ) : |x| ≤ jpBracket1D x := by
  rw [jpBracket1D_eq_sqrt]; exact Real.le_sqrt_of_sq_le (by linarith [sq_abs x])
theorem jpBracket1D_contDiff : ContDiff ℝ ∞ jpBracket1D :=
  (contDiff_const.add (contDiff_id.pow 2)).rpow contDiff_const fun _ ↦ by positivity
theorem jpBracket1D_rpow_pos (x s : ℝ) : 0 < jpBracket1D x ^ s :=
  Real.rpow_pos_of_pos (jpBracket1D_pos x) s
theorem jpBracket1D_rpow_le_rpow_of_le {x s t : ℝ} (hst : s ≤ t) :
    jpBracket1D x ^ s ≤ jpBracket1D x ^ t :=
  Real.rpow_le_rpow_of_exponent_le (one_le_jpBracket1D x) hst
theorem jpBracket1D_rpow_add (x s t : ℝ) :
    jpBracket1D x ^ (s + t) = jpBracket1D x ^ s * jpBracket1D x ^ t :=
  Real.rpow_add (jpBracket1D_pos x) s t

theorem abs_rpow_le_two_pow_mul_jpBracket1D_rpow (τ : ℝ) {x : ℝ} (hx : 1 ≤ |x|) :
    |x| ^ τ ≤ 2 ^ (|τ| / 2) * jpBracket1D x ^ τ := by
  rcases le_or_gt 0 τ with hτ | hτ
  · rw [abs_of_nonneg hτ]
    exact (Real.rpow_le_rpow (abs_nonneg x) (abs_le_jpBracket1D x) hτ).trans
      (le_mul_of_one_le_left (jpBracket1D_rpow_pos x τ).le
        (Real.one_le_rpow one_le_two (by positivity)))
  · rw [abs_of_neg hτ]
    have hle : jpBracket1D x ≤ (2 : ℝ) ^ (1 / 2 : ℝ) * |x| := by
      rw [jpBracket1D_def, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      have hsq : 1 + x ^ 2 ≤ 2 * x ^ 2 := by nlinarith [sq_abs x]
      exact (Real.sqrt_le_sqrt hsq).trans_eq
        (by rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq_eq_abs])
    have hr := Real.rpow_le_rpow_of_nonpos (jpBracket1D_pos x) hle hτ.le
    rw [Real.mul_rpow (by positivity) (abs_nonneg x), ← Real.rpow_mul zero_le_two, one_div,
      mul_comm (2 : ℝ)⁻¹, ← div_eq_mul_inv] at hr
    exact (mul_le_mul_of_nonneg_left hr (by positivity)).trans' <| le_of_eq <| by
      rw [← mul_assoc, ← Real.rpow_add two_pos, show -τ / 2 + τ / 2 = 0 by ring,
        Real.rpow_zero, one_mul]
theorem rpow_le_two_pow_mul_jpBracket1D_rpow (τ : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    x ^ τ ≤ 2 ^ (|τ| / 2) * jpBracket1D x ^ τ := by
  simpa [abs_of_pos (zero_lt_one.trans_le hx)] using
    abs_rpow_le_two_pow_mul_jpBracket1D_rpow τ (hx.trans (le_abs_self x))
theorem mul_jpBracket1D_le_jpBracket1D_mul {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x : ℝ) :
    ε * jpBracket1D x ≤ jpBracket1D (ε * x) := by
  rw [jpBracket1D_eq_sqrt, jpBracket1D_eq_sqrt]
  conv_lhs => rw [← Real.sqrt_sq hε0, ← Real.sqrt_mul (sq_nonneg ε)]
  have hε2 : ε ^ 2 ≤ 1 := by nlinarith
  exact Real.sqrt_le_sqrt (by nlinarith)
theorem jpBracket1D_mul_rpow_neg_le {ε s : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hs : 0 ≤ s) (x : ℝ) :
    jpBracket1D (ε * x) ^ (-s) ≤ ε ^ (-s) * jpBracket1D x ^ (-s) := by
  have h := Real.rpow_le_rpow_of_nonpos (mul_pos hε0 (jpBracket1D_pos x))
    (mul_jpBracket1D_le_jpBracket1D_mul hε0.le hε1 x) (neg_nonpos.2 hs)
  rwa [Real.mul_rpow hε0.le (jpBracket1D_pos x).le] at h
theorem jpBracket1D_mul_le_of_abs_le_one {θ : ℝ} (hθ : |θ| ≤ 1) (x : ℝ) :
    jpBracket1D (θ * x) ≤ jpBracket1D x := by
  rw [jpBracket1D_eq_sqrt, jpBracket1D_eq_sqrt]
  exact Real.sqrt_le_sqrt (by nlinarith [show θ ^ 2 ≤ 1 by nlinarith [abs_le.1 hθ], sq_nonneg x])
theorem jpBracket1D_mul_rpow_le_of_pos {θ : ℝ} (hθ0 : 0 < |θ|) (hθ1 : |θ| ≤ 1) (s x : ℝ) :
    jpBracket1D (θ * x) ^ s ≤ (if 0 ≤ s then 1 else |θ| ^ s) * jpBracket1D x ^ s := by
  split_ifs with hs
  · rw [one_mul]
    exact Real.rpow_le_rpow (jpBracket1D_pos _).le (jpBracket1D_mul_le_of_abs_le_one hθ1 x) hs
  · push Not at hs
    have hmul : |θ| * jpBracket1D x ≤ jpBracket1D (θ * x) := by
      have h1 := mul_jpBracket1D_le_jpBracket1D_mul (abs_nonneg θ) hθ1 x
      have heq : jpBracket1D (|θ| * x) = jpBracket1D (θ * x) := by
        simp only [jpBracket1D_def, mul_pow, sq_abs]
      rwa [heq] at h1
    have hr := Real.rpow_le_rpow_of_nonpos (mul_pos hθ0 (jpBracket1D_pos x)) hmul hs.le
    rwa [Real.mul_rpow hθ0.le (jpBracket1D_pos x).le] at hr
theorem mul_jpBracket1D_mul_rpow_le {τ δ t x : ℝ} (hδ : -1 ≤ δ) (ht : t ∈ Icc (0 : ℝ) 1) (k : ℕ) :
    t ^ k * jpBracket1D (t * x) ^ (τ + δ * k) ≤ jpBracket1D x ^ (posPart τ + δ * k) := by
  have htabs : |t| ≤ 1 := (abs_of_nonneg ht.1).symm ▸ ht.2
  have hτ : jpBracket1D (t * x) ^ τ ≤ jpBracket1D x ^ posPart τ := by
    rcases le_or_gt 0 τ with hτ0 | hτ0
    · rw [posPart_eq_self hτ0]
      exact Real.rpow_le_rpow (jpBracket1D_pos _).le (jpBracket1D_mul_le_of_abs_le_one htabs x) hτ0
    · rw [posPart_eq_zero hτ0.le, Real.rpow_zero]
      exact (jpBracket1D_rpow_le_rpow_of_le hτ0.le).trans_eq (Real.rpow_zero _)
  have hk : t ^ k * jpBracket1D (t * x) ^ (δ * k) ≤ jpBracket1D x ^ (δ * k) := by
    rcases eq_or_ne k 0 with rfl | hk0; · simp
    rcases le_or_gt 0 δ with hδ0 | hδ0
    · exact (mul_le_mul (pow_le_one₀ ht.1 ht.2) (Real.rpow_le_rpow (jpBracket1D_pos _).le
        (jpBracket1D_mul_le_of_abs_le_one htabs x) (by positivity))
        (jpBracket1D_rpow_pos _ _).le zero_le_one).trans_eq (one_mul _)
    · rcases eq_or_lt_of_le ht.1 with rfl | htpos
      · rw [zero_pow hk0, zero_mul]; exact (jpBracket1D_rpow_pos x _).le
      · have hr := Real.rpow_le_rpow_of_nonpos (mul_pos htpos (jpBracket1D_pos x))
          (mul_jpBracket1D_le_jpBracket1D_mul ht.1 ht.2 x)
          (mul_nonpos_of_nonpos_of_nonneg hδ0.le (Nat.cast_nonneg k))
        rw [Real.mul_rpow ht.1 (jpBracket1D_pos x).le] at hr
        have hpow : t ^ k * t ^ (δ * k) ≤ 1 := by
          rw [← Real.rpow_natCast t k, ← Real.rpow_add htpos]
          exact Real.rpow_le_one ht.1 ht.2 (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
        exact ((mul_le_mul_of_nonneg_left hr (pow_nonneg ht.1 k)).trans_eq
          (mul_assoc _ _ _).symm).trans ((mul_le_mul_of_nonneg_right hpow
          (jpBracket1D_rpow_pos x _).le).trans_eq (one_mul _))
  refine ((le_of_eq (by rw [jpBracket1D_rpow_add]; ring)).trans
    (mul_le_mul hτ hk (mul_nonneg (pow_nonneg ht.1 k) (jpBracket1D_rpow_pos _ _).le)
      (jpBracket1D_rpow_pos x _).le)).trans_eq (jpBracket1D_rpow_add x _ _).symm
theorem integrable_jpBracket1D_rpow {α : ℝ} (hα : α < -1) :
    Integrable (fun x : ℝ ↦ jpBracket1D x ^ α) := by
  rw [show (fun x : ℝ ↦ jpBracket1D x ^ α) = fun x : ℝ ↦ (1 + ‖x‖ ^ 2) ^ (-(-α) / 2) from by
    ext x; rw [jpBracket1D_rpow, Real.norm_eq_abs, sq_abs, neg_neg]]
  exact integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume)
    (by simp only [Module.finrank_self, Nat.cast_one]; linarith)

/-! ### Symbol class `InClassA` and seminorms -/

/-- Amplitude symbol class `A^τ_δ(ℝ)`: smooth complex-valued functions on `ℝ` whose `k`-th
derivative is bounded by `C_k ⟨x⟩^{τ + δ k}` for every `k : ℕ`. -/
@[expose] def InClassA (τ δ : ℝ) (a : ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ a ∧
    ∀ k : ℕ, ∃ C > 0, ∀ x : ℝ, ‖iteratedDeriv k a x‖ ≤ C * jpBracket1D x ^ (τ + δ * k)
theorem inClassA_def (τ δ : ℝ) (a : ℝ → ℂ) :
    InClassA τ δ a ↔ ContDiff ℝ ∞ a ∧
      ∀ k : ℕ, ∃ C > 0, ∀ x : ℝ, ‖iteratedDeriv k a x‖ ≤ C * jpBracket1D x ^ (τ + δ * k) := Iff.rfl
theorem InClassA.contDiff {τ δ : ℝ} {a : ℝ → ℂ} (ha : InClassA τ δ a) : ContDiff ℝ ∞ a := ha.1
theorem InClassA.continuous {τ δ : ℝ} {a : ℝ → ℂ} (ha : InClassA τ δ a) : Continuous a :=
  ha.1.continuous
theorem InClassA.differentiable {τ δ : ℝ} {a : ℝ → ℂ} (ha : InClassA τ δ a) : Differentiable ℝ a :=
  ha.1.differentiable (by simp)

/-- Seminorm `|a|^{(τ)}_l := max_{k ≤ l} sup_{x ∈ ℝ} ⟨x⟩^{-τ - δ k} |a^{(k)}(x)|`. -/
@[expose] def symbolSeminorm (τ δ : ℝ) (l : ℕ) (a : ℝ → ℂ) : ℝ :=
  (Finset.range (l + 1)).sup' (by simp) fun (k : ℕ) ↦
    sSup (Set.range fun x : ℝ ↦ jpBracket1D x ^ (-τ - δ * (k : ℝ)) * ‖iteratedDeriv k a x‖)
theorem symbolSeminorm_def (τ δ : ℝ) (l : ℕ) (a : ℝ → ℂ) :
    symbolSeminorm τ δ l a = (Finset.range (l + 1)).sup' (by simp) fun (k : ℕ) ↦
      sSup (Set.range fun x : ℝ ↦ jpBracket1D x ^ (-τ - δ * (k : ℝ)) * ‖iteratedDeriv k a x‖) := rfl
theorem symbolSeminorm_nonneg (τ δ : ℝ) (l : ℕ) (a : ℝ → ℂ) : 0 ≤ symbolSeminorm τ δ l a := by
  rw [symbolSeminorm_def]
  refine le_trans (Real.sSup_nonneg ?_) (Finset.le_sup' (fun (k : ℕ) ↦ sSup (Set.range fun x : ℝ ↦
    jpBracket1D x ^ (-τ - δ * (k : ℝ)) * ‖iteratedDeriv k a x‖))
    (Finset.mem_range.2 (Nat.zero_lt_succ l)))
  rintro _ ⟨x, rfl⟩; exact mul_nonneg (jpBracket1D_rpow_pos x _).le (norm_nonneg _)
theorem InClassA.bddAbove_weightedDeriv {τ δ : ℝ} {a : ℝ → ℂ} (ha : InClassA τ δ a) (k : ℕ) :
    BddAbove (Set.range fun x : ℝ ↦
      jpBracket1D x ^ (-τ - δ * (k : ℝ)) * ‖iteratedDeriv k a x‖) := by
  obtain ⟨C, _, hC⟩ := ha.2 k; refine ⟨C, ?_⟩; rintro _ ⟨x, rfl⟩
  refine (mul_le_mul_of_nonneg_left (hC x) (jpBracket1D_rpow_pos x _).le).trans_eq ?_
  rw [mul_left_comm, ← jpBracket1D_rpow_add,
    show -τ - δ * (k : ℝ) + (τ + δ * (k : ℝ)) = 0 by ring, Real.rpow_zero, mul_one]
theorem InClassA.norm_iteratedDeriv_le_symbolSeminorm {τ δ : ℝ} {a : ℝ → ℂ}
    (ha : InClassA τ δ a) {k l : ℕ} (hkl : k ≤ l) (x : ℝ) :
    ‖iteratedDeriv k a x‖ ≤ symbolSeminorm τ δ l a * jpBracket1D x ^ (τ + δ * (k : ℝ)) := by
  have hle := (le_csSup (ha.bddAbove_weightedDeriv k) (mem_range_self x)).trans
    (Finset.le_sup' (fun (j : ℕ) ↦ sSup (Set.range fun y : ℝ ↦
      jpBracket1D y ^ (-τ - δ * (j : ℝ)) * ‖iteratedDeriv j a y‖))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hkl)))
  refine (mul_le_mul_of_nonneg_right hle (jpBracket1D_rpow_pos x _).le).trans' (le_of_eq ?_)
  rw [mul_comm _ (jpBracket1D x ^ _), ← mul_assoc, ← jpBracket1D_rpow_add,
    show τ + δ * (k : ℝ) + (-τ - δ * (k : ℝ)) = 0 by ring, Real.rpow_zero, one_mul]
theorem symbolSeminorm_mono {τ δ : ℝ} {l₁ l₂ : ℕ} (h : l₁ ≤ l₂) (a : ℝ → ℂ) :
    symbolSeminorm τ δ l₁ a ≤ symbolSeminorm τ δ l₂ a := by
  rw [symbolSeminorm_def, symbolSeminorm_def]
  exact Finset.sup'_le _ _ fun (k : ℕ) hk ↦ Finset.le_sup' (fun (j : ℕ) ↦
    sSup (Set.range fun x : ℝ ↦ jpBracket1D x ^ (-τ - δ * (j : ℝ)) * ‖iteratedDeriv j a x‖))
    (Finset.range_mono (Nat.add_le_add_right h 1) hk)
theorem symbolSeminorm_le_iff {τ δ : ℝ} {l : ℕ} {a : ℝ → ℂ} {M : ℝ} (ha : InClassA τ δ a) :
    symbolSeminorm τ δ l a ≤ M ↔
      ∀ k ≤ l, ∀ x : ℝ, ‖iteratedDeriv k a x‖ ≤ M * jpBracket1D x ^ (τ + δ * (k : ℝ)) := by
  refine ⟨fun h k hkl x ↦ (ha.norm_iteratedDeriv_le_symbolSeminorm hkl x).trans
    (mul_le_mul_of_nonneg_right h (jpBracket1D_rpow_pos x _).le), fun h ↦ ?_⟩
  rw [symbolSeminorm_def]
  refine Finset.sup'_le _ _ fun (k : ℕ) hk ↦ csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  refine (mul_le_mul_of_nonneg_left (h k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) x)
    (jpBracket1D_rpow_pos x _).le).trans_eq ?_
  rw [mul_left_comm, ← jpBracket1D_rpow_add,
    show -τ - δ * (k : ℝ) + (τ + δ * (k : ℝ)) = 0 by ring, Real.rpow_zero, mul_one]
theorem InClassA.add {τ δ : ℝ} {a b : ℝ → ℂ} (ha : InClassA τ δ a) (hb : InClassA τ δ b) :
    InClassA τ δ (a + b) := by
  refine ⟨ha.1.add hb.1, fun k ↦ ?_⟩
  obtain ⟨C₁, hC₁, h₁⟩ := ha.2 k; obtain ⟨C₂, hC₂, h₂⟩ := hb.2 k
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun x ↦ ?_⟩
  rw [iteratedDeriv_add (ha.1.contDiffAt.of_le (by simp)) (hb.1.contDiffAt.of_le (by simp))]
  exact (norm_add_le _ _).trans (by linarith [h₁ x, h₂ x])
theorem InClassA.neg {τ δ : ℝ} {a : ℝ → ℂ} (ha : InClassA τ δ a) : InClassA τ δ (-a) :=
  ⟨ha.1.neg, fun k ↦ let ⟨C, hC, h⟩ := ha.2 k; ⟨C, hC, fun x ↦ by simpa using h x⟩⟩
theorem InClassA.sub {τ δ : ℝ} {a b : ℝ → ℂ} (ha : InClassA τ δ a) (hb : InClassA τ δ b) :
    InClassA τ δ (a - b) := by rw [sub_eq_add_neg]; exact ha.add hb.neg
theorem InClassA.const_mul {τ δ : ℝ} (c : ℂ) {a : ℝ → ℂ} (ha : InClassA τ δ a) :
    InClassA τ δ (fun x ↦ c * a x) := by
  refine ⟨ha.1.const_smul c, fun k ↦ ?_⟩; obtain ⟨C, hC, h⟩ := ha.2 k
  refine ⟨max ‖c‖ 1 * C, mul_pos (by positivity) hC, fun x ↦ ?_⟩
  rw [iteratedDeriv_const_mul_field, norm_mul, mul_assoc]
  exact mul_le_mul (le_max_left _ _) (h x) (norm_nonneg _) (by positivity)
theorem InClassA.mono {τ τ' δ δ' : ℝ} {a : ℝ → ℂ} (hτ : τ ≤ τ') (hδ : δ ≤ δ')
    (ha : InClassA τ δ a) : InClassA τ' δ' a :=
  ⟨ha.1, fun k ↦ let ⟨C, hC, h⟩ := ha.2 k; ⟨C, hC, fun x ↦ (h x).trans
    (mul_le_mul_of_nonneg_left
      (jpBracket1D_rpow_le_rpow_of_le (by nlinarith [k.cast_nonneg (α := ℝ)])) hC.le)⟩⟩
theorem norm_iteratedDeriv_mul_le {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {j : ℕ} {x A₁ A₂ α₁ α₂ δ₁ δ₂ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hδ₁₂ : δ₁ ≤ δ₂)
    (h1 : ∀ i ≤ j, ‖iteratedDeriv i f x‖ ≤ A₁ * jpBracket1D x ^ (α₁ + δ₁ * i))
    (h2 : ∀ i ≤ j, ‖iteratedDeriv i g x‖ ≤ A₂ * jpBracket1D x ^ (α₂ + δ₂ * i)) :
    ‖iteratedDeriv j (fun t ↦ f t * g t) x‖ ≤
      (2 : ℝ) ^ j * (A₁ * A₂) * jpBracket1D x ^ (α₁ + α₂ + δ₂ * j) := by
  rw [iteratedDeriv_fun_mul (hf.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp))]
  have hterm : ∑ i ∈ Finset.range (j + 1),
      ‖(j.choose i : ℂ) * iteratedDeriv i f x * iteratedDeriv (j - i) g x‖ ≤
      ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * (A₁ * A₂) * jpBracket1D x ^ (α₁ + α₂ + δ₂ * j) :=
    Finset.sum_le_sum fun i hi ↦ by
      have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      have hp : (j.choose i : ℝ) * ‖iteratedDeriv i f x‖ * ‖iteratedDeriv (j - i) g x‖ ≤
          (j.choose i : ℝ) * (A₁ * jpBracket1D x ^ (α₁ + δ₁ * ↑i)) *
            (A₂ * jpBracket1D x ^ (α₂ + δ₂ * ↑(j - i))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (h1 i hij) (Nat.cast_nonneg (j.choose i)))
          (h2 (j - i) (Nat.sub_le j i)) (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg (j.choose i)) (mul_nonneg hA₁ (jpBracket1D_rpow_pos x _).le))
      have heq : (j.choose i : ℝ) * (A₁ * jpBracket1D x ^ (α₁ + δ₁ * ↑i)) *
          (A₂ * jpBracket1D x ^ (α₂ + δ₂ * ↑(j - i))) =
          ((j.choose i : ℝ) * (A₁ * A₂)) *
            (jpBracket1D x ^ (α₁ + δ₁ * ↑i) * jpBracket1D x ^ (α₂ + δ₂ * ↑(j - i))) := by ring
      have hpow : jpBracket1D x ^ (α₁ + δ₁ * ↑i) * jpBracket1D x ^ (α₂ + δ₂ * ↑(j - i)) ≤
          jpBracket1D x ^ (α₁ + α₂ + δ₂ * ↑j) := by
        rw [← jpBracket1D_rpow_add]
        exact jpBracket1D_rpow_le_rpow_of_le
          (by rw [Nat.cast_sub hij]; nlinarith [i.cast_nonneg (α := ℝ)])
      exact (hp.trans_eq heq).trans
        ((mul_le_mul_of_nonneg_left hpow
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hA₁ hA₂))).trans_eq (by ring))
  refine (norm_sum_le _ _).trans (hterm.trans_eq ?_)
  rw [← Finset.sum_mul, ← Finset.sum_mul]; congr 2; exact_mod_cast Nat.sum_range_choose j
theorem InClassA.mul {τ₁ τ₂ δ : ℝ} {a b : ℝ → ℂ} (ha : InClassA τ₁ δ a) (hb : InClassA τ₂ δ b) :
    InClassA (τ₁ + τ₂) δ (a * b) := by
  refine ⟨ha.1.mul hb.1, fun k ↦ ?_⟩
  refine ⟨(2 : ℝ) ^ k * (symbolSeminorm τ₁ δ k a * symbolSeminorm τ₂ δ k b) + 1,
    add_pos_of_nonneg_of_pos (mul_nonneg (by positivity)
      (mul_nonneg (symbolSeminorm_nonneg _ _ _ _) (symbolSeminorm_nonneg _ _ _ _))) zero_lt_one,
    fun x ↦ (norm_iteratedDeriv_mul_le ha.1 hb.1
    (symbolSeminorm_nonneg _ _ _ _) (symbolSeminorm_nonneg _ _ _ _) (le_refl δ)
    (fun i hi ↦ ha.norm_iteratedDeriv_le_symbolSeminorm hi x)
    (fun i hi ↦ hb.norm_iteratedDeriv_le_symbolSeminorm hi x)).trans
    (mul_le_mul_of_nonneg_right (by linarith) (jpBracket1D_rpow_pos x _).le)⟩
theorem symbolSeminorm_add_le {τ δ : ℝ} (l : ℕ) {a b : ℝ → ℂ} (ha : InClassA τ δ a)
    (hb : InClassA τ δ b) :
    symbolSeminorm τ δ l (a + b) ≤ symbolSeminorm τ δ l a + symbolSeminorm τ δ l b := by
  rw [symbolSeminorm_le_iff (ha.add hb)]; intro k hkl x
  rw [iteratedDeriv_add (ha.1.contDiffAt.of_le (by simp)) (hb.1.contDiffAt.of_le (by simp))]
  exact (norm_add_le _ _).trans (by linarith [ha.norm_iteratedDeriv_le_symbolSeminorm hkl x,
    hb.norm_iteratedDeriv_le_symbolSeminorm hkl x])
theorem symbolSeminorm_neg (τ δ : ℝ) (l : ℕ) (a : ℝ → ℂ) :
    symbolSeminorm τ δ l (-a) = symbolSeminorm τ δ l a := by simp [symbolSeminorm_def]
theorem symbolSeminorm_const_mul {τ δ : ℝ} (l : ℕ) (c : ℂ) {a : ℝ → ℂ} (ha : InClassA τ δ a) :
    symbolSeminorm τ δ l (fun x ↦ c * a x) = ‖c‖ * symbolSeminorm τ δ l a := by
  refine le_antisymm ?_ ?_
  · rw [symbolSeminorm_le_iff (ha.const_mul c)]; intro k hkl x
    rw [iteratedDeriv_const_mul_field, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ha.norm_iteratedDeriv_le_symbolSeminorm hkl x) (norm_nonneg c)
  · rcases eq_or_ne ‖c‖ 0 with hc0 | hc0
    · rw [hc0, zero_mul]; exact symbolSeminorm_nonneg _ _ _ _
    · have hcpos : 0 < ‖c‖ := lt_of_le_of_ne (norm_nonneg c) (Ne.symm hc0)
      rw [← le_div_iff₀' hcpos, symbolSeminorm_le_iff ha]; intro k hkl x
      have h1 := (ha.const_mul c).norm_iteratedDeriv_le_symbolSeminorm hkl x
      rw [iteratedDeriv_const_mul_field, norm_mul] at h1
      rw [div_mul_eq_mul_div, le_div_iff₀' hcpos]; exact h1
theorem inClassA_const (c : ℂ) : InClassA 0 (-1) (fun _ ↦ c) := by
  refine ⟨contDiff_const, fun k ↦ ⟨max ‖c‖ 1, by positivity, fun x ↦ ?_⟩⟩
  rw [iteratedDeriv_const]; split_ifs with hk
  · subst hk; simp
  · simpa only [norm_zero] using mul_nonneg (by positivity : (0 : ℝ) ≤ max ‖c‖ 1)
      (jpBracket1D_rpow_pos x (0 + (-1 : ℝ) * (k : ℝ))).le
theorem inClassA_one : InClassA 0 (-1) (fun _ : ℝ ↦ (1 : ℂ)) := inClassA_const 1
theorem inClassA_of_hasCompactSupport {a : ℝ → ℂ} (ha : ContDiff ℝ ∞ a)
    (hsupp : HasCompactSupport a) (τ δ : ℝ) : InClassA τ δ a := by
  refine ⟨ha, fun k ↦ ?_⟩
  have hcs := HasCompactSupport.mul_left (f := fun x : ℝ ↦ jpBracket1D x ^ (-τ - δ * (k : ℝ)))
    (by simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using
      (hsupp.iteratedFDeriv (𝕜 := ℝ) k).norm)
  obtain ⟨M, hM⟩ := ((jpBracket1D_contDiff.continuous.rpow_const fun x ↦
    Or.inl (jpBracket1D_ne_zero x)).mul (ha.continuous_iteratedDeriv k
      (by simp)).norm).bddAbove_range_of_hasCompactSupport hcs
  refine ⟨max M 1, by positivity, fun x ↦ ?_⟩
  have h1 := (mul_le_mul_of_nonneg_right ((hM (mem_range_self x)).trans (le_max_left M 1))
    (jpBracket1D_rpow_pos x (τ + δ * (k : ℝ))).le)
  refine h1.trans' (le_of_eq ?_)
  dsimp only [Pi.mul_apply]
  rw [mul_right_comm, ← jpBracket1D_rpow_add,
    show -τ - δ * (k : ℝ) + (τ + δ * (k : ℝ)) = 0 by ring, Real.rpow_zero, one_mul]
theorem InClassA.comp_neg {τ δ : ℝ} {a : ℝ → ℂ} (ha : InClassA τ δ a) :
    InClassA τ δ (fun y ↦ a (-y)) := by
  refine ⟨ha.1.comp contDiff_neg, fun k ↦ ?_⟩; obtain ⟨C, hC, h⟩ := ha.2 k
  refine ⟨C, hC, fun x ↦ ?_⟩
  rw [iteratedDeriv_comp_neg, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    ← jpBracket1D_neg x]; exact h (-x)
theorem symbolSeminorm_comp_neg (τ δ : ℝ) (l : ℕ) (a : ℝ → ℂ) :
    symbolSeminorm τ δ l (fun y ↦ a (-y)) = symbolSeminorm τ δ l a := by
  rw [symbolSeminorm_def, symbolSeminorm_def]; refine Finset.sup'_congr (by simp) rfl fun k _ ↦ ?_
  congr 1; ext y; constructor <;> rintro ⟨x, rfl⟩ <;> refine ⟨-x, ?_⟩ <;> dsimp only <;>
    rw [iteratedDeriv_comp_neg, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      jpBracket1D_neg]; simp
theorem InClassA.comp_const_mul {τ δ : ℝ} {a : ℝ → ℂ} (ha : InClassA τ δ a) {θ : ℝ}
    (hθ0 : θ ≠ 0) (hθ1 : |θ| ≤ 1) : InClassA τ δ (fun y ↦ a (θ * y)) := by
  refine ⟨ha.1.comp (contDiff_const.mul contDiff_id), fun k ↦ ?_⟩
  obtain ⟨C, hC, h⟩ := ha.2 k; let K := max 1 (|θ| ^ (τ + δ * (k : ℝ)))
  refine ⟨C * K, mul_pos hC (by positivity), fun x ↦ ?_⟩
  rw [congrFun (iteratedDeriv_comp_const_smul (ha.1.of_le (by simp)) θ) x, norm_smul, norm_pow,
    Real.norm_eq_abs]
  have hjp : jpBracket1D (θ * x) ^ (τ + δ * (k : ℝ)) ≤ K * jpBracket1D x ^ (τ + δ * (k : ℝ)) :=
    (jpBracket1D_mul_rpow_le_of_pos (abs_pos.2 hθ0) hθ1 (τ + δ * k) x).trans
      (mul_le_mul_of_nonneg_right (by split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _])
        (jpBracket1D_rpow_pos x _).le)
  exact ((mul_le_mul (pow_le_one₀ (abs_nonneg θ) hθ1) (h (θ * x)) (norm_nonneg _)
    zero_le_one).trans_eq (one_mul _)).trans ((mul_le_mul_of_nonneg_left hjp hC.le).trans_eq
      (mul_assoc _ _ _).symm)
theorem norm_iteratedDeriv_comp_mul_le {τ δ : ℝ} {a : ℝ → ℂ} (ha : InClassA τ δ a) (hδ : -1 ≤ δ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {k l : ℕ} (hkl : k ≤ l) (x : ℝ) :
    ‖iteratedDeriv k (fun y ↦ a (t * y)) x‖ ≤
      symbolSeminorm τ δ l a * jpBracket1D x ^ (posPart τ + δ * (k : ℝ)) := by
  rw [congrFun (iteratedDeriv_comp_const_smul (ha.1.of_le (by simp)) t) x, norm_smul, norm_pow,
    Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact ((mul_le_mul_of_nonneg_left (ha.norm_iteratedDeriv_le_symbolSeminorm hkl (t * x))
    (pow_nonneg ht.1 k)).trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left
    (mul_jpBracket1D_mul_rpow_le hδ ht k) (symbolSeminorm_nonneg _ _ _ _))
private theorem hasDerivAt_integral_comp_mul {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1))
    {a : ℝ → ℂ} (ha : ContDiff ℝ ∞ a) (k : ℕ) (x₀ : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦ ∫ t in (0 : ℝ)..1, (w t : ℂ) * (t : ℂ) ^ k * iteratedDeriv k a (t * x))
      (∫ t in (0 : ℝ)..1, (w t : ℂ) * (t : ℂ) ^ (k + 1) * iteratedDeriv (k + 1) a (t * x₀)) x₀ := by
  have hint (m : ℕ) (x : ℝ) : IntervalIntegrable (fun t ↦ (w t : ℂ) * (t : ℂ) ^ m *
      iteratedDeriv m a (t * x)) volume 0 1 :=
    (((Complex.continuous_ofReal.comp_continuousOn hw).mul
      ((Complex.continuous_ofReal.comp continuous_id).pow m).continuousOn).mul
      ((ha.continuous_iteratedDeriv m (by simp)).comp
        (continuous_id.mul continuous_const)).continuousOn).intervalIntegrable_of_Icc zero_le_one
  have hF'_cont : ContinuousOn (fun p : ℝ × ℝ ↦
      ‖(w p.2 : ℂ) * (p.2 : ℂ) ^ (k + 1) * iteratedDeriv (k + 1) a (p.2 * p.1)‖)
      (Metric.closedBall x₀ 1 ×ˢ Icc 0 1) :=
    (((Complex.continuous_ofReal.comp_continuousOn (hw.comp continuousOn_snd
      fun _ (h : _ ∈ Metric.closedBall x₀ 1 ×ˢ Icc 0 1) ↦ h.2)).mul
      ((Complex.continuous_ofReal.comp continuous_snd).pow (k + 1)).continuousOn).mul
      ((ha.continuous_iteratedDeriv (k + 1) (by simp)).comp
        (continuous_snd.mul continuous_fst)).continuousOn).norm
  obtain ⟨B, hB⟩ := (isCompact_closedBall x₀ 1 |>.prod isCompact_Icc).bddAbove_image hF'_cont
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds x₀ zero_lt_one)
    (Eventually.of_forall fun x ↦ by
      rw [uIoc_of_le zero_le_one]; exact (hint k x).1.aestronglyMeasurable)
    (hint k x₀) (by rw [uIoc_of_le zero_le_one]; exact (hint (k + 1) x₀).1.aestronglyMeasurable)
    (ae_of_all _ fun t ht x hx ↦ hB ⟨(x, t), ⟨Metric.ball_subset_closedBall hx,
      by simpa [uIcc_of_le zero_le_one] using uIoc_subset_uIcc ht⟩, rfl⟩)
    intervalIntegrable_const (ae_of_all _ fun t _ x _ ↦ by
      have hk : HasDerivAt (iteratedDeriv k a) (iteratedDeriv (k + 1) a (t * x)) (t * x) := by
        rw [iteratedDeriv_succ]
        exact ((ha.of_le (by simp)).differentiable_iteratedDeriv' k (t * x)).hasDerivAt
      have h2' := hk.scomp x (by
        simpa using (hasDerivAt_id x).const_mul t : HasDerivAt (fun y : ℝ ↦ t * y) t x)
      rw [Complex.real_smul] at h2'
      refine (h2'.const_mul ((w t : ℂ) * (t : ℂ) ^ k)).congr_deriv ?_; simp; ring)).2
private theorem norm_iteratedDeriv_integral_comp_mul_le {τ δ : ℝ} {a : ℝ → ℂ} (ha : InClassA τ δ a)
    (hδ : -1 ≤ δ) {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1)) {k l : ℕ} (hkl : k ≤ l) (x : ℝ) :
    ‖iteratedDeriv k (fun y ↦ ∫ t in (0 : ℝ)..1, (w t : ℂ) * a (t * y)) x‖ ≤
      (∫ t in (0 : ℝ)..1, |w t|) * symbolSeminorm τ δ l a *
        jpBracket1D x ^ (posPart τ + δ * (k : ℝ)) := by
  let F : ℕ → ℝ → ℂ := fun m y ↦
    ∫ t in (0 : ℝ)..1, (w t : ℂ) * (t : ℂ) ^ m * iteratedDeriv m a (t * y)
  have hiter (m : ℕ) : iteratedDeriv m (F 0) = F m := by
    induction m with
    | zero => exact iteratedDeriv_zero
    | succ m ih =>
      rw [iteratedDeriv_succ, ih]
      exact funext fun y ↦ (hasDerivAt_integral_comp_mul hw ha.1 m y).deriv
  have hF0 : F 0 = fun y ↦ ∫ t in (0 : ℝ)..1, (w t : ℂ) * a (t * y) := by ext y; simp [F]
  rw [← hF0, hiter k]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  have hint_norm : IntervalIntegrable (fun t ↦ ‖(w t : ℂ) * (t : ℂ) ^ k *
      iteratedDeriv k a (t * x)‖) volume 0 1 :=
    (ContinuousOn.norm (((Complex.continuous_ofReal.comp_continuousOn hw).mul
      ((Complex.continuous_ofReal.comp continuous_id).pow k).continuousOn).mul
      ((ha.1.continuous_iteratedDeriv k (by simp)).comp
        (continuous_id.mul continuous_const)).continuousOn)).intervalIntegrable_of_Icc zero_le_one
  refine (intervalIntegral.integral_mono_on zero_le_one hint_norm
    ((hw.abs).intervalIntegrable_of_Icc zero_le_one |>.mul_const _) fun t ht ↦ ?_).trans_eq
    (by rw [intervalIntegral.integral_mul_const, mul_assoc])
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact ((mul_le_mul_of_nonneg_left (ha.norm_iteratedDeriv_le_symbolSeminorm hkl (t * x))
    (mul_nonneg (abs_nonneg _) (pow_nonneg ht.1 k))).trans_eq (by ring)).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_jpBracket1D_mul_rpow_le hδ ht k)
      (symbolSeminorm_nonneg _ _ _ _)) (abs_nonneg _)).trans_eq (by ring))
theorem inClassA_integral_comp_mul {τ δ : ℝ} {a : ℝ → ℂ} (ha : InClassA τ δ a) (hδ : -1 ≤ δ)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1)) :
    InClassA (posPart τ) δ (fun x ↦ ∫ t in (0 : ℝ)..1, (w t : ℂ) * a (t * x)) := by
  let F : ℕ → ℝ → ℂ := fun k x ↦
    ∫ t in (0 : ℝ)..1, (w t : ℂ) * (t : ℂ) ^ k * iteratedDeriv k a (t * x)
  have hF0 : F 0 = fun x ↦ ∫ t in (0 : ℝ)..1, (w t : ℂ) * a (t * x) := by ext x; simp [F]
  rw [← hF0]
  refine ⟨TauCeti.contDiff_of_derivative_tower F (hasDerivAt_integral_comp_mul hw ha.1), fun k ↦ ?_⟩
  have hW_nn : 0 ≤ ∫ t in (0 : ℝ)..1, |w t| :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ abs_nonneg (w t)
  refine ⟨((∫ t in (0 : ℝ)..1, |w t|) + 1) * (symbolSeminorm τ δ k a + 1),
    mul_pos (by linarith) (by linarith [symbolSeminorm_nonneg τ δ k a]), fun x ↦ ?_⟩
  rw [hF0]; exact (norm_iteratedDeriv_integral_comp_mul_le ha hδ hw (k := k) le_rfl x).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) (by linarith)
      (symbolSeminorm_nonneg _ _ _ _) (by linarith)) (jpBracket1D_rpow_pos x _).le)
theorem symbolSeminorm_integral_comp_mul_le {τ δ : ℝ} (l : ℕ) {a : ℝ → ℂ} (ha : InClassA τ δ a)
    (hδ : -1 ≤ δ) {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1)) :
    symbolSeminorm (posPart τ) δ l (fun x ↦ ∫ t in (0 : ℝ)..1, (w t : ℂ) * a (t * x)) ≤
      (∫ t in (0 : ℝ)..1, |w t|) * symbolSeminorm τ δ l a := by
  rw [symbolSeminorm_le_iff (inClassA_integral_comp_mul ha hδ hw)]
  exact fun _ hkl x ↦ norm_iteratedDeriv_integral_comp_mul_le ha hδ hw hkl x

/-! ### Schwartz characterization and derivative shift -/

theorem InClassA.of_schwartz (f : 𝓢(ℝ, ℂ)) (τ : ℝ) : InClassA τ 0 f := by
  refine ⟨f.smooth ⊤, fun k ↦ ?_⟩
  let m : ℕ := ⌈-τ⌉₊
  let S := (Finset.Iic (m, k)).sup (fun p ↦ SchwartzMap.seminorm ℝ p.1 p.2) f
  have hS : 0 ≤ S := apply_nonneg _ _
  refine ⟨2 ^ m * max S 1, by positivity, fun x ↦ ?_⟩
  have h1x : (1 + |x|) ^ m * ‖iteratedDeriv k f x‖ ≤ 2 ^ m * S := by
    simpa only [Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv] using
      f.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (m, k)) le_rfl le_rfl x
  have hjp : jpBracket1D x ^ (m : ℝ) ≤ (1 + |x|) ^ m := by
    rw [jpBracket1D_eq_sqrt, Real.rpow_natCast]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (by simpa [Real.norm_eq_abs] using sqrt_one_add_norm_sq_le x) m
  refine ((mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hjp (norm_nonneg _)).trans h1x)
    (jpBracket1D_rpow_pos x (-(m : ℝ))).le).trans' (le_of_eq ?_)).trans ?_
  · rw [← mul_assoc, ← jpBracket1D_rpow_add, neg_add_cancel, Real.rpow_zero, one_mul]
  · rw [mul_comm (2 ^ m * max S 1), zero_mul, add_zero]
    exact mul_le_mul (jpBracket1D_rpow_le_rpow_of_le (by linarith [Nat.le_ceil (-τ)]))
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) (by positivity)
      (jpBracket1D_rpow_pos x _).le

/-- Any smooth function belonging to `A^τ_0(ℝ)` for all `τ ≤ 0` is a Schwartz function. -/
@[expose] def InClassA.toSchwartz {a : ℝ → ℂ} (ha : ∀ τ ≤ 0, InClassA τ 0 a) : 𝓢(ℝ, ℂ) where
  toFun := a
  smooth' := (ha 0 le_rfl).1
  decay' k n := by
    obtain ⟨C, _, hC⟩ := (ha (-(k : ℝ)) (neg_nonpos.2 (Nat.cast_nonneg k))).2 n
    refine ⟨C, fun x ↦ ?_⟩; rw [Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hk : |x| ^ k ≤ jpBracket1D x ^ (k : ℝ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow (abs_nonneg x) (abs_le_jpBracket1D x) (Nat.cast_nonneg k)
    refine (mul_le_mul hk (hC x) (norm_nonneg _) (jpBracket1D_rpow_pos x _).le).trans_eq ?_
    rw [zero_mul, add_zero, mul_left_comm, ← jpBracket1D_rpow_add, add_neg_cancel,
      Real.rpow_zero, mul_one]

@[simp] theorem coe_toSchwartz {a : ℝ → ℂ} (ha : ∀ τ ≤ 0, InClassA τ 0 a) :
    (InClassA.toSchwartz ha : ℝ → ℂ) = a := rfl
theorem schwartz_iff_forall_inClassA_zero (a : ℝ → ℂ) :
    (∃ f : 𝓢(ℝ, ℂ), (f : ℝ → ℂ) = a) ↔ ∀ τ ≤ 0, InClassA τ 0 a :=
  ⟨fun ⟨f, hf⟩ τ _ ↦ hf ▸ InClassA.of_schwartz f τ, fun ha ↦ ⟨InClassA.toSchwartz ha, rfl⟩⟩
theorem InClassA.iteratedDeriv {τ δ : ℝ} {a : ℝ → ℂ} (ha : InClassA τ δ a) (j : ℕ) :
    InClassA (τ + δ * j) δ (_root_.iteratedDeriv j a) := by
  refine ⟨contDiff_of_differentiable_iteratedDeriv fun k _ ↦ ?_, fun k ↦ ?_⟩
  · rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
      ← iteratedDeriv_eq_iterate]
    exact (ha.1.of_le (by simp)).differentiable_iteratedDeriv' (k + j)
  · obtain ⟨C, hC, h⟩ := ha.2 (j + k); refine ⟨C, hC, fun x ↦ ?_⟩
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
      Nat.add_comm k j, ← iteratedDeriv_eq_iterate]; exact (h x).trans_eq (by push_cast; ring_nf)
theorem symbolSeminorm_iteratedDeriv_le (τ δ : ℝ) (j l : ℕ) (a : ℝ → ℂ) :
    symbolSeminorm (τ + δ * j) δ l (iteratedDeriv j a) ≤ symbolSeminorm τ δ (j + l) a := by
  rw [symbolSeminorm_def, symbolSeminorm_def]; refine Finset.sup'_le _ _ fun (k : ℕ) hk ↦ ?_
  have heq : (fun x : ℝ ↦ jpBracket1D x ^ (-(τ + δ * (j : ℝ)) - δ * (k : ℝ)) *
      ‖iteratedDeriv k (iteratedDeriv j a) x‖) =
      fun x : ℝ ↦ jpBracket1D x ^ (-τ - δ * ((j + k : ℕ) : ℝ)) * ‖iteratedDeriv (j + k) a x‖ := by
    ext x
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
      Nat.add_comm k j, ← iteratedDeriv_eq_iterate]
    congr 2; push_cast; ring
  rw [heq]
  exact Finset.le_sup' (fun (m : ℕ) ↦ sSup (Set.range fun x : ℝ ↦
    jpBracket1D x ^ (-τ - δ * (m : ℝ)) * ‖iteratedDeriv m a x‖))
    (Finset.mem_range.2 (by have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk); omega))

end

end Papers.arxiv_2005_12754
