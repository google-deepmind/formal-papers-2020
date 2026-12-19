/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Bogdanov, Siyao Guo,
   Ilan Komargodski, "Threshold Secret Sharing Requires a Linear-Size Alphabet",
   Theory of Computing, Volume 16 (2), 2020, pp. 1–18, DOI: 10.4086/toc.2020.v016a002.
   Original paper copyright (c) 2020 Andrej Bogdanov, Siyao Guo, and Ilan Komargodski,
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties. Modifications: mathematical statements and proofs translated and
   formalized in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.toc_2020_v016a002.AccessStructure

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zero-Sum Game Relaxation, Fourier Proof of Lemma 3.1/3.2, and Theorems 1.1–1.2

Formalizes Section 3 of Bogdanov–Guo–Komargodski (`10.4086/toc.2020.v016a002`):
- Zero-sum game `G(A, θ)` (`AliceWins`, `BobWins`, `not_both_win`)
- `lemma_3_1` & `lemma_3_2_general`: Fourier analysis over product groups `∏ i, ZMod (q i)`
- `thm_1_2` & `thm_1_1`: `q ≥ (r + 1) / (r - s)` for `(s, r, n)`-ramp schemes and
  `q ≥ t + 1` for `(t, n)`-threshold schemes
- `unequal_shares_ineq`: Equation `(3.3)`, `∑_{i ∈ T} 1 / q_i ≤ 1` for `|T| = t + 1`.
-/

namespace Papers.toc_2020_v016a002

public section

open Finset

/-! ### Zero-sum game `G(A, θ)` -/

/-- A mixed strategy for Alice in `G(A, θ)`, supported on subsets `X ∉ A.S`. -/
structure AliceStrategy {n : ℕ} (A : AccessStructure n) where
  /-- Probability mass on subsets of `Fin n`. -/
  w : Finset (Fin n) → ℝ
  /-- Nonnegativity. -/
  nonneg : ∀ X, 0 ≤ w X
  /-- Supported outside `A.S`. -/
  support_outside_S : ∀ X ∈ A.S, w X = 0
  /-- Total mass equals `1`. -/
  sum_eq_one : ∑ X : Finset (Fin n), w X = 1

/-- A mixed strategy for Bob in `G(A, θ)`, supported on subsets `B ∈ A.R`. -/
structure BobStrategy {n : ℕ} (A : AccessStructure n) where
  /-- Probability mass on subsets of `Fin n`. -/
  w : Finset (Fin n) → ℝ
  /-- Nonnegativity. -/
  nonneg : ∀ B, 0 ≤ w B
  /-- Supported on `A.R`. -/
  support_R : ∀ B ∉ A.R, w B = 0
  /-- Total mass equals `1`. -/
  sum_eq_one : ∑ B : Finset (Fin n), w B = 1

/-- Payoff `∏_{i ∈ X \ B} (-θ_i)` of `G(A, θ)`. When `θ i = θ₀`, this equals `(-θ₀)^|X \ B|`. -/
@[expose] def gamePayoff {n : ℕ} (θ : Fin n → ℝ) (X B : Finset (Fin n)) : ℝ :=
  ∏ i ∈ X \ B, (-θ i)

/-- Alice wins `G(A, θ)` if she has a strategy with nonnegative expected payoff against
every pure action `B ∈ A.R` of Bob. -/
@[expose] def AliceWins {n : ℕ} (A : AccessStructure n) (θ : Fin n → ℝ) : Prop :=
  ∃ σ : AliceStrategy A, ∀ B ∈ A.R, 0 ≤ ∑ X : Finset (Fin n), σ.w X * gamePayoff θ X B

/-- Bob wins `G(A, θ)` if he has a strategy with strictly negative expected payoff against
every pure action `X ∉ A.S` of Alice. -/
@[expose] def BobWins {n : ℕ} (A : AccessStructure n) (θ : Fin n → ℝ) : Prop :=
  ∃ τ : BobStrategy A, ∀ X ∉ A.S, ∑ B : Finset (Fin n), τ.w B * gamePayoff θ X B < 0

/-- Alice and Bob cannot both win `G(A, θ)`. -/
theorem not_both_win {n : ℕ} {A : AccessStructure n} {θ : Fin n → ℝ}
    (hA : AliceWins A θ) (hB : BobWins A θ) : False := by
  obtain ⟨σ, hσ⟩ := hA
  obtain ⟨τ, hτ⟩ := hB
  have hge : 0 ≤ ∑ B : Finset (Fin n), τ.w B *
      (∑ X : Finset (Fin n), σ.w X * gamePayoff θ X B) := by
    refine Finset.sum_nonneg fun B _ ↦ ?_
    by_cases hBR : B ∈ A.R
    · exact mul_nonneg (τ.nonneg B) (hσ B hBR)
    · rw [τ.support_R B hBR, zero_mul]
  have hlt : ∑ X : Finset (Fin n), σ.w X *
      (∑ B : Finset (Fin n), τ.w B * gamePayoff θ X B) < 0 := by
    have hle : ∀ X, σ.w X * (∑ B : Finset (Fin n), τ.w B * gamePayoff θ X B) ≤ 0 := fun X ↦ by
      by_cases hXS : X ∈ A.S
      · rw [σ.support_outside_S X hXS, zero_mul]
      · exact mul_nonpos_of_nonneg_of_nonpos (σ.nonneg X) (hτ X hXS).le
    have hpos : ∃ X, 0 < σ.w X ∧ X ∉ A.S := by
      by_contra hnp
      push Not at hnp
      have h0 : ∑ X, σ.w X ≤ 0 := Finset.sum_nonpos fun X _ ↦ by
        by_cases hXS : X ∈ A.S
        · rw [σ.support_outside_S X hXS]
        · exact le_of_not_gt fun hgt ↦ hXS (hnp X hgt)
      linarith [σ.sum_eq_one]
    obtain ⟨X₀, hX₀_pos, hX₀_S⟩ := hpos
    have hstrict : σ.w X₀ * (∑ B : Finset (Fin n), τ.w B * gamePayoff θ X₀ B) < 0 :=
      mul_neg_of_pos_of_neg hX₀_pos (hτ X₀ hX₀_S)
    calc
      ∑ X, σ.w X * (∑ B, τ.w B * gamePayoff θ X B)
          = σ.w X₀ * (∑ B, τ.w B * gamePayoff θ X₀ B) +
            ∑ X ∈ univ.erase X₀, σ.w X * (∑ B, τ.w B * gamePayoff θ X B) :=
          (Finset.add_sum_erase _ _ (mem_univ X₀)).symm
      _ ≤ σ.w X₀ * (∑ B, τ.w B * gamePayoff θ X₀ B) + 0 := by
          linarith [Finset.sum_nonpos fun X (_ : X ∈ univ.erase X₀) ↦ hle X]
      _ < 0 := by linarith
  have heq : ∑ B : Finset (Fin n), τ.w B *
      (∑ X : Finset (Fin n), σ.w X * gamePayoff θ X B) =
      ∑ X : Finset (Fin n), σ.w X *
      (∑ B : Finset (Fin n), τ.w B * gamePayoff θ X B) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun X _ ↦ Finset.sum_congr rfl fun B _ ↦ by ring
  linarith

/-! ### Fourier characters over `∀ i : Fin n, ZMod (q i)` -/

/-- 1D additive character `χ_a(x) = exp(2πi a x / m)` on `ZMod m`. -/
noncomputable def char1D (m : ℕ) (a x : ZMod m) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((a.val * x.val : ℕ) : ℂ) / (m : ℂ))

private lemma char1D_zero_left {m : ℕ} (x : ZMod m) : char1D m 0 x = 1 := by
  simp [char1D]

private lemma char1D_zero_right {m : ℕ} (a : ZMod m) : char1D m a 0 = 1 := by
  simp [char1D]

private lemma char1D_pow {m : ℕ} (a x : ZMod m) :
    char1D m a x =
      (Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (m : ℂ))) ^ x.val := by
  rw [char1D, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma char1D_add_right {m : ℕ} [NeZero m] (a x y : ZMod m) :
    char1D m a (x + y) = char1D m a x * char1D m a y := by
  rw [char1D_pow, char1D_pow, char1D_pow]
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hroot : (Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (m : ℂ))) ^ m = 1 := by
    rw [← Complex.exp_nat_mul]
    have hmul : (m : ℂ) * (2 * Real.pi * Complex.I * (a.val : ℂ) / (m : ℂ)) =
        (a.val : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp
    rw [hmul, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have hval : (x + y).val = (x.val + y.val) % m := ZMod.val_add x y
  set q := (x.val + y.val) / m
  set r := (x.val + y.val) % m
  have hpow : (Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (m : ℂ))) ^ (m * q + r) =
      (Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (m : ℂ))) ^ r := by
    rw [pow_add, pow_mul, hroot, one_pow, one_mul]
  rw [hval, ← hpow, Nat.div_add_mod, pow_add]

private lemma char1D_sub_right {m : ℕ} [NeZero m] (a x y : ZMod m) :
    char1D m a (x - y) = char1D m a x * starRingEnd ℂ (char1D m a y) := by
  have hconj : starRingEnd ℂ (char1D m a y) = char1D m a (-y) := by
    have hadd := char1D_add_right a y (-y)
    rw [add_neg_cancel, char1D_zero_right] at hadd
    have hinv : char1D m a (-y) = (char1D m a y)⁻¹ := eq_inv_of_mul_eq_one_right hadd.symm
    rw [hinv, char1D, ← Complex.exp_conj, ← Complex.exp_neg]
    congr 1
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_natCast]
    ring
  rw [hconj, sub_eq_add_neg, char1D_add_right]

private lemma char1D_sum_eq {m : ℕ} [NeZero m] (a : ZMod m) :
    ∑ x : ZMod m, char1D m a x = if a = 0 then (m : ℂ) else 0 := by
  split_ifs with ha
  · subst ha
    simp [char1D_zero_left]
  · set ω := Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (m : ℂ))
    have hsum : ∑ x : ZMod m, char1D m a x = ∑ k ∈ Finset.range m, ω ^ k := by
      refine Finset.sum_bij (fun x _ ↦ x.val) (fun x _ ↦ mem_range.mpr (ZMod.val_lt x))
        (fun x _ y _ h ↦ ZMod.val_injective m h) (fun k hk ↦ ⟨(k : ZMod m), mem_univ _, by
          rw [ZMod.val_natCast_of_lt (mem_range.mp hk)]⟩)
        (fun x _ ↦ char1D_pow a x)
    rw [hsum]
    have hω_ne : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
      have h2 : (a.val : ℂ) = (k : ℂ) * (m : ℂ) := by
        have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hk' : 2 * ↑Real.pi * Complex.I * (a.val : ℂ) =
            (k : ℂ) * (2 * ↑Real.pi * Complex.I) * (m : ℂ) := by
          calc
            2 * ↑Real.pi * Complex.I * (a.val : ℂ)
                = (2 * ↑Real.pi * Complex.I * (a.val : ℂ) / (m : ℂ)) * (m : ℂ) := by field_simp
            _ = (k : ℂ) * (2 * ↑Real.pi * Complex.I) * (m : ℂ) := by rw [hk]
        exact mul_left_cancel₀ hpi (by linear_combination hk')
      have ha_lt : a.val < m := ZMod.val_lt a
      have ha_pos : 0 < a.val :=
        Nat.pos_of_ne_zero fun h0 ↦ ha (ZMod.val_injective m (by simpa using h0))
      have hreal : (a.val : ℝ) = (k : ℝ) * (m : ℝ) := by exact_mod_cast h2
      have hk_pos : (0 : ℤ) < k := by
        have hpos_a : (0 : ℝ) < a.val := by exact_mod_cast ha_pos
        have : (0 : ℝ) < (k : ℝ) * (m : ℝ) := by linarith
        have hm_pos : (0 : ℝ) < m := by exact_mod_cast (NeZero.pos m)
        exact_mod_cast (mul_pos_iff_of_pos_right hm_pos).mp this
      have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (NeZero.pos m)
      have hm_le : (m : ℝ) ≤ (k : ℝ) * (m : ℝ) := by nlinarith
      linarith [show (a.val : ℝ) < m by exact_mod_cast ha_lt]
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    have hω_pow : ω ^ m = 1 := by
      rw [← Complex.exp_nat_mul]
      have hmul : (m : ℂ) * (2 * Real.pi * Complex.I * (a.val : ℂ) / (m : ℂ)) =
          (a.val : ℂ) * (2 * Real.pi * Complex.I) := by field_simp
      rw [hmul, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    have hgeom : ∀ k : ℕ, (ω - 1) * ∑ j ∈ Finset.range k, ω ^ j = ω ^ k - 1 := by
      intro k
      induction k with
      | zero => simp
      | succ j ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        ring
    exact mul_left_cancel₀ (sub_ne_zero.mpr hω_ne)
      (by rw [hgeom m, hω_pow, sub_self, mul_zero])

private lemma char1D_sum_erase_zero {m : ℕ} [NeZero m] (a : ZMod m) :
    ∑ x ∈ Finset.univ.erase 0, char1D m a x = if a = 0 then (m : ℂ) - 1 else -1 := by
  have h := Finset.add_sum_erase (Finset.univ : Finset (ZMod m)) (char1D m a) (mem_univ 0)
  rw [char1D_zero_right, char1D_sum_eq] at h
  split_ifs with ha
  · subst ha
    simp only [↓reduceIte] at h
    exact eq_sub_of_add_eq' h
  · simp only [ha, ↓reduceIte] at h
    exact (eq_sub_of_add_eq' h).trans (by ring)

/-! ### Product characters and Lemma 3.1 / Lemma 3.2 -/

/-- Product character `χ_a(x) = ∏_i χ_{a_i}(x_i)` over `∏ i, ZMod (q i)`. -/
noncomputable def charProd {n : ℕ} (q : Fin n → ℕ)
    (a x : ∀ i : Fin n, ZMod (q i)) : ℂ :=
  ∏ i : Fin n, char1D (q i) (a i) (x i)

private lemma charProd_sub_right {n : ℕ} (q : Fin n → ℕ) [∀ i, NeZero (q i)]
    (a x y : ∀ i : Fin n, ZMod (q i)) :
    charProd q a (x - y) = charProd q a x * starRingEnd ℂ (charProd q a y) := by
  simp only [charProd, Pi.sub_apply, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ char1D_sub_right (a i) (x i) (y i)

private lemma charProd_sum_eq {n : ℕ} (q : Fin n → ℕ) [∀ i, NeZero (q i)]
    (a : ∀ i : Fin n, ZMod (q i)) :
    ∑ x : ∀ i : Fin n, ZMod (q i), charProd q a x =
      if a = 0 then ∏ i : Fin n, (q i : ℂ) else 0 := by
  classical
  have hprod : ∑ x : ∀ i : Fin n, ZMod (q i), charProd q a x =
      ∏ i : Fin n, ∑ xi : ZMod (q i), char1D (q i) (a i) xi :=
    (Fintype.prod_sum fun i xi ↦ char1D (q i) (a i) xi).symm
  rw [hprod]
  split_ifs with ha
  · subst ha
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [char1D_sum_eq]
  · have hex : ∃ i, a i ≠ 0 := by
      by_contra h
      push Not at h
      exact ha (funext h)
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.prod_eq_zero (mem_univ i₀) ?_
    rw [char1D_sum_eq]
    simp [hi₀]

private lemma charProd_ortho {n : ℕ} (q : Fin n → ℕ) [∀ i, NeZero (q i)]
    (x y : ∀ i : Fin n, ZMod (q i)) :
    ∑ a : ∀ i : Fin n, ZMod (q i),
      charProd q a x * starRingEnd ℂ (charProd q a y) =
      if x = y then ∏ i : Fin n, (q i : ℂ) else 0 := by
  have hswap : ∀ a : ∀ i : Fin n, ZMod (q i),
      charProd q a x * starRingEnd ℂ (charProd q a y) = charProd q (x - y) a := fun a ↦ by
    simp only [charProd, map_prod, ← Finset.prod_mul_distrib, Pi.sub_apply]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← char1D_sub_right]
    simp [char1D, mul_comm (a i).val]
  simp_rw [hswap]
  simp [charProd_sum_eq, sub_eq_zero]

private lemma charProd_isJunta {n : ℕ} (q : Fin n → ℕ)
    (a : ∀ i : Fin n, ZMod (q i)) :
    ∀ x y : ∀ i : Fin n, ZMod (q i),
      (∀ i ∈ Finset.univ.filter (fun i ↦ a i ≠ 0), x i = y i) →
      starRingEnd ℂ (charProd q a x) = starRingEnd ℂ (charProd q a y) := by
  intro x y hxy
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : a i = 0
  · simp [hi, char1D_zero_left]
  · rw [hxy i (mem_filter.mpr ⟨mem_univ i, hi⟩)]

private lemma fourier_parseval {n : ℕ} (q : Fin n → ℕ) [∀ i, NeZero (q i)]
    (f : (∀ i : Fin n, ZMod (q i)) → ℝ) :
    ∑ a : ∀ i : Fin n, ZMod (q i),
      Complex.normSq (∑ x, (f x : ℂ) * starRingEnd ℂ (charProd q a x)) =
      (∏ i : Fin n, (q i : ℝ)) * ∑ x, f x ^ 2 := by
  let Q : ℝ := ∏ i : Fin n, (q i : ℝ)
  have hC : ∑ a : ∀ i : Fin n, ZMod (q i),
      (∑ x, (f x : ℂ) * starRingEnd ℂ (charProd q a x)) *
      starRingEnd ℂ (∑ y, (f y : ℂ) * starRingEnd ℂ (charProd q a y)) =
      (Q : ℂ) * ∑ x, ((f x : ℂ) ^ 2) := by
    simp only [map_sum, map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
    have h1 : ∀ a, (∑ x, (f x : ℂ) * starRingEnd ℂ (charProd q a x)) *
        (∑ y, (f y : ℂ) * charProd q a y) =
        ∑ x, ∑ y, (f x : ℂ) * (f y : ℂ) * (charProd q a y * starRingEnd ℂ (charProd q a x)) := by
      intro a
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ by ring
    simp_rw [h1]
    have hinner : ∀ x y : ∀ i : Fin n, ZMod (q i),
        ∑ a, (f x : ℂ) * (f y : ℂ) * (charProd q a y * starRingEnd ℂ (charProd q a x)) =
        if y = x then (Q : ℂ) * ((f x : ℂ) * (f y : ℂ)) else 0 := fun x y ↦ by
      rw [← Finset.mul_sum, charProd_ortho]
      split_ifs with hyx
      · subst hyx
        simp only [Q, Complex.ofReal_prod, Complex.ofReal_natCast]
        ring
      · simp
    rw [Finset.sum_comm]
    calc
      ∑ x, ∑ a, ∑ y, (f x : ℂ) * (f y : ℂ) * (charProd q a y * starRingEnd ℂ (charProd q a x))
          = ∑ x, ∑ y, ∑ a, (f x : ℂ) * (f y : ℂ) *
              (charProd q a y * starRingEnd ℂ (charProd q a x)) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ x, ∑ y, if y = x then (Q : ℂ) * ((f x : ℂ) * (f y : ℂ)) else 0 :=
            Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ hinner x y
      _ = ∑ x, (Q : ℂ) * (f x : ℂ) ^ 2 := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            simp [sq]
      _ = (Q : ℂ) * ∑ x, (f x : ℂ) ^ 2 := (Finset.mul_sum _ _ _).symm
  have hre := congrArg Complex.re hC
  have hlhs : (∑ a : ∀ i : Fin n, ZMod (q i),
      (∑ x, (f x : ℂ) * starRingEnd ℂ (charProd q a x)) *
      starRingEnd ℂ (∑ y, (f y : ℂ) * starRingEnd ℂ (charProd q a y))).re =
      ∑ a, Complex.normSq (∑ x, (f x : ℂ) * starRingEnd ℂ (charProd q a x)) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Complex.mul_conj]
    simp
  have hrhs : ((Q : ℂ) * ∑ x, (f x : ℂ) ^ 2).re = Q * ∑ x, f x ^ 2 := by
    have : ∑ x, (f x : ℂ) ^ 2 = ((∑ x, f x ^ 2 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [this, ← Complex.ofReal_mul, Complex.ofReal_re]
  linarith

private lemma charProd_sum_box {n : ℕ} (q : Fin n → ℕ) [∀ i, NeZero (q i)]
    (hq : ∀ i, 2 ≤ q i) (a : ∀ i : Fin n, ZMod (q i)) (B : Finset (Fin n)) :
    ∑ z ∈ Finset.univ.filter (fun z : ∀ i : Fin n, ZMod (q i) ↦
        (∀ i ∈ B, z i = 0) ∧ (∀ i ∉ B, z i ≠ 0)),
      charProd q a z =
      (∏ i ∈ Finset.univ \ B, ((q i : ℂ) - 1)) *
        ((gamePayoff (fun i ↦ 1 / ((q i : ℝ) - 1))
          (Finset.univ.filter fun i ↦ a i ≠ 0) B : ℝ) : ℂ) := by
  classical
  let box : ∀ i : Fin n, Finset (ZMod (q i)) := fun i ↦
    if i ∈ B then {0} else Finset.univ.erase 0
  have hfilt : Finset.univ.filter (fun z : ∀ i : Fin n, ZMod (q i) ↦
      (∀ i ∈ B, z i = 0) ∧ (∀ i ∉ B, z i ≠ 0)) =
      Fintype.piFinset box := by
    ext z
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, box]
    constructor
    · rintro ⟨hB, hnB⟩ i
      split_ifs with hi
      · exact mem_singleton.mpr (hB i hi)
      · exact mem_erase.mpr ⟨hnB i hi, mem_univ _⟩
    · intro hz
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · have := hz i
        simpa [hi] using this
      · have := hz i
        simp only [hi, ↓reduceIte, mem_erase, mem_univ, and_true] at this
        exact this
  rw [hfilt]
  have hpi : ∑ z ∈ Fintype.piFinset box, charProd q a z =
      ∏ i : Fin n, ∑ xi ∈ box i, char1D (q i) (a i) xi := by
    have h1 : (∑ z ∈ Fintype.piFinset box, charProd q a z) =
        ∑ z : ∀ i : Fin n, box i, ∏ i : Fin n, char1D (q i) (a i) (z i).val := by
      refine Finset.sum_bij (fun z hz ↦ fun i ↦ ⟨z i, (Fintype.mem_piFinset.mp hz) i⟩)
        (fun _ _ ↦ mem_univ _)
        (fun _ _ _ _ h ↦ funext fun i ↦ congrArg Subtype.val (congrFun h i))
        (fun z _ ↦ ⟨fun i ↦ (z i).val, Fintype.mem_piFinset.mpr fun i ↦ (z i).property, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [h1, ← Fintype.prod_sum (fun i (xi : box i) ↦ char1D (q i) (a i) xi.val)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact Finset.sum_coe_sort (box i) (fun xi ↦ char1D (q i) (a i) xi)
  rw [hpi]
  have hterm : ∀ i : Fin n, ∑ xi ∈ box i, char1D (q i) (a i) xi =
      if i ∈ B then 1 else if a i = 0 then (q i : ℂ) - 1 else -1 := fun i ↦ by
    dsimp only [box]
    by_cases hi : i ∈ B
    · simp [hi, char1D_zero_right]
    · simp only [hi, ↓reduceIte]
      exact char1D_sum_erase_zero (a i)
  simp_rw [hterm]
  rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ) (p := fun i ↦ i ∈ B)]
  have hB1 : ∏ i ∈ Finset.univ.filter (fun i ↦ i ∈ B),
      (if i ∈ B then (1 : ℂ) else if a i = 0 then (q i : ℂ) - 1 else -1) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by simp [(mem_filter.mp hi).right]
  rw [hB1, one_mul]
  have hnotB : Finset.univ.filter (fun i ↦ i ∉ B) = Finset.univ \ B := by
    ext i; simp
  rw [hnotB]
  have hsplit : ∀ i ∈ Finset.univ \ B,
      (if i ∈ B then (1 : ℂ) else if a i = 0 then (q i : ℂ) - 1 else -1) =
      ((q i : ℂ) - 1) * (if a i ≠ 0 then -(1 / ((q i : ℂ) - 1)) else 1) := by
    intro i hi
    have hiB : i ∉ B := (mem_sdiff.mp hi).right
    have hq_ne : ((q i : ℂ) - 1) ≠ 0 := by
      have hq2 : (2 : ℝ) ≤ q i := by exact_mod_cast hq i
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
      linarith
    by_cases ha : a i = 0
    · simp [hiB, ha]
    · simp only [hiB, ↓reduceIte, ne_eq, ha, not_false_eq_true]
      field_simp
  rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib]
  congr 1
  rw [gamePayoff, Complex.ofReal_prod]
  have hsdiff : (Finset.univ \ B).filter (fun i ↦ a i ≠ 0) =
      (Finset.univ.filter fun i ↦ a i ≠ 0) \ B := by
    ext i; simp [and_comm]
  rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ \ B) (p := fun i ↦ a i ≠ 0)]
  have h1 : ∏ i ∈ (Finset.univ \ B).filter (fun i ↦ ¬a i ≠ 0),
      (if a i ≠ 0 then -(1 / ((q i : ℂ) - 1)) else 1) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by simp [(mem_filter.mp hi).right]
  rw [h1, mul_one, hsdiff]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hai : a i ≠ 0 := (mem_filter.mp (mem_sdiff.mp hi).left).right
  simp [hai]

private lemma fourier_eval_eq {n : ℕ} (q : Fin n → ℕ) [∀ i, NeZero (q i)]
    (f : (∀ i : Fin n, ZMod (q i)) → ℝ) (y : ∀ i : Fin n, ZMod (q i)) :
    (∏ i : Fin n, (q i : ℂ)) * (f y : ℂ) =
      ∑ a : ∀ i : Fin n, ZMod (q i),
        (∑ x, (f x : ℂ) * starRingEnd ℂ (charProd q a x)) * charProd q a y := by
  have hswap : (∑ a : ∀ i : Fin n, ZMod (q i),
      (∑ x, (f x : ℂ) * starRingEnd ℂ (charProd q a x)) * charProd q a y) =
      ∑ x, (f x : ℂ) * ∑ a, charProd q a y * starRingEnd ℂ (charProd q a x) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hswap]
  have hortho : ∀ x, (f x : ℂ) * ∑ a, charProd q a y * starRingEnd ℂ (charProd q a x) =
      if y = x then (∏ i : Fin n, (q i : ℂ)) * (f x : ℂ) else 0 := fun x ↦ by
    rw [charProd_ortho]
    split_ifs <;> ring
  simp_rw [hortho]
  simp

/-- **Lemma 3.2 (general product-group form).** Any nonzero `f : (∏ i, ZMod (q i)) → ℝ`
satisfying `Reconstruction` and `Secrecy` for `A` yields a winning strategy for Alice in
`G(A, 1/(q₁ - 1), …, 1/(qₙ - 1))`. -/
theorem lemma_3_2_general {n : ℕ} (A : AccessStructure n) (q : Fin n → ℕ)
    [∀ i, NeZero (q i)] (hq : ∀ i, 2 ≤ q i)
    (f : (∀ i : Fin n, ZMod (q i)) → ℝ) (hf_nz : ∃ x, f x ≠ 0)
    (hrec : ∀ x y : ∀ i : Fin n, ZMod (q i),
      (Finset.univ.filter fun i ↦ (x - y) i = 0) ∈ A.R → 0 ≤ f x * f y)
    (hsec : ∀ S ∈ A.S, ∀ φ : (∀ i : Fin n, ZMod (q i)) → ℂ,
      (∀ x y, (∀ i ∈ S, x i = y i) → φ x = φ y) →
      ∑ x : ∀ i : Fin n, ZMod (q i), (f x : ℂ) * φ x = 0) :
    AliceWins A (fun i ↦ 1 / ((q i : ℝ) - 1)) := by
  classical
  let fHat (a : ∀ i : Fin n, ZMod (q i)) : ℂ :=
    ∑ x, (f x : ℂ) * starRingEnd ℂ (charProd q a x)
  let supp (a : ∀ i : Fin n, ZMod (q i)) : Finset (Fin n) :=
    Finset.univ.filter fun i ↦ a i ≠ 0
  let denom : ℝ := ∑ a : ∀ i : Fin n, ZMod (q i), Complex.normSq (fHat a)
  have hQ_pos : (0 : ℝ) < ∏ i : Fin n, (q i : ℝ) :=
    Finset.prod_pos fun i _ ↦ by exact_mod_cast (NeZero.pos (q i))
  have hsum_sq_pos : 0 < ∑ x : ∀ i : Fin n, ZMod (q i), f x ^ 2 := by
    obtain ⟨x₀, hx₀⟩ := hf_nz
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hx₀)
      (Finset.single_le_sum (fun x _ ↦ sq_nonneg (f x)) (mem_univ x₀))
  have hdenom_pos : 0 < denom := by
    dsimp only [denom, fHat]
    rw [fourier_parseval q f]
    exact mul_pos hQ_pos hsum_sq_pos
  let σ : AliceStrategy A :=
    { w := fun X ↦ (∑ a ∈ Finset.univ.filter (fun a ↦ supp a = X),
        Complex.normSq (fHat a)) / denom
      nonneg := fun X ↦ div_nonneg
        (Finset.sum_nonneg fun a _ ↦ Complex.normSq_nonneg _) hdenom_pos.le
      support_outside_S := fun X hXS ↦ by
        have h0 : ∑ a ∈ Finset.univ.filter (fun a ↦ supp a = X),
            Complex.normSq (fHat a) = 0 := by
          refine Finset.sum_eq_zero fun a ha ↦ ?_
          have hsupp : supp a = X := (mem_filter.mp ha).right
          have hfa : fHat a = 0 := hsec X hXS _ fun x y hxy ↦
            charProd_isJunta q a x y (by rwa [← hsupp] at hxy)
          simp [hfa]
        simp [h0]
      sum_eq_one := by
        rw [← Finset.sum_div, Finset.sum_fiberwise_of_maps_to
          (fun _ _ ↦ mem_univ (supp _))]
        exact div_self hdenom_pos.ne' }
  refine ⟨σ, fun B hBR ↦ ?_⟩
  let ZB := Finset.univ.filter fun z : ∀ i : Fin n, ZMod (q i) ↦
    (∀ i ∈ B, z i = 0) ∧ (∀ i ∉ B, z i ≠ 0)
  have hZB_nonneg : 0 ≤ ∑ x, ∑ z ∈ ZB, f x * f (x - z) := by
    refine Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun z hz ↦ ?_
    apply hrec x (x - z)
    have hzB := (mem_filter.mp hz).right
    have heq : (Finset.univ.filter fun i ↦ (x - (x - z)) i = 0) = B := by
      ext i
      simp only [mem_filter, mem_univ, true_and, Pi.sub_apply, sub_sub_cancel]
      exact ⟨fun h ↦ by_contra fun hi ↦ hzB.right i hi h, fun hi ↦ hzB.left i hi⟩
    rwa [heq]
  have hid : (∏ i : Fin n, (q i : ℂ)) * (∑ x, ∑ z ∈ ZB, (f x : ℂ) * (f (x - z) : ℂ)) =
      ∑ a, (Complex.normSq (fHat a) : ℂ) *
        starRingEnd ℂ (∑ z ∈ ZB, charProd q a z) := by
    calc
      (∏ i : Fin n, (q i : ℂ)) * (∑ x, ∑ z ∈ ZB, (f x : ℂ) * (f (x - z) : ℂ))
          = ∑ x, ∑ z ∈ ZB, (f x : ℂ) * ((∏ i : Fin n, (q i : ℂ)) * (f (x - z) : ℂ)) := by
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ by ring
      _ = ∑ x, ∑ z ∈ ZB, (f x : ℂ) * ∑ a, fHat a * charProd q a (x - z) := by
            refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
            rw [fourier_eval_eq q f (x - z)]
      _ = ∑ a, ∑ z ∈ ZB, fHat a *
            ((∑ x, (f x : ℂ) * charProd q a x) * starRingEnd ℂ (charProd q a z)) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            have hsw : ∑ z ∈ ZB, ∑ x, ∑ a, (f x : ℂ) * (fHat a * charProd q a (x - z)) =
                ∑ z ∈ ZB, ∑ a, ∑ x, (f x : ℂ) * (fHat a * charProd q a (x - z)) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            rw [hsw, Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
            symm
            calc
              fHat a * ((∑ x, (f x : ℂ) * charProd q a x) * starRingEnd ℂ (charProd q a z))
                  = fHat a * ∑ x, (f x : ℂ) * charProd q a x * starRingEnd ℂ (charProd q a z) :=
                      congrArg (fHat a * ·) (Finset.sum_mul _ _ _)
              _ = ∑ x, fHat a * ((f x : ℂ) * charProd q a x * starRingEnd ℂ (charProd q a z)) := by
                      rw [Finset.mul_sum]
              _ = ∑ x, (f x : ℂ) * (fHat a * charProd q a (x - z)) := by
                      refine Finset.sum_congr rfl fun x _ ↦ ?_
                      rw [charProd_sub_right]
                      ring
      _ = ∑ a, (Complex.normSq (fHat a) : ℂ) *
            starRingEnd ℂ (∑ z ∈ ZB, charProd q a z) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            have hconj : ∑ x, (f x : ℂ) * charProd q a x = starRingEnd ℂ (fHat a) := by
              simp only [fHat, map_sum, map_mul, Complex.conj_ofReal,
                RingHomCompTriple.comp_apply, RingHom.id_apply]
            rw [← Finset.mul_sum, ← Finset.mul_sum, hconj, ← mul_assoc, Complex.mul_conj,
              ← map_sum (starRingEnd ℂ)]
  have hre := congrArg Complex.re hid
  have hlhs_re : ((∏ i : Fin n, (q i : ℂ)) *
      ∑ x, ∑ z ∈ ZB, (f x : ℂ) * (f (x - z) : ℂ)).re =
      (∏ i : Fin n, (q i : ℝ)) * ∑ x, ∑ z ∈ ZB, f x * f (x - z) := by
    have h1 : (∏ i : Fin n, (q i : ℂ)) = ((∏ i : Fin n, (q i : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    have h2 : ∑ x, ∑ z ∈ ZB, (f x : ℂ) * (f (x - z) : ℂ) =
        ((∑ x, ∑ z ∈ ZB, f x * f (x - z) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hrhs_re : (∑ a, (Complex.normSq (fHat a) : ℂ) *
      starRingEnd ℂ (∑ z ∈ ZB, charProd q a z)).re =
      (∏ i ∈ Finset.univ \ B, ((q i : ℝ) - 1)) *
        ∑ a, Complex.normSq (fHat a) *
          gamePayoff (fun i ↦ 1 / ((q i : ℝ) - 1)) (supp a) B := by
    have hbox : ∀ a, starRingEnd ℂ (∑ z ∈ ZB, charProd q a z) =
        (((∏ i ∈ Finset.univ \ B, ((q i : ℝ) - 1)) *
          gamePayoff (fun i ↦ 1 / ((q i : ℝ) - 1)) (supp a) B : ℝ) : ℂ) := fun a ↦ by
      rw [charProd_sum_box q hq a B]
      have hreal_c : (∏ i ∈ Finset.univ \ B, ((q i : ℂ) - 1)) *
          ((gamePayoff (fun i ↦ 1 / ((q i : ℝ) - 1)) (supp a) B : ℝ) : ℂ) =
          (((∏ i ∈ Finset.univ \ B, ((q i : ℝ) - 1)) *
            gamePayoff (fun i ↦ 1 / ((q i : ℝ) - 1)) (supp a) B : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hreal_c, Complex.conj_ofReal]
    simp_rw [hbox, ← Complex.ofReal_mul, Complex.re_sum, Complex.ofReal_re]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  have hprod_pos : 0 < ∏ i ∈ Finset.univ \ B, ((q i : ℝ) - 1) :=
    Finset.prod_pos fun i _ ↦ by
      have hq2 : (2 : ℝ) ≤ q i := by exact_mod_cast hq i
      linarith
  have hsum_nonneg : 0 ≤ ∑ a, Complex.normSq (fHat a) *
      gamePayoff (fun i ↦ 1 / ((q i : ℝ) - 1)) (supp a) B := by
    have h0 : 0 ≤ (∏ i : Fin n, (q i : ℝ)) * ∑ x, ∑ z ∈ ZB, f x * f (x - z) :=
      mul_nonneg hQ_pos.le hZB_nonneg
    have h1 : 0 ≤ (∏ i ∈ Finset.univ \ B, ((q i : ℝ) - 1)) *
        ∑ a, Complex.normSq (fHat a) *
          gamePayoff (fun i ↦ 1 / ((q i : ℝ) - 1)) (supp a) B := by
      linarith
    exact nonneg_of_mul_nonneg_right h1 hprod_pos
  have hfib : ∑ X : Finset (Fin n), σ.w X *
      gamePayoff (fun i ↦ 1 / ((q i : ℝ) - 1)) X B =
      (∑ a, Complex.normSq (fHat a) *
        gamePayoff (fun i ↦ 1 / ((q i : ℝ) - 1)) (supp a) B) / denom := by
    simp only [σ]
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div]
    congr 1
    calc
      ∑ X : Finset (Fin n),
          (∑ a ∈ Finset.univ.filter (fun a ↦ supp a = X), Complex.normSq (fHat a)) *
            gamePayoff (fun i ↦ 1 / ((q i : ℝ) - 1)) X B
          = ∑ X : Finset (Fin n), ∑ a ∈ Finset.univ.filter (fun a ↦ supp a = X),
              Complex.normSq (fHat a) * gamePayoff (fun i ↦ 1 / ((q i : ℝ) - 1)) (supp a) B := by
            refine Finset.sum_congr rfl fun X _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a ha ↦ ?_
            rw [(mem_filter.mp ha).right]
      _ = ∑ a, Complex.normSq (fHat a) *
            gamePayoff (fun i ↦ 1 / ((q i : ℝ) - 1)) (supp a) B :=
          Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ mem_univ _) _
  rw [hfib]
  exact div_nonneg hsum_nonneg hdenom_pos.le

/-- **Lemma 3.1.** If there exists a 1-bit secret sharing scheme for `A` over `ZMod q`
with `q ≥ 2`, then Alice wins `G(A, 1 / (q - 1))`. -/
theorem lemma_3_1 {n q : ℕ} [NeZero q] (hq : 2 ≤ q) {A : AccessStructure n}
    (scheme : SecretSharingScheme A q) :
    AliceWins A (fun _ ↦ 1 / ((q : ℝ) - 1)) := by
  obtain ⟨f, hnz, hrec, hsec⟩ := lemma_2_4_forward scheme
  exact lemma_3_2_general A (fun _ ↦ q) (fun _ ↦ hq) f hnz hrec hsec

/-! ### Theorems 1.2 and 1.1, and Unequal-Shares Inequality (3.3) -/

/-- Bob's uniform `r`-subset strategy wins `G(RAMP_{s, r}^{r+1}, θ₀)` whenever
`θ₀ > (r - s) / (s + 1)`. -/
theorem bob_wins_ramp_succ {s r : ℕ} (hsr : s < r) {θ₀ : ℝ}
    (hθ : ((r : ℝ) - s) / ((s : ℝ) + 1) < θ₀) :
    BobWins (rampAccess s r (r + 1) hsr (Nat.le_succ r)) (fun _ ↦ θ₀) := by
  classical
  let Rsets := (Finset.univ : Finset (Finset (Fin (r + 1)))).filter fun B ↦ #B = r
  have hR_card : #Rsets = r + 1 := by
    have h := Finset.card_powersetCard r (Finset.univ : Finset (Fin (r + 1)))
    have heq : Finset.powersetCard r (Finset.univ : Finset (Fin (r + 1))) = Rsets := by
      ext B; simp [Rsets]
    rw [heq, Finset.card_univ, Fintype.card_fin, Nat.choose_succ_self_right] at h
    exact h
  have hR_pos : (0 : ℝ) < r + 1 := by positivity
  let τ : BobStrategy (rampAccess s r (r + 1) hsr (Nat.le_succ r)) :=
    { w := fun B ↦ if B ∈ Rsets then 1 / ((r : ℝ) + 1) else 0
      nonneg := fun B ↦ by split_ifs <;> positivity
      support_R := fun B hBR ↦ by
        have hnot : B ∉ Rsets := fun hB ↦ hBR (by
          simp only [rampAccess, mem_filter, mem_univ, true_and]
          exact ((mem_filter.mp hB).right).ge)
        simp [hnot]
      sum_eq_one := by
        simp [hR_card, hR_pos.ne'] }
  refine ⟨τ, fun X hXS ↦ ?_⟩
  have hX_gt : s + 1 ≤ #X := by
    simp only [rampAccess, mem_filter, mem_univ, true_and, not_le] at hXS
    exact hXS
  have hsub_count : #(Rsets.filter fun B ↦ X ⊆ B) = r + 1 - #X := by
    have hbij : Rsets.filter (fun B ↦ X ⊆ B) =
        ((Finset.univ \ X).image fun i ↦ Finset.univ.erase i) := by
      ext B
      simp only [mem_filter, Rsets, mem_univ, true_and, mem_image, mem_sdiff]
      constructor
      · rintro ⟨hBr, hXB⟩
        have hcomp : #(Finset.univ \ B) = 1 := by
          have := Finset.card_sdiff_of_subset (subset_univ B)
          rw [Finset.card_univ, Fintype.card_fin, hBr] at this
          omega
        obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcomp
        refine ⟨i, fun hiX ↦ ?_, ?_⟩
        · have hi_mem : i ∈ Finset.univ \ B := hi ▸ mem_singleton_self i
          exact (mem_sdiff.mp hi_mem).right (hXB hiX)
        · ext j
          simp only [mem_erase, mem_univ, and_true]
          have hj : j ∈ Finset.univ \ B ↔ j = i := by
            rw [hi, mem_singleton]
          simp only [mem_sdiff, mem_univ, true_and] at hj
          tauto
      · rintro ⟨i, hiX, rfl⟩
        refine ⟨?_, fun j hj ↦ mem_erase.mpr ⟨fun hji ↦ hiX (hji ▸ hj), mem_univ j⟩⟩
        rw [Finset.card_erase_of_mem (mem_univ i), Finset.card_univ, Fintype.card_fin]
        omega
    rw [hbij, Finset.card_image_of_injective _ (fun i j hij ↦ by
      have hi : i ∉ Finset.univ.erase j := hij ▸ Finset.notMem_erase i _
      exact by_contra fun hne ↦ hi (mem_erase.mpr ⟨hne, mem_univ i⟩))]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hnot_count : #(Rsets.filter fun B ↦ ¬X ⊆ B) = #X := by
    have hpart := Finset.card_filter_add_card_filter_not (s := Rsets) (p := fun B ↦ X ⊆ B)
    rw [hR_card, hsub_count] at hpart
    have hX_le : #X ≤ r + 1 := (Finset.card_le_univ X).trans_eq (Fintype.card_fin (r + 1))
    omega
  have hpay_sub : ∀ B ∈ Rsets, X ⊆ B → gamePayoff (fun _ ↦ θ₀) X B = 1 := fun B _ hXB ↦ by
    simp [gamePayoff, Finset.sdiff_eq_empty_iff_subset.mpr hXB]
  have hpay_not : ∀ B ∈ Rsets, ¬X ⊆ B → gamePayoff (fun _ ↦ θ₀) X B = -θ₀ := fun B hB hnXB ↦ by
    have hBr : #B = r := (mem_filter.mp hB).right
    have hcard1 : #(X \ B) = 1 := by
      have h1 : 1 ≤ #(X \ B) := Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr hnXB)
      have h2 : X \ B ⊆ Finset.univ \ B := Finset.sdiff_subset_sdiff (subset_univ X) Subset.rfl
      have h3 : #(Finset.univ \ B) = 1 := by
        have := Finset.card_sdiff_of_subset (subset_univ B)
        rw [Finset.card_univ, Fintype.card_fin, hBr] at this
        omega
      exact le_antisymm ((Finset.card_le_card h2).trans_eq h3) h1
    simp [gamePayoff, hcard1]
  have hsum_eq : ∑ B : Finset (Fin (r + 1)), τ.w B * gamePayoff (fun _ ↦ θ₀) X B =
      ((r + 1 - #X : ℕ) : ℝ) / ((r : ℝ) + 1) -
        ((#X : ℝ) * θ₀) / ((r : ℝ) + 1) := by
    have h1 : ∑ B, τ.w B * gamePayoff (fun _ ↦ θ₀) X B =
        ∑ B ∈ Rsets, (1 / ((r : ℝ) + 1)) * gamePayoff (fun _ ↦ θ₀) X B := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun B ↦ B ∈ Rsets)]
      have hz : ∑ B ∈ Finset.univ.filter (fun B ↦ B ∉ Rsets),
          τ.w B * gamePayoff (fun _ ↦ θ₀) X B = 0 :=
        Finset.sum_eq_zero fun B hB ↦ by simp [τ, (mem_filter.mp hB).right]
      rw [hz, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.sum_congr rfl fun B hB ↦ by simp [τ, hB]
    rw [h1, ← Finset.mul_sum,
      ← Finset.sum_filter_add_sum_filter_not (s := Rsets) (p := fun B ↦ X ⊆ B)]
    have ha : ∑ B ∈ Rsets.filter (fun B ↦ X ⊆ B), gamePayoff (fun _ ↦ θ₀) X B =
        ((r + 1 - #X : ℕ) : ℝ) := by
      rw [Finset.sum_congr rfl (fun B hB ↦
        hpay_sub B (mem_filter.mp hB).left (mem_filter.mp hB).right)]
      simp [hsub_count]
    have hb : ∑ B ∈ Rsets.filter (fun B ↦ ¬X ⊆ B), gamePayoff (fun _ ↦ θ₀) X B =
        -((#X : ℝ) * θ₀) := by
      rw [Finset.sum_congr rfl (fun B hB ↦
        hpay_not B (mem_filter.mp hB).left (mem_filter.mp hB).right)]
      simp [hnot_count]
    rw [ha, hb]
    ring
  rw [hsum_eq]
  have hX_le : #X ≤ r + 1 := (Finset.card_le_univ X).trans_eq (Fintype.card_fin (r + 1))
  have hcast : ((r + 1 - #X : ℕ) : ℝ) = (r : ℝ) + 1 - (#X : ℝ) := by
    exact_mod_cast (show (r + 1 - #X : ℕ) = r + 1 - #X from rfl)
  have hdiv : ((r + 1 - #X : ℕ) : ℝ) / ((r : ℝ) + 1) - ((#X : ℝ) * θ₀) / ((r : ℝ) + 1) =
      (((r : ℝ) + 1 - (#X : ℝ)) - (#X : ℝ) * θ₀) / ((r : ℝ) + 1) := by
    rw [Nat.cast_sub hX_le]
    push_cast
    ring
  rw [hdiv, div_neg_iff]
  right
  refine ⟨?_, hR_pos⟩
  have hs1 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  have hθ_mul : (r : ℝ) - s < ((s : ℝ) + 1) * θ₀ := by
    linarith [(div_lt_iff₀ hs1).mp hθ]
  have hX_real : (s : ℝ) + 1 ≤ #X := by exact_mod_cast hX_gt
  have hθ_pos : 0 < θ₀ := lt_of_le_of_lt (by
    apply div_nonneg
    · have : (s : ℝ) ≤ r := by exact_mod_cast hsr.le
      linarith
    · positivity) hθ
  nlinarith

/-- Marginalizing a secret sharing scheme from `n` parties to `r + 1 ≤ n` parties
gives a scheme for `RAMP_{s,r}^{r+1}`. -/
noncomputable def restrictRampScheme {s r n q : ℕ} [NeZero q] (hsr : s < r) (hrn : r + 1 ≤ n)
    (scheme : SecretSharingScheme (rampAccess s r n hsr (by omega)) q) :
    SecretSharingScheme (rampAccess s r (r + 1) hsr (Nat.le_succ r)) q :=
  let emb : Fin (r + 1) ↪ Fin n := Fin.castLEEmb hrn
  let ext (y : Fin (r + 1) → ZMod q) (z : Fin n → ZMod q) : Prop :=
    ∀ i : Fin (r + 1), z (emb i) = y i
  { p₀ := fun y ↦ ∑ z ∈ Finset.univ.filter (ext y), scheme.p₀ z
    p₁ := fun y ↦ ∑ z ∈ Finset.univ.filter (ext y), scheme.p₁ z
    p₀_nonneg := fun y ↦ Finset.sum_nonneg fun z _ ↦ scheme.p₀_nonneg z
    p₁_nonneg := fun y ↦ Finset.sum_nonneg fun z _ ↦ scheme.p₁_nonneg z
    p₀_sum := by
      calc
        ∑ y, ∑ z ∈ Finset.univ.filter (ext y), scheme.p₀ z
            = ∑ y, ∑ z ∈ Finset.univ.filter (fun z ↦ (fun w i ↦ w (emb i)) z = y),
                scheme.p₀ z := by
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              congr 1; ext z; simp [ext, funext_iff]
        _ = ∑ z, scheme.p₀ z :=
            Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ mem_univ _) _
        _ = 1 := scheme.p₀_sum
    p₁_sum := by
      calc
        ∑ y, ∑ z ∈ Finset.univ.filter (ext y), scheme.p₁ z
            = ∑ y, ∑ z ∈ Finset.univ.filter (fun z ↦ (fun w i ↦ w (emb i)) z = y),
                scheme.p₁ z := by
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              congr 1; ext z; simp [ext, funext_iff]
        _ = ∑ z, scheme.p₁ z :=
            Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ mem_univ _) _
        _ = 1 := scheme.p₁_sum
    reconstruction := fun R hR y ↦ by
      have hRn : R.map emb ∈ (rampAccess s r n hsr (by omega)).R := by
        simp only [rampAccess, mem_filter, mem_univ, true_and, card_map] at hR ⊢
        exact hR
      let y' : Fin n → ZMod q := fun j ↦
        if h : ∃ i : Fin (r + 1), emb i = j then y h.choose else 0
      have hmarg_eq : ∀ p : (Fin n → ZMod q) → ℝ,
          marginal (fun y ↦ ∑ z ∈ Finset.univ.filter (ext y), p z) R y =
          marginal p (R.map emb) y' := by
        intro p
        simp only [marginal]
        rw [← Finset.sum_biUnion]
        · congr 1
          ext z
          simp only [mem_biUnion, mem_filter, mem_univ, true_and, ext, mem_map]
          constructor
          · rintro ⟨w, hwR, hzw⟩ j ⟨i, hiR, rfl⟩
            have hyw : y' (emb i) = y i := by
              have hex : ∃ i', emb i' = emb i := ⟨i, rfl⟩
              simp only [y', hex, ↓reduceDIte]
              rw [emb.injective hex.choose_spec]
            rw [hyw, hzw i, hwR i hiR]
          · intro hz
            refine ⟨fun i ↦ z (emb i), fun i hiR ↦ ?_, fun _ ↦ rfl⟩
            have hyw : y' (emb i) = y i := by
              have hex : ∃ i', emb i' = emb i := ⟨i, rfl⟩
              simp only [y', hex, ↓reduceDIte]
              rw [emb.injective hex.choose_spec]
            rw [← hyw]
            exact hz (emb i) ⟨i, hiR, rfl⟩
        · intro w₁ _ w₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          apply hne
          ext i
          rw [← (mem_filter.mp hz1).right i, ← (mem_filter.mp hz2).right i]
      rw [hmarg_eq, hmarg_eq]
      exact scheme.reconstruction (R.map emb) hRn y'
    secrecy := fun S hS y ↦ by
      have hSn : S.map emb ∈ (rampAccess s r n hsr (by omega)).S := by
        simp only [rampAccess, mem_filter, mem_univ, true_and, card_map] at hS ⊢
        exact hS
      let y' : Fin n → ZMod q := fun j ↦
        if h : ∃ i : Fin (r + 1), emb i = j then y h.choose else 0
      have hmarg_eq : ∀ p : (Fin n → ZMod q) → ℝ,
          marginal (fun y ↦ ∑ z ∈ Finset.univ.filter (ext y), p z) S y =
          marginal p (S.map emb) y' := by
        intro p
        simp only [marginal]
        rw [← Finset.sum_biUnion]
        · congr 1
          ext z
          simp only [mem_biUnion, mem_filter, mem_univ, true_and, ext, mem_map]
          constructor
          · rintro ⟨w, hwS, hzw⟩ j ⟨i, hiS, rfl⟩
            have hyw : y' (emb i) = y i := by
              have hex : ∃ i', emb i' = emb i := ⟨i, rfl⟩
              simp only [y', hex, ↓reduceDIte]
              rw [emb.injective hex.choose_spec]
            rw [hyw, hzw i, hwS i hiS]
          · intro hz
            refine ⟨fun i ↦ z (emb i), fun i hiS ↦ ?_, fun _ ↦ rfl⟩
            have hyw : y' (emb i) = y i := by
              have hex : ∃ i', emb i' = emb i := ⟨i, rfl⟩
              simp only [y', hex, ↓reduceDIte]
              rw [emb.injective hex.choose_spec]
            rw [← hyw]
            exact hz (emb i) ⟨i, hiS, rfl⟩
        · intro w₁ _ w₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          apply hne
          ext i
          rw [← (mem_filter.mp hz1).right i, ← (mem_filter.mp hz2).right i]
      rw [hmarg_eq, hmarg_eq]
      exact scheme.secrecy (S.map emb) hSn y' }

/-- **Theorem 1.2.** For every `n` and `1 ≤ s < r < n`, any `(s, r, n)`-ramp secret sharing
scheme over `ZMod q` (`q ≥ 2`) requires `q ≥ (r + 1) / (r - s)`, i.e., share size at least
`log₂((r + 1) / (r - s))` bits. -/
theorem thm_1_2 {s r n q : ℕ} [NeZero q] (hq : 2 ≤ q) (hsr : s < r) (hrn : r < n)
    (scheme : SecretSharingScheme (rampAccess s r n hsr hrn.le) q) :
    (r + 1 : ℝ) ≤ ((r : ℝ) - s) * (q : ℝ) := by
  have hA : AliceWins (rampAccess s r (r + 1) hsr (Nat.le_succ r))
      (fun _ ↦ 1 / ((q : ℝ) - 1)) :=
    lemma_3_1 hq (restrictRampScheme hsr hrn scheme)
  by_contra hlt
  push Not at hlt
  have hrs_pos : (0 : ℝ) < (r : ℝ) - s := by
    have : (s : ℝ) < r := by exact_mod_cast hsr
    linarith
  have hq_gt : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hθ : ((r : ℝ) - s) / ((s : ℝ) + 1) < 1 / ((q : ℝ) - 1) := by
    rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < s + 1) (by linarith : (0 : ℝ) < q - 1)]
    nlinarith
  exact not_both_win hA (bob_wins_ramp_succ hsr hθ)

/-- **Theorem 1.1.** For every `n` and `1 < t < n`, any `(t, n)`-threshold secret sharing
scheme over `ZMod q` (`q ≥ 2`) requires `q ≥ t + 1` (share size `≥ log₂(t + 1)` bits). -/
theorem thm_1_1 {t n q : ℕ} [NeZero q] (hq : 2 ≤ q) (ht : 1 < t) (htn : t < n)
    (scheme : SecretSharingScheme (thresholdAccess t n (by omega) htn.le) q) :
    t + 1 ≤ q := by
  have h := thm_1_2 hq (by omega : t - 1 < t) htn scheme
  have ht1 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ t)]; norm_num
  rw [ht1] at h
  have hreal : (t + 1 : ℝ) ≤ q := by linarith
  exact_mod_cast hreal

/-- **Unequal-shares inequality (3.3).** If `AliceWins (THR_{t+1}^t, 1/(q_i - 1))`
(as yielded by `lemma_3_2_general` for an unequal-shares scheme), then
`∑ i : Fin (t + 1), 1 / (q_i : ℝ) ≤ 1`. -/
theorem unequal_shares_ineq {t : ℕ} (ht : 1 ≤ t) (q : Fin (t + 1) → ℕ)
    (hq : ∀ i, 2 ≤ q i)
    (hA : AliceWins (thresholdAccess t (t + 1) ht (Nat.le_succ t))
      (fun i ↦ 1 / ((q i : ℝ) - 1))) :
    ∑ i : Fin (t + 1), 1 / (q i : ℝ) ≤ 1 := by
  by_contra hgt
  push Not at hgt
  let C : ℝ := ∑ i : Fin (t + 1), (1 - 1 / (q i : ℝ))
  have hC_pos : 0 < C := by
    have hlt_sum : (∑ i : Fin (t + 1), 1 / (q i : ℝ)) < t + 1 := by
      have hle : ∑ i : Fin (t + 1), 1 / (q i : ℝ) ≤ ∑ _ : Fin (t + 1), (1 / 2 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ by
          have hq2 : (2 : ℝ) ≤ q i := by exact_mod_cast hq i
          exact one_div_le_one_div_of_le (by norm_num) hq2
      have hsum2 : (∑ _ : Fin (t + 1), (1 / 2 : ℝ)) = ((t : ℝ) + 1) / 2 := by
        simp; ring
      linarith [show (1 : ℝ) ≤ t by exact_mod_cast ht]
    have hC_eq : C = ((t : ℝ) + 1) - ∑ i : Fin (t + 1), 1 / (q i : ℝ) := by
      simp [C, Finset.sum_sub_distrib]
    linarith
  let τ : BobStrategy (thresholdAccess t (t + 1) ht (Nat.le_succ t)) :=
    { w := fun B ↦ if h : ∃ i : Fin (t + 1), B = Finset.univ.erase i
        then (1 - 1 / (q h.choose : ℝ)) / C else 0
      nonneg := fun B ↦ by
        split_ifs with h
        · have hq2 : (2 : ℝ) ≤ q h.choose := by exact_mod_cast hq h.choose
          exact div_nonneg (by linarith [one_div_le_one_div_of_le (by norm_num) hq2]) hC_pos.le
        · exact le_rfl
      support_R := fun B hBR ↦ by
        split_ifs with h
        · exfalso
          obtain ⟨i, rfl⟩ := h
          apply hBR
          simp only [thresholdAccess, rampAccess, mem_filter, mem_univ, true_and,
            Finset.card_erase_of_mem (mem_univ i), Finset.card_univ, Fintype.card_fin]
          omega
        · rfl
      sum_eq_one := by
        have himg : (Finset.univ : Finset (Fin (t + 1))).image
            (fun i ↦ Finset.univ.erase i) =
            Finset.univ.filter (fun B ↦ ∃ i : Fin (t + 1), B = Finset.univ.erase i) := by
          ext B; simp [eq_comm]
        rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
          (p := fun B ↦ ∃ i : Fin (t + 1), B = Finset.univ.erase i)]
        have hz : ∑ B ∈ Finset.univ.filter
            (fun B ↦ ¬∃ i : Fin (t + 1), B = Finset.univ.erase i),
            (if h : ∃ i : Fin (t + 1), B = Finset.univ.erase i
              then (1 - 1 / (q h.choose : ℝ)) / C else 0) = 0 :=
          Finset.sum_eq_zero fun B hB ↦ by simp [(mem_filter.mp hB).right]
        rw [hz, add_zero, ← himg, Finset.sum_image (fun i _ j _ hij ↦ by
          have hi : i ∉ Finset.univ.erase j := hij ▸ Finset.notMem_erase i _
          exact by_contra fun hne ↦ hi (mem_erase.mpr ⟨hne, mem_univ i⟩))]
        have hterm : ∀ i : Fin (t + 1),
            (if h : ∃ j : Fin (t + 1), Finset.univ.erase i = Finset.univ.erase j
              then (1 - 1 / (q h.choose : ℝ)) / C else 0) =
            (1 - 1 / (q i : ℝ)) / C := fun i ↦ by
          have hex : ∃ j : Fin (t + 1), Finset.univ.erase i = Finset.univ.erase j := ⟨i, rfl⟩
          simp only [hex, ↓reduceDIte]
          have hch : hex.choose = i := by
            have hspec := Finset.ext_iff.mp hex.choose_spec hex.choose
            simp only [mem_erase, mem_univ, and_true, ne_eq, not_true_eq_false, iff_false,
              not_not] at hspec
            exact hspec
          rw [hch]
        simp_rw [hterm, ← Finset.sum_div]
        exact div_self hC_pos.ne' }
  refine not_both_win hA ⟨τ, fun X hXS ↦ ?_⟩
  have hX_ge : t ≤ #X := by
    simp only [thresholdAccess, rampAccess, mem_filter, mem_univ, true_and, not_le] at hXS
    omega
  have himg : (Finset.univ : Finset (Fin (t + 1))).image
      (fun i ↦ Finset.univ.erase i) =
      Finset.univ.filter (fun B ↦ ∃ i : Fin (t + 1), B = Finset.univ.erase i) := by
    ext B; simp [eq_comm]
  have hsum_erase :
      ∑ B : Finset (Fin (t + 1)), τ.w B * gamePayoff (fun i ↦ 1 / ((q i : ℝ) - 1)) X B =
      ∑ i : Fin (t + 1), ((1 - 1 / (q i : ℝ)) / C) *
        gamePayoff (fun j ↦ 1 / ((q j : ℝ) - 1)) X (Finset.univ.erase i) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun B ↦ ∃ i : Fin (t + 1), B = Finset.univ.erase i)]
    have hz : ∑ B ∈ Finset.univ.filter
        (fun B ↦ ¬∃ i : Fin (t + 1), B = Finset.univ.erase i),
        τ.w B * gamePayoff (fun i ↦ 1 / ((q i : ℝ) - 1)) X B = 0 :=
      Finset.sum_eq_zero fun B hB ↦ by simp [τ, (mem_filter.mp hB).right]
    rw [hz, add_zero, ← himg, Finset.sum_image (fun i _ j _ hij ↦ by
      have hi : i ∉ Finset.univ.erase j := hij ▸ Finset.notMem_erase i _
      exact by_contra fun hne ↦ hi (mem_erase.mpr ⟨hne, mem_univ i⟩))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hex : ∃ j : Fin (t + 1), Finset.univ.erase i = Finset.univ.erase j := ⟨i, rfl⟩
    have hch : hex.choose = i := by
      have hspec := Finset.ext_iff.mp hex.choose_spec hex.choose
      simp only [mem_erase, mem_univ, and_true, ne_eq, not_true_eq_false, iff_false,
        not_not] at hspec
      exact hspec
    simp only [τ, hex, ↓reduceDIte, hch]
  rw [hsum_erase]
  have hterm : ∀ i : Fin (t + 1),
      ((1 - 1 / (q i : ℝ)) / C) *
        gamePayoff (fun j ↦ 1 / ((q j : ℝ) - 1)) X (Finset.univ.erase i) =
      if i ∈ X then -(1 / (q i : ℝ)) / C else (1 - 1 / (q i : ℝ)) / C := fun i ↦ by
    have hq2 : (2 : ℝ) ≤ q i := by exact_mod_cast hq i
    have hq_pos : (0 : ℝ) < q i := by linarith
    have hq1_ne : (q i : ℝ) - 1 ≠ 0 := by linarith
    by_cases hiX : i ∈ X
    · have hsdiff : X \ Finset.univ.erase i = {i} := by
        ext j; simp only [mem_sdiff, mem_erase, mem_univ, and_true, mem_singleton]
        exact ⟨fun ⟨_, hj⟩ ↦ by_contra fun hne ↦ hj hne, fun h ↦ ⟨h ▸ hiX, not_not.mpr h⟩⟩
      simp only [hiX, ↓reduceIte, gamePayoff, hsdiff, Finset.prod_singleton]
      field_simp
    · have hsdiff : X \ Finset.univ.erase i = ∅ := by
        rw [Finset.sdiff_eq_empty_iff_subset]
        intro j hjX
        exact mem_erase.mpr ⟨fun hji ↦ hiX (hji ▸ hjX), mem_univ j⟩
      simp [hiX, gamePayoff, hsdiff]
  simp_rw [hterm]
  have hsum_val :
      (∑ i : Fin (t + 1),
        if i ∈ X then -(1 / (q i : ℝ)) / C else (1 - 1 / (q i : ℝ)) / C) =
      1 - (#X : ℝ) / C := by
    have h1 : ∀ i : Fin (t + 1),
        (if i ∈ X then -(1 / (q i : ℝ)) / C else (1 - 1 / (q i : ℝ)) / C) =
        ((1 - 1 / (q i : ℝ)) / C) - (if i ∈ X then (1 : ℝ) / C else 0) := fun i ↦ by
      split_ifs <;> ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_div]
    have hsumC : (∑ i : Fin (t + 1), (1 - 1 / (q i : ℝ))) / C = 1 := div_self hC_pos.ne'
    have hsumX : (∑ i : Fin (t + 1), if i ∈ X then (1 : ℝ) / C else 0) = (#X : ℝ) / C := by
      simp
      ring
    rw [hsumC, hsumX]
  rw [hsum_val, sub_lt_zero, one_lt_div hC_pos]
  have hX_real : (t : ℝ) ≤ #X := by exact_mod_cast hX_ge
  have hC_lt : C < t := by
    have hC_eq : C = ((t : ℝ) + 1) - ∑ i : Fin (t + 1), 1 / (q i : ℝ) := by
      simp [C, Finset.sum_sub_distrib]
    linarith
  linarith

end

end Papers.toc_2020_v016a002
