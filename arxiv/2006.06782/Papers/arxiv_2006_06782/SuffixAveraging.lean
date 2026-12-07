/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: You-Lin Chen, Sen Na, Mladen Kolar,
   "Convergence Analysis of Accelerated Stochastic Gradient Descent Under the Growth Condition",
   arXiv:2006.06782, https://arxiv.org/abs/2006.06782, DOI:
   https://doi.org/10.1287/moor.2021.0293. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Papers.arxiv_2006_06782.Recurrence
import Mathlib.Tactic.Positivity

/-!
# Horizon-Free Tail Averaging for Stochastic Optimization Recurrences

Horizon-free two-phase stepsize schedule and tail-averaging weights (`Proposition 5.1`, Eq. (5.4))
for scalar descent-and-noise recurrences
`e (k + 1) ≤ (1 - γ₁ * r k) * e k - γ₂ * r k * s k + γ₃ * (r k) ^ 2`.

In Phase 1 (`α * k < γ₄`), the schedule uses the constant stepsize `r_k = 1 / γ₄` and places all
weight on the current iterate (`w_{k,t} = 1` for `t = k`, `0` otherwise). In Phase 2
(`α * k ≥ γ₄`), it uses the diminishing stepsize `r_k = 1 / (γ₁ * k)` and averages uniformly over
all Phase-2 iterates (`α * t ≥ γ₄`). Neither `r_k` nor `w_{k,t}` depends on a preset horizon `K`.

## Main declarations

- **Schedule & weights**: `horizonFreeStep`, `horizonFreeWeight`, `horizonFreeWeightSum`,
  `horizonFreeStep_pos`, `horizonFreeStep_le_inv`, `mul_horizonFreeStep_le_one`,
  `horizonFreeWeight_nonneg`, `horizonFreeWeightSum_pos`,
  `exists_alpha_gt_gamma1_violates_step_cap`.
- **Proposition 5.1 (Horizon-free tail averaging)**: `horizonFree_averaging_nonasymptotic`,
  `horizonFree_averaging_bound` (exact `O(exp(-γ₁ k / γ₄) + γ₃ log k / k)` for all `k ≥ 1`),
  and `horizonFree_averaging_noiseless` (`α = 0, γ₃ = 0`).

## Source correspondence

Read against `main.tex` (`arXiv:2006.06782v4`):

- Section 5, eq. (5.2)–(5.12), Proposition 5.1: `horizonFreeStep`, `horizonFreeWeight`,
  `horizonFreeWeightSum`, `horizonFree_averaging_nonasymptotic`, `horizonFree_averaging_bound`,
  `horizonFree_averaging_noiseless`.
-/

public section

noncomputable section

namespace Papers.arxiv_2006_06782

private lemma inv_add_one_le_log_sub_log {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) ≤ Real.log (x + 1) - Real.log x := by
  have hx1 : 0 < x + 1 := by linarith
  have hexp : x / (x + 1) ≤ Real.exp (-(1 / (x + 1))) := by
    have hid : x / (x + 1) = -(1 / (x + 1)) + 1 := by field_simp; ring
    linarith [Real.add_one_le_exp (-(1 / (x + 1)))]
  have hlog := Real.log_le_log (div_pos hx hx1) hexp
  rw [Real.log_div hx.ne' hx1.ne', Real.log_exp] at hlog
  linarith

private lemma sum_Icc_succ_sub (F : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b + 1) :
    ∑ k ∈ Finset.Icc a b, (F (k + 1) - F k) = F (b + 1) - F a := by
  simpa [sub_eq_add_neg, add_comm] using sum_Icc_sub_succ (fun k ↦ -F k) a b hab

/-- Classical harmonic upper bound `∑ t ∈ Finset.Icc 1 k, 1 / (t : ℝ) ≤ 1 + Real.log k`
valid for all `1 ≤ k`. -/
theorem sum_inv_Icc_le_one_add_log {k : ℕ} (hk : 1 ≤ k) :
    ∑ t ∈ Finset.Icc 1 k, (1 : ℝ) / (t : ℝ) ≤ 1 + Real.log (k : ℝ) := by
  cases k with
  | zero => omega
  | succ n =>
    cases n with
    | zero => simp
    | succ m =>
      have hsplit : ∑ t ∈ Finset.Icc 1 (m + 2), (1 : ℝ) / (t : ℝ) =
          1 + ∑ j ∈ Finset.Icc 1 (m + 1), (1 : ℝ) / ((j : ℝ) + 1) := by
        have h1 : Finset.Icc 1 (m + 2) = insert 1 (Finset.Icc 2 (m + 2)) := by
          ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [h1, Finset.sum_insert (by simp)]
        simp only [Nat.cast_one, div_one]
        congr 1
        refine Finset.sum_bij (fun t _ ↦ t - 1) ?_ ?_ ?_ ?_
        · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
        · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
        · intro j hj
          refine ⟨j + 1, ?_, by omega⟩
          simp only [Finset.mem_Icc] at hj ⊢; omega
        · intro t ht
          have ht1 : 1 ≤ t := by simp only [Finset.mem_Icc] at ht; omega
          have hcast : ((t - 1 : ℕ) : ℝ) + 1 = (t : ℝ) := by
            rw [Nat.cast_sub ht1]; norm_num
          rw [hcast]
      rw [hsplit]
      let G : ℕ → ℝ := fun j ↦ Real.log (j : ℝ)
      have hterm : ∀ j ∈ Finset.Icc 1 (m + 1),
          (1 : ℝ) / ((j : ℝ) + 1) ≤ G (j + 1) - G j := fun j hj ↦ by
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
        dsimp only [G]
        push_cast
        exact inv_add_one_le_log_sub_log hjpos
      have hsum := Finset.sum_le_sum hterm
      rw [sum_Icc_succ_sub G 1 (m + 1) (by omega)] at hsum
      dsimp only [G] at hsum
      rw [Nat.cast_one, Real.log_one, sub_zero] at hsum
      have hcast : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) := by norm_cast
      rw [hcast] at hsum
      linarith

/-! ### Section 1: Horizon-Free Schedule and Tail-Averaging Weights (Eq. (5.4)) -/

/-- Horizon-free stepsize `r_k` (`Eq. (5.4)`): `1 / γ₄` while
`α * k < γ₄`, and `1 / (γ₁ * k)` once `α * k ≥ γ₄`. -/
@[expose] def horizonFreeStep (α γ₁ γ₄ : ℝ) (k : ℕ) : ℝ :=
  if α * (k : ℝ) < γ₄ then 1 / γ₄ else 1 / (γ₁ * (k : ℝ))

theorem horizonFreeStep_def (α γ₁ γ₄ : ℝ) (k : ℕ) :
    horizonFreeStep α γ₁ γ₄ k =
      if α * (k : ℝ) < γ₄ then 1 / γ₄ else 1 / (γ₁ * (k : ℝ)) :=
  rfl

@[simp, grind =]
theorem horizonFreeStep_of_lt {α γ₁ γ₄ : ℝ} {k : ℕ} (hk : α * (k : ℝ) < γ₄) :
    horizonFreeStep α γ₁ γ₄ k = 1 / γ₄ := by
  simp [horizonFreeStep, hk]

@[simp, grind =]
theorem horizonFreeStep_of_ge {α γ₁ γ₄ : ℝ} {k : ℕ} (hk : γ₄ ≤ α * (k : ℝ)) :
    horizonFreeStep α γ₁ γ₄ k = 1 / (γ₁ * (k : ℝ)) := by
  simp [horizonFreeStep, not_lt.mpr hk]

/-- Strict positivity of `horizonFreeStep α γ₁ γ₄ k` for `0 < γ₁`, `0 < γ₄`, and `1 ≤ k`. -/
theorem horizonFreeStep_pos {α γ₁ γ₄ : ℝ} (hγ₁ : 0 < γ₁) (hγ₄ : 0 < γ₄) {k : ℕ} (hk : 1 ≤ k) :
    0 < horizonFreeStep α γ₁ γ₄ k := by
  rw [horizonFreeStep_def]
  split_ifs
  · exact one_div_pos.mpr hγ₄
  · have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    exact one_div_pos.mpr (mul_pos hγ₁ hkpos)

/-- Step-cap bound `horizonFreeStep α γ₁ γ₄ k ≤ 1 / γ₄` whenever `0 ≤ α ≤ γ₁` and `0 < γ₄`. -/
theorem horizonFreeStep_le_inv {α γ₁ γ₄ : ℝ} (hαγ₁ : α ≤ γ₁) (hγ₄ : 0 < γ₄) (k : ℕ) :
    horizonFreeStep α γ₁ γ₄ k ≤ 1 / γ₄ := by
  rw [horizonFreeStep_def]
  split_ifs with hlt
  · exact le_rfl
  · have hge : γ₄ ≤ α * (k : ℝ) := not_lt.mp hlt
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hγ₄_le : γ₄ ≤ γ₁ * (k : ℝ) := hge.trans (mul_le_mul_of_nonneg_right hαγ₁ hk_nn)
    exact one_div_le_one_div_of_le hγ₄ hγ₄_le

/-- Contraction bound `γ₁ * horizonFreeStep α γ₁ γ₄ k ≤ 1` for `α ≤ γ₁ ≤ γ₄` and `0 < γ₁`. -/
theorem mul_horizonFreeStep_le_one {α γ₁ γ₄ : ℝ} (hαγ₁ : α ≤ γ₁) (hγ₁ : 0 < γ₁)
    (hγ₁₄ : γ₁ ≤ γ₄) (k : ℕ) :
    γ₁ * horizonFreeStep α γ₁ γ₄ k ≤ 1 := by
  have hγ₄ : 0 < γ₄ := hγ₁.trans_le hγ₁₄
  calc
    γ₁ * horizonFreeStep α γ₁ γ₄ k ≤ γ₁ * (1 / γ₄) :=
      mul_le_mul_of_nonneg_left (horizonFreeStep_le_inv hαγ₁ hγ₄ k) hγ₁.le
    _ = γ₁ / γ₄ := mul_one_div γ₁ γ₄
    _ ≤ 1 := (div_le_one hγ₄).mpr hγ₁₄

/-- Boundary witness showing that if `α > γ₁`, the horizon-free schedule Eq. (5.4) can exceed the
standing stepsize cap `1 / γ₄` of Eq. (5.2) at the phase transition (`γ₁ = 1 / 2`, `γ₄ = 2`,
`α = 1`, `k = 2` gives `r_2 = 1 > 1 / 2 = 1 / γ₄`). Thus `α ≤ γ₁` (for example the paper's natural
choice `α = γ₁`) is needed for `r_k ≤ 1 / γ₄` to hold for all `k ≥ 1`. -/
theorem exists_alpha_gt_gamma1_violates_step_cap :
    ∃ (α γ₁ γ₄ : ℝ) (k : ℕ),
      0 < γ₁ ∧ γ₁ ≤ γ₄ ∧ γ₁ < α ∧ 1 ≤ k ∧ 1 / γ₄ < horizonFreeStep α γ₁ γ₄ k := by
  refine ⟨1, 1 / 2, 2, 2, by norm_num, by norm_num, by norm_num, by omega, ?_⟩
  rw [horizonFreeStep_of_ge (by norm_num)]
  norm_num

/-- Horizon-free tail-averaging weight `w_{k, t}` (`Eq. (5.4)`):
- if `α * k < γ₄` (Phase 1): `1` at `t = k` and `0` for `t ≠ k`;
- if `α * k ≥ γ₄` (Phase 2): `1` when `α * t ≥ γ₄` and `0` when `α * t < γ₄`. -/
@[expose] def horizonFreeWeight (α γ₄ : ℝ) (k t : ℕ) : ℝ :=
  if α * (k : ℝ) < γ₄ then
    if t = k then 1 else 0
  else
    if α * (t : ℝ) < γ₄ then 0 else 1

theorem horizonFreeWeight_def (α γ₄ : ℝ) (k t : ℕ) :
    horizonFreeWeight α γ₄ k t =
      if α * (k : ℝ) < γ₄ then (if t = k then 1 else 0)
      else (if α * (t : ℝ) < γ₄ then 0 else 1) :=
  rfl

@[simp, grind =]
theorem horizonFreeWeight_phase1_eq {α γ₄ : ℝ} {k : ℕ} (hk : α * (k : ℝ) < γ₄) :
    horizonFreeWeight α γ₄ k k = 1 := by
  simp [horizonFreeWeight, hk]

@[simp, grind =]
theorem horizonFreeWeight_phase1_ne {α γ₄ : ℝ} {k t : ℕ} (hk : α * (k : ℝ) < γ₄) (hne : t ≠ k) :
    horizonFreeWeight α γ₄ k t = 0 := by
  simp [horizonFreeWeight, hk, hne]

@[simp, grind =]
theorem horizonFreeWeight_phase2_lt {α γ₄ : ℝ} {k t : ℕ} (hk : γ₄ ≤ α * (k : ℝ))
    (ht : α * (t : ℝ) < γ₄) :
    horizonFreeWeight α γ₄ k t = 0 := by
  simp [horizonFreeWeight, not_lt.mpr hk, ht]

@[simp, grind =]
theorem horizonFreeWeight_phase2_ge {α γ₄ : ℝ} {k t : ℕ} (hk : γ₄ ≤ α * (k : ℝ))
    (ht : γ₄ ≤ α * (t : ℝ)) :
    horizonFreeWeight α γ₄ k t = 1 := by
  simp [horizonFreeWeight, not_lt.mpr hk, not_lt.mpr ht]

/-- Non-negativity of `horizonFreeWeight α γ₄ k t` for all arguments. -/
theorem horizonFreeWeight_nonneg (α γ₄ : ℝ) (k t : ℕ) :
    0 ≤ horizonFreeWeight α γ₄ k t := by
  rw [horizonFreeWeight_def]
  split_ifs <;> norm_num

/-- Cumulative tail-averaging weight `W_k = ∑ t ∈ Finset.Icc 1 k, horizonFreeWeight α γ₄ k t`. -/
@[expose] def horizonFreeWeightSum (α γ₄ : ℝ) (k : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 k, horizonFreeWeight α γ₄ k t

theorem horizonFreeWeightSum_def (α γ₄ : ℝ) (k : ℕ) :
    horizonFreeWeightSum α γ₄ k = ∑ t ∈ Finset.Icc 1 k, horizonFreeWeight α γ₄ k t :=
  rfl

/-- In Phase 1 (`α * k < γ₄`), `W_k = 1` for every `k ≥ 1`. -/
theorem horizonFreeWeightSum_phase1 {α γ₄ : ℝ} {k : ℕ} (hk1 : 1 ≤ k) (hk : α * (k : ℝ) < γ₄) :
    horizonFreeWeightSum α γ₄ k = 1 := by
  rw [horizonFreeWeightSum_def, Finset.sum_eq_single k]
  · exact horizonFreeWeight_phase1_eq hk
  · intro t _ hne; exact horizonFreeWeight_phase1_ne hk hne
  · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨hk1, le_rfl⟩) hnot

/-- In Phase 1 (`α * k < γ₄`), the weighted sum collapses to `s k`. -/
theorem sum_horizonFreeWeight_phase1 {α γ₄ : ℝ} {k : ℕ} (hk1 : 1 ≤ k) (hk : α * (k : ℝ) < γ₄)
    (s : ℕ → ℝ) :
    ∑ t ∈ Finset.Icc 1 k, horizonFreeWeight α γ₄ k t * s t = s k := by
  rw [Finset.sum_eq_single k]
  · rw [horizonFreeWeight_phase1_eq hk, one_mul]
  · intro t _ hne; rw [horizonFreeWeight_phase1_ne hk hne, zero_mul]
  · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨hk1, le_rfl⟩) hnot

private lemma mul_lt_iff_lt_ceil {α γ₄ : ℝ} (hα : 0 < α) (t : ℕ) :
    α * (t : ℝ) < γ₄ ↔ t < Nat.ceil (γ₄ / α) := by
  rw [Nat.lt_ceil, lt_div_iff₀' hα]

private lemma ge_mul_iff_ceil_le {α γ₄ : ℝ} (hα : 0 < α) (t : ℕ) :
    γ₄ ≤ α * (t : ℝ) ↔ Nat.ceil (γ₄ / α) ≤ t := by
  rw [← not_lt, mul_lt_iff_lt_ceil hα t, not_lt]

/-- In Phase 2 (`α * k ≥ γ₄`, `α > 0`, `γ₄ > 0`), letting `k₀ = ⌈γ₄ / α⌉`, the weighted sum equals
`∑ t ∈ Finset.Icc k₀ k, s t`. -/
theorem sum_horizonFreeWeight_phase2 {α γ₄ : ℝ} (hα : 0 < α) (hγ₄ : 0 < γ₄) {k : ℕ}
    (hk : γ₄ ≤ α * (k : ℝ)) (s : ℕ → ℝ) :
    ∑ t ∈ Finset.Icc 1 k, horizonFreeWeight α γ₄ k t * s t =
      ∑ t ∈ Finset.Icc (Nat.ceil (γ₄ / α)) k, s t := by
  set k₀ := Nat.ceil (γ₄ / α)
  have hk₀_pos : 1 ≤ k₀ := Nat.ceil_pos.mpr (div_pos hγ₄ hα)
  have hk₀_le : k₀ ≤ k := (ge_mul_iff_ceil_le hα k).mp hk
  have hsub : Finset.Icc k₀ k ⊆ Finset.Icc 1 k := Finset.Icc_subset_Icc_left hk₀_pos
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht_ge : γ₄ ≤ α * (t : ℝ) := (ge_mul_iff_ceil_le hα t).mpr (Finset.mem_Icc.mp ht).1
    rw [horizonFreeWeight_phase2_ge hk ht_ge, one_mul]
  · intro t ht hnot
    have htk : t ≤ k := (Finset.mem_Icc.mp ht).2
    have ht_lt : t < k₀ := by
      by_contra hge
      exact hnot (Finset.mem_Icc.mpr ⟨not_lt.mp hge, htk⟩)
    rw [horizonFreeWeight_phase2_lt hk ((mul_lt_iff_lt_ceil hα t).mpr ht_lt), zero_mul]

/-- In Phase 2 (`α * k ≥ γ₄`, `α > 0`, `γ₄ > 0`), `W_k = k - ⌈γ₄ / α⌉ + 1`. -/
theorem horizonFreeWeightSum_phase2 {α γ₄ : ℝ} (hα : 0 < α) (hγ₄ : 0 < γ₄) {k : ℕ}
    (hk : γ₄ ≤ α * (k : ℝ)) :
    horizonFreeWeightSum α γ₄ k = ((k - Nat.ceil (γ₄ / α) + 1 : ℕ) : ℝ) := by
  have hsum := sum_horizonFreeWeight_phase2 hα hγ₄ hk (fun _ ↦ 1)
  simp only [mul_one] at hsum
  rw [horizonFreeWeightSum_def, hsum, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  congr 1
  have hk₀_le : Nat.ceil (γ₄ / α) ≤ k := (ge_mul_iff_ceil_le hα k).mp hk
  omega

/-- Strict positivity of `horizonFreeWeightSum α γ₄ k` for all `α ≥ 0`, `γ₄ > 0`, and `k ≥ 1`. -/
theorem horizonFreeWeightSum_pos {α γ₄ : ℝ} (hα : 0 ≤ α) (hγ₄ : 0 < γ₄) {k : ℕ} (hk : 1 ≤ k) :
    0 < horizonFreeWeightSum α γ₄ k := by
  by_cases hlt : α * (k : ℝ) < γ₄
  · rw [horizonFreeWeightSum_phase1 hk hlt]; exact zero_lt_one
  · have hge : γ₄ ≤ α * (k : ℝ) := not_lt.mp hlt
    have hαpos : 0 < α := by
      rcases hα.eq_or_lt with rfl | hpos
      · simp at hge; linarith
      · exact hpos
    rw [horizonFreeWeightSum_phase2 hαpos hγ₄ hge]
    exact Nat.cast_pos.mpr (by omega)

/-! ### Section 2: Proposition 5.1 (Horizon-Free Tail-Averaging Convergence) -/

/-- **Proposition 5.1 (`main.tex` lines 1228–1233, Explicit Non-Asymptotic Two-Phase Bound,
eqs. (5.9) & (5.12))**:
for any `α > 0`, `0 < γ₁ ≤ γ₄`, `γ₂ > 0`, `γ₃ ≥ 0`, and non-negative sequences `e, s` obeying
eq. (5.2) under `r_k = horizonFreeStep α γ₁ γ₄ k`, letting `k₀ = ⌈γ₄ / α⌉`:
- **Phase 1 (`α * k < γ₄`)**:
  `(1 / W_k) ∑ w_{k,t} s_t ≤ (γ₄ / γ₂) * e 1 * exp(-γ₁ k / γ₄) + γ₄ * γ₃ / (γ₁ * γ₂ * α * k)`;
- **Phase 2 (`α * k ≥ γ₄`)**:
  `(1 / W_k) ∑ w_{k,t} s_t ≤ (1 / (γ₂ * (k - k₀ + 1))) *
    ((γ₁ * γ₄ / α) * (e 1 * exp(-γ₁ * (k₀ - 1) / γ₄) + γ₃ / (γ₁ * γ₄)) +
      (γ₃ / γ₁) * (1 + log k))`.

Notice this requires NO integrality assumption on `γ₄ / α`. -/
theorem horizonFree_averaging_nonasymptotic {e s : ℕ → ℝ} {α γ₁ γ₂ γ₃ γ₄ : ℝ}
    (hα : 0 < α) (hγ₁ : 0 < γ₁) (hγ₁₄ : γ₁ ≤ γ₄) (hγ₂ : 0 < γ₂) (hγ₃ : 0 ≤ γ₃)
    (he : ∀ k ≥ 1, 0 ≤ e k) (hs : ∀ k ≥ 1, 0 ≤ s k)
    (hstep : ∀ k ≥ 1,
      e (k + 1) ≤ (1 - γ₁ * horizonFreeStep α γ₁ γ₄ k) * e k -
        γ₂ * horizonFreeStep α γ₁ γ₄ k * s k + γ₃ * (horizonFreeStep α γ₁ γ₄ k) ^ 2) :
    let k₀ := Nat.ceil (γ₄ / α)
    (∀ (k : ℕ), 1 ≤ k → α * (k : ℝ) < γ₄ →
      (1 / horizonFreeWeightSum α γ₄ k) *
          ∑ t ∈ Finset.Icc 1 k, horizonFreeWeight α γ₄ k t * s t ≤
        (γ₄ / γ₂) * e 1 * Real.exp (-γ₁ * (k : ℝ) / γ₄) +
          γ₄ * γ₃ / (γ₁ * γ₂ * α * (k : ℝ))) ∧
    (∀ (k : ℕ), 1 ≤ k → γ₄ ≤ α * (k : ℝ) →
      (1 / horizonFreeWeightSum α γ₄ k) *
          ∑ t ∈ Finset.Icc 1 k, horizonFreeWeight α γ₄ k t * s t ≤
        (1 / (γ₂ * ((k - k₀ + 1 : ℕ) : ℝ))) *
          ((γ₁ * γ₄ / α) *
              (e 1 * Real.exp (-γ₁ * ((k₀ - 1 : ℕ) : ℝ) / γ₄) + γ₃ / (γ₁ * γ₄)) +
            (γ₃ / γ₁) * (1 + Real.log (k : ℝ)))) := by
  intro k₀
  have hγ₄ : 0 < γ₄ := hγ₁.trans_le hγ₁₄
  have hk₀_pos : 1 ≤ k₀ := Nat.ceil_pos.mpr (div_pos hγ₄ hα)
  have hq1 : γ₁ / γ₄ ≤ 1 := (div_le_one hγ₄).mpr hγ₁₄
  have h1mq_nn : 0 ≤ 1 - γ₁ / γ₄ := sub_nonneg.mpr hq1
  -- Phase 1 unrolling helper: valid for any `m` with `m < k₀` (so `1 ≤ j ≤ m` is in Phase 1).
  have hphase1_e : ∀ m : ℕ, m < k₀ →
      e (m + 1) ≤ (1 - γ₁ / γ₄) ^ m * e 1 + γ₃ / (γ₁ * γ₄) := by
    intro m hm
    have hrec1 : ∀ j ∈ Finset.Icc 1 m, e (j + 1) ≤ (1 - γ₁ / γ₄) * e j + γ₃ * (1 / γ₄) ^ 2 := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
      have hjlt : α * (j : ℝ) < γ₄ := (mul_lt_iff_lt_ceil hα j).mpr (by omega)
      have hraw := hstep j hj1
      rw [horizonFreeStep_of_lt hjlt] at hraw
      have hsub_nn : 0 ≤ γ₂ * (1 / γ₄) * s j := by positivity [hs j hj1]
      rw [show γ₁ * (1 / γ₄) = γ₁ / γ₄ by ring] at hraw
      linarith
    have hun := rec_const_rate_bound_one (div_pos hγ₁ hγ₄) hq1 (by positivity) hrec1
    have hnoise : γ₃ * (1 / γ₄) ^ 2 / (γ₁ / γ₄) = γ₃ / (γ₁ * γ₄) := by
      field_simp [hγ₁.ne', hγ₄.ne']
    rwa [hnoise] at hun
  refine ⟨fun k hk1 hk_lt ↦ ?_, fun k hk1 hk_ge ↦ ?_⟩
  · -- Phase 1 (`α * k < γ₄`)
    have hk_lt_k₀ : k < k₀ := (mul_lt_iff_lt_ceil hα k).mp hk_lt
    rw [horizonFreeWeightSum_phase1 hk1 hk_lt, one_div_one, one_mul,
      sum_horizonFreeWeight_phase1 hk1 hk_lt]
    have hraw := hstep k hk1
    rw [horizonFreeStep_of_lt hk_lt, show γ₁ * (1 / γ₄) = γ₁ / γ₄ by ring] at hraw
    have hek1_nn : 0 ≤ e (k + 1) := he (k + 1) (by omega)
    have hek := hphase1_e (k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at hek
    have hmul := mul_le_mul_of_nonneg_left hek h1mq_nn
    have hpow : (1 - γ₁ / γ₄) * (1 - γ₁ / γ₄) ^ (k - 1) = (1 - γ₁ / γ₄) ^ k := by
      rw [← pow_succ', show k - 1 + 1 = k by omega]
    have hnoise_id : (1 - γ₁ / γ₄) * (γ₃ / (γ₁ * γ₄)) + γ₃ * (1 / γ₄) ^ 2 = γ₃ / (γ₁ * γ₄) := by
      field_simp [hγ₁.ne', hγ₄.ne']; ring
    have hexp : (1 - γ₁ / γ₄) ^ k ≤ Real.exp (-γ₁ * (k : ℝ) / γ₄) := by
      simpa only [show -(γ₁ / γ₄) * (k : ℝ) = -γ₁ * (k : ℝ) / γ₄ by ring] using
        pow_one_sub_le_exp_neg_mul hq1 k
    have hexp_e1 : (1 - γ₁ / γ₄) ^ k * e 1 ≤ e 1 * Real.exp (-γ₁ * (k : ℝ) / γ₄) := by
      have := mul_le_mul_of_nonneg_right hexp (he 1 le_rfl)
      linarith
    have hstep_comb : γ₂ * (1 / γ₄) * s k ≤
        e 1 * Real.exp (-γ₁ * (k : ℝ) / γ₄) + γ₃ / (γ₁ * γ₄) := by
      have h1 : (1 - γ₁ / γ₄) * e k + γ₃ * (1 / γ₄) ^ 2 ≤
          (1 - γ₁ / γ₄) ^ k * e 1 + γ₃ / (γ₁ * γ₄) := by
        rw [mul_add, ← mul_assoc, hpow] at hmul
        linarith
      linarith
    have hγ₄_div : γ₃ / (γ₁ * γ₄) ≤ γ₃ / (γ₁ * α * (k : ℝ)) := by
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : γ₁ * α * (k : ℝ) ≤ γ₁ * γ₄ := by
        have := mul_le_mul_of_nonneg_left hk_lt.le hγ₁.le
        linarith
      exact div_le_div_of_nonneg_left hγ₃ (by positivity) h1
    have hstep_comb' : γ₂ * (1 / γ₄) * s k ≤
        e 1 * Real.exp (-γ₁ * (k : ℝ) / γ₄) + γ₃ / (γ₁ * α * (k : ℝ)) := by linarith
    have hsk := mul_le_mul_of_nonneg_left hstep_comb' (div_nonneg hγ₄.le hγ₂.le)
    have hlhs : (γ₄ / γ₂) * (γ₂ * (1 / γ₄) * s k) = s k := by field_simp [hγ₂.ne', hγ₄.ne']
    have hrhs : (γ₄ / γ₂) * (e 1 * Real.exp (-γ₁ * (k : ℝ) / γ₄) + γ₃ / (γ₁ * α * (k : ℝ))) =
        (γ₄ / γ₂) * e 1 * Real.exp (-γ₁ * (k : ℝ) / γ₄) +
          γ₄ * γ₃ / (γ₁ * γ₂ * α * (k : ℝ)) := by
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      field_simp [hγ₁.ne', hγ₂.ne', hγ₄.ne', hα.ne', hkpos.ne']
    linarith
  · -- Phase 2 (`γ₄ ≤ α * k`)
    have hk₀_le : k₀ ≤ k := (ge_mul_iff_ceil_le hα k).mp hk_ge
    rw [horizonFreeWeightSum_phase2 hα hγ₄ hk_ge, sum_horizonFreeWeight_phase2 hα hγ₄ hk_ge]
    let F : ℕ → ℝ := fun t ↦ γ₁ * ((t : ℝ) - 1) * e t
    have hphase2_step : ∀ t ∈ Finset.Icc k₀ k,
        γ₂ * s t ≤ (F t - F (t + 1)) + (γ₃ / γ₁) * (1 / (t : ℝ)) := by
      intro t ht
      have ht_ge_k₀ : k₀ ≤ t := (Finset.mem_Icc.mp ht).1
      have ht1 : 1 ≤ t := hk₀_pos.trans ht_ge_k₀
      have ht_ge : γ₄ ≤ α * (t : ℝ) := (ge_mul_iff_ceil_le hα t).mpr ht_ge_k₀
      have hraw := hstep t ht1
      rw [horizonFreeStep_of_ge ht_ge] at hraw
      have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
      have hden_pos : 0 < γ₁ * (t : ℝ) := mul_pos hγ₁ htpos
      have hmul := mul_le_mul_of_nonneg_left hraw hden_pos.le
      have hFt : γ₁ * (t : ℝ) * ((1 - γ₁ * (1 / (γ₁ * (t : ℝ)))) * e t) = F t := by
        dsimp only [F]; field_simp [hγ₁.ne', htpos.ne']
      have hFt1 : γ₁ * (t : ℝ) * e (t + 1) = F (t + 1) := by
        dsimp only [F]; push_cast; ring
      have hst : γ₁ * (t : ℝ) * (γ₂ * (1 / (γ₁ * (t : ℝ))) * s t) = γ₂ * s t := by
        field_simp [hγ₁.ne', htpos.ne']
      have hnt : γ₁ * (t : ℝ) * (γ₃ * (1 / (γ₁ * (t : ℝ))) ^ 2) = (γ₃ / γ₁) * (1 / (t : ℝ)) := by
        field_simp [hγ₁.ne', htpos.ne']
      linarith
    have hsum := Finset.sum_le_sum hphase2_step
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_Icc_sub_succ F k₀ k (by omega)] at hsum
    have hFk1_nn : 0 ≤ F (k + 1) := by
      dsimp only [F]; push_cast
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hek1_nn : 0 ≤ e (k + 1) := he (k + 1) (by omega)
      have : ((k : ℝ) + 1 - 1) = (k : ℝ) := by ring
      rw [this]; positivity
    have hharm : ∑ t ∈ Finset.Icc k₀ k, (1 : ℝ) / (t : ℝ) ≤ 1 + Real.log (k : ℝ) := by
      have hsub : Finset.Icc k₀ k ⊆ Finset.Icc 1 k := Finset.Icc_subset_Icc_left hk₀_pos
      have hmono : ∑ t ∈ Finset.Icc k₀ k, (1 : ℝ) / (t : ℝ) ≤
          ∑ t ∈ Finset.Icc 1 k, (1 : ℝ) / (t : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ ↦ by positivity
      exact hmono.trans (sum_inv_Icc_le_one_add_log hk1)
    have he_k₀ : e k₀ ≤
        e 1 * Real.exp (-γ₁ * ((k₀ - 1 : ℕ) : ℝ) / γ₄) + γ₃ / (γ₁ * γ₄) := by
      have hraw := hphase1_e (k₀ - 1) (by omega)
      rw [show k₀ - 1 + 1 = k₀ by omega] at hraw
      have hexp : (1 - γ₁ / γ₄) ^ (k₀ - 1) ≤ Real.exp (-γ₁ * ((k₀ - 1 : ℕ) : ℝ) / γ₄) := by
        simpa only [show -(γ₁ / γ₄) * ((k₀ - 1 : ℕ) : ℝ) = -γ₁ * ((k₀ - 1 : ℕ) : ℝ) / γ₄ by ring]
          using pow_one_sub_le_exp_neg_mul hq1 (k₀ - 1)
      have := mul_le_mul_of_nonneg_right hexp (he 1 le_rfl)
      linarith
    have hk₀m1_lt : ((k₀ - 1 : ℕ) : ℝ) < γ₄ / α := by
      have hlt : α * ((k₀ - 1 : ℕ) : ℝ) < γ₄ := (mul_lt_iff_lt_ceil hα (k₀ - 1)).mpr (by omega)
      rwa [lt_div_iff₀' hα]
    have hFk₀_le : F k₀ ≤ (γ₁ * γ₄ / α) *
        (e 1 * Real.exp (-γ₁ * ((k₀ - 1 : ℕ) : ℝ) / γ₄) + γ₃ / (γ₁ * γ₄)) := by
      have hcast : ((k₀ : ℝ) - 1) = ((k₀ - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hk₀_pos]; norm_num
      have hek₀_nn : 0 ≤ e k₀ := he k₀ hk₀_pos
      have h1 : F k₀ ≤ (γ₁ * γ₄ / α) * e k₀ := by
        dsimp only [F]; rw [hcast]
        have hcoef : γ₁ * ((k₀ - 1 : ℕ) : ℝ) ≤ γ₁ * γ₄ / α := by
          have := mul_le_mul_of_nonneg_left hk₀m1_lt.le hγ₁.le
          linarith [show γ₁ * (γ₄ / α) = γ₁ * γ₄ / α by ring]
        exact mul_le_mul_of_nonneg_right hcoef hek₀_nn
      exact h1.trans (mul_le_mul_of_nonneg_left he_k₀ (by positivity))
    have hcomb : γ₂ * ∑ t ∈ Finset.Icc k₀ k, s t ≤
        (γ₁ * γ₄ / α) *
          (e 1 * Real.exp (-γ₁ * ((k₀ - 1 : ℕ) : ℝ) / γ₄) + γ₃ / (γ₁ * γ₄)) +
        (γ₃ / γ₁) * (1 + Real.log (k : ℝ)) := by
      have hch := mul_le_mul_of_nonneg_left hharm (div_nonneg hγ₃ hγ₁.le)
      linarith
    have hW_pos : (0 : ℝ) < ((k - k₀ + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiv := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ 1 / (γ₂ * ((k - k₀ + 1 : ℕ) : ℝ)) by
      positivity)
    have hlhs : 1 / (γ₂ * ((k - k₀ + 1 : ℕ) : ℝ)) * (γ₂ * ∑ t ∈ Finset.Icc k₀ k, s t) =
        1 / ((k - k₀ + 1 : ℕ) : ℝ) * ∑ t ∈ Finset.Icc k₀ k, s t := by
      field_simp [hγ₂.ne', hW_pos.ne']
    linarith

/-- **Proposition 5.1 (Big-O Form, Eq. (5.5), `main.tex` lines 1228–1233)**:
for every `α > 0`, `0 < γ₁ ≤ γ₄`, `γ₂ > 0`, and `γ₃ > 0`, there exists `C > 0` such that
simultaneously for ALL `k ≥ 1`,
`(1 / W_k) ∑_{t=1}^k w_{k,t} s_t ≤ C * (exp(-γ₁ k / γ₄) + γ₃ * log k / k)`. -/
theorem horizonFree_averaging_bound {e s : ℕ → ℝ} {α γ₁ γ₂ γ₃ γ₄ : ℝ}
    (hα : 0 < α) (hγ₁ : 0 < γ₁) (hγ₁₄ : γ₁ ≤ γ₄) (hγ₂ : 0 < γ₂) (hγ₃ : 0 < γ₃)
    (he : ∀ k ≥ 1, 0 ≤ e k) (hs : ∀ k ≥ 1, 0 ≤ s k)
    (hstep : ∀ k ≥ 1,
      e (k + 1) ≤ (1 - γ₁ * horizonFreeStep α γ₁ γ₄ k) * e k -
        γ₂ * horizonFreeStep α γ₁ γ₄ k * s k + γ₃ * (horizonFreeStep α γ₁ γ₄ k) ^ 2) :
    ∃ C > 0, ∀ k ≥ 1,
      (1 / horizonFreeWeightSum α γ₄ k) *
          ∑ t ∈ Finset.Icc 1 k, horizonFreeWeight α γ₄ k t * s t ≤
        C * (Real.exp (-γ₁ * (k : ℝ) / γ₄) + γ₃ * Real.log (k : ℝ) / (k : ℝ)) := by
  have hγ₄ : 0 < γ₄ := hγ₁.trans_le hγ₁₄
  set k₀ := Nat.ceil (γ₄ / α)
  have hk₀_pos : 1 ≤ k₀ := Nat.ceil_pos.mpr (div_pos hγ₄ hα)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨hph1, hph2⟩ := horizonFree_averaging_nonasymptotic hα hγ₁ hγ₁₄ hγ₂ hγ₃.le he hs hstep
  -- Constant for `k = 1` (absorbed into `exp(-γ₁ / γ₄) > 0`).
  set L1 := (1 / horizonFreeWeightSum α γ₄ 1) *
      ∑ t ∈ Finset.Icc 1 1, horizonFreeWeight α γ₄ 1 t * s t
  set C_init := L1 / Real.exp (-γ₁ * (1 : ℝ) / γ₄)
  -- Constants for `k ≥ 2` in Phase 1 and Phase 2.
  set C_exp := (γ₄ / γ₂) * e 1
  set C_ph1 := γ₄ / (γ₁ * γ₂ * α * Real.log 2)
  set B_ph2 := (γ₁ * γ₄ / α) *
      (e 1 * Real.exp (-γ₁ * ((k₀ - 1 : ℕ) : ℝ) / γ₄) + γ₃ / (γ₁ * γ₄))
  set C_ph2 := ((k₀ : ℝ) / γ₂) * (B_ph2 / (γ₃ * Real.log 2) + (1 + 1 / Real.log 2) / γ₁)
  set C := max 1 (max C_init (max C_exp (max C_ph1 C_ph2)))
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC_init : C_init ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC_exp : C_exp ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hC_ph1 : C_ph1 ≤ C :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hC_ph2 : C_ph2 ≤ C :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨C, hC_pos, fun k hk1 ↦ ?_⟩
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · -- `k = 1`
    have hexp1 : 0 < Real.exp (-γ₁ * (1 : ℝ) / γ₄) := Real.exp_pos _
    have h1 : L1 ≤ C * Real.exp (-γ₁ * (1 : ℝ) / γ₄) := by
      have hmul := mul_le_mul_of_nonneg_right hC_init hexp1.le
      dsimp only [C_init] at hmul
      rwa [div_mul_cancel₀ _ hexp1.ne'] at hmul
    simp only [Nat.cast_one, Real.log_one, mul_zero, zero_div, add_zero]
    exact h1
  · -- `k ≥ 2`, so `log k ≥ log 2 > 0`
    have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hlogk_ge : Real.log 2 ≤ Real.log (k : ℝ) := Real.log_le_log zero_lt_two hk_ge2
    have hlogk_pos : 0 < Real.log (k : ℝ) := hlog2.trans_le hlogk_ge
    have hinv_le : 1 / (k : ℝ) ≤ (1 / Real.log 2) * (Real.log (k : ℝ) / (k : ℝ)) := by
      have h1 : 1 ≤ (1 / Real.log 2) * Real.log (k : ℝ) := by
        rw [one_div_mul_eq_div, one_le_div hlog2]; exact hlogk_ge
      have := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hk_pos.le)
      linarith [show (1 / Real.log 2) * Real.log (k : ℝ) * (k : ℝ)⁻¹ =
          (1 / Real.log 2) * (Real.log (k : ℝ) / (k : ℝ)) by ring,
        show (1 : ℝ) * (k : ℝ)⁻¹ = 1 / (k : ℝ) by ring]
    by_cases hlt : α * (k : ℝ) < γ₄
    · -- Phase 1 (`k ≥ 2`)
      have hb := hph1 k hk1 hlt
      have ht1 : C_exp * Real.exp (-γ₁ * (k : ℝ) / γ₄) ≤ C * Real.exp (-γ₁ * (k : ℝ) / γ₄) :=
        mul_le_mul_of_nonneg_right hC_exp (Real.exp_pos _).le
      have ht2 : γ₄ * γ₃ / (γ₁ * γ₂ * α * (k : ℝ)) ≤
          C * (γ₃ * Real.log (k : ℝ) / (k : ℝ)) := by
        have hrew : γ₄ * γ₃ / (γ₁ * γ₂ * α * (k : ℝ)) =
            (γ₄ * γ₃ / (γ₁ * γ₂ * α)) * (1 / (k : ℝ)) := by
          field_simp [hγ₁.ne', hγ₂.ne', hα.ne', hk_pos.ne']
        have hstep1 := mul_le_mul_of_nonneg_left hinv_le
          (show 0 ≤ γ₄ * γ₃ / (γ₁ * γ₂ * α) by positivity)
        have hrew2 : (γ₄ * γ₃ / (γ₁ * γ₂ * α)) * ((1 / Real.log 2) * (Real.log (k : ℝ) / (k : ℝ))) =
            C_ph1 * (γ₃ * Real.log (k : ℝ) / (k : ℝ)) := by
          dsimp only [C_ph1]; field_simp [hγ₁.ne', hγ₂.ne', hα.ne', hlog2.ne', hk_pos.ne']
        have hstep2 := mul_le_mul_of_nonneg_right hC_ph1
          (show 0 ≤ γ₃ * Real.log (k : ℝ) / (k : ℝ) by positivity)
        linarith
      dsimp only [C_exp] at ht1
      linarith
    · -- Phase 2 (`k ≥ 2`, `γ₄ ≤ α * k`)
      have hge : γ₄ ≤ α * (k : ℝ) := not_lt.mp hlt
      have hk₀_le : k₀ ≤ k := (ge_mul_iff_ceil_le hα k).mp hge
      have hb := hph2 k hk1 hge
      -- `1 / (k - k₀ + 1) ≤ k₀ / k`
      have hW_pos : (0 : ℝ) < ((k - k₀ + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hW_ratio : 1 / ((k - k₀ + 1 : ℕ) : ℝ) ≤ (k₀ : ℝ) / (k : ℝ) := by
        rw [div_le_div_iff₀ hW_pos hk_pos, one_mul]
        have hnat : k ≤ k₀ * (k - k₀ + 1) := by
          have : k = k₀ + (k - k₀) := by omega
          have h1 : 1 ≤ k₀ := hk₀_pos
          nlinarith
        exact_mod_cast hnat
      have hB_nn : 0 ≤ B_ph2 := by
        dsimp only [B_ph2]
        have := he 1 le_rfl
        positivity
      have hinner_nn : 0 ≤ B_ph2 + (γ₃ / γ₁) * (1 + Real.log (k : ℝ)) := by positivity
      have hstep1 : 1 / (γ₂ * ((k - k₀ + 1 : ℕ) : ℝ)) *
            (B_ph2 + (γ₃ / γ₁) * (1 + Real.log (k : ℝ))) ≤
          ((k₀ : ℝ) / γ₂) *
            ((B_ph2 / (k : ℝ)) + (γ₃ / γ₁) * ((1 + Real.log (k : ℝ)) / (k : ℝ))) := by
        have hcoef : 1 / (γ₂ * ((k - k₀ + 1 : ℕ) : ℝ)) ≤ ((k₀ : ℝ) / γ₂) * (1 / (k : ℝ)) := by
          rw [show 1 / (γ₂ * ((k - k₀ + 1 : ℕ) : ℝ)) = (1 / γ₂) * (1 / ((k - k₀ + 1 : ℕ) : ℝ))
            by field_simp [hγ₂.ne', hW_pos.ne']]
          have := mul_le_mul_of_nonneg_left hW_ratio (one_div_nonneg.mpr hγ₂.le)
          linarith [show (1 / γ₂) * ((k₀ : ℝ) / (k : ℝ)) = ((k₀ : ℝ) / γ₂) * (1 / (k : ℝ)) by ring]
        have hmul := mul_le_mul_of_nonneg_right hcoef hinner_nn
        have hrew : ((k₀ : ℝ) / γ₂) * (1 / (k : ℝ)) *
              (B_ph2 + (γ₃ / γ₁) * (1 + Real.log (k : ℝ))) =
            ((k₀ : ℝ) / γ₂) *
              ((B_ph2 / (k : ℝ)) + (γ₃ / γ₁) * ((1 + Real.log (k : ℝ)) / (k : ℝ))) := by ring
        linarith
      have htermB : B_ph2 / (k : ℝ) ≤
          (B_ph2 / (γ₃ * Real.log 2)) * (γ₃ * Real.log (k : ℝ) / (k : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left hinv_le hB_nn
        have hrew1 : B_ph2 * (1 / (k : ℝ)) = B_ph2 / (k : ℝ) := by ring
        have hrew2 : B_ph2 * ((1 / Real.log 2) * (Real.log (k : ℝ) / (k : ℝ))) =
            (B_ph2 / (γ₃ * Real.log 2)) * (γ₃ * Real.log (k : ℝ) / (k : ℝ)) := by
          field_simp [hγ₃.ne', hlog2.ne', hk_pos.ne']
        linarith
      have htermLog : (γ₃ / γ₁) * ((1 + Real.log (k : ℝ)) / (k : ℝ)) ≤
          ((1 + 1 / Real.log 2) / γ₁) * (γ₃ * Real.log (k : ℝ) / (k : ℝ)) := by
        have h1log : 1 + Real.log (k : ℝ) ≤ (1 + 1 / Real.log 2) * Real.log (k : ℝ) := by
          have h1 : 1 ≤ (1 / Real.log 2) * Real.log (k : ℝ) := by
            rw [one_div_mul_eq_div, one_le_div hlog2]; exact hlogk_ge
          linarith
        have hdiv_le := div_le_div_of_nonneg_right h1log hk_pos.le
        have hmul := mul_le_mul_of_nonneg_left hdiv_le (div_nonneg hγ₃.le hγ₁.le)
        have hrew : (γ₃ / γ₁) * ((1 + 1 / Real.log 2) * Real.log (k : ℝ) / (k : ℝ)) =
            ((1 + 1 / Real.log 2) / γ₁) * (γ₃ * Real.log (k : ℝ) / (k : ℝ)) := by ring
        linarith
      have hstep2 : ((k₀ : ℝ) / γ₂) *
            ((B_ph2 / (k : ℝ)) + (γ₃ / γ₁) * ((1 + Real.log (k : ℝ)) / (k : ℝ))) ≤
          C_ph2 * (γ₃ * Real.log (k : ℝ) / (k : ℝ)) := by
        have := mul_le_mul_of_nonneg_left (add_le_add htermB htermLog)
          (show 0 ≤ (k₀ : ℝ) / γ₂ by positivity)
        dsimp only [C_ph2]
        linarith
      have hstep3 : C_ph2 * (γ₃ * Real.log (k : ℝ) / (k : ℝ)) ≤
          C * (Real.exp (-γ₁ * (k : ℝ) / γ₄) + γ₃ * Real.log (k : ℝ) / (k : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_right hC_ph2
          (show 0 ≤ γ₃ * Real.log (k : ℝ) / (k : ℝ) by positivity)
        have h2 : 0 ≤ C * Real.exp (-γ₁ * (k : ℝ) / γ₄) :=
          mul_nonneg hC_pos.le (Real.exp_pos _).le
        linarith
      dsimp only [B_ph2] at hstep1
      linarith

/-- Eventual big-O form of Proposition 5.1 (Eq. (5.5), `main.tex` lines 1228–1233):
if the descent-and-noise recursion holds for all `j ≥ j₁` (where `1 ≤ j₁` and `γ₄ ≤ α * j₁`),
and `e j ≥ 0`, `s j ≥ 0` for all `j ≥ 1`, then the same global `O(exp(-γ₁ k / γ₄) + γ₃ log k / k)`
bound holds simultaneously for all `k ≥ 1`, with no `α ≤ γ₁` restriction. -/
theorem horizonFree_averaging_bound_of_eventually {e s : ℕ → ℝ} {α γ₁ γ₂ γ₃ γ₄ : ℝ}
    {j₁ : ℕ} (hj₁ : 1 ≤ j₁) (hj₁_α : γ₄ ≤ α * (j₁ : ℝ))
    (hα : 0 < α) (hγ₁ : 0 < γ₁) (hγ₁₄ : γ₁ ≤ γ₄) (hγ₂ : 0 < γ₂) (hγ₃ : 0 < γ₃)
    (he : ∀ k ≥ 1, 0 ≤ e k) (hs : ∀ k ≥ 1, 0 ≤ s k)
    (hstep : ∀ j ≥ j₁,
      e (j + 1) ≤ (1 - γ₁ * horizonFreeStep α γ₁ γ₄ j) * e j -
        γ₂ * horizonFreeStep α γ₁ γ₄ j * s j + γ₃ * (horizonFreeStep α γ₁ γ₄ j) ^ 2) :
    ∃ C > 0, ∀ k ≥ 1,
      (1 / horizonFreeWeightSum α γ₄ k) *
          ∑ t ∈ Finset.Icc 1 k, horizonFreeWeight α γ₄ k t * s t ≤
        C * (Real.exp (-γ₁ * (k : ℝ) / γ₄) + γ₃ * Real.log (k : ℝ) / (k : ℝ)) := by
  have hγ₄ : 0 < γ₄ := hγ₁.trans_le hγ₁₄
  set k₀ := Nat.ceil (γ₄ / α)
  have hk₀_pos : 1 ≤ k₀ := Nat.ceil_pos.mpr (div_pos hγ₄ hα)
  have hk₀_le_j₁ : k₀ ≤ j₁ := (ge_mul_iff_ceil_le hα j₁).mp hj₁_α
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set N := max 2 j₁
  set avg : ℕ → ℝ := fun k ↦
    (1 / horizonFreeWeightSum α γ₄ k) *
      ∑ t ∈ Finset.Icc 1 k, horizonFreeWeight α γ₄ k t * s t
  set C_head : ℝ := ∑ k ∈ Finset.Icc 1 N, avg k / Real.exp (-γ₁ * (k : ℝ) / γ₄)
  set B_init : ℝ := ∑ t ∈ Finset.Icc k₀ (j₁ - 1), s t
  set B_tail : ℝ := B_init +
    (γ₁ * ((j₁ : ℝ) - 1) * e j₁ + (γ₃ / γ₁)) / γ₂
  set C_tail : ℝ := ((j₁ : ℝ)) *
    (B_tail / (γ₃ * Real.log 2) + (γ₃ / (γ₁ * γ₂)) * (1 + 1 / Real.log 2) / γ₃)
  set C := max 1 (max C_head C_tail)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC_head : C_head ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC_tail : C_tail ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, hC_pos, fun k hk1 ↦ ?_⟩
  by_cases hkN : k ≤ N
  · have hterm_nn : ∀ t ∈ Finset.Icc 1 N, 0 ≤ avg t / Real.exp (-γ₁ * (t : ℝ) / γ₄) := by
      intro t ht
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      have hW_pos : 0 < horizonFreeWeightSum α γ₄ t := horizonFreeWeightSum_pos hα.le hγ₄ ht1
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 t, horizonFreeWeight α γ₄ t j * s j :=
        Finset.sum_nonneg fun j hj ↦ mul_nonneg (horizonFreeWeight_nonneg _ _ _ _)
          (hs j (Finset.mem_Icc.mp hj).1)
      have havg_nn : 0 ≤ avg t := mul_nonneg (one_div_nonneg.mpr hW_pos.le) hsum_nn
      exact div_nonneg havg_nn (Real.exp_pos _).le
    have hmem : k ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hk1, hkN⟩
    have hle_sum : avg k / Real.exp (-γ₁ * (k : ℝ) / γ₄) ≤ C_head :=
      Finset.single_le_sum hterm_nn hmem
    have hexp_pos : 0 < Real.exp (-γ₁ * (k : ℝ) / γ₄) := Real.exp_pos _
    have havg_le : avg k ≤ C * Real.exp (-γ₁ * (k : ℝ) / γ₄) := by
      have h1 := mul_le_mul_of_nonneg_right (hle_sum.trans hC_head) hexp_pos.le
      rwa [div_mul_cancel₀ _ hexp_pos.ne'] at h1
    have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk1)
    have hterm2_nn : 0 ≤ C * (γ₃ * Real.log (k : ℝ) / (k : ℝ)) := by positivity
    linarith
  · have hk_gt_N : N < k := lt_of_not_ge hkN
    have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
    have hk_j₁ : j₁ ≤ k := by omega
    have hk_ge : γ₄ ≤ α * (k : ℝ) := (ge_mul_iff_ceil_le hα k).mpr (hk₀_le_j₁.trans hk_j₁)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hlogk_ge : Real.log 2 ≤ Real.log (k : ℝ) := Real.log_le_log zero_lt_two hk_ge2
    change avg k ≤ C * (Real.exp (-γ₁ * (k : ℝ) / γ₄) + γ₃ * Real.log (k : ℝ) / (k : ℝ))
    dsimp only [avg]
    rw [horizonFreeWeightSum_phase2 hα hγ₄ hk_ge, sum_horizonFreeWeight_phase2 hα hγ₄ hk_ge]
    have hsplit : ∑ t ∈ Finset.Icc k₀ k, s t = B_init + ∑ t ∈ Finset.Icc j₁ k, s t := by
      dsimp only [B_init]
      have hunion : Finset.Icc k₀ k = Finset.Icc k₀ (j₁ - 1) ∪ Finset.Icc j₁ k := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc k₀ (j₁ - 1)) (Finset.Icc j₁ k) := by
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        simp only [Finset.mem_Icc] at ht1 ht2
        omega
      rw [hunion, Finset.sum_union hdisj]
    let F : ℕ → ℝ := fun t ↦ γ₁ * ((t : ℝ) - 1) * e t
    have hphase2_step : ∀ t ∈ Finset.Icc j₁ k,
        γ₂ * s t ≤ (F t - F (t + 1)) + (γ₃ / γ₁) * (1 / (t : ℝ)) := by
      intro t ht
      have ht_j₁ : j₁ ≤ t := (Finset.mem_Icc.mp ht).1
      have ht_ge : γ₄ ≤ α * (t : ℝ) :=
        (ge_mul_iff_ceil_le hα t).mpr (hk₀_le_j₁.trans ht_j₁)
      have hraw := hstep t ht_j₁
      rw [horizonFreeStep_of_ge ht_ge] at hraw
      have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
      have hden_pos : 0 < γ₁ * (t : ℝ) := mul_pos hγ₁ htpos
      have hmul := mul_le_mul_of_nonneg_left hraw hden_pos.le
      have hFt : γ₁ * (t : ℝ) * ((1 - γ₁ * (1 / (γ₁ * (t : ℝ)))) * e t) = F t := by
        dsimp only [F]; field_simp [hγ₁.ne', htpos.ne']
      have hFt1 : γ₁ * (t : ℝ) * e (t + 1) = F (t + 1) := by
        dsimp only [F]; push_cast; ring
      have hst : γ₁ * (t : ℝ) * (γ₂ * (1 / (γ₁ * (t : ℝ))) * s t) = γ₂ * s t := by
        field_simp [hγ₁.ne', htpos.ne']
      have hnt : γ₁ * (t : ℝ) * (γ₃ * (1 / (γ₁ * (t : ℝ))) ^ 2) = (γ₃ / γ₁) * (1 / (t : ℝ)) := by
        field_simp [hγ₁.ne', htpos.ne']
      linarith
    have hsum := Finset.sum_le_sum hphase2_step
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_Icc_sub_succ F j₁ k (by omega)] at hsum
    have hFk1_nn : 0 ≤ F (k + 1) := by
      dsimp only [F]; push_cast
      have hek1_nn : 0 ≤ e (k + 1) := he (k + 1) (by omega)
      have : ((k : ℝ) + 1 - 1) = (k : ℝ) := by ring
      rw [this]; positivity
    have hharm : ∑ t ∈ Finset.Icc j₁ k, (1 : ℝ) / (t : ℝ) ≤ 1 + Real.log (k : ℝ) := by
      have hsub : Finset.Icc j₁ k ⊆ Finset.Icc 1 k := Finset.Icc_subset_Icc_left hj₁
      have hmono : ∑ t ∈ Finset.Icc j₁ k, (1 : ℝ) / (t : ℝ) ≤
          ∑ t ∈ Finset.Icc 1 k, (1 : ℝ) / (t : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ ↦ by positivity
      exact hmono.trans (sum_inv_Icc_le_one_add_log hk1)
    have htail_sum : ∑ t ∈ Finset.Icc j₁ k, s t ≤
        (γ₁ * ((j₁ : ℝ) - 1) * e j₁ + (γ₃ / γ₁)) / γ₂ +
          (γ₃ / (γ₁ * γ₂)) * Real.log (k : ℝ) := by
      have hch := mul_le_mul_of_nonneg_left hharm (div_nonneg hγ₃.le hγ₁.le)
      have hmul := mul_le_mul_of_nonneg_left (show γ₂ * ∑ t ∈ Finset.Icc j₁ k, s t ≤
          γ₁ * ((j₁ : ℝ) - 1) * e j₁ + (γ₃ / γ₁) * (1 + Real.log (k : ℝ)) by
          dsimp only [F] at hsum; linarith) (one_div_nonneg.mpr hγ₂.le)
      have hlhs : 1 / γ₂ * (γ₂ * ∑ t ∈ Finset.Icc j₁ k, s t) =
          ∑ t ∈ Finset.Icc j₁ k, s t := by field_simp [hγ₂.ne']
      have hrhs : 1 / γ₂ * (γ₁ * ((j₁ : ℝ) - 1) * e j₁ + (γ₃ / γ₁) * (1 + Real.log (k : ℝ))) =
          (γ₁ * ((j₁ : ℝ) - 1) * e j₁ + (γ₃ / γ₁)) / γ₂ +
            (γ₃ / (γ₁ * γ₂)) * Real.log (k : ℝ) := by ring
      linarith
    have hW_pos : (0 : ℝ) < ((k - k₀ + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hW_ratio : 1 / ((k - k₀ + 1 : ℕ) : ℝ) ≤ (j₁ : ℝ) / (k : ℝ) := by
      rw [div_le_div_iff₀ hW_pos hk_pos, one_mul]
      have hnat : k ≤ j₁ * (k - k₀ + 1) := by
        have hle : k - j₁ + 1 ≤ k - k₀ + 1 := by omega
        have hk_eq : k = j₁ + (k - j₁) := by omega
        have h1 : k ≤ j₁ * (k - j₁ + 1) := by nlinarith
        exact h1.trans (Nat.mul_le_mul_left j₁ hle)
      exact_mod_cast hnat
    have hB_init_nn : 0 ≤ B_init :=
      Finset.sum_nonneg fun t ht ↦ hs t (hk₀_pos.trans (Finset.mem_Icc.mp ht).1)
    have hB_tail_nn : 0 ≤ B_tail := by
      dsimp only [B_tail]
      have hj1_ge : (0 : ℝ) ≤ (j₁ : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (j₁ : ℝ) := by exact_mod_cast hj₁
        linarith
      have hej1 := he j₁ hj₁
      positivity
    have hlogk_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk1)
    have htot_nn : 0 ≤ B_tail + (γ₃ / (γ₁ * γ₂)) * Real.log (k : ℝ) := by positivity
    have h1 : 1 / ((k - k₀ + 1 : ℕ) : ℝ) * ∑ t ∈ Finset.Icc k₀ k, s t ≤
        (j₁ : ℝ) / (k : ℝ) * (B_tail + (γ₃ / (γ₁ * γ₂)) * Real.log (k : ℝ)) := by
      have hsum_le : ∑ t ∈ Finset.Icc k₀ k, s t ≤
          B_tail + (γ₃ / (γ₁ * γ₂)) * Real.log (k : ℝ) := by
        dsimp only [B_tail]; linarith
      have hmul1 := mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr hW_pos.le)
      have hmul2 := mul_le_mul_of_nonneg_right hW_ratio htot_nn
      exact hmul1.trans hmul2
    have hinv_le : 1 / (k : ℝ) ≤ (1 / Real.log 2) * (Real.log (k : ℝ) / (k : ℝ)) := by
      have hlog1 : 1 ≤ (1 / Real.log 2) * Real.log (k : ℝ) := by
        rw [one_div_mul_eq_div, one_le_div hlog2]; exact hlogk_ge
      have := mul_le_mul_of_nonneg_right hlog1 (inv_nonneg.mpr hk_pos.le)
      linarith [show (1 / Real.log 2) * Real.log (k : ℝ) * (k : ℝ)⁻¹ =
          (1 / Real.log 2) * (Real.log (k : ℝ) / (k : ℝ)) by ring,
        show (1 : ℝ) * (k : ℝ)⁻¹ = 1 / (k : ℝ) by ring]
    have h2 : (j₁ : ℝ) / (k : ℝ) * (B_tail + (γ₃ / (γ₁ * γ₂)) * Real.log (k : ℝ)) ≤
        C_tail * (γ₃ * Real.log (k : ℝ) / (k : ℝ)) := by
      have hB : B_tail / (k : ℝ) ≤
          (B_tail / (γ₃ * Real.log 2)) * (γ₃ * Real.log (k : ℝ) / (k : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left hinv_le hB_tail_nn
        have hr1 : B_tail * (1 / (k : ℝ)) = B_tail / (k : ℝ) := by ring
        have hr2 : B_tail * ((1 / Real.log 2) * (Real.log (k : ℝ) / (k : ℝ))) =
            (B_tail / (γ₃ * Real.log 2)) * (γ₃ * Real.log (k : ℝ) / (k : ℝ)) := by
          field_simp [hγ₃.ne', hlog2.ne', hk_pos.ne']
        linarith
      have hL : (γ₃ / (γ₁ * γ₂)) * (Real.log (k : ℝ) / (k : ℝ)) ≤
          ((γ₃ / (γ₁ * γ₂)) * (1 + 1 / Real.log 2) / γ₃) *
            (γ₃ * Real.log (k : ℝ) / (k : ℝ)) := by
        have h1le : 1 ≤ 1 + 1 / Real.log 2 := le_add_of_nonneg_right (one_div_nonneg.mpr hlog2.le)
        have hmul := mul_le_mul_of_nonneg_right h1le
          (show 0 ≤ (γ₃ / (γ₁ * γ₂)) * (Real.log (k : ℝ) / (k : ℝ)) by positivity)
        have hr : (1 + 1 / Real.log 2) * ((γ₃ / (γ₁ * γ₂)) * (Real.log (k : ℝ) / (k : ℝ))) =
            ((γ₃ / (γ₁ * γ₂)) * (1 + 1 / Real.log 2) / γ₃) *
              (γ₃ * Real.log (k : ℝ) / (k : ℝ)) := by
          field_simp [hγ₁.ne', hγ₂.ne', hγ₃.ne', hk_pos.ne']
        linarith
      have hj1_nn : (0 : ℝ) ≤ (j₁ : ℝ) := Nat.cast_nonneg j₁
      have hmul := mul_le_mul_of_nonneg_left (add_le_add hB hL) hj1_nn
      have hlhs_eq : (j₁ : ℝ) * (B_tail / (k : ℝ) +
            (γ₃ / (γ₁ * γ₂)) * (Real.log (k : ℝ) / (k : ℝ))) =
          (j₁ : ℝ) / (k : ℝ) * (B_tail + (γ₃ / (γ₁ * γ₂)) * Real.log (k : ℝ)) := by ring
      dsimp only [C_tail]
      linarith
    have h3 : C_tail * (γ₃ * Real.log (k : ℝ) / (k : ℝ)) ≤
        C * (Real.exp (-γ₁ * (k : ℝ) / γ₄) + γ₃ * Real.log (k : ℝ) / (k : ℝ)) := by
      have hterm1 : 0 ≤ C * Real.exp (-γ₁ * (k : ℝ) / γ₄) :=
        mul_nonneg hC_pos.le (Real.exp_pos _).le
      have hterm2 := mul_le_mul_of_nonneg_right hC_tail
        (show 0 ≤ γ₃ * Real.log (k : ℝ) / (k : ℝ) by positivity)
      linarith
    linarith

/-- **Proposition 5.1 (`main.tex` lines 1228–1233, Noiseless / Over-Parameterized Regime,
`α = 0, γ₃ = 0`)**:
when `γ₃ = 0` (`σ² = 0`), choosing `α = 0` keeps Eq. (5.4) in Phase 1 (`r_k = 1 / γ₄`,
`w_{k,t} = δ_{t,k}`) for all `k ≥ 1` and recovers pure exponential convergence
`(1 / W_k) ∑ w_{k,t} s_t ≤ (γ₄ / γ₂) * e 1 * exp(-γ₁ k / γ₄)`. -/
theorem horizonFree_averaging_noiseless {e s : ℕ → ℝ} {γ₁ γ₂ γ₄ : ℝ}
    (hγ₁ : 0 < γ₁) (hγ₁₄ : γ₁ ≤ γ₄) (hγ₂ : 0 < γ₂)
    (he : ∀ k ≥ 1, 0 ≤ e k) (hs : ∀ k ≥ 1, 0 ≤ s k)
    (hstep : ∀ k ≥ 1,
      e (k + 1) ≤ (1 - γ₁ * horizonFreeStep 0 γ₁ γ₄ k) * e k -
        γ₂ * horizonFreeStep 0 γ₁ γ₄ k * s k) :
    ∀ k ≥ 1,
      (1 / horizonFreeWeightSum 0 γ₄ k) *
          ∑ t ∈ Finset.Icc 1 k, horizonFreeWeight 0 γ₄ k t * s t ≤
        (γ₄ / γ₂) * e 1 * Real.exp (-γ₁ * (k : ℝ) / γ₄) := by
  intro k hk1
  have hγ₄ : 0 < γ₄ := hγ₁.trans_le hγ₁₄
  have hq1 : γ₁ / γ₄ ≤ 1 := (div_le_one hγ₄).mpr hγ₁₄
  have h1mq_nn : 0 ≤ 1 - γ₁ / γ₄ := sub_nonneg.mpr hq1
  have hlt : ∀ j : ℕ, (0 : ℝ) * (j : ℝ) < γ₄ := fun j ↦ by simp [hγ₄]
  rw [horizonFreeWeightSum_phase1 hk1 (hlt k), one_div_one, one_mul,
    sum_horizonFreeWeight_phase1 hk1 (hlt k)]
  have hrec1 : ∀ j ∈ Finset.Icc 1 (k - 1), e (j + 1) ≤ (1 - γ₁ / γ₄) * e j + 0 := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hraw := hstep j hj1
    rw [horizonFreeStep_of_lt (hlt j), show γ₁ * (1 / γ₄) = γ₁ / γ₄ by ring] at hraw
    have hsub_nn : 0 ≤ γ₂ * (1 / γ₄) * s j := by positivity [hs j hj1]
    linarith
  have hek := rec_const_rate_bound_one (div_pos hγ₁ hγ₄) hq1 le_rfl hrec1
  rw [show k - 1 + 1 = k by omega, zero_div, add_zero] at hek
  have hraw := hstep k hk1
  rw [horizonFreeStep_of_lt (hlt k), show γ₁ * (1 / γ₄) = γ₁ / γ₄ by ring] at hraw
  have hek1_nn : 0 ≤ e (k + 1) := he (k + 1) (by omega)
  have hmul := mul_le_mul_of_nonneg_left hek h1mq_nn
  have hpow : (1 - γ₁ / γ₄) * (1 - γ₁ / γ₄) ^ (k - 1) = (1 - γ₁ / γ₄) ^ k := by
    rw [← pow_succ', show k - 1 + 1 = k by omega]
  have hexp : (1 - γ₁ / γ₄) ^ k ≤ Real.exp (-γ₁ * (k : ℝ) / γ₄) := by
    simpa only [show -(γ₁ / γ₄) * (k : ℝ) = -γ₁ * (k : ℝ) / γ₄ by ring] using
      pow_one_sub_le_exp_neg_mul hq1 k
  have hexp_e1 : (1 - γ₁ / γ₄) ^ k * e 1 ≤ e 1 * Real.exp (-γ₁ * (k : ℝ) / γ₄) := by
    have := mul_le_mul_of_nonneg_right hexp (he 1 le_rfl)
    linarith
  have hstep_comb : γ₂ * (1 / γ₄) * s k ≤ e 1 * Real.exp (-γ₁ * (k : ℝ) / γ₄) := by
    rw [← mul_assoc, hpow] at hmul
    linarith
  have hsk := mul_le_mul_of_nonneg_left hstep_comb (div_nonneg hγ₄.le hγ₂.le)
  have hlhs : (γ₄ / γ₂) * (γ₂ * (1 / γ₄) * s k) = s k := by field_simp [hγ₂.ne', hγ₄.ne']
  linarith

end Papers.arxiv_2006_06782

end
