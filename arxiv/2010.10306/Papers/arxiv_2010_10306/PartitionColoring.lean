module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aninda Chakraborty, "Combined Algebraic
   Properties in Gaussian and Quaternion Ring", arXiv:2010.10306,
   https://arxiv.org/abs/2010.10306v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2010_10306/README.md.
-/

public import Papers.arxiv_2010_10306.Defs

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hindman's Pairwise Sum/Product Coloring and Base Cases

This module defines the finite coloring `colNat : ℕ → PartitionColor` used to prove Hindman's
theorem on avoiding monochromatic `PS(x) ∪ PP(x)` for injective sequences in `ℕ+`, together with
its 2-adic and binary-mantissa parameter API and the bounded-valuation and mid-bin cases.

## Main declarations

- `PartitionColor`, `colNat`: finite 7-component coloring of positive integers combining 2-adic
  valuation parity, odd-part residues, and leading binary mantissa coordinates.
- `bVal`, `uPart`, `aLog`, `c1Val`, `c4Val`, `c5Val`, `c6Val`: auxiliary valuation, odd-part,
  binary logarithm, and bin coordinates with full API lemmas.
- `case1_bounded_bVal`: contradiction when `bVal ∘ y` is bounded above.
- `case2b_mid_bin`: contradiction when some term falls in the middle binary bin `4 ≤ c4 ≤ 59`.

## Source correspondence

- `main.tex` (`arXiv:2010.10306`), Section 1, Theorem 1.2
  (`main.tex:79-84`, citing Hindman 1984, Theorem 2.11).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2010_10306.PartitionColoring

/-- The 2-adic valuation of a natural number `n`. -/
def bVal (n : ℕ) : ℕ := n.factorization 2

/-- The odd part of a natural number `n` (`n / 2 ^ bVal n`). -/
def uPart (n : ℕ) : ℕ := n / 2 ^ bVal n

/-- Floor base-2 logarithm of `n`. -/
abbrev aLog (n : ℕ) : ℕ := Nat.log 2 n

/-- Decomposition of a positive natural number into `2 ^ bVal n * uPart n` with odd `uPart n`. -/
theorem bVal_uPart_spec {n : ℕ} (hn : 0 < n) :
    n = 2 ^ bVal n * uPart n ∧ Odd (uPart n) ∧ 0 < uPart n := by
  have h1 : n = 2 ^ bVal n * uPart n := (Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)).symm
  have hnot2 : ¬ 2 ∣ uPart n := by
    simpa [bVal, uPart] using Nat.not_dvd_ordCompl Nat.prime_two hn.ne'
  have hodd : Odd (uPart n) := Nat.odd_iff.mpr (by omega)
  exact ⟨h1, hodd, Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at h1; exact hn.ne' h1⟩

/-- Uniqueness of the `2 ^ k * u` factorization when `u` is odd. -/
theorem bVal_uPart_eq_of_eq {n k u : ℕ} (h : n = 2 ^ k * u) (hu : Odd u) :
    bVal n = k ∧ uPart n = u := by
  have hu_pos : 0 < u := by rcases hu with ⟨m, rfl⟩; omega
  have h2not : ¬ 2 ∣ u := by rcases hu with ⟨m, rfl⟩; omega
  have hb : bVal n = k := by
    rw [bVal, h, Nat.factorization_mul (pow_ne_zero k (by decide)) hu_pos.ne']
    simp only [Finsupp.coe_add, Pi.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
      Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd h2not]
    omega
  exact ⟨hb, by rw [uPart, hb, h, Nat.mul_div_cancel_left _ (pow_pos (by decide) k)]⟩

/-- Power-of-two bracket around a positive natural number `n`. -/
theorem aLog_spec {n : ℕ} (hn : 0 < n) : 2 ^ aLog n ≤ n ∧ n < 2 ^ (aLog n + 1) :=
  ⟨Nat.pow_log_le_self 2 hn.ne', Nat.lt_pow_succ_log_self (by decide : 1 < 2) n⟩

/-- Characterization of `aLog n` from `2 ^ k ≤ n < 2 ^ (k + 1)`. -/
theorem aLog_eq_of_le_lt {n k : ℕ} (h1 : 2 ^ k ≤ n) (h2 : n < 2 ^ (k + 1)) : aLog n = k :=
  Nat.log_eq_of_pow_le_of_lt_pow h1 h2

private lemma mul_pow_le_pow {k a b : ℕ} (h : a + k ≤ b) : 2 ^ k * 2 ^ a ≤ 2 ^ b := by
  rw [mul_comm, ← pow_add]; exact Nat.pow_le_pow_right (by decide) h

/-- Leading-quarter-bin bounds for `r` relative to `2 ^ Nat.log 2 r`. -/
theorem log_div_four_bounds {m : ℕ} (hm : 0 < m) :
    (4 * m) / 2 ^ Nat.log 2 m - 4 < 4 ∧ 2 ^ Nat.log 2 m ≤ m ∧ m < 2 ^ (Nat.log 2 m + 1) ∧
      (4 + ((4 * m) / 2 ^ Nat.log 2 m - 4)) * 2 ^ Nat.log 2 m ≤ 4 * m ∧
      4 * m < (5 + ((4 * m) / 2 ^ Nat.log 2 m - 4)) * 2 ^ Nat.log 2 m := by
  have hc := aLog_spec hm; dsimp only [aLog] at hc
  have hp : 0 < 2 ^ Nat.log 2 m := pow_pos (by decide) _
  have h1 : 4 ≤ (4 * m) / 2 ^ Nat.log 2 m := (Nat.le_div_iff_mul_le hp).mpr (by linarith [hc.1])
  have h2 : (4 * m) / 2 ^ Nat.log 2 m < 8 :=
    (Nat.div_lt_iff_lt_mul hp).mpr (by rw [pow_succ'] at hc; linarith [hc.2])
  have h3 : (4 + ((4 * m) / 2 ^ Nat.log 2 m - 4)) * 2 ^ Nat.log 2 m ≤ 4 * m := by
    rw [show 4 + ((4 * m) / 2 ^ Nat.log 2 m - 4) = (4 * m) / 2 ^ Nat.log 2 m by omega]
    exact Nat.div_mul_le_self _ _
  have h4 : 4 * m < (5 + ((4 * m) / 2 ^ Nat.log 2 m - 4)) * 2 ^ Nat.log 2 m := by
    rw [show 5 + ((4 * m) / 2 ^ Nat.log 2 m - 4) = (4 * m) / 2 ^ Nat.log 2 m + 1 by omega,
      add_mul, one_mul]
    exact Nat.lt_div_mul_add hp
  exact ⟨by omega, hc.1, hc.2, h3, h4⟩

/-- Recover `Nat.log 2 r` and the quarter-bin index from bracket bounds `(4 + q) * 2^c ≤ 4r`. -/
theorem cLog_div_bounds {r c q : ℕ} (h1 : (4 + q) * 2 ^ c ≤ 4 * r)
    (h2 : 4 * r < (5 + q) * 2 ^ c) (hq : q < 4) :
    2 ^ c ≤ r ∧ r < 2 ^ (c + 1) ∧ Nat.log 2 r = c ∧ (4 * r) / 2 ^ c - 4 = q := by
  have hp : 0 < 2 ^ c := pow_pos (by decide) c
  have hr1 : 2 ^ c ≤ r := by
    have : 4 * 2 ^ c ≤ (4 + q) * 2 ^ c := Nat.mul_le_mul_right _ (by omega); omega
  have hr2 : r < 2 ^ (c + 1) := by
    have : (5 + q) * 2 ^ c ≤ 8 * 2 ^ c := Nat.mul_le_mul_right _ (by omega)
    rw [pow_succ']; omega
  have hd1 := (Nat.le_div_iff_mul_le hp).mpr h1; have hd2 := (Nat.div_lt_iff_lt_mul hp).mpr h2
  exact ⟨hr1, hr2, Nat.log_eq_of_pow_le_of_lt_pow hr1 hr2, by omega⟩

/-- Color component `c₁(k)` separating `k + 1` from `2 * k` when `k ≠ 1`. -/
def c1Val (k : ℕ) : Fin 10 :=
  if k = 0 then 0 else if k = 1 then 1
  else ⟨2 + 4 * (Nat.log 2 k % 2) + (k % 4), by
    have := Nat.mod_lt (Nat.log 2 k) (by decide : 0 < 2)
    have := Nat.mod_lt k (by decide : 0 < 4); omega⟩

/-- Separation property of `c1Val`: `c1Val (B + 1) ≠ c1Val (2 * B)` for `B ≠ 1`. -/
theorem c1Val_add_one_ne_two_mul {B : ℕ} (hB : B ≠ 1) : c1Val (B + 1) ≠ c1Val (2 * B) := by
  rcases Nat.eq_zero_or_pos B with rfl | hB_pos
  · simp [c1Val]
  · intro heq; have hval := congrArg Fin.val heq
    simp only [c1Val, show B + 1 ≠ 0 by omega, show B + 1 ≠ 1 by omega,
      show 2 * B ≠ 0 by omega, show 2 * B ≠ 1 by omega, ↓reduceIte] at hval
    have hr := aLog_spec hB_pos
    have hr1 : 1 ≤ aLog B := by by_contra hlt; rw [show aLog B = 0 by omega] at hr; omega
    have hlt1 := Nat.mod_lt (Nat.log 2 (B + 1)) (by decide : 0 < 2)
    have hlt2 := Nat.mod_lt (Nat.log 2 (2 * B)) (by decide : 0 < 2)
    have hm1 := Nat.mod_lt (B + 1) (by decide : 0 < 4)
    have hm2 := Nat.mod_lt (2 * B) (by decide : 0 < 4)
    have hlog2B : Nat.log 2 (2 * B) = aLog B + 1 := Nat.log_eq_of_pow_le_of_lt_pow
      (by rw [pow_succ']; exact Nat.mul_le_mul_left 2 hr.1)
      (by rw [pow_succ' 2 (aLog B + 1)]; exact Nat.mul_lt_mul_of_pos_left hr.2 (by decide))
    by_cases hlt : B + 1 < 2 ^ (aLog B + 1)
    · rw [Nat.log_eq_of_pow_le_of_lt_pow (le_trans hr.1 (Nat.le_succ B)) hlt, hlog2B] at hval
      omega
    · have heq_pow : B + 1 = 2 ^ (aLog B + 1) := by have := hr.2; omega
      obtain ⟨q, hq⟩ : 4 ∣ 2 ^ (aLog B + 1) := by
        rw [show aLog B + 1 = (aLog B - 1) + 2 by omega, pow_add]; exact ⟨2 ^ (aLog B - 1), by ring⟩
      rw [heq_pow, hq] at hval; omega

/-- The 64-bin fractional mantissa coordinate `c₄(n)`. -/
def c4Val (n : ℕ) : Fin 64 :=
  ⟨((n - 2 ^ aLog n) * 64) / 2 ^ aLog n, by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · decide
    · have ha := aLog_spec hn; rw [pow_succ'] at ha
      exact Nat.div_lt_of_lt_mul (by
        simpa [mul_comm] using Nat.mul_lt_mul_of_pos_right
          (show n - 2 ^ aLog n < 2 ^ aLog n by omega) (by decide : 0 < 64))⟩

/-- Evaluation of `(c4Val n).1` given explicit dyadic bounds `2 ^ a ≤ n < 2 ^ (a + 1)`. -/
theorem c4Val_val_eq {n a : ℕ} (h1 : 2 ^ a ≤ n) (h2 : n < 2 ^ (a + 1)) :
    (c4Val n).1 = ((n - 2 ^ a) * 64) / 2 ^ a := by
  simp only [c4Val, aLog_eq_of_le_lt h1 h2]

/-- Low-bin color coordinate `c₅(n)` tracking the upper excess `n - 2 ^ aLog n`. -/
def c5Val (n : ℕ) : Fin 3 × Fin 4 × Bool :=
  let r := n - 2 ^ aLog n
  if hr : r = 0 then (0, 0, false)
  else
    let c := Nat.log 2 r; let d := aLog n - c
    (⟨d % 3, Nat.mod_lt _ (by decide)⟩,
     ⟨(4 * r) / 2 ^ c - 4, (log_div_four_bounds (Nat.pos_of_ne_zero hr)).1⟩,
     decide (d < bVal n))

/-- High-bin color coordinate `c₆(n)` tracking the upper deficit `2 ^ (aLog n + 1) - n`. -/
def c6Val (n : ℕ) : Fin 3 × Fin 4 × Bool :=
  let s := 2 ^ (aLog n + 1) - n; let c := Nat.log 2 s; let d := (aLog n + 1) - c
  (⟨d % 3, Nat.mod_lt _ (by decide)⟩,
   ⟨(4 * s) / 2 ^ c - 4,
     (log_div_four_bounds (Nat.sub_pos_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n))).1⟩,
   decide (d < bVal n))

/-- Formula for the first and third components of `c5Val n` from dyadic bracket bounds. -/
theorem c5Val_fst_eq {n a c : ℕ} (h1 : 2 ^ a ≤ n) (h2 : n < 2 ^ (a + 1))
    (hr : 0 < n - 2 ^ a) (h3 : 2 ^ c ≤ n - 2 ^ a) (h4 : n - 2 ^ a < 2 ^ (c + 1)) :
    (c5Val n).1.1 = (a - c) % 3 ∧ (c5Val n).2.2 = decide (a - c < bVal n) := by
  simp only [c5Val, aLog_eq_of_le_lt h1 h2, hr.ne', ↓reduceDIte, aLog_eq_of_le_lt h3 h4,
    and_self]

/-- Full component formula for `c5Val n` from quarter-bin bounds. -/
theorem c5Val_eq_of_bounds {n a c q : ℕ} (h1 : 2 ^ a ≤ n) (h2 : n < 2 ^ (a + 1))
    (hr : 0 < n - 2 ^ a) (h3 : (4 + q) * 2 ^ c ≤ 4 * (n - 2 ^ a))
    (h4 : 4 * (n - 2 ^ a) < (5 + q) * 2 ^ c) (hq : q < 4) :
    (c5Val n).1.1 = (a - c) % 3 ∧ (c5Val n).2.1.1 = q ∧
      (c5Val n).2.2 = decide (a - c < bVal n) := by
  have hc := cLog_div_bounds h3 h4 hq
  simp only [c5Val, aLog_eq_of_le_lt h1 h2, hr.ne', ↓reduceDIte, hc.2.2.1, hc.2.2.2, and_self]

/-- Formula for the first and third components of `c6Val n` from dyadic bracket bounds. -/
theorem c6Val_fst_eq {n a c : ℕ} (h1 : 2 ^ a ≤ n) (h2 : n < 2 ^ (a + 1))
    (h3 : 2 ^ c ≤ 2 ^ (a + 1) - n) (h4 : 2 ^ (a + 1) - n < 2 ^ (c + 1)) :
    (c6Val n).1.1 = (a + 1 - c) % 3 ∧ (c6Val n).2.2 = decide (a + 1 - c < bVal n) := by
  simp only [c6Val, aLog_eq_of_le_lt h1 h2, aLog_eq_of_le_lt h3 h4, and_self]

/-- Full component formula for `c6Val n` from quarter-bin bounds. -/
theorem c6Val_eq_of_bounds {n a c q : ℕ} (h1 : 2 ^ a ≤ n) (h2 : n < 2 ^ (a + 1))
    (h3 : (4 + q) * 2 ^ c ≤ 4 * (2 ^ (a + 1) - n))
    (h4 : 4 * (2 ^ (a + 1) - n) < (5 + q) * 2 ^ c) (hq : q < 4) :
    (c6Val n).1.1 = (a + 1 - c) % 3 ∧ (c6Val n).2.1.1 = q ∧
      (c6Val n).2.2 = decide (a + 1 - c < bVal n) := by
  have hc := cLog_div_bounds h3 h4 hq
  simp only [c6Val, aLog_eq_of_le_lt h1 h2, hc.2.2.1, hc.2.2.2, and_self]

/-- Extracted `c5Val` parameters when `uPart n > 1` and `(c4Val n).1 < 4`. -/
theorem c5_params_of_c4_lt {n : ℕ} (hn : 0 < n) (hu : 1 < uPart n) (hc4 : (c4Val n).1 < 4) :
    let r := n - 2 ^ aLog n; let c := Nat.log 2 r; let q := (4 * r) / 2 ^ c - 4
    5 ≤ aLog n - c ∧ q < 4 ∧ 2 ^ c ≤ r ∧ r < 2 ^ (c + 1) ∧
      (4 + q) * 2 ^ c ≤ 4 * r ∧ 4 * r < (5 + q) * 2 ^ c ∧
      (c5Val n).1.1 = (aLog n - c) % 3 ∧ (c5Val n).2.1.1 = q ∧
      (c5Val n).2.2 = decide (aLog n - c < bVal n) := by
  have ha := aLog_spec hn
  have hne : n ≠ 2 ^ aLog n := fun h ↦ by
    have := bVal_uPart_eq_of_eq (n := n) (k := aLog n) (u := 1) (by rw [mul_one]; exact h) odd_one
    omega
  have hr_pos : 0 < n - 2 ^ aLog n := by omega
  obtain ⟨hq, hc1, hc2, h3, h4⟩ := log_div_four_bounds hr_pos
  have hr_lt : (n - 2 ^ aLog n) * 16 < 2 ^ aLog n := by
    have := (Nat.div_lt_iff_lt_mul (pow_pos (by decide : 0 < 2) (aLog n))).mp hc4; omega
  have hpow_lt : 2 ^ (Nat.log 2 (n - 2 ^ aLog n) + 4) < 2 ^ aLog n := by
    rw [pow_add]; exact lt_of_le_of_lt (Nat.mul_le_mul_right 16 hc1) hr_lt
  have hd_ge : 5 ≤ aLog n - Nat.log 2 (n - 2 ^ aLog n) := by
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt; omega
  obtain ⟨e1, e2, e3⟩ := c5Val_eq_of_bounds ha.1 ha.2 hr_pos h3 h4 hq
  exact ⟨hd_ge, hq, hc1, hc2, h3, h4, e1, e2, e3⟩

/-- Extracted `c6Val` parameters when `60 ≤ (c4Val n).1`. -/
theorem c6_params_of_c4_ge {n : ℕ} (hn : 0 < n) (hc4 : 60 ≤ (c4Val n).1) :
    let s := 2 ^ (aLog n + 1) - n; let c := Nat.log 2 s; let q := (4 * s) / 2 ^ c - 4
    5 ≤ aLog n + 1 - c ∧ q < 4 ∧ 2 ^ c ≤ s ∧ s < 2 ^ (c + 1) ∧
      (4 + q) * 2 ^ c ≤ 4 * s ∧ 4 * s < (5 + q) * 2 ^ c ∧
      (c6Val n).1.1 = (aLog n + 1 - c) % 3 ∧ (c6Val n).2.1.1 = q ∧
      (c6Val n).2.2 = decide (aLog n + 1 - c < bVal n) := by
  have ha := aLog_spec hn; have hs_pos : 0 < 2 ^ (aLog n + 1) - n := Nat.sub_pos_of_lt ha.2
  have h60 := (Nat.le_div_iff_mul_le (pow_pos (by decide : 0 < 2) (aLog n))).mp hc4
  have hs_le : 16 * (2 ^ (aLog n + 1) - n) ≤ 2 ^ aLog n := by
    have : 2 ^ (aLog n + 1) = 2 * 2 ^ aLog n := by ring
    omega
  obtain ⟨hq, hc1, hc2, h3, h4⟩ := log_div_four_bounds hs_pos
  have hpow_le : 2 ^ (Nat.log 2 (2 ^ (aLog n + 1) - n) + 4) ≤ 2 ^ aLog n := by
    rw [pow_add, mul_comm]; exact le_trans (Nat.mul_le_mul_left 16 hc1) hs_le
  have hd_ge : 5 ≤ aLog n + 1 - Nat.log 2 (2 ^ (aLog n + 1) - n) := by
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow_le; omega
  obtain ⟨e1, e2, e3⟩ := c6Val_eq_of_bounds ha.1 ha.2 h3 h4 hq
  exact ⟨hd_ge, hq, hc1, hc2, h3, h4, e1, e2, e3⟩

/-- Finite color palette for Hindman's `PS ∪ PP` partition theorem. -/
abbrev PartitionColor : Type :=
  Bool × Fin 10 × Bool × Bool × Fin 64 × (Fin 3 × Fin 4 × Bool) × (Fin 3 × Fin 4 × Bool)

/-- Seven-component coloring of `ℕ` used to rule out monochromatic `PS(x) ∪ PP(x)`. -/
def colNat (n : ℕ) : PartitionColor :=
  (decide (uPart n = 1), c1Val (bVal n), decide (uPart n % 4 = 1),
   decide (bVal (uPart n - 1) % 2 = 0), c4Val n, c5Val n, c6Val n)

/-- First component of `colNat`: whether `uPart n = 1`. -/
theorem colNat_uPart_eq_one {n m : ℕ} (h : colNat n = colNat m) :
    decide (uPart n = 1) = decide (uPart m = 1) :=
  congrArg (fun c : PartitionColor ↦ c.1) h

/-- Second component of `colNat`: `c1Val (bVal n)`. -/
theorem colNat_c1Val {n m : ℕ} (h : colNat n = colNat m) : c1Val (bVal n) = c1Val (bVal m) :=
  congrArg (fun c : PartitionColor ↦ c.2.1) h

/-- Third component of `colNat`: whether `uPart n % 4 = 1`. -/
theorem colNat_uMod4 {n m : ℕ} (h : colNat n = colNat m) :
    decide (uPart n % 4 = 1) = decide (uPart m % 4 = 1) :=
  congrArg (fun c : PartitionColor ↦ c.2.2.1) h

/-- Fourth component of `colNat`: parity of `bVal (uPart n - 1)`. -/
theorem colNat_bValSub {n m : ℕ} (h : colNat n = colNat m) :
    decide (bVal (uPart n - 1) % 2 = 0) = decide (bVal (uPart m - 1) % 2 = 0) :=
  congrArg (fun c : PartitionColor ↦ c.2.2.2.1) h

/-- Fifth component of `colNat`: `c4Val n`. -/
theorem colNat_c4Val {n m : ℕ} (h : colNat n = colNat m) : (c4Val n).1 = (c4Val m).1 :=
  congrArg (fun c : PartitionColor ↦ c.2.2.2.2.1.1) h

/-- Sixth component of `colNat`: `c5Val n`. -/
theorem colNat_c5Val {n m : ℕ} (h : colNat n = colNat m) : c5Val n = c5Val m :=
  congrArg (fun c : PartitionColor ↦ c.2.2.2.2.2.1) h

/-- Seventh component of `colNat`: `c6Val n`. -/
theorem colNat_c6Val {n m : ℕ} (h : colNat n = colNat m) : c6Val n = c6Val m :=
  congrArg (fun c : PartitionColor ↦ c.2.2.2.2.2.2) h

/-- Pigeonhole on an infinite set `I ⊆ ℕ` mapped into a finite type `β`. -/
theorem infinite_inter_fiber {β : Type*} [Finite β] {I : Set ℕ} (hI : I.Infinite)
    (g : ℕ → β) : ∃ b : β, (I ∩ {k : ℕ | g k = b}).Infinite := by
  have : Infinite ↥I := hI.to_subtype
  obtain ⟨b, hb⟩ := Finite.exists_infinite_fiber (fun x : ↥I ↦ g x.1)
  let e : ↥(I ∩ {k : ℕ | g k = b}) ≃ ((fun x : ↥I ↦ g x.1) ⁻¹' {b}) :=
    ⟨fun k ↦ ⟨⟨k.1, k.2.1⟩, k.2.2⟩, fun x ↦ ⟨x.1.1, x.1.2, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact ⟨b, Set.infinite_coe_iff.mp (e.infinite_iff.mpr hb)⟩

/-- Extract two indices `i < j` from an infinite subset `I ⊆ ℕ`. -/
theorem exists_two_lt_of_infinite {I : Set ℕ} (hI : I.Infinite) :
    ∃ i j : ℕ, i ∈ I ∧ j ∈ I ∧ i < j := by
  obtain ⟨i, hi⟩ := hI.nonempty
  obtain ⟨j, hjI, hjnot⟩ := hI.exists_notMem_finset (Finset.range (i + 1))
  exact ⟨i, j, hi, hjI, not_le.mp fun h ↦ hjnot (Finset.mem_range.mpr (Nat.lt_succ_of_le h))⟩

/-- Extract `j > i` with `M < aLog (y j)` along a strictly increasing sequence `y`. -/
theorem exists_gt_aLog_gt {y : ℕ → ℕ} (hy_mono : StrictMono y) (i M : ℕ) :
    ∃ j, i < j ∧ M < aLog (y j) := by
  let j := max (i + 1) (2 ^ (M + 1))
  have hj1 : i + 1 ≤ j := le_max_left _ _; have hj2 : 2 ^ (M + 1) ≤ j := le_max_right _ _
  have hjy : j ≤ y j := hy_mono.id_le j
  have haj := (aLog_spec (lt_of_lt_of_le (pow_pos (by decide) _) (by omega : 2 ^ (M + 1) ≤ y j))).2
  have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (by omega : 2 ^ (M + 1) < 2 ^ (aLog (y j) + 1))
  exact ⟨j, by omega, by omega⟩

/-- Extract `j > i` simultaneously exceeding bounds on `aLog (y j)`, `bVal (y j)`, and an
unbounded function `f j`. -/
theorem exists_large_unbounded {y : ℕ → ℕ} (hy_mono : StrictMono y)
    (hb_mono : StrictMono (bVal ∘ y)) {f : ℕ → ℕ} (hunb : ¬ BddAbove (Set.range f))
    (i M₁ M₂ M₃ : ℕ) : ∃ j, i < j ∧ M₁ < aLog (y j) ∧ M₂ < bVal (y j) ∧ M₃ < f j := by
  let J := max (i + 1) (max (2 ^ (M₁ + 1)) (M₂ + 1))
  rw [not_bddAbove_iff] at hunb
  obtain ⟨_, ⟨j, rfl⟩, hfj⟩ := hunb (max ((Finset.range J).sup f) M₃)
  have hj_ge : J ≤ j := not_lt.mp fun h ↦ by
    have := Finset.le_sup (f := f) (Finset.mem_range.mpr h); omega
  have hJ1 : i + 1 ≤ J := le_max_left _ _
  have hJ2 : 2 ^ (M₁ + 1) ≤ J := le_trans (le_max_left _ _) (le_max_right _ _)
  have hJ3 : M₂ + 1 ≤ J := le_trans (le_max_right _ _) (le_max_right _ _)
  have hjy : j ≤ y j := hy_mono.id_le j; have hjb : j ≤ bVal (y j) := hb_mono.id_le j
  have haj := (aLog_spec (lt_of_lt_of_le (pow_pos (by decide) _) (by omega : 2 ^ (M₁ + 1) ≤ y j))).2
  have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (by omega : 2 ^ (M₁ + 1) < 2 ^ (aLog (y j) + 1))
  exact ⟨j, by omega, by omega, by omega, by omega⟩

/-- Find indices `i < j` with identical bounded `dOf` and `qOf` values and arbitrary `aLog` gap. -/
theorem exists_pair_const_d_q {y dOf qOf : ℕ → ℕ} (hy_mono : StrictMono y)
    (hy_pos : ∀ k, 0 < y k) (hbdd : BddAbove (Set.range dOf)) (hq : ∀ k, qOf k < 4)
    (gap : ℕ) :
    ∃ D Q i j, i < j ∧ dOf i = D ∧ dOf j = D ∧ qOf i = Q ∧ qOf j = Q ∧
      aLog (y i) + D + gap ≤ aLog (y j) := by
  obtain ⟨M, hM⟩ := hbdd
  let g : ℕ → Fin (M + 1) × Fin 4 := fun k ↦
    (⟨dOf k, Nat.lt_succ_of_le (hM ⟨k, rfl⟩)⟩, ⟨qOf k, hq k⟩)
  obtain ⟨⟨⟨D, hDM⟩, ⟨Q, hQ4⟩⟩, hI⟩ := infinite_inter_fiber Set.infinite_univ g
  obtain ⟨i, hi⟩ := hI.nonempty
  obtain ⟨j, hjI, hjnot⟩ := hI.exists_notMem_finset
    (Finset.range (max (i + 1) (2 ^ (aLog (y i) + D + gap))))
  have hij_ge : max (i + 1) (2 ^ (aLog (y i) + D + gap)) ≤ j :=
    not_lt.mp fun h ↦ hjnot (Finset.mem_range.mpr h)
  have h1 : i + 1 ≤ j := le_trans (le_max_left _ _) hij_ge
  have h2 : 2 ^ (aLog (y i) + D + gap) ≤ j := le_trans (le_max_right _ _) hij_ge
  have hjy : j ≤ y j := hy_mono.id_le j; have haj := aLog_spec (hy_pos j)
  have ha_gap : aLog (y i) + D + gap ≤ aLog (y j) := by
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (lt_of_le_of_lt (le_trans h2 hjy) haj.2); omega
  exact ⟨D, Q, i, j, by omega, congrArg (fun p : Fin (M + 1) × Fin 4 ↦ p.1.1) hi.2,
    congrArg (fun p : Fin (M + 1) × Fin 4 ↦ p.1.1) hjI.2,
    congrArg (fun p : Fin (M + 1) × Fin 4 ↦ p.2.1) hi.2,
    congrArg (fun p : Fin (M + 1) × Fin 4 ↦ p.2.1) hjI.2, ha_gap⟩

/-- When `bVal x < bVal y`, the 2-adic valuation of `x + y` equals `bVal x`. -/
theorem bVal_add_of_lt {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hlt : bVal x < bVal y) :
    bVal (x + y) = bVal x := by
  obtain ⟨hx_eq, hux, _⟩ := bVal_uPart_spec hx; obtain ⟨hy_eq, huy, _⟩ := bVal_uPart_spec hy
  have hpow : 2 ^ bVal y = 2 ^ bVal x * 2 ^ (bVal y - bVal x) := by
    rw [← pow_add, Nat.add_sub_of_le hlt.le]
  have hsum : x + y = 2 ^ bVal x * (uPart x + 2 ^ (bVal y - bVal x) * uPart y) := by
    conv_lhs => rw [hx_eq, hy_eq, hpow]
    ring
  obtain ⟨c, hc⟩ := dvd_pow_self 2 (show bVal y - bVal x ≠ 0 by omega)
  rcases hux with ⟨a, ha⟩
  exact (bVal_uPart_eq_of_eq hsum ⟨a + c * uPart y, by rw [ha, hc]; ring⟩).1

/-- Additivity of 2-adic valuation on positive products: `bVal (x * y) = bVal x + bVal y`. -/
theorem bVal_mul {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : bVal (x * y) = bVal x + bVal y := by
  obtain ⟨hx_eq, hux, _⟩ := bVal_uPart_spec hx; obtain ⟨hy_eq, huy, _⟩ := bVal_uPart_spec hy
  have hmul : x * y = 2 ^ (bVal x + bVal y) * (uPart x * uPart y) := by
    conv_lhs => rw [hx_eq, hy_eq]
    rw [pow_add]; ring
  exact (bVal_uPart_eq_of_eq hmul (hux.mul huy)).1

/-- Product excess expansion and bound in the low binary bin. -/
theorem prod_remainder_lt_pow {y₁ y₂ a₁ a₂ : ℕ} (hy₁ : 2 ^ a₁ ≤ y₁) (hy₂ : 2 ^ a₂ ≤ y₂)
    (hr₁ : 16 * (y₁ - 2 ^ a₁) < 2 ^ a₁) (hr₂ : 16 * (y₂ - 2 ^ a₂) < 2 ^ a₂) :
    y₁ * y₂ = 2 ^ (a₁ + a₂) +
      (2 ^ a₁ * (y₂ - 2 ^ a₂) + 2 ^ a₂ * (y₁ - 2 ^ a₁) + (y₁ - 2 ^ a₁) * (y₂ - 2 ^ a₂)) ∧
    2 ^ a₁ * (y₂ - 2 ^ a₂) + 2 ^ a₂ * (y₁ - 2 ^ a₁) + (y₁ - 2 ^ a₁) * (y₂ - 2 ^ a₂) <
      2 ^ (a₁ + a₂) := by
  refine ⟨?_, ?_⟩
  · have h1 : y₁ = 2 ^ a₁ + (y₁ - 2 ^ a₁) := (Nat.add_sub_of_le hy₁).symm
    have h2 : y₂ = 2 ^ a₂ + (y₂ - 2 ^ a₂) := (Nat.add_sub_of_le hy₂).symm
    conv_lhs => rw [h1, h2]
    rw [pow_add]; ring
  · have ht1 : 16 * (2 ^ a₁ * (y₂ - 2 ^ a₂)) < 2 ^ (a₁ + a₂) := by
      rw [pow_add, mul_left_comm]; exact Nat.mul_lt_mul_of_pos_left hr₂ (pow_pos (by decide) _)
    have ht2 : 16 * (2 ^ a₂ * (y₁ - 2 ^ a₁)) < 2 ^ (a₁ + a₂) := by
      rw [pow_add, mul_comm (2 ^ a₁), mul_left_comm]
      exact Nat.mul_lt_mul_of_pos_left hr₁ (pow_pos (by decide) _)
    have ht3 : 256 * ((y₁ - 2 ^ a₁) * (y₂ - 2 ^ a₂)) < 2 ^ (a₁ + a₂) := by
      rw [pow_add, show 256 * ((y₁ - 2 ^ a₁) * (y₂ - 2 ^ a₂)) =
        (16 * (y₁ - 2 ^ a₁)) * (16 * (y₂ - 2 ^ a₂)) by ring]
      exact Nat.mul_lt_mul'' hr₁ hr₂
    omega

/-- Scaling quarter-bin bounds by `B > 0` when `2 ^ C = B * d`. -/
theorem scale_pow_bounds (C B : ℕ) {d s q : ℕ} (hB : 0 < B) (hC : 2 ^ C = B * d)
    (h1 : (4 + q) * d ≤ 4 * s) (h2 : 4 * s < (5 + q) * d) :
    (4 + q) * 2 ^ C ≤ 4 * (B * s) ∧ 4 * (B * s) < (5 + q) * 2 ^ C := by
  rw [hC]
  exact ⟨by calc (4 + q) * (B * d) = B * ((4 + q) * d) := by ring
        _ ≤ B * (4 * s) := Nat.mul_le_mul_left B h1
        _ = 4 * (B * s) := by ring,
    by calc 4 * (B * s) = B * (4 * s) := by ring
        _ < B * ((5 + q) * d) := Nat.mul_lt_mul_of_pos_left h2 hB
        _ = (5 + q) * (B * d) := by ring⟩

/-- Product deficit bounds and identities in the high binary bin. -/
theorem prod_deficit_bounds {y₁ y₂ a₁ a₂ : ℕ}
    (hy₁_hi : y₁ < 2 ^ (a₁ + 1)) (hy₂_hi : y₂ < 2 ^ (a₂ + 1))
    (hs₁ : 16 * (2 ^ (a₁ + 1) - y₁) ≤ 2 ^ a₁) (hs₂ : 16 * (2 ^ (a₂ + 1) - y₂) ≤ 2 ^ a₂) :
    2 ^ (a₁ + a₂ + 1) ≤ y₁ * y₂ ∧ y₁ * y₂ < 2 ^ (a₁ + a₂ + 2) ∧
      2 ^ (a₁ + a₂ + 2) - y₁ * y₂ =
        2 ^ (a₁ + 1) * (2 ^ (a₂ + 1) - y₂) + (2 ^ (a₁ + 1) - y₁) * y₂ ∧
      (2 ^ (a₁ + a₂ + 2) - y₁ * y₂ : ℤ) =
        2 ^ (a₁ + 1) * (2 ^ (a₂ + 1) - y₂ : ℤ) + 2 ^ (a₂ + 1) * (2 ^ (a₁ + 1) - y₁ : ℤ) -
          (2 ^ (a₁ + 1) - y₁ : ℤ) * (2 ^ (a₂ + 1) - y₂ : ℤ) := by
  have h21 : 2 ^ (a₁ + 1) = 2 * 2 ^ a₁ := by ring
  have h22 : 2 ^ (a₂ + 1) = 2 * 2 ^ a₂ := by ring
  have hlo : 2 ^ (a₁ + a₂ + 1) ≤ y₁ * y₂ := by
    have hprod := Nat.mul_le_mul (by omega : 31 * 2 ^ a₁ ≤ 16 * y₁)
      (by omega : 31 * 2 ^ a₂ ≤ 16 * y₂)
    rw [show 31 * 2 ^ a₁ * (31 * 2 ^ a₂) = 961 * 2 ^ (a₁ + a₂) by rw [pow_add]; ring,
      show 16 * y₁ * (16 * y₂) = 256 * (y₁ * y₂) by ring] at hprod
    have : 2 ^ (a₁ + a₂ + 1) = 2 * 2 ^ (a₁ + a₂) := by ring
    omega
  have hhi : y₁ * y₂ < 2 ^ (a₁ + a₂ + 2) := by
    have := Nat.mul_lt_mul'' hy₁_hi hy₂_hi
    rwa [← pow_add, show a₁ + 1 + (a₂ + 1) = a₁ + a₂ + 2 by omega] at this
  refine ⟨hlo, hhi, ?_, ?_⟩
  · zify [hhi.le, hy₁_hi.le, hy₂_hi.le]
    rw [show a₁ + a₂ + 2 = (a₁ + 1) + (a₂ + 1) by omega, pow_add]; ring
  · rw [show a₁ + a₂ + 2 = (a₁ + 1) + (a₂ + 1) by omega, pow_add]; ring

private lemma case1_b_one_rem_one {y : ℕ → ℕ} (hy3 : ∀ k, 3 ≤ y k) {c₀ : PartitionColor}
    (hcol : ∀ i j, i ≠ j → colNat (y i + y j) = c₀ ∧ colNat (y i * y j) = c₀)
    {I : Set ℕ} (hI : I.Infinite) (hI_prop : ∀ k ∈ I, bVal (y k) = 1 ∧ uPart (y k) % 4 = 1)
    (hmul_u : ∀ i j, i ∈ I → j ∈ I → uPart (y i * y j) = uPart (y i) * uPart (y j)) : False := by
  let tOf : ℕ → ℕ := fun k ↦ bVal (uPart (y k) - 1)
  have ht_ge : ∀ k ∈ I, 2 ≤ tOf k ∧ (∃ w, Odd w ∧ uPart (y k) = 1 + 2 ^ tOf k * w) := fun k hk ↦ by
    obtain ⟨hbk, huk⟩ := hI_prop k hk; have hyk := hy3 k
    have hsk := bVal_uPart_spec (by omega : 0 < y k)
    have : y k = 2 * uPart (y k) := by rw [← pow_one 2, ← hbk]; exact hsk.1
    have huk_ge : 5 ≤ uPart (y k) := by omega
    obtain ⟨hsub_eq, hwk, _⟩ := bVal_uPart_spec (by omega : 0 < uPart (y k) - 1)
    have h4mod : (2 ^ tOf k * uPart (uPart (y k) - 1)) % 4 = 0 := by rw [← hsub_eq]; omega
    have hwk_mod := Nat.odd_iff.mp hwk
    have h2ge : 2 ≤ tOf k := by
      by_contra hlt; have h01 : tOf k = 0 ∨ tOf k = 1 := by omega
      rcases h01 with h0 | h1 <;> [rw [h0] at h4mod; rw [h1] at h4mod] <;> omega
    exact ⟨h2ge, uPart (uPart (y k) - 1), hwk, by rw [← hsub_eq]; omega⟩
  have hrem1_uv : ∀ i j, i ∈ I → j ∈ I → ∀ {ti tj wi wj}, 2 ≤ ti → 2 ≤ tj →
      Odd wi → Odd wj → uPart (y i) = 1 + 2 ^ ti * wi → uPart (y j) = 1 + 2 ^ tj * wj →
      uPart (y i + y j) - 1 = 2 ^ (ti - 1) * wi + 2 ^ (tj - 1) * wj ∧
      uPart (y i * y j) - 1 = 2 ^ ti * wi + 2 ^ tj * wj + 2 ^ ti * wi * (2 ^ tj * wj) := by
    intro i j hi hj ti tj wi wj hti htj _ _ hui huj
    have hsi := bVal_uPart_spec (by have := hy3 i; omega : 0 < y i)
    have hsj := bVal_uPart_spec (by have := hy3 j; omega : 0 < y j)
    obtain ⟨c1, hc1⟩ := dvd_pow_self 2 (show ti - 1 ≠ 0 by omega)
    obtain ⟨c2, hc2⟩ := dvd_pow_self 2 (show tj - 1 ≠ 0 by omega)
    have hodd : Odd (1 + 2 ^ (ti - 1) * wi + 2 ^ (tj - 1) * wj) :=
      ⟨c1 * wi + c2 * wj, by rw [hc1, hc2]; ring⟩
    have hpi : 2 ^ ti = 2 * 2 ^ (ti - 1) := by rw [← pow_succ']; congr 1; omega
    have hpj : 2 ^ tj = 2 * 2 ^ (tj - 1) := by rw [← pow_succ']; congr 1; omega
    have hsum_eq : y i + y j = 2 ^ 2 * (1 + 2 ^ (ti - 1) * wi + 2 ^ (tj - 1) * wj) := by
      conv_lhs => rw [hsi.1, hsj.1, (hI_prop i hi).1, (hI_prop j hj).1, pow_one, hui, huj]
      rw [hpi, hpj]; ring
    refine ⟨by rw [(bVal_uPart_eq_of_eq hsum_eq hodd).2, add_assoc, Nat.add_sub_cancel_left], ?_⟩
    rw [hmul_u i j hi hj, hui, huj, show (1 + 2 ^ ti * wi) * (1 + 2 ^ tj * wj) =
      1 + (2 ^ ti * wi + 2 ^ tj * wj + 2 ^ ti * wi * (2 ^ tj * wj)) by ring,
      Nat.add_sub_cancel_left]
  by_cases hconst : ∃ i j, i ∈ I ∧ j ∈ I ∧ i ≠ j ∧ tOf i ≠ tOf j
  · obtain ⟨i, j, hi, hj, hne, htne⟩ := hconst
    wlog hlt : tOf i < tOf j generalizing i j
    · exact this j i hj hi hne.symm htne.symm (lt_of_le_of_ne (le_of_not_gt hlt) htne.symm)
    obtain ⟨hti2, wi, hwi, hui⟩ := ht_ge i hi; obtain ⟨htj2, wj, hwj, huj⟩ := ht_ge j hj
    obtain ⟨hsum1, hmul1⟩ := hrem1_uv i j hi hj hti2 htj2 hwi hwj hui huj
    have hpowd : 2 ^ (tOf j - 1) = 2 ^ (tOf i - 1) * 2 ^ (tOf j - tOf i) := by
      rw [← pow_add]; congr 1; omega
    have hpow_diff : 2 ^ tOf j = 2 ^ tOf i * 2 ^ (tOf j - tOf i) := by
      rw [← pow_add, Nat.add_sub_of_le hlt.le]
    have hsub_sum : uPart (y i + y j) - 1 = 2 ^ (tOf i - 1) * (wi + 2 ^ (tOf j - tOf i) * wj) := by
      rw [hsum1, hpowd]; ring
    have hsub_mul : uPart (y i * y j) - 1 =
        2 ^ tOf i * (wi + 2 ^ (tOf j - tOf i) * wj + 2 ^ tOf j * wi * wj) := by
      rw [hmul1, hpow_diff]; ring
    obtain ⟨c1, hc1⟩ := dvd_pow_self 2 (show tOf j - tOf i ≠ 0 by omega)
    obtain ⟨c2, hc2⟩ := dvd_pow_self 2 (show tOf j ≠ 0 by omega)
    rcases hwi with ⟨a, ha⟩
    have hodd_s1 : Odd (wi + 2 ^ (tOf j - tOf i) * wj) := ⟨a + c1 * wj, by rw [ha, hc1]; ring⟩
    have hodd_m1 : Odd (wi + 2 ^ (tOf j - tOf i) * wj + 2 ^ tOf j * wi * wj) :=
      ⟨a + c1 * wj + c2 * wi * wj, by rw [ha, hc1, hc2]; ring⟩
    have heq := colNat_bValSub ((hcol i j hne).1.trans (hcol i j hne).2.symm)
    rw [(bVal_uPart_eq_of_eq hsub_sum hodd_s1).1, (bVal_uPart_eq_of_eq hsub_mul hodd_m1).1,
      decide_eq_decide] at heq; omega
  · push Not at hconst
    obtain ⟨k₀, hk₀⟩ := hI.nonempty; let T := tOf k₀; have hT2 : 2 ≤ T := (ht_ge k₀ hk₀).1
    have hTall : ∀ k ∈ I, tOf k = T := fun k hk ↦ by
      by_contra hne_t; exact hne_t (hconst k k₀ hk hk₀ fun h ↦ hne_t (h ▸ rfl))
    let wMod : ℕ → Fin 4 := fun k ↦ ⟨uPart (uPart (y k) - 1) % 4, Nat.mod_lt _ (by decide)⟩
    obtain ⟨⟨r₄, hr₄⟩, hI2⟩ := infinite_inter_fiber hI wMod
    obtain ⟨i, j, hi, hj, hij⟩ := exists_two_lt_of_infinite hI2
    obtain ⟨_, wi, hwi, hui⟩ := ht_ge i hi.1; obtain ⟨_, wj, hwj, huj⟩ := ht_ge j hj.1
    rw [hTall i hi.1] at hui; rw [hTall j hj.1] at huj
    obtain ⟨hsum1, hmul1⟩ := hrem1_uv i j hi.1 hj.1 hT2 hT2 hwi hwj hui huj
    have hwi_eq := (bVal_uPart_eq_of_eq (n := uPart (y i) - 1)
      (by rw [hui, Nat.add_sub_cancel_left]) hwi).2
    have hwj_eq := (bVal_uPart_eq_of_eq (n := uPart (y j) - 1)
      (by rw [huj, Nat.add_sub_cancel_left]) hwj).2
    have hwmod : wi % 4 = wj % 4 := by
      have e1 := congrArg Fin.val hi.2; have e2 := congrArg Fin.val hj.2
      dsimp only [wMod] at e1 e2; rw [hwi_eq] at e1; rw [hwj_eq] at e2; omega
    have hwi_odd := Nat.odd_iff.mp hwi
    have hwi_wj_eq : wi + wj = 2 * ((wi + wj) / 2) := by omega
    have hodd_half : Odd ((wi + wj) / 2) := by rw [Nat.odd_iff]; omega
    have hp : 2 ^ T = 2 * 2 ^ (T - 1) := by rw [← pow_succ']; congr 1; omega
    have hsub_sum : uPart (y i + y j) - 1 = 2 ^ T * ((wi + wj) / 2) := by
      calc uPart (y i + y j) - 1 = 2 ^ (T - 1) * wi + 2 ^ (T - 1) * wj := hsum1
        _ = 2 ^ (T - 1) * (wi + wj) := by ring
        _ = 2 ^ (T - 1) * (2 * ((wi + wj) / 2)) := congrArg (2 ^ (T - 1) * ·) hwi_wj_eq
        _ = 2 ^ T * ((wi + wj) / 2) := by rw [hp]; ring
    obtain ⟨c, hc⟩ : 4 ∣ 2 ^ T := by
      rw [show T = (T - 2) + 2 by omega, pow_add]; exact ⟨2 ^ (T - 2), by ring⟩
    have hmod_mul : (wi + wj + 2 ^ T * wi * wj) % 4 = 2 := by
      have : 2 ^ T * wi * wj = 4 * (c * wi * wj) := by rw [hc]; ring
      omega
    have hmul_half_eq : wi + wj + 2 ^ T * wi * wj =
        2 * ((wi + wj + 2 ^ T * wi * wj) / 2) := by omega
    have hodd_mul_half : Odd ((wi + wj + 2 ^ T * wi * wj) / 2) := by rw [Nat.odd_iff]; omega
    have hsub_mul : uPart (y i * y j) - 1 =
        2 ^ (T + 1) * ((wi + wj + 2 ^ T * wi * wj) / 2) := by
      calc uPart (y i * y j) - 1 = 2 ^ T * (wi + wj + 2 ^ T * wi * wj) := by rw [hmul1]; ring
        _ = 2 ^ T * (2 * ((wi + wj + 2 ^ T * wi * wj) / 2)) :=
          congrArg (2 ^ T * ·) hmul_half_eq
        _ = 2 ^ (T + 1) * ((wi + wj + 2 ^ T * wi * wj) / 2) := by rw [pow_succ]; ring
    have heq := colNat_bValSub ((hcol i j hij.ne).1.trans (hcol i j hij.ne).2.symm)
    rw [(bVal_uPart_eq_of_eq hsub_sum hodd_half).1,
      (bVal_uPart_eq_of_eq hsub_mul hodd_mul_half).1, decide_eq_decide] at heq; omega

/-- Contradiction when `bVal ∘ y` is bounded above. -/
theorem case1_bounded_bVal {y : ℕ → ℕ} (hy3 : ∀ k, 3 ≤ y k) {c₀ : PartitionColor}
    (hcol : ∀ i j, i ≠ j → colNat (y i + y j) = c₀ ∧ colNat (y i * y j) = c₀)
    (hbdd : BddAbove (Set.range (bVal ∘ y))) : False := by
  obtain ⟨M, hM⟩ := hbdd
  let g : ℕ → Fin (M + 1) × Fin 4 := fun k ↦
    (⟨bVal (y k), Nat.lt_succ_of_le (hM ⟨k, rfl⟩)⟩, ⟨uPart (y k) % 4, Nat.mod_lt _ (by decide)⟩)
  obtain ⟨⟨⟨B, hBM⟩, ⟨rem, hrem⟩⟩, hI⟩ := infinite_inter_fiber Set.infinite_univ g
  let I : Set ℕ := Set.univ ∩ {k : ℕ | g k = (⟨B, hBM⟩, ⟨rem, hrem⟩)}
  have hI_prop : ∀ k ∈ I, bVal (y k) = B ∧ uPart (y k) % 4 = rem := fun k hk ↦
    ⟨congrArg (fun p : Fin (M + 1) × Fin 4 ↦ p.1.1) hk.2,
     congrArg (fun p : Fin (M + 1) × Fin 4 ↦ p.2.1) hk.2⟩
  by_cases hB1 : B ≠ 1
  · obtain ⟨i, j, hi, hj, hij⟩ := exists_two_lt_of_infinite hI
    obtain ⟨hbi, hui⟩ := hI_prop i hi; obtain ⟨hbj, huj⟩ := hI_prop j hj
    have hsi := bVal_uPart_spec (by have := hy3 i; omega : 0 < y i)
    have hsj := bVal_uPart_spec (by have := hy3 j; omega : 0 < y j)
    have hrem_odd : rem % 2 = 1 := by have := Nat.odd_iff.mp hsi.2.1; omega
    have hv1 : uPart (y i) + uPart (y j) = 2 * ((uPart (y i) + uPart (y j)) / 2) := by omega
    have hw_odd : Odd ((uPart (y i) + uPart (y j)) / 2) := by rw [Nat.odd_iff]; omega
    have hsum_eq : y i + y j = 2 ^ (B + 1) * ((uPart (y i) + uPart (y j)) / 2) := by
      conv_lhs => rw [hsi.1, hsj.1, hbi, hbj, ← mul_add, hv1]
      rw [pow_succ]; ring
    have hmul_eq : y i * y j = 2 ^ (2 * B) * (uPart (y i) * uPart (y j)) := by
      conv_lhs => rw [hsi.1, hsj.1, hbi, hbj]
      rw [show 2 * B = B + B by omega, pow_add]; ring
    have heq := colNat_c1Val ((hcol i j hij.ne).1.trans (hcol i j hij.ne).2.symm)
    rw [(bVal_uPart_eq_of_eq hsum_eq hw_odd).1,
      (bVal_uPart_eq_of_eq hmul_eq (hsi.2.1.mul hsj.2.1)).1] at heq
    exact c1Val_add_one_ne_two_mul hB1 heq
  · push Not at hB1; subst hB1
    have hmul_u : ∀ i j, i ∈ I → j ∈ I → uPart (y i * y j) = uPart (y i) * uPart (y j) := by
      intro i j hi hj
      have hsi := bVal_uPart_spec (by have := hy3 i; omega : 0 < y i)
      have hsj := bVal_uPart_spec (by have := hy3 j; omega : 0 < y j)
      have hm : y i * y j = 2 ^ 2 * (uPart (y i) * uPart (y j)) := by
        conv_lhs => rw [hsi.1, hsj.1, (hI_prop i hi).1, (hI_prop j hj).1, pow_one]
        ring
      exact (bVal_uPart_eq_of_eq hm (hsi.2.1.mul hsj.2.1)).2
    rcases (show rem = 1 ∨ rem = 3 by
      obtain ⟨k₀, hk₀⟩ := hI.nonempty
      have := Nat.odd_iff.mp (bVal_uPart_spec (by have := hy3 k₀; omega : 0 < y k₀)).2.1
      have := (hI_prop k₀ hk₀).2; omega) with rfl | rfl
    · exact case1_b_one_rem_one hy3 hcol hI hI_prop hmul_u
    · let uMod8 : ℕ → Fin 8 := fun k ↦ ⟨uPart (y k) % 8, Nat.mod_lt _ (by decide)⟩
      obtain ⟨⟨r8, hr8⟩, hI8⟩ := infinite_inter_fiber hI uMod8
      obtain ⟨i, j, hi, hj, hij⟩ := exists_two_lt_of_infinite hI8
      obtain ⟨hbi, hui⟩ := hI_prop i hi.1; obtain ⟨hbj, huj⟩ := hI_prop j hj.1
      have hsi := bVal_uPart_spec (by have := hy3 i; omega : 0 < y i)
      have hsj := bVal_uPart_spec (by have := hy3 j; omega : 0 < y j)
      have h8eq : uPart (y i) % 8 = uPart (y j) % 8 := by
        have e1 := congrArg Fin.val hi.2; have e2 := congrArg Fin.val hj.2
        dsimp only [uMod8] at e1 e2; omega
      have hhalf_eq : uPart (y i) + uPart (y j) = 2 * ((uPart (y i) + uPart (y j)) / 2) := by
        omega
      have hodd_half : Odd ((uPart (y i) + uPart (y j)) / 2) := by rw [Nat.odd_iff]; omega
      have hsum_eq : y i + y j = 2 ^ 2 * ((uPart (y i) + uPart (y j)) / 2) := by
        conv_lhs => rw [hsi.1, hsj.1, hbi, hbj, pow_one, ← mul_add, hhalf_eq]
        ring
      have hmod_sum : uPart (y i + y j) % 4 = 3 := by
        rw [(bVal_uPart_eq_of_eq hsum_eq hodd_half).2]; omega
      have hmod_mul : uPart (y i * y j) % 4 = 1 := by
        rw [hmul_u i j hi.1 hj.1, Nat.mul_mod, hui, huj]
      have heq := colNat_uMod4 ((hcol i j hij.ne).1.trans (hcol i j hij.ne).2.symm)
      rw [hmod_sum, hmod_mul] at heq; contradiction

/-- Contradiction when some term `y i` lies in the middle binary bin `4 ≤ (c4Val (y i)).1 ≤ 59`. -/
theorem case2b_mid_bin {y : ℕ → ℕ} (hy3 : ∀ k, 3 ≤ y k) (hy_mono : StrictMono y)
    {c₀ : PartitionColor} (hcol : ∀ i j, i ≠ j → colNat (y i + y j) = c₀ ∧ colNat (y i * y j) = c₀)
    {i : ℕ} (hc4_lo : 4 ≤ (c4Val (y i)).1) (hc4_hi : (c4Val (y i)).1 ≤ 59) : False := by
  have hai := aLog_spec (by have := hy3 i; omega : 0 < y i)
  have hpowi : 0 < 2 ^ aLog (y i) := pow_pos (by decide) _
  dsimp only [c4Val] at hc4_lo hc4_hi
  have h16_lo : 17 * 2 ^ aLog (y i) ≤ 16 * y i := by
    have := (Nat.le_div_iff_mul_le hpowi).mp hc4_lo; omega
  have h16_hi : 16 * y i < 31 * 2 ^ aLog (y i) := by
    have := (Nat.div_lt_iff_lt_mul hpowi).mp (Nat.lt_succ_of_le hc4_hi); omega
  obtain ⟨j, hij, haj_gt⟩ := exists_gt_aLog_gt hy_mono i (aLog (y i) + 7)
  have haj := aLog_spec (by have := hy3 j; omega : 0 < y j)
  have hpowj : 0 < 2 ^ aLog (y j) := pow_pos (by decide) _
  have h64yi : 64 * y i < 2 ^ aLog (y j) := by
    have h1 := mul_pow_le_pow (show aLog (y i) + 7 ≤ aLog (y j) by omega)
    rw [pow_succ'] at hai; change 128 * 2 ^ aLog (y i) ≤ 2 ^ aLog (y j) at h1; omega
  have heq := colNat_c4Val ((hcol i j hij.ne).1.trans (hcol i j hij.ne).2.symm)
  have h21 : 2 ^ (aLog (y i) + aLog (y j) + 1) = 2 * 2 ^ (aLog (y i) + aLog (y j)) := by ring
  have h22 : 2 ^ (aLog (y i) + aLog (y j) + 2) = 4 * 2 ^ (aLog (y i) + aLog (y j)) := by ring
  have hmul_hi : y i * y j < 2 ^ (aLog (y i) + aLog (y j) + 2) := by
    have hprod := Nat.mul_lt_mul'' h16_hi haj.2
    rw [show 31 * 2 ^ aLog (y i) * 2 ^ (aLog (y j) + 1) =
        62 * 2 ^ (aLog (y i) + aLog (y j)) by rw [pow_add, pow_succ]; ring,
      show 16 * y i * y j = 16 * (y i * y j) by ring] at hprod
    rw [h22]; omega
  by_cases hsum : 2 ^ (aLog (y j) + 1) ≤ y i + y j
  · have h2j1 : 2 ^ (aLog (y j) + 1) = 2 * 2 ^ aLog (y j) := by ring
    have h2j2 : 2 ^ (aLog (y j) + 2) = 4 * 2 ^ aLog (y j) := by ring
    have hc4_sum : (c4Val (y i + y j)).1 = 0 := by
      rw [c4Val_val_eq hsum (by omega : y i + y j < 2 ^ (aLog (y j) + 2))]
      exact Nat.div_eq_of_lt (by omega)
    have hprod := Nat.mul_le_mul h16_lo (show 127 * 2 ^ aLog (y j) ≤ 64 * y j by omega)
    rw [show 17 * 2 ^ aLog (y i) * (127 * 2 ^ aLog (y j)) =
        2159 * 2 ^ (aLog (y i) + aLog (y j)) by rw [pow_add]; ring,
      show 16 * y i * (64 * y j) = 1024 * (y i * y j) by ring] at hprod
    have hmul_lo : 2 ^ (aLog (y i) + aLog (y j) + 1) < y i * y j := by rw [h21]; omega
    have hc4_mul : 3 ≤ (c4Val (y i * y j)).1 := by
      rw [c4Val_val_eq hmul_lo.le hmul_hi]
      exact (Nat.le_div_iff_mul_le (pow_pos (by decide) _)).mpr (by rw [h21]; omega)
    omega
  · push Not at hsum
    have hsum_in : 2 ^ aLog (y j) ≤ y i + y j ∧ y i + y j < 2 ^ (aLog (y j) + 1) :=
      ⟨le_trans haj.1 (Nat.le_add_left _ _), hsum⟩
    let Bj := ((y j - 2 ^ aLog (y j)) * 64) / 2 ^ aLog (y j)
    have hBj_lo : Bj * 2 ^ aLog (y j) ≤ (y j - 2 ^ aLog (y j)) * 64 := Nat.div_mul_le_self _ _
    have hBj_hi : (y j - 2 ^ aLog (y j)) * 64 < (Bj + 1) * 2 ^ aLog (y j) := by
      rw [add_mul, one_mul]; exact Nat.lt_div_mul_add hpowj
    have hc4_sum_lo : Bj ≤ (c4Val (y i + y j)).1 := by
      rw [c4Val_val_eq hsum_in.1 hsum_in.2]; exact (Nat.le_div_iff_mul_le hpowj).mpr (by omega)
    have hc4_sum_hi : (c4Val (y i + y j)).1 ≤ Bj + 1 := by
      rw [c4Val_val_eq hsum_in.1 hsum_in.2]
      refine Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hpowj).mpr ?_)
      rw [Nat.succ_mul]; omega
    by_cases hmul : y i * y j < 2 ^ (aLog (y i) + aLog (y j) + 1)
    · have hmul_lo : 2 ^ (aLog (y i) + aLog (y j)) ≤ y i * y j := by
        rw [pow_add]; exact Nat.mul_le_mul hai.1 haj.1
      have hc4_mul : Bj + 4 ≤ (c4Val (y i * y j)).1 := by
        rw [c4Val_val_eq hmul_lo hmul]
        refine (Nat.le_div_iff_mul_le (pow_pos (by decide) _)).mpr ?_
        have hmul16 : 17 * (2 ^ aLog (y i) * y j) ≤ 16 * (y i * y j) := by
          simpa [mul_assoc] using Nat.mul_le_mul_right (y j) h16_lo
        have haij : 2 ^ (aLog (y i) + aLog (y j)) ≤ 2 ^ aLog (y i) * y j := by
          rw [pow_add]; exact Nat.mul_le_mul_left _ haj.1
        have hstep2 : Bj * 2 ^ (aLog (y i) + aLog (y j)) ≤
            2 ^ aLog (y i) * ((y j - 2 ^ aLog (y j)) * 64) := by
          rw [pow_add, mul_left_comm]; exact Nat.mul_le_mul_left _ hBj_lo
        have heq_sub : 2 ^ aLog (y i) * ((y j - 2 ^ aLog (y j)) * 64) +
            64 * 2 ^ (aLog (y i) + aLog (y j)) = 64 * (2 ^ aLog (y i) * y j) := by
          zify [haj.1]; rw [pow_add]; ring
        rw [add_mul]; omega
      omega
    · push Not at hmul
      have hyj64 : 64 * y j < (65 + Bj) * 2 ^ aLog (y j) := by
        have := haj.1; rw [add_mul] at hBj_hi ⊢; omega
      have hprod_hi := Nat.mul_lt_mul'' h16_hi hyj64
      rw [show 31 * 2 ^ aLog (y i) * ((65 + Bj) * 2 ^ aLog (y j)) =
          2015 * 2 ^ (aLog (y i) + aLog (y j)) + 31 * (Bj * 2 ^ (aLog (y i) + aLog (y j))) by
          rw [pow_add]; ring,
        show 16 * y i * (64 * y j) = 1024 * (y i * y j) by ring] at hprod_hi
      have hBj2 : 2 ≤ Bj := by
        by_contra hlt2
        have : Bj * 2 ^ (aLog (y i) + aLog (y j)) ≤ 1 * 2 ^ (aLog (y i) + aLog (y j)) :=
          Nat.mul_le_mul_right _ (by omega)
        have : 2 * 2 ^ (aLog (y i) + aLog (y j)) ≤ y i * y j := by rw [← h21]; exact hmul
        omega
      have hc4_mul : (c4Val (y i * y j)).1 < Bj - 1 := by
        rw [c4Val_val_eq hmul hmul_hi]
        refine (Nat.div_lt_iff_lt_mul (pow_pos (by decide) _)).mpr ?_
        have hmul2 : 2 * 2 ^ (aLog (y i) + aLog (y j)) ≤ y i * y j := by rw [← h21]; exact hmul
        rw [h21]; zify [show 1 ≤ Bj by omega, hmul2]
        have h1 : (1024 : ℤ) * (y i * y j : ℤ) < 2015 * (2 ^ (aLog (y i) + aLog (y j)) : ℤ) +
            31 * ((Bj : ℤ) * (2 ^ (aLog (y i) + aLog (y j)) : ℤ)) := by exact_mod_cast hprod_hi
        have h2 : ((Bj : ℤ) - 1) * (2 * (2 ^ (aLog (y i) + aLog (y j)) : ℤ)) =
            2 * ((Bj : ℤ) * (2 ^ (aLog (y i) + aLog (y j)) : ℤ)) -
            2 * (2 ^ (aLog (y i) + aLog (y j)) : ℤ) := by ring
        have h3 : (0 : ℤ) ≤ (Bj : ℤ) * (2 ^ (aLog (y i) + aLog (y j)) : ℤ) := by positivity
        have h4 : (0 : ℤ) ≤ (2 ^ (aLog (y i) + aLog (y j)) : ℤ) := by positivity
        linarith
      omega

end Papers.arxiv_2010_10306.PartitionColoring
