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
public import Papers.toc_2020_v016a002.ZeroSumGame
public import Papers.toc_2020_v016a002.Limitations
public import Papers.toc_2020_v016a002.OptimalityAndRemarks
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Non-Vacuity Witnesses

Unconditional concrete instantiations demonstrating that the main structures and hypotheses
(`AccessStructure`, `SecretSharingScheme`, `AliceWins`, `BobWins`, `thm_1_1`, `thm_1_3`,
`thm_1_4`, `claim_5_1`, `claim_6_1`) are jointly satisfiable.
-/

public section

namespace Papers.toc_2020_v016a002

/-- Concrete `(2, 3)`-threshold secret sharing scheme over `ZMod 3`, witnessing that
`SecretSharingScheme (thresholdAccess 2 3) (fun _ ↦ 3)` is inhabited and satisfies `thm_1_1`. -/
noncomputable def shamir2of3Scheme :
    SecretSharingScheme (thresholdAccess 2 3 (by omega) (by omega)) 3 where
  p₀ x := if x 0 = x 1 ∧ x 1 = x 2 then (1 / 3 : ℝ) else 0
  p₁ x := if x 1 = x 0 + 1 ∧ x 2 = x 0 + 2 then (1 / 3 : ℝ) else 0
  p₀_nonneg x := by split_ifs <;> norm_num
  p₁_nonneg x := by split_ifs <;> norm_num
  p₀_sum := by
    have hcard : (Finset.univ.filter fun x : Fin 3 → ZMod 3 ↦ x 0 = x 1 ∧ x 1 = x 2).card = 3 := by
      decide
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hcard]
    norm_num
  p₁_sum := by
    have hcard :
        (Finset.univ.filter fun x : Fin 3 → ZMod 3 ↦ x 1 = x 0 + 1 ∧ x 2 = x 0 + 2).card = 3 := by
      decide
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hcard]
    norm_num
  reconstruction B hB z := by
    have h2 : 2 ≤ B.card := (Finset.mem_filter.mp hB).2
    have hdec : ∀ B : Finset (Fin 3), 2 ≤ B.card → ∀ z : Fin 3 → ZMod 3,
        (∀ x : Fin 3 → ZMod 3, (∀ i ∈ B, x i = z i) → ¬ (x 0 = x 1 ∧ x 1 = x 2)) ∨
        (∀ x : Fin 3 → ZMod 3, (∀ i ∈ B, x i = z i) → ¬ (x 1 = x 0 + 1 ∧ x 2 = x 0 + 2)) := by
      decide
    rcases hdec B h2 z with h0 | h1
    · left
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h0 x (Finset.mem_filter.mp hx).2 h))]
    · right
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 x (Finset.mem_filter.mp hx).2 h))]
  secrecy S hS z := by
    have hle : S.card ≤ 1 := (Finset.mem_filter.mp hS).2
    have h1 : ∀ S : Finset (Fin 3), S.card ≤ 1 →
        ∀ z : Fin 3 → ZMod 3,
          (Finset.univ.filter fun x : Fin 3 → ZMod 3 ↦
            (∀ i ∈ S, x i = z i) ∧ (x 0 = x 1 ∧ x 1 = x 2)).card =
          (Finset.univ.filter fun x : Fin 3 → ZMod 3 ↦
            (∀ i ∈ S, x i = z i) ∧ (x 1 = x 0 + 1 ∧ x 2 = x 0 + 2)).card := by
      decide
    have hc := h1 S hle z
    have hl :
        marginal (fun x : Fin 3 → ZMod 3 ↦ if x 0 = x 1 ∧ x 1 = x 2 then (1 / 3 : ℝ) else 0) S z =
          ((Finset.univ.filter fun x : Fin 3 → ZMod 3 ↦
            (∀ i ∈ S, x i = z i) ∧ (x 0 = x 1 ∧ x 1 = x 2)).card : ℝ) * (1 / 3 : ℝ) := by
      simp only [marginal, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_filter,
        Finset.sum_const, nsmul_eq_mul]
    have hr :
        marginal (fun x : Fin 3 → ZMod 3 ↦
            if x 1 = x 0 + 1 ∧ x 2 = x 0 + 2 then (1 / 3 : ℝ) else 0) S z =
          ((Finset.univ.filter fun x : Fin 3 → ZMod 3 ↦
            (∀ i ∈ S, x i = z i) ∧ (x 1 = x 0 + 1 ∧ x 2 = x 0 + 2)).card : ℝ) * (1 / 3 : ℝ) := by
      simp only [marginal, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_filter,
        Finset.sum_const, nsmul_eq_mul]
    rw [hl, hr, hc]

/-- Non-vacuity witness for `AliceWins` via `thm_1_3` (`t = 2`, `n = 3`, `θ = 1/2`). -/
example : AliceWins (thresholdAccess 2 3 (by omega) (by omega)) (fun _ ↦ 1 / 2) :=
  thm_1_3 (by omega) (by omega) (by norm_num) (by norm_num)

/-- Non-vacuity witness for `AliceWins` via `thm_1_4` (`t = 2`, `n = 3`, `θ = 1/8`). -/
example : AliceWins (thresholdAccess 2 3 (by omega) (by omega)) (fun _ ↦ 1 / 8) :=
  thm_1_4 (thresholdAccess 2 3 (by omega) (by omega)) (by norm_num) (by norm_num) (by
    have hle : ((minTerms (thresholdAccess 2 3 (by omega) (by omega))).card : ℝ) ≤ 8 := by
      exact_mod_cast (Finset.card_le_univ _ :
        (minTerms (thresholdAccess 2 3 (by omega) (by omega))).card ≤ 2 ^ 3)
    linarith)

/-- Non-vacuity witness for `BobWins` via `bob_wins_ramp_succ`
(`s = 1`, `r = 2`, `n = 3`, `θ = 3/4`). -/
example : BobWins (rampAccess 1 2 3 (by omega) (by omega)) (fun _ ↦ 3 / 4) :=
  bob_wins_ramp_succ (s := 1) (r := 2) (θ₀ := 3 / 4) (by omega) (by norm_num)

end Papers.toc_2020_v016a002

end
