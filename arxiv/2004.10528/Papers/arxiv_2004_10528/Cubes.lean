module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madieyna Diouf, "The gap $g_n$ between two
   consecutive primes satisfies $g_n=O({p_n}^{2/3})$", arXiv:2004.10528,
   https://arxiv.org/abs/2004.10528, DOI: https://doi.org/10.12988/ijcms.2020.91439. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2004_10528.MainResults

import PaperLib.NumberTheory.Prime.ShortIntervalGaps
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Primes Between Consecutive Cubes

This module formalizes Section 3 of Madieyna Diouf, *The Gap $g_n$ Between Two Consecutive Primes
Satisfies* $g_n = \mathcal{O}(p_n^{2/3})$ (`arXiv:2004.10528`, *Int. J. Contemp. Math. Sci.*,
Vol. 15, 2020, no. 3, 113–120), inside `namespace Papers.arxiv_2004_10528`.

## Main declarations

- `exists_prime_between_cubes_le_sixteen`: unconditional verification (under standard Lean axioms)
  that for every natural number $1 \le N \le 16$, there exists a prime $p$ satisfying
  $N^3 < p < (N + 1)^3 - 1$.
- `exists_prime_between_cubes_of_gap_cube_lt`: the deduction of Section 3 showing that for any
  natural number $N \ge 2$ (and in particular for $N > 16$), if the largest prime $p_n < N^3$
  satisfies $g_n^3 < 16 p_n^2$, then $N^3 < p_{n+1} < (N + 1)^3 - 1$ (proved in Lean with
  standard axioms).
- `exists_prime_between_cubes_conditional`: full Section 3 deduction for all natural numbers
  $N \ge 1$ under the global hypothesis $\forall n,\, g_n^3 < 16 p_n^2$ (proved in Lean with
  standard axioms).
- `exists_prime_between_cubes_large`, `exists_prime_between_cubes_of_two_pow_two_pow_fifty_le`:
  unconditional existence of a prime in $(N^3, (N + 1)^3 - 1)$ for $N \ge \exp(\exp(32.892))$ and
  $N \ge 2^{2^{50}}$, deduced from `PaperLib.Nat.cullyHugill_dudek_exists_prime_Ioc_two_thirds`
  (using the allowlisted `PaperLib.Chebyshev.cullyHugill_dudek_theta_lt_add_two_thirds` pillar in
  `PaperLib`).

## Source correspondence

- `main.tex`, Section 3, equations (50)–(57) and verification for
  $N \le 16$:
  - Eq. (50): `exists_nthPrime_bracket_cube`.
  - Eqs. (51)–(57): `exists_prime_between_cubes_of_gap_cube_lt`,
    `exists_prime_between_cubes_conditional`.
  - Manual verification for $N \le 16$: `exists_prime_between_cubes_le_sixteen`.

## Formalization Notes

See `README.md#formalization-notes`: the intermediate
range $17 \le N < \exp(\exp(32.892))$ depends on the unproved explicit inequality $g_n^3 < 16 p_n^2$
(equation (48)), which relies on Corollary 2.2.
-/

@[expose] public section

namespace Papers.arxiv_2004_10528

private lemma exists_prime_between_cubes_witness (N p : ℕ) (hp : p.Prime)
    (hlo : N ^ 3 < p) (hhi : p < (N + 1) ^ 3 - 1) :
    ∃ q : ℕ, q.Prime ∧ N ^ 3 < q ∧ q < (N + 1) ^ 3 - 1 :=
  ⟨p, hp, hlo, hhi⟩

/-- Unconditional verification for $1 \le N \le 16$: for every natural number $N$ with
$1 \le N \le 16$, there exists a prime $p$ satisfying $N^3 < p < (N + 1)^3 - 1$ (proved under
standard Lean axioms). -/
theorem exists_prime_between_cubes_le_sixteen {N : ℕ} (hN1 : 1 ≤ N) (hN16 : N ≤ 16) :
    ∃ p : ℕ, p.Prime ∧ N ^ 3 < p ∧ p < (N + 1) ^ 3 - 1 := by
  have hcases : N = 1 ∨ N = 2 ∨ N = 3 ∨ N = 4 ∨ N = 5 ∨ N = 6 ∨ N = 7 ∨ N = 8 ∨ N = 9 ∨
      N = 10 ∨ N = 11 ∨ N = 12 ∨ N = 13 ∨ N = 14 ∨ N = 15 ∨ N = 16 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
  · exact exists_prime_between_cubes_witness 1 2 (by norm_num) (by decide) (by decide)
  · exact exists_prime_between_cubes_witness 2 11 (by norm_num) (by decide) (by decide)
  · exact exists_prime_between_cubes_witness 3 29 (by norm_num) (by decide) (by decide)
  · exact exists_prime_between_cubes_witness 4 67 (by norm_num) (by decide) (by decide)
  · exact exists_prime_between_cubes_witness 5 127 (by norm_num) (by decide) (by decide)
  · exact exists_prime_between_cubes_witness 6 223 (by norm_num) (by decide) (by decide)
  · exact exists_prime_between_cubes_witness 7 347 (by norm_num) (by decide) (by decide)
  · exact exists_prime_between_cubes_witness 8 521 (by norm_num) (by decide) (by decide)
  · exact exists_prime_between_cubes_witness 9 733 (by norm_num) (by decide) (by decide)
  · exact exists_prime_between_cubes_witness 10 1009 (by norm_num) (by decide) (by decide)
  · exact exists_prime_between_cubes_witness 11 1361 (by norm_num) (by decide) (by decide)
  · exact exists_prime_between_cubes_witness 12 1733 (by norm_num) (by decide) (by decide)
  · exact exists_prime_between_cubes_witness 13 2203 (by norm_num) (by decide) (by decide)
  · exact exists_prime_between_cubes_witness 14 2749 (by norm_num) (by decide) (by decide)
  · exact exists_prime_between_cubes_witness 15 3389 (by norm_num) (by decide) (by decide)
  · exact exists_prime_between_cubes_witness 16 4099 (by norm_num) (by decide) (by decide)

/-- Helper: for any natural number $N \ge 2$, there exists an index $n$ such that
$p_n < N^3 < p_{n+1}$. -/
theorem exists_nthPrime_bracket_cube {N : ℕ} (hN : 2 ≤ N) :
    ∃ n : ℕ, nthPrime n < N ^ 3 ∧ N ^ 3 < nthPrime (n + 1) := by
  set c : ℕ := Nat.count Nat.Prime (N ^ 3)
  have h8 : 8 ≤ N ^ 3 := by simpa using Nat.pow_le_pow_left hN 3
  have hc_pos : 0 < c := by
    have h1 : Nat.count Nat.Prime 3 = 1 := by decide
    have hmono := Nat.count_monotone Nat.Prime (by omega : 3 ≤ N ^ 3)
    omega
  refine ⟨c - 1, ?_, ?_⟩
  · have hlt : c - 1 < Nat.count Nat.Prime (N ^ 3) := by omega
    rw [nthPrime_def]
    exact Nat.nth_lt_of_lt_count hlt
  · have hnot : ¬ (N ^ 3).Prime := by
      intro hp
      have h1 : N ∣ N ^ 3 := ⟨N ^ 2, by ring⟩
      rcases hp.eq_one_or_self_of_dvd N h1 with hN1 | hN3
      · omega
      · have hsq : 4 ≤ N ^ 2 := by simpa using Nat.pow_le_pow_left hN 2
        have hlt : N < N ^ 3 := by
          calc N = N * 1 := (mul_one N).symm
            _ < N * N ^ 2 := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
            _ = N ^ 3 := by ring
        omega
    have hle_nth : N ^ 3 ≤ nthPrime (c - 1 + 1) := by
      by_contra! hlt
      have hsucc_le : nthPrime (c - 1 + 1) + 1 ≤ N ^ 3 := hlt
      have hmono := Nat.count_monotone Nat.Prime hsucc_le
      have hcnt : Nat.count Nat.Prime (nthPrime (c - 1 + 1) + 1) = c - 1 + 1 + 1 := by
        rw [Nat.count_succ, nthPrime_def, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
        simp [Nat.prime_nth_prime]
      omega
    exact lt_of_le_of_ne hle_nth (fun heq ↦ hnot (heq ▸ prime_nthPrime (c - 1 + 1)))

/-- For any natural number $N \ge 2$, if the prime index $n$ bracketing $N^3$
($p_n < N^3 < p_{n+1}$) satisfies $g_n^3 < 16 p_n^2$, then $N^3 < p_{n+1} < (N + 1)^3 - 1$. -/
theorem exists_prime_between_cubes_of_gap_cube_lt {N : ℕ} (hN : 2 ≤ N)
    (hgap : ∀ n : ℕ, nthPrime n < N ^ 3 → N ^ 3 < nthPrime (n + 1) →
      primeGap n ^ 3 < 16 * nthPrime n ^ 2) :
    ∃ p : ℕ, p.Prime ∧ N ^ 3 < p ∧ p < (N + 1) ^ 3 - 1 := by
  obtain ⟨n, hlo, hhi⟩ := exists_nthPrime_bracket_cube hN
  have hcube : primeGap n ^ 3 < 16 * nthPrime n ^ 2 := hgap n hlo hhi
  have hcube_N : primeGap n ^ 3 < 16 * (N ^ 3) ^ 2 := by
    have hpow : nthPrime n ^ 2 < (N ^ 3) ^ 2 := Nat.pow_lt_pow_left hlo (by norm_num)
    nlinarith
  have hgap_lt : primeGap n < 3 * N ^ 2 := by
    by_contra! hle
    have hpow : (3 * N ^ 2) ^ 3 ≤ primeGap n ^ 3 := Nat.pow_le_pow_left hle 3
    have h27 : (3 * N ^ 2) ^ 3 = 27 * (N ^ 3) ^ 2 := by ring
    nlinarith
  have hsucc_lt : nthPrime (n + 1) < (N + 1) ^ 3 - 1 := by
    have hsum : nthPrime (n + 1) = nthPrime n + primeGap n := by
      rw [primeGap_def]
      have hle : nthPrime n ≤ nthPrime (n + 1) := (nthPrime_lt_succ n).le
      omega
    have hexpand : (N + 1) ^ 3 - 1 = N ^ 3 + 3 * N ^ 2 + 3 * N := by
      have h1 : (N + 1) ^ 3 = N ^ 3 + 3 * N ^ 2 + 3 * N + 1 := by ring
      omega
    omega
  exact ⟨nthPrime (n + 1), prime_nthPrime (n + 1), hhi, hsucc_lt⟩

/-- Intended-domain witness at $N = 2$ ($p_3 = 7 < 2^3 < 11 = p_4$): verifies that the
bracketing hypothesis of `exists_prime_between_cubes_of_gap_cube_lt` holds unconditionally for
$N = 2$. -/
theorem witness_cubes_two :
    ∀ n : ℕ, nthPrime n < 2 ^ 3 → 2 ^ 3 < nthPrime (n + 1) →
      primeGap n ^ 3 < 16 * nthPrime n ^ 2 := by
  intro n hlo hhi
  have hn_ge3 : 3 ≤ n := by
    by_contra! hn3
    have hcases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · have h1 : nthPrime (0 + 1) = 3 := by
        rw [nthPrime_def]
        exact Nat.nth_prime_one_eq_three
      omega
    · have h2 : nthPrime (1 + 1) = 5 := by
        rw [nthPrime_def]
        exact Nat.nth_prime_two_eq_five
      omega
    · have h3 : nthPrime (2 + 1) = 7 := by
        rw [nthPrime_def]
        exact Nat.nth_prime_three_eq_seven
      omega
  have hn_le3 : n ≤ 3 := by
    by_contra! hn4
    have h4 : nthPrime 4 = 11 := by rw [nthPrime_def]; exact Nat.nth_prime_four_eq_eleven
    have hmono := strictMono_nthPrime.monotone (by omega : 4 ≤ n)
    omega
  have hn_eq : n = 3 := by omega
  subst hn_eq
  have h3 : nthPrime 3 = 7 := by rw [nthPrime_def]; exact Nat.nth_prime_three_eq_seven
  have h4 : nthPrime 4 = 11 := by rw [nthPrime_def]; exact Nat.nth_prime_four_eq_eleven
  rw [primeGap_def, h3, h4]
  decide

/-- Conditional on $\forall n,\, g_n^3 < 16 p_n^2$, for every natural number $N \ge 1$, there
exists a prime $p$ with $N^3 < p < (N + 1)^3 - 1$. -/
theorem exists_prime_between_cubes_conditional
    (h48 : ∀ n : ℕ, primeGap n ^ 3 < 16 * nthPrime n ^ 2)
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ p : ℕ, p.Prime ∧ N ^ 3 < p ∧ p < (N + 1) ^ 3 - 1 := by
  by_cases h16 : N ≤ 16
  · exact exists_prime_between_cubes_le_sixteen hN h16
  · exact exists_prime_between_cubes_of_gap_cube_lt (by omega) fun n _ _ ↦ h48 n

/-- Unconditional existence of a prime between consecutive cubes for natural numbers
$N \ge \exp(\exp(32.892))$, from `PaperLib.Nat.cullyHugill_dudek_exists_prime_Ioc_two_thirds`
(using the allowlisted `PaperLib` megatheorem
`PaperLib.Chebyshev.cullyHugill_dudek_theta_lt_add_two_thirds`). -/
theorem exists_prime_between_cubes_large {N : ℕ}
    (hN : Real.exp (Real.exp (32892 / 1000)) ≤ (N : ℝ)) :
    ∃ p : ℕ, p.Prime ∧ N ^ 3 < p ∧ p < (N + 1) ^ 3 - 1 := by
  set E : ℝ := Real.exp (32892 / 1000)
  have hN_pos : 0 < (N : ℝ) := lt_of_lt_of_le (Real.exp_pos E) hN
  have hN1 : 1 ≤ N := by
    have hE1 : (1 : ℝ) ≤ Real.exp E := Real.one_le_exp (Real.exp_pos _).le
    exact_mod_cast hE1.trans hN
  have hcube_ge : Real.exp (3 * E) ≤ (N : ℝ) ^ 3 := by
    have hexp_eq : Real.exp (3 * E) = (Real.exp E) ^ 3 := by
      simpa using Real.exp_nat_mul E 3
    rw [hexp_eq]
    exact pow_le_pow_left₀ (Real.exp_pos E).le hN 3
  obtain ⟨p, hp, hlo, hle⟩ := PaperLib.Nat.cullyHugill_dudek_exists_prime_Ioc_two_thirds hcube_ge
  have hrpow_cube : ((N : ℝ) ^ (3 : ℕ)) ^ ((2 : ℝ) / 3) = (N : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
    norm_num
  rw [hrpow_cube] at hle
  have hp_lo : N ^ 3 < p := by exact_mod_cast hlo
  have hp_le_nat : p ≤ N ^ 3 + 3 * N ^ 2 := by exact_mod_cast hle
  have hexpand : (N + 1) ^ 3 - 1 = N ^ 3 + 3 * N ^ 2 + 3 * N := by
    have h1 : (N + 1) ^ 3 = N ^ 3 + 3 * N ^ 2 + 3 * N + 1 := by ring
    omega
  exact ⟨p, hp, hp_lo, by omega⟩

/-- Explicit threshold specialization of `exists_prime_between_cubes_large` for natural numbers
$N \ge 2^{2^{50}}$. -/
theorem exists_prime_between_cubes_of_two_pow_two_pow_fifty_le {N : ℕ}
    (hN : 2 ^ (2 ^ 50) ≤ N) :
    ∃ p : ℕ, p.Prime ∧ N ^ 3 < p ∧ p < (N + 1) ^ 3 - 1 := by
  have he_le : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
  have hlog2_ge : (693 / 1000 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hexp33 : Real.exp (32892 / 1000) ≤ (272 / 100 : ℝ) ^ 33 := by
    calc Real.exp (32892 / 1000)
        ≤ Real.exp 33 := Real.exp_le_exp.mpr (by norm_num)
      _ = (Real.exp 1) ^ 33 := by simp [← Real.exp_nat_mul]
      _ ≤ (272 / 100 : ℝ) ^ 33 := pow_le_pow_left₀ (Real.exp_pos 1).le he_le 33
  have hexponent : Real.exp (32892 / 1000) ≤ ((2 ^ 50 : ℕ) : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    have hnum : (272 / 100 : ℝ) ^ 33 ≤ (2 : ℝ) ^ 50 * (693 / 1000) := by norm_num
    have hmul : (2 : ℝ) ^ 50 * (693 / 1000) ≤ (2 : ℝ) ^ 50 * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2_ge (by positivity)
    linarith
  have hpow_eq : Real.exp (((2 ^ 50 : ℕ) : ℝ) * Real.log 2) = ((2 ^ (2 ^ 50) : ℕ) : ℝ) := by
    rw [Real.exp_nat_mul, Real.exp_log two_pos, Nat.cast_pow, Nat.cast_ofNat]
  have hthresh : Real.exp (Real.exp (32892 / 1000)) ≤ (N : ℝ) :=
    ((Real.exp_le_exp.mpr hexponent).trans_eq hpow_eq).trans (Nat.cast_le.mpr hN)
  exact exists_prime_between_cubes_large hthresh

end Papers.arxiv_2004_10528
