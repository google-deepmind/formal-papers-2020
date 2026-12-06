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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2004_10528.Defs

import PaperLib.NumberTheory.Prime.ShortIntervalGaps
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Results on Prime Midpoints and Gaps $g_n = \mathcal{O}(p_n^{2/3})$

This module formalizes Section 2 (and the Section 1 preview bounds (1)–(2)) of Madieyna Diouf,
*The Gap $g_n$ Between Two Consecutive Primes Satisfies* $g_n = \mathcal{O}(p_n^{2/3})$
(`arXiv:2004.10528`, *Int. J. Contemp. Math. Sci.*, Vol. 15, 2020, no. 3, 113–120), inside
`namespace Papers.arxiv_2004_10528`. Here $c_{n+1}'$ and $X_{n+1}'$ denote the source's
$c_{n+1}$ and $X_{n+1}$ associated with $p_{n+1}$ in the pair $(p_n, p_{n+1})$ (specifically,
`oddMulCount (nthPrime (n + 1)) (nthPrime n) (nthPrime (n + 1))` and
`modOffset (nthPrime (n + 1)) (midpoint (nthPrime n) (nthPrime (n + 1)))`).

## Main declarations

- **Lemma 1** (`oddMulCount_right_le_left`, `prime_oddMulCount_right_le_left`): $c_q \le c_p$
  for odd natural numbers $p < q$, and $c_{n+1}' \le c_n$ for odd consecutive primes (in Lean with
  standard axioms).
- **Lemma 2** (`betaMul_sub_alphaMul_eq_modOffset_sub`, `prime_betaMul_sub_alphaMul_eq`):
  $\beta q - \alpha p = X_p - X_q$ in $\mathbb{Z}$ (under standard Lean axioms).
- **Corollary 2.1** (`betaMul_sub_alphaMul_lt`, `prime_betaMul_sub_alphaMul_lt`):
  $\beta q - \alpha p < 2 p$ in $\mathbb{Z}$, together with positivity of $X_q$ when $q$ is prime
  (under standard Lean axioms).
- **Corollary 2.2** (`betaMul_sub_alphaMul_eq_two_mul_iff`, `betaMul_sub_alphaMul_lt_of_count_lt`,
  `prime_betaMul_sub_alphaMul_eq_of_gap_sq_lt`, `not_corollary2_2_odd_primes_three_seventeen`):
  exact equivalence $\beta q - \alpha p = 2 c_p (q - p) \iff c_q = c_p$, strict failure when
  $c_q < c_p$, unconditional validity when $g_n^2 < 8 p_n$, and the odd-prime counterexample
  $(p, q) = (3, 17)$ (under standard Lean axioms).
- **Lemma 3** (`oddMulCount_lt_div_of_count_eq`, `oddMulCount_lt_div_of_gap_cube_lt`,
  `not_lemma3_odd_primes_three_seventeen`): conditional deduction of $c_p < p / (q - p)$ from
  $c_q = c_p$, unconditional deduction from $g_n^3 < 8 p_n^2$, and the counterexample $(3, 17)$
  (under standard Lean axioms).
- **Lemma 4** (`odd_pair_gap_lt_two_sqrt`, `primeGap_lt_two_sqrt`):
  $g_n < 2 \sqrt{2 p_n (c_n + 1)}$ (unconditional under standard Lean axioms).
- **Theorem 1** (`primeGap_cube_lt_of_oddMulCount_lt`, `primeGap_isBigO_nthPrime_two_thirds`):
  conditional derivation of $g_n^3 < 16 p_n^2$ from Lemma 3, Lemma 4, and Bertrand's postulate (in
  standard Lean axioms), and the unconditional asymptotic bound $g_n = \mathcal{O}(p_n^{2/3})$
  proved via `PaperLib.Nat.cullyHugill_dudek_exists_prime_Ioc_two_thirds` (using the allowlisted
  `PaperLib.Chebyshev.cullyHugill_dudek_theta_lt_add_two_thirds` pillar in `PaperLib`).

## Source correspondence

- `main.tex`, Section 1, eqs. (1)–(2), and Section 2, eqs. (11)–(49):
  - Lemma 1 (Lemma 2.1), eqs. (11)–(17): `oddMulCount_right_le_left`,
    `prime_oddMulCount_right_le_left`.
  - Lemma 2 (Lemma 2.2), eq. (20): `betaMul_sub_alphaMul_eq_modOffset_sub`,
    `prime_betaMul_sub_alphaMul_eq`.
  - Corollary 2.1 (Corollary 2.2.1), eqs. (21)–(24): `modOffset_right_pos_of_prime`,
    `betaMul_sub_alphaMul_lt`, `prime_betaMul_sub_alphaMul_lt`.
  - Corollary 2.2 (Corollary 2.2.2), eqs. (25)–(31): `betaMul_sub_alphaMul_eq_two_mul_iff`,
    `betaMul_sub_alphaMul_lt_of_count_lt`, `prime_betaMul_sub_alphaMul_eq_of_gap_sq_lt`,
    `not_corollary2_2_odd_primes_three_seventeen`.
  - Lemma 3 (Lemma 2.3), eqs. (2) and (32)–(35): `oddMulCount_lt_div_of_count_eq`,
    `oddMulCount_lt_div_of_gap_cube_lt`, `not_lemma3_odd_primes_three_seventeen`.
  - Lemma 4 (Lemma 2.4), eqs. (1) and (36)–(44): `odd_pair_gap_lt_two_sqrt`, `primeGap_lt_two_sqrt`.
  - Theorem 1 (Theorem 2.1), eqs. (45)–(49): `primeGap_lt_nthPrime`,
    `primeGap_cube_lt_of_oddMulCount_lt`, `primeGap_isBigO_nthPrime_two_thirds`.

## Formalization Notes

See `README.md#formalization-notes` for details on the deduction in Corollary 2.2 (lines
185–210) when $c_{n+1}' < c_n$, and the downstream conditional status of Lemma 3 and equation (48).
-/

@[expose] public section

namespace Papers.arxiv_2004_10528

open Filter

/-! ### Monotonicity of Odd-Multiple Counts -/

/-- For odd natural numbers $p < q$, the number of odd multiples of $q$ in $(p q, m^2]$ is at
most the number of odd multiples of $p$ in $(p q, m^2]$, i.e. $c_q \le c_p$. -/
theorem oddMulCount_right_le_left {p q : ℕ} (hp : Odd p) (hq : Odd q) (hpq : p < q) :
    oddMulCount q p q ≤ oddMulCount p p q := by
  by_contra! hlt
  have hge : oddMulCount p p q + 1 ≤ oddMulCount q p q := hlt
  have h1 : alphaMul p q + 2 * p ≤ q * (p + 2 * oddMulCount q p q) := by
    rw [alphaMul_def]
    have hmul : p * (q + 2 * oddMulCount p p q) ≤ q * (p + 2 * oddMulCount p p q) := by
      have h1' : p * q + 2 * p * oddMulCount p p q ≤ p * q + 2 * q * oddMulCount p p q := by
        nlinarith
      linarith
    have hstep : q * (p + 2 * oddMulCount p p q) + 2 * p ≤ q * (p + 2 * oddMulCount q p q) := by
      have hmul2 : 2 * p ≤ 2 * q := by omega
      have hdiff : 2 * q * (oddMulCount p p q + 1) ≤ 2 * q * oddMulCount q p q :=
        Nat.mul_le_mul_left (2 * q) hge
      linarith
    linarith
  have hbeta_gt : midpoint p q ^ 2 < betaMul p q := by
    rw [betaMul_def]
    exact (midpoint_sq_lt_alphaMul_add_two_mul hp hq hpq).trans_le h1
  exact (betaMul_le_midpoint_sq hp hq hpq).not_gt hbeta_gt

/-- For odd consecutive primes $p_n < p_{n+1}$ ($1 \le n$), the number of odd multiples of
$p_{n+1}$ in $(p_n p_{n+1}, m^2]$ is at most the number of odd multiples of $p_n$ in that
interval. -/
theorem prime_oddMulCount_right_le_left {n : ℕ} (hn : 1 ≤ n) :
    oddMulCount (nthPrime (n + 1)) (nthPrime n) (nthPrime (n + 1)) ≤
      oddMulCount (nthPrime n) (nthPrime n) (nthPrime (n + 1)) :=
  oddMulCount_right_le_left (odd_nthPrime hn) (odd_nthPrime (by omega)) (nthPrime_lt_succ n)

/-! ### Modular Remainder Difference Formula -/

/-- For odd natural numbers $p < q$, $\beta q - \alpha p = X_p - X_q$ in $\mathbb{Z}$. -/
theorem betaMul_sub_alphaMul_eq_modOffset_sub {p q : ℕ} (hp : Odd p) (hq : Odd q) (hpq : p < q) :
    (betaMul p q : ℤ) - (alphaMul p q : ℤ) =
      (modOffset p (midpoint p q) : ℤ) - (modOffset q (midpoint p q) : ℤ) := by
  have ha := midpoint_sq_sub_modOffset_eq_alphaMul hp hq hpq
  have hb := midpoint_sq_sub_modOffset_eq_betaMul hp hq hpq
  have ha_le : modOffset p (midpoint p q) ≤ midpoint p q ^ 2 := by
    have hlt := prod_lt_midpoint_sq hp hq hpq
    have h1 : p ≤ p * q := Nat.le_mul_of_pos_right p hq.pos
    rw [modOffset_def]
    exact (Nat.mod_le _ _).trans (by omega)
  have hb_le : modOffset q (midpoint p q) ≤ midpoint p q ^ 2 := by
    have hlt := prod_lt_midpoint_sq hp hq hpq
    have h1 : q ≤ p * q := Nat.le_mul_of_pos_left q hp.pos
    rw [modOffset_def]
    exact (Nat.mod_le _ _).trans (by omega)
  omega

/-- For odd consecutive primes $p_n < p_{n+1}$ ($1 \le n$),
$\beta p_{n+1} - \alpha p_n = X_n - X_{n+1}'$ in $\mathbb{Z}$. -/
theorem prime_betaMul_sub_alphaMul_eq {n : ℕ} (hn : 1 ≤ n) :
    (betaMul (nthPrime n) (nthPrime (n + 1)) : ℤ) -
        (alphaMul (nthPrime n) (nthPrime (n + 1)) : ℤ) =
      (modOffset (nthPrime n) (midpoint (nthPrime n) (nthPrime (n + 1))) : ℤ) -
        (modOffset (nthPrime (n + 1)) (midpoint (nthPrime n) (nthPrime (n + 1))) : ℤ) :=
  betaMul_sub_alphaMul_eq_modOffset_sub (odd_nthPrime hn) (odd_nthPrime (by omega))
    (nthPrime_lt_succ n)

/-! ### Upper Bound on $\beta q - \alpha p$ -/

/-- When $q$ is prime and $p < q$ are odd natural numbers, $q$ does not divide the midpoint
$m = (p + q) / 2$, and hence $0 < X_q = (m^2 - q) \bmod (2 q)$. -/
theorem modOffset_right_pos_of_prime {p q : ℕ} (hp : Odd p) (hq : Odd q) (hpq : p < q)
    (hq_prime : q.Prime) :
    0 < modOffset q (midpoint p q) := by
  rw [modOffset_def, Nat.pos_iff_ne_zero]
  intro hmod
  have h2q : 2 * q ∣ midpoint p q ^ 2 - q := Nat.dvd_of_mod_eq_zero hmod
  have hq_le : q ≤ midpoint p q ^ 2 := by
    have hlt := prod_lt_midpoint_sq hp hq hpq
    have h1 : q ≤ p * q := Nat.le_mul_of_pos_left q hp.pos
    omega
  have hq_dvd_sub : q ∣ midpoint p q ^ 2 - q := dvd_trans (dvd_mul_left q 2) h2q
  have hq_dvd_sq : q ∣ midpoint p q ^ 2 := by
    have : midpoint p q ^ 2 = midpoint p q ^ 2 - q + q := (Nat.sub_add_cancel hq_le).symm
    rw [this]
    exact Nat.dvd_add hq_dvd_sub dvd_rfl
  have hq_dvd_m : q ∣ midpoint p q := hq_prime.dvd_of_dvd_pow hq_dvd_sq
  have hm_lt : midpoint p q < q := by
    rcases hp with ⟨k, rfl⟩
    rcases hq with ⟨l, rfl⟩
    rw [midpoint_def]
    omega
  have hm_pos : 0 < midpoint p q := by
    rcases hp with ⟨k, rfl⟩
    rcases hq with ⟨l, rfl⟩
    rw [midpoint_def]
    omega
  exact (Nat.le_of_dvd hm_pos hq_dvd_m).not_gt hm_lt

/-- For odd natural numbers $p < q$, $\beta q - \alpha p < 2 p$ in $\mathbb{Z}$. -/
theorem betaMul_sub_alphaMul_lt {p q : ℕ} (hp : Odd p) (hq : Odd q) (hpq : p < q) :
    (betaMul p q : ℤ) - (alphaMul p q : ℤ) < 2 * (p : ℤ) := by
  rw [betaMul_sub_alphaMul_eq_modOffset_sub hp hq hpq]
  have hlt : modOffset p (midpoint p q) < 2 * p := modOffset_lt hp.pos _
  omega

/-- For odd consecutive primes $p_n < p_{n+1}$ ($1 \le n$),
$\beta p_{n+1} - \alpha p_n < 2 p_n$ in $\mathbb{Z}$. -/
theorem prime_betaMul_sub_alphaMul_lt {n : ℕ} (hn : 1 ≤ n) :
    (betaMul (nthPrime n) (nthPrime (n + 1)) : ℤ) -
        (alphaMul (nthPrime n) (nthPrime (n + 1)) : ℤ) <
      2 * (nthPrime n : ℤ) :=
  betaMul_sub_alphaMul_lt (odd_nthPrime hn) (odd_nthPrime (by omega)) (nthPrime_lt_succ n)

/-! ### Exact Characterization and Failure of Equal-Count Substitution -/

/-- For any natural numbers $p, q$ with $q \ne 0$, $\beta q - \alpha p = 2 c_p (q - p)$ holds if
and only if $c_q = c_p$. -/
theorem betaMul_sub_alphaMul_eq_two_mul_iff {p q : ℕ} (hq : q ≠ 0) :
    (betaMul p q : ℤ) - (alphaMul p q : ℤ) =
        2 * (oddMulCount p p q : ℤ) * ((q : ℤ) - (p : ℤ)) ↔
      oddMulCount q p q = oddMulCount p p q := by
  rw [betaMul_sub_alphaMul_eq]
  have hqZ : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hq
  constructor
  · intro h
    have hmul : (q : ℤ) * ((oddMulCount q p q : ℤ) - oddMulCount p p q) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hq0 | hdiff
    · exact absurd hq0 hqZ
    · exact_mod_cast sub_eq_zero.mp hdiff
  · intro h
    rw [h]
    ring

/-- Whenever $c_q < c_p$ (for natural numbers $p, q$ with $0 < q$),
$\beta q - \alpha p < 2 c_p (q - p)$. -/
theorem betaMul_sub_alphaMul_lt_of_count_lt {p q : ℕ} (hq : 0 < q)
    (h_lt : oddMulCount q p q < oddMulCount p p q) :
    (betaMul p q : ℤ) - (alphaMul p q : ℤ) <
      2 * (oddMulCount p p q : ℤ) * ((q : ℤ) - (p : ℤ)) := by
  rw [betaMul_sub_alphaMul_eq]
  have hqZ : (0 : ℤ) < q := Int.natCast_pos.mpr hq
  have hdiff : (oddMulCount q p q : ℤ) + 1 ≤ oddMulCount p p q := by exact_mod_cast h_lt
  nlinarith

/-- Whenever $g_n^2 < 8 p_n$ (for $1 \le n$), both counts $c_n$ and $c_{n+1}'$ vanish, so
$\beta p_{n+1} - \alpha p_n = 2 c_n g_n$ holds unconditionally in that regime. -/
theorem prime_betaMul_sub_alphaMul_eq_of_gap_sq_lt {n : ℕ} (hn : 1 ≤ n)
    (hgap : primeGap n ^ 2 < 8 * nthPrime n) :
    oddMulCount (nthPrime n) (nthPrime n) (nthPrime (n + 1)) = 0 ∧
      (betaMul (nthPrime n) (nthPrime (n + 1)) : ℤ) -
          (alphaMul (nthPrime n) (nthPrime (n + 1)) : ℤ) =
        2 * (oddMulCount (nthPrime n) (nthPrime n) (nthPrime (n + 1)) : ℤ) *
          (primeGap n : ℤ) := by
  set p := nthPrime n
  set q := nthPrime (n + 1)
  have hp : Odd p := odd_nthPrime hn
  have hq : Odd q := odd_nthPrime (by omega)
  have hpq : p < q := nthPrime_lt_succ n
  have hhalf : 2 * halfGap p q = primeGap n := by
    rw [halfGap_def, primeGap_def]
    rcases hp with ⟨k, hk⟩
    rcases hq with ⟨l, hl⟩
    omega
  have hb_sq : halfGap p q ^ 2 < 2 * p := by
    have h4 : (2 * halfGap p q) ^ 2 = 4 * halfGap p q ^ 2 := by ring
    rw [hhalf] at h4
    omega
  have hc_left : oddMulCount p p q = 0 := by
    rw [oddMulCount_eq_div hp hp.pos (dvd_mul_right p q) hp hq hpq,
      midpoint_sq_sub_prod_eq_halfGap_sq hp hq hpq]
    exact Nat.div_eq_of_lt hb_sq
  have hc_right : oddMulCount q p q = 0 := by
    have hle : oddMulCount q p q ≤ oddMulCount p p q := prime_oddMulCount_right_le_left hn
    omega
  have hsub : (q : ℤ) - p = primeGap n := by
    rw [primeGap_def]
    have hle : p ≤ q := hpq.le
    omega
  refine ⟨hc_left, ?_⟩
  rw [← hsub, betaMul_sub_alphaMul_eq_two_mul_iff hq.pos.ne', hc_left, hc_right]

/-- Concrete odd-prime pair $(p, q) = (3, 17)$ demonstrating that the equality
$\beta q - \alpha p = 2 c_p (q - p)$ fails when $c_q < c_p$: here $c_p = 8$, $c_q = 1$, $X_q > 0$,
and $\beta q - \alpha p = -14 \ne 224 = 2 c_p (q - p)$. -/
theorem not_corollary2_2_odd_primes_three_seventeen :
    Nat.Prime 3 ∧ Nat.Prime 17 ∧ Odd 3 ∧ Odd 17 ∧ (3 : ℕ) < 17 ∧
      0 < modOffset 17 (midpoint 3 17) ∧
      oddMulCount 17 3 17 = 1 ∧ oddMulCount 3 3 17 = 8 ∧
      (betaMul 3 17 : ℤ) - (alphaMul 3 17 : ℤ) ≠
        2 * (oddMulCount 3 3 17 : ℤ) * ((17 : ℤ) - 3) := by
  have h17 : oddMulCount 17 3 17 = 1 := by decide
  have h3 : oddMulCount 3 3 17 = 8 := by decide
  refine ⟨by norm_num, by norm_num, by decide, by decide, by decide, ?_, h17, h3, ?_⟩
  · exact modOffset_right_pos_of_prime (by decide) (by decide) (by decide) (by norm_num)
  · rw [betaMul_sub_alphaMul_eq]
    omega

/-! ### Upper Bound on $c_p$ -/

/-- Conditional on $c_q = c_p$, for odd natural numbers $p < q$, $c_p < p / (q - p)$. -/
theorem oddMulCount_lt_div_of_count_eq {p q : ℕ} (hp : Odd p) (hq : Odd q) (hpq : p < q)
    (hc : oddMulCount q p q = oddMulCount p p q) :
    (oddMulCount p p q : ℝ) < (p : ℝ) / ((q : ℝ) - p) := by
  have hcor21 : (betaMul p q : ℝ) - (alphaMul p q : ℝ) < 2 * (p : ℝ) := by
    exact_mod_cast betaMul_sub_alphaMul_lt hp hq hpq
  have hcor22 : (betaMul p q : ℝ) - (alphaMul p q : ℝ) =
      2 * (oddMulCount p p q : ℝ) * ((q : ℝ) - p) := by
    have hZ := (betaMul_sub_alphaMul_eq_two_mul_iff hq.pos.ne').mpr hc
    exact_mod_cast hZ
  have hmul : (oddMulCount p p q : ℝ) * ((q : ℝ) - p) < p := by linarith
  have hgap_pos : (0 : ℝ) < (q : ℝ) - p := sub_pos.mpr (by exact_mod_cast hpq)
  exact (lt_div_iff₀ hgap_pos).mpr hmul

/-- For consecutive odd primes ($1 \le n$) under $g_n^3 < 8 p_n^2$, $c_n < p_n / g_n$. -/
theorem oddMulCount_lt_div_of_gap_cube_lt {n : ℕ} (hn : 1 ≤ n)
    (hcube : primeGap n ^ 3 < 8 * nthPrime n ^ 2) :
    (oddMulCount (nthPrime n) (nthPrime n) (nthPrime (n + 1)) : ℝ) <
      (nthPrime n : ℝ) / (primeGap n : ℝ) := by
  set p := nthPrime n
  set q := nthPrime (n + 1)
  have hp : Odd p := odd_nthPrime hn
  have hq : Odd q := odd_nthPrime (by omega)
  have hpq : p < q := nthPrime_lt_succ n
  have hc_div : oddMulCount p p q = halfGap p q ^ 2 / (2 * p) := by
    rw [oddMulCount_eq_div hp hp.pos (dvd_mul_right p q) hp hq hpq,
      midpoint_sq_sub_prod_eq_halfGap_sq hp hq hpq]
  have hhalf : 2 * halfGap p q = primeGap n := by
    rw [halfGap_def, primeGap_def]
    rcases hp with ⟨k, hk⟩
    rcases hq with ⟨l, hl⟩
    omega
  have hc_mul : 8 * p * oddMulCount p p q ≤ primeGap n ^ 2 := by
    rw [hc_div, ← hhalf]
    have hle : 2 * p * (halfGap p q ^ 2 / (2 * p)) ≤ halfGap p q ^ 2 := Nat.mul_div_le _ _
    linarith
  have hc_strict : oddMulCount p p q * primeGap n < p := by
    have h1 : 8 * p * (oddMulCount p p q * primeGap n) ≤ primeGap n ^ 3 := by
      calc 8 * p * (oddMulCount p p q * primeGap n)
          = (8 * p * oddMulCount p p q) * primeGap n := by ring
        _ ≤ primeGap n ^ 2 * primeGap n := Nat.mul_le_mul_right _ hc_mul
        _ = primeGap n ^ 3 := by ring
    have h2 : 8 * p * (oddMulCount p p q * primeGap n) < 8 * p * p := by
      have hp2 : p ^ 2 = p * p := by ring
      linarith
    exact Nat.lt_of_mul_lt_mul_left h2
  have hgap_pos : (0 : ℝ) < (primeGap n : ℝ) := by exact_mod_cast primeGap_pos n
  rw [lt_div_iff₀ hgap_pos]
  exact_mod_cast hc_strict

/-- Concrete odd-prime pair $(p, q) = (3, 17)$ showing that $c_p < p / (q - p)$ also fails for
non-consecutive odd primes when $c_q < c_p$: here $c_p = 8 \not< 3 / 14$. -/
theorem not_lemma3_odd_primes_three_seventeen :
    ¬ ((oddMulCount 3 3 17 : ℝ) < (3 : ℝ) / ((17 : ℝ) - 3)) := by
  have h3 : oddMulCount 3 3 17 = 8 := by decide
  rw [h3]
  norm_num

/-! ### Square-Root Gap Bound -/

/-- For odd natural numbers $p < q$, $q - p < 2 \sqrt{2 p (c_p + 1)}$. -/
theorem odd_pair_gap_lt_two_sqrt {p q : ℕ} (hp : Odd p) (hq : Odd q) (hpq : p < q) :
    (q : ℝ) - p < 2 * Real.sqrt (2 * (p : ℝ) * (oddMulCount p p q + 1)) := by
  have hlt : midpoint p q ^ 2 < alphaMul p q + 2 * p :=
    midpoint_sq_lt_alphaMul_add_two_mul hp hq hpq
  have hsub_eq : midpoint p q ^ 2 - p * q = halfGap p q ^ 2 :=
    midpoint_sq_sub_prod_eq_halfGap_sq hp hq hpq
  have hprod_le : p * q ≤ midpoint p q ^ 2 := (prod_lt_midpoint_sq hp hq hpq).le
  have halpha_eq : alphaMul p q + 2 * p - p * q = 2 * p * (oddMulCount p p q + 1) := by
    rw [alphaMul_def]
    have hmul : p * (q + 2 * oddMulCount p p q) + 2 * p =
        p * q + 2 * p * (oddMulCount p p q + 1) := by ring
    omega
  have hnat : halfGap p q ^ 2 < 2 * p * (oddMulCount p p q + 1) := by omega
  have hhalf_eq : (2 : ℝ) * (halfGap p q : ℝ) = (q : ℝ) - p := by
    have hnat2 : 2 * halfGap p q = q - p := by
      rw [halfGap_def]
      rcases hp with ⟨k, rfl⟩
      rcases hq with ⟨l, rfl⟩
      omega
    have hcast : ((2 * halfGap p q : ℕ) : ℝ) = ((q - p : ℕ) : ℝ) := by rw [hnat2]
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hpq.le] at hcast
    exact hcast
  have hsq : ((q : ℝ) - p) ^ 2 < (2 * Real.sqrt (2 * (p : ℝ) * (oddMulCount p p q + 1))) ^ 2 := by
    have hreal : ((halfGap p q : ℝ) ^ 2) < 2 * (p : ℝ) * ((oddMulCount p p q : ℝ) + 1) := by
      exact_mod_cast hnat
    have hnonneg : 0 ≤ 2 * (p : ℝ) * ((oddMulCount p p q : ℝ) + 1) := by positivity
    rw [mul_pow, Real.sq_sqrt hnonneg, ← hhalf_eq]
    nlinarith
  have hrhs_pos : 0 ≤ 2 * Real.sqrt (2 * (p : ℝ) * (oddMulCount p p q + 1)) := by positivity
  exact lt_of_pow_lt_pow_left₀ 2 hrhs_pos hsq

/-- For odd consecutive primes $p_n < p_{n+1}$ ($1 \le n$), $g_n < 2 \sqrt{2 p_n (c_n + 1)}$
(proved unconditionally under standard Lean axioms). -/
theorem primeGap_lt_two_sqrt {n : ℕ} (hn : 1 ≤ n) :
    (primeGap n : ℝ) <
      2 * Real.sqrt (2 * (nthPrime n : ℝ) *
        (oddMulCount (nthPrime n) (nthPrime n) (nthPrime (n + 1)) + 1)) := by
  have h := odd_pair_gap_lt_two_sqrt (odd_nthPrime hn) (odd_nthPrime (by omega))
    (nthPrime_lt_succ n)
  have hgap : (primeGap n : ℝ) = (nthPrime (n + 1) : ℝ) - nthPrime n := by
    rw [primeGap_def, Nat.cast_sub (nthPrime_lt_succ n).le]
  rwa [hgap]

/-! ### Explicit Cubic Bound and $g_n = \mathcal{O}(p_n^{2/3})$ -/

/-- Bertrand's postulate bound for consecutive primes: $g_n < p_n$ for every $n$. -/
theorem primeGap_lt_nthPrime (n : ℕ) : primeGap n < nthPrime n := by
  have hp_pos : nthPrime n ≠ 0 := (prime_nthPrime n).ne_zero
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (nthPrime n) hp_pos
  have hsucc_le : nthPrime (n + 1) ≤ p := by
    by_contra! hp_lt
    have hlt_nth : Nat.nth Nat.Prime (Nat.count Nat.Prime p) < Nat.nth Nat.Prime (n + 1) := by
      rwa [Nat.nth_count hp]
    have hcnt : Nat.count Nat.Prime p < n + 1 :=
      (strictMono_nthPrime.lt_iff_lt).mp hlt_nth
    have hp_le : p ≤ nthPrime n := by
      rw [nthPrime_def, ← Nat.nth_count hp]
      exact strictMono_nthPrime.monotone (Nat.lt_succ_iff.mp hcnt)
    omega
  have hlt_two_mul : p < 2 * nthPrime n := by
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have h2 : 2 ≤ nthPrime n := (prime_nthPrime n).two_le
    have hne2 : p ≠ 2 := by omega
    have h2dvd : 2 ∣ p := ⟨nthPrime n, heq⟩
    exact hne2 ((hp.eq_one_or_self_of_dvd 2 h2dvd).resolve_left (by decide)).symm
  have hlt_succ : nthPrime n < nthPrime (n + 1) := nthPrime_lt_succ n
  rw [primeGap_def]
  omega

/-- Conditional on $c_n < p_n / g_n$, combining the square-root gap bound with Bertrand's
postulate yields $g_n^3 < 16 p_n^2$ for every $1 \le n$. -/
theorem primeGap_cube_lt_of_oddMulCount_lt {n : ℕ} (hn : 1 ≤ n)
    (hlem3 : (oddMulCount (nthPrime n) (nthPrime n) (nthPrime (n + 1)) : ℝ) <
      (nthPrime n : ℝ) / (primeGap n : ℝ)) :
    primeGap n ^ 3 < 16 * nthPrime n ^ 2 := by
  set p := nthPrime n
  set g := primeGap n
  set c := oddMulCount p p (nthPrime (n + 1))
  have hg_pos : (0 : ℝ) < g := by exact_mod_cast primeGap_pos n
  have hbert : (g : ℝ) < p := by exact_mod_cast primeGap_lt_nthPrime n
  have hone_lt : (1 : ℝ) < (p : ℝ) / g := (one_lt_div hg_pos).mpr hbert
  have htwo_div : 2 * (p : ℝ) / g = (p : ℝ) / g + (p : ℝ) / g := by ring
  have hc1 : (c : ℝ) + 1 < 2 * (p : ℝ) / g := by linarith
  have hlem4 : (g : ℝ) < 2 * Real.sqrt (2 * (p : ℝ) * ((c : ℝ) + 1)) :=
    primeGap_lt_two_sqrt hn
  have hsqrt_lt : Real.sqrt (2 * (p : ℝ) * ((c : ℝ) + 1)) < Real.sqrt (4 * (p : ℝ) ^ 2 / g) := by
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast (prime_nthPrime n).pos
    have hmul : 2 * (p : ℝ) * ((c : ℝ) + 1) < 2 * (p : ℝ) * (2 * (p : ℝ) / g) :=
      mul_lt_mul_of_pos_left hc1 (by positivity)
    linarith [show 2 * (p : ℝ) * (2 * (p : ℝ) / g) = 4 * (p : ℝ) ^ 2 / g by ring]
  have hg_lt : (g : ℝ) < 2 * Real.sqrt (4 * (p : ℝ) ^ 2 / g) := by linarith
  have hsq : (g : ℝ) ^ 2 < 16 * (p : ℝ) ^ 2 / g := by
    have hpow : (g : ℝ) ^ 2 < (2 * Real.sqrt (4 * (p : ℝ) ^ 2 / g)) ^ 2 :=
      pow_lt_pow_left₀ hg_lt (by positivity) (by norm_num : 2 ≠ 0)
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hpow
    linarith [show (2 : ℝ) ^ 2 * (4 * (p : ℝ) ^ 2 / g) = 16 * (p : ℝ) ^ 2 / g by ring]
  have hcubeR : (g : ℝ) ^ 3 < 16 * (p : ℝ) ^ 2 := by
    have hmul := (lt_div_iff₀ hg_pos).mp hsq
    linarith [show (g : ℝ) ^ 2 * g = (g : ℝ) ^ 3 by ring]
  exact_mod_cast hcubeR

/-- The consecutive prime gap satisfies $g_n = \mathcal{O}(p_n^{2/3})$ as $n \to \infty$, proved
from `PaperLib.Nat.cullyHugill_dudek_exists_prime_Ioc_two_thirds` (using the allowlisted
`PaperLib` megatheorem `PaperLib.Chebyshev.cullyHugill_dudek_theta_lt_add_two_thirds`). -/
theorem primeGap_isBigO_nthPrime_two_thirds :
    (fun n : ℕ ↦ (primeGap n : ℝ)) =O[atTop] fun n : ℕ ↦ (nthPrime n : ℝ) ^ ((2 : ℝ) / 3) := by
  refine Asymptotics.IsBigO.of_bound 3 ?_
  have htend : Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ)) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun B ↦ ?_
    refine ⟨Nat.ceil B + 1, fun n hn ↦ ?_⟩
    have hle : n + 2 ≤ nthPrime n := Nat.add_two_le_nth_prime n
    have hceil : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
    have hleR : (n : ℝ) + 2 ≤ (nthPrime n : ℝ) := by exact_mod_cast hle
    have hnR : (Nat.ceil B : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  filter_upwards [htend.eventually_ge_atTop (Real.exp (3 * Real.exp (32892 / 1000)))] with n hn
  obtain ⟨p, hp, hgt, hle⟩ := PaperLib.Nat.cullyHugill_dudek_exists_prime_Ioc_two_thirds hn
  have hpn_lt : nthPrime n < p := by exact_mod_cast hgt
  have hsucc_le : nthPrime (n + 1) ≤ p := by
    by_contra! hp_lt
    have hlt_nth : Nat.nth Nat.Prime (Nat.count Nat.Prime p) < Nat.nth Nat.Prime (n + 1) := by
      rwa [Nat.nth_count hp]
    have hcnt : Nat.count Nat.Prime p < n + 1 :=
      (strictMono_nthPrime.lt_iff_lt).mp hlt_nth
    have hp_le : p ≤ nthPrime n := by
      rw [nthPrime_def, ← Nat.nth_count hp]
      exact strictMono_nthPrime.monotone (Nat.lt_succ_iff.mp hcnt)
    omega
  have hgap_le : (primeGap n : ℝ) ≤ 3 * (nthPrime n : ℝ) ^ ((2 : ℝ) / 3) := by
    have hgap_nat : primeGap n ≤ p - nthPrime n := by
      rw [primeGap_def]
      omega
    have hp_sub : (p : ℝ) - (nthPrime n : ℝ) ≤ 3 * (nthPrime n : ℝ) ^ ((2 : ℝ) / 3) := by linarith
    have hle_sub : (primeGap n : ℝ) ≤ (p : ℝ) - (nthPrime n : ℝ) := by
      have h1 : (primeGap n : ℝ) ≤ ((p - nthPrime n : ℕ) : ℝ) := by exact_mod_cast hgap_nat
      have h2 : ((p - nthPrime n : ℕ) : ℝ) = (p : ℝ) - (nthPrime n : ℝ) := by
        rw [Nat.cast_sub hpn_lt.le]
      linarith
    exact hle_sub.trans hp_sub
  have hrpow_nn : 0 ≤ (nthPrime n : ℝ) ^ ((2 : ℝ) / 3) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrpow_nn]
  exact hgap_le

/-- Intended-domain witness at $n = 1$ ($p_1 = 3$, $p_2 = 5$, $g_1 = 2$): verifies that
$g_1^2 < 8 p_1$, $c_2' = c_1 = 0$, the equal-count formula, $c_1 < p_1 / g_1$, and
$g_1^3 < 16 p_1^2$ all hold simultaneously on actual consecutive odd primes. -/
theorem witness_consecutive_primes_three_five :
    nthPrime 1 = 3 ∧ nthPrime 2 = 5 ∧ primeGap 1 = 2 ∧
      oddMulCount (nthPrime 2) (nthPrime 1) (nthPrime 2) =
        oddMulCount (nthPrime 1) (nthPrime 1) (nthPrime 2) ∧
      (oddMulCount (nthPrime 1) (nthPrime 1) (nthPrime 2) : ℝ) <
        (nthPrime 1 : ℝ) / (primeGap 1 : ℝ) ∧
      primeGap 1 ^ 3 < 16 * nthPrime 1 ^ 2 := by
  have hp1 : nthPrime 1 = 3 := by
    rw [nthPrime_def]
    exact Nat.nth_prime_one_eq_three
  have hp2 : nthPrime 2 = 5 := by
    rw [nthPrime_def]
    exact Nat.nth_prime_two_eq_five
  have hg1 : primeGap 1 = 2 := by
    rw [primeGap_def, hp1, hp2]
  have hc : oddMulCount 3 3 5 = 0 ∧
      (betaMul 3 5 : ℤ) - alphaMul 3 5 = 2 * (oddMulCount 3 3 5 : ℤ) * (primeGap 1 : ℤ) := by
    have h := prime_betaMul_sub_alphaMul_eq_of_gap_sq_lt (n := 1) (by decide)
      (by rw [hp1, hg1]; decide)
    simpa only [hp1, hp2] using h
  have hc_right : oddMulCount 5 3 5 = 0 := by
    have hle := prime_oddMulCount_right_le_left (n := 1) (by decide)
    rw [hp1, hp2] at hle
    omega
  refine ⟨hp1, hp2, hg1, ?_, ?_, ?_⟩
  · rw [hp1, hp2, hc_right, hc.1]
  · rw [hp1, hp2, hg1, hc.1]
    norm_num
  · rw [hp1, hg1]
    decide

end Papers.arxiv_2004_10528
