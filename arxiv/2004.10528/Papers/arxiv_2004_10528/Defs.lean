module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madieyna Diouf, "The gap $g_n$ between two
   consecutive primes satisfies $g_n=O({p_n}^{2/3})$", arXiv:2004.10528v2,
   https://arxiv.org/abs/2004.10528v2, DOI: https://doi.org/10.12988/ijcms.2020.91439. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Prime.Nth

import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions and Setup Identities for Consecutive Prime Midpoints

This module formalizes the basic definitions and algebraic identities from Section 2 of Madieyna
Diouf, *The Gap $g_n$ Between Two Consecutive Primes Satisfies* $g_n = \mathcal{O}(p_n^{2/3})$
(`arXiv:2004.10528v2`, *Int. J. Contemp. Math. Sci.*, Vol. 15, 2020, no. 3, 113–120), for pairs of
odd natural numbers $p < q$ and their specialization to odd consecutive primes $p_n < p_{n+1}$.

All declarations are placed inside `namespace Papers.arxiv_2004_10528` and proved in Lean with
standard axioms.

## Main declarations

- `nthPrime`, `primeGap`: the $n$-th prime (0-indexed via `Nat.nth Nat.Prime`) and the consecutive
  prime gap $g_n = p_{n+1} - p_n$.
- `midpoint`, `halfGap`: the midpoint $m = (p + q) / 2$ and half-gap $b = (q - p) / 2$ of odd
  natural numbers $p < q$, satisfying $m - b = p$, $m + b = q$, $p q = m^2 - b^2$, and
  $p q < m^2$.
- `oddMulSet`, `oddMulCount`, `oddMulCount_eq_div`: the set and count of odd multiples of $a$ in
  $(p q, m^2]$, together with its exact quotient formula $\lfloor (m^2 - p q) / (2 a) \rfloor$.
- `alphaMul`, `betaMul`, `isGreatest_alphaMul`, `isGreatest_betaMul`: the largest odd multiples
  $\alpha p$ of $p$ and $\beta q$ of $q$ not exceeding $m^2$, together with the difference
  identity $\beta q - \alpha p = 2 (q c_q - p c_p)$.
- `modOffset`, `midpoint_sq_sub_modOffset_eq_alphaMul`, `midpoint_sq_sub_modOffset_eq_betaMul`:
  the modular remainders $X_p = (m^2 - p) \bmod (2 p)$ and $X_q = (m^2 - q) \bmod (2 q)$
  satisfying $\alpha p = m^2 - X_p$ and $\beta q = m^2 - X_q$.

## Source correspondence

- `main.tex`, Section 2, equations (3)–(10), (18)–(19), and the
  definitions of $m$, $b$, $\alpha p_n$, $\beta p_{n+1}$, $c_n$, $c_{n+1}$, $X_n$, and $X_{n+1}$:
  - Eqs. (3)–(4): `prod_eq_midpoint_sq_sub_halfGap_sq`.
  - Eqs. (5)–(7): `midpoint_sq_sub_prod_eq_halfGap_sq`, `prod_lt_midpoint_sq`.
  - Eqs. (8)–(10): `alphaMul`, `betaMul`, `isGreatest_alphaMul`, `isGreatest_betaMul`,
    `betaMul_sub_alphaMul_eq`.
  - Eqs. (18)–(19): `midpoint_sq_sub_modOffset_eq_alphaMul`,
    `midpoint_sq_sub_modOffset_eq_betaMul`.

## Formalization Notes

None in the setup definitions (the integer midpoint $m = (p_n + p_{n+1}) / 2$ implicitly restricts
Section 2 to odd consecutive primes $p_n \ge 3$, i.e. $n \ge 1$ for 0-indexed `Nat.nth Nat.Prime`).
-/

public section

namespace Papers.arxiv_2004_10528

/-- The $n$-th prime number (0-indexed: `nthPrime 0 = 2`, `nthPrime 1 = 3`, ...). -/
@[expose] noncomputable def nthPrime (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime n

/-- Unfolding lemma for `nthPrime`. -/
theorem nthPrime_def (n : ℕ) : nthPrime n = Nat.nth Nat.Prime n :=
  rfl

/-- The prime gap $g_n = p_{n+1} - p_n$ between the $n$-th and $(n+1)$-th primes. -/
@[expose] noncomputable def primeGap (n : ℕ) : ℕ :=
  nthPrime (n + 1) - nthPrime n

/-- Unfolding lemma for `primeGap`. -/
theorem primeGap_def (n : ℕ) : primeGap n = nthPrime (n + 1) - nthPrime n :=
  rfl

/-- Every `nthPrime n` is prime. -/
theorem prime_nthPrime (n : ℕ) : (nthPrime n).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n

/-- `nthPrime` is strictly monotone increasing. -/
theorem strictMono_nthPrime : StrictMono nthPrime :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

/-- For `1 ≤ n`, `nthPrime n` is at least `3`. -/
theorem three_le_nthPrime {n : ℕ} (hn : 1 ≤ n) : 3 ≤ nthPrime n := by
  have h1 : nthPrime 1 = 3 := by
    rw [nthPrime_def]
    exact Nat.nth_prime_one_eq_three
  exact h1 ▸ strictMono_nthPrime.monotone hn

/-- For `1 ≤ n`, `nthPrime n` is odd. -/
theorem odd_nthPrime {n : ℕ} (hn : 1 ≤ n) : Odd (nthPrime n) :=
  (prime_nthPrime n).odd_of_ne_two (by have := three_le_nthPrime hn; omega)

/-- For every `n`, `nthPrime n < nthPrime (n + 1)`. -/
theorem nthPrime_lt_succ (n : ℕ) : nthPrime n < nthPrime (n + 1) :=
  strictMono_nthPrime (Nat.lt_succ_self n)

/-- For every `n`, `0 < primeGap n`. -/
theorem primeGap_pos (n : ℕ) : 0 < primeGap n := by
  rw [primeGap_def]
  exact Nat.sub_pos_of_lt (nthPrime_lt_succ n)

/-- The midpoint $m = (p + q) / 2$ of two natural numbers $p, q$. -/
@[expose] def midpoint (p q : ℕ) : ℕ :=
  (p + q) / 2

/-- Unfolding lemma for `midpoint`. -/
theorem midpoint_def (p q : ℕ) : midpoint p q = (p + q) / 2 :=
  rfl

/-- The half-gap $b = (q - p) / 2$ of two natural numbers $p, q$. -/
@[expose] def halfGap (p q : ℕ) : ℕ :=
  (q - p) / 2

/-- Unfolding lemma for `halfGap`. -/
theorem halfGap_def (p q : ℕ) : halfGap p q = (q - p) / 2 :=
  rfl

/-- For odd natural numbers $p < q$, `0 < halfGap p q`. -/
theorem halfGap_pos {p q : ℕ} (hp : Odd p) (hq : Odd q) (hpq : p < q) :
    0 < halfGap p q := by
  rcases hp with ⟨k, rfl⟩
  rcases hq with ⟨l, rfl⟩
  rw [halfGap_def]
  omega

/-- For odd natural numbers $p < q$, $m - b = p$. -/
theorem midpoint_sub_halfGap {p q : ℕ} (hp : Odd p) (hq : Odd q) (hpq : p < q) :
    midpoint p q - halfGap p q = p := by
  rcases hp with ⟨k, rfl⟩
  rcases hq with ⟨l, rfl⟩
  rw [midpoint_def, halfGap_def]
  omega

/-- For odd natural numbers $p < q$, $m + b = q$. -/
theorem midpoint_add_halfGap {p q : ℕ} (hp : Odd p) (hq : Odd q) (hpq : p < q) :
    midpoint p q + halfGap p q = q := by
  rcases hp with ⟨k, rfl⟩
  rcases hq with ⟨l, rfl⟩
  rw [midpoint_def, halfGap_def]
  omega

/-- For odd natural numbers $p < q$, $p q = m^2 - b^2$. -/
theorem prod_eq_midpoint_sq_sub_halfGap_sq {p q : ℕ} (hp : Odd p) (hq : Odd q) (hpq : p < q) :
    p * q = midpoint p q ^ 2 - halfGap p q ^ 2 := by
  have h1 := midpoint_sub_halfGap hp hq hpq
  have h2 := midpoint_add_halfGap hp hq hpq
  have hle : halfGap p q ≤ midpoint p q := by
    rcases hp with ⟨k, rfl⟩
    rcases hq with ⟨l, rfl⟩
    rw [midpoint_def, halfGap_def]
    omega
  have hsq : halfGap p q ^ 2 ≤ midpoint p q ^ 2 := Nat.pow_le_pow_left hle 2
  zify [hsq]
  have h1z : (midpoint p q : ℤ) - halfGap p q = p := by omega
  have h2z : (midpoint p q : ℤ) + halfGap p q = q := by omega
  rw [← h1z, ← h2z]
  ring

/-- For odd natural numbers $p < q$, $m^2 - p q = b^2$. -/
theorem midpoint_sq_sub_prod_eq_halfGap_sq {p q : ℕ} (hp : Odd p) (hq : Odd q) (hpq : p < q) :
    midpoint p q ^ 2 - p * q = halfGap p q ^ 2 := by
  have hprod := prod_eq_midpoint_sq_sub_halfGap_sq hp hq hpq
  have h1 : halfGap p q ≤ midpoint p q := by
    rcases hp with ⟨k, rfl⟩
    rcases hq with ⟨l, rfl⟩
    rw [midpoint_def, halfGap_def]
    omega
  have hsq : halfGap p q ^ 2 ≤ midpoint p q ^ 2 := Nat.pow_le_pow_left h1 2
  omega

/-- For odd natural numbers $p < q$, $p q < m^2$. -/
theorem prod_lt_midpoint_sq {p q : ℕ} (hp : Odd p) (hq : Odd q) (hpq : p < q) :
    p * q < midpoint p q ^ 2 := by
  have hsub := midpoint_sq_sub_prod_eq_halfGap_sq hp hq hpq
  have hb : 0 < halfGap p q ^ 2 := Nat.pow_pos (halfGap_pos hp hq hpq)
  omega

/-- The finite set of odd multiples of $a$ strictly between $p q$ and $m^2$. -/
@[expose] def oddMulSet (a p q : ℕ) : Finset ℕ :=
  (Finset.Ioc (p * q) (midpoint p q ^ 2)).filter (fun k ↦ Odd k ∧ a ∣ k)

/-- Unfolding lemma for `oddMulSet`. -/
theorem oddMulSet_def (a p q : ℕ) :
    oddMulSet a p q =
      (Finset.Ioc (p * q) (midpoint p q ^ 2)).filter (fun k ↦ Odd k ∧ a ∣ k) :=
  rfl

/-- Membership characterization for `oddMulSet`. -/
@[simp]
theorem mem_oddMulSet {a p q k : ℕ} :
    k ∈ oddMulSet a p q ↔ p * q < k ∧ k ≤ midpoint p q ^ 2 ∧ Odd k ∧ a ∣ k := by
  simp [oddMulSet_def, and_assoc]

/-- The count $c$ of odd multiples of $a$ strictly between $p q$ and $m^2$. -/
@[expose] def oddMulCount (a p q : ℕ) : ℕ :=
  (oddMulSet a p q).card

/-- Unfolding lemma for `oddMulCount`. -/
theorem oddMulCount_def (a p q : ℕ) :
    oddMulCount a p q = (oddMulSet a p q).card :=
  rfl

private theorem two_mul_dvd_of_odd_of_two_dvd_of_dvd {a d : ℕ} (ha : Odd a)
    (h2 : 2 ∣ d) (had : a ∣ d) : 2 * a ∣ d := by
  rcases had with ⟨t, rfl⟩
  rcases Nat.even_or_odd t with ⟨s, hs⟩ | ⟨s, hs⟩
  · exact ⟨s, by rw [hs]; ring⟩
  · exfalso
    rcases h2 with ⟨u, hu⟩
    rcases ha with ⟨k, rfl⟩
    have hmul : (2 * k + 1) * (2 * s + 1) = 2 * (2 * k * s + k + s) + 1 := by ring
    rw [hs, hmul] at hu
    omega

/-- Exact quotient formula for `oddMulCount`: when $a$ is odd, $0 < a$, $a \mid p q$, and
$p < q$ are odd natural numbers, `oddMulCount a p q = (midpoint p q ^ 2 - p * q) / (2 * a)`. -/
theorem oddMulCount_eq_div {a p q : ℕ} (ha : Odd a) (ha_pos : 0 < a) (had : a ∣ p * q)
    (hp : Odd p) (hq : Odd q) (hpq : p < q) :
    oddMulCount a p q = (midpoint p q ^ 2 - p * q) / (2 * a) := by
  rw [oddMulCount_def]
  have hlt : p * q < midpoint p q ^ 2 := prod_lt_midpoint_sq hp hq hpq
  have hpq_odd : Odd (p * q) := hp.mul hq
  rw [← Finset.card_range ((midpoint p q ^ 2 - p * q) / (2 * a))]
  refine Finset.card_nbij' (fun k ↦ (k - p * q) / (2 * a) - 1)
    (fun j ↦ p * q + 2 * a * (j + 1)) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_coe, mem_oddMulSet] at hk
    obtain ⟨hk_gt, hk_le, hk_odd, hk_dvd⟩ := hk
    have h2 : 2 ∣ k - p * q := by
      rcases hk_odd with ⟨u, hu⟩
      rcases hpq_odd with ⟨v, hv⟩
      exact ⟨u - v, by omega⟩
    have h2a : 2 * a ∣ k - p * q :=
      two_mul_dvd_of_odd_of_two_dvd_of_dvd ha h2 (Nat.dvd_sub hk_dvd had)
    rcases h2a with ⟨t, ht⟩
    have ht_pos : 0 < t := by
      by_contra! ht0
      have : t = 0 := by omega
      subst this
      omega
    have hdiv : (k - p * q) / (2 * a) = t := by
      rw [ht, Nat.mul_div_cancel_left _ (by positivity)]
    have ht_le : t ≤ (midpoint p q ^ 2 - p * q) / (2 * a) := by
      rw [Nat.le_div_iff_mul_le (by positivity), mul_comm, ← ht]
      omega
    dsimp only
    rw [Finset.mem_coe, Finset.mem_range, hdiv]
    omega
  · intro j hj
    rw [Finset.mem_coe, Finset.mem_range] at hj
    have hj1 : (j + 1) * (2 * a) ≤ midpoint p q ^ 2 - p * q :=
      (Nat.le_div_iff_mul_le (by positivity)).mp (by omega)
    have hj2 : 2 * a * (j + 1) ≤ midpoint p q ^ 2 - p * q := by linarith
    have hj_pos : 0 < 2 * a * (j + 1) := by positivity
    dsimp only
    rw [Finset.mem_coe, mem_oddMulSet]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rcases hpq_odd with ⟨v, hv⟩
      refine ⟨v + a * (j + 1), by rw [hv]; ring⟩
    · exact Nat.dvd_add had ⟨2 * (j + 1), by ring⟩
  · intro k hk
    rw [Finset.mem_coe, mem_oddMulSet] at hk
    obtain ⟨hk_gt, _, hk_odd, hk_dvd⟩ := hk
    have h2 : 2 ∣ k - p * q := by
      rcases hk_odd with ⟨u, hu⟩
      rcases hpq_odd with ⟨v, hv⟩
      exact ⟨u - v, by omega⟩
    have h2a : 2 * a ∣ k - p * q :=
      two_mul_dvd_of_odd_of_two_dvd_of_dvd ha h2 (Nat.dvd_sub hk_dvd had)
    rcases h2a with ⟨t, ht⟩
    have ht_pos : 0 < t := by
      by_contra! ht0
      have : t = 0 := by omega
      subst this
      omega
    dsimp only
    rw [ht, Nat.mul_div_cancel_left _ (by positivity)]
    have hsub : t - 1 + 1 = t := by omega
    rw [hsub, ← ht]
    omega
  · intro j _
    dsimp only
    rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by positivity)]
    omega

/-- The largest odd multiple $\alpha p$ of $p$ not exceeding $m^2$, written in the form
$p (q + 2 c_p)$. -/
@[expose] def alphaMul (p q : ℕ) : ℕ :=
  p * (q + 2 * oddMulCount p p q)

/-- Unfolding lemma for `alphaMul`. -/
theorem alphaMul_def (p q : ℕ) : alphaMul p q = p * (q + 2 * oddMulCount p p q) :=
  rfl

/-- The largest odd multiple $\beta q$ of $q$ not exceeding $m^2$, written in the form
$q (p + 2 c_q)$. -/
@[expose] def betaMul (p q : ℕ) : ℕ :=
  q * (p + 2 * oddMulCount q p q)

/-- Unfolding lemma for `betaMul`. -/
theorem betaMul_def (p q : ℕ) : betaMul p q = q * (p + 2 * oddMulCount q p q) :=
  rfl

/-- `alphaMul p q` is odd when `p` and `q` are odd. -/
theorem odd_alphaMul {p q : ℕ} (hp : Odd p) (hq : Odd q) : Odd (alphaMul p q) := by
  rw [alphaMul_def]
  exact hp.mul (hq.add_even (even_two_mul _))

/-- `betaMul p q` is odd when `p` and `q` are odd. -/
theorem odd_betaMul {p q : ℕ} (hp : Odd p) (hq : Odd q) : Odd (betaMul p q) := by
  rw [betaMul_def]
  exact hq.mul (hp.add_even (even_two_mul _))

/-- `p` divides `alphaMul p q`. -/
theorem dvd_alphaMul (p q : ℕ) : p ∣ alphaMul p q :=
  dvd_mul_right p _

/-- `q` divides `betaMul p q`. -/
theorem dvd_betaMul (p q : ℕ) : q ∣ betaMul p q :=
  dvd_mul_right q _

/-- `alphaMul p q` does not exceed `midpoint p q ^ 2`. -/
theorem alphaMul_le_midpoint_sq {p q : ℕ} (hp : Odd p) (hq : Odd q) (hpq : p < q) :
    alphaMul p q ≤ midpoint p q ^ 2 := by
  have hp_pos : 0 < p := hp.pos
  rw [alphaMul_def, oddMulCount_eq_div hp hp_pos (dvd_mul_right p q) hp hq hpq]
  have hmul : 2 * p * ((midpoint p q ^ 2 - p * q) / (2 * p)) ≤ midpoint p q ^ 2 - p * q :=
    Nat.mul_div_le _ _
  have hlt : p * q < midpoint p q ^ 2 := prod_lt_midpoint_sq hp hq hpq
  have hexp : p * (q + 2 * ((midpoint p q ^ 2 - p * q) / (2 * p))) =
      p * q + 2 * p * ((midpoint p q ^ 2 - p * q) / (2 * p)) := by ring
  omega

/-- `betaMul p q` does not exceed `midpoint p q ^ 2`. -/
theorem betaMul_le_midpoint_sq {p q : ℕ} (hp : Odd p) (hq : Odd q) (hpq : p < q) :
    betaMul p q ≤ midpoint p q ^ 2 := by
  have hq_pos : 0 < q := hq.pos
  rw [betaMul_def, oddMulCount_eq_div hq hq_pos (dvd_mul_left q p) hp hq hpq]
  have hmul : 2 * q * ((midpoint p q ^ 2 - p * q) / (2 * q)) ≤ midpoint p q ^ 2 - p * q :=
    Nat.mul_div_le _ _
  have hlt : p * q < midpoint p q ^ 2 := prod_lt_midpoint_sq hp hq hpq
  have hexp : q * (p + 2 * ((midpoint p q ^ 2 - p * q) / (2 * q))) =
      p * q + 2 * q * ((midpoint p q ^ 2 - p * q) / (2 * q)) := by ring
  omega

/-- Adding $2 p$ to `alphaMul p q` strictly exceeds `midpoint p q ^ 2`. -/
theorem midpoint_sq_lt_alphaMul_add_two_mul {p q : ℕ} (hp : Odd p) (hq : Odd q) (hpq : p < q) :
    midpoint p q ^ 2 < alphaMul p q + 2 * p := by
  have hp_pos : 0 < p := hp.pos
  rw [alphaMul_def, oddMulCount_eq_div hp hp_pos (dvd_mul_right p q) hp hq hpq]
  have hrem : midpoint p q ^ 2 - p * q <
      2 * p * ((midpoint p q ^ 2 - p * q) / (2 * p)) + 2 * p := by
    have hlt := Nat.lt_mul_div_succ (midpoint p q ^ 2 - p * q) (by positivity : 0 < 2 * p)
    linarith
  have hlt : p * q < midpoint p q ^ 2 := prod_lt_midpoint_sq hp hq hpq
  have hexp : p * (q + 2 * ((midpoint p q ^ 2 - p * q) / (2 * p))) =
      p * q + 2 * p * ((midpoint p q ^ 2 - p * q) / (2 * p)) := by ring
  omega

/-- Adding $2 q$ to `betaMul p q` strictly exceeds `midpoint p q ^ 2`. -/
theorem midpoint_sq_lt_betaMul_add_two_mul {p q : ℕ} (hp : Odd p) (hq : Odd q) (hpq : p < q) :
    midpoint p q ^ 2 < betaMul p q + 2 * q := by
  have hq_pos : 0 < q := hq.pos
  rw [betaMul_def, oddMulCount_eq_div hq hq_pos (dvd_mul_left q p) hp hq hpq]
  have hrem : midpoint p q ^ 2 - p * q <
      2 * q * ((midpoint p q ^ 2 - p * q) / (2 * q)) + 2 * q := by
    have hlt := Nat.lt_mul_div_succ (midpoint p q ^ 2 - p * q) (by positivity : 0 < 2 * q)
    linarith
  have hlt : p * q < midpoint p q ^ 2 := prod_lt_midpoint_sq hp hq hpq
  have hexp : q * (p + 2 * ((midpoint p q ^ 2 - p * q) / (2 * q))) =
      p * q + 2 * q * ((midpoint p q ^ 2 - p * q) / (2 * q)) := by ring
  omega

/-- `alphaMul p q` is the greatest odd multiple of `p` not exceeding `midpoint p q ^ 2`. -/
theorem isGreatest_alphaMul {p q : ℕ} (hp : Odd p) (hq : Odd q) (hpq : p < q) :
    IsGreatest {k : ℕ | k ≤ midpoint p q ^ 2 ∧ Odd k ∧ p ∣ k} (alphaMul p q) := by
  refine ⟨⟨alphaMul_le_midpoint_sq hp hq hpq, odd_alphaMul hp hq, dvd_alphaMul p q⟩, ?_⟩
  rintro k ⟨hk_le, hk_odd, ⟨m, rfl⟩⟩
  have hodd_m : Odd m := by
    by_contra hm
    rw [Nat.not_odd_iff_even] at hm
    exact Nat.not_odd_iff_even.mpr (hm.mul_left p) hk_odd
  have hodd_a : Odd (q + 2 * oddMulCount p p q) := hq.add_even (even_two_mul _)
  by_contra! hlt
  rw [alphaMul_def] at hlt
  have hm_gt : q + 2 * oddMulCount p p q < m := Nat.lt_of_mul_lt_mul_left hlt
  have hm_ge : q + 2 * oddMulCount p p q + 2 ≤ m := by
    rcases hodd_m with ⟨u, rfl⟩
    rcases hodd_a with ⟨v, hv⟩
    omega
  have hmul : alphaMul p q + 2 * p ≤ p * m := by
    rw [alphaMul_def]
    nlinarith
  have hcontra := midpoint_sq_lt_alphaMul_add_two_mul hp hq hpq
  omega

/-- `betaMul p q` is the greatest odd multiple of `q` not exceeding `midpoint p q ^ 2`. -/
theorem isGreatest_betaMul {p q : ℕ} (hp : Odd p) (hq : Odd q) (hpq : p < q) :
    IsGreatest {k : ℕ | k ≤ midpoint p q ^ 2 ∧ Odd k ∧ q ∣ k} (betaMul p q) := by
  refine ⟨⟨betaMul_le_midpoint_sq hp hq hpq, odd_betaMul hp hq, dvd_betaMul p q⟩, ?_⟩
  rintro k ⟨hk_le, hk_odd, ⟨m, rfl⟩⟩
  have hodd_m : Odd m := by
    by_contra hm
    rw [Nat.not_odd_iff_even] at hm
    exact Nat.not_odd_iff_even.mpr (hm.mul_left q) hk_odd
  have hodd_b : Odd (p + 2 * oddMulCount q p q) := hp.add_even (even_two_mul _)
  by_contra! hlt
  rw [betaMul_def] at hlt
  have hm_gt : p + 2 * oddMulCount q p q < m := Nat.lt_of_mul_lt_mul_left hlt
  have hm_ge : p + 2 * oddMulCount q p q + 2 ≤ m := by
    rcases hodd_m with ⟨u, rfl⟩
    rcases hodd_b with ⟨v, hv⟩
    omega
  have hmul : betaMul p q + 2 * q ≤ q * m := by
    rw [betaMul_def]
    nlinarith
  have hcontra := midpoint_sq_lt_betaMul_add_two_mul hp hq hpq
  omega

/-- For natural numbers $p, q$, $\beta q - \alpha p = 2 (q c_q - p c_p)$ in $\mathbb{Z}$. -/
theorem betaMul_sub_alphaMul_eq (p q : ℕ) :
    (betaMul p q : ℤ) - (alphaMul p q : ℤ) =
      2 * ((q : ℤ) * oddMulCount q p q - (p : ℤ) * oddMulCount p p q) := by
  rw [betaMul_def, alphaMul_def]
  push_cast
  ring

/-- The modular offset $X_a(m) = (m^2 - a) \bmod (2 a)$ measuring the distance from $m^2$ to the
largest odd multiple of $a$ not exceeding $m^2$. -/
@[expose] def modOffset (a m : ℕ) : ℕ :=
  (m ^ 2 - a) % (2 * a)

/-- Unfolding lemma for `modOffset`. -/
theorem modOffset_def (a m : ℕ) : modOffset a m = (m ^ 2 - a) % (2 * a) :=
  rfl

/-- `modOffset a m` is strictly less than `2 * a` whenever `0 < a`. -/
theorem modOffset_lt {a : ℕ} (ha : 0 < a) (m : ℕ) : modOffset a m < 2 * a := by
  rw [modOffset_def]
  exact Nat.mod_lt _ (by positivity)

private theorem eq_largest_oddMul_of_modOffset {a M : ℕ} (ha : Odd a) (ha_pos : 0 < a)
    (ha_le : a ≤ M) {x : ℕ} (hx : IsGreatest {k : ℕ | k ≤ M ∧ Odd k ∧ a ∣ k} x) :
    x = M - (M - a) % (2 * a) := by
  set r : ℕ := (M - a) % (2 * a)
  set d : ℕ := (M - a) / (2 * a)
  have hdiv : 2 * a * d + r = M - a := by
    have := Nat.div_add_mod (M - a) (2 * a)
    omega
  have hr_lt : r < 2 * a := Nat.mod_lt _ (by positivity)
  have hr_le : r ≤ M - a := by omega
  have hy_eq : M - r = a * (2 * d + 1) := by
    have hmul : a * (2 * d + 1) = 2 * a * d + a := by ring
    omega
  have hy_mem : M - r ∈ {k : ℕ | k ≤ M ∧ Odd k ∧ a ∣ k} := by
    refine ⟨Nat.sub_le _ _, ?_, ?_⟩
    · rw [hy_eq]
      exact ha.mul ⟨d, by ring⟩
    · rw [hy_eq]
      exact dvd_mul_right a _
  have hy_le_x : M - r ≤ x := hx.2 hy_mem
  have hx_lt : x < M - r + 2 * a := by
    have := hx.1.1
    omega
  rcases hx.1 with ⟨_, hx_odd, ⟨m, rfl⟩⟩
  have hm_odd : Odd m := by
    by_contra hm
    rw [Nat.not_odd_iff_even] at hm
    exact Nat.not_odd_iff_even.mpr (hm.mul_left a) hx_odd
  have h1 : a * (2 * d + 1) ≤ a * m := by omega
  have h2 : a * m < a * (2 * d + 3) := by
    have hmul : a * (2 * d + 3) = a * (2 * d + 1) + 2 * a := by ring
    omega
  have hm1 : 2 * d + 1 ≤ m := Nat.le_of_mul_le_mul_left h1 ha_pos
  have hm2 : m < 2 * d + 3 := Nat.lt_of_mul_lt_mul_left h2
  have hm_eq : m = 2 * d + 1 := by
    rcases hm_odd with ⟨u, rfl⟩
    omega
  rw [hm_eq, ← hy_eq]

/-- For odd natural numbers $p < q$, $\alpha p = m^2 - X_p$. -/
theorem midpoint_sq_sub_modOffset_eq_alphaMul {p q : ℕ} (hp : Odd p) (hq : Odd q) (hpq : p < q) :
    midpoint p q ^ 2 - modOffset p (midpoint p q) = alphaMul p q := by
  have hp_le_m2 : p ≤ midpoint p q ^ 2 := by
    have hlt := prod_lt_midpoint_sq hp hq hpq
    have h1 : p ≤ p * q := Nat.le_mul_of_pos_right p hq.pos
    omega
  rw [modOffset_def]
  exact (eq_largest_oddMul_of_modOffset hp hp.pos hp_le_m2
    (isGreatest_alphaMul hp hq hpq)).symm

/-- For odd natural numbers $p < q$, $\beta q = m^2 - X_q$. -/
theorem midpoint_sq_sub_modOffset_eq_betaMul {p q : ℕ} (hp : Odd p) (hq : Odd q) (hpq : p < q) :
    midpoint p q ^ 2 - modOffset q (midpoint p q) = betaMul p q := by
  have hq_le_m2 : q ≤ midpoint p q ^ 2 := by
    have hlt := prod_lt_midpoint_sq hp hq hpq
    have h1 : q ≤ p * q := Nat.le_mul_of_pos_left q hp.pos
    omega
  rw [modOffset_def]
  exact (eq_largest_oddMul_of_modOffset hq hq.pos hq_le_m2
    (isGreatest_betaMul hp hq hpq)).symm

end Papers.arxiv_2004_10528
