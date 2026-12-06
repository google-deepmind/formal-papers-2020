module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Keller, Andrew Misseldine, Max
   Sullivan, "Counting Schur Rings over Cyclic Groups of Semi-prime Order", arXiv:2005.06373,
   https://arxiv.org/abs/2005.06373, DOI: https://doi.org/10.65908/gja.2026.8416.1028. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2005_06373.Semiprime

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2005_06373.SubgroupCounting
import Papers.arxiv_2005_06373.ZMod15Bound

/-!
# Semiprime Corollaries, Safe Primes, and Table 1.1 for `arXiv:2005.06373`

This module formalizes the Section 1 corollaries of Theorem 1.1, the safe-prime specializations,
and all 30 entries of Table 1.1 from Keller, Misseldine, and Sullivan, *Counting Schur Rings over
Cyclic Groups of Semi-prime Order* (`arXiv:2005.06373`). The positive `schurRingCount` formulas are
derived from Theorem 1.1 (`Papers.arxiv_2005_06373.Semiprime`) via the Leung--Man--Hendrickson
cyclic classification theorem (proved in `PaperLib` under standard Lean axioms); both errata
counterexamples (`cor_main_two_pow_j_counterexample` and `cor_five_mul_prime_two_counterexample`)
are proved directly without invoking the cyclic classification theorem.

## Main declarations

* `schurRingCount_semiprime_odd_coprime_nat`, `schurRingCount_semiprime_odd_coprime`: repaired
  **Corollary 1.2**, replacing the printed exponent `2^i` (or `2^j`) by
  $\phi(2^j) = 2^{j-1}$ for $1 \le j \le \min(k, \ell)$, together with the counterexample
  `cor_main_two_pow_j_counterexample` at $(p, q) = (3, 5)$.
* `schurRingCount_two_mul_prime`: **Corollary 1.3**, $\Omega(2p) = 3x + 1$.
* `schurRingCount_three_mul_prime_nat`, `schurRingCount_three_mul_prime`,
  `schurRingCount_three_mul_prime_mod_four`: **Corollary 1.4**.
* `schurRingCount_five_mul_prime_nat`, `schurRingCount_five_mul_prime`,
  `schurRingCount_five_mul_prime_mod_four`: repaired **Corollary 1.5** with
  explicit side condition `p ≠ 2`, together with the counterexample
  `cor_five_mul_prime_two_counterexample` at `p = 2`.
* `IsSafePrime`, `schurRingCount_safe_mul_safe`, `schurRingCount_two_mul_safe`,
  `schurRingCount_three_mul_safe`, `schurRingCount_five_mul_safe`: safe-prime specializations
  ($53, 13, 27, 41$) and the Section 1 footnote 2 remark `card_divisors_five_sub_one`.
* `schurRingCount_91` and `table_semiprime_values`: all 30 entries of **Table 1.1** for squarefree
  semiprimes $pq < 100$.

## Source correspondence

* `main.tex` (`arXiv:2005.06373`):
  - Section 1, Corollary 1.2, Corollary 1.3,
    Corollary 1.4, Corollary 1.5, safe-prime prose and
    footnote 2, and Table 1.1.

## Formalization Notes

* In Corollary 1.2, the printed sum uses $2^i$ (with unbound index $i$,
  where the summation index is $j$) rather than $\phi(2^j) = 2^{j-1}$. At $(p, q) = (3, 5)$,
  $\Omega(15) = 21$ whereas replacing $2^{j-1}$ by $2^j$ gives $23$
  (`cor_main_two_pow_j_counterexample`).
* In Corollary 1.5, the hypothesis $p \neq 2$ is omitted. At $p = 2 = 2^0 \cdot
  1 + 1$, $\Omega(10) = 10$ whereas the formula evaluates to $8$
  (`cor_five_mul_prime_two_counterexample`).
-/

public section

namespace Papers.arxiv_2005_06373

section OddCoprimeCorollary

private lemma exists_two_pow_mul_odd {m : ℕ} (hm : m ≠ 0) :
    ∃ k a : ℕ, Odd a ∧ m = 2 ^ k * a := by
  refine ⟨m.factorization 2, ordCompl[2] m, ?_, (Nat.ordProj_mul_ordCompl_eq_self m 2).symm⟩
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  exact Nat.not_dvd_ordCompl Nat.prime_two hm

private lemma card_divisors_two_pow_mul_odd {k a : ℕ} (ha : Odd a) :
    (2 ^ k * a).divisors.card = (k + 1) * a.divisors.card := by
  have hcop2 : Nat.Coprime 2 a := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two, ← even_iff_two_dvd]
    exact Nat.not_even_iff_odd.mpr ha
  rw [(hcop2.pow_left k).card_divisors_mul, Nat.divisors_prime_pow Nat.prime_two k,
    Finset.card_map, Finset.card_range]

private lemma sum_range_totient_two_pow (k ℓ : ℕ) :
    (∑ j ∈ Finset.range (min k ℓ + 1),
        Nat.totient (2 ^ j) * (k - j + 1) * (ℓ - j + 1)) =
      (k + 1) * (ℓ + 1) +
        ∑ j ∈ Finset.Icc 1 (min k ℓ), 2 ^ (j - 1) * (k - j + 1) * (ℓ - j + 1) := by
  rw [Finset.sum_range_succ', pow_zero, Nat.totient_one, Nat.sub_zero, Nat.sub_zero, one_mul,
    add_comm]
  congr 1
  refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · intro _ _ _ _ h
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j _
    rw [Nat.totient_prime_pow_succ Nat.prime_two j, Nat.add_sub_cancel]
    ring

private lemma prod_pow_factorization_subset {m : ℕ} {S : Finset ℕ} (hm : m ≠ 0)
    (hsub : m.primeFactors ⊆ S) : (∏ x ∈ S, x ^ m.factorization x) = m := by
  have h : (∏ x ∈ S, x ^ m.factorization x) = ∏ x ∈ m.primeFactors, x ^ m.factorization x := by
    refine (Finset.prod_subset hsub fun x _ hx ↦ ?_).symm
    have hz : m.factorization x = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      exact hx
    rw [hz, pow_zero]
  rw [h, ← Nat.support_factorization, ← Finsupp.prod, Nat.prod_factorization_pow_eq_self hm]

private lemma prod_factorization_succ_subset {m : ℕ} {S : Finset ℕ} (hm : m ≠ 0)
    (hsub : m.primeFactors ⊆ S) : (∏ x ∈ S, (m.factorization x + 1)) = m.divisors.card := by
  rw [Nat.card_divisors hm]
  refine (Finset.prod_subset hsub fun x _ hx ↦ ?_).symm
  have hz : m.factorization x = 0 := by
    rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
    exact hx
  rw [hz, zero_add]

private lemma schurRingCount_semiprime_odd_coprime_aux {p q k ℓ a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : Odd a) (hb : Odd b) (hab : Nat.Coprime a b)
    (hp_eq : p = 2 ^ k * a + 1) (hq_eq : q = 2 ^ ℓ * b + 1) :
    schurRingCount (p * q) =
      (3 * (k + 1) * (ℓ + 1) +
        ∑ j ∈ Finset.Icc 1 (min k ℓ), 2 ^ (j - 1) * (k - j + 1) * (ℓ - j + 1)) *
          (a.divisors.card * b.divisors.card) + 1 := by
  classical
  have ha_ne : a ≠ 0 := ha.pos.ne'
  have hb_ne : b ≠ 0 := hb.pos.ne'
  have h2_not_dvd : ¬ (2 ∣ a * b) := by
    rw [← even_iff_two_dvd]
    exact Nat.not_even_iff_odd.mpr (ha.mul hb)
  let S : Finset ℕ := (a * b).primeFactors
  let e : Fin S.card ≃ S := S.equivFin.symm
  let r : Fin (S.card + 1) → ℕ := Fin.cons 2 (fun i ↦ (e i).1)
  let K : Fin (S.card + 1) → ℕ := Fin.cons k (fun i ↦ a.factorization (e i).1)
  let L : Fin (S.card + 1) → ℕ := Fin.cons ℓ (fun i ↦ b.factorization (e i).1)
  have hr : ∀ i, (r i).Prime :=
    Fin.cases Nat.prime_two (fun j ↦ Nat.prime_of_mem_primeFactors (e j).2)
  have hr_inj : Function.Injective r := by
    intro i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · refine Fin.cases (fun _ ↦ rfl) (fun j' hij ↦ ?_) j
      exfalso
      have h : 2 = (e j').1 := by simpa [r] using hij
      exact h2_not_dvd (Nat.dvd_of_mem_primeFactors (h ▸ (e j').2))
    · refine Fin.cases (fun hij ↦ ?_) (fun j' hij ↦ ?_) j
      · exfalso
        have h : 2 = (e i').1 := by simpa [r] using hij.symm
        exact h2_not_dvd (Nat.dvd_of_mem_primeFactors (h ▸ (e i').2))
      · have hval : (e i').1 = (e j').1 := by simpa [r] using hij
        exact congrArg Fin.succ (e.injective (Subtype.ext hval))
  have hprod_equiv : ∀ f : ℕ → ℕ, (∏ i : Fin S.card, f (e i).1) = ∏ x ∈ S, f x := fun f ↦ by
    rw [Fintype.prod_equiv e (fun i ↦ f (e i).1) (fun x : S ↦ f x.1) (fun _ ↦ rfl),
      Finset.prod_coe_sort]
  have ha_sub : a.primeFactors ⊆ S :=
    Nat.primeFactors_mono (dvd_mul_right a b) (mul_ne_zero ha_ne hb_ne)
  have hb_sub : b.primeFactors ⊆ S :=
    Nat.primeFactors_mono (dvd_mul_left b a) (mul_ne_zero ha_ne hb_ne)
  have hp_prod : p = (∏ i, r i ^ K i) + 1 := by
    rw [Fin.prod_univ_succ]
    change p = 2 ^ k * (∏ i : Fin S.card, (e i).1 ^ a.factorization (e i).1) + 1
    rw [hprod_equiv (fun x ↦ x ^ a.factorization x), prod_pow_factorization_subset ha_ne ha_sub]
    exact hp_eq
  have hq_prod : q = (∏ i, r i ^ L i) + 1 := by
    rw [Fin.prod_univ_succ]
    change q = 2 ^ ℓ * (∏ i : Fin S.card, (e i).1 ^ b.factorization (e i).1) + 1
    rw [hprod_equiv (fun x ↦ x ^ b.factorization x), prod_pow_factorization_subset hb_ne hb_sub]
    exact hq_eq
  have hmain := schurRingCount_semiprime hp hq hpq hr_inj hr hp_prod hq_prod
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ] at hmain
  have hmin_zero : ∀ i : Fin S.card, min (K i.succ) (L i.succ) = 0 := by
    intro i
    by_contra hne
    have hK_pos : 0 < a.factorization (e i).1 := by
      simpa [K] using lt_of_lt_of_le (Nat.pos_of_ne_zero hne) (min_le_left _ _)
    have hL_pos : 0 < b.factorization (e i).1 := by
      simpa [L] using lt_of_lt_of_le (Nat.pos_of_ne_zero hne) (min_le_right _ _)
    have hdvd_a : (e i).1 ∣ a := Nat.dvd_of_mem_primeFactors (by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega)
    have hdvd_b : (e i).1 ∣ b := Nat.dvd_of_mem_primeFactors (by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega)
    exact (Nat.prime_of_mem_primeFactors (e i).2).not_dvd_one
      (hab.gcd_eq_one ▸ Nat.dvd_gcd hdvd_a hdvd_b)
  have htail_sum : (∏ i : Fin S.card,
      ∑ j ∈ Finset.range (min (K i.succ) (L i.succ) + 1),
        Nat.totient (r i.succ ^ j) * (K i.succ - j + 1) * (L i.succ - j + 1)) =
      ∏ i : Fin S.card, (K i.succ + 1) * (L i.succ + 1) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hmin_zero i]
    simp
  have htail_div : (∏ i : Fin S.card, (K i.succ + 1) * (L i.succ + 1)) =
      a.divisors.card * b.divisors.card := by
    rw [Finset.prod_mul_distrib]
    change (∏ i : Fin S.card, (a.factorization (e i).1 + 1)) *
        (∏ i : Fin S.card, (b.factorization (e i).1 + 1)) = a.divisors.card * b.divisors.card
    rw [hprod_equiv (fun x ↦ a.factorization x + 1), hprod_equiv (fun x ↦ b.factorization x + 1),
      prod_factorization_succ_subset ha_ne ha_sub, prod_factorization_succ_subset hb_ne hb_sub]
  rw [htail_sum, htail_div] at hmain
  have h0 : (∑ j ∈ Finset.range (min (K 0) (L 0) + 1),
      Nat.totient (r 0 ^ j) * (K 0 - j + 1) * (L 0 - j + 1)) =
      (k + 1) * (ℓ + 1) +
        ∑ j ∈ Finset.Icc 1 (min k ℓ), 2 ^ (j - 1) * (k - j + 1) * (ℓ - j + 1) := by
    simpa [r, K, L] using sum_range_totient_two_pow k ℓ
  rw [h0] at hmain
  change schurRingCount (p * q) = _ at hmain
  rw [show K 0 = k from rfl, show L 0 = ℓ from rfl] at hmain
  rw [hmain]
  ring

/-- Cleared-denominator natural-number form of the semiprime Schur ring counting formula for
coprime odd parts: for distinct primes $p = 2^k a + 1$ and $q = 2^\ell b + 1$ with odd coprime
integers $a, b$,
$$\Omega(pq)(k+1)(\ell+1) = \left(3(k+1)(\ell+1) +
  \sum_{j=1}^{\min(k,\ell)} 2^{j-1}(k-j+1)(\ell-j+1)\right) d(p-1)d(q-1) + (k+1)(\ell+1).$$ -/
theorem schurRingCount_semiprime_odd_coprime_nat {p q k ℓ a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : Odd a) (hb : Odd b) (hab : Nat.Coprime a b)
    (hp_eq : p = 2 ^ k * a + 1) (hq_eq : q = 2 ^ ℓ * b + 1) :
    schurRingCount (p * q) * ((k + 1) * (ℓ + 1)) =
      (3 * (k + 1) * (ℓ + 1) +
        ∑ j ∈ Finset.Icc 1 (min k ℓ), 2 ^ (j - 1) * (k - j + 1) * (ℓ - j + 1)) *
          ((p - 1).divisors.card * (q - 1).divisors.card) +
        (k + 1) * (ℓ + 1) := by
  have haux := schurRingCount_semiprime_odd_coprime_aux hp hq hpq ha hb hab hp_eq hq_eq
  have hdp : (p - 1).divisors.card = (k + 1) * a.divisors.card := by
    rw [hp_eq, Nat.add_sub_cancel, card_divisors_two_pow_mul_odd ha]
  have hdq : (q - 1).divisors.card = (ℓ + 1) * b.divisors.card := by
    rw [hq_eq, Nat.add_sub_cancel, card_divisors_two_pow_mul_odd hb]
  rw [haux, hdp, hdq]
  ring

/-- Rational form of the semiprime Schur ring counting formula for coprime odd parts: for distinct
primes $p = 2^k a + 1$ and $q = 2^\ell b + 1$ with odd coprime integers $a, b$,
$$\Omega(pq) = \left[3(k+1)(\ell+1) +
  \sum_{j=1}^{\min(k,\ell)} 2^{j-1}(k-j+1)(\ell-j+1)\right]
  \frac{d(p-1)d(q-1)}{(k+1)(\ell+1)} + 1.$$ -/
theorem schurRingCount_semiprime_odd_coprime {p q k ℓ a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : Odd a) (hb : Odd b) (hab : Nat.Coprime a b)
    (hp_eq : p = 2 ^ k * a + 1) (hq_eq : q = 2 ^ ℓ * b + 1) :
    (schurRingCount (p * q) : ℚ) =
      ((3 * (k + 1) * (ℓ + 1) +
          ∑ j ∈ Finset.Icc 1 (min k ℓ), 2 ^ (j - 1) * (k - j + 1) * (ℓ - j + 1) : ℕ) : ℚ) *
        (((p - 1).divisors.card * (q - 1).divisors.card : ℚ) /
          (((k + 1) * (ℓ + 1) : ℕ) : ℚ)) + 1 := by
  set S : ℕ := 3 * (k + 1) * (ℓ + 1) +
    ∑ j ∈ Finset.Icc 1 (min k ℓ), 2 ^ (j - 1) * (k - j + 1) * (ℓ - j + 1)
  set D : ℕ := (k + 1) * (ℓ + 1)
  have hD : (D : ℚ) ≠ 0 := by positivity
  have hnat := schurRingCount_semiprime_odd_coprime_nat hp hq hpq ha hb hab hp_eq hq_eq
  have hq_nat : (schurRingCount (p * q) : ℚ) * (D : ℚ) =
      (S : ℚ) * ((p - 1).divisors.card * (q - 1).divisors.card : ℚ) + (D : ℚ) := by
    exact_mod_cast hnat
  field_simp [hD]
  linarith

/-- Counterexample to replacing $\phi(2^j) = 2^{j-1}$ by $2^j$ in the coprime-odd-parts semiprime
formula: at $p = 3 = 2^1 \cdot 1 + 1$ and $q = 5 = 2^2 \cdot 1 + 1$, $\Omega(15) \le 21$ (in fact
$\Omega(15) = 21$) whereas the $2^j$ formula evaluates to $23$. Proved solely under standard Lean
axioms. -/
theorem cor_main_two_pow_j_counterexample :
    let p := 3; let q := 5; let k := 1; let ℓ := 2; let a := 1; let b := 1
    p.Prime ∧ q.Prime ∧ p ≠ q ∧ Odd a ∧ Odd b ∧ Nat.Coprime a b ∧
      p = 2 ^ k * a + 1 ∧ q = 2 ^ ℓ * b + 1 ∧
      (schurRingCount (p * q) : ℚ) ≠
        ((3 * (k + 1) * (ℓ + 1) +
            ∑ j ∈ Finset.Icc 1 (min k ℓ), 2 ^ j * (k - j + 1) * (ℓ - j + 1) : ℕ) : ℚ) *
          (((p - 1).divisors.card * (q - 1).divisors.card : ℚ) /
            (((k + 1) * (ℓ + 1) : ℕ) : ℚ)) + 1 := by
  dsimp only
  have h15_le : schurRingCount (3 * 5) ≤ 21 := schurRingCount_fifteen_le
  have hd2 : (3 - 1).divisors.card = 2 := by decide
  have hd4 : (5 - 1).divisors.card = 3 := by decide
  have hsum_false : (∑ j ∈ Finset.Icc 1 (min 1 2), 2 ^ j * (1 - j + 1) * (2 - j + 1)) = 4 := by
    decide
  refine ⟨by norm_num, by norm_num, by norm_num, ⟨0, rfl⟩, ⟨0, rfl⟩, by decide,
    by norm_num, by norm_num, ?_⟩
  rw [hd2, hd4, hsum_false]
  have h15_q : (schurRingCount (3 * 5) : ℚ) ≤ 21 := by exact_mod_cast h15_le
  linarith

end OddCoprimeCorollary

section SpecificPrimeCorollaries

/-- For any odd prime $p \neq 2$, $\Omega(2p) = 3 d(p-1) + 1$. -/
theorem schurRingCount_two_mul_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    schurRingCount (2 * p) = 3 * (p - 1).divisors.card + 1 := by
  have hp1_ne : p - 1 ≠ 0 := by have := hp.two_le; omega
  obtain ⟨k, a, ha, hpa⟩ := exists_two_pow_mul_odd hp1_ne
  have hp_eq : p = 2 ^ k * a + 1 := by have := hp.two_le; omega
  have h := schurRingCount_semiprime_odd_coprime_nat (ℓ := 0) hp Nat.prime_two hp2 ha ⟨0, rfl⟩
    (Nat.coprime_one_right a) hp_eq (by norm_num)
  have hsum : (∑ j ∈ Finset.Icc 1 (min k 0), 2 ^ (j - 1) * (k - j + 1) * (0 - j + 1)) = 0 := by
    simp
  have hd1 : (2 - 1).divisors.card = 1 := by decide
  rw [mul_comm p 2, hsum, hd1] at h
  have h' : schurRingCount (2 * p) * (k + 1) = (3 * (p - 1).divisors.card + 1) * (k + 1) := by
    linarith
  exact Nat.mul_right_cancel (Nat.succ_pos k) h'

private lemma sum_Icc_min_one (k : ℕ) :
    (∑ j ∈ Finset.Icc 1 (min k 1), 2 ^ (j - 1) * (k - j + 1) * (1 - j + 1)) = k := by
  rcases k with _ | k'
  · simp
  · rw [Nat.min_eq_right (Nat.succ_le_succ (Nat.zero_le k'))]
    simp

/-- Cleared-denominator natural-number form of the Schur ring count for order $3p$: for any prime
$p \neq 3$ with $p = 2^k a + 1$ ($a$ odd), $\Omega(3p)(k+1) = (7k+6) d(p-1) + (k+1)$. -/
theorem schurRingCount_three_mul_prime_nat {p k a : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (ha : Odd a) (hp_eq : p = 2 ^ k * a + 1) :
    schurRingCount (3 * p) * (k + 1) = (7 * k + 6) * (p - 1).divisors.card + (k + 1) := by
  have h := schurRingCount_semiprime_odd_coprime_nat (ℓ := 1) hp (by norm_num) hp3 ha ⟨0, rfl⟩
    (Nat.coprime_one_right a) hp_eq (by norm_num)
  have hd2 : (3 - 1).divisors.card = 2 := by decide
  rw [mul_comm p 3, sum_Icc_min_one k, hd2] at h
  have h' : (schurRingCount (3 * p) * (k + 1)) * 2 =
      ((7 * k + 6) * (p - 1).divisors.card + (k + 1)) * 2 := by
    linarith
  exact Nat.mul_right_cancel (by norm_num) h'

/-- Rational form of the Schur ring count for order $3p$: for any prime $p \neq 3$ with
$p = 2^k a + 1$ ($a$ odd), $\Omega(3p) = \frac{7k+6}{k+1} d(p-1) + 1$. -/
theorem schurRingCount_three_mul_prime {p k a : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (ha : Odd a) (hp_eq : p = 2 ^ k * a + 1) :
    (schurRingCount (3 * p) : ℚ) =
      ((7 * k + 6 : ℚ) / (k + 1 : ℚ)) * ((p - 1).divisors.card : ℚ) + 1 := by
  have hq : (schurRingCount (3 * p) : ℚ) * ((k : ℚ) + 1) =
      (7 * (k : ℚ) + 6) * ((p - 1).divisors.card : ℚ) + ((k : ℚ) + 1) := by
    exact_mod_cast schurRingCount_three_mul_prime_nat hp hp3 ha hp_eq
  have hden : ((k : ℚ) + 1) ≠ 0 := by positivity
  field_simp [hden]
  linarith

/-- For any prime $p \neq 3$ with $p \equiv 3 \pmod 4$,
$\Omega(3p) = \frac{13}{2} d(p-1) + 1$. -/
theorem schurRingCount_three_mul_prime_mod_four {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hmod : p % 4 = 3) :
    (schurRingCount (3 * p) : ℚ) = (13 / 2 : ℚ) * ((p - 1).divisors.card : ℚ) + 1 := by
  have h := schurRingCount_three_mul_prime hp hp3 (k := 1) (a := 2 * (p / 4) + 1)
    ⟨p / 4, rfl⟩ (by omega)
  norm_num at h ⊢
  exact h

private lemma sum_Icc_min_two {k : ℕ} (hk : 1 ≤ k) :
    (∑ j ∈ Finset.Icc 1 (min k 2), 2 ^ (j - 1) * (k - j + 1) * (2 - j + 1)) +
      9 * (k + 1) = 13 * k + 7 := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hsum : (∑ j ∈ Finset.Icc 1 (min 1 2), 2 ^ (j - 1) * (1 - j + 1) * (2 - j + 1)) = 2 := by
      decide
    rw [hsum]
  · rw [Nat.min_eq_right hk2, show Finset.Icc 1 2 = {1, 2} from by decide,
      Finset.sum_pair (by decide)]
    omega

/-- Cleared-denominator natural-number form of the Schur ring count for order $5p$: for any odd
prime $p \notin \{2, 5\}$ with $p = 2^k a + 1$ ($a$ odd),
$\Omega(5p)(k+1) = (13k+7) d(p-1) + (k+1)$. -/
theorem schurRingCount_five_mul_prime_nat {p k a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (ha : Odd a) (hp_eq : p = 2 ^ k * a + 1) :
    schurRingCount (5 * p) * (k + 1) = (13 * k + 7) * (p - 1).divisors.card + (k + 1) := by
  have hk : 1 ≤ k := by
    by_contra hk0
    have hkz : k = 0 := by omega
    subst hkz
    have hp_even : Even p := by
      obtain ⟨t, rfl⟩ := ha
      exact ⟨t + 1, by omega⟩
    have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    rw [even_iff_two_dvd] at hp_even
    omega
  have h := schurRingCount_semiprime_odd_coprime_nat (ℓ := 2) hp (by norm_num) hp5 ha ⟨0, rfl⟩
    (Nat.coprime_one_right a) hp_eq (by norm_num)
  have hd4 : (5 - 1).divisors.card = 3 := by decide
  rw [mul_comm p 5, hd4] at h
  have hcoeff : 3 * (k + 1) * (2 + 1) +
      ∑ j ∈ Finset.Icc 1 (min k 2), 2 ^ (j - 1) * (k - j + 1) * (2 - j + 1) = 13 * k + 7 := by
    have hs := sum_Icc_min_two hk
    omega
  rw [hcoeff] at h
  have h' : (schurRingCount (5 * p) * (k + 1)) * 3 =
      ((13 * k + 7) * (p - 1).divisors.card + (k + 1)) * 3 := by
    linarith
  exact Nat.mul_right_cancel (by norm_num) h'

/-- Rational form of the Schur ring count for order $5p$: for any odd prime $p \notin \{2, 5\}$
with $p = 2^k a + 1$ ($a$ odd), $\Omega(5p) = \frac{13k+7}{k+1} d(p-1) + 1$. -/
theorem schurRingCount_five_mul_prime {p k a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (ha : Odd a) (hp_eq : p = 2 ^ k * a + 1) :
    (schurRingCount (5 * p) : ℚ) =
      ((13 * k + 7 : ℚ) / (k + 1 : ℚ)) * ((p - 1).divisors.card : ℚ) + 1 := by
  have hq : (schurRingCount (5 * p) : ℚ) * ((k : ℚ) + 1) =
      (13 * (k : ℚ) + 7) * ((p - 1).divisors.card : ℚ) + ((k : ℚ) + 1) := by
    exact_mod_cast schurRingCount_five_mul_prime_nat hp hp2 hp5 ha hp_eq
  have hden : ((k : ℚ) + 1) ≠ 0 := by positivity
  field_simp [hden]
  linarith

/-- For any prime $p \neq 5$ with $p \equiv 3 \pmod 4$, $\Omega(5p) = 10 d(p-1) + 1$. -/
theorem schurRingCount_five_mul_prime_mod_four {p : ℕ} (hp : p.Prime) (hp5 : p ≠ 5)
    (hmod : p % 4 = 3) :
    schurRingCount (5 * p) = 10 * (p - 1).divisors.card + 1 := by
  have h := schurRingCount_five_mul_prime_nat hp (by omega) hp5 (k := 1) (a := 2 * (p / 4) + 1)
    ⟨p / 4, rfl⟩ (by omega)
  omega

/-- Counterexample showing the necessity of `p ≠ 2` in the $\Omega(5p)$ formula: at
$p = 2 = 2^0 \cdot 1 + 1$, $\Omega(10) \ge 10$ (in fact $\Omega(10) = 10$) whereas
$\frac{13k+7}{k+1} d(p-1) + 1$ evaluates to $8$. Proved solely under standard Lean axioms. -/
theorem cor_five_mul_prime_two_counterexample :
    let p : ℕ := 2; let k : ℕ := 0; let a : ℕ := 1
    p.Prime ∧ p ≠ 5 ∧ Odd a ∧ p = 2 ^ k * a + 1 ∧
      (schurRingCount (5 * p) : ℚ) ≠
        ((13 * k + 7 : ℚ) / (k + 1 : ℚ)) * ((p - 1).divisors.card : ℚ) + 1 := by
  dsimp only
  have hge := le_schurRingCount_semiprime_intermediate (p := 5) (q := 2)
    (by norm_num) Nat.prime_two (by norm_num)
  have haut := natCard_subgroup_mulAut_semiprime (n := 1) (p := 5) (q := 2)
    (by norm_num) Nat.prime_two (by norm_num) (r := ![2]) (k := ![2]) (ℓ := ![0])
    (fun i j _ ↦ Subsingleton.elim i j) (fun i ↦ by fin_cases i; exact Nat.prime_two)
    (by decide) (by decide)
  have haut_val : Nat.card (Subgroup (MulAut (Multiplicative (ZMod (5 * 2))))) = 3 := by
    rw [haut]
    decide
  have h5 : schurRingCount 5 = 3 := by
    rw [schurRingCount_prime 5 (by norm_num)]
    decide
  have h2 : schurRingCount 2 = 1 := by
    rw [schurRingCount_prime 2 Nat.prime_two]
    decide
  have h10_ge : 10 ≤ schurRingCount (5 * 2) := by
    rw [haut_val, h5, h2] at hge
    omega
  have hd1 : (2 - 1).divisors.card = 1 := by decide
  refine ⟨Nat.prime_two, by norm_num, ⟨0, rfl⟩, by norm_num, ?_⟩
  rw [hd1]
  have h10_q : (10 : ℚ) ≤ (schurRingCount (5 * 2) : ℚ) := by exact_mod_cast h10_ge
  linarith

end SpecificPrimeCorollaries

section SafePrimes

/-- A **safe prime** (excluding $5$, the unique Fermat prime of the form $2r + 1$): a prime
`p = 2r + 1` where `r` is an odd Sophie Germain prime (`r ≠ 2`). -/
def IsSafePrime (p : ℕ) : Prop :=
  p.Prime ∧ ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ p = 2 * r + 1

/-- Definitional characterization of `IsSafePrime`. -/
theorem isSafePrime_iff (p : ℕ) :
    IsSafePrime p ↔ p.Prime ∧ ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ p = 2 * r + 1 :=
  Iff.rfl

/-- Every safe prime is prime. -/
theorem IsSafePrime.prime {p : ℕ} (hp : IsSafePrime p) : p.Prime :=
  hp.1

private lemma IsSafePrime.seven_le {p : ℕ} (hp : IsSafePrime p) : 7 ≤ p := by
  obtain ⟨_, r, hr, hr2, rfl⟩ := hp
  have := hr.two_le
  omega

/-- Every safe prime (with $r \neq 2$) satisfies $p \neq 2$. -/
theorem IsSafePrime.ne_two {p : ℕ} (hp : IsSafePrime p) : p ≠ 2 := by
  have := hp.seven_le; omega

/-- Every safe prime (with $r \neq 2$) satisfies $p \neq 3$. -/
theorem IsSafePrime.ne_three {p : ℕ} (hp : IsSafePrime p) : p ≠ 3 := by
  have := hp.seven_le; omega

/-- Every safe prime (with $r \neq 2$) satisfies $p \neq 5$. -/
theorem IsSafePrime.ne_five {p : ℕ} (hp : IsSafePrime p) : p ≠ 5 := by
  have := hp.seven_le; omega

/-- Every safe prime satisfies $p \equiv 3 \pmod 4$. -/
theorem IsSafePrime.mod_four_eq_three {p : ℕ} (hp : IsSafePrime p) : p % 4 = 3 := by
  obtain ⟨_, r, hr, hr2, rfl⟩ := hp
  have hodd : r % 2 = 1 := hr.eq_two_or_odd.resolve_left hr2
  omega

/-- Every safe prime $p = 2r + 1$ ($r$ an odd prime) has $d(p - 1) = 4$. -/
theorem IsSafePrime.card_divisors_sub_one {p : ℕ} (hp : IsSafePrime p) :
    (p - 1).divisors.card = 4 := by
  obtain ⟨_, r, hr, hr2, rfl⟩ := hp
  rw [Nat.add_sub_cancel]
  have hcop : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hr).mpr hr2.symm
  rw [hcop.card_divisors_mul, Nat.Prime.divisors Nat.prime_two, Nat.Prime.divisors hr,
    Finset.card_pair (by norm_num), Finset.card_pair hr.ne_one.symm]

/-- For $p = 5 = 2 \cdot 2 + 1$, the divisor count $d(5 - 1)$ equals $3$ rather than $4$. -/
theorem card_divisors_five_sub_one : (5 - 1).divisors.card = 3 := by
  decide

/-- For distinct safe primes $p$ and $q$, $\Omega(pq) = 53$. -/
theorem schurRingCount_safe_mul_safe {p q : ℕ} (hp : IsSafePrime p) (hq : IsSafePrime q)
    (hpq : p ≠ q) : schurRingCount (p * q) = 53 := by
  have hdp : (p - 1).divisors.card = 4 := hp.card_divisors_sub_one
  have hdq : (q - 1).divisors.card = 4 := hq.card_divisors_sub_one
  obtain ⟨hp_prime, r, hr, hr2, hp_eq⟩ := hp
  obtain ⟨hq_prime, s, hs, hs2, hq_eq⟩ := hq
  have hrs : r ≠ s := fun h ↦ hpq (by omega)
  have hr_odd : Odd r := Nat.odd_iff.mpr (hr.eq_two_or_odd.resolve_left hr2)
  have hs_odd : Odd s := Nat.odd_iff.mpr (hs.eq_two_or_odd.resolve_left hs2)
  have hcop : Nat.Coprime r s := (Nat.coprime_primes hr hs).mpr hrs
  have h := schurRingCount_semiprime_odd_coprime_nat (k := 1) (ℓ := 1)
    hp_prime hq_prime hpq hr_odd hs_odd hcop (by omega) (by omega)
  have hsum : (∑ j ∈ Finset.Icc 1 (min 1 1), 2 ^ (j - 1) * (1 - j + 1) * (1 - j + 1)) = 1 := by
    decide
  rw [hdp, hdq, hsum] at h
  omega

/-- For any safe prime $p$, $\Omega(2p) = 13$. -/
theorem schurRingCount_two_mul_safe {p : ℕ} (hp : IsSafePrime p) :
    schurRingCount (2 * p) = 13 := by
  rw [schurRingCount_two_mul_prime hp.prime hp.ne_two, hp.card_divisors_sub_one]

/-- For any safe prime $p$, $\Omega(3p) = 27$. -/
theorem schurRingCount_three_mul_safe {p : ℕ} (hp : IsSafePrime p) :
    schurRingCount (3 * p) = 27 := by
  have h := schurRingCount_three_mul_prime_mod_four hp.prime hp.ne_three hp.mod_four_eq_three
  rw [hp.card_divisors_sub_one] at h
  have hq : (schurRingCount (3 * p) : ℚ) = (27 : ℚ) := by linarith
  exact_mod_cast hq

/-- For any safe prime $p$, $\Omega(5p) = 41$. -/
theorem schurRingCount_five_mul_safe {p : ℕ} (hp : IsSafePrime p) :
    schurRingCount (5 * p) = 41 := by
  rw [schurRingCount_five_mul_prime_mod_four hp.prime hp.ne_five hp.mod_four_eq_three,
    hp.card_divisors_sub_one]

end SafePrimes

section TableValues

private lemma isSafePrime_7 : IsSafePrime 7 :=
  ⟨by norm_num, 3, by norm_num, by norm_num, by norm_num⟩

private lemma isSafePrime_11 : IsSafePrime 11 :=
  ⟨by norm_num, 5, by norm_num, by norm_num, by norm_num⟩

private lemma isSafePrime_23 : IsSafePrime 23 :=
  ⟨by norm_num, 11, by norm_num, by norm_num, by norm_num⟩

private lemma isSafePrime_47 : IsSafePrime 47 :=
  ⟨by norm_num, 23, by norm_num, by norm_num, by norm_num⟩

/-- Direct evaluation $\Omega(91) = \Omega(7 \cdot 13) = 97$, where the odd parts of $7 - 1$ and
$13 - 1$ share the factor $3$ ($7 = 2 \cdot 3 + 1$ and $13 = 2^2 \cdot 3 + 1$). -/
theorem schurRingCount_91 : schurRingCount 91 = 97 := by
  have h := schurRingCount_semiprime (n := 2) (p := 7) (q := 13)
    (by norm_num) (by norm_num) (by norm_num)
    (r := ![2, 3]) (k := ![1, 1]) (ℓ := ![2, 1])
    (by decide)
    (fun i ↦ by fin_cases i <;> norm_num)
    (by decide) (by decide)
  have hrhs : (∏ i : Fin 2,
      ∑ j ∈ Finset.range (min ((![1, 1] : Fin 2 → ℕ) i) ((![2, 1] : Fin 2 → ℕ) i) + 1),
        Nat.totient ((![2, 3] : Fin 2 → ℕ) i ^ j) *
          ((![1, 1] : Fin 2 → ℕ) i - j + 1) * ((![2, 1] : Fin 2 → ℕ) i - j + 1)) +
      2 * (∏ i : Fin 2, ((![1, 1] : Fin 2 → ℕ) i + 1) * ((![2, 1] : Fin 2 → ℕ) i + 1)) + 1 =
      97 := by
    decide
  change schurRingCount (7 * 13) = 97
  rw [h, hrhs]

private lemma count_two_mul (p d : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : (p - 1).divisors.card = d) : schurRingCount (2 * p) = 3 * d + 1 := by
  rw [schurRingCount_two_mul_prime hp hp2, hd]

private lemma count_three_mul (p k a d n : ℕ) (hp : p.Prime) (hp3 : p ≠ 3)
    (ha : Odd a) (hp_eq : p = 2 ^ k * a + 1) (hd : (p - 1).divisors.card = d)
    (hcalc : n * (k + 1) = (7 * k + 6) * d + (k + 1)) :
    schurRingCount (3 * p) = n := by
  have h := schurRingCount_three_mul_prime_nat hp hp3 ha hp_eq
  rw [hd] at h
  exact Nat.mul_right_cancel (Nat.succ_pos k) (h.trans hcalc.symm)

private lemma count_five_mul (p k a d n : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (ha : Odd a) (hp_eq : p = 2 ^ k * a + 1) (hd : (p - 1).divisors.card = d)
    (hcalc : n * (k + 1) = (13 * k + 7) * d + (k + 1)) :
    schurRingCount (5 * p) = n := by
  have h := schurRingCount_five_mul_prime_nat hp hp2 hp5 ha hp_eq
  rw [hd] at h
  exact Nat.mul_right_cancel (Nat.succ_pos k) (h.trans hcalc.symm)

/-- Exact values of $\Omega(pq)$ for all 30 squarefree semiprimes $pq < 100$. -/
theorem table_semiprime_values :
    schurRingCount 6 = 7 ∧ schurRingCount 10 = 10 ∧ schurRingCount 14 = 13 ∧
    schurRingCount 15 = 21 ∧ schurRingCount 21 = 27 ∧ schurRingCount 22 = 13 ∧
    schurRingCount 26 = 19 ∧ schurRingCount 33 = 27 ∧ schurRingCount 34 = 16 ∧
    schurRingCount 35 = 41 ∧ schurRingCount 38 = 19 ∧ schurRingCount 39 = 41 ∧
    schurRingCount 46 = 13 ∧ schurRingCount 51 = 35 ∧ schurRingCount 55 = 41 ∧
    schurRingCount 57 = 40 ∧ schurRingCount 58 = 19 ∧ schurRingCount 62 = 25 ∧
    schurRingCount 65 = 67 ∧ schurRingCount 69 = 27 ∧ schurRingCount 74 = 28 ∧
    schurRingCount 77 = 53 ∧ schurRingCount 82 = 25 ∧ schurRingCount 85 = 60 ∧
    schurRingCount 86 = 25 ∧ schurRingCount 87 = 41 ∧ schurRingCount 91 = 97 ∧
    schurRingCount 93 = 53 ∧ schurRingCount 94 = 13 ∧ schurRingCount 95 = 61 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact count_two_mul 3 2 (by norm_num) (by norm_num) (by decide)
  · exact count_two_mul 5 3 (by norm_num) (by norm_num) (by decide)
  · exact schurRingCount_two_mul_safe isSafePrime_7
  · exact count_three_mul 5 2 1 3 21 (by norm_num) (by norm_num) ⟨0, rfl⟩
      (by norm_num) (by decide) (by norm_num)
  · exact schurRingCount_three_mul_safe isSafePrime_7
  · exact schurRingCount_two_mul_safe isSafePrime_11
  · exact count_two_mul 13 6 (by norm_num) (by norm_num) (by decide)
  · exact schurRingCount_three_mul_safe isSafePrime_11
  · exact count_two_mul 17 5 (by norm_num) (by norm_num) (by decide)
  · exact schurRingCount_five_mul_safe isSafePrime_7
  · exact count_two_mul 19 6 (by norm_num) (by norm_num) (by decide)
  · exact count_three_mul 13 2 3 6 41 (by norm_num) (by norm_num) ⟨1, rfl⟩
      (by norm_num) (by decide) (by norm_num)
  · exact schurRingCount_two_mul_safe isSafePrime_23
  · exact count_three_mul 17 4 1 5 35 (by norm_num) (by norm_num) ⟨0, rfl⟩
      (by norm_num) (by decide) (by norm_num)
  · exact schurRingCount_five_mul_safe isSafePrime_11
  · exact count_three_mul 19 1 9 6 40 (by norm_num) (by norm_num) ⟨4, rfl⟩
      (by norm_num) (by decide) (by norm_num)
  · exact count_two_mul 29 6 (by norm_num) (by norm_num) (by decide)
  · exact count_two_mul 31 8 (by norm_num) (by norm_num) (by decide)
  · exact count_five_mul 13 2 3 6 67 (by norm_num) (by norm_num) (by norm_num)
      ⟨1, rfl⟩ (by norm_num) (by decide) (by norm_num)
  · exact schurRingCount_three_mul_safe isSafePrime_23
  · exact count_two_mul 37 9 (by norm_num) (by norm_num) (by decide)
  · exact schurRingCount_safe_mul_safe isSafePrime_7 isSafePrime_11 (by norm_num)
  · exact count_two_mul 41 8 (by norm_num) (by norm_num) (by decide)
  · exact count_five_mul 17 4 1 5 60 (by norm_num) (by norm_num) (by norm_num)
      ⟨0, rfl⟩ (by norm_num) (by decide) (by norm_num)
  · exact count_two_mul 43 8 (by norm_num) (by norm_num) (by decide)
  · exact count_three_mul 29 2 7 6 41 (by norm_num) (by norm_num) ⟨3, rfl⟩
      (by norm_num) (by decide) (by norm_num)
  · exact schurRingCount_91
  · exact count_three_mul 31 1 15 8 53 (by norm_num) (by norm_num) ⟨7, rfl⟩
      (by norm_num) (by decide) (by norm_num)
  · exact schurRingCount_two_mul_safe isSafePrime_47
  · exact count_five_mul 19 1 9 6 61 (by norm_num) (by norm_num) (by norm_num)
      ⟨4, rfl⟩ (by norm_num) (by decide) (by norm_num)

end TableValues

end Papers.arxiv_2005_06373
