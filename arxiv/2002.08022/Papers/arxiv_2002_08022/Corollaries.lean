module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William McCann, "Properties of Prime
   Products and Robin's Inequality", arXiv:2002.08022 (v1), https://arxiv.org/abs/2002.08022.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Prime.Nth
public import Papers.arxiv_2002_08022.PrimeProducts

import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.RamanujanSoldner
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserRobin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.PrimeCounting

/-!
# Prime-Product Corollaries for Robin's Inequality

This module formalizes the prime-product corollaries in Section 2 (Corollaries 2.1, 2.2, and 2.3)
of William McCann, *Properties of Prime Products and Robin's Inequality* (`arXiv:2002.08022v1`),
proved under standard Lean axioms.

Using the normalized abundancy-index formulation, the Euler-product upper bound
$I(n) \le \prod_{p \mid n} \frac{p}{p - 1}$, prime-shift monotonicity, and the certified lower
bound $3.816 < e^\gamma \log(\log 5040)$, we establish Robin's inequality for:
- every integer $n > 5040$ of the form $p_1^{k_1} p_2^{k_2}$ or with at most $2$ distinct prime
  factors;
- every integer $n > 5040$ of the form $p_1^{k_1} p_2^{k_2} p_3^{k_3}$ or with at most $3$
  distinct prime factors;
- every squarefree product $\prod_{j=1}^m p_j > 5040$ of $m \le 9$ distinct primes, via the exact
  nine-prime product $\prod_{j=0}^8 \frac{p_j + 1}{p_j} = \frac{3981312}{1062347} < 3.816$, as
  well as every squarefree product of $4 \le m \le 9$ distinct primes without any size hypothesis.

We also record the concrete witness $n = 30 = 2 \cdot 3 \cdot 5$ showing why the threshold
hypothesis $n > 5040$ (used in the source proofs) is needed when $m \le 3$.

## Main declarations

- Two prime powers above $5040$:
  `Papers.arxiv_2002_08022.robinsInequality_two_pow_mul_three_pow`,
  `Papers.arxiv_2002_08022.robinsInequality_mul_prime_pow_two`,
  `Papers.arxiv_2002_08022.robinsInequality_of_eq_mul_prime_pow_two`,
  `Papers.arxiv_2002_08022.robinsInequality_of_card_primeFactors_le_two`.
- Three prime powers above $5040$ and small-product counterexample:
  `Papers.arxiv_2002_08022.not_robinsInequality_thirty`,
  `Papers.arxiv_2002_08022.not_forall_mul_prime_pow_three_robinsInequality`,
  `Papers.arxiv_2002_08022.robinsInequality_mul_prime_pow_three`,
  `Papers.arxiv_2002_08022.robinsInequality_of_eq_mul_prime_pow_three`,
  `Papers.arxiv_2002_08022.robinsInequality_of_card_primeFactors_le_three`.
- Squarefree products of at most $9$ distinct primes:
  `Papers.arxiv_2002_08022.prod_first_nine_primes_succ_div_eq`,
  `Papers.arxiv_2002_08022.prod_first_nine_primes_succ_div_lt_exp_gamma_mul_log_log_5040`,
  `Papers.arxiv_2002_08022.not_forall_prod_distinct_primes_le_nine_robinsInequality`,
  `Papers.arxiv_2002_08022.robinsInequality_prod_distinct_primes_le_nine`,
  `Papers.arxiv_2002_08022.robinsInequality_210`,
  `Papers.arxiv_2002_08022.robinsInequality_2310`,
  `Papers.arxiv_2002_08022.robinsInequality_prod_distinct_primes_Icc_four_nine`.

## Source correspondence

- `Properties_of_Prime_Products_and_Robins_Inequality.tex`, Section 2 (lines 143–199):
  - Corollary 2.1 (lines 145–168): `robinsInequality_two_pow_mul_three_pow`,
    `robinsInequality_mul_prime_pow_two`, `robinsInequality_of_eq_mul_prime_pow_two`,
    `robinsInequality_of_card_primeFactors_le_two`.
  - Corollary 2.2 (lines 172–181): `not_robinsInequality_thirty`,
    `not_forall_mul_prime_pow_three_robinsInequality`, `robinsInequality_mul_prime_pow_three`,
    `robinsInequality_of_eq_mul_prime_pow_three`, `robinsInequality_of_card_primeFactors_le_three`.
  - Corollary 2.3 (lines 185–199): `prod_first_nine_primes_succ_div_eq`,
    `prod_first_nine_primes_succ_div_lt_exp_gamma_mul_log_log_5040`,
    `not_forall_prod_distinct_primes_le_nine_robinsInequality`,
    `robinsInequality_prod_distinct_primes_le_nine`, `robinsInequality_210`,
    `robinsInequality_2310`, `robinsInequality_prod_distinct_primes_Icc_four_nine`.

## Formalization notes

- In `Properties_of_Prime_Products_and_Robins_Inequality.tex` (`arXiv:2002.08022v1`), the display
  statements of Corollary 2.2 (lines 172–174) and Corollary 2.3 (lines 185–187) omit the threshold
  condition $n > 5040$ that is invoked in their proofs on lines 178 and 191 (and stated explicitly
  in Corollary 2.1 on line 146). Without $n > 5040$, the third primorial
  $n = 30 = 2^1 \cdot 3^1 \cdot 5^1$ is a product of $m = 3$ distinct primes with positive
  exponents satisfying $\sigma_1(30) = 72 > e^\gamma \cdot 30 \log(\log 30)$
  (`not_robinsInequality_thirty`, `not_forall_mul_prime_pow_three_robinsInequality`,
  `not_forall_prod_distinct_primes_le_nine_robinsInequality`). Restoring the intended hypothesis
  $n > 5040$ yields `robinsInequality_mul_prime_pow_three` and
  `robinsInequality_prod_distinct_primes_le_nine`; moreover, for squarefree products of
  $4 \le m \le 9$ distinct primes, Robin's inequality holds without any size assumption
  (`robinsInequality_prod_distinct_primes_Icc_four_nine`). See also `README.md`
  (`## Formalization Notes`).
-/

@[expose] public section

open scoped ArithmeticFunction.sigma

namespace Papers.arxiv_2002_08022

/-! ### Prime-set ordering and Euler-product bounds -/

private lemma nth_prime_six_eq_seventeen : Nat.nth Nat.Prime 6 = 17 := by
  have hp : Nat.Prime 17 := by decide
  have hc : Nat.count Nat.Prime 17 = 6 := by decide
  exact hc ▸ Nat.nth_count hp

private lemma nth_prime_seven_eq_nineteen : Nat.nth Nat.Prime 7 = 19 := by
  have hp : Nat.Prime 19 := by decide
  have hc : Nat.count Nat.Prime 19 = 7 := by decide
  exact hc ▸ Nat.nth_count hp

private lemma nth_prime_eight_eq_twenty_three : Nat.nth Nat.Prime 8 = 23 := by
  have hp : Nat.Prime 23 := by decide
  have hc : Nat.count Nat.Prime 23 = 8 := by decide
  exact hc ▸ Nat.nth_count hp

private lemma nth_prime_le_orderEmbOfFin {S : Finset ℕ} {m : ℕ} (hcard : S.card = m)
    (hS : ∀ p ∈ S, p.Prime) (i : Fin m) :
    Nat.nth Nat.Prime i.val ≤ S.orderEmbOfFin hcard i := by
  let emb := S.orderEmbOfFin hcard
  have hp : ∀ j : Fin m, (emb j).Prime := fun j ↦ hS _ (S.orderEmbOfFin_mem hcard j)
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero => exact Nat.nth_prime_zero_eq_two.le.trans (hp ⟨0, hk⟩).two_le
  | succ k ih =>
    have hlt : Nat.nth Nat.Prime k <
        Nat.nth Nat.Prime (Nat.count Nat.Prime (emb ⟨k + 1, hk⟩)) :=
      (ih (Nat.lt_of_succ_lt hk)).trans_lt
        ((emb.strictMono (Nat.lt_succ_self k)).trans_eq
          (Nat.nth_count (hp ⟨k + 1, hk⟩)).symm)
    exact (hmono.monotone (hmono.lt_iff_lt.mp hlt)).trans_eq
      (Nat.nth_count (hp ⟨k + 1, hk⟩))

private lemma abundancyIndex_le_prod_range_nth_prime_div_pred {n k : ℕ}
    (hcard : n.primeFactors.card ≤ k) :
    (n.abundancyIndex : ℝ) ≤
      ∏ j ∈ Finset.range k,
        (Nat.nth Nat.Prime j : ℝ) / ((Nat.nth Nat.Prime j : ℝ) - 1) := by
  set S := n.primeFactors
  let emb := S.orderEmbOfFin rfl
  have hS : ∀ p ∈ S, p.Prime := fun _ hp ↦ Nat.prime_of_mem_primeFactors hp
  have hmap : Finset.univ.map emb.toEmbedding = S := by
    ext x
    simp [emb]
  have hprod_S :
      (∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1)) =
        ∏ i : Fin S.card, (emb i : ℝ) / ((emb i : ℝ) - 1) := by
    conv_lhs => rw [← hmap, Finset.prod_map]
    rfl
  calc (n.abundancyIndex : ℝ)
      ≤ n.abundancyEulerProd := Nat.abundancyIndex_le_abundancyEulerProd n
    _ = ∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1) := Nat.abundancyEulerProd_def n
    _ = ∏ i : Fin S.card, (emb i : ℝ) / ((emb i : ℝ) - 1) := hprod_S
    _ ≤ ∏ i : Fin S.card,
          (Nat.nth Nat.Prime i.val : ℝ) / ((Nat.nth Nat.Prime i.val : ℝ) - 1) := by
        refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
        · have hp_i : (emb i).Prime := hS _ (S.orderEmbOfFin_mem rfl i)
          exact zero_le_one.trans (Nat.one_lt_prime_div_pred hp_i).le
        · exact Nat.nat_div_pred_le (Nat.prime_nth_prime i.val).two_le
            (nth_prime_le_orderEmbOfFin rfl hS i)
    _ = ∏ j ∈ Finset.range S.card,
          (Nat.nth Nat.Prime j : ℝ) / ((Nat.nth Nat.Prime j : ℝ) - 1) :=
        Fin.prod_univ_eq_prod_range
          (fun j ↦ (Nat.nth Nat.Prime j : ℝ) / ((Nat.nth Nat.Prime j : ℝ) - 1)) S.card
    _ ≤ ∏ j ∈ Finset.range k,
          (Nat.nth Nat.Prime j : ℝ) / ((Nat.nth Nat.Prime j : ℝ) - 1) :=
        Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.range_mono hcard)
          (fun j _ ↦ zero_le_one.trans (Nat.one_lt_prime_div_pred (Nat.prime_nth_prime j)).le)
          (fun j _ _ ↦ (Nat.one_lt_prime_div_pred (Nat.prime_nth_prime j)).le)

/-! ### Two prime powers above $5040$ -/

/-- Every natural number $n > 5040$ with at most $2$ distinct prime factors satisfies Robin's
inequality, since $I(n) \le \frac{2}{1} \cdot \frac{3}{2} = 3 < e^\gamma \log(\log 5040)$. -/
theorem robinsInequality_of_card_primeFactors_le_two {n : ℕ} (hn : 5040 < n)
    (hcard : n.primeFactors.card ≤ 2) : RobinsInequality n := by
  rw [robinsInequality_iff_abundancyIndex_lt (by omega)]
  have hprod :
      (∏ j ∈ Finset.range 2,
          (Nat.nth Nat.Prime j : ℝ) / ((Nat.nth Nat.Prime j : ℝ) - 1)) = 3 := by
    simp [Finset.prod_range_succ]
    norm_num
  calc (n.abundancyIndex : ℝ)
      ≤ ∏ j ∈ Finset.range 2,
          (Nat.nth Nat.Prime j : ℝ) / ((Nat.nth Nat.Prime j : ℝ) - 1) :=
        abundancyIndex_le_prod_range_nth_prime_div_pred hcard
    _ = 3 := hprod
    _ < 3816 / 1000 := by norm_num
    _ < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log 5040) :=
        three_point_eight_one_six_lt_exp_gamma_mul_log_log_5040
    _ < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (n : ℝ)) :=
        exp_gamma_mul_log_log_5040_lt_of_gt hn

/-- Every product $2^{k_1} \cdot 3^{k_2} > 5040$ satisfies Robin's inequality. -/
theorem robinsInequality_two_pow_mul_three_pow {k₁ k₂ : ℕ} (hn : 5040 < 2 ^ k₁ * 3 ^ k₂) :
    RobinsInequality (2 ^ k₁ * 3 ^ k₂) := by
  refine robinsInequality_of_card_primeFactors_le_two hn ?_
  have hsub : (2 ^ k₁ * 3 ^ k₂).primeFactors ⊆ ({2, 3} : Finset ℕ) := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hdvd : q ∣ 2 ^ k₁ * 3 ^ k₂ := Nat.dvd_of_mem_primeFactors hq
    rcases hqp.dvd_mul.mp hdvd with h1 | h2
    · have hq2 : q = 2 := (Nat.dvd_prime Nat.prime_two).mp (hqp.dvd_of_dvd_pow h1) |>.resolve_left
        hqp.ne_one
      simp [hq2]
    · have hq3 : q = 3 := (Nat.dvd_prime Nat.prime_three).mp (hqp.dvd_of_dvd_pow h2) |>.resolve_left
        hqp.ne_one
      simp [hq3]
  exact (Finset.card_le_card hsub).trans (by decide)

/-- Every product $p_1^{k_1} p_2^{k_2} > 5040$ of powers of primes $p_1, p_2$ (distinct or equal)
satisfies Robin's inequality. -/
theorem robinsInequality_mul_prime_pow_two {p₁ p₂ k₁ k₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hn : 5040 < p₁ ^ k₁ * p₂ ^ k₂) : RobinsInequality (p₁ ^ k₁ * p₂ ^ k₂) := by
  classical
  refine robinsInequality_of_card_primeFactors_le_two hn ?_
  have hsub : (p₁ ^ k₁ * p₂ ^ k₂).primeFactors ⊆ ({p₁, p₂} : Finset ℕ) := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hdvd : q ∣ p₁ ^ k₁ * p₂ ^ k₂ := Nat.dvd_of_mem_primeFactors hq
    rcases hqp.dvd_mul.mp hdvd with h1 | h2
    · have hq1 : q = p₁ := (Nat.dvd_prime hp₁).mp (hqp.dvd_of_dvd_pow h1) |>.resolve_left hqp.ne_one
      simp [hq1]
    · have hq2 : q = p₂ := (Nat.dvd_prime hp₂).mp (hqp.dvd_of_dvd_pow h2) |>.resolve_left hqp.ne_one
      simp [hq2]
  exact (Finset.card_le_card hsub).trans (Finset.card_le_two)

/-- If $n > 5040$ has the form $n = p_1^{k_1} p_2^{k_2}$ for primes $p_1, p_2$, then $n$ satisfies
Robin's inequality. -/
theorem robinsInequality_of_eq_mul_prime_pow_two {n p₁ p₂ k₁ k₂ : ℕ} (hn : 5040 < n)
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (heq : n = p₁ ^ k₁ * p₂ ^ k₂) : RobinsInequality n := by
  subst heq
  exact robinsInequality_mul_prime_pow_two hp₁ hp₂ hn

/-! ### Three prime powers above $5040$ and small-product counterexample -/

private lemma exp_gamma_bounds :
    (4577 / 4000 : ℝ) ^ 4 < Real.exp Real.eulerMascheroniConstant ∧
      Real.exp Real.eulerMascheroniConstant < (200 / 171 : ℝ) ^ 4 := by
  have hpow : Real.exp Real.eulerMascheroniConstant =
      (Real.exp (Real.eulerMascheroniConstant / 4)) ^ 4 := by
    rw [← Real.exp_nat_mul]
    ring_nf
  have hlo_γ := Real.eulerMascheroniConstant_gt_d6
  have hhi_γ := Real.eulerMascheroniConstant_lt_d6
  rw [hpow]
  constructor
  · have hstep : (4577 / 4000 : ℝ) < Real.exp (Real.eulerMascheroniConstant / 4) := by
      have h1 := Real.add_one_le_exp (Real.eulerMascheroniConstant / 4)
      linarith
    exact pow_lt_pow_left₀ hstep (by norm_num) (by decide)
  · have hneg : 1 - Real.eulerMascheroniConstant / 4 ≤
        (Real.exp (Real.eulerMascheroniConstant / 4))⁻¹ := by
      have h := Real.add_one_le_exp (-(Real.eulerMascheroniConstant / 4))
      rw [Real.exp_neg] at h
      linarith
    have hpos : 0 < 1 - Real.eulerMascheroniConstant / 4 := by linarith
    have hub : Real.exp (Real.eulerMascheroniConstant / 4) ≤
        1 / (1 - Real.eulerMascheroniConstant / 4) := by
      rw [le_div_iff₀ hpos]
      calc Real.exp (Real.eulerMascheroniConstant / 4) *
            (1 - Real.eulerMascheroniConstant / 4)
          ≤ Real.exp (Real.eulerMascheroniConstant / 4) *
              (Real.exp (Real.eulerMascheroniConstant / 4))⁻¹ :=
            mul_le_mul_of_nonneg_left hneg (Real.exp_pos _).le
        _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
    have hlt : 1 / (1 - Real.eulerMascheroniConstant / 4) < 200 / 171 := by
      rw [div_lt_div_iff₀ hpos (by norm_num)]
      linarith
    exact pow_lt_pow_left₀ (hub.trans_lt hlt) (Real.exp_pos _).le (by decide)

/-- The third primorial $30 = 2 \cdot 3 \cdot 5$ does not satisfy Robin's inequality, since
$\sigma_1(30) = 72$ whereas $e^\gamma \cdot 30 \log(\log 30) < 72$. -/
theorem not_robinsInequality_thirty : ¬ RobinsInequality 30 := by
  rw [robinsInequality_iff, not_lt]
  have hσ : σ 1 30 = 72 := by decide
  have hlog30_eq : Real.log (30 : ℝ) = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  have hlog30_pos : 0 < Real.log (30 : ℝ) := Real.log_pos (by norm_num)
  have hlog30_lt : Real.log (30 : ℝ) < 3402 / 1000 := by
    linarith [hlog30_eq, Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]
  have hll30_lt : Real.log (Real.log (30 : ℝ)) < 1252 / 1000 := by
    have hmono : Real.log (Real.log (30 : ℝ)) < Real.log (3402 / 1000) :=
      Real.log_lt_log hlog30_pos hlog30_lt
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hsplit : Real.log (3402 / 1000 : ℝ) = 1 + Real.log ((3402 / 1000) / Real.exp 1) := by
      rw [Real.log_div (by norm_num) hexp_pos.ne', Real.log_exp]
      ring
    have hub := Real.log_le_sub_one_of_pos (x := (3402 / 1000 : ℝ) / Real.exp 1) (by positivity)
    have hdiv_lt : (3402 / 1000 : ℝ) / Real.exp 1 < 1252 / 1000 := by
      rw [div_lt_iff₀ hexp_pos]
      linarith [Real.exp_one_gt_d9]
    linarith
  have hll30_pos : 0 < Real.log (Real.log (30 : ℝ)) := by
    have hgt1 : 1 < Real.log (30 : ℝ) := by
      linarith [hlog30_eq, Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]
    exact Real.log_pos hgt1
  have hexp_lt : Real.exp Real.eulerMascheroniConstant < 1872 / 1000 :=
    exp_gamma_bounds.2.trans (by norm_num)
  rw [hσ]
  have hcast : ((30 : ℕ) : ℝ) = 30 := by norm_num
  have hcast72 : ((72 : ℕ) : ℝ) = 72 := by norm_num
  rw [hcast, hcast72]
  have hmul :
      Real.exp Real.eulerMascheroniConstant * 30 * Real.log (Real.log (30 : ℝ)) <
        (1872 / 1000) * 30 * (1252 / 1000) := by
    have h1 : Real.exp Real.eulerMascheroniConstant * 30 < (1872 / 1000) * 30 := by linarith
    exact mul_lt_mul'' h1 hll30_lt (by positivity) hll30_pos.le
  linarith

/-- Without the threshold condition $n > 5040$, it is not true that every product
$p_1^{k_1} p_2^{k_2} p_3^{k_3}$ of three distinct primes with positive exponents satisfies Robin's
inequality. -/
theorem not_forall_mul_prime_pow_three_robinsInequality :
    ¬ ∀ (p₁ p₂ p₃ k₁ k₂ k₃ : ℕ), p₁.Prime → p₂.Prime → p₃.Prime →
      p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ → 1 ≤ k₁ → 1 ≤ k₂ → 1 ≤ k₃ →
      RobinsInequality (p₁ ^ k₁ * p₂ ^ k₂ * p₃ ^ k₃) := by
  intro h
  have h30 := h 2 3 5 1 1 1 Nat.prime_two Nat.prime_three Nat.prime_five
    (by decide) (by decide) (by decide) le_rfl le_rfl le_rfl
  norm_num at h30
  exact not_robinsInequality_thirty h30

/-- Every natural number $n > 5040$ with at most $3$ distinct prime factors satisfies Robin's
inequality, since $I(n) \le \frac{2}{1} \cdot \frac{3}{2} \cdot \frac{5}{4} = \frac{15}{4} <
e^\gamma \log(\log 5040)$. -/
theorem robinsInequality_of_card_primeFactors_le_three {n : ℕ} (hn : 5040 < n)
    (hcard : n.primeFactors.card ≤ 3) : RobinsInequality n := by
  rw [robinsInequality_iff_abundancyIndex_lt (by omega)]
  have hprod :
      (∏ j ∈ Finset.range 3,
          (Nat.nth Nat.Prime j : ℝ) / ((Nat.nth Nat.Prime j : ℝ) - 1)) = 15 / 4 := by
    simp [Finset.prod_range_succ]
    norm_num
  calc (n.abundancyIndex : ℝ)
      ≤ ∏ j ∈ Finset.range 3,
          (Nat.nth Nat.Prime j : ℝ) / ((Nat.nth Nat.Prime j : ℝ) - 1) :=
        abundancyIndex_le_prod_range_nth_prime_div_pred hcard
    _ = 15 / 4 := hprod
    _ < 3816 / 1000 := by norm_num
    _ < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log 5040) :=
        three_point_eight_one_six_lt_exp_gamma_mul_log_log_5040
    _ < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (n : ℝ)) :=
        exp_gamma_mul_log_log_5040_lt_of_gt hn

/-- Every product $p_1^{k_1} p_2^{k_2} p_3^{k_3} > 5040$ of powers of primes $p_1, p_2, p_3$
(distinct or not) satisfies Robin's inequality. -/
theorem robinsInequality_mul_prime_pow_three {p₁ p₂ p₃ k₁ k₂ k₃ : ℕ} (hp₁ : p₁.Prime)
    (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (hn : 5040 < p₁ ^ k₁ * p₂ ^ k₂ * p₃ ^ k₃) :
    RobinsInequality (p₁ ^ k₁ * p₂ ^ k₂ * p₃ ^ k₃) := by
  classical
  refine robinsInequality_of_card_primeFactors_le_three hn ?_
  have hsub : (p₁ ^ k₁ * p₂ ^ k₂ * p₃ ^ k₃).primeFactors ⊆ ({p₁, p₂, p₃} : Finset ℕ) := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hdvd : q ∣ p₁ ^ k₁ * p₂ ^ k₂ * p₃ ^ k₃ := Nat.dvd_of_mem_primeFactors hq
    rcases hqp.dvd_mul.mp hdvd with h12 | h3
    · rcases hqp.dvd_mul.mp h12 with h1 | h2
      · have hq1 : q = p₁ :=
          (Nat.dvd_prime hp₁).mp (hqp.dvd_of_dvd_pow h1) |>.resolve_left hqp.ne_one
        simp [hq1]
      · have hq2 : q = p₂ :=
          (Nat.dvd_prime hp₂).mp (hqp.dvd_of_dvd_pow h2) |>.resolve_left hqp.ne_one
        simp [hq2]
    · have hq3 : q = p₃ :=
        (Nat.dvd_prime hp₃).mp (hqp.dvd_of_dvd_pow h3) |>.resolve_left hqp.ne_one
      simp [hq3]
  exact (Finset.card_le_card hsub).trans Finset.card_le_three

/-- If $n > 5040$ has the form $n = p_1^{k_1} p_2^{k_2} p_3^{k_3}$ for primes $p_1, p_2, p_3$,
then $n$ satisfies Robin's inequality. -/
theorem robinsInequality_of_eq_mul_prime_pow_three {n p₁ p₂ p₃ k₁ k₂ k₃ : ℕ} (hn : 5040 < n)
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime)
    (heq : n = p₁ ^ k₁ * p₂ ^ k₂ * p₃ ^ k₃) : RobinsInequality n := by
  subst heq
  exact robinsInequality_mul_prime_pow_three hp₁ hp₂ hp₃ hn

/-! ### Squarefree products of at most $9$ distinct primes -/

/-- Exact rational value of the product $\prod_{j=0}^8 \frac{p_j + 1}{p_j}$ over the first nine
primes $2, 3, 5, 7, 11, 13, 17, 19, 23$. -/
theorem prod_first_nine_primes_succ_div_eq :
    (∏ j : Fin 9, (((Nat.nth Nat.Prime j.val : ℝ) + 1) / (Nat.nth Nat.Prime j.val : ℝ))) =
      3981312 / 1062347 := by
  rw [Fin.prod_univ_eq_prod_range
    (fun j ↦ (((Nat.nth Nat.Prime j : ℝ) + 1) / (Nat.nth Nat.Prime j : ℝ))) 9]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.nth_prime_zero_eq_two,
    Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven,
    Nat.nth_prime_four_eq_eleven, Nat.nth_prime_five_eq_thirteen, nth_prime_six_eq_seventeen,
    nth_prime_seven_eq_nineteen, nth_prime_eight_eq_twenty_three]
  norm_num

/-- The nine-prime abundancy product $\prod_{j=0}^8 \frac{p_j + 1}{p_j} = \frac{3981312}{1062347}
\approx 3.7477$ is strictly less than $e^\gamma \log(\log 5040)$. -/
theorem prod_first_nine_primes_succ_div_lt_exp_gamma_mul_log_log_5040 :
    (∏ j : Fin 9, (((Nat.nth Nat.Prime j.val : ℝ) + 1) / (Nat.nth Nat.Prime j.val : ℝ))) <
      Real.exp Real.eulerMascheroniConstant * Real.log (Real.log 5040) := by
  calc (∏ j : Fin 9, (((Nat.nth Nat.Prime j.val : ℝ) + 1) / (Nat.nth Nat.Prime j.val : ℝ)))
      = 3981312 / 1062347 := prod_first_nine_primes_succ_div_eq
    _ < 3816 / 1000 := by norm_num
    _ < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log 5040) :=
        three_point_eight_one_six_lt_exp_gamma_mul_log_log_5040

/-- Without the threshold condition $n > 5040$, it is not true that every squarefree product of
$1 \le m \le 9$ distinct primes satisfies Robin's inequality. -/
theorem not_forall_prod_distinct_primes_le_nine_robinsInequality :
    ¬ ∀ (m : ℕ), 1 ≤ m → m ≤ 9 → ∀ p : Fin m → ℕ,
      (∀ j, (p j).Prime) → Function.Injective p → RobinsInequality (∏ j, p j) := by
  intro h
  let p : Fin 3 → ℕ := fun j ↦ if j.val = 0 then 2 else if j.val = 1 then 3 else 5
  have hp : ∀ j, (p j).Prime := by decide
  have hinj : Function.Injective p := by decide
  have h30 := h 3 (by decide) (by decide) p hp hinj
  have hprod : ∏ j, p j = 30 := by decide
  rw [hprod] at h30
  exact not_robinsInequality_thirty h30

private lemma prime_pow_one_factor_eq_succ_div {q : ℕ} (hq : q.Prime) :
    (((q : ℝ) ^ (1 + 1) - 1) / ((q : ℝ) ^ 1 * ((q : ℝ) - 1))) = ((q : ℝ) + 1) / (q : ℝ) := by
  have hq_r : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq.two_le
  have hne0 : (q : ℝ) ≠ 0 := by linarith
  have hne1 : (q : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hne0, hne1]
  ring

private lemma succ_div_antitone_nat {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ((b : ℝ) + 1) / (b : ℝ) ≤ ((a : ℝ) + 1) / (a : ℝ) := by
  have ha_r : (1 : ℝ) ≤ (a : ℝ) := Nat.one_le_cast.mpr ha
  have hab_r : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

private lemma sorted_distinct_primes {m : ℕ} {p : Fin m → ℕ} (hp : ∀ j, (p j).Prime)
    (hinj : Function.Injective p) :
    ∃ q : Fin m → ℕ, (∀ i, (q i).Prime) ∧ Function.Injective q ∧
      (∀ i, Nat.nth Nat.Prime i.val ≤ q i) ∧ (∏ i, q i = ∏ j, p j) := by
  let S : Finset ℕ := Finset.univ.image p
  have hcard : S.card = m := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hS : ∀ x ∈ S, x.Prime := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    exact hp j
  let emb := S.orderEmbOfFin hcard
  refine ⟨fun i ↦ emb i, fun i ↦ hS _ (S.orderEmbOfFin_mem hcard i), emb.injective,
    fun i ↦ nth_prime_le_orderEmbOfFin hcard hS i, ?_⟩
  have hmap : Finset.univ.map emb.toEmbedding = S := by
    ext x
    simp [emb]
  have hprod_S : ∏ x ∈ S, x = ∏ i : Fin m, emb i := by
    conv_lhs => rw [← hmap, Finset.prod_map]
    rfl
  exact hprod_S.symm.trans (Finset.prod_image (fun _ _ _ _ h ↦ hinj h))

/-- Every squarefree product $\prod_{j=1}^m p_j > 5040$ of $m \le 9$ distinct primes satisfies
Robin's inequality. -/
theorem robinsInequality_prod_distinct_primes_le_nine {m : ℕ} {p : Fin m → ℕ} (hm : m ≤ 9)
    (hp : ∀ j, (p j).Prime) (hinj : Function.Injective p) (hn : 5040 < ∏ j, p j) :
    RobinsInequality (∏ j, p j) := by
  obtain ⟨q, hq_prime, hq_inj, hq_ge, hprod_eq⟩ := sorted_distinct_primes hp hinj
  rw [← hprod_eq] at hn ⊢
  rw [robinsInequality_iff_abundancyIndex_lt (by omega)]
  have hpow1 : (∏ i, q i) = ∏ i, q i ^ 1 := by simp
  have hab :
      ((∏ i, q i).abundancyIndex : ℝ) = ∏ i, (((q i : ℝ) + 1) / (q i : ℝ)) := by
    rw [hpow1, abundancyIndex_prod_prime_pow_eq hq_prime hq_inj]
    exact Finset.prod_congr rfl fun i _ ↦ prime_pow_one_factor_eq_succ_div (hq_prime i)
  have hle_nth :
      (∏ i : Fin m, (((q i : ℝ) + 1) / (q i : ℝ))) ≤
        ∏ j : Fin 9, (((Nat.nth Nat.Prime j.val : ℝ) + 1) / (Nat.nth Nat.Prime j.val : ℝ)) := by
    calc (∏ i : Fin m, (((q i : ℝ) + 1) / (q i : ℝ)))
        ≤ ∏ i : Fin m,
            (((Nat.nth Nat.Prime i.val : ℝ) + 1) / (Nat.nth Nat.Prime i.val : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
          · positivity
          · exact succ_div_antitone_nat (Nat.prime_nth_prime i.val).one_le (hq_ge i)
      _ = ∏ j ∈ Finset.range m,
            (((Nat.nth Nat.Prime j : ℝ) + 1) / (Nat.nth Nat.Prime j : ℝ)) :=
          Fin.prod_univ_eq_prod_range
            (fun j ↦ (((Nat.nth Nat.Prime j : ℝ) + 1) / (Nat.nth Nat.Prime j : ℝ))) m
      _ ≤ ∏ j ∈ Finset.range 9,
            (((Nat.nth Nat.Prime j : ℝ) + 1) / (Nat.nth Nat.Prime j : ℝ)) := by
          refine Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.range_mono hm)
            (fun j _ ↦ ?_) (fun j _ _ ↦ ?_)
          · positivity
          · have hpj : (1 : ℝ) ≤ (Nat.nth Nat.Prime j : ℝ) :=
              Nat.one_le_cast.mpr (Nat.prime_nth_prime j).one_le
            rw [le_div_iff₀ (by linarith)]
            linarith
      _ = ∏ j : Fin 9, (((Nat.nth Nat.Prime j.val : ℝ) + 1) / (Nat.nth Nat.Prime j.val : ℝ)) :=
          (Fin.prod_univ_eq_prod_range
            (fun j ↦ (((Nat.nth Nat.Prime j : ℝ) + 1) / (Nat.nth Nat.Prime j : ℝ))) 9).symm
  calc ((∏ i, q i).abundancyIndex : ℝ)
      = ∏ i, (((q i : ℝ) + 1) / (q i : ℝ)) := hab
    _ ≤ ∏ j : Fin 9, (((Nat.nth Nat.Prime j.val : ℝ) + 1) / (Nat.nth Nat.Prime j.val : ℝ)) :=
        hle_nth
    _ < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log 5040) :=
        prod_first_nine_primes_succ_div_lt_exp_gamma_mul_log_log_5040
    _ < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log ((∏ i, q i : ℕ) : ℝ)) :=
        exp_gamma_mul_log_log_5040_lt_of_gt hn

/-- The fourth primorial $210 = 2 \cdot 3 \cdot 5 \cdot 7$ satisfies Robin's inequality. -/
theorem robinsInequality_210 : RobinsInequality 210 := by
  rw [robinsInequality_iff]
  have hσ : σ 1 210 = 576 := by decide
  have hlog200 : (5 : ℝ) < Real.log (200 : ℝ) := by
    have heq : Real.log (200 : ℝ) = 3 * Real.log 2 + 2 * Real.log 5 := by
      rw [show (200 : ℝ) = 2 ^ 3 * 5 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow]
      push_cast
      ring
    linarith [heq, Real.log_two_gt_d9, Real.log_five_gt_d9]
  have hlog210 : (5 : ℝ) < Real.log (210 : ℝ) :=
    hlog200.trans (Real.log_lt_log (by norm_num) (by norm_num))
  have hll210 : (1609437 / 1000000 : ℝ) < Real.log (Real.log (210 : ℝ)) := by
    have hlt : Real.log 5 < Real.log (Real.log (210 : ℝ)) := Real.log_lt_log (by norm_num) hlog210
    linarith [Real.log_five_gt_d9]
  have hexp_gt : (17142 / 10000 : ℝ) < Real.exp Real.eulerMascheroniConstant :=
    (by norm_num : (17142 / 10000 : ℝ) < (4577 / 4000) ^ 4).trans exp_gamma_bounds.1
  rw [hσ]
  have hcast210 : ((210 : ℕ) : ℝ) = 210 := by norm_num
  have hcast576 : ((576 : ℕ) : ℝ) = 576 := by norm_num
  rw [hcast210, hcast576]
  calc (576 : ℝ)
      < (17142 / 10000) * 210 * (1609437 / 1000000) := by norm_num
    _ < Real.exp Real.eulerMascheroniConstant * 210 * Real.log (Real.log (210 : ℝ)) := by
        have h1 : (17142 / 10000 : ℝ) * 210 < Real.exp Real.eulerMascheroniConstant * 210 := by
          linarith
        exact mul_lt_mul'' h1 hll210 (by norm_num) (by norm_num)

/-- The fifth primorial $2310 = 2 \cdot 3 \cdot 5 \cdot 7 \cdot 11$ satisfies Robin's
inequality. -/
theorem robinsInequality_2310 : RobinsInequality 2310 := by
  rw [robinsInequality_iff]
  have hσ : σ 1 2310 = 6912 := by
    rw [show (2310 : ℕ) = 210 * 11 by norm_num, (by decide : Nat.Coprime 210 11).sigma_one_mul]
    decide
  have hlog2048 : (15 / 2 : ℝ) < Real.log (2048 : ℝ) := by
    have heq : Real.log (2048 : ℝ) = 11 * Real.log 2 := by
      rw [show (2048 : ℝ) = 2 ^ 11 by norm_num, Real.log_pow]
      push_cast
      rfl
    linarith [heq, Real.log_two_gt_d9]
  have hlog2310 : (15 / 2 : ℝ) < Real.log (2310 : ℝ) :=
    hlog2048.trans (Real.log_lt_log (by norm_num) (by norm_num))
  have hll2310 : (2 : ℝ) < Real.log (Real.log (2310 : ℝ)) := by
    have hlt : Real.log (15 / 2 : ℝ) < Real.log (Real.log (2310 : ℝ)) :=
      Real.log_lt_log (by norm_num) hlog2310
    have heq : Real.log (15 / 2 : ℝ) = Real.log 3 + Real.log 5 - Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (15 : ℝ) = 3 * 5 by norm_num,
        Real.log_mul (by norm_num) (by norm_num)]
    linarith [heq, Real.log_three_gt_d9, Real.log_five_gt_d9, Real.log_two_lt_d9]
  have hexp_gt : (3 / 2 : ℝ) < Real.exp Real.eulerMascheroniConstant :=
    (by norm_num : (3 / 2 : ℝ) < (4577 / 4000) ^ 4).trans exp_gamma_bounds.1
  rw [hσ]
  have hcast2310 : ((2310 : ℕ) : ℝ) = 2310 := by norm_num
  have hcast6912 : ((6912 : ℕ) : ℝ) = 6912 := by norm_num
  rw [hcast2310, hcast6912]
  calc (6912 : ℝ)
      < (3 / 2) * 2310 * 2 := by norm_num
    _ < Real.exp Real.eulerMascheroniConstant * 2310 * Real.log (Real.log (2310 : ℝ)) := by
        have h1 : (3 / 2 : ℝ) * 2310 < Real.exp Real.eulerMascheroniConstant * 2310 := by linarith
        exact mul_lt_mul'' h1 hll2310 (by norm_num) (by norm_num)

private lemma robinsInequality_prod_distinct_primes_of_primorial {m : ℕ} {p : Fin m → ℕ}
    (hp : ∀ j, (p j).Prime) (hinj : Function.Injective p)
    (hprim : RobinsInequality (∏ j ∈ Finset.range m, Nat.nth Nat.Prime j)) :
    RobinsInequality (∏ j, p j) := by
  obtain ⟨q, hq_prime, hq_inj, hq_ge, hprod_eq⟩ := sorted_distinct_primes hp hinj
  rw [← hprod_eq]
  have hnth_prime : ∀ i : Fin m, (Nat.nth Nat.Prime i.val).Prime := fun i ↦
    Nat.prime_nth_prime i.val
  have hnth_inj : Function.Injective (fun i : Fin m ↦ Nat.nth Nat.Prime i.val) :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective.comp Fin.val_injective
  have hbase : RobinsInequality (∏ i : Fin m, (Nat.nth Nat.Prime i.val) ^ 1) := by
    have heq : (∏ i : Fin m, (Nat.nth Nat.Prime i.val) ^ 1) =
        ∏ j ∈ Finset.range m, Nat.nth Nat.Prime j := by
      simp only [pow_one]
      exact Fin.prod_univ_eq_prod_range (fun j ↦ Nat.nth Nat.Prime j) m
    rwa [heq]
  simpa using robinsInequality_prod_prime_pow_of_le hnth_prime hnth_inj hq_prime hq_inj hq_ge hbase

/-- Unconditional squarefree distinct-prime bound for $4 \le m \le 9$: every product of $m$
distinct primes with $4 \le m \le 9$ satisfies Robin's inequality without any size threshold. -/
theorem robinsInequality_prod_distinct_primes_Icc_four_nine {m : ℕ} {p : Fin m → ℕ}
    (hm4 : 4 ≤ m) (hm9 : m ≤ 9) (hp : ∀ j, (p j).Prime) (hinj : Function.Injective p) :
    RobinsInequality (∏ j, p j) := by
  rcases eq_or_ne m 4 with hm4_eq | hm4_ne
  · refine robinsInequality_prod_distinct_primes_of_primorial hp hinj ?_
    rw [hm4_eq]
    have h210 : ∏ j ∈ Finset.range 4, Nat.nth Nat.Prime j = 210 := by
      simp [Finset.prod_range_succ]
    rw [h210]
    exact robinsInequality_210
  rcases eq_or_ne m 5 with hm5_eq | hm5_ne
  · refine robinsInequality_prod_distinct_primes_of_primorial hp hinj ?_
    rw [hm5_eq]
    have h2310 : ∏ j ∈ Finset.range 5, Nat.nth Nat.Prime j = 2310 := by
      simp [Finset.prod_range_succ]
    rw [h2310]
    exact robinsInequality_2310
  have hm6 : 6 ≤ m := by omega
  obtain ⟨q, _, _, hq_ge, hprod_eq⟩ := sorted_distinct_primes hp hinj
  have h30030 : 30030 ≤ ∏ j, p j := by
    rw [← hprod_eq]
    have hp6 : ∏ j ∈ Finset.range 6, Nat.nth Nat.Prime j = 30030 := by
      simp [Finset.prod_range_succ, Nat.nth_prime_five_eq_thirteen]
    calc 30030
        = ∏ j ∈ Finset.range 6, Nat.nth Nat.Prime j := hp6.symm
      _ ≤ ∏ j ∈ Finset.range m, Nat.nth Nat.Prime j :=
          Finset.prod_le_prod_of_subset_of_one_le (Finset.range_mono hm6)
            fun j _ _ ↦ (Nat.prime_nth_prime j).one_le
      _ = ∏ i : Fin m, Nat.nth Nat.Prime i.val :=
          (Fin.prod_univ_eq_prod_range (fun j ↦ Nat.nth Nat.Prime j) m).symm
      _ ≤ ∏ i : Fin m, q i := Finset.prod_le_prod fun i _ ↦ hq_ge i
  exact robinsInequality_prod_distinct_primes_le_nine hm9 hp hinj (by omega)

end Papers.arxiv_2002_08022
