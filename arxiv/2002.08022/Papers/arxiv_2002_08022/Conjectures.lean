module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William McCann, "Properties of Prime
   Products and Robin's Inequality", arXiv:2002.08022 (v1), https://arxiv.org/abs/2002.08022.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2002_08022.PrimeProducts

import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.RamanujanSoldner
import PaperLib.NumberTheory.ColossallyAbundant.TiedPrimeBridge
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserProof
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserRobin
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Push

/-!
# Primorials, Squarefree Numbers, Prime-Exponent Steps, and Robin's Criterion

This module formalizes Section 3 (primorial products, squarefree products of distinct primes, and
single-exponent increment formulations) and the conditional bridges to Section 1's cited Robin
criterion for `RiemannHypothesis` in William McCann, *Properties of Prime Products and Robin's
Inequality* (`arXiv:2002.08022v1`), proved entirely under standard Lean axioms.

We define the primorial `primorial m` as the product $\prod_{j=0}^{m-1} p_j$ of the first $m$
primes, establish its normalized Robin inequality characterization
$\prod_{j=0}^{m-1} \frac{p_j + 1}{p_j} < e^\gamma \log(\log(\mathrm{primorial}(m)))$, and prove
unconditionally under standard Lean axioms that `RobinsInequality (primorial m)` holds for all
$m \ge 4$ (and hence whenever $\mathrm{primorial}(m) > 5040$), resolving the primorial question
posed in Section 3 via Rosser's explicit $n$-th prime lower bound. Combining this with the
prime-shift monotonicity theorem from Section 2 yields `RobinsInequality n` unconditionally in
standard Lean axioms for every squarefree integer $n > 30$ and every product of distinct
primes exceeding $5040$.

We then formalize both the inductive preservation reading (`PrimeFactorStepPreservesRobin`) and
the direct validity reading (`PrimeFactorStepValidAbove5040`) of the prime-exponent step
statement in Section 3, prove unconditionally under standard Lean axioms that each is
equivalent to the universal validity of Robin's inequality above $5040$, and record the resulting
conditional equivalences with `RiemannHypothesis` taking Robin's 1984 criterion explicitly as a
hypothesis.

## Main declarations

- Primorials & unconditional resolution of the primorial and squarefree cases:
  `Papers.arxiv_2002_08022.primorial`,
  `Papers.arxiv_2002_08022.primorial_def`,
  `Papers.arxiv_2002_08022.primorial_zero`,
  `Papers.arxiv_2002_08022.primorial_succ`,
  `Papers.arxiv_2002_08022.primorial_pos`,
  `Papers.arxiv_2002_08022.squarefree_primorial`,
  `Papers.arxiv_2002_08022.robinsInequality_primorial_iff`,
  `Papers.arxiv_2002_08022.robinsInequality_primorial_of_four_le`,
  `Papers.arxiv_2002_08022.robinsInequality_primorial_of_gt_5040`,
  `Papers.arxiv_2002_08022.robinsInequality_of_squarefree_of_gt_thirty`,
  `Papers.arxiv_2002_08022.robinsInequality_prod_distinct_primes`.
- Prime-exponent step predicates & unconditional equivalence with Robin's inequality above $5040$:
  `Papers.arxiv_2002_08022.PrimeFactorStepPreservesRobin`,
  `Papers.arxiv_2002_08022.primeFactorStepPreservesRobin_def`,
  `Papers.arxiv_2002_08022.primeFactorStepPreservesRobin_iff_primeFactors`,
  `Papers.arxiv_2002_08022.PrimeFactorStepValidAbove5040`,
  `Papers.arxiv_2002_08022.primeFactorStepValidAbove5040_def`,
  `Papers.arxiv_2002_08022.primeFactorStepValidAbove5040_iff_primeFactors`,
  `Papers.arxiv_2002_08022.forall_gt_5040_robinsInequality_iff_primeFactorStepPreservesRobin`,
  `Papers.arxiv_2002_08022.forall_gt_5040_robinsInequality_iff_primeFactorStepValidAbove5040`.
- Conditional equivalences with `RiemannHypothesis` assuming Robin's 1984 criterion:
  `Papers.arxiv_2002_08022.riemannHypothesis_iff_primeFactorStepPreservesRobin`,
  `Papers.arxiv_2002_08022.riemannHypothesis_iff_primeFactorStepValidAbove5040`.

## Source correspondence

- `Properties_of_Prime_Products_and_Robins_Inequality.tex`, Abstract & Section 1 (lines 22,
  37–41):
  - Conditional bridges to `RiemannHypothesis` assuming Robin's 1984 criterion:
    `riemannHypothesis_iff_primeFactorStepPreservesRobin`,
    `riemannHypothesis_iff_primeFactorStepValidAbove5040`.
- `Properties_of_Prime_Products_and_Robins_Inequality.tex`, Section 3 (lines 205–238):
  - Primorial definition, normalized product characterization (line 213), unconditional proof of
    Conjecture 3.1 (lines 207–209), and unconditional extension to squarefree integers $> 30$ and
    arbitrary products of distinct primes $> 5040$:
    `primorial`, `primorial_def`, `primorial_zero`, `primorial_succ`, `primorial_pos`,
    `squarefree_primorial`, `robinsInequality_primorial_iff`,
    `robinsInequality_primorial_of_four_le`, `robinsInequality_primorial_of_gt_5040`,
    `robinsInequality_of_squarefree_of_gt_thirty`, `robinsInequality_prod_distinct_primes`.
  - Conjecture 3.2 (lines 234–236) and closing equivalence with Robin's inequality for all
    $n > 5040$ (line 238):
    `PrimeFactorStepPreservesRobin`, `primeFactorStepPreservesRobin_def`,
    `primeFactorStepPreservesRobin_iff_primeFactors`, `PrimeFactorStepValidAbove5040`,
    `primeFactorStepValidAbove5040_def`, `primeFactorStepValidAbove5040_iff_primeFactors`,
    `forall_gt_5040_robinsInequality_iff_primeFactorStepPreservesRobin`,
    `forall_gt_5040_robinsInequality_iff_primeFactorStepValidAbove5040`.

## Formalization notes

None.
-/

public section

open scoped ArithmeticFunction.sigma

namespace Papers.arxiv_2002_08022

/-! ### Primorials and unconditional proof for primorials and squarefree numbers -/

/-- The $m$-th primorial, defined as the product $\prod_{j=0}^{m-1} p_j$ of the first $m$ prime
numbers. -/
@[expose] noncomputable def primorial (m : ℕ) : ℕ :=
  ∏ j : Fin m, Nat.nth Nat.Prime j.val

/-- Definitional unfolding equality for `primorial`. -/
theorem primorial_def (m : ℕ) :
    primorial m = ∏ j : Fin m, Nat.nth Nat.Prime j.val :=
  rfl

/-- The zeroth primorial is the empty product $1$. -/
@[simp]
theorem primorial_zero : primorial 0 = 1 := by
  simp [primorial]

/-- Step recurrence for `primorial`:
$\mathrm{primorial}(m + 1) = \mathrm{primorial}(m) \cdot p_m$. -/
theorem primorial_succ (m : ℕ) :
    primorial (m + 1) = primorial m * Nat.nth Nat.Prime m := by
  rw [primorial_def, primorial_def, Fin.prod_univ_castSucc]
  rfl

/-- Every primorial is strictly positive. -/
theorem primorial_pos (m : ℕ) : 0 < primorial m :=
  Finset.prod_pos fun j _ ↦ (Nat.prime_nth_prime j.val).pos

private lemma nth_prime_fin_injective (m : ℕ) :
    Function.Injective (fun j : Fin m ↦ Nat.nth Nat.Prime j.val) := by
  intro i j hij
  ext
  exact (Nat.nth_injective Nat.infinite_setOfPred_prime) hij

/-- Every primorial is squarefree, being a product of distinct primes. -/
theorem squarefree_primorial (m : ℕ) : Squarefree (primorial m) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [primorial_succ]
    have hcop : (primorial k).Coprime (Nat.nth Nat.Prime k) := by
      rw [primorial_def]
      refine Nat.Coprime.prod_left fun j _ ↦ ?_
      refine (Nat.coprime_primes (Nat.prime_nth_prime j.val) (Nat.prime_nth_prime k)).mpr ?_
      intro heq
      have hj := (Nat.nth_injective Nat.infinite_setOfPred_prime) heq
      exact j.isLt.ne hj
    exact (Nat.squarefree_mul hcop).mpr ⟨ih, (Nat.prime_nth_prime k).squarefree⟩

/-- Normalized product characterization of Robin's inequality at the $m$-th primorial:
$\prod_{j=0}^{m-1} \frac{p_j + 1}{p_j} < e^\gamma \log(\log(\mathrm{primorial}(m)))$. -/
theorem robinsInequality_primorial_iff (m : ℕ) :
    RobinsInequality (primorial m) ↔
      (∏ j : Fin m, (((Nat.nth Nat.Prime j.val : ℝ) + 1) / (Nat.nth Nat.Prime j.val : ℝ))) <
        Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (primorial m : ℝ)) := by
  have hpow : primorial m = ∏ j : Fin m, (Nat.nth Nat.Prime j.val) ^ 1 := by
    simp [primorial_def]
  have hp : ∀ j : Fin m, (Nat.nth Nat.Prime j.val).Prime := fun j ↦ Nat.prime_nth_prime j.val
  have hinj := nth_prime_fin_injective m
  have hiff := robinsInequality_prod_prime_pow_iff (k := fun _ : Fin m ↦ 1) hp hinj
  rw [← hpow] at hiff
  rw [hiff]
  have hlhs :
      (∏ j : Fin m,
        (((Nat.nth Nat.Prime j.val : ℝ) ^ (1 + 1) - 1) /
          ((Nat.nth Nat.Prime j.val : ℝ) ^ 1 * ((Nat.nth Nat.Prime j.val : ℝ) - 1)))) =
        ∏ j : Fin m, (((Nat.nth Nat.Prime j.val : ℝ) + 1) / (Nat.nth Nat.Prime j.val : ℝ)) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    set x : ℝ := (Nat.nth Nat.Prime j.val : ℝ)
    have hx2 : (2 : ℝ) ≤ x := Nat.ofNat_le_cast.mpr (hp j).two_le
    have hx_ne : x ≠ 0 := by linarith
    have hx1_ne : x - 1 ≠ 0 := by linarith
    field_simp [hx_ne, hx1_ne]
    ring
  have hrhs : (∏ j : Fin m, (Nat.nth Nat.Prime j.val : ℝ) ^ 1) = (primorial m : ℝ) := by
    rw [primorial_def, Nat.cast_prod]
    simp
  rw [hlhs, hrhs]

private lemma nth_prime_six : Nat.nth Nat.Prime 6 = 17 := by
  have hp : Nat.Prime 17 := by decide
  have hc : Nat.count Nat.Prime 17 = 6 := by decide
  exact hc ▸ Nat.nth_count hp

private lemma nth_prime_seven : Nat.nth Nat.Prime 7 = 19 := by
  have hp : Nat.Prime 19 := by decide
  have hc : Nat.count Nat.Prime 19 = 7 := by decide
  exact hc ▸ Nat.nth_count hp

private lemma primorial_eq_prod_range (m : ℕ) :
    primorial m = ∏ j ∈ Finset.range m, Nat.nth Nat.Prime j := by
  rw [primorial_def, Fin.prod_univ_eq_prod_range]

private lemma primorial_small_vals :
    primorial 1 = 2 ∧ primorial 2 = 6 ∧ primorial 3 = 30 ∧ primorial 4 = 210 ∧
      primorial 5 = 2310 ∧ primorial 6 = 30030 ∧ primorial 7 = 510510 ∧
      primorial 8 = 9699690 := by
  simp only [primorial_eq_prod_range, Finset.prod_range_succ, Finset.prod_range_zero,
    Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five,
    Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven, Nat.nth_prime_five_eq_thirteen,
    nth_prime_six, nth_prime_seven]
  norm_num

private lemma abundancyIndex_primorial_eq (m : ℕ) :
    ((primorial m).abundancyIndex : ℝ) =
      ∏ j ∈ Finset.range m,
        (((Nat.nth Nat.Prime j : ℝ) + 1) / (Nat.nth Nat.Prime j : ℝ)) := by
  have hpow : primorial m = ∏ j : Fin m, (Nat.nth Nat.Prime j.val) ^ 1 := by
    simp [primorial_def]
  have hp : ∀ j : Fin m, (Nat.nth Nat.Prime j.val).Prime := fun j ↦ Nat.prime_nth_prime j.val
  rw [hpow, abundancyIndex_prod_prime_pow_eq hp (nth_prime_fin_injective m),
    ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  set x : ℝ := (Nat.nth Nat.Prime j.val : ℝ)
  have hx2 : (2 : ℝ) ≤ x := Nat.ofNat_le_cast.mpr (hp j).two_le
  have hx_ne : x ≠ 0 := by linarith
  have hx1_ne : x - 1 ≠ 0 := by linarith
  field_simp [hx_ne, hx1_ne]
  ring

private lemma exp_gamma_gt_1781 :
    (1781 / 1000 : ℝ) < Real.exp Real.eulerMascheroniConstant := by
  have hγ : (577215 / 1000000 : ℝ) < Real.eulerMascheroniConstant :=
    Real.eulerMascheroniConstant_gt_d6
  have h1 := Real.exp_lt_exp.mpr hγ
  have h2 := Real.sum_le_exp_of_nonneg (x := (577215 / 1000000 : ℝ)) (by norm_num) 7
  have h3 : (1781 / 1000 : ℝ) <
      ∑ k ∈ Finset.range 7, (577215 / 1000000 : ℝ) ^ k / (k.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

private lemma rat_lt_log_of_pow_lt {a b : ℕ} {x : ℝ} (hb : 0 < b) (hx : 0 < x)
    (h : (27183 / 10000 : ℝ) ^ a < x ^ b) : (a : ℝ) / (b : ℝ) < Real.log x := by
  rw [Real.lt_log_iff_exp_lt hx]
  have he_lt : Real.exp 1 < 27183 / 10000 := by linarith [Real.exp_one_lt_d9]
  have hpow : (Real.exp ((a : ℝ) / (b : ℝ))) ^ b < x ^ b := by
    rw [← Real.exp_nat_mul]
    have hmul : (b : ℕ) * ((a : ℝ) / (b : ℝ)) = (a : ℕ) := by
      have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
      field_simp [hb0]
    rw [hmul, ← Real.exp_one_rpow, Real.rpow_natCast]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le he_lt.le a).trans_lt h
  exact lt_of_pow_lt_pow_left₀ b hx.le hpow

private lemma robinsInequality_14 : RobinsInequality 14 := by
  rw [robinsInequality_iff_abundancyIndex_lt (by decide)]
  have hI : ((14 : ℕ).abundancyIndex : ℝ) = 12 / 7 := by
    have hq : (14 : ℕ).abundancyIndex = 12 / 7 := by
      rw [show (14 : ℕ) = 2 ^ 1 * 7 ^ 1 by norm_num,
        (by decide : Nat.Coprime (2 ^ 1) (7 ^ 1)).abundancyIndex_mul,
        Nat.prime_two.abundancyIndex_pow_eq_sub_div 1,
        (by decide : Nat.Prime 7).abundancyIndex_pow_eq_sub_div 1]
      norm_num
    rw [hq]; norm_num
  have hlog14 : (2638 / 1000 : ℝ) < Real.log (14 : ℝ) := by
    have hsplit : Real.log (14 : ℝ) = Real.log 2 + Real.log 7 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have hlog7 : (1945 / 1000 : ℝ) < Real.log 7 := by
      have h4 : 4 * Real.log 7 =
          5 * Real.log 2 + Real.log 3 + 2 * Real.log 5 + Real.log (2401 / 2400) := by
        rw [Real.log_div (by norm_num) (by norm_num),
          show (2401 : ℝ) = 7 ^ 4 by norm_num,
          show (2400 : ℝ) = 2 ^ 5 * 3 * 5 ^ 2 by norm_num,
          Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
          Real.log_pow, Real.log_pow, Real.log_pow]
        push_cast; ring
      have hpos : 0 < Real.log (2401 / 2400 : ℝ) := Real.log_pos (by norm_num)
      linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]
    linarith [Real.log_two_gt_d9]
  have hll14 : (964 / 1000 : ℝ) < Real.log (Real.log (14 : ℝ)) := by
    have h2 : (964 / 1000 : ℝ) < Real.log (2638 / 1000 : ℝ) := by
      have hexp : Real.exp (241 / 250 : ℝ) < 2638 / 1000 := by
        have hb := Real.exp_bound (x := (241 / 250 : ℝ)) (by norm_num) (n := 6) (by norm_num)
        have hnum : ∑ m ∈ Finset.range 6, (241 / 250 : ℝ) ^ m / (m.factorial : ℝ) +
            |(241 / 250 : ℝ)| ^ 6 * ((6 : ℕ).succ / ((6 : ℕ).factorial * (6 : ℕ))) <
            2638 / 1000 := by norm_num [Finset.sum_range_succ, Nat.factorial]
        linarith [(abs_sub_le_iff.mp hb).1]
      simpa [show (964 / 1000 : ℝ) = 241 / 250 by norm_num] using
        (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp
    exact h2.trans (Real.log_lt_log (by norm_num) hlog14)
  rw [hI, show ((14 : ℕ) : ℝ) = (14 : ℝ) by norm_num]
  calc (12 / 7 : ℝ) < (1781 / 1000) * (964 / 1000) := by norm_num
    _ < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (14 : ℝ)) :=
      mul_lt_mul'' exp_gamma_gt_1781 hll14 (by norm_num) (by norm_num)

private lemma robinsInequality_42 : RobinsInequality 42 := by
  rw [robinsInequality_iff_abundancyIndex_lt (by decide)]
  have hI : ((42 : ℕ).abundancyIndex : ℝ) = 16 / 7 := by
    have hq : (42 : ℕ).abundancyIndex = 16 / 7 := by
      rw [show (42 : ℕ) = 2 ^ 1 * (3 ^ 1 * 7 ^ 1) by norm_num,
        (by decide : Nat.Coprime (2 ^ 1) (3 ^ 1 * 7 ^ 1)).abundancyIndex_mul,
        (by decide : Nat.Coprime (3 ^ 1) (7 ^ 1)).abundancyIndex_mul,
        Nat.prime_two.abundancyIndex_pow_eq_sub_div 1,
        Nat.prime_three.abundancyIndex_pow_eq_sub_div 1,
        (by decide : Nat.Prime 7).abundancyIndex_pow_eq_sub_div 1]
      norm_num
    rw [hq]; norm_num
  have hlog42 : (37 / 10 : ℝ) < Real.log (42 : ℝ) := by
    simpa using rat_lt_log_of_pow_lt (a := 37) (b := 10) (x := 42) (by decide) (by norm_num)
      (by norm_num)
  have hll42 : (13 / 10 : ℝ) < Real.log (Real.log (42 : ℝ)) := by
    have h2 : (13 / 10 : ℝ) < Real.log (37 / 10 : ℝ) := by
      simpa using rat_lt_log_of_pow_lt (a := 13) (b := 10) (x := 37 / 10) (by decide)
        (by norm_num) (by norm_num)
    exact h2.trans (Real.log_lt_log (by norm_num) hlog42)
  rw [hI, show ((42 : ℕ) : ℝ) = (42 : ℝ) by norm_num]
  calc (16 / 7 : ℝ) < (1781 / 1000) * (13 / 10) := by norm_num
    _ < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (42 : ℝ)) :=
      mul_lt_mul'' exp_gamma_gt_1781 hll42 (by norm_num) (by norm_num)

private lemma robinsInequality_primorial_four : RobinsInequality (primorial 4) := by
  rw [primorial_small_vals.2.2.2.1, robinsInequality_iff_abundancyIndex_lt (by decide)]
  have hI : ((210 : ℕ).abundancyIndex : ℝ) = 96 / 35 := by
    rw [← primorial_small_vals.2.2.2.1, abundancyIndex_primorial_eq]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.nth_prime_zero_eq_two,
      Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
    norm_num
  have hlog210 : (53 / 10 : ℝ) < Real.log (210 : ℝ) := by
    simpa using rat_lt_log_of_pow_lt (a := 53) (b := 10) (x := 210) (by decide) (by norm_num)
      (by norm_num)
  have hll210 : (16 / 10 : ℝ) < Real.log (Real.log (210 : ℝ)) := by
    have h2 : (16 / 10 : ℝ) < Real.log (53 / 10 : ℝ) := by
      simpa using rat_lt_log_of_pow_lt (a := 16) (b := 10) (x := 53 / 10) (by decide)
        (by norm_num) (by norm_num)
    exact h2.trans (Real.log_lt_log (by norm_num) hlog210)
  rw [hI, show ((210 : ℕ) : ℝ) = (210 : ℝ) by norm_num]
  calc (96 / 35 : ℝ) < (1781 / 1000) * (16 / 10) := by norm_num
    _ < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (210 : ℝ)) :=
      mul_lt_mul'' exp_gamma_gt_1781 hll210 (by norm_num) (by norm_num)

private lemma robinsInequality_primorial_five : RobinsInequality (primorial 5) := by
  rw [primorial_small_vals.2.2.2.2.1, robinsInequality_iff_abundancyIndex_lt (by decide)]
  have hI : ((2310 : ℕ).abundancyIndex : ℝ) = 1152 / 385 := by
    rw [← primorial_small_vals.2.2.2.2.1, abundancyIndex_primorial_eq]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.nth_prime_zero_eq_two,
      Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven,
      Nat.nth_prime_four_eq_eleven]
    norm_num
  have hlog2310 : (77 / 10 : ℝ) < Real.log (2310 : ℝ) := by
    simpa using rat_lt_log_of_pow_lt (a := 77) (b := 10) (x := 2310) (by decide) (by norm_num)
      (by norm_num)
  have hll2310 : (2 : ℝ) < Real.log (Real.log (2310 : ℝ)) := by
    have h2 : (2 : ℝ) < Real.log (77 / 10 : ℝ) := by
      simpa using rat_lt_log_of_pow_lt (a := 2) (b := 1) (x := 77 / 10) (by decide)
        (by norm_num) (by norm_num)
    exact h2.trans (Real.log_lt_log (by norm_num) hlog2310)
  rw [hI, show ((2310 : ℕ) : ℝ) = (2310 : ℝ) by norm_num]
  calc (1152 / 385 : ℝ) < (1781 / 1000) * 2 := by norm_num
    _ < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (2310 : ℝ)) :=
      mul_lt_mul'' exp_gamma_gt_1781 hll2310 (by norm_num) (by norm_num)

private lemma abundancyIndex_primorial_eight :
    ((primorial 8).abundancyIndex : ℝ) = 165888 / 46189 := by
  rw [abundancyIndex_primorial_eq]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.nth_prime_zero_eq_two,
    Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven,
    Nat.nth_prime_four_eq_eleven, Nat.nth_prime_five_eq_thirteen, nth_prime_six, nth_prime_seven]
  norm_num

private lemma abundancyIndex_primorial_mono {a b : ℕ} (hab : a ≤ b) :
    ((primorial a).abundancyIndex : ℝ) ≤ ((primorial b).abundancyIndex : ℝ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ k ih =>
    have hstep : a + (k + 1) = (a + k) + 1 := by omega
    rw [hstep, abundancyIndex_primorial_eq ((a + k) + 1), Finset.prod_range_succ,
      ← abundancyIndex_primorial_eq (a + k)]
    have hp : (0 : ℝ) < (Nat.nth Nat.Prime (a + k) : ℝ) :=
      Nat.cast_pos.mpr (Nat.prime_nth_prime (a + k)).pos
    have hfac : 1 ≤ ((Nat.nth Nat.Prime (a + k) : ℝ) + 1) / (Nat.nth Nat.Prime (a + k) : ℝ) := by
      rw [le_div_iff₀ hp]; linarith
    have hnn : 0 ≤ ((primorial (a + k)).abundancyIndex : ℝ) := by
      exact_mod_cast (primorial (a + k)).abundancyIndex_nonneg
    exact (ih (by omega)).trans (le_mul_of_one_le_right hnn hfac)

private lemma exp_lt_primorial {m : ℕ} (hm : 4 ≤ m) :
    Real.exp (m : ℝ) < (primorial m : ℝ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction d with
  | zero =>
    rw [Nat.add_zero, primorial_small_vals.2.2.2.1,
      show ((4 : ℕ) : ℝ) = (4 : ℝ) by norm_num,
      show ((210 : ℕ) : ℝ) = (210 : ℝ) by norm_num]
    have he4 : Real.exp (4 : ℝ) = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    have he_lt : Real.exp 1 < 27183 / 10000 := by linarith [Real.exp_one_lt_d9]
    have hpow : (Real.exp 1) ^ 4 < (27183 / 10000 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ he_lt (Real.exp_pos 1).le (by decide)
    rw [he4]
    linarith [show (27183 / 10000 : ℝ) ^ 4 < 210 by norm_num]
  | succ k ih =>
    have hstep : 4 + (k + 1) = (4 + k) + 1 := by omega
    rw [hstep, primorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Real.exp_add]
    have hp_ge : (7 : ℝ) ≤ (Nat.nth Nat.Prime (4 + k) : ℝ) := by
      have hmono := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
        (show 3 ≤ 4 + k by omega)
      rw [Nat.nth_prime_three_eq_seven] at hmono
      exact_mod_cast hmono
    have he_lt : Real.exp 1 < (Nat.nth Nat.Prime (4 + k) : ℝ) := by
      linarith [Real.exp_one_lt_d9]
    exact mul_lt_mul'' ih he_lt (Real.exp_pos _).le (Real.exp_pos _).le

private lemma inv_succ_mul_log_lt_log_log_diff {j : ℕ} (hj : 3 ≤ j) :
    1 / (((j : ℝ) + 1) * Real.log ((j : ℝ) + 1)) <
      Real.log (Real.log ((j : ℝ) + 1)) - Real.log (Real.log (j : ℝ)) := by
  let g : ℝ → ℝ := fun x ↦ Real.log (Real.log x)
  have hj_r : (3 : ℝ) ≤ (j : ℝ) := Nat.ofNat_le_cast.mpr hj
  have hab : (j : ℝ) < (j : ℝ) + 1 := by linarith
  have hderiv : ∀ x ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1),
      HasDerivAt g (1 / (x * Real.log x)) x := by
    intro x hx
    have hx3 : (3 : ℝ) ≤ x := hj_r.trans hx.1
    have hx_pos : 0 < x := by linarith
    have hlog_gt1 : 1 < Real.log x := by
      rw [Real.lt_log_iff_exp_lt hx_pos]
      linarith [Real.exp_one_lt_d9]
    have h1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx_pos.ne'
    have h2 : HasDerivAt Real.log (Real.log x)⁻¹ (Real.log x) :=
      Real.hasDerivAt_log (by linarith)
    refine (h2.comp x h1).congr_deriv ?_
    field_simp [hx_pos.ne', (by linarith : Real.log x ≠ 0)]
  have hcont : ContinuousOn g (Set.Icc (j : ℝ) ((j : ℝ) + 1)) := fun x hx ↦
    (hderiv x hx).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo (j : ℝ) ((j : ℝ) + 1),
      HasDerivAt g (1 / (x * Real.log x)) x := fun x hx ↦
    hderiv x ⟨hx.1.le, hx.2.le⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hab hcont hdiff
  have hden1 : ((j : ℝ) + 1) - (j : ℝ) = 1 := by ring
  rw [hden1, div_one] at hslope
  have hc_gt : (3 : ℝ) < c := hj_r.trans_lt hc.1
  have hc_lt : c < (j : ℝ) + 1 := hc.2
  have hlogc_pos : 0 < Real.log c := Real.log_pos (by linarith)
  have hlog_lt : Real.log c < Real.log ((j : ℝ) + 1) :=
    Real.log_lt_log (by linarith) hc_lt
  have hprod_lt : c * Real.log c < ((j : ℝ) + 1) * Real.log ((j : ℝ) + 1) :=
    mul_lt_mul'' hc_lt hlog_lt (by linarith) hlogc_pos.le
  rw [← hslope]
  exact one_div_lt_one_div_of_lt (mul_pos (by linarith) hlogc_pos) hprod_lt

/-- Unconditional proof that every primorial with $m \ge 4$ satisfies Robin's inequality. -/
theorem robinsInequality_primorial_of_four_le {m : ℕ} (hm : 4 ≤ m) :
    RobinsInequality (primorial m) := by
  by_cases hm8 : m ≤ 8
  · interval_cases m
    · exact robinsInequality_primorial_four
    · exact robinsInequality_primorial_five
    · rw [robinsInequality_iff_abundancyIndex_lt (primorial_pos 6)]
      have hgt : 5040 < primorial 6 := by rw [primorial_small_vals.2.2.2.2.2.1]; decide
      have hle := abundancyIndex_primorial_mono (show 6 ≤ 8 by decide)
      rw [abundancyIndex_primorial_eight] at hle
      calc ((primorial 6).abundancyIndex : ℝ)
          ≤ 165888 / 46189 := hle
        _ < 3816 / 1000 := by norm_num
        _ < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log 5040) :=
            three_point_eight_one_six_lt_exp_gamma_mul_log_log_5040
        _ < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (primorial 6 : ℝ)) :=
            exp_gamma_mul_log_log_5040_lt_of_gt hgt
    · rw [robinsInequality_iff_abundancyIndex_lt (primorial_pos 7)]
      have hgt : 5040 < primorial 7 := by rw [primorial_small_vals.2.2.2.2.2.2.1]; decide
      have hle := abundancyIndex_primorial_mono (show 7 ≤ 8 by decide)
      rw [abundancyIndex_primorial_eight] at hle
      calc ((primorial 7).abundancyIndex : ℝ)
          ≤ 165888 / 46189 := hle
        _ < 3816 / 1000 := by norm_num
        _ < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log 5040) :=
            three_point_eight_one_six_lt_exp_gamma_mul_log_log_5040
        _ < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (primorial 7 : ℝ)) :=
            exp_gamma_mul_log_log_5040_lt_of_gt hgt
    · rw [robinsInequality_iff_abundancyIndex_lt (primorial_pos 8)]
      have hgt : 5040 < primorial 8 := by rw [primorial_small_vals.2.2.2.2.2.2.2]; decide
      rw [abundancyIndex_primorial_eight]
      calc (165888 / 46189 : ℝ)
          < 3816 / 1000 := by norm_num
        _ < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log 5040) :=
            three_point_eight_one_six_lt_exp_gamma_mul_log_log_5040
        _ < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (primorial 8 : ℝ)) :=
            exp_gamma_mul_log_log_5040_lt_of_gt hgt
  · have hm9 : 9 ≤ m := by omega
    rw [robinsInequality_iff_abundancyIndex_lt (primorial_pos m)]
    have hsplit : ((primorial m).abundancyIndex : ℝ) =
        (165888 / 46189) *
          ∏ j ∈ Finset.Ico 8 m,
            (((Nat.nth Nat.Prime j : ℝ) + 1) / (Nat.nth Nat.Prime j : ℝ)) := by
      have hunion : Finset.range m = Finset.range 8 ∪ Finset.Ico 8 m := by
        ext j
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      have hdisj : Disjoint (Finset.range 8) (Finset.Ico 8 m) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2
        omega
      rw [abundancyIndex_primorial_eq, hunion, Finset.prod_union hdisj,
        ← abundancyIndex_primorial_eq 8, abundancyIndex_primorial_eight]
    have htail_le :
        (∏ j ∈ Finset.Ico 8 m,
          (((Nat.nth Nat.Prime j : ℝ) + 1) / (Nat.nth Nat.Prime j : ℝ))) ≤
          Real.log (m : ℝ) / Real.log 8 := by
      have hterm_pos : ∀ j ∈ Finset.Ico 8 m,
          0 < ((Nat.nth Nat.Prime j : ℝ) + 1) / (Nat.nth Nat.Prime j : ℝ) := by
        intro j _
        have hp : (0 : ℝ) < (Nat.nth Nat.Prime j : ℝ) :=
          Nat.cast_pos.mpr (Nat.prime_nth_prime j).pos
        positivity
      have hprod_pos : 0 < ∏ j ∈ Finset.Ico 8 m,
          (((Nat.nth Nat.Prime j : ℝ) + 1) / (Nat.nth Nat.Prime j : ℝ)) :=
        Finset.prod_pos hterm_pos
      have hlog8_pos : 0 < Real.log (8 : ℝ) := Real.log_pos (by norm_num)
      have hlogm_pos : 0 < Real.log (m : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < m by omega))
      rw [← Real.log_le_log_iff hprod_pos (_root_.div_pos hlogm_pos hlog8_pos),
        Real.log_prod fun j hj ↦ (hterm_pos j hj).ne',
        Real.log_div hlogm_pos.ne' hlog8_pos.ne']
      have hsum_le :
          (∑ j ∈ Finset.Ico 8 m,
            Real.log (((Nat.nth Nat.Prime j : ℝ) + 1) / (Nat.nth Nat.Prime j : ℝ))) ≤
            ∑ j ∈ Finset.Ico 8 m,
              (Real.log (Real.log ((j : ℝ) + 1)) - Real.log (Real.log (j : ℝ))) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj8 : 8 ≤ j := (Finset.mem_Ico.mp hj).1
        have hp_pos : (0 : ℝ) < (Nat.nth Nat.Prime j : ℝ) :=
          Nat.cast_pos.mpr (Nat.prime_nth_prime j).pos
        have hdiv_eq : ((Nat.nth Nat.Prime j : ℝ) + 1) / (Nat.nth Nat.Prime j : ℝ) =
            1 + 1 / (Nat.nth Nat.Prime j : ℝ) := by field_simp [hp_pos.ne']
        have hlog1 : Real.log (1 + 1 / (Nat.nth Nat.Prime j : ℝ)) ≤
            1 / (Nat.nth Nat.Prime j : ℝ) := by
          have := Real.log_le_sub_one_of_pos (x := 1 + 1 / (Nat.nth Nat.Prime j : ℝ))
            (by positivity)
          linarith
        have hrosser := Nat.rosser_nth_prime_lower_bound j
        have hj1_pos : (0 : ℝ) < (j + 1 : ℝ) * Real.log (j + 1 : ℝ) := by
          have : (1 : ℝ) < (j + 1 : ℝ) := by
            have : (8 : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj8
            linarith
          exact mul_pos (by linarith) (Real.log_pos this)
        have hinv : 1 / (Nat.nth Nat.Prime j : ℝ) ≤
            1 / (((j : ℝ) + 1) * Real.log ((j : ℝ) + 1)) :=
          one_div_le_one_div_of_le hj1_pos hrosser
        have hmvt := (inv_succ_mul_log_lt_log_log_diff (show 3 ≤ j by omega)).le
        rw [hdiv_eq]
        exact (hlog1.trans hinv).trans hmvt
      have htel :
          (∑ j ∈ Finset.Ico 8 m,
            (Real.log (Real.log ((j : ℝ) + 1)) - Real.log (Real.log (j : ℝ)))) =
            Real.log (Real.log (m : ℝ)) - Real.log (Real.log (8 : ℝ)) := by
        have hf : ∀ j : ℕ, Real.log (Real.log ((j + 1 : ℕ) : ℝ)) -
            Real.log (Real.log (j : ℝ)) =
            Real.log (Real.log ((j : ℝ) + 1)) - Real.log (Real.log (j : ℝ)) := by
          intro j; push_cast; rfl
        simpa [hf] using
          Finset.sum_Ico_sub (fun k : ℕ ↦ Real.log (Real.log (k : ℝ))) (show 8 ≤ m by omega)
      rw [htel] at hsum_le
      simpa using hsum_le
    have hlog8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      norm_num
    have hcoeff_lt : (165888 / 46189 : ℝ) / (3 * Real.log 2) <
        Real.exp Real.eulerMascheroniConstant := by
      have hlog2 : (6931 / 10000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hdiv : (165888 / 46189 : ℝ) / (3 * Real.log 2) <
          (165888 / 46189 : ℝ) / (3 * (6931 / 10000)) :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
      calc (165888 / 46189 : ℝ) / (3 * Real.log 2)
          < (165888 / 46189 : ℝ) / (3 * (6931 / 10000)) := hdiv
        _ < 1781 / 1000 := by norm_num
        _ < Real.exp Real.eulerMascheroniConstant := exp_gamma_gt_1781
    have hlogm_pos : 0 < Real.log (m : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < m by omega))
    have hll_gt : Real.log (m : ℝ) < Real.log (Real.log (primorial m : ℝ)) := by
      have hexp_lt := exp_lt_primorial hm
      have hlog_gt : (m : ℝ) < Real.log (primorial m : ℝ) :=
        (Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr (primorial_pos m))).mpr hexp_lt
      exact Real.log_lt_log (by exact_mod_cast (show 0 < m by omega)) hlog_gt
    rw [hsplit]
    calc (165888 / 46189 : ℝ) *
          ∏ j ∈ Finset.Ico 8 m,
            (((Nat.nth Nat.Prime j : ℝ) + 1) / (Nat.nth Nat.Prime j : ℝ))
        ≤ (165888 / 46189) * (Real.log (m : ℝ) / Real.log 8) :=
          mul_le_mul_of_nonneg_left htail_le (by norm_num)
      _ = ((165888 / 46189) / (3 * Real.log 2)) * Real.log (m : ℝ) := by
          rw [hlog8]; ring
      _ < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (primorial m : ℝ)) :=
          mul_lt_mul'' hcoeff_lt hll_gt (by positivity) hlogm_pos.le

/-- Every primorial strictly exceeding $5040$ satisfies Robin's inequality. -/
theorem robinsInequality_primorial_of_gt_5040 {m : ℕ} (hn : 5040 < primorial m) :
    RobinsInequality (primorial m) := by
  refine robinsInequality_primorial_of_four_le ?_
  by_contra! hlt
  obtain ⟨h1, h2, h3, _⟩ := primorial_small_vals
  interval_cases m <;> simp_all

private lemma squarefree_eq_prod_primeFactors {n : ℕ} (hsq : Squarefree n) :
    n = ∏ p ∈ n.primeFactors, p := by
  have hn0 : n ≠ 0 := hsq.ne_zero
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
  rw [Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpos : 1 ≤ n.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))
  have hle1 : n.factorization p ≤ 1 := by
    by_contra! hgt
    have hdvd : p ^ 2 ∣ n :=
      (hpr.pow_dvd_iff_le_factorization hn0).mpr hgt
    exact hpr.not_isUnit (hsq p (by rw [sq] at hdvd; exact hdvd))
  have heq1 : n.factorization p = 1 := by omega
  rw [heq1, pow_one]

private lemma nth_prime_le_orderEmb_primeFactors {n m : ℕ} (hm : n.primeFactors.card = m) :
    ∀ j : Fin m, Nat.nth Nat.Prime j.val ≤ n.primeFactors.orderEmbOfFin hm j := by
  let emb := n.primeFactors.orderEmbOfFin hm
  have hpS : ∀ j : Fin m, (emb j).Prime := fun j ↦
    Nat.prime_of_mem_primeFactors (n.primeFactors.orderEmbOfFin_mem hm j)
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have haux : ∀ i (hi : i < m), Nat.nth Nat.Prime i ≤ emb ⟨i, hi⟩ := by
    intro i hi
    induction i with
    | zero => exact Nat.nth_prime_zero_eq_two.le.trans (hpS ⟨0, hi⟩).two_le
    | succ k ih =>
      have hlt : Nat.nth Nat.Prime k <
          Nat.nth Nat.Prime (Nat.count Nat.Prime (emb ⟨k + 1, hi⟩)) :=
        (ih (Nat.lt_of_succ_lt hi)).trans_lt
          ((emb.strictMono (Nat.lt_succ_self k)).trans_eq
            (Nat.nth_count (hpS ⟨k + 1, hi⟩)).symm)
      exact (hmono.monotone (hmono.lt_iff_lt.mp hlt)).trans_eq
        (Nat.nth_count (hpS ⟨k + 1, hi⟩))
  exact fun j ↦ haux j.val j.isLt

private lemma robinsInequality_of_squarefree_card {n m : ℕ} (hsq : Squarefree n) (hn : 30 < n)
    (hm : n.primeFactors.card = m) : RobinsInequality n := by
  let e : Fin m ↪o ℕ := n.primeFactors.orderEmbOfFin hm
  have he_prime : ∀ j : Fin m, (e j).Prime := fun j ↦
    Nat.prime_of_mem_primeFactors (n.primeFactors.orderEmbOfFin_mem hm j)
  have hn_eq : n = ∏ j : Fin m, (e j) ^ 1 := by
    rw [squarefree_eq_prod_primeFactors hsq]
    have hmap : Finset.univ.map e.toEmbedding = n.primeFactors := by ext; simp [e]
    conv_lhs => rw [← hmap, Finset.prod_map]
    simp
  have hnth_le : ∀ j : Fin m, Nat.nth Nat.Prime j.val ≤ e j :=
    nth_prime_le_orderEmb_primeFactors hm
  by_cases hm4 : 4 ≤ m
  · rw [hn_eq]
    have hprim_eq : ∏ j : Fin m, (Nat.nth Nat.Prime j.val) ^ 1 = primorial m := by
      simp [primorial_def]
    refine robinsInequality_prod_prime_pow_of_le
      (fun j ↦ Nat.prime_nth_prime j.val) (nth_prime_fin_injective m)
      he_prime e.injective hnth_le ?_
    rw [hprim_eq]
    exact robinsInequality_primorial_of_four_le hm4
  · interval_cases m
    · rw [Fin.prod_univ_zero] at hn_eq
      omega
    · rw [Fin.prod_univ_one, pow_one] at hn_eq
      have he0_gt : 30 < e 0 := hn_eq ▸ hn
      let p : Fin 1 → ℕ := ![7]
      have hp_pr : ∀ j : Fin 1, (p j).Prime := by intro j; fin_cases j; decide
      have hp_inj : Function.Injective p := fun i j _ ↦ Subsingleton.elim i j
      have hle : ∀ j : Fin 1, p j ≤ e j := by
        intro j; fin_cases j; dsimp [p]; omega
      have h7 : RobinsInequality (∏ j : Fin 1, p j ^ 1) := by
        simpa [p] using robinsInequality_seven
      have hres := robinsInequality_prod_prime_pow_of_le hp_pr hp_inj he_prime e.injective hle h7
      simpa [← hn_eq] using hres
    · rw [Fin.prod_univ_two, pow_one, pow_one] at hn_eq
      have hlt01 : e 0 < e 1 := e.strictMono (by decide : (0 : Fin 2) < 1)
      have he0_ge2 : 2 ≤ e 0 := (he_prime 0).two_le
      have he1_ge7 : 7 ≤ e 1 := by
        by_contra! hlt7
        have hp1 : (e 1).Prime := he_prime 1
        have hp0 : (e 0).Prime := he_prime 0
        have he1_ge2 : 2 ≤ e 1 := hp1.two_le
        have he1_le5 : e 1 ≤ 5 := by
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt7) with h6 | hle5
          · exact absurd (h6 ▸ hp1) (by decide)
          · omega
        have he0_le3 : e 0 ≤ 3 := by
          have hlt5 : e 0 ≤ 4 := by omega
          rcases eq_or_lt_of_le hlt5 with h4 | hle3
          · exact absurd (h4 ▸ hp0) (by decide)
          · omega
        have hmul_le : e 0 * e 1 ≤ 15 := Nat.mul_le_mul he0_le3 he1_le5
        omega
      let p : Fin 2 → ℕ := ![2, 7]
      have hp_pr : ∀ j : Fin 2, (p j).Prime := by intro j; fin_cases j <;> decide
      have hp_inj : Function.Injective p := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [p]
      have hle : ∀ j : Fin 2, p j ≤ e j := by
        intro j; fin_cases j
        · exact he0_ge2
        · exact he1_ge7
      have h14 : RobinsInequality (∏ j : Fin 2, p j ^ 1) := by
        simpa [p, Fin.prod_univ_two] using robinsInequality_14
      have hres := robinsInequality_prod_prime_pow_of_le hp_pr hp_inj he_prime e.injective hle h14
      rw [Fin.prod_univ_two, pow_one, pow_one, ← hn_eq] at hres
      exact hres
    · rw [Fin.prod_univ_three, pow_one, pow_one, pow_one] at hn_eq
      have hlt01 : e 0 < e 1 := e.strictMono (by decide : (0 : Fin 3) < 1)
      have hlt12 : e 1 < e 2 := e.strictMono (by decide : (1 : Fin 3) < 2)
      have he0_ge2 : 2 ≤ e 0 := (he_prime 0).two_le
      have he1_ge3 : 3 ≤ e 1 := by omega
      have he2_ge7 : 7 ≤ e 2 := by
        by_contra! hlt7
        have hp2 : (e 2).Prime := he_prime 2
        have hp1 : (e 1).Prime := he_prime 1
        have he2_le5 : e 2 ≤ 5 := by
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt7) with h6 | hle5
          · exact absurd (h6 ▸ hp2) (by decide)
          · omega
        have he1_le3 : e 1 ≤ 3 := by
          have hlt5 : e 1 ≤ 4 := by omega
          rcases eq_or_lt_of_le hlt5 with h4 | hle3
          · exact absurd (h4 ▸ hp1) (by decide)
          · omega
        have he0_le2 : e 0 ≤ 2 := by omega
        have hmul_le : e 0 * e 1 * e 2 ≤ 30 :=
          Nat.mul_le_mul (Nat.mul_le_mul he0_le2 he1_le3) he2_le5
        omega
      let p : Fin 3 → ℕ := ![2, 3, 7]
      have hp_pr : ∀ j : Fin 3, (p j).Prime := by intro j; fin_cases j <;> decide
      have hp_inj : Function.Injective p := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [p]
      have hle : ∀ j : Fin 3, p j ≤ e j := by
        intro j; fin_cases j
        · exact he0_ge2
        · exact he1_ge3
        · exact he2_ge7
      have h42 : RobinsInequality (∏ j : Fin 3, p j ^ 1) := by
        simpa [p, Fin.prod_univ_three] using robinsInequality_42
      have hres := robinsInequality_prod_prime_pow_of_le hp_pr hp_inj he_prime e.injective hle h42
      rw [Fin.prod_univ_three, pow_one, pow_one, pow_one, ← hn_eq] at hres
      exact hres

/-- Every squarefree natural number strictly greater than $30$ satisfies Robin's inequality. -/
theorem robinsInequality_of_squarefree_of_gt_thirty {n : ℕ} (hsq : Squarefree n) (hn : 30 < n) :
    RobinsInequality n :=
  robinsInequality_of_squarefree_card hsq hn rfl

/-- Every product of distinct prime numbers strictly exceeding $5040$ satisfies Robin's inequality
(without any upper bound on the number $m$ of prime factors). -/
theorem robinsInequality_prod_distinct_primes {m : ℕ} {p : Fin m → ℕ}
    (hp : ∀ j, (p j).Prime) (hinj : Function.Injective p) (hn : 5040 < ∏ j, p j) :
    RobinsInequality (∏ j, p j) := by
  have hsq : Squarefree (∏ j, p j) := by
    have haux : ∀ s : Finset (Fin m), Squarefree (∏ j ∈ s, p j) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a t hat ih =>
        rw [Finset.prod_cons]
        have hcop : (p a).Coprime (∏ j ∈ t, p j) :=
          Nat.Coprime.prod_right fun j hj ↦
            (Nat.coprime_primes (hp a) (hp j)).mpr (hinj.ne fun heq ↦ hat (heq ▸ hj))
        exact (Nat.squarefree_mul hcop).mpr ⟨(hp a).squarefree, ih⟩
    exact haux Finset.univ
  exact robinsInequality_of_squarefree_of_gt_thirty hsq (by omega)

/-! ### Prime-exponent step predicates and closing equivalence with Robin's inequality -/

/-- Inductive preservation formulation of the prime-exponent increment property: whenever
$n = \prod_{i=1}^m p_i^{k_i} > 5040$ is a product of positive powers of distinct primes satisfying
Robin's inequality, incrementing any single prime exponent $k_j \mapsto k_j + 1$ preserves Robin's
inequality. -/
@[expose] def PrimeFactorStepPreservesRobin : Prop :=
  ∀ ⦃m : ℕ⦄ {p k : Fin m → ℕ},
    (∀ i, (p i).Prime) → Function.Injective p → (∀ i, 1 ≤ k i) →
      5040 < ∏ i, p i ^ k i → RobinsInequality (∏ i, p i ^ k i) →
        ∀ j : Fin m, RobinsInequality (∏ i, p i ^ (if i = j then k i + 1 else k i))

/-- Definitional unfolding equality for `PrimeFactorStepPreservesRobin`. -/
theorem primeFactorStepPreservesRobin_def :
    PrimeFactorStepPreservesRobin =
      ∀ ⦃m : ℕ⦄ {p k : Fin m → ℕ},
        (∀ i, (p i).Prime) → Function.Injective p → (∀ i, 1 ≤ k i) →
          5040 < ∏ i, p i ^ k i → RobinsInequality (∏ i, p i ^ k i) →
            ∀ j : Fin m, RobinsInequality (∏ i, p i ^ (if i = j then k i + 1 else k i)) :=
  rfl

private lemma prod_prime_pow_update_succ {m : ℕ} (p k : Fin m → ℕ) (j : Fin m) :
    (∏ i, p i ^ (if i = j then k i + 1 else k i)) = (∏ i, p i ^ k i) * p j := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  conv_rhs => rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ p i ^ k i) (Finset.mem_univ j)]
  have hprod : (∏ i ∈ Finset.univ.erase j, p i ^ (if i = j then k i + 1 else k i)) =
      ∏ i ∈ Finset.univ.erase j, p i ^ k i := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hne : i ≠ j := Finset.ne_of_mem_erase hi
    simp [hne]
  simp only [ ↓reduceIte, hprod, pow_succ]
  ring

private lemma mem_primeFactors_prod_prime_pow {m : ℕ} {p k : Fin m → ℕ}
    (hp : ∀ i, (p i).Prime) (hk : ∀ i, 1 ≤ k i) (j : Fin m) :
    p j ∈ (∏ i, p i ^ k i).primeFactors := by
  refine Nat.mem_primeFactors.mpr ⟨hp j, ?_, ?_⟩
  · have hkj : k j ≠ 0 := by have := hk j; omega
    refine dvd_trans (dvd_pow_self (p j) hkj) ?_
    exact Finset.dvd_prod_of_mem (fun i ↦ p i ^ k i) (Finset.mem_univ j)
  · exact (Finset.prod_pos fun i _ ↦ pow_pos (hp i).pos (k i)).ne'

private lemma exists_fin_prod_prime_pow_of_pos {n : ℕ} (hn : 0 < n) :
    ∃ (m : ℕ) (p k : Fin m → ℕ),
      (∀ i, (p i).Prime) ∧ Function.Injective p ∧ (∀ i, 1 ≤ k i) ∧
        (∏ i, p i ^ k i) = n ∧ ∀ q ∈ n.primeFactors, ∃ j : Fin m, p j = q := by
  set S := n.primeFactors
  set m := S.card
  let e : Fin m ↪o ℕ := S.orderEmbOfFin rfl
  let k : Fin m → ℕ := fun i ↦ n.factorization (e i)
  refine ⟨m, e, k, ?_, e.injective, ?_, ?_, ?_⟩
  · exact fun i ↦ Nat.prime_of_mem_primeFactors (S.orderEmbOfFin_mem rfl i)
  · intro i
    exact Nat.pos_of_ne_zero
      (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ S.orderEmbOfFin_mem rfl i))
  · have hmap : Finset.univ.map e.toEmbedding = S := by ext; simp [e]
    calc (∏ i : Fin m, e i ^ k i)
        = ∏ q ∈ Finset.univ.map e.toEmbedding, q ^ n.factorization q := by
            rw [Finset.prod_map]; rfl
      _ = ∏ q ∈ S, q ^ n.factorization q := by rw [hmap]
      _ = n := by
          simpa [Finsupp.prod, Nat.support_factorization, S] using
            Nat.prod_factorization_pow_eq_self hn.ne'
  · intro q hq
    have hmap : Finset.univ.map e.toEmbedding = S := by ext; simp [e]
    rw [← hmap, Finset.mem_map] at hq
    obtain ⟨j, _, rfl⟩ := hq
    exact ⟨j, rfl⟩

/-- `PrimeFactorStepPreservesRobin` is equivalent to the prime-factor formulation: for every
$n > 5040$ satisfying `RobinsInequality n` and every $p \in n.\mathrm{primeFactors}$,
`RobinsInequality (n * p)` holds. -/
@[grind =]
theorem primeFactorStepPreservesRobin_iff_primeFactors :
    PrimeFactorStepPreservesRobin ↔
      ∀ n : ℕ, 5040 < n → RobinsInequality n →
        ∀ p ∈ n.primeFactors, RobinsInequality (n * p) := by
  rw [primeFactorStepPreservesRobin_def]
  constructor
  · intro h n hn hrob q hq
    have hn_pos : 0 < n := by omega
    obtain ⟨m, p, k, hp, hinj, hk, hprod, hmem⟩ := exists_fin_prod_prime_pow_of_pos hn_pos
    obtain ⟨j, rfl⟩ := hmem q hq
    have hstep := h hp hinj hk (hprod.symm ▸ hn) (hprod.symm ▸ hrob) j
    rwa [prod_prime_pow_update_succ, hprod] at hstep
  · intro h m p k hp _ hk hn hrob j
    rw [prod_prime_pow_update_succ]
    exact h _ hn hrob (p j) (mem_primeFactors_prod_prime_pow hp hk j)

/-- Direct formulation of the prime-exponent increment property above $5040$: for every product
$n = \prod_{i=1}^m p_i^{k_i} > 5040$ of positive powers of distinct primes and every index $j$,
the incremented product $\prod_{i=1}^m p_i^{k'_i}$ (with $k'_j = k_j + 1$ and $k'_i = k_i$ for
$i \ne j$) satisfies Robin's inequality. -/
@[expose] def PrimeFactorStepValidAbove5040 : Prop :=
  ∀ ⦃m : ℕ⦄ {p k : Fin m → ℕ},
    (∀ i, (p i).Prime) → Function.Injective p → (∀ i, 1 ≤ k i) →
      5040 < ∏ i, p i ^ k i →
        ∀ j : Fin m, RobinsInequality (∏ i, p i ^ (if i = j then k i + 1 else k i))

/-- Definitional unfolding equality for `PrimeFactorStepValidAbove5040`. -/
theorem primeFactorStepValidAbove5040_def :
    PrimeFactorStepValidAbove5040 =
      ∀ ⦃m : ℕ⦄ {p k : Fin m → ℕ},
        (∀ i, (p i).Prime) → Function.Injective p → (∀ i, 1 ≤ k i) →
          5040 < ∏ i, p i ^ k i →
            ∀ j : Fin m, RobinsInequality (∏ i, p i ^ (if i = j then k i + 1 else k i)) :=
  rfl

/-- `PrimeFactorStepValidAbove5040` is equivalent to the prime-factor formulation: for every
$n > 5040$ and every $p \in n.\mathrm{primeFactors}$, `RobinsInequality (n * p)` holds. -/
@[grind =]
theorem primeFactorStepValidAbove5040_iff_primeFactors :
    PrimeFactorStepValidAbove5040 ↔
      ∀ n : ℕ, 5040 < n → ∀ p ∈ n.primeFactors, RobinsInequality (n * p) := by
  rw [primeFactorStepValidAbove5040_def]
  constructor
  · intro h n hn q hq
    have hn_pos : 0 < n := by omega
    obtain ⟨m, p, k, hp, hinj, hk, hprod, hmem⟩ := exists_fin_prod_prime_pow_of_pos hn_pos
    obtain ⟨j, rfl⟩ := hmem q hq
    have hstep := h hp hinj hk (hprod.symm ▸ hn) j
    rwa [prod_prime_pow_update_succ, hprod] at hstep
  · intro h m p k hp _ hk hn j
    rw [prod_prime_pow_update_succ]
    exact h _ hn (p j) (mem_primeFactors_prod_prime_pow hp hk j)

private lemma abundancyIndex_le_euler_prod (n : ℕ) (hn : n ≠ 0) :
    (n.abundancyIndex : ℝ) ≤ ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Nat.support_factorization]
  calc ((∏ p ∈ n.primeFactors, p ^ n.factorization p).abundancyIndex : ℝ)
      ≤ ∏ p ∈ n.primeFactors, ((p ^ n.factorization p).abundancyIndex : ℝ) :=
        abundancyIndex_finset_prod_le n.primeFactors (fun p ↦ p ^ n.factorization p)
    _ ≤ ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
        refine Finset.prod_le_prod₀
          (fun p _ ↦ by exact_mod_cast (p ^ n.factorization p).abundancyIndex_nonneg)
          fun p hp ↦ ?_
        have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
        rw [hpr.cast_abundancyIndex_pow_eq_mul_one_sub]
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hpr.two_le
        have hpos : 0 < (p : ℝ) / ((p : ℝ) - 1) := _root_.div_pos (by linarith) (by linarith)
        have h1 : 1 - 1 / (p : ℝ) ^ (n.factorization p + 1) ≤ 1 := by
          have : 0 ≤ 1 / (p : ℝ) ^ (n.factorization p + 1) := by positivity
          linarith
        nlinarith

private lemma robinsInequality_of_small_quotient_card {n p c : ℕ} (hp : p.Prime)
    (hp_mem : p ∈ n.primeFactors) (hn_le : n ≤ 5040) (hN : 55440 < n * p)
    (hc : (n * p).primeFactors.card = c) : RobinsInequality (n * p) := by
  set N := n * p
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hp_mem).2.2
  have hN_pos : 0 < N := by omega
  have hp13 : 13 ≤ p := by
    have hp12 : 12 ≤ p := by
      by_contra! hlt
      have hp_le11 : p ≤ 11 := by omega
      have hmul : n * p ≤ 55440 := by
        calc n * p ≤ 5040 * 11 := Nat.mul_le_mul hn_le hp_le11
          _ = 55440 := by norm_num
      omega
    by_contra! hlt
    have hp12_eq : p = 12 := by omega
    exact absurd (hp12_eq ▸ hp) (by decide)
  have hpf_eq : N.primeFactors = n.primeFactors := by
    rw [Nat.primeFactors_mul hn_pos.ne' hp.ne_zero, hp.primeFactors,
      Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hp_mem)]
  let e : Fin c ↪o ℕ := N.primeFactors.orderEmbOfFin hc
  have he_pr : ∀ i : Fin c, (e i).Prime := fun i ↦
    Nat.prime_of_mem_primeFactors (N.primeFactors.orderEmbOfFin_mem hc i)
  have hnth_le : ∀ i : Fin c, Nat.nth Nat.Prime i.val ≤ e i :=
    nth_prime_le_orderEmb_primeFactors hc
  have heul_eq : (∏ q ∈ N.primeFactors, ((q : ℝ) / ((q : ℝ) - 1))) =
      ∏ i : Fin c, ((e i : ℝ) / ((e i : ℝ) - 1)) := by
    have hmap : Finset.univ.map e.toEmbedding = N.primeFactors := by ext; simp [e]
    conv_lhs => rw [← hmap, Finset.prod_map]
    rfl
  have he_nn : ∀ i : Fin c, 0 ≤ (e i : ℝ) / ((e i : ℝ) - 1) := by
    intro i
    have h2 : (2 : ℝ) ≤ (e i : ℝ) := Nat.ofNat_le_cast.mpr (he_pr i).two_le
    exact div_nonneg (by linarith) (by linarith)
  have hdiv_anti : ∀ {a b : ℕ}, 2 ≤ a → a ≤ b →
      (b : ℝ) / ((b : ℝ) - 1) ≤ (a : ℝ) / ((a : ℝ) - 1) := Nat.nat_div_pred_le
  have hc_lt6 : c < 6 := by
    by_contra! hc6
    have hcard_n : 6 ≤ ArithmeticFunction.cardDistinctFactors n := by
      rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, ← hpf_eq, hc]
      exact hc6
    have h30030 := Nat.thirty_thousand_thirty_le_of_six_le_cardDistinctFactors hcard_n
    omega
  rw [robinsInequality_iff_abundancyIndex_lt hN_pos]
  interval_cases c
  · have h1 : N = 1 :=
      (Nat.primeFactors_eq_empty.mp (Finset.card_eq_zero.mp hc)).resolve_left hN_pos.ne'
    omega
  · have hI : (N.abundancyIndex : ℝ) ≤ 2 := by
      calc (N.abundancyIndex : ℝ)
          ≤ ∏ q ∈ N.primeFactors, ((q : ℝ) / ((q : ℝ) - 1)) :=
              abundancyIndex_le_euler_prod N hN_pos.ne'
        _ = ∏ i : Fin 1, ((e i : ℝ) / ((e i : ℝ) - 1)) := heul_eq
        _ = (e 0 : ℝ) / ((e 0 : ℝ) - 1) := Fin.prod_univ_one _
        _ ≤ (2 : ℝ) / ((2 : ℝ) - 1) := hdiv_anti (by decide) (he_pr 0).two_le
        _ = 2 := by norm_num
    calc (N.abundancyIndex : ℝ) ≤ 2 := hI
      _ < 3816 / 1000 := by norm_num
      _ < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log 5040) :=
          three_point_eight_one_six_lt_exp_gamma_mul_log_log_5040
      _ < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (N : ℝ)) :=
          exp_gamma_mul_log_log_5040_lt_of_gt (by omega)
  · have hI : (N.abundancyIndex : ℝ) ≤ 3 := by
      let b : Fin 2 → ℕ := ![2, 3]
      have hprod_le : (∏ i : Fin 2, ((e i : ℝ) / ((e i : ℝ) - 1))) ≤
          ∏ i : Fin 2, ((b i : ℝ) / ((b i : ℝ) - 1)) := by
        refine Finset.prod_le_prod₀ (fun i _ ↦ he_nn i) fun i _ ↦ ?_
        fin_cases i
        · exact hdiv_anti (by decide) (by simpa [b] using hnth_le 0)
        · exact hdiv_anti (by decide) (by simpa [b] using hnth_le 1)
      calc (N.abundancyIndex : ℝ)
          ≤ ∏ q ∈ N.primeFactors, ((q : ℝ) / ((q : ℝ) - 1)) :=
              abundancyIndex_le_euler_prod N hN_pos.ne'
        _ = ∏ i : Fin 2, ((e i : ℝ) / ((e i : ℝ) - 1)) := heul_eq
        _ ≤ ∏ i : Fin 2, ((b i : ℝ) / ((b i : ℝ) - 1)) := hprod_le
        _ = 3 := by norm_num [b, Fin.prod_univ_two]
    calc (N.abundancyIndex : ℝ) ≤ 3 := hI
      _ < 3816 / 1000 := by norm_num
      _ < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log 5040) :=
          three_point_eight_one_six_lt_exp_gamma_mul_log_log_5040
      _ < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (N : ℝ)) :=
          exp_gamma_mul_log_log_5040_lt_of_gt (by omega)
  · have hI : (N.abundancyIndex : ℝ) ≤ 15 / 4 := by
      let b : Fin 3 → ℕ := ![2, 3, 5]
      have hprod_le : (∏ i : Fin 3, ((e i : ℝ) / ((e i : ℝ) - 1))) ≤
          ∏ i : Fin 3, ((b i : ℝ) / ((b i : ℝ) - 1)) := by
        refine Finset.prod_le_prod₀ (fun i _ ↦ he_nn i) fun i _ ↦ ?_
        fin_cases i
        · exact hdiv_anti (by decide) (by simpa [b] using hnth_le 0)
        · exact hdiv_anti (by decide) (by simpa [b] using hnth_le 1)
        · exact hdiv_anti (by decide) (by simpa [b] using hnth_le 2)
      calc (N.abundancyIndex : ℝ)
          ≤ ∏ q ∈ N.primeFactors, ((q : ℝ) / ((q : ℝ) - 1)) :=
              abundancyIndex_le_euler_prod N hN_pos.ne'
        _ = ∏ i : Fin 3, ((e i : ℝ) / ((e i : ℝ) - 1)) := heul_eq
        _ ≤ ∏ i : Fin 3, ((b i : ℝ) / ((b i : ℝ) - 1)) := hprod_le
        _ = 15 / 4 := by norm_num [b, Fin.prod_univ_three]
    calc (N.abundancyIndex : ℝ) ≤ 15 / 4 := hI
      _ < 3816 / 1000 := by norm_num
      _ < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log 5040) :=
          three_point_eight_one_six_lt_exp_gamma_mul_log_log_5040
      _ < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (N : ℝ)) :=
          exp_gamma_mul_log_log_5040_lt_of_gt (by omega)
  · -- Case `c = 4`: `e 3 ≥ p ≥ 13`, so `I(N) ≤ 65 / 16 < e^γ log(log N)`.
    have hp_mem_N : p ∈ N.primeFactors := hpf_eq.symm ▸ hp_mem
    have hmap : Finset.univ.map e.toEmbedding = N.primeFactors := by ext; simp [e]
    rw [← hmap, Finset.mem_map] at hp_mem_N
    obtain ⟨idx, _, hidx_eq⟩ := hp_mem_N
    have he3_ge13 : 13 ≤ e 3 := by
      have hidx_le : idx ≤ 3 := Fin.le_last idx
      exact hp13.trans (hidx_eq ▸ e.monotone hidx_le)
    let b : Fin 4 → ℕ := ![2, 3, 5, 13]
    have hprod_le : (∏ i : Fin 4, ((e i : ℝ) / ((e i : ℝ) - 1))) ≤
        ∏ i : Fin 4, ((b i : ℝ) / ((b i : ℝ) - 1)) := by
      refine Finset.prod_le_prod₀ (fun i _ ↦ he_nn i) fun i _ ↦ ?_
      fin_cases i
      · exact hdiv_anti (by decide) (by simpa [b] using hnth_le 0)
      · exact hdiv_anti (by decide) (by simpa [b] using hnth_le 1)
      · exact hdiv_anti (by decide) (by simpa [b] using hnth_le 2)
      · exact hdiv_anti (by decide) he3_ge13
    have hI : (N.abundancyIndex : ℝ) ≤ 65 / 16 := by
      calc (N.abundancyIndex : ℝ)
          ≤ ∏ q ∈ N.primeFactors, ((q : ℝ) / ((q : ℝ) - 1)) :=
              abundancyIndex_le_euler_prod N hN_pos.ne'
        _ = ∏ i : Fin 4, ((e i : ℝ) / ((e i : ℝ) - 1)) := heul_eq
        _ ≤ ∏ i : Fin 4, ((b i : ℝ) / ((b i : ℝ) - 1)) := hprod_le
        _ = 65 / 16 := by norm_num [b, Fin.prod_univ_succ, Fin.prod_univ_three]
    have hlog55440 : (54 / 5 : ℝ) < Real.log (55440 : ℝ) := by
      simpa using rat_lt_log_of_pow_lt (a := 54) (b := 5) (x := 55440) (by decide)
        (by norm_num) (by norm_num)
    have hll55440 : (19 / 8 : ℝ) < Real.log (Real.log (55440 : ℝ)) := by
      have h2 : (19 / 8 : ℝ) < Real.log (54 / 5 : ℝ) := by
        simpa using rat_lt_log_of_pow_lt (a := 19) (b := 8) (x := 54 / 5) (by decide)
          (by norm_num) (by norm_num)
      exact h2.trans (Real.log_lt_log (by norm_num) hlog55440)
    have hllN : (19 / 8 : ℝ) < Real.log (Real.log (N : ℝ)) := by
      have hN_gt : (55440 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      exact hll55440.trans (Real.log_lt_log (by linarith) (Real.log_lt_log (by norm_num) hN_gt))
    calc (N.abundancyIndex : ℝ) ≤ 65 / 16 := hI
      _ < (1781 / 1000) * (19 / 8) := by norm_num
      _ < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (N : ℝ)) :=
          mul_lt_mul'' exp_gamma_gt_1781 hllN (by norm_num) (by norm_num)
  · -- Case `c = 5`: `n` has 5 distinct prime factors including `p ≥ 13`, and `n ≤ 5040`,
    -- forcing `n` to be squarefree (`2 * 3 * 5 * 7 * 13 = 2730`, `2 * 2730 = 5460 > 5040`).
    have hrad_dvd : (∏ q ∈ n.primeFactors, q) ∣ n := by
      rw [← Nat.radical_eq_prod_primeFactors]
      exact UniqueFactorizationMonoid.radical_dvd_self
    have hp_mem_N : p ∈ N.primeFactors := hpf_eq.symm ▸ hp_mem
    have hmap : Finset.univ.map e.toEmbedding = N.primeFactors := by ext; simp [e]
    rw [← hmap, Finset.mem_map] at hp_mem_N
    obtain ⟨idx, _, hidx_eq⟩ := hp_mem_N
    have he4_ge13 : 13 ≤ e 4 := by
      have hidx_le : idx ≤ 4 := Fin.le_last idx
      exact hp13.trans (hidx_eq ▸ e.monotone hidx_le)
    let b : Fin 5 → ℕ := ![2, 3, 5, 7, 13]
    have hb_le : ∀ i : Fin 5, b i ≤ e i := by
      intro i
      fin_cases i
      · simpa [b] using hnth_le 0
      · simpa [b] using hnth_le 1
      · simpa [b] using hnth_le 2
      · simpa [b] using hnth_le 3
      · exact he4_ge13
    have hprod_ge2730 : 2730 ≤ ∏ q ∈ n.primeFactors, q := by
      rw [← hpf_eq, ← hmap, Finset.prod_map]
      calc 2730 = ∏ i : Fin 5, b i := by decide
        _ ≤ ∏ i : Fin 5, e i := Finset.prod_le_prod fun i _ ↦ hb_le i
    obtain ⟨k_mult, hk_eq⟩ := hrad_dvd
    have hk_eq1 : k_mult = 1 := by
      have hk_pos : 0 < k_mult := by
        by_contra! hk0
        simp [Nat.le_zero.mp hk0] at hk_eq
        omega
      have hk_lt2 : k_mult < 2 := by
        by_contra! hk2
        have : 5460 ≤ n := by
          calc 5460 = 2730 * 2 := by norm_num
            _ ≤ (∏ q ∈ n.primeFactors, q) * k_mult := Nat.mul_le_mul hprod_ge2730 hk2
            _ = n := hk_eq.symm
        omega
      omega
    have hn_sqfree_eq : n = ∏ i : Fin 5, (e i) ^ 1 := by
      rw [hk_eq, hk_eq1, mul_one, ← hpf_eq, ← hmap, Finset.prod_map]
      simp
    have hIn_le : (n.abundancyIndex : ℝ) ≤ 192 / 65 := by
      rw [hn_sqfree_eq, abundancyIndex_prod_prime_pow_eq he_pr e.injective]
      have hprod_le :
          (∏ i : Fin 5, (((e i : ℝ) ^ (1 + 1) - 1) / ((e i : ℝ) ^ 1 * ((e i : ℝ) - 1)))) ≤
            ∏ i : Fin 5, (((b i : ℝ) + 1) / (b i : ℝ)) := by
        refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) fun i _ ↦ ?_
        · have h2 : (2 : ℝ) ≤ (e i : ℝ) := Nat.ofNat_le_cast.mpr (he_pr i).two_le
          have hnum : 0 ≤ (e i : ℝ) ^ 2 - 1 := by nlinarith
          have hden : 0 ≤ (e i : ℝ) ^ 1 * ((e i : ℝ) - 1) :=
            mul_nonneg (by linarith) (by linarith)
          simpa using div_nonneg hnum hden
        · have hb2 : 2 ≤ b i := by fin_cases i <;> decide
          have hb_r : (2 : ℝ) ≤ (b i : ℝ) := Nat.ofNat_le_cast.mpr hb2
          have he_r : (b i : ℝ) ≤ (e i : ℝ) := Nat.cast_le.mpr (hb_le i)
          have hsimp : ((e i : ℝ) ^ (1 + 1) - 1) / ((e i : ℝ) ^ 1 * ((e i : ℝ) - 1)) =
              ((e i : ℝ) + 1) / (e i : ℝ) := by
            field_simp [(by linarith : (e i : ℝ) ≠ 0), (by linarith : (e i : ℝ) - 1 ≠ 0)]
            ring
          rw [hsimp, div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith
      exact hprod_le.trans_eq (by norm_num [b, Fin.prod_univ_succ, Fin.prod_univ_three])
    have hIp_le : (p.abundancyIndex : ℝ) ≤ 14 / 13 := by
      have hp1 := hp.abundancyIndex_pow_eq_sub_div 1
      rw [pow_one] at hp1
      rw [hp1]
      push_cast
      have hp13_r : (13 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp13
      have hsimp : ((p : ℝ) ^ (1 + 1) - 1) / ((p : ℝ) ^ 1 * ((p : ℝ) - 1)) =
          ((p : ℝ) + 1) / (p : ℝ) := by
        field_simp [(by linarith : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) - 1 ≠ 0)]
        ring
      rw [hsimp, div_le_iff₀ (by linarith)]
      linarith
    have hIN_le : (N.abundancyIndex : ℝ) ≤ 2688 / 845 := by
      calc (N.abundancyIndex : ℝ)
          ≤ (n.abundancyIndex : ℝ) * (p.abundancyIndex : ℝ) := abundancyIndex_mul_le n p
        _ ≤ (192 / 65) * (14 / 13) :=
          mul_le_mul hIn_le hIp_le (by exact_mod_cast p.abundancyIndex_nonneg) (by norm_num)
        _ = 2688 / 845 := by norm_num
    calc (N.abundancyIndex : ℝ) ≤ 2688 / 845 := hIN_le
      _ < 3816 / 1000 := by norm_num
      _ < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log 5040) :=
          three_point_eight_one_six_lt_exp_gamma_mul_log_log_5040
      _ < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (N : ℝ)) :=
          exp_gamma_mul_log_log_5040_lt_of_gt (by omega)

/-- Unconditional equivalence between Robin's inequality for all $n > 5040$ and the inductive
prime-exponent preservation property `PrimeFactorStepPreservesRobin`. -/
theorem forall_gt_5040_robinsInequality_iff_primeFactorStepPreservesRobin :
    (∀ n : ℕ, 5040 < n → RobinsInequality n) ↔ PrimeFactorStepPreservesRobin := by
  rw [primeFactorStepPreservesRobin_iff_primeFactors]
  constructor
  · intro hall n hn _ p hp
    have hp_ge2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    exact hall (n * p) (by nlinarith)
  · intro hstep N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro hN5040
      by_cases hle55440 : N ≤ 55440
      · rw [robinsInequality_iff_robinQuotient_lt (by omega)]
        exact Nat.robinQuotient_lt_exp_gamma_of_Ioo_5040_55440 hN5040 hle55440
      · have hgt55440 : 55440 < N := by omega
        by_cases hsq : Squarefree N
        · exact robinsInequality_of_squarefree_of_gt_thirty hsq (by omega)
        · rw [Nat.squarefree_iff_prime_squarefree] at hsq
          push Not at hsq
          obtain ⟨p, hp, hdvd_sq⟩ := hsq
          have hp_dvd_N : p ∣ N := dvd_trans ⟨p, rfl⟩ hdvd_sq
          set n := N / p
          have hN_eq : n * p = N := Nat.div_mul_cancel hp_dvd_N
          have hp_dvd_n : p ∣ n := by
            obtain ⟨c, hc⟩ := hdvd_sq
            refine ⟨c, ?_⟩
            have h1 : n * p = p * (p * c) := by rw [hN_eq, hc]; ring
            have hp_pos : 0 < p := hp.pos
            nlinarith
          have hn_pos : 0 < n := by
            by_contra! hn0
            simp [Nat.le_zero.mp hn0] at hN_eq
            omega
          have hp_mem_n : p ∈ n.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hp, hp_dvd_n, hn_pos.ne'⟩
          by_cases hn5040 : 5040 < n
          · have hn_lt_N : n < N := by
              rw [← hN_eq]
              exact lt_mul_of_one_lt_right hn_pos hp.one_lt
            have hrob_n : RobinsInequality n := ih n hn_lt_N hn5040
            rw [← hN_eq]
            exact hstep n hn5040 hrob_n p hp_mem_n
          · rw [← hN_eq]
            exact robinsInequality_of_small_quotient_card hp hp_mem_n (by omega)
              (hN_eq.symm ▸ hgt55440) rfl

/-- Unconditional equivalence between Robin's inequality for all $n > 5040$ and the direct
prime-exponent step property `PrimeFactorStepValidAbove5040`. -/
theorem forall_gt_5040_robinsInequality_iff_primeFactorStepValidAbove5040 :
    (∀ n : ℕ, 5040 < n → RobinsInequality n) ↔ PrimeFactorStepValidAbove5040 := by
  constructor
  · intro hall
    rw [primeFactorStepValidAbove5040_iff_primeFactors]
    intro n hn p hp
    have hp_ge2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    exact hall (n * p) (by nlinarith)
  · intro hvalid
    rw [forall_gt_5040_robinsInequality_iff_primeFactorStepPreservesRobin,
      primeFactorStepPreservesRobin_iff_primeFactors]
    rw [primeFactorStepValidAbove5040_iff_primeFactors] at hvalid
    exact fun n hn _ p hp ↦ hvalid n hn p hp

/-! ### Conditional equivalences with `RiemannHypothesis` via Robin's criterion -/

/-- Conditional on Robin's 1984 criterion (`RiemannHypothesis` iff every natural number $n > 5040$
satisfies `RobinsInequality n`, cited in Section 1 of McCann, lines 37–41), `RiemannHypothesis`
holds if and only if incrementing any prime exponent in a prime-power product above $5040$
preserves Robin's inequality (`PrimeFactorStepPreservesRobin`). -/
theorem riemannHypothesis_iff_primeFactorStepPreservesRobin
    (hRobin : RiemannHypothesis ↔ ∀ n : ℕ, 5040 < n → RobinsInequality n) :
    RiemannHypothesis ↔ PrimeFactorStepPreservesRobin :=
  hRobin.trans forall_gt_5040_robinsInequality_iff_primeFactorStepPreservesRobin

/-- Conditional on Robin's 1984 criterion (`RiemannHypothesis` iff every natural number $n > 5040$
satisfies `RobinsInequality n`, cited in Section 1 of McCann, lines 37–41), `RiemannHypothesis`
holds if and only if incrementing any prime exponent in a prime-power product above $5040$ yields
a number satisfying Robin's inequality (`PrimeFactorStepValidAbove5040`). -/
theorem riemannHypothesis_iff_primeFactorStepValidAbove5040
    (hRobin : RiemannHypothesis ↔ ∀ n : ℕ, 5040 < n → RobinsInequality n) :
    RiemannHypothesis ↔ PrimeFactorStepValidAbove5040 :=
  hRobin.trans forall_gt_5040_robinsInequality_iff_primeFactorStepValidAbove5040

end Papers.arxiv_2002_08022
