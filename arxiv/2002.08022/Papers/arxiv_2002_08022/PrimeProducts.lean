module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William McCann, "Properties of Prime
   Products and Robin's Inequality", arXiv:2002.08022 (v1), https://arxiv.org/abs/2002.08022.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ColossallyAbundant.RobinClasses
public import Mathlib.Analysis.Calculus.Deriv.Basic

import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.RamanujanSoldner
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Prime Products, Normalized Robin Formulations, and Prime-Shift Monotonicity

This module formalizes Section 1 and Section 2 (through Theorem 2.2) of William McCann,
*Properties of Prime Products and Robin's Inequality* (`arXiv:2002.08022v1`), proved under standard
Lean axioms.

We define the pointwise predicate `RobinsInequality` ($\sigma_1(n) < e^\gamma n \log\log n$),
establish bridges to `Nat.abundancyIndex`, `Nat.robinQuotient`, and `Nat.robinDiff`, prove
closed-form divisor-sum and abundancy-index product formulas for prime-power factorizations
$n = \prod_{j=1}^m p_j^{k_j}$, certify the numerical enclosure
$3.816 < e^\gamma \log\log 5040 < 3.817$, prove Robin's inequality for all prime powers
$p^k > 5040$, analyze the derivative and strict antitonicity of the normalized prime-power
factor $(x^{k+1} - 1) / (x^k (x - 1))$ on $(1, \infty)$, prove general submultiplicativity of
the abundancy index, and establish preservation of Robin's inequality under primewise increases
$p_j \le P_j$.

## Main declarations

- Robin's inequality & basic API: `Papers.arxiv_2002_08022.RobinsInequality`,
  `Papers.arxiv_2002_08022.robinsInequality_def`,
  `Papers.arxiv_2002_08022.robinsInequality_iff`,
  `Papers.arxiv_2002_08022.not_robinsInequality_zero`,
  `Papers.arxiv_2002_08022.not_robinsInequality_one`,
  `Papers.arxiv_2002_08022.not_robinsInequality_two`,
  `Papers.arxiv_2002_08022.RobinsInequality.three_le`,
  `Papers.arxiv_2002_08022.RobinsInequality.pos`,
  `Papers.arxiv_2002_08022.robinsInequality_iff_abundancyIndex_lt`,
  `Papers.arxiv_2002_08022.robinsInequality_iff_robinQuotient_lt`,
  `Papers.arxiv_2002_08022.robinsInequality_iff_robinDiff_pos`,
  `Papers.arxiv_2002_08022.not_robinsInequality_5040`,
  `Papers.arxiv_2002_08022.robinsInequality_seven`.
- Prime-power product identities & normalized equivalences:
  `Papers.arxiv_2002_08022.sigma_one_prod_prime_pow_eq`,
  `Papers.arxiv_2002_08022.cast_sigma_one_prod_prime_pow_eq`,
  `Papers.arxiv_2002_08022.abundancyIndex_prod_prime_pow_eq`,
  `Papers.arxiv_2002_08022.log_prod_prime_pow`,
  `Papers.arxiv_2002_08022.robinsInequality_prod_prime_pow_iff_unnormalized`,
  `Papers.arxiv_2002_08022.robinsInequality_prod_prime_pow_iff`,
  `Papers.arxiv_2002_08022.robinsInequality_prod_prime_pow_iff_sum_log`.
- Numerical enclosure & prime powers $> 5040$:
  `Papers.arxiv_2002_08022.three_point_eight_one_six_lt_exp_gamma_mul_log_log_5040`,
  `Papers.arxiv_2002_08022.exp_gamma_mul_log_log_5040_lt_three_point_eight_one_seven`,
  `Papers.arxiv_2002_08022.exp_gamma_mul_log_log_5040_lt_of_gt`,
  `Papers.arxiv_2002_08022.robinsInequality_prime_pow`,
  `Papers.arxiv_2002_08022.robinsInequality_of_eq_prime_pow`.
- Prime-power factor calculus, abundancy submultiplicativity & prime shifts:
  `Papers.arxiv_2002_08022.primePowFactor`,
  `Papers.arxiv_2002_08022.primePowFactor_def`,
  `Papers.arxiv_2002_08022.primePowFactor_zero`,
  `Papers.arxiv_2002_08022.primePowFactor_eq_geom_sum`,
  `Papers.arxiv_2002_08022.hasDerivAt_primePowFactor`,
  `Papers.arxiv_2002_08022.deriv_num_primePowFactor_neg`,
  `Papers.arxiv_2002_08022.deriv_primePowFactor_neg`,
  `Papers.arxiv_2002_08022.strictAntiOn_primePowFactor`,
  `Papers.arxiv_2002_08022.antitoneOn_primePowFactor`,
  `Papers.arxiv_2002_08022.abundancyIndex_mul_le`,
  `Papers.arxiv_2002_08022.abundancyIndex_finset_prod_le`,
  `Papers.arxiv_2002_08022.robinsInequality_prod_prime_pow_of_le_general`,
  `Papers.arxiv_2002_08022.robinsInequality_prod_prime_pow_of_le`.

## Source correspondence

- `Properties_of_Prime_Products_and_Robins_Inequality.tex`, Section 1 (lines 38–60):
  - Robin's inequality definition and basic properties: `RobinsInequality`,
    `robinsInequality_def`, `robinsInequality_iff`, `not_robinsInequality_zero`,
    `not_robinsInequality_one`, `not_robinsInequality_two`, `RobinsInequality.three_le`,
    `RobinsInequality.pos`, `robinsInequality_iff_abundancyIndex_lt`,
    `robinsInequality_iff_robinQuotient_lt`, `robinsInequality_iff_robinDiff_pos`,
    `not_robinsInequality_5040`, `robinsInequality_seven`.
  - Prime-power product formulas and equivalent normalized inequalities:
    `sigma_one_prod_prime_pow_eq`, `cast_sigma_one_prod_prime_pow_eq`,
    `abundancyIndex_prod_prime_pow_eq`, `log_prod_prime_pow`,
    `robinsInequality_prod_prime_pow_iff_unnormalized`, `robinsInequality_prod_prime_pow_iff`,
    `robinsInequality_prod_prime_pow_iff_sum_log`.
- `Properties_of_Prime_Products_and_Robins_Inequality.tex`, Section 2 (lines 65–141):
  - Numerical enclosure $e^\gamma \log\log 5040 \approx 3.817$:
    `three_point_eight_one_six_lt_exp_gamma_mul_log_log_5040`,
    `exp_gamma_mul_log_log_5040_lt_three_point_eight_one_seven`,
    `exp_gamma_mul_log_log_5040_lt_of_gt`.
  - Theorem 2.1 (lines 67–93): `robinsInequality_prime_pow`,
    `robinsInequality_of_eq_prime_pow`.
  - Theorem 2.2 and derivative analysis (lines 97–141): `primePowFactor`, `primePowFactor_def`,
    `primePowFactor_zero`, `primePowFactor_eq_geom_sum`, `hasDerivAt_primePowFactor`,
    `deriv_num_primePowFactor_neg`, `deriv_primePowFactor_neg`,
    `strictAntiOn_primePowFactor`, `antitoneOn_primePowFactor`, `abundancyIndex_mul_le`,
    `abundancyIndex_finset_prod_le`, `robinsInequality_prod_prime_pow_of_le_general`,
    `robinsInequality_prod_prime_pow_of_le`.

## Formalization notes

None.
-/

public section

open scoped ArithmeticFunction.sigma

namespace Papers.arxiv_2002_08022

/-! ### Robin's inequality and basic API -/

/-- Robin's inequality at a natural number $n$:
$\sigma_1(n) < e^\gamma n \log(\log n)$, where $\gamma$ is the Euler–Mascheroni constant and
$\sigma_1(n)$ is the sum of positive divisors of $n$. -/
@[expose] def RobinsInequality (n : ℕ) : Prop :=
  (σ 1 n : ℝ) < Real.exp Real.eulerMascheroniConstant * (n : ℝ) * Real.log (Real.log (n : ℝ))

/-- Definitional unfolding equality for `RobinsInequality`. -/
theorem robinsInequality_def (n : ℕ) :
    RobinsInequality n =
      ((σ 1 n : ℝ) <
        Real.exp Real.eulerMascheroniConstant * (n : ℝ) * Real.log (Real.log (n : ℝ))) :=
  rfl

/-- Logical unfolding equivalence for `RobinsInequality`. -/
@[grind =]
theorem robinsInequality_iff {n : ℕ} :
    RobinsInequality n ↔
      (σ 1 n : ℝ) <
        Real.exp Real.eulerMascheroniConstant * (n : ℝ) * Real.log (Real.log (n : ℝ)) :=
  Iff.rfl

/-- Robin's inequality does not hold at $n = 0$. -/
@[simp]
theorem not_robinsInequality_zero : ¬ RobinsInequality 0 := by
  simp [RobinsInequality]

/-- Robin's inequality does not hold at $n = 1$. -/
@[simp]
theorem not_robinsInequality_one : ¬ RobinsInequality 1 := by
  simp [RobinsInequality]

/-- Robin's inequality does not hold at $n = 2$, since $\log(\log 2) < 0$ whereas
$\sigma_1(2) = 3$. -/
@[simp]
theorem not_robinsInequality_two : ¬ RobinsInequality 2 := by
  rw [robinsInequality_iff, not_lt]
  have h2 : σ 1 2 = 3 := by decide
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log (2 : ℝ) < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hll_neg : Real.log (Real.log (2 : ℝ)) < 0 := Real.log_neg hlog2_pos hlog2_lt
  have hexp_pos : 0 < Real.exp Real.eulerMascheroniConstant * ((2 : ℕ) : ℝ) := by positivity
  have hrhs_neg :
      Real.exp Real.eulerMascheroniConstant * ((2 : ℕ) : ℝ) *
        Real.log (Real.log ((2 : ℕ) : ℝ)) < 0 :=
    mul_neg_of_pos_of_neg hexp_pos (by simpa using hll_neg)
  rw [h2]
  linarith

/-- Every natural number satisfying Robin's inequality is at least $3$. -/
theorem RobinsInequality.three_le {n : ℕ} (h : RobinsInequality n) : 3 ≤ n := by
  by_contra! hlt
  interval_cases n <;> simp_all

/-- Every natural number satisfying Robin's inequality is strictly positive. -/
theorem RobinsInequality.pos {n : ℕ} (h : RobinsInequality n) : 0 < n := by
  have := h.three_le
  omega

/-- For $n > 0$, Robin's inequality is equivalent to the normalized abundancy bound
$I(n) < e^\gamma \log(\log n)$. -/
theorem robinsInequality_iff_abundancyIndex_lt {n : ℕ} (hn : 0 < n) :
    RobinsInequality n ↔
      (n.abundancyIndex : ℝ) <
        Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (n : ℝ)) := by
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [robinsInequality_iff, Nat.abundancyIndex_eq_sigma_one_div, Rat.cast_div, Rat.cast_natCast,
    Rat.cast_natCast, div_lt_iff₀ hn_r]
  constructor <;> intro h <;> linarith

/-- For $n \ge 3$, Robin's inequality is equivalent to $G(n) < e^\gamma$, where $G(n)$ is
`Nat.robinQuotient n`. -/
theorem robinsInequality_iff_robinQuotient_lt {n : ℕ} (hn : 3 ≤ n) :
    RobinsInequality n ↔ n.robinQuotient < Real.exp Real.eulerMascheroniConstant := by
  rw [robinsInequality_iff_abundancyIndex_lt (by omega), ← Nat.robinDiff_pos_iff_abundancyIndex_lt,
    Nat.robinDiff_pos_iff hn]

/-- For $n \ge 3$, Robin's inequality is equivalent to positivity of `Nat.robinDiff n`. -/
theorem robinsInequality_iff_robinDiff_pos {n : ℕ} (hn : 3 ≤ n) :
    RobinsInequality n ↔ 0 < n.robinDiff := by
  rw [robinsInequality_iff_abundancyIndex_lt (by omega), ← Nat.robinDiff_pos_iff_abundancyIndex_lt]

/-- Robin's inequality fails at the classical threshold $n = 5040$. -/
theorem not_robinsInequality_5040 : ¬ RobinsInequality 5040 := by
  rw [robinsInequality_iff_robinQuotient_lt (by decide), not_lt]
  exact Nat.exp_eulerMascheroniConstant_lt_robinQuotient_5040.le

private lemma one_sub_inv_le_log {x : ℝ} (hx : 0 < x) : 1 - 1 / x ≤ Real.log x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  rw [one_div]
  linarith

private lemma log_seven_enclosure :
    (19459101 / 10000000 : ℝ) < Real.log 7 ∧ Real.log 7 < (19459102 / 10000000 : ℝ) := by
  have hident : 4 * Real.log 7 - (5 * Real.log 2 + Real.log 3 + 2 * Real.log 5) =
      Real.log (2401 / 2400) := by
    have h1 : (2401 : ℝ) = 7 ^ 4 := by norm_num
    have h2 : (2400 : ℝ) = 2 ^ 5 * 3 * 5 ^ 2 := by norm_num
    rw [Real.log_div (by norm_num) (by norm_num), h1, h2,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hlb := one_sub_inv_le_log (x := 2401 / 2400) (by norm_num)
  have hub := Real.log_le_sub_one_of_pos (x := 2401 / 2400) (by norm_num)
  rw [← hident] at hlb hub
  constructor
  · linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]
  · linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]

private lemma exp_gamma_enclosure :
    (1781070 / 1000000 : ℝ) < Real.exp Real.eulerMascheroniConstant ∧
      Real.exp Real.eulerMascheroniConstant < (1781074 / 1000000 : ℝ) := by
  set r : ℝ := 3645 / 2048
  have hr_pos : 0 < r := by dsimp [r]; norm_num
  have hlog_r : Real.log r = 6 * Real.log 3 + Real.log 5 - 11 * Real.log 2 := by
    dsimp [r]
    rw [Real.log_div (by norm_num) (by norm_num), show (3645 : ℝ) = 3 ^ 6 * 5 by norm_num,
      show (2048 : ℝ) = 2 ^ 11 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  set δ : ℝ := Real.eulerMascheroniConstant - Real.log r
  have hexp_eq : Real.exp Real.eulerMascheroniConstant = r * Real.exp δ := by
    have hadd : Real.eulerMascheroniConstant = Real.log r + δ := by dsimp [δ]; ring
    rw [hadd, Real.exp_add, Real.exp_log hr_pos]
  have hδ_lo : (7223 / 10000000 : ℝ) < δ := by
    dsimp [δ]
    linarith [Real.eulerMascheroniConstant_gt_d6, hlog_r, Real.log_three_lt_d9,
      Real.log_five_lt_d9, Real.log_two_gt_d9]
  have hδ_hi : δ < (7234 / 10000000 : ℝ) := by
    dsimp [δ]
    linarith [Real.eulerMascheroniConstant_lt_d6, hlog_r, Real.log_three_gt_d9,
      Real.log_five_gt_d9, Real.log_two_lt_d9]
  constructor
  · have h1 : 1 + δ ≤ Real.exp δ := by linarith [Real.add_one_le_exp δ]
    have h2 : (1781070 / 1000000 : ℝ) < r * (1 + δ) := by dsimp [r]; linarith
    rw [hexp_eq]
    exact h2.trans_le (mul_le_mul_of_nonneg_left h1 hr_pos.le)
  · have h1mδ : 0 < 1 - δ := by linarith
    have hneg : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
    have hexp_ub : Real.exp δ ≤ 1 / (1 - δ) := by
      rw [Real.exp_neg] at hneg
      rw [le_div_iff₀ h1mδ]
      calc Real.exp δ * (1 - δ) ≤ Real.exp δ * (Real.exp δ)⁻¹ :=
            mul_le_mul_of_nonneg_left hneg (Real.exp_pos δ).le
        _ = 1 := mul_inv_cancel₀ (Real.exp_pos δ).ne'
    have h2 : r * (1 / (1 - (7234 / 10000000 : ℝ))) < (1781074 / 1000000 : ℝ) := by
      dsimp [r]; norm_num
    have hmono : 1 / (1 - δ) < 1 / (1 - (7234 / 10000000 : ℝ)) :=
      one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    rw [hexp_eq]
    calc r * Real.exp δ ≤ r * (1 / (1 - δ)) := mul_le_mul_of_nonneg_left hexp_ub hr_pos.le
      _ < r * (1 / (1 - (7234 / 10000000 : ℝ))) := mul_lt_mul_of_pos_left hmono hr_pos
      _ < 1781074 / 1000000 := h2

/-- Concrete witness: the prime $n = 7$ satisfies Robin's inequality. -/
theorem robinsInequality_seven : RobinsInequality 7 := by
  rw [robinsInequality_iff_abundancyIndex_lt (by decide)]
  have hI : ((7 : ℕ).abundancyIndex : ℝ) = 8 / 7 := by
    have h7 := (by decide : Nat.Prime 7).abundancyIndex_pow_eq_sub_div 1
    rw [pow_one] at h7
    rw [h7]
    norm_num
  have hcast : ((7 : ℕ) : ℝ) = (7 : ℝ) := by norm_num
  have hlog7_gt : (194 / 100 : ℝ) < Real.log 7 := by linarith [log_seven_enclosure.1]
  have hlog_pos : 0 < (194 / 100 : ℝ) := by norm_num
  have hll_gt : (66 / 100 : ℝ) < Real.log (Real.log 7) := by
    have hmono : Real.log (194 / 100) < Real.log (Real.log 7) :=
      Real.log_lt_log hlog_pos hlog7_gt
    have hsplit : Real.log (194 / 100) = Real.log 2 + Real.log (97 / 100) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    have hlb97 := one_sub_inv_le_log (x := 97 / 100) (by norm_num)
    linarith [Real.log_two_gt_d9]
  rw [hI, hcast]
  have hexp_gt := exp_gamma_enclosure.1
  calc (8 / 7 : ℝ) < (1781070 / 1000000) * (66 / 100) := by norm_num
    _ < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log 7) :=
      mul_lt_mul'' hexp_gt hll_gt (by norm_num) (by norm_num)

/-! ### Prime-power product identities and normalized Robin equivalences -/

private lemma sigma_one_finset_prod_prime_pow {m : ℕ} {p k : Fin m → ℕ}
    (hp : ∀ j, (p j).Prime) (hinj : Function.Injective p) (s : Finset (Fin m)) :
    σ 1 (∏ j ∈ s, p j ^ k j) = ∏ j ∈ s, σ 1 (p j ^ k j) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have hcop : (p a ^ k a).Coprime (∏ j ∈ t, p j ^ k j) :=
      Nat.Coprime.prod_right fun j hj ↦
        ((Nat.coprime_primes (hp a) (hp j)).mpr
          (hinj.ne fun heq ↦ hat (heq ▸ hj))).pow (k a) (k j)
    rw [hcop.sigma_one_mul, ih]

/-- Closed-form divisor-sum product identity for a product of powers of distinct primes:
$\sigma_1\bigl(\prod_j p_j^{k_j}\bigr) = \prod_j \frac{p_j^{k_j + 1} - 1}{p_j - 1}$ in
$\mathbb{N}$. -/
theorem sigma_one_prod_prime_pow_eq {m : ℕ} {p k : Fin m → ℕ} (hp : ∀ j, (p j).Prime)
    (hinj : Function.Injective p) :
    σ 1 (∏ j, p j ^ k j) = ∏ j, ((p j ^ (k j + 1) - 1) / (p j - 1)) := by
  rw [sigma_one_finset_prod_prime_pow hp hinj Finset.univ]
  exact Finset.prod_congr rfl fun j _ ↦ Nat.sigma_one_prime_pow_eq_div (hp j) (k j)

/-- Real-valued closed-form divisor-sum product identity for a product of powers of distinct
primes:
$(\sigma_1(\prod_j p_j^{k_j}) : \mathbb{R}) = \prod_j \frac{p_j^{k_j + 1} - 1}{p_j - 1}$. -/
theorem cast_sigma_one_prod_prime_pow_eq {m : ℕ} {p k : Fin m → ℕ} (hp : ∀ j, (p j).Prime)
    (hinj : Function.Injective p) :
    (σ 1 (∏ j, p j ^ k j) : ℝ) =
      ∏ j, (((p j : ℝ) ^ (k j + 1) - 1) / ((p j : ℝ) - 1)) := by
  rw [sigma_one_finset_prod_prime_pow hp hinj Finset.univ, Nat.cast_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hp_ge : (2 : ℝ) ≤ (p j : ℝ) := Nat.ofNat_le_cast.mpr (hp j).two_le
  have hsub_ne : (p j : ℝ) - 1 ≠ 0 := by linarith
  have hid : ((p j : ℝ) - 1) * (σ 1 (p j ^ k j) : ℝ) = (p j : ℝ) ^ (k j + 1) - 1 := by
    have hnat := Nat.mul_pred_sigma_one_prime_pow (hp j) (k j)
    have hcast : (((p j - 1) * σ 1 (p j ^ k j) : ℕ) : ℝ) =
        ((p j ^ (k j + 1) - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    rwa [Nat.cast_mul, Nat.cast_sub (hp j).one_le, Nat.cast_one,
      Nat.cast_sub (one_le_pow₀ (hp j).one_le), Nat.cast_pow, Nat.cast_one] at hcast
  rw [eq_div_iff hsub_ne]
  linarith

/-- Real-valued abundancy-index product formula for a product of powers of distinct primes:
$I\bigl(\prod_j p_j^{k_j}\bigr) = \prod_j \frac{p_j^{k_j + 1} - 1}{p_j^{k_j}(p_j - 1)}$. -/
theorem abundancyIndex_prod_prime_pow_eq {m : ℕ} {p k : Fin m → ℕ} (hp : ∀ j, (p j).Prime)
    (hinj : Function.Injective p) :
    ((∏ j, p j ^ k j).abundancyIndex : ℝ) =
      ∏ j, (((p j : ℝ) ^ (k j + 1) - 1) / ((p j : ℝ) ^ k j * ((p j : ℝ) - 1))) := by
  rw [Nat.abundancyIndex_eq_sigma_one_div, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
    cast_sigma_one_prod_prime_pow_eq hp hinj, Nat.cast_prod]
  simp_rw [Nat.cast_pow]
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [div_div, mul_comm ((p j : ℝ) - 1)]

/-- Logarithm of a finite prime-power product:
$\log\bigl(\prod_j p_j^{k_j}\bigr) = \sum_j k_j \log p_j$. -/
theorem log_prod_prime_pow {m : ℕ} {p k : Fin m → ℕ} (hp : ∀ j, (p j).Prime) :
    Real.log ((∏ j, p j ^ k j : ℕ) : ℝ) = ∑ j, (k j : ℝ) * Real.log (p j : ℝ) := by
  rw [Nat.cast_prod,
    Real.log_prod fun j _ ↦ Nat.cast_ne_zero.mpr (pow_ne_zero (k j) (hp j).ne_zero)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.cast_pow, Real.log_pow]

/-- Unnormalized prime-power product characterization of Robin's inequality:
$\prod_j \frac{p_j^{k_j + 1} - 1}{p_j - 1} <
e^\gamma \bigl(\prod_j p_j^{k_j}\bigr) \log\bigl(\log\prod_j p_j^{k_j}\bigr)$. -/
theorem robinsInequality_prod_prime_pow_iff_unnormalized {m : ℕ} {p k : Fin m → ℕ}
    (hp : ∀ j, (p j).Prime) (hinj : Function.Injective p) :
    RobinsInequality (∏ j, p j ^ k j) ↔
      (∏ j, (((p j : ℝ) ^ (k j + 1) - 1) / ((p j : ℝ) - 1))) <
        Real.exp Real.eulerMascheroniConstant * (∏ j, (p j : ℝ) ^ k j) *
          Real.log (Real.log (∏ j, (p j : ℝ) ^ k j)) := by
  rw [robinsInequality_iff, cast_sigma_one_prod_prime_pow_eq hp hinj]
  push_cast
  rfl

/-- Normalized prime-power product characterization of Robin's inequality:
$\prod_j \frac{p_j^{k_j + 1} - 1}{p_j^{k_j}(p_j - 1)} <
e^\gamma \log\bigl(\log\prod_j p_j^{k_j}\bigr)$. -/
theorem robinsInequality_prod_prime_pow_iff {m : ℕ} {p k : Fin m → ℕ} (hp : ∀ j, (p j).Prime)
    (hinj : Function.Injective p) :
    RobinsInequality (∏ j, p j ^ k j) ↔
      (∏ j, (((p j : ℝ) ^ (k j + 1) - 1) / ((p j : ℝ) ^ k j * ((p j : ℝ) - 1)))) <
        Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (∏ j, (p j : ℝ) ^ k j)) := by
  have hpos : 0 < ∏ j, p j ^ k j := Finset.prod_pos fun j _ ↦ pow_pos (hp j).pos (k j)
  rw [robinsInequality_iff_abundancyIndex_lt hpos, abundancyIndex_prod_prime_pow_eq hp hinj]
  push_cast
  rfl

/-- Normalized prime-power product characterization of Robin's inequality in logarithmic sum form:
$\prod_j \frac{p_j^{k_j + 1} - 1}{p_j^{k_j}(p_j - 1)} <
e^\gamma \log\bigl(\sum_j k_j \log p_j\bigr)$. -/
theorem robinsInequality_prod_prime_pow_iff_sum_log {m : ℕ} {p k : Fin m → ℕ}
    (hp : ∀ j, (p j).Prime) (hinj : Function.Injective p) :
    RobinsInequality (∏ j, p j ^ k j) ↔
      (∏ j, (((p j : ℝ) ^ (k j + 1) - 1) / ((p j : ℝ) ^ k j * ((p j : ℝ) - 1)))) <
        Real.exp Real.eulerMascheroniConstant *
          Real.log (∑ j, (k j : ℝ) * Real.log (p j : ℝ)) := by
  rw [robinsInequality_prod_prime_pow_iff hp hinj, ← log_prod_prime_pow hp]
  push_cast
  rfl

/-! ### Certified numerical enclosure of $e^\gamma \log(\log 5040)$ and prime powers $> 5040$ -/

private lemma log_log_5040_enclosure :
    (2143021 / 1000000 : ℝ) < Real.log (Real.log 5040) ∧
      Real.log (Real.log 5040) < (2143023 / 1000000 : ℝ) := by
  have hlog5040 : Real.log (5040 : ℝ) =
      4 * Real.log 2 + 2 * Real.log 3 + Real.log 5 + Real.log 7 := by
    rw [show (5040 : ℝ) = 2 ^ 4 * 3 ^ 2 * 5 * 7 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hx_lo : (8525161 / 1000000 : ℝ) < Real.log 5040 := by
    linarith [hlog5040, Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9,
      log_seven_enclosure.1]
  have hx_hi : Real.log (5040 : ℝ) < (8525162 / 1000000 : ℝ) := by
    linarith [hlog5040, Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9,
      log_seven_enclosure.2]
  have hx_pos : 0 < Real.log (5040 : ℝ) := by linarith
  have href : Real.log (128 / 15 : ℝ) = 7 * Real.log 2 - Real.log 3 - Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (128 : ℝ) = 2 ^ 7 by norm_num,
      show (15 : ℝ) = 3 * 5 by norm_num, Real.log_pow, Real.log_mul (by norm_num) (by norm_num)]
    push_cast
    ring
  have hsplit : Real.log (Real.log 5040) =
      Real.log (128 / 15) + Real.log (Real.log 5040 * (15 / 128)) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1
    ring
  have hlb := one_sub_inv_le_log (x := Real.log 5040 * (15 / 128)) (by positivity)
  have hub := Real.log_le_sub_one_of_pos (x := Real.log 5040 * (15 / 128)) (by positivity)
  have hinv_le : 1 / (Real.log 5040 * (15 / 128)) <
      1 / ((8525161 / 1000000 : ℝ) * (15 / 128)) :=
    one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  constructor
  · linarith [hsplit, href, hlb, hinv_le, Real.log_two_gt_d9, Real.log_three_lt_d9,
      Real.log_five_lt_d9]
  · linarith [hsplit, href, hub, hx_hi, Real.log_two_lt_d9, Real.log_three_gt_d9,
      Real.log_five_gt_d9]

/-- Certified three-decimal lower bound on the threshold product:
$3.816 < e^\gamma \log(\log 5040)$. -/
theorem three_point_eight_one_six_lt_exp_gamma_mul_log_log_5040 :
    (3816 / 1000 : ℝ) < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log 5040) := by
  calc (3816 / 1000 : ℝ)
      < (1781070 / 1000000) * (2143021 / 1000000) := by norm_num
    _ < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log 5040) :=
        mul_lt_mul'' exp_gamma_enclosure.1 log_log_5040_enclosure.1 (by norm_num) (by norm_num)

/-- Certified three-decimal upper bound on the threshold product:
$e^\gamma \log(\log 5040) < 3.817$. -/
theorem exp_gamma_mul_log_log_5040_lt_three_point_eight_one_seven :
    Real.exp Real.eulerMascheroniConstant * Real.log (Real.log 5040) < 3817 / 1000 := by
  have hexp_pos : 0 ≤ Real.exp Real.eulerMascheroniConstant := (Real.exp_pos _).le
  have hll_pos : 0 ≤ Real.log (Real.log 5040) := by linarith [log_log_5040_enclosure.1]
  calc Real.exp Real.eulerMascheroniConstant * Real.log (Real.log 5040)
      < (1781074 / 1000000) * (2143023 / 1000000) :=
        mul_lt_mul'' exp_gamma_enclosure.2 log_log_5040_enclosure.2 hexp_pos hll_pos
    _ < 3817 / 1000 := by norm_num

/-- Strict monotonicity above the threshold: for every natural number $n > 5040$,
$e^\gamma \log(\log 5040) < e^\gamma \log(\log n)$. -/
theorem exp_gamma_mul_log_log_5040_lt_of_gt {n : ℕ} (hn : 5040 < n) :
    Real.exp Real.eulerMascheroniConstant * Real.log (Real.log 5040) <
      Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (n : ℝ)) := by
  have hn_r : (5040 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog_pos : 0 < Real.log (5040 : ℝ) := Real.log_pos (by norm_num)
  have hlog_lt : Real.log (5040 : ℝ) < Real.log (n : ℝ) := Real.log_lt_log (by norm_num) hn_r
  exact mul_lt_mul_of_pos_left (Real.log_lt_log hlog_pos hlog_lt) (Real.exp_pos _)

/-- Every prime power $p^k > 5040$ satisfies Robin's inequality. -/
theorem robinsInequality_prime_pow {p k : ℕ} (hp : p.Prime) (hn : 5040 < p ^ k) :
    RobinsInequality (p ^ k) := by
  rw [robinsInequality_iff_abundancyIndex_lt (by omega)]
  have hp_r : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp.two_le
  have hdiv_le : (p : ℝ) / ((p : ℝ) - 1) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hsub_lt : 1 - 1 / (p : ℝ) ^ (k + 1) < 1 := by
    have : 0 < 1 / (p : ℝ) ^ (k + 1) := by positivity
    linarith
  have hdiv_pos : 0 < (p : ℝ) / ((p : ℝ) - 1) := div_pos (by linarith) (by linarith)
  have hab_lt : ((p ^ k).abundancyIndex : ℝ) < 2 := by
    rw [hp.cast_abundancyIndex_pow_eq_mul_one_sub k]
    calc ((p : ℝ) / ((p : ℝ) - 1)) * (1 - 1 / (p : ℝ) ^ (k + 1))
        < ((p : ℝ) / ((p : ℝ) - 1)) * 1 := mul_lt_mul_of_pos_left hsub_lt hdiv_pos
      _ ≤ 2 := by linarith
  calc ((p ^ k).abundancyIndex : ℝ)
      < 2 := hab_lt
    _ < 3816 / 1000 := by norm_num
    _ < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log 5040) :=
        three_point_eight_one_six_lt_exp_gamma_mul_log_log_5040
    _ < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log ((p ^ k : ℕ) : ℝ)) :=
        exp_gamma_mul_log_log_5040_lt_of_gt hn

/-- If $n > 5040$ has the form $n = p^k$ for a prime $p$, then $n$ satisfies Robin's
inequality. -/
theorem robinsInequality_of_eq_prime_pow {n p k : ℕ} (hn : 5040 < n) (hp : p.Prime)
    (heq : n = p ^ k) : RobinsInequality n := by
  subst heq
  exact robinsInequality_prime_pow hp hn

/-! ### Calculus of the prime-power factor, abundancy submultiplicativity, and prime shifts -/

/-- The normalized real prime-power factor $f_k(x) = \frac{x^{k + 1} - 1}{x^k (x - 1)}$, which
evaluates to the abundancy index $I(p^k)$ when $x = p$ is prime. -/
@[expose] noncomputable def primePowFactor (k : ℕ) (x : ℝ) : ℝ :=
  (x ^ (k + 1) - 1) / (x ^ k * (x - 1))

/-- Definitional unfolding of `primePowFactor`. -/
theorem primePowFactor_def (k : ℕ) (x : ℝ) :
    primePowFactor k x = (x ^ (k + 1) - 1) / (x ^ k * (x - 1)) :=
  rfl

/-- At exponent $k = 0$, `primePowFactor 0 x = 1` for every $x \ne 1$. -/
@[simp]
theorem primePowFactor_zero {x : ℝ} (hx : x ≠ 1) : primePowFactor 0 x = 1 := by
  have hsub : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  simp [primePowFactor, hsub]

/-- Geometric-sum representation `primePowFactor k x = ∑ i ∈ range (k + 1), x⁻¹ ^ i` for
$x \ne 0$ and $x \ne 1$. -/
theorem primePowFactor_eq_geom_sum {k : ℕ} {x : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    primePowFactor k x = ∑ i ∈ Finset.range (k + 1), x⁻¹ ^ i := by
  have hsub : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  have hpow : x ^ k ≠ 0 := pow_ne_zero k hx0
  rw [primePowFactor, div_eq_iff (mul_ne_zero hpow hsub)]
  have hgeom := geom_sum_mul x⁻¹ (k + 1)
  have hmul_den : x ^ k * (x - 1) = (x⁻¹ - 1) * (-x ^ (k + 1)) := by
    field_simp [hx0]
    ring
  have hinv_pow : x⁻¹ ^ (k + 1) * x ^ (k + 1) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hx0, one_pow]
  symm
  calc (∑ i ∈ Finset.range (k + 1), x⁻¹ ^ i) * (x ^ k * (x - 1))
      = ((∑ i ∈ Finset.range (k + 1), x⁻¹ ^ i) * (x⁻¹ - 1)) * (-x ^ (k + 1)) := by
          rw [hmul_den, mul_assoc]
    _ = (x⁻¹ ^ (k + 1) - 1) * (-x ^ (k + 1)) := by rw [hgeom]
    _ = x ^ (k + 1) - x⁻¹ ^ (k + 1) * x ^ (k + 1) := by ring
    _ = x ^ (k + 1) - 1 := by rw [hinv_pow]

/-- Closed-form derivative of `primePowFactor k` on $(1, \infty)$:
$\frac{d}{dx}\frac{x^{k + 1} - 1}{x^k (x - 1)} =
\frac{k (x - 1) - x (x^k - 1)}{x^{k + 1} (x - 1)^2}$. -/
theorem hasDerivAt_primePowFactor {k : ℕ} {x : ℝ} (hx : 1 < x) :
    HasDerivAt (primePowFactor k)
      (((k : ℝ) * (x - 1) - x * (x ^ k - 1)) / (x ^ (k + 1) * (x - 1) ^ 2)) x := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hsub_pos : 0 < x - 1 := sub_pos.mpr hx
  rcases k with _ | m
  · have hev : primePowFactor 0 =ᶠ[nhds x] fun _ : ℝ ↦ (1 : ℝ) := by
      filter_upwards [lt_mem_nhds hx] with y hy
      exact primePowFactor_zero hy.ne'
    have hconst : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 x := hasDerivAt_const x (1 : ℝ)
    exact (hconst.congr_of_eventuallyEq hev).congr_deriv (by simp)
  · have hu : HasDerivAt (fun y : ℝ ↦ y ^ (m + 2) - 1) (((m + 2 : ℕ) : ℝ) * x ^ (m + 1)) x := by
      simpa using (hasDerivAt_pow (m + 2) x).sub_const 1
    have hv1 : HasDerivAt (fun y : ℝ ↦ y ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * x ^ m) x := by
      simpa using hasDerivAt_pow (m + 1) x
    have hv2 : HasDerivAt (fun y : ℝ ↦ y - 1) 1 x := (hasDerivAt_id x).sub_const 1
    have hv : HasDerivAt (fun y : ℝ ↦ y ^ (m + 1) * (y - 1))
        ((((m + 1 : ℕ) : ℝ) * x ^ m) * (x - 1) + x ^ (m + 1) * 1) x := hv1.mul hv2
    have hv_ne : x ^ (m + 1) * (x - 1) ≠ 0 := mul_ne_zero (pow_ne_zero _ hx0.ne') hsub_pos.ne'
    have hdiv : HasDerivAt (primePowFactor (m + 1)) _ x := hu.div hv hv_ne
    refine hdiv.congr_deriv ?_
    have hxm : x ^ m ≠ 0 := pow_ne_zero m hx0.ne'
    have hx_ne : x ≠ 0 := hx0.ne'
    have hsub_ne : x - 1 ≠ 0 := hsub_pos.ne'
    simp only [pow_succ]
    push_cast
    field_simp [hxm, hx_ne, hsub_ne]
    ring

/-- For $k \ge 1$ and $x > 1$, the numerator $k(x - 1) - x(x^k - 1)$ of the derivative of
`primePowFactor k` is strictly negative. -/
theorem deriv_num_primePowFactor_neg {k : ℕ} {x : ℝ} (hk : 1 ≤ k) (hx : 1 < x) :
    (k : ℝ) * (x - 1) - x * (x ^ k - 1) < 0 := by
  have hsub_pos : 0 < x - 1 := sub_pos.mpr hx
  have hgeom : x ^ k - 1 = (∑ i ∈ Finset.range k, x ^ i) * (x - 1) := (geom_sum_mul x k).symm
  have hsum_gt : (k : ℝ) < x * ∑ i ∈ Finset.range k, x ^ i := by
    rw [Finset.mul_sum]
    have hne : (Finset.range k).Nonempty := ⟨0, Finset.mem_range.mpr hk⟩
    have hlt : ∑ _i ∈ Finset.range k, (1 : ℝ) < ∑ i ∈ Finset.range k, x * x ^ i := by
      refine Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ ?_
      have hi : 1 ≤ x ^ i := one_le_pow₀ hx.le
      nlinarith
    simpa using hlt
  have hfac : (k : ℝ) * (x - 1) - x * (x ^ k - 1) =
      ((k : ℝ) - x * ∑ i ∈ Finset.range k, x ^ i) * (x - 1) := by
    rw [hgeom]
    ring
  rw [hfac]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hsum_gt) hsub_pos

/-- For $k \ge 1$ and $x > 1$, the derivative of `primePowFactor k` at $x$ is strictly
negative. -/
theorem deriv_primePowFactor_neg {k : ℕ} {x : ℝ} (hk : 1 ≤ k) (hx : 1 < x) :
    ((k : ℝ) * (x - 1) - x * (x ^ k - 1)) / (x ^ (k + 1) * (x - 1) ^ 2) < 0 := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hsub_pos : 0 < x - 1 := sub_pos.mpr hx
  exact div_neg_of_neg_of_pos (deriv_num_primePowFactor_neg hk hx) (by positivity)

/-- For every exponent $k \ge 1$, `primePowFactor k` is strictly decreasing on $(1, \infty)$. -/
theorem strictAntiOn_primePowFactor {k : ℕ} (hk : 1 ≤ k) :
    StrictAntiOn (primePowFactor k) (Set.Ioi 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi (1 : ℝ)) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · exact (hasDerivAt_primePowFactor hx).continuousAt.continuousWithinAt
  · rw [interior_Ioi] at hx
    rw [(hasDerivAt_primePowFactor hx).deriv]
    exact deriv_primePowFactor_neg hk hx

/-- For every exponent $k \in \mathbb{N}$, `primePowFactor k` is antitone on $(1, \infty)$. -/
theorem antitoneOn_primePowFactor (k : ℕ) : AntitoneOn (primePowFactor k) (Set.Ioi 1) := by
  rcases k with _ | m
  · intro x hx y hy _
    rw [primePowFactor_zero (Set.mem_Ioi.mp hx).ne', primePowFactor_zero (Set.mem_Ioi.mp hy).ne']
  · exact (strictAntiOn_primePowFactor (Nat.succ_le_succ (Nat.zero_le m))).antitoneOn

private lemma sum_image_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α) (g : α → β)
    {w : β → ℝ} (hw : ∀ y, 0 ≤ w y) :
    (∑ y ∈ s.image g, w y) ≤ ∑ x ∈ s, w (g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.image_insert, Finset.sum_insert hat]
    by_cases hmem : g a ∈ t.image g
    · rw [Finset.insert_eq_of_mem hmem]
      linarith [hw (g a)]
    · rw [Finset.sum_insert hmem]
      linarith

/-- General submultiplicativity of `Nat.abundancyIndex` over $\mathbb{R}$:
$I(a b) \le I(a) I(b)$ for all $a, b \in \mathbb{N}$. -/
theorem abundancyIndex_mul_le (a b : ℕ) :
    ((a * b).abundancyIndex : ℝ) ≤ (a.abundancyIndex : ℝ) * (b.abundancyIndex : ℝ) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  rw [Nat.cast_abundancyIndex_eq_sum_one_div_divisors_real hab,
    Nat.cast_abundancyIndex_eq_sum_one_div_divisors_real ha,
    Nat.cast_abundancyIndex_eq_sum_one_div_divisors_real hb, Finset.sum_mul_sum,
    ← Finset.sum_product']
  have hsub : (a * b).divisors ⊆
      (a.divisors ×ˢ b.divisors).image (fun p : ℕ × ℕ ↦ p.1 * p.2) := by
    intro d hd
    have hd_dvd : d ∣ a * b := Nat.dvd_of_mem_divisors hd
    let d₁ := d.gcd a
    let d₂ := d / d₁
    have hd₁_pos : 0 < d₁ := Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero ha)
    have hd₁_dvd_d : d₁ ∣ d := Nat.gcd_dvd_left d a
    have hd₁_dvd_a : d₁ ∣ a := Nat.gcd_dvd_right d a
    have hd_eq : d₁ * d₂ = d := Nat.mul_div_cancel' hd₁_dvd_d
    let a' := a / d₁
    have ha_eq : d₁ * a' = a := Nat.mul_div_cancel' hd₁_dvd_a
    have hcop : d₂.Coprime a' := Nat.coprime_div_gcd_div_gcd hd₁_pos
    have hd₂_dvd_b : d₂ ∣ b := by
      have hmul_dvd : d₁ * d₂ ∣ d₁ * (a' * b) := by
        rw [hd_eq, ← mul_assoc, ha_eq]
        exact hd_dvd
      exact hcop.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hd₁_pos).mp hmul_dvd)
    exact Finset.mem_image.mpr ⟨(d₁, d₂),
      Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd₁_dvd_a, ha⟩,
        Nat.mem_divisors.mpr ⟨hd₂_dvd_b, hb⟩⟩, hd_eq⟩
  calc (∑ d ∈ (a * b).divisors, (1 : ℝ) / (d : ℝ))
      ≤ ∑ d ∈ (a.divisors ×ˢ b.divisors).image (fun p : ℕ × ℕ ↦ p.1 * p.2),
          (1 : ℝ) / (d : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ ≤ ∑ p ∈ a.divisors ×ˢ b.divisors, (1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) :=
        sum_image_le_of_nonneg _ _ fun _ ↦ by positivity
    _ = ∑ p ∈ a.divisors ×ˢ b.divisors, ((1 : ℝ) / (p.1 : ℝ)) * ((1 : ℝ) / (p.2 : ℝ)) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        push_cast
        ring

/-- Finite-product submultiplicativity of `Nat.abundancyIndex` over $\mathbb{R}$:
$I\bigl(\prod_{i \in s} f(i)\bigr) \le \prod_{i \in s} I(f(i))$. -/
theorem abundancyIndex_finset_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ((∏ i ∈ s, f i).abundancyIndex : ℝ) ≤ ∏ i ∈ s, ((f i).abundancyIndex : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    have hnn : 0 ≤ ((f a).abundancyIndex : ℝ) := by exact_mod_cast (f a).abundancyIndex_nonneg
    exact (abundancyIndex_mul_le (f a) (∏ i ∈ t, f i)).trans (mul_le_mul_of_nonneg_left ih hnn)

private lemma prime_abundancyIndex_pow_eq_primePowFactor {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ((p ^ k).abundancyIndex : ℝ) = primePowFactor k (p : ℝ) := by
  rw [hp.abundancyIndex_pow_eq_sub_div k, primePowFactor]
  push_cast
  rfl

private lemma log_log_mono_of_three_le {n₁ n₂ : ℕ} (hn₁ : 3 ≤ n₁) (hle : n₁ ≤ n₂) :
    Real.log (Real.log (n₁ : ℝ)) ≤ Real.log (Real.log (n₂ : ℝ)) := by
  have hn₁_r : (3 : ℝ) ≤ (n₁ : ℝ) := Nat.ofNat_le_cast.mpr hn₁
  have hle_r : (n₁ : ℝ) ≤ (n₂ : ℝ) := Nat.cast_le.mpr hle
  have hlog_pos : 0 < Real.log (n₁ : ℝ) := Real.log_pos (by linarith)
  exact Real.log_le_log hlog_pos (Real.log_le_log (by linarith) hle_r)

/-- General prime-shift monotonicity for Robin's inequality (without requiring the shifted primes
$P_j$ to be distinct): if $p_1, \dots, p_m$ are distinct primes, $P_1, \dots, P_m$ are primes
with $p_j \le P_j$ for every $j$, and $\prod_j p_j^{k_j}$ satisfies Robin's inequality, then
$\prod_j P_j^{k_j}$ also satisfies Robin's inequality. -/
theorem robinsInequality_prod_prime_pow_of_le_general {m : ℕ} {p P k : Fin m → ℕ}
    (hp_prime : ∀ j, (p j).Prime) (hp_inj : Function.Injective p) (hP_prime : ∀ j, (P j).Prime)
    (hle : ∀ j, p j ≤ P j) (hrob : RobinsInequality (∏ j, p j ^ k j)) :
    RobinsInequality (∏ j, P j ^ k j) := by
  set n₁ := ∏ j, p j ^ k j
  set n₂ := ∏ j, P j ^ k j
  have hn₁_ge3 : 3 ≤ n₁ := hrob.three_le
  have hn_le : n₁ ≤ n₂ := Finset.prod_le_prod fun j _ ↦ Nat.pow_le_pow_left (hle j) (k j)
  have hn₂_pos : 0 < n₂ := by omega
  rw [robinsInequality_iff_abundancyIndex_lt hn₂_pos]
  have hrob' := (robinsInequality_iff_abundancyIndex_lt hrob.pos).mp hrob
  have hlhs_le : (n₂.abundancyIndex : ℝ) ≤ (n₁.abundancyIndex : ℝ) := by
    calc (n₂.abundancyIndex : ℝ)
        ≤ ∏ j, ((P j ^ k j).abundancyIndex : ℝ) :=
          abundancyIndex_finset_prod_le Finset.univ (fun j ↦ P j ^ k j)
      _ = ∏ j, primePowFactor (k j) (P j : ℝ) :=
          Finset.prod_congr rfl fun j _ ↦ prime_abundancyIndex_pow_eq_primePowFactor (hP_prime j) _
      _ ≤ ∏ j, primePowFactor (k j) (p j : ℝ) := by
          refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
          · rw [← prime_abundancyIndex_pow_eq_primePowFactor (hP_prime j)]
            exact_mod_cast (P j ^ k j).abundancyIndex_nonneg
          · exact antitoneOn_primePowFactor (k j)
              (Set.mem_Ioi.mpr (Nat.one_lt_cast.mpr (hp_prime j).one_lt))
              (Set.mem_Ioi.mpr (Nat.one_lt_cast.mpr (hP_prime j).one_lt))
              (Nat.cast_le.mpr (hle j))
      _ = (n₁.abundancyIndex : ℝ) := (abundancyIndex_prod_prime_pow_eq hp_prime hp_inj).symm
  have hrhs_le :
      Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (n₁ : ℝ)) ≤
        Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (n₂ : ℝ)) :=
    mul_le_mul_of_nonneg_left (log_log_mono_of_three_le hn₁_ge3 hn_le) (Real.exp_pos _).le
  exact hlhs_le.trans_lt (hrob'.trans_le hrhs_le)

/-- Prime-shift monotonicity for Robin's inequality on products of distinct primes: if
$p_1, \dots, p_m$ are distinct primes, $P_1, \dots, P_m$ are distinct primes with $p_j \le P_j$
for every $j$, and $\prod_j p_j^{k_j}$ satisfies Robin's inequality, then $\prod_j P_j^{k_j}$
also satisfies Robin's inequality. -/
theorem robinsInequality_prod_prime_pow_of_le {m : ℕ} {p P k : Fin m → ℕ}
    (hp_prime : ∀ j, (p j).Prime) (hp_inj : Function.Injective p) (hP_prime : ∀ j, (P j).Prime)
    (hP_inj : Function.Injective P) (hle : ∀ j, p j ≤ P j)
    (hrob : RobinsInequality (∏ j, p j ^ k j)) :
    RobinsInequality (∏ j, P j ^ k j) := by
  have hn₁_ge3 : 3 ≤ ∏ j, p j ^ k j := hrob.three_le
  have hn_le : (∏ j, p j ^ k j) ≤ ∏ j, P j ^ k j :=
    Finset.prod_le_prod fun j _ ↦ Nat.pow_le_pow_left (hle j) (k j)
  rw [robinsInequality_prod_prime_pow_iff hP_prime hP_inj]
  have hrob' := (robinsInequality_prod_prime_pow_iff hp_prime hp_inj).mp hrob
  have hlhs_le :
      (∏ j, (((P j : ℝ) ^ (k j + 1) - 1) / ((P j : ℝ) ^ k j * ((P j : ℝ) - 1)))) ≤
        ∏ j, (((p j : ℝ) ^ (k j + 1) - 1) / ((p j : ℝ) ^ k j * ((p j : ℝ) - 1))) := by
    refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
    · change 0 ≤ primePowFactor (k j) (P j : ℝ)
      rw [← prime_abundancyIndex_pow_eq_primePowFactor (hP_prime j)]
      exact_mod_cast (P j ^ k j).abundancyIndex_nonneg
    · exact antitoneOn_primePowFactor (k j)
        (Set.mem_Ioi.mpr (Nat.one_lt_cast.mpr (hp_prime j).one_lt))
        (Set.mem_Ioi.mpr (Nat.one_lt_cast.mpr (hP_prime j).one_lt))
        (Nat.cast_le.mpr (hle j))
  have hrhs_le :
      Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (∏ j, (p j : ℝ) ^ k j)) ≤
        Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (∏ j, (P j : ℝ) ^ k j)) := by
    have hll := log_log_mono_of_three_le hn₁_ge3 hn_le
    push_cast at hll
    exact mul_le_mul_of_nonneg_left hll (Real.exp_pos _).le
  exact hlhs_le.trans_lt (hrob'.trans_le hrhs_le)

end Papers.arxiv_2002_08022
