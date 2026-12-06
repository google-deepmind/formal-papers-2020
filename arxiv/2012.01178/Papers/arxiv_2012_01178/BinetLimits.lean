module

/- Source paper attribution (adapted work):
   Adapted from: Helmut Prodinger, "An elementary approach to solve recursions relative to the
   enumeration of S-Motzkin paths", arXiv:2012.01178v2, https://arxiv.org/abs/2012.01178.
   Copyright © 2020 Helmut Prodinger, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original author is implied. See README.md.
-/

public import Papers.arxiv_2012_01178.Determinants
public import TauCeti.RingTheory.Polynomial.Dickson
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Girard–Waring Identity, Cubic Roots, Binet Formulas, and Asymptotic Limits

Formalization of the Girard–Waring power-sum identity via Dickson polynomials of the second kind,
the cubic characteristic equation and Binet closed form for `prodingerDet`, the $h \to \infty$
Cramer limits for `prodingerStarMat` and `prodingerTransMat`, the difference sequence
`tauDiffSeq` with its Binet formula and repaired rational generating function, and the corrected
small-$t$ series expansions for `rootR2` and `rootR3` from Helmut Prodinger, *An elementary
approach to solve recursions relative to the enumeration of S-Motzkin paths* (`arXiv:2012.01178v2`).

## Main declarations

* `Papers.arxiv_2012_01178.dickson_two_eval_eq_sum_choose`,
  `Papers.arxiv_2012_01178.girardWaring_sum_pow`, `Papers.arxiv_2012_01178.girardWaring_div`,
  `Papers.arxiv_2012_01178.dickson_two_prodinger_eval`,
  `Papers.arxiv_2012_01178.girardWaring_prodinger_sum_pow`,
  `Papers.arxiv_2012_01178.girardWaring_prodinger_div`: Girard–Waring identity via
  `Polynomial.dickson 2` and its specialization at `2 - t` and `(1 - t) ^ 2`.
* `radW`, `rootR1`, `rootR2`,
  `Papers.arxiv_2012_01178.rootR3`, `Papers.arxiv_2012_01178.binetA`,
  `Papers.arxiv_2012_01178.binetB`, `Papers.arxiv_2012_01178.binetC`,
  `Papers.arxiv_2012_01178.mu2`, `Papers.arxiv_2012_01178.mu3`: cubic roots, Binet coefficients,
  and auxiliary quadratic roots in terms of `t : ℝ`.
* `Papers.arxiv_2012_01178.charPoly_factor`, `Papers.arxiv_2012_01178.prodingerDet_eq_binet`,
  `Papers.arxiv_2012_01178.tendsto_prodingerDet_sub_div`,
  `Papers.arxiv_2012_01178.tendsto_cramer_prodingerStarMat`,
  `Papers.arxiv_2012_01178.tendsto_cramer_prodingerStarMat_div`: cubic factorization, Binet closed
  form for `prodingerDet`, and $h \to \infty$ Cramer limits.
* `Papers.arxiv_2012_01178.tauDiffSeq`, `Papers.arxiv_2012_01178.tauDiffSeq_gf`,
  `Papers.arxiv_2012_01178.tauDiffSeq_eq_dickson`, `Papers.arxiv_2012_01178.tauDiffSeq_eq_binet`,
  `Papers.arxiv_2012_01178.tendsto_cramer_prodingerTransMat_div`: $\tau_i - t \tau_{i-1}$
  difference sequence, generating function, Binet formula, and second Cramer limit.
* `Papers.arxiv_2012_01178.tendsto_rootR2_div_id`, `Papers.arxiv_2012_01178.tendsto_rootR3_div_id`,
  `Papers.arxiv_2012_01178.tendsto_rootR2_sub_t_div_rpow`,
  `Papers.arxiv_2012_01178.tendsto_rootR3_sub_t_div_rpow`: repaired small-$t$ asymptotic behavior
  of `rootR2` and `rootR3`.

## Source correspondence

Sections 2–4 of `main.tex` (`arXiv:2012.01178v2`):
* Cubic roots, Binet formula, and first Cramer limit (`lines 264–296`): `radW`, `rootR1`,
  `rootR2`, `rootR3`, `binetA`, `binetB`, `binetC`, `charPoly_factor`, `prodingerDet_eq_binet`,
  `tendsto_cramer_prodingerStarMat`, `tendsto_cramer_prodingerStarMat_div`,
  `tendsto_rootR2_div_id`, `tendsto_rootR3_div_id`, `tendsto_rootR2_sub_t_div_rpow`,
  `tendsto_rootR3_sub_t_div_rpow`.
* Second Cramer limit and $\tau_i - t \tau_{i-1}$ Binet formula (`lines 384–415`):
  `tendsto_prodingerDet_sub_div`, `tauDiffSeq`, `tauDiffSeq_gf`, `tauDiffSeq_eq_dickson`,
  `mu2`, `mu3`, `mu3_sub_mu2`, `tauDiffSeq_eq_binet`, `tendsto_cramer_prodingerTransMat_div`.
* Girard–Waring power-sum identity (`lines 467–472`): `dickson_two_eval_eq_sum_choose`,
  `girardWaring_sum_pow`, `girardWaring_div`, `dickson_two_prodinger_eval`,
  `girardWaring_prodinger_sum_pow`, `girardWaring_prodinger_div`.

## Formalization notes

* `main.tex`, `line 289`: the asymptotic expansion written for
  $r_{2,3}$ omits the leading $+t$ term ($r_{2,3} = t \pm t^{3/2} - \frac{1}{2} t^2 \mp
  \frac{3}{8} t^{5/2} + \cdots$, rather than $-\frac{1}{2} t^2 \pm t^{3/2} \mp \frac{3}{8}
  t^{5/2} + \cdots$). The exact leading behaviors `rootR2 t / t → 1`, `rootR3 t / t → 1`,
  `(rootR2 t - (t - 1 / 2 * t ^ 2)) / t ^ (3 / 2) → 1`, and
  `(rootR3 t - (t - 1 / 2 * t ^ 2)) / t ^ (3 / 2) → -1` as $t \to 0^+$ are formalized in
  `tendsto_rootR2_div_id`, `tendsto_rootR3_div_id`, `tendsto_rootR2_sub_t_div_rpow`, and
  `tendsto_rootR3_sub_t_div_rpow`.
* `main.tex`, `line 400`: the final denominator-cleared form of
  the generating function $\sum_{i \ge 0} (\tau_i - t \tau_{i-1}) w^i$ omits the numerator factor
  $w$. The exact identity with numerator `PowerSeries.X` is formalized in `tauDiffSeq_gf`.
-/

@[expose] public section

namespace Papers.arxiv_2012_01178

open scoped PowerSeries Topology
open Filter

section GirardWaring

variable {R : Type*} [CommRing R]

private lemma dickson_sum_range_eq (t a : R) (n M : ℕ) (hM : n / 2 + 1 ≤ M) :
    (∑ i ∈ Finset.range (n / 2 + 1),
      (-1 : R) ^ i * ((n - i).choose i : R) * t ^ (n - 2 * i) * a ^ i) =
      ∑ i ∈ Finset.range M,
        (-1 : R) ^ i * ((n - i).choose i : R) * t ^ (n - 2 * i) * a ^ i := by
  refine Finset.sum_subset (Finset.range_mono hM) fun i _ hnot ↦ ?_
  simp only [Finset.mem_range, not_lt] at hnot
  rw [Nat.choose_eq_zero_of_lt (by omega : n - i < i), Nat.cast_zero, mul_zero, zero_mul,
    zero_mul]

/-- Closed binomial sum for `Polynomial.dickson 2 a k` evaluated at `t`, proved by two-step
induction from `Polynomial.dickson_add_two` and Pascal's identity. -/
theorem dickson_two_eval_eq_sum_choose (t a : R) (k : ℕ) :
    (Polynomial.dickson 2 a k).eval t =
      ∑ i ∈ Finset.range (k / 2 + 1),
        (-1 : R) ^ i * ((k - i).choose i : R) * t ^ (k - 2 * i) * a ^ i := by
  let f : ℕ → ℕ → R := fun n i ↦
    (-1 : R) ^ i * ((n - i).choose i : R) * t ^ (n - 2 * i) * a ^ i
  change (Polynomial.dickson 2 a k).eval t = ∑ i ∈ Finset.range (k / 2 + 1), f k i
  induction k using Nat.twoStepInduction with
  | zero =>
    simp only [Polynomial.dickson_zero, Nat.cast_ofNat, Polynomial.eval_sub,
      Polynomial.eval_ofNat, Nat.zero_div, zero_add, Finset.range_one, Finset.sum_singleton, f,
      pow_zero, Nat.sub_zero, Nat.choose_self, Nat.cast_one, mul_zero, mul_one]
    norm_num
  | one =>
    simp [f]
  | more k ih₀ ih₁ =>
    simp only [Polynomial.dickson_add_two, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C, ih₀, ih₁]
    have hsucc : (k + 2) / 2 + 1 = k / 2 + 2 := by omega
    have hrhs : (∑ i ∈ Finset.range ((k + 2) / 2 + 1), f (k + 2) i) =
        (∑ i ∈ Finset.range (k / 2 + 1), f (k + 2) (i + 1)) + f (k + 2) 0 := by
      rw [hsucc, Finset.sum_range_succ']
    have hmid : (∑ i ∈ Finset.range ((k + 1) / 2 + 1), f (k + 1) i) =
        (∑ i ∈ Finset.range (k / 2 + 1), f (k + 1) (i + 1)) + f (k + 1) 0 := by
      rw [dickson_sum_range_eq t a (k + 1) (k / 2 + 2) (by omega), Finset.sum_range_succ']
    have h0 : t * f (k + 1) 0 = f (k + 2) 0 := by
      simp only [f, pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_zero,
        one_mul, mul_one]
      rw [← pow_succ']
    rw [hrhs, hmid, mul_add, Finset.mul_sum, Finset.mul_sum, h0,
      add_comm (∑ i ∈ Finset.range (k / 2 + 1), f (k + 2) (i + 1)) (f (k + 2) 0),
      add_comm (∑ i ∈ Finset.range (k / 2 + 1), t * f (k + 1) (i + 1)) (f (k + 2) 0),
      add_sub_assoc]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_range] at hi
    have hki : k + 2 - (i + 1) = (k - i) + 1 := by omega
    have hki' : k + 1 - (i + 1) = k - i := by omega
    have hpas : ((k + 2 - (i + 1)).choose (i + 1) : R) =
        ((k - i).choose i : R) + ((k + 1 - (i + 1)).choose (i + 1) : R) := by
      rw [hki, hki', Nat.choose_succ_succ', Nat.cast_add]
    by_cases h2i : 2 * (i + 1) ≤ k + 1
    · have hexp1 : t * t ^ (k + 1 - 2 * (i + 1)) = t ^ (k - 2 * i) := by
        rw [← pow_succ', show k + 1 - 2 * (i + 1) + 1 = k - 2 * i by omega]
      have hexp2 : k + 2 - 2 * (i + 1) = k - 2 * i := by omega
      simp only [f, hpas, hexp2, pow_succ]
      calc t * ((-1 : R) ^ i * -1 * ((k + 1 - (i + 1)).choose (i + 1) : R) *
            t ^ (k + 1 - 2 * (i + 1)) * (a ^ i * a)) -
            a * ((-1 : R) ^ i * ((k - i).choose i : R) * t ^ (k - 2 * i) * a ^ i)
          = (-1 : R) ^ i * -1 * ((k + 1 - (i + 1)).choose (i + 1) : R) *
              (t * t ^ (k + 1 - 2 * (i + 1))) * (a ^ i * a) -
              (-1 : R) ^ i * ((k - i).choose i : R) * t ^ (k - 2 * i) * (a ^ i * a) := by ring
        _ = (-1 : R) ^ i * -1 * (((k - i).choose i : R) +
              ((k + 1 - (i + 1)).choose (i + 1) : R)) * t ^ (k - 2 * i) * (a ^ i * a) := by
            rw [hexp1]; ring
    · have hk2i : k = 2 * i := by omega
      have hzero : (k + 1 - (i + 1)).choose (i + 1) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      have hexp2 : k + 2 - 2 * (i + 1) = k - 2 * i := by omega
      simp only [f, hpas, hzero, Nat.cast_zero, add_zero, hexp2, mul_zero, zero_mul,
        zero_sub, pow_succ]
      ring

/-- **Girard–Waring power-sum identity** over any commutative ring, expressed via complete
homogeneous symmetric sums `∑ i ∈ range (k + 1), x ^ i * y ^ (k - i)`. -/
theorem girardWaring_sum_pow (x y : R) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), x ^ i * y ^ (k - i) =
      ∑ i ∈ Finset.range (k / 2 + 1),
        (-1 : R) ^ i * ((k - i).choose i : R) * (x + y) ^ (k - 2 * i) * (x * y) ^ i := by
  rw [← Polynomial.dickson_two_eval_add rfl k, dickson_two_eval_eq_sum_choose]

/-- Specialization of `dickson_two_eval_eq_sum_choose` at `t ↦ 2 - t` and `a ↦ (1 - t) ^ 2`. -/
theorem dickson_two_prodinger_eval (t : R) (k : ℕ) :
    (Polynomial.dickson 2 ((1 - t) ^ 2) k).eval (2 - t) =
      ∑ i ∈ Finset.range (k / 2 + 1),
        (-1 : R) ^ (i + k) * ((k - i).choose i : R) * (t - 2) ^ (k - 2 * i) *
          (t - 1) ^ (2 * i) := by
  rw [dickson_two_eval_eq_sum_choose]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp only [Finset.mem_range] at hi
  have h2i : 2 * i ≤ k := by omega
  have hsign : (-1 : R) ^ (k - 2 * i) = (-1 : R) ^ k := by
    have hk : k = (k - 2 * i) + 2 * i := (Nat.sub_add_cancel h2i).symm
    conv_rhs => rw [hk, pow_add, pow_mul]
    norm_num
  have h2t : (2 - t) ^ (k - 2 * i) = (-1 : R) ^ (k - 2 * i) * (t - 2) ^ (k - 2 * i) := by
    rw [show (2 - t : R) = (-1 : R) * (t - 2) by ring, mul_pow]
  have h1t : ((1 - t) ^ 2) ^ i = (t - 1) ^ (2 * i) := by
    rw [show (1 - t : R) ^ 2 = (t - 1) ^ 2 by ring, ← pow_mul]
  rw [h2t, h1t, hsign, pow_add]
  ring

/-- Girard–Waring sum identity specialized to `x + y = 2 - t` and `x * y = (1 - t) ^ 2` over a
commutative ring. -/
theorem girardWaring_prodinger_sum_pow {x y t : R} (hsum : x + y = 2 - t)
    (hmul : x * y = (1 - t) ^ 2) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), x ^ i * y ^ (k - i) =
      ∑ i ∈ Finset.range (k / 2 + 1),
        (-1 : R) ^ (i + k) * ((k - i).choose i : R) * (t - 2) ^ (k - 2 * i) *
          (t - 1) ^ (2 * i) := by
  rw [← Polynomial.dickson_two_eval_add hmul k, hsum, dickson_two_prodinger_eval]

end GirardWaring

section GirardWaringField

variable {K : Type*} [Field K]

/-- **Girard–Waring quotient formula** over a field for distinct `x ≠ y`. -/
theorem girardWaring_div {x y : K} (hxy : x ≠ y) (k : ℕ) :
    (x ^ (k + 1) - y ^ (k + 1)) / (x - y) =
      ∑ i ∈ Finset.range (k / 2 + 1),
        (-1 : K) ^ i * ((k - i).choose i : K) * (x + y) ^ (k - 2 * i) * (x * y) ^ i := by
  rw [← Polynomial.dickson_two_eval_add_eq_div rfl hxy k, dickson_two_eval_eq_sum_choose]

/-- Prodinger specialization of the Girard–Waring quotient formula for distinct `x ≠ y` satisfying
`x + y = 2 - t` and `x * y = (1 - t) ^ 2`. -/
theorem girardWaring_prodinger_div {x y t : K} (hsum : x + y = 2 - t)
    (hmul : x * y = (1 - t) ^ 2) (hxy : x ≠ y) (k : ℕ) :
    (x ^ (k + 1) - y ^ (k + 1)) / (x - y) =
      ∑ i ∈ Finset.range (k / 2 + 1),
        (-1 : K) ^ (i + k) * ((k - i).choose i : K) * (t - 2) ^ (k - 2 * i) *
          (t - 1) ^ (2 * i) := by
  rw [← Polynomial.dickson_two_eval_add_eq_div hmul hxy k, hsum, dickson_two_prodinger_eval]

end GirardWaringField

section CubicRootsAndBinet

/-- Radical $W(t) = \sqrt{4 t - 3 t^2}$ appearing in the cubic roots and Binet coefficients. -/
noncomputable def radW (t : ℝ) : ℝ := Real.sqrt (4 * t - 3 * t ^ 2)

/-- First root $r_1(t) = (t - 1)^2$ of the characteristic cubic $X^3 - X^2 + 2 z^3 X - z^6$. -/
noncomputable def rootR1 (t : ℝ) : ℝ := (t - 1) ^ 2

/-- Second root $r_2(t) = \frac{t}{2}(2 - t + W(t))$ of the characteristic cubic. -/
noncomputable def rootR2 (t : ℝ) : ℝ := t / 2 * (2 - t + radW t)

/-- Third root $r_3(t) = \frac{t}{2}(2 - t - W(t))$ of the characteristic cubic. -/
noncomputable def rootR3 (t : ℝ) : ℝ := t / 2 * (2 - t - radW t)

/-- Binet coefficient $A(t) = \frac{t - 1}{3 t - 1}$ for `rootR1 t ^ h`. -/
noncomputable def binetA (t : ℝ) : ℝ := (t - 1) / (3 * t - 1)

/-- Binet coefficient $B(t) = \frac{3 t^2 - 4 t - W(t)}{(3 t - 1)(3 t - 4)}$ for `rootR2 t ^ h`. -/
noncomputable def binetB (t : ℝ) : ℝ :=
  (3 * t ^ 2 - 4 * t - radW t) / ((3 * t - 1) * (3 * t - 4))

/-- Binet coefficient $C(t) = \frac{3 t^2 - 4 t + W(t)}{(3 t - 1)(3 t - 4)}$ for `rootR3 t ^ h`. -/
noncomputable def binetC (t : ℝ) : ℝ :=
  (3 * t ^ 2 - 4 * t + radW t) / ((3 * t - 1) * (3 * t - 4))

/-- Auxiliary quadratic root $\mu_2(t) = \frac{-t + 2 - W(t)}{2}$. -/
noncomputable def mu2 (t : ℝ) : ℝ := (-t + 2 - radW t) / 2

/-- Auxiliary quadratic root $\mu_3(t) = \frac{-t + 2 + W(t)}{2}$. -/
noncomputable def mu3 (t : ℝ) : ℝ := (-t + 2 + radW t) / 2

theorem radW_def (t : ℝ) : radW t = Real.sqrt (4 * t - 3 * t ^ 2) := rfl
theorem rootR1_def (t : ℝ) : rootR1 t = (t - 1) ^ 2 := rfl
theorem rootR2_def (t : ℝ) : rootR2 t = t / 2 * (2 - t + radW t) := rfl
theorem rootR3_def (t : ℝ) : rootR3 t = t / 2 * (2 - t - radW t) := rfl
theorem binetA_def (t : ℝ) : binetA t = (t - 1) / (3 * t - 1) := rfl
theorem binetB_def (t : ℝ) :
    binetB t = (3 * t ^ 2 - 4 * t - radW t) / ((3 * t - 1) * (3 * t - 4)) := rfl
theorem binetC_def (t : ℝ) :
    binetC t = (3 * t ^ 2 - 4 * t + radW t) / ((3 * t - 1) * (3 * t - 4)) := rfl
theorem mu2_def (t : ℝ) : mu2 t = (-t + 2 - radW t) / 2 := rfl
theorem mu3_def (t : ℝ) : mu3 t = (-t + 2 + radW t) / 2 := rfl

/-- Difference of the auxiliary quadratic roots: $\mu_3(t) - \mu_2(t) = W(t)$. -/
theorem mu3_sub_mu2 (t : ℝ) : mu3 t - mu2 t = radW t := by
  rw [mu3_def, mu2_def]; ring

/-- Sum of the auxiliary quadratic roots: $\mu_3(t) + \mu_2(t) = 2 - t$. -/
theorem mu3_add_mu2 (t : ℝ) : mu3 t + mu2 t = 2 - t := by
  rw [mu3_def, mu2_def]; ring

private lemma radW_sq_of_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 4 / 3) :
    radW t ^ 2 = 4 * t - 3 * t ^ 2 := by
  rw [radW_def]
  exact Real.sq_sqrt (by nlinarith)

/-- For $0 < t < 1 / 3$, $W(t)^2 = 4 t - 3 t^2$. -/
theorem radW_sq {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    radW t ^ 2 = 4 * t - 3 * t ^ 2 :=
  radW_sq_of_le ht0.le (by linarith)

/-- For $0 < t < 1 / 3$, $W(t) > 0$. -/
theorem radW_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : 0 < radW t := by
  rw [radW_def]
  exact Real.sqrt_pos.mpr (by nlinarith)

/-- Product of the auxiliary quadratic roots: $\mu_3(t) \mu_2(t) = (1 - t)^2$ for
$0 < t < 1 / 3$. -/
theorem mu3_mul_mu2 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    mu3 t * mu2 t = (1 - t) ^ 2 := by
  rw [mu3_def, mu2_def]
  have hw := radW_sq ht0 ht1
  calc ((-t + 2 + radW t) / 2) * ((-t + 2 - radW t) / 2)
      = ((-t + 2) ^ 2 - radW t ^ 2) / 4 := by ring
    _ = ((-t + 2) ^ 2 - (4 * t - 3 * t ^ 2)) / 4 := by rw [hw]
    _ = (1 - t) ^ 2 := by ring

/-- Positivity of the smallest root $r_3(t) > 0$ for $0 < t < 1 / 3$. -/
theorem rootR3_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : 0 < rootR3 t := by
  rw [rootR3_def]
  have hw_lt : radW t < 2 - t := by
    have hsq : radW t ^ 2 < (2 - t) ^ 2 := by
      rw [radW_sq ht0 ht1]
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by linarith) hsq
  exact mul_pos (by positivity) (sub_pos.mpr hw_lt)

/-- Strict ordering $r_3(t) < r_2(t)$ for $0 < t < 1 / 3$. -/
theorem rootR3_lt_rootR2 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : rootR3 t < rootR2 t := by
  rw [rootR3_def, rootR2_def]
  have hw := radW_pos ht0 ht1
  nlinarith

/-- Strict ordering $r_2(t) < r_1(t)$ for $0 < t < 1 / 3$. -/
theorem rootR2_lt_rootR1 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : rootR2 t < rootR1 t := by
  rw [rootR2_def, rootR1_def]
  have hdiff : t * radW t < 3 * t ^ 2 - 6 * t + 2 := by
    have hsq : (t * radW t) ^ 2 < (3 * t ^ 2 - 6 * t + 2) ^ 2 := by
      rw [mul_pow, radW_sq ht0 ht1]
      have hpos : 0 < 4 * (1 - t) ^ 3 * (1 - 3 * t) := by
        have h1 : 0 < 1 - t := by linarith
        have h2 : 0 < 1 - 3 * t := by linarith
        positivity
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by nlinarith) hsq
  linarith

/-- Strict upper bound $r_1(t) < 1$ for $0 < t < 1 / 3$. -/
theorem rootR1_lt_one {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : rootR1 t < 1 := by
  rw [rootR1_def]
  nlinarith

/-- Factorization of the characteristic cubic $X^3 - X^2 + 2 z^3 X - z^6$ over `ℝ` when
$z^3 = t(1 - t)^2$ and $0 < t < 1 / 3$. -/
theorem charPoly_factor {t z : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3)
    (hz : z ^ 3 = t * (1 - t) ^ 2) (r : ℝ) :
    (r - rootR1 t) * (r - rootR2 t) * (r - rootR3 t) =
      r ^ 3 - r ^ 2 + 2 * z ^ 3 * r - z ^ 6 := by
  rw [rootR1_def, rootR2_def, rootR3_def]
  have hw := radW_sq ht0 ht1
  have hz6 : z ^ 6 = (z ^ 3) ^ 2 := by ring
  rw [hz6, hz]
  linear_combination -(r - (t - 1) ^ 2) * (t / 2) ^ 2 * hw

/-- `rootR1 t` is a root of $X^3 - X^2 + 2 z^3 X - z^6 = 0$ whenever $z^3 = t(1 - t)^2$. -/
theorem rootR1_charPoly {t z : ℝ} (hz : z ^ 3 = t * (1 - t) ^ 2) :
    rootR1 t ^ 3 - rootR1 t ^ 2 + 2 * z ^ 3 * rootR1 t - z ^ 6 = 0 := by
  rw [rootR1_def, show z ^ 6 = (z ^ 3) ^ 2 by ring, hz]
  ring

/-- `rootR2 t` is a root of $X^3 - X^2 + 2 z^3 X - z^6 = 0$ for $0 < t < 1 / 3$. -/
theorem rootR2_charPoly {t z : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3)
    (hz : z ^ 3 = t * (1 - t) ^ 2) :
    rootR2 t ^ 3 - rootR2 t ^ 2 + 2 * z ^ 3 * rootR2 t - z ^ 6 = 0 := by
  have h := (charPoly_factor ht0 ht1 hz (rootR2 t)).symm
  simp only [sub_self, mul_zero, zero_mul] at h
  exact h

/-- `rootR3 t` is a root of $X^3 - X^2 + 2 z^3 X - z^6 = 0$ for $0 < t < 1 / 3$. -/
theorem rootR3_charPoly {t z : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3)
    (hz : z ^ 3 = t * (1 - t) ^ 2) :
    rootR3 t ^ 3 - rootR3 t ^ 2 + 2 * z ^ 3 * rootR3 t - z ^ 6 = 0 := by
  have h := (charPoly_factor ht0 ht1 hz (rootR3 t)).symm
  simp only [sub_self, mul_zero] at h
  exact h

private lemma binetBC_comb {t r₂ r₃ : ℝ} (h34 : 3 * t - 4 ≠ 0)
    (x : ℝ) (hx : ((3 * t ^ 2 - 4 * t - radW t) * r₂ +
      (3 * t ^ 2 - 4 * t + radW t) * r₃) = (3 * t - 4) * x) :
    binetB t * r₂ + binetC t * r₃ = x / (3 * t - 1) := by
  rw [binetB_def, binetC_def]
  calc (3 * t ^ 2 - 4 * t - radW t) / ((3 * t - 1) * (3 * t - 4)) * r₂ +
        (3 * t ^ 2 - 4 * t + radW t) / ((3 * t - 1) * (3 * t - 4)) * r₃
      = ((3 * t ^ 2 - 4 * t - radW t) * r₂ + (3 * t ^ 2 - 4 * t + radW t) * r₃) /
          ((3 * t - 1) * (3 * t - 4)) := by ring
    _ = ((3 * t - 4) * x) / ((3 * t - 1) * (3 * t - 4)) := by rw [hx]
    _ = x / (3 * t - 1) := by rw [mul_comm (3 * t - 1), mul_div_mul_left _ _ h34]

/-- Binet closed-form formula for `prodingerDet z h` when $z^3 = t(1 - t)^2$ and
$0 < t < 1 / 3$. -/
theorem prodingerDet_eq_binet {t z : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3)
    (hz : z ^ 3 = t * (1 - t) ^ 2) (h : ℕ) :
    prodingerDet z h =
      binetA t * rootR1 t ^ h + binetB t * rootR2 t ^ h + binetC t * rootR3 t ^ h := by
  have hw := radW_sq ht0 ht1
  have h31 : 3 * t - 1 ≠ 0 := by linarith
  have h34 : 3 * t - 4 ≠ 0 := by linarith
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    rcases h with _ | _ | _ | k
    · have hbc0 : binetB t + binetC t = 2 * t / (3 * t - 1) := by
        simpa using binetBC_comb (r₂ := 1) (r₃ := 1) h34 (2 * t) (by ring)
      rw [prodingerDet_zero, pow_zero, pow_zero, pow_zero, mul_one, mul_one, mul_one,
        binetA_def, add_assoc, hbc0, ← add_div, eq_div_iff h31]
      ring
    · have hbc1 : binetB t * rootR2 t + binetC t * rootR3 t =
          (-t ^ 3 + 3 * t ^ 2) / (3 * t - 1) := by
        refine binetBC_comb h34 (-t ^ 3 + 3 * t ^ 2) ?_
        rw [rootR2_def, rootR3_def]
        have halg : (3 * t ^ 2 - 4 * t - radW t) * (t / 2 * (2 - t + radW t)) +
              (3 * t ^ 2 - 4 * t + radW t) * (t / 2 * (2 - t - radW t)) =
            t * ((3 * t ^ 2 - 4 * t) * (2 - t) - radW t ^ 2) := by ring
        rw [halg, hw]
        ring
      rw [prodingerDet_one, pow_one, pow_one, pow_one,
        binetA_def, rootR1_def, div_mul_eq_mul_div, add_assoc, hbc1, ← add_div, eq_div_iff h31]
      ring
    · have hbc2 : binetB t * rootR2 t ^ 2 + binetC t * rootR3 t ^ 2 =
          (-t ^ 5 - t ^ 4 + 4 * t ^ 3) / (3 * t - 1) := by
        refine binetBC_comb h34 (-t ^ 5 - t ^ 4 + 4 * t ^ 3) ?_
        rw [rootR2_def, rootR3_def]
        have halg : (3 * t ^ 2 - 4 * t - radW t) * (t / 2 * (2 - t + radW t)) ^ 2 +
              (3 * t ^ 2 - 4 * t + radW t) * (t / 2 * (2 - t - radW t)) ^ 2 =
            t ^ 2 / 2 * ((3 * t ^ 2 - 4 * t) * (2 - t) ^ 2 +
              (3 * t ^ 2 - 2 * t - 4) * radW t ^ 2) := by ring
        rw [halg, hw]
        ring
      rw [show (0 + 1 + 1 : ℕ) = 2 from rfl, prodingerDet_two, hz, binetA_def, rootR1_def,
        div_mul_eq_mul_div, add_assoc, hbc2, ← add_div, eq_div_iff h31]
      ring
    · have hrec : prodingerDet z (k + 3) =
          prodingerDet z (k + 2) - 2 * z ^ 3 * prodingerDet z (k + 1) +
            z ^ 6 * prodingerDet z k := by
        linear_combination prodingerDet_add_three z k
      rw [hrec, ih (k + 2) (by omega), ih (k + 1) (by omega), ih k (by omega)]
      have hr1 := rootR1_charPoly hz
      have hr2 := rootR2_charPoly ht0 ht1 hz
      have hr3 := rootR3_charPoly ht0 ht1 hz
      simp only [pow_add, pow_one]
      linear_combination -(binetA t * rootR1 t ^ k * hr1) -
        binetB t * rootR2 t ^ k * hr2 - binetC t * rootR3 t ^ k * hr3

private lemma binetA_pos {t : ℝ} (ht1 : t < 1 / 3) : 0 < binetA t := by
  rw [binetA_def]
  exact div_pos_of_neg_of_neg (by linarith) (by linarith)

private lemma tendsto_prodingerDet_div_binetA_pow {t z : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3)
    (hz : z ^ 3 = t * (1 - t) ^ 2) :
    Tendsto (fun n : ℕ ↦ prodingerDet z n / (binetA t * rootR1 t ^ n)) atTop (𝓝 1) := by
  have hr1_pos : 0 < rootR1 t := by
    rw [rootR1_def]
    exact sq_pos_of_ne_zero (by linarith)
  have hr3_pos := rootR3_pos ht0 ht1
  have hr3_lt_r2 := rootR3_lt_rootR2 ht0 ht1
  have hr2_lt_r1 := rootR2_lt_rootR1 ht0 ht1
  have hA_ne : binetA t ≠ 0 := (binetA_pos ht1).ne'
  have heq : ∀ n : ℕ, prodingerDet z n / (binetA t * rootR1 t ^ n) =
      1 + (binetB t / binetA t) * (rootR2 t / rootR1 t) ^ n +
        (binetC t / binetA t) * (rootR3 t / rootR1 t) ^ n := fun n ↦ by
    rw [prodingerDet_eq_binet ht0 ht1 hz n]
    have hr1n : rootR1 t ^ n ≠ 0 := pow_ne_zero n hr1_pos.ne'
    rw [div_pow, div_pow]
    field_simp [hA_ne, hr1n]
  simp_rw [heq]
  have hlim2 : Tendsto (fun n : ℕ ↦ (rootR2 t / rootR1 t) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (hr3_pos.trans hr3_lt_r2).le hr1_pos.le)
      ((div_lt_one hr1_pos).mpr hr2_lt_r1)
  have hlim3 : Tendsto (fun n : ℕ ↦ (rootR3 t / rootR1 t) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr3_pos.le hr1_pos.le)
      ((div_lt_one hr1_pos).mpr (hr3_lt_r2.trans hr2_lt_r1))
  simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul hlim2)).add
    (tendsto_const_nhds.mul hlim3)

private lemma eventually_prodingerDet_ne_zero {t z : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3)
    (hz : z ^ 3 = t * (1 - t) ^ 2) : ∀ᶠ n : ℕ in atTop, prodingerDet z n ≠ 0 := by
  have hlim := tendsto_prodingerDet_div_binetA_pow ht0 ht1 hz
  filter_upwards [hlim.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
  intro hzero
  rw [hzero, zero_div] at hn
  exact lt_irrefl (0 : ℝ) hn

private lemma tendsto_sub_nat_atTop (i : ℕ) : Tendsto (fun n : ℕ ↦ n - i) atTop atTop :=
  tendsto_atTop_atTop.mpr fun m ↦ ⟨m + i, fun _ hn ↦ by omega⟩

/-- Limit of the determinant ratio `prodingerDet z (n - i) / prodingerDet z n` as `n → ∞`. -/
theorem tendsto_prodingerDet_sub_div {t z : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3)
    (hz : z ^ 3 = t * (1 - t) ^ 2) (i : ℕ) :
    Tendsto (fun n : ℕ ↦ prodingerDet z (n - i) / prodingerDet z n) atTop
      (𝓝 ((t - 1) ^ (-(2 * (i : ℤ))))) := by
  have hlim := tendsto_prodingerDet_div_binetA_pow ht0 ht1 hz
  have hlim_sub := hlim.comp (tendsto_sub_nat_atTop i)
  have hA_ne : binetA t ≠ 0 := (binetA_pos ht1).ne'
  have ht_ne : t - 1 ≠ 0 := by linarith
  have hr1_ne : rootR1 t ≠ 0 := by
    rw [rootR1_def]
    exact pow_ne_zero 2 ht_ne
  have hpow : (rootR1 t ^ i)⁻¹ = (t - 1) ^ (-(2 * (i : ℤ))) := by
    rw [rootR1_def, ← zpow_natCast, ← zpow_neg, ← zpow_natCast, ← zpow_mul]
    congr 1
    omega
  have hratio : Tendsto (fun n : ℕ ↦
      (prodingerDet z (n - i) / (binetA t * rootR1 t ^ (n - i))) /
        (prodingerDet z n / (binetA t * rootR1 t ^ n)) * (rootR1 t ^ i)⁻¹)
      atTop (𝓝 ((1 / 1) * (rootR1 t ^ i)⁻¹)) :=
    (hlim_sub.div hlim one_ne_zero).mul tendsto_const_nhds
  rw [div_one, one_mul, hpow] at hratio
  refine hratio.congr' ?_
  filter_upwards [eventually_ge_atTop i] with n hn
  have hr1_n : rootR1 t ^ n = rootR1 t ^ (n - i) * rootR1 t ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hn]
  have h1 : binetA t * rootR1 t ^ (n - i) ≠ 0 := mul_ne_zero hA_ne (pow_ne_zero _ hr1_ne)
  have h2 : rootR1 t ^ i ≠ 0 := pow_ne_zero i hr1_ne
  rw [← hpow, hr1_n]
  field_simp [h1, h2]

/-- First Cramer limit (`main.tex:293-296`):
`z ^ (2 * i) * prodingerDet z (h - i - 1) / prodingerStarDet z h → t ^ i / (z ^ i * (1 - t))`
as `h → ∞`. -/
theorem tendsto_cramer_prodingerStarMat {t z : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3)
    (hz : z ^ 3 = t * (1 - t) ^ 2) (hz0 : z ≠ 0) (i : ℕ) :
    Tendsto (fun h : ℕ ↦ z ^ (2 * i) * prodingerDet z (h - i - 1) / prodingerStarDet z h)
      atTop (𝓝 (t ^ i / (z ^ i * (1 - t)))) := by
  have ht1' : 1 - t ≠ 0 := by linarith
  have htm1 : t - 1 ≠ 0 := by linarith
  have hnum : Tendsto (fun h : ℕ ↦ z ^ (2 * i) * (prodingerDet z (h - (i + 1)) / prodingerDet z h))
      atTop (𝓝 (z ^ (2 * i) * (t - 1) ^ (-(2 * ((i + 1 : ℕ) : ℤ))))) :=
    tendsto_const_nhds.mul (tendsto_prodingerDet_sub_div ht0 ht1 hz (i + 1))
  have hden : Tendsto (fun h : ℕ ↦
      prodingerDet z (h - 1) / prodingerDet z h -
        z ^ 3 * (prodingerDet z (h - 2) / prodingerDet z h))
      atTop (𝓝 ((t - 1) ^ (-(2 * (1 : ℕ) : ℤ)) - z ^ 3 * (t - 1) ^ (-(2 * (2 : ℕ) : ℤ)))) :=
    (tendsto_prodingerDet_sub_div ht0 ht1 hz 1).sub
      (tendsto_const_nhds.mul (tendsto_prodingerDet_sub_div ht0 ht1 hz 2))
  have hden_val : (t - 1) ^ (-(2 * (1 : ℕ) : ℤ)) -
      z ^ 3 * (t - 1) ^ (-(2 * (2 : ℕ) : ℤ)) = ((t - 1) ^ 2)⁻¹ * (1 - t) := by
    have h1 : (t - 1) ^ (-(2 * (1 : ℕ) : ℤ)) = ((t - 1) ^ 2)⁻¹ := by
      rw [← zpow_natCast, ← zpow_neg]
      rfl
    have h2 : (t - 1) ^ (-(2 * (2 : ℕ) : ℤ)) = ((t - 1) ^ 2)⁻¹ * ((t - 1) ^ 2)⁻¹ := by
      rw [← mul_inv, ← pow_add, ← zpow_natCast, ← zpow_neg]
      rfl
    rw [h1, h2, hz, show (1 - t) ^ 2 = (t - 1) ^ 2 by ring]
    field_simp [pow_ne_zero 2 htm1]
  have hden_ne : (t - 1) ^ (-(2 * (1 : ℕ) : ℤ)) -
      z ^ 3 * (t - 1) ^ (-(2 * (2 : ℕ) : ℤ)) ≠ 0 := by
    rw [hden_val]
    exact mul_ne_zero (inv_ne_zero (pow_ne_zero 2 htm1)) ht1'
  have hlim_eq : z ^ (2 * i) * (t - 1) ^ (-(2 * ((i + 1 : ℕ) : ℤ))) /
      ((t - 1) ^ (-(2 * (1 : ℕ) : ℤ)) - z ^ 3 * (t - 1) ^ (-(2 * (2 : ℕ) : ℤ))) =
      t ^ i / (z ^ i * (1 - t)) := by
    rw [hden_val]
    have hexp : (t - 1) ^ (-(2 * ((i + 1 : ℕ) : ℤ))) =
        (((t - 1) ^ 2) ^ i)⁻¹ * ((t - 1) ^ 2)⁻¹ := by
      rw [← mul_inv_rev, ← pow_succ', ← pow_mul, ← zpow_natCast, ← zpow_neg]
      congr 1
    rw [hexp]
    have htm1_pow : ((t - 1) ^ 2) ^ i ≠ 0 := pow_ne_zero _ (pow_ne_zero 2 htm1)
    have htm1_sq : (t - 1) ^ 2 ≠ 0 := pow_ne_zero 2 htm1
    have hzi : z ^ i ≠ 0 := pow_ne_zero i hz0
    have hz3i : z ^ (2 * i) * z ^ i = t ^ i * ((t - 1) ^ 2) ^ i := by
      calc z ^ (2 * i) * z ^ i = z ^ (3 * i) := by rw [← pow_add, show 2 * i + i = 3 * i by omega]
        _ = (z ^ 3) ^ i := by rw [pow_mul]
        _ = (t * (1 - t) ^ 2) ^ i := by rw [hz]
        _ = t ^ i * ((t - 1) ^ 2) ^ i := by rw [mul_pow, show (1 - t) ^ 2 = (t - 1) ^ 2 by ring]
    rw [div_eq_div_iff (mul_ne_zero (inv_ne_zero htm1_sq) ht1') (mul_ne_zero hzi ht1')]
    calc z ^ (2 * i) * ((((t - 1) ^ 2) ^ i)⁻¹ * ((t - 1) ^ 2)⁻¹) * (z ^ i * (1 - t))
        = (z ^ (2 * i) * z ^ i) * (((t - 1) ^ 2) ^ i)⁻¹ * (((t - 1) ^ 2)⁻¹ * (1 - t)) := by ring
      _ = t ^ i * (((t - 1) ^ 2) ^ i * (((t - 1) ^ 2) ^ i)⁻¹) * (((t - 1) ^ 2)⁻¹ * (1 - t)) := by
          rw [hz3i]; ring
      _ = t ^ i * (((t - 1) ^ 2)⁻¹ * (1 - t)) := by rw [mul_inv_cancel₀ htm1_pow, mul_one]
  rw [← hlim_eq]
  refine (hnum.div hden hden_ne).congr' ?_
  filter_upwards [eventually_ge_atTop (i + 2), eventually_prodingerDet_ne_zero ht0 ht1 hz] with
    h hh hdet
  have hstar : prodingerStarDet z h =
      prodingerDet z (h - 1) - z ^ 3 * prodingerDet z (h - 2) := by
    have h2 : h = (h - 2) + 2 := by omega
    conv_lhs => rw [h2, prodingerStarDet_add_two]
    rw [show h - 2 + 1 = h - 1 by omega]
  rw [hstar, show h - i - 1 = h - (i + 1) by omega]
  change (z ^ (2 * i) * (prodingerDet z (h - (i + 1)) / prodingerDet z h)) /
      (prodingerDet z (h - 1) / prodingerDet z h -
        z ^ 3 * (prodingerDet z (h - 2) / prodingerDet z h)) = _
  rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, div_div_div_cancel_right₀ hdet]

/-- Matrix Cramer's rule form of `tendsto_cramer_prodingerStarMat` for `prodingerStarMat z h`. -/
theorem tendsto_cramer_prodingerStarMat_div {t z : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3)
    (hz : z ^ 3 = t * (1 - t) ^ 2) (hz0 : z ≠ 0) (i : ℕ) :
    Tendsto (fun h : ℕ ↦
      (if hn : i < h then
        ((prodingerStarMat z h).cramer (Pi.single ⟨0, Nat.zero_lt_of_lt hn⟩ 1)) ⟨i, hn⟩
      else 0) / prodingerStarDet z h)
      atTop (𝓝 (t ^ i / (z ^ i * (1 - t)))) := by
  refine (tendsto_cramer_prodingerStarMat ht0 ht1 hz hz0 i).congr' ?_
  filter_upwards [eventually_ge_atTop (i + 1)] with h hh
  split_ifs with hn
  · have hne : NeZero h := ⟨by omega⟩
    rw [show (⟨0, Nat.zero_lt_of_lt hn⟩ : Fin h) = 0 from rfl, cramer_prodingerStarMat_single_zero,
      show h - 1 - i = h - i - 1 by omega]
  · exact absurd (by omega : i < h) hn

end CubicRootsAndBinet

section TauDiffSeq

variable {R : Type*} [CommRing R]

/-- Difference sequence $\tau_i(z) - t \tau_{i-1}(z)$ (with $\tau_{-1} = 0$) appearing in the
second Cramer limit. -/
def tauDiffSeq (z t : R) (i : ℕ) : R :=
  tauSeq z i - t * (if i = 0 then 0 else tauSeq z (i - 1))

theorem tauDiffSeq_def (z t : R) (i : ℕ) :
    tauDiffSeq z t i = tauSeq z i - t * (if i = 0 then 0 else tauSeq z (i - 1)) := rfl

@[simp] theorem tauDiffSeq_zero (z t : R) : tauDiffSeq z t 0 = 0 := by
  simp [tauDiffSeq_def]

@[simp] theorem tauDiffSeq_one (z t : R) : tauDiffSeq z t 1 = 1 := by
  simp [tauDiffSeq_def]

@[simp] theorem tauDiffSeq_two (z t : R) : tauDiffSeq z t 2 = 2 - t := by
  simp [tauDiffSeq_def]

theorem tauDiffSeq_succ (z t : R) (i : ℕ) :
    tauDiffSeq z t (i + 1) = tauSeq z (i + 1) - t * tauSeq z i := by
  simp [tauDiffSeq_def]

/-- Repaired rational generating function identity for `tauDiffSeq z t` (`main.tex:399-400`):
`(∑ τDiff_i w^i) * (1 - 2 w + w^2 + t w - 2 t w^2 + t^2 w^2) = w`. -/
theorem tauDiffSeq_gf (z t : R) (hz : z ^ 3 = t * (1 - t) ^ 2) :
    PowerSeries.mk (tauDiffSeq z t) *
      (1 - 2 * PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.C t * PowerSeries.X -
        2 * PowerSeries.C t * PowerSeries.X ^ 2 + PowerSeries.C (t ^ 2) * PowerSeries.X ^ 2) =
      PowerSeries.X := by
  have hmk : PowerSeries.mk (tauDiffSeq z t) =
      PowerSeries.mk (tauSeq z) * (1 - PowerSeries.C t * PowerSeries.X) := by
    ext (_ | n)
    · simp
    · simp only [PowerSeries.coeff_mk, tauDiffSeq_succ, mul_sub, mul_one, map_sub,
        ← mul_assoc, mul_comm (PowerSeries.mk (tauSeq z)) (PowerSeries.C t),
        PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C_mul]
  have hpoly : (1 - PowerSeries.C t * PowerSeries.X) *
      (1 - 2 * PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.C t * PowerSeries.X -
        2 * PowerSeries.C t * PowerSeries.X ^ 2 + PowerSeries.C (t ^ 2) * PowerSeries.X ^ 2) =
      1 - 2 * PowerSeries.X + PowerSeries.X ^ 2 - PowerSeries.C (z ^ 3) * PowerSeries.X ^ 3 := by
    rw [hz]
    simp only [map_mul, map_pow, map_sub, map_one]
    ring
  rw [hmk, mul_assoc, hpoly, tauSeq_gf]

/-- For `1 ≤ i`, `tauDiffSeq z t i` equals the Dickson value `(dickson 2 ((1 - t) ^ 2) (i - 1))`
evaluated at `2 - t`. -/
theorem tauDiffSeq_eq_dickson (z t : R) (hz : z ^ 3 = t * (1 - t) ^ 2) {i : ℕ} (hi : 1 ≤ i) :
    tauDiffSeq z t i = (Polynomial.dickson 2 ((1 - t) ^ 2) (i - 1)).eval (2 - t) := by
  let Q : R⟦X⟧ := 1 - 2 * PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.C t * PowerSeries.X -
    2 * PowerSeries.C t * PowerSeries.X ^ 2 + PowerSeries.C (t ^ 2) * PowerSeries.X ^ 2
  let D : R⟦X⟧ := PowerSeries.mk fun n ↦ (Polynomial.dickson 2 ((1 - t) ^ 2) n).eval (2 - t)
  have hQ_eq : Q = 1 - PowerSeries.C (2 - t) * PowerSeries.X +
      PowerSeries.C ((1 - t) ^ 2) * PowerSeries.X ^ 2 := by
    simp only [Q, map_sub, map_pow, map_one, map_ofNat]
    ring
  have hD : D * Q = 1 := by
    rw [hQ_eq]
    exact Polynomial.mk_dickson_two_eval_mul_one_sub_add_eq_one (2 - t) ((1 - t) ^ 2)
  have hser : PowerSeries.mk (tauDiffSeq z t) = PowerSeries.X * D := by
    calc PowerSeries.mk (tauDiffSeq z t)
        = PowerSeries.mk (tauDiffSeq z t) * (Q * D) := by rw [mul_comm Q D, hD, mul_one]
      _ = (PowerSeries.mk (tauDiffSeq z t) * Q) * D := by rw [mul_assoc]
      _ = PowerSeries.X * D := by rw [tauDiffSeq_gf z t hz]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have hcoeff := congrArg (PowerSeries.coeff (k + 1)) hser
  rw [PowerSeries.coeff_mk, mul_comm PowerSeries.X, PowerSeries.coeff_succ_mul_X,
    PowerSeries.coeff_mk] at hcoeff
  rwa [Nat.add_one_sub_one]

end TauDiffSeq

section SecondCramerLimit

/-- Binet formula for `tauDiffSeq z t i` (`main.tex:404`):
`tauDiffSeq z t i = (mu3 t ^ i - mu2 t ^ i) / radW t`. -/
theorem tauDiffSeq_eq_binet {z t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3)
    (hz : z ^ 3 = t * (1 - t) ^ 2) (i : ℕ) :
    tauDiffSeq z t i = (mu3 t ^ i - mu2 t ^ i) / radW t := by
  rcases i with _ | k
  · simp
  · have hne : mu3 t ≠ mu2 t :=
      sub_ne_zero.mp (by rw [mu3_sub_mu2]; exact (radW_pos ht0 ht1).ne')
    rw [tauDiffSeq_eq_dickson z t hz (Nat.succ_pos k), Nat.add_one_sub_one,
      ← mu3_add_mu2 t, Polynomial.dickson_two_eval_add_eq_div (mu3_mul_mu2 ht0 ht1) hne k,
      mu3_sub_mu2]

/-- Second Cramer limit (`main.tex:394-396`):
`((prodingerTransMat z n).cramer (Pi.single 0 1)) ⟨i - 1, _⟩ / prodingerDet z n →
  t ^ i / z ^ (2 * i + 1) * ((mu3 t ^ i - mu2 t ^ i) / radW t)` as `n → ∞` for `1 ≤ i`. -/
theorem tendsto_cramer_prodingerTransMat_div {t z : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3)
    (hz : z ^ 3 = t * (1 - t) ^ 2) (hz0 : z ≠ 0) {i : ℕ} (hi : 1 ≤ i) :
    Tendsto (fun n : ℕ ↦
      (if hn : i - 1 < n then
        ((prodingerTransMat z n).cramer (Pi.single ⟨0, Nat.zero_lt_of_lt hn⟩ 1)) ⟨i - 1, hn⟩
      else 0) / prodingerDet z n)
      atTop (𝓝 (t ^ i / z ^ (2 * i + 1) * ((mu3 t ^ i - mu2 t ^ i) / radW t))) := by
  have htm1 : t - 1 ≠ 0 := by linarith
  have hlim1 := tendsto_prodingerDet_sub_div ht0 ht1 hz i
  have hlim2 := tendsto_prodingerDet_sub_div ht0 ht1 hz (i + 1)
  have hcomb : Tendsto (fun n : ℕ ↦
      z ^ (i - 1) * tauSeq z i * (prodingerDet z (n - i) / prodingerDet z n) -
        z ^ (i + 2) * tauSeq z (i - 1) * (prodingerDet z (n - (i + 1)) / prodingerDet z n))
      atTop (𝓝 (z ^ (i - 1) * tauSeq z i * (t - 1) ^ (-(2 * (i : ℤ))) -
        z ^ (i + 2) * tauSeq z (i - 1) * (t - 1) ^ (-(2 * ((i + 1 : ℕ) : ℤ))))) :=
    (tendsto_const_nhds.mul hlim1).sub (tendsto_const_nhds.mul hlim2)
  have hlim_eq : z ^ (i - 1) * tauSeq z i * (t - 1) ^ (-(2 * (i : ℤ))) -
      z ^ (i + 2) * tauSeq z (i - 1) * (t - 1) ^ (-(2 * ((i + 1 : ℕ) : ℤ))) =
      t ^ i / z ^ (2 * i + 1) * ((mu3 t ^ i - mu2 t ^ i) / radW t) := by
    have hpow_shift : (t - 1) ^ (-(2 * ((i + 1 : ℕ) : ℤ))) =
        (t - 1) ^ (-(2 * (i : ℤ))) * ((t - 1) ^ 2)⁻¹ := by
      rw [← zpow_natCast, ← zpow_neg, ← zpow_add₀ htm1]
      congr 1
      omega
    have hz_shift : z ^ (i + 2) = z ^ (i - 1) * z ^ 3 := by
      rw [← pow_add, show i - 1 + 3 = i + 2 by omega]
    have hzt : z ^ 3 * ((t - 1) ^ 2)⁻¹ = t := by
      rw [hz, show (1 - t) ^ 2 = (t - 1) ^ 2 by ring]
      field_simp [pow_ne_zero 2 htm1]
    have htau : tauSeq z i - t * tauSeq z (i - 1) = (mu3 t ^ i - mu2 t ^ i) / radW t := by
      rw [← tauDiffSeq_eq_binet ht0 ht1 hz i, tauDiffSeq_def, ite_eq_right (by omega)]
    have hpref : z ^ (i - 1) * (t - 1) ^ (-(2 * (i : ℤ))) = t ^ i / z ^ (2 * i + 1) := by
      have hpow_i : (t - 1) ^ (-(2 * (i : ℤ))) = (((t - 1) ^ 2) ^ i)⁻¹ := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_neg]
        congr 1
      rw [hpow_i]
      have htm1_pow : ((t - 1) ^ 2) ^ i ≠ 0 := pow_ne_zero _ (pow_ne_zero 2 htm1)
      have hz2i1 : z ^ (2 * i + 1) ≠ 0 := pow_ne_zero _ hz0
      have hz3i : z ^ (i - 1) * z ^ (2 * i + 1) = ((t - 1) ^ 2) ^ i * t ^ i := by
        calc z ^ (i - 1) * z ^ (2 * i + 1) = z ^ (3 * i) := by
              rw [← pow_add, show i - 1 + (2 * i + 1) = 3 * i by omega]
          _ = (z ^ 3) ^ i := by rw [pow_mul]
          _ = (t * (1 - t) ^ 2) ^ i := by rw [hz]
          _ = ((t - 1) ^ 2) ^ i * t ^ i := by
              rw [mul_pow, show (1 - t) ^ 2 = (t - 1) ^ 2 by ring, mul_comm]
      rw [eq_div_iff hz2i1]
      calc z ^ (i - 1) * (((t - 1) ^ 2) ^ i)⁻¹ * z ^ (2 * i + 1)
          = (z ^ (i - 1) * z ^ (2 * i + 1)) * (((t - 1) ^ 2) ^ i)⁻¹ := by ring
        _ = (((t - 1) ^ 2) ^ i * t ^ i) * (((t - 1) ^ 2) ^ i)⁻¹ := by rw [hz3i]
        _ = t ^ i * (((t - 1) ^ 2) ^ i * (((t - 1) ^ 2) ^ i)⁻¹) := by ring
        _ = t ^ i := by rw [mul_inv_cancel₀ htm1_pow, mul_one]
    rw [hpow_shift, hz_shift]
    calc z ^ (i - 1) * tauSeq z i * (t - 1) ^ (-(2 * (i : ℤ))) -
          z ^ (i - 1) * z ^ 3 * tauSeq z (i - 1) *
            ((t - 1) ^ (-(2 * (i : ℤ))) * ((t - 1) ^ 2)⁻¹)
        = z ^ (i - 1) * (t - 1) ^ (-(2 * (i : ℤ))) *
            (tauSeq z i - (z ^ 3 * ((t - 1) ^ 2)⁻¹) * tauSeq z (i - 1)) := by ring
      _ = t ^ i / z ^ (2 * i + 1) * ((mu3 t ^ i - mu2 t ^ i) / radW t) := by
          rw [hzt, htau, hpref]
  rw [← hlim_eq]
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop (i + 1)] with n hn
  split_ifs with hn'
  · have hne : NeZero n := ⟨by omega⟩
    rw [show (⟨0, Nat.zero_lt_of_lt hn'⟩ : Fin n) = 0 from rfl,
      cramer_prodingerTransMat_single_zero z n ⟨i - 1, hn'⟩]
    simp only [show i - 1 + 1 = i by omega, show i - 1 + 3 = i + 2 by omega,
      show n - 1 - (i - 1) = n - i by omega, show n - 2 - (i - 1) = n - (i + 1) by omega,
      ite_eq_left (by omega : i < n)]
    ring
  · exact absurd (by omega : i - 1 < n) hn'

end SecondCramerLimit

section SmallTSeriesExpansions

private lemma tendsto_one_sub_half : Tendsto (fun t : ℝ ↦ 1 - t / 2) (𝓝[>] 0) (𝓝 1) := by
  have hcont : Continuous (fun t : ℝ ↦ 1 - t / 2) := by fun_prop
  simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma tendsto_radW_half : Tendsto (fun t : ℝ ↦ radW t / 2) (𝓝[>] 0) (𝓝 0) := by
  have hcont : Continuous (fun t : ℝ ↦ radW t / 2) := by
    simp only [radW_def]
    fun_prop
  simpa [radW_def] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma tendsto_sqrt_four_sub_three_half :
    Tendsto (fun t : ℝ ↦ Real.sqrt (4 - 3 * t) / 2) (𝓝[>] 0) (𝓝 1) := by
  have h4 : Tendsto (fun t : ℝ ↦ Real.sqrt (4 - 3 * t)) (𝓝[>] 0) (𝓝 (Real.sqrt 4)) := by
    have hcont : Continuous fun t : ℝ ↦ Real.sqrt (4 - 3 * t) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simpa [hsqrt4] using h4.div_const 2

/-- Leading-order asymptotic behavior `rootR2 t / t → 1` as `t → 0⁺`, showing the `+ t` leading
term omitted in `main.tex:289`. -/
theorem tendsto_rootR2_div_id : Tendsto (fun t : ℝ ↦ rootR2 t / t) (𝓝[>] 0) (𝓝 1) := by
  have hlim : Tendsto (fun t : ℝ ↦ 1 - t / 2 + radW t / 2) (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_one_sub_half.add tendsto_radW_half
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ne_of_gt ht
  rw [rootR2_def]
  field_simp [ht0]

/-- Leading-order asymptotic behavior `rootR3 t / t → 1` as `t → 0⁺`, showing the `+ t` leading
term omitted in `main.tex:289`. -/
theorem tendsto_rootR3_div_id : Tendsto (fun t : ℝ ↦ rootR3 t / t) (𝓝[>] 0) (𝓝 1) := by
  have hlim : Tendsto (fun t : ℝ ↦ 1 - t / 2 - radW t / 2) (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_one_sub_half.sub tendsto_radW_half
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ne_of_gt ht
  rw [rootR3_def]
  field_simp [ht0]

/-- Next-order asymptotic coefficient for `rootR2` as `t → 0⁺`:
`(rootR2 t - (t - 1 / 2 * t ^ 2)) / t ^ (3 / 2 : ℝ) → 1`. -/
theorem tendsto_rootR2_sub_t_div_rpow :
    Tendsto (fun t : ℝ ↦ (rootR2 t - (t - 1 / 2 * t ^ 2)) / t ^ (3 / 2 : ℝ)) (𝓝[>] 0) (𝓝 1) := by
  refine tendsto_sqrt_four_sub_three_half.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : 0 < t := ht
  have hpow : t ^ (3 / 2 : ℝ) = t * Real.sqrt t := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht0, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hrad : radW t = Real.sqrt t * Real.sqrt (4 - 3 * t) := by
    rw [radW_def, show 4 * t - 3 * t ^ 2 = t * (4 - 3 * t) by ring, Real.sqrt_mul ht0.le]
  have hsqrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
  rw [hpow, rootR2_def, hrad]
  have hnum : t / 2 * (2 - t + Real.sqrt t * Real.sqrt (4 - 3 * t)) - (t - 1 / 2 * t ^ 2) =
      t * Real.sqrt t * (Real.sqrt (4 - 3 * t) / 2) := by ring
  rw [hnum, mul_div_cancel_left₀ _ (mul_ne_zero ht0.ne' hsqrt_ne)]

/-- Next-order asymptotic coefficient for `rootR3` as `t → 0⁺`:
`(rootR3 t - (t - 1 / 2 * t ^ 2)) / t ^ (3 / 2 : ℝ) → -1`. -/
theorem tendsto_rootR3_sub_t_div_rpow :
    Tendsto (fun t : ℝ ↦ (rootR3 t - (t - 1 / 2 * t ^ 2)) / t ^ (3 / 2 : ℝ))
      (𝓝[>] 0) (𝓝 (-1)) := by
  refine tendsto_sqrt_four_sub_three_half.neg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : 0 < t := ht
  have hpow : t ^ (3 / 2 : ℝ) = t * Real.sqrt t := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht0, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hrad : radW t = Real.sqrt t * Real.sqrt (4 - 3 * t) := by
    rw [radW_def, show 4 * t - 3 * t ^ 2 = t * (4 - 3 * t) by ring, Real.sqrt_mul ht0.le]
  have hsqrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
  rw [hpow, rootR3_def, hrad]
  have hnum : t / 2 * (2 - t - Real.sqrt t * Real.sqrt (4 - 3 * t)) - (t - 1 / 2 * t ^ 2) =
      t * Real.sqrt t * -(Real.sqrt (4 - 3 * t) / 2) := by ring
  rw [hnum, mul_div_cancel_left₀ _ (mul_ne_zero ht0.ne' hsqrt_ne)]

end SmallTSeriesExpansions

end Papers.arxiv_2012_01178
