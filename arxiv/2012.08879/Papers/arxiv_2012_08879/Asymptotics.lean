module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gobinda Rakshit, Akshay S. Rane, and Kshitij Patil, "Richardson extrapolation for the iterated
Galerkin solution of Urysohn integral equations with Green's kernels", arXiv:2012.08879 (v1),
https://arxiv.org/abs/2012.08879v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Asymptotics.EulerMaclaurin
public import Papers.arxiv_2012_08879.Projection

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Shifted Euler–Maclaurin Expansions and Bernoulli–Legendre Kernel Identities

Develops the all-orders shifted Euler–Maclaurin summation formula on uniform grids (including the
extended Euler–Maclaurin formula of Kulkarni–Rane 2012 across a partition point $t_i = i/n$ with
derivative jump discontinuities), together with the Bernoulli–Legendre kernel coefficients
$\bar{b}_{k, p}$, parity/orthogonality vanishing laws, and leading projection error profile
$\chi_r(t)$ from Section 2.3 of G. Rakshit, A. S. Rane, and K. Patil, *"Richardson extrapolation
for the iterated Galerkin solution of Urysohn integral equations with Green's kernels"*
(`arXiv:2012.08879v1`):

1. **Bernoulli–Legendre coefficients $\bar{b}_{k, p}$ and profile $\chi_r(t)$**:
   - `Papers.«arxiv-2012.08879».bernoulliKernelCoeff`, `Papers.«arxiv-2012.08879».chiFun`,
     `Papers.«arxiv-2012.08879».chiFun_one`,
     `Papers.«arxiv-2012.08879».integral_chiFun_one_cube` ($\int_0^1 \chi_1(t)^3\,dt = 0$).
   - Parity vanishing `Papers.«arxiv-2012.08879».bernoulliKernelCoeff_eq_zero_of_odd` ($\bar{b}_{k,
     p} = 0$
     for all odd $k$ and $0 \le p \le k$).
   - Polynomial exactness vanishing
     `Papers.«arxiv-2012.08879».bernoulliKernelCoeff_eq_zero_of_lt_two_mul`
     ($\bar{b}_{k, p} = 0$ for all $1 \le k < 2r$ and $0 \le p \le k$).
2. **All-orders shifted Euler–Maclaurin formula
(`Papers.«arxiv-2012.08879».shiftedEulerMaclaurin_range`)**:
   for $m \ge 1$, $\tau \in [0, 1]$, indices $k_1 \le k_2 \le n$, and $u \in C^m([k_1/n, k_2/n])$,
   $$h \sum_{j = k_1}^{k_2 - 1} u\Bigl(\frac{j + \tau}{n}\Bigr) =
     \int_{k_1/n}^{k_2/n} u(t)\,dt +
     \sum_{k=1}^{m} \frac{B_k(\tau)}{k!}
       \bigl(u^{(k-1)}(k_2/n) - u^{(k-1)}(k_1/n)\bigr) h^k +
     (-1)^{m+1} \frac{h^m}{m!} \int_{k_1/n}^{k_2/n} \tilde{B}_m(n t - \tau) u^{(m)}(t)\,dt.$$
   Applying this to $[0, t_i]$ and $[t_i, 1]$ yields the extended Euler–Maclaurin formula
   `Papers.«arxiv-2012.08879».extendedEulerMaclaurin_partition` with exact jump terms at $t =
   t_i^{\pm}$.

## Main declarations

* `Papers.«arxiv-2012.08879».bernoulliKernelCoeff`, `Papers.«arxiv-2012.08879».chiFun`,
  `Papers.«arxiv-2012.08879».chiFun_one`,
  `Papers.«arxiv-2012.08879».integral_chiFun_one_cube`, `Papers.«arxiv-2012.08879».chiFun_one_sub`,
  `Papers.«arxiv-2012.08879».bernoulliKernelCoeff_eq_zero_of_odd`,
  `Papers.«arxiv-2012.08879».bernoulliKernelCoeff_eq_zero_of_lt_two_mul`.
* `Papers.«arxiv-2012.08879».shiftedEulerMaclaurin_unit`,
  `Papers.«arxiv-2012.08879».shiftedEulerMaclaurin_range`,
  `Papers.«arxiv-2012.08879».extendedEulerMaclaurin_partition`,
  `Papers.«arxiv-2012.08879».abs_shiftedEulerMaclaurin_remainder_le`.

## Source correspondence

* `main.tex` (`arXiv:2012.08879v1`):
  * Section 2.3 (Bernoulli–Legendre constants $\bar{b}_{2r, p}$, $\chi_r(t)$, extended
    Euler–Maclaurin summation formula from Kulkarni–Rane 2012).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology intervalIntegral
open scoped BigOperators Nat ENNReal

namespace Papers.arxiv_2012_08879

/-! ### 1. Bernoulli Kernel Coefficients $\bar{b}_{k, p}$ and $\chi_r(t)$ -/

/-- The Bernoulli–Legendre kernel coefficient
$\bar{b}_{k, p} = \int_0^1 \int_0^1 \Lambda_r(\sigma, \tau) \frac{(\sigma - \tau)^p}{p!}
\frac{B_{k - p}(\tau)}{(k - p)!}\,d\sigma\,d\tau$ (Section 2.3). -/
def bernoulliKernelCoeff (r k p : ℕ) : ℝ :=
  ∫ τ in (0 : ℝ)..1, ∫ σ in (0 : ℝ)..1,
    legendreKernel r σ τ * ((σ - τ) ^ p / (p ! : ℝ)) *
      (bernoulliFun (k - p) τ / ((k - p)! : ℝ))

lemma bernoulliKernelCoeff_def (r k p : ℕ) :
    bernoulliKernelCoeff r k p =
      ∫ τ in (0 : ℝ)..1, ∫ σ in (0 : ℝ)..1,
        legendreKernel r σ τ * ((σ - τ) ^ p / (p ! : ℝ)) *
          (bernoulliFun (k - p) τ / ((k - p)! : ℝ)) := rfl

/-- The leading Legendre projection error profile
$\chi_r(t) = \int_0^1 \Lambda_r(\sigma, t) \frac{(\sigma - t)^r}{r!}\,d\sigma$ (Section 2.3). -/
def chiFun (r : ℕ) (t : ℝ) : ℝ :=
  ∫ σ in (0 : ℝ)..1, legendreKernel r σ t * ((σ - t) ^ r / (r ! : ℝ))

lemma chiFun_def (r : ℕ) (t : ℝ) :
    chiFun r t = ∫ σ in (0 : ℝ)..1, legendreKernel r σ t * ((σ - t) ^ r / (r ! : ℝ)) := rfl

/-- Continuity of `legendreKernel r`. -/
@[fun_prop]
theorem continuous_legendreKernel (r : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ legendreKernel r p.1 p.2) := by
  simp_rw [legendreKernel_def]
  exact continuous_finsetSum _ fun q _ ↦
    ((Polynomial.continuous_shiftedLegendreOrthonormal q).comp continuous_fst).mul
      ((Polynomial.continuous_shiftedLegendreOrthonormal q).comp continuous_snd)

/-- Continuity of `chiFun r`. -/
theorem continuous_chiFun (r : ℕ) : Continuous (chiFun r) := by
  have hfun : chiFun r = fun t ↦ ∑ q ∈ Finset.range r,
      Polynomial.shiftedLegendreOrthonormal q t *
        ∫ σ in (0 : ℝ)..1,
          Polynomial.shiftedLegendreOrthonormal q σ * ((σ - t) ^ r / (r ! : ℝ)) := by
    ext t
    rw [chiFun_def]
    have hexp : (fun σ ↦ legendreKernel r σ t * ((σ - t) ^ r / (r ! : ℝ))) =
        fun σ ↦ ∑ q ∈ Finset.range r,
          Polynomial.shiftedLegendreOrthonormal q t *
            (Polynomial.shiftedLegendreOrthonormal q σ * ((σ - t) ^ r / (r ! : ℝ))) := by
      ext σ; rw [legendreKernel_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hint : ∀ q ∈ Finset.range r, IntervalIntegrable
        (fun σ ↦ Polynomial.shiftedLegendreOrthonormal q t *
          (Polynomial.shiftedLegendreOrthonormal q σ * ((σ - t) ^ r / (r ! : ℝ)))) volume 0 1 :=
      fun q _ ↦ (continuous_const.mul ((Polynomial.continuous_shiftedLegendreOrthonormal q).mul
        (((continuous_id.sub continuous_const).pow r).div_const _))).intervalIntegrable 0 1
    rw [hexp, intervalIntegral.integral_finsetSum hint]
    exact Finset.sum_congr rfl fun q _ ↦ intervalIntegral.integral_const_mul _ _
  rw [hfun]
  refine continuous_finsetSum _ fun q _ ↦
    (Polynomial.continuous_shiftedLegendreOrthonormal q).mul ?_
  have hpoly : (fun t : ℝ ↦ ∫ σ in (0 : ℝ)..1,
        Polynomial.shiftedLegendreOrthonormal q σ * ((σ - t) ^ r / (r ! : ℝ))) =
      fun t ↦ ∑ k ∈ Finset.range (r + 1),
        ((r.choose k : ℝ) * (-t) ^ (r - k) / (r ! : ℝ)) *
          (∫ σ in (0 : ℝ)..1, Polynomial.shiftedLegendreOrthonormal q σ * σ ^ k) := by
    ext t
    have hbin : ∀ σ : ℝ, Polynomial.shiftedLegendreOrthonormal q σ * ((σ - t) ^ r / (r ! : ℝ)) =
        ∑ k ∈ Finset.range (r + 1),
          ((r.choose k : ℝ) * (-t) ^ (r - k) / (r ! : ℝ)) *
            (Polynomial.shiftedLegendreOrthonormal q σ * σ ^ k) := fun σ ↦ by
      rw [sub_eq_add_neg, add_pow, Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hbin]
    have hint_k : ∀ k ∈ Finset.range (r + 1), IntervalIntegrable
        (fun σ ↦ ((r.choose k : ℝ) * (-t) ^ (r - k) / (r ! : ℝ)) *
          (Polynomial.shiftedLegendreOrthonormal q σ * σ ^ k)) volume 0 1 := fun k _ ↦
      (continuous_const.mul ((Polynomial.continuous_shiftedLegendreOrthonormal q).mul
        (continuous_pow k))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_finsetSum hint_k]
    exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _
  rw [hpoly]
  exact continuous_finsetSum _ fun k _ ↦
    (((continuous_const.mul (continuous_neg.pow (r - k))).div_const _).mul continuous_const)

/-- Explicit formula $\chi_1(t) = \frac{1}{2} - t$ for piecewise constants ($r = 1$). -/
theorem chiFun_one (t : ℝ) : chiFun 1 t = 1 / 2 - t := by
  rw [chiFun_def]
  have hk : ∀ σ : ℝ, legendreKernel 1 σ t * ((σ - t) ^ 1 / (1 ! : ℝ)) = σ - t := fun σ ↦ by
    simp [legendreKernel_def]
  simp_rw [hk]
  have hd : ∀ σ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x ↦ x ^ 2 / 2 - t * x) (σ - t) σ :=
    fun σ _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) σ σ := by
      have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2) ((2 : ℝ) * σ ^ (2 - 1)) σ := hasDerivAt_pow 2 σ
      simpa using hp.div_const 2
    have h2 : HasDerivAt (fun x : ℝ ↦ t * x) t σ := by simpa using (hasDerivAt_id σ).const_mul t
    exact h1.sub h2
  rw [integral_eq_sub_of_hasDerivAt hd
    ((continuous_id.sub continuous_const).intervalIntegrable 0 1)]
  ring

/-- Odd symmetry cancellation for $r = 1$: $\int_0^1 [\chi_1(t)]^3\,dt = 0$ (Section 2.3, showing
$\mathcal{V}_2(\phi) = 0$ for $r = 1$). -/
theorem integral_chiFun_one_cube : ∫ t in (0 : ℝ)..1, (chiFun 1 t) ^ 3 = 0 := by
  simp_rw [chiFun_one]
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ -((1 / 2 - x) ^ 4) / 4) ((1 / 2 - t) ^ 3) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 / 2 - x) (-1) t := by
      simpa using (hasDerivAt_const t (1 / 2 : ℝ)).fun_sub (hasDerivAt_id t)
    have h4 : HasDerivAt (fun x : ℝ ↦ (1 / 2 - x) ^ 4)
        ((4 : ℝ) * (1 / 2 - t) ^ (4 - 1) * (-1)) t := by
      simpa [Function.comp_def] using (hasDerivAt_pow 4 (1 / 2 - t)).comp t h1
    convert (h4.neg).div_const 4 using 1
    ring
  rw [integral_eq_sub_of_hasDerivAt hd
    (((continuous_const.sub continuous_id).pow 3).intervalIntegrable 0 1)]
  norm_num

/-- Parity of shifted Legendre polynomials: $e_q(1 - t) = (-1)^q e_q(t)$. -/
theorem shiftedLegendreOrthonormal_one_sub (q : ℕ) (t : ℝ) :
    Polynomial.shiftedLegendreOrthonormal q (1 - t) =
      (-1 : ℝ) ^ q * Polynomial.shiftedLegendreOrthonormal q t := by
  rw [Polynomial.shiftedLegendreOrthonormal_apply, Polynomial.shiftedLegendreOrthonormal_apply,
    show 2 * (1 - t) - 1 = -(2 * t - 1) by ring, Polynomial.legendre_eval_neg]
  ring

/-- Symmetry of the reproducing kernel: $\Lambda_r(1 - \sigma, 1 - \tau) = \Lambda_r(\sigma, \tau)$.
-/
theorem legendreKernel_one_sub (r : ℕ) (σ τ : ℝ) :
    legendreKernel r (1 - σ) (1 - τ) = legendreKernel r σ τ := by
  simp only [legendreKernel_def, shiftedLegendreOrthonormal_one_sub]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hsq : (-1 : ℝ) ^ q * (-1 : ℝ) ^ q = 1 := by rw [← mul_pow]; norm_num
  calc ((-1 : ℝ) ^ q * Polynomial.shiftedLegendreOrthonormal q σ) *
        ((-1 : ℝ) ^ q * Polynomial.shiftedLegendreOrthonormal q τ)
      = ((-1 : ℝ) ^ q * (-1 : ℝ) ^ q) *
        (Polynomial.shiftedLegendreOrthonormal q σ *
          Polynomial.shiftedLegendreOrthonormal q τ) := by ring
    _ = Polynomial.shiftedLegendreOrthonormal q σ *
        Polynomial.shiftedLegendreOrthonormal q τ := by rw [hsq, one_mul]

/-- Parity of $\chi_r(t)$: $\chi_r(1 - t) = (-1)^r \chi_r(t)$. -/
theorem chiFun_one_sub (r : ℕ) (t : ℝ) : chiFun r (1 - t) = (-1 : ℝ) ^ r * chiFun r t := by
  rw [chiFun_def, chiFun_def, ← intervalIntegral.integral_const_mul]
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun σ ↦ legendreKernel r σ (1 - t) * ((σ - (1 - t)) ^ r / (r ! : ℝ))) (1 : ℝ)
    (a := (0 : ℝ)) (b := 1)
  simp only [sub_zero, sub_self] at hcomp
  rw [← hcomp]
  refine intervalIntegral.integral_congr fun σ _ ↦ ?_
  rw [legendreKernel_one_sub, show 1 - σ - (1 - t) = -(σ - t) by ring, neg_pow]
  ring

/-- Parity vanishing of odd-order Bernoulli–Legendre integrals:
for every $r \ge 1$ and $0 \le p \le k$ with $k$ odd, $\bar{b}_{k, p} = 0$. -/
theorem bernoulliKernelCoeff_eq_zero_of_odd (r k p : ℕ) (hpk : p ≤ k) (hodd : Odd k) :
    bernoulliKernelCoeff r k p = 0 := by
  have hneg : bernoulliKernelCoeff r k p = -bernoulliKernelCoeff r k p := by
    rw [bernoulliKernelCoeff_def, ← intervalIntegral.integral_neg]
    have hτ := intervalIntegral.integral_comp_sub_left
      (fun τ ↦ ∫ σ in (0 : ℝ)..1,
        legendreKernel r σ τ * ((σ - τ) ^ p / (p ! : ℝ)) *
          (bernoulliFun (k - p) τ / ((k - p)! : ℝ))) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
    simp only [sub_zero, sub_self] at hτ
    rw [← hτ]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    have hσ := intervalIntegral.integral_comp_sub_left
      (fun σ ↦ legendreKernel r σ (1 - τ) * ((σ - (1 - τ)) ^ p / (p ! : ℝ)) *
        (bernoulliFun (k - p) (1 - τ) / ((k - p)! : ℝ))) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
    simp only [sub_zero, sub_self] at hσ
    rw [← hσ, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun σ _ ↦ ?_
    rw [legendreKernel_one_sub, bernoulliFun_eval_one_sub,
      show 1 - σ - (1 - τ) = -(σ - τ) by ring, neg_pow]
    have hsign : (-1 : ℝ) ^ p * (-1 : ℝ) ^ (k - p) = -1 := by
      rw [← pow_add, Nat.add_sub_of_le hpk]
      exact hodd.neg_one_pow
    calc legendreKernel r σ τ * (((-1 : ℝ) ^ p * (σ - τ) ^ p) / (p ! : ℝ)) *
          (((-1 : ℝ) ^ (k - p) * bernoulliFun (k - p) τ) / ((k - p)! : ℝ))
        = ((-1 : ℝ) ^ p * (-1 : ℝ) ^ (k - p)) *
          (legendreKernel r σ τ * ((σ - τ) ^ p / (p ! : ℝ)) *
            (bernoulliFun (k - p) τ / ((k - p)! : ℝ))) := by ring
      _ = -(legendreKernel r σ τ * ((σ - τ) ^ p / (p ! : ℝ)) *
            (bernoulliFun (k - p) τ / ((k - p)! : ℝ))) := by rw [hsign]; ring
  linarith

/-- Moment orthogonality of `legendreKernel r`: for $p < r$,
$\int_0^1 \Lambda_r(\sigma, \tau) (\sigma - \tau)^p\,d\sigma = \delta_{p, 0}$. -/
theorem integral_legendreKernel_mul_sub_pow {r p : ℕ} (hpr : p < r) (τ : ℝ) :
    ∫ σ in (0 : ℝ)..1, legendreKernel r σ τ * (σ - τ) ^ p = if p = 0 then 1 else 0 := by
  have hdeg : ((Polynomial.X - Polynomial.C τ : Polynomial ℝ) ^ p).degree < (r : WithBot ℕ) := by
    have h1 : (Polynomial.X - Polynomial.C τ : Polynomial ℝ).degree = 1 :=
      Polynomial.degree_X_sub_C τ
    rw [Polynomial.degree_pow, h1, nsmul_eq_mul, mul_one]
    exact WithBot.coe_lt_coe.mpr hpr
  have hev : ∀ σ : ℝ, ((Polynomial.X - Polynomial.C τ) ^ p).eval σ = (σ - τ) ^ p := fun σ ↦ by
    simp
  have hproj := Polynomial.legendreProj_eval_eq_of_degree_lt hdeg τ
  rw [legendreProj_eq_integral_kernel r
    ((((continuous_id.sub continuous_const).pow p).intervalIntegrable 0 1).congr
      fun σ _ ↦ (hev σ).symm)] at hproj
  simp_rw [hev] at hproj
  rw [hproj, sub_self]
  cases p with
  | zero => simp
  | succ k => simp [zero_pow (Nat.succ_ne_zero k)]

/-- Exact cancellation of all lower-order Bernoulli–Legendre kernel coefficients:
for $1 \le k < 2r$ and $0 \le p \le k$, $\bar{b}_{k, p} = 0$. -/
theorem bernoulliKernelCoeff_eq_zero_of_lt_two_mul {r k p : ℕ}
    (hk1 : 1 ≤ k) (hk2r : k < 2 * r) (hpk : p ≤ k) :
    bernoulliKernelCoeff r k p = 0 := by
  rw [bernoulliKernelCoeff_def]
  by_cases hpr : p < r
  · have hinner : ∀ τ : ℝ,
        ∫ σ in (0 : ℝ)..1, legendreKernel r σ τ * ((σ - τ) ^ p / (p ! : ℝ)) *
          (bernoulliFun (k - p) τ / ((k - p)! : ℝ)) =
        (if p = 0 then 1 else 0) * (bernoulliFun (k - p) τ / ((k - p)! : ℝ)) / (p ! : ℝ) := by
      intro τ
      have heq : (fun σ ↦ legendreKernel r σ τ * ((σ - τ) ^ p / (p ! : ℝ)) *
            (bernoulliFun (k - p) τ / ((k - p)! : ℝ))) =
          fun σ ↦ (legendreKernel r σ τ * (σ - τ) ^ p) *
            ((bernoulliFun (k - p) τ / ((k - p)! : ℝ)) / (p ! : ℝ)) := by ext σ; ring
      rw [heq, intervalIntegral.integral_mul_const, integral_legendreKernel_mul_sub_pow hpr τ]
      ring
    simp_rw [hinner]
    cases p with
    | zero =>
      simp only [↓reduceIte, one_mul, Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      rw [intervalIntegral.integral_div, integral_bernoulliFun_eq_zero (by omega), zero_div]
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, zero_mul, zero_div, intervalIntegral.integral_zero]
  · have hpr_ge : r ≤ p := le_of_not_gt hpr
    have hsum_term : ∀ j ∈ Finset.range (p + 1),
        ∫ τ in (0 : ℝ)..1,
          (Polynomial.legendreProj r (fun σ ↦ σ ^ j) τ) * (τ ^ (p - j) * bernoulliFun (k - p) τ) =
        ∫ τ in (0 : ℝ)..1, τ ^ p * bernoulliFun (k - p) τ := by
      intro j hj
      have hjp : j ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      by_cases hjr : j < r
      · have hfix : ∀ τ : ℝ, Polynomial.legendreProj r (fun σ ↦ σ ^ j) τ = τ ^ j := fun τ ↦ by
          have hdeg : (Polynomial.X ^ j : Polynomial ℝ).degree < (r : WithBot ℕ) := by
            rw [Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.mpr hjr
          simpa using Polynomial.legendreProj_eval_eq_of_degree_lt hdeg τ
        simp_rw [hfix]
        refine intervalIntegral.integral_congr fun τ _ ↦ ?_
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hjp]
      · have hkj : k - j < r := by omega
        have hdeg_q : (Polynomial.X ^ (p - j) *
            (Polynomial.bernoulli (k - p)).map (algebraMap ℚ ℝ)).degree < (r : WithBot ℕ) := by
          have hdb : ((Polynomial.bernoulli (k - p)).map (algebraMap ℚ ℝ)).degree ≤
              ((k - p : ℕ) : WithBot ℕ) := by
            refine (Polynomial.degree_map_le (f := algebraMap ℚ ℝ)).trans ?_
            have hnat : (Polynomial.bernoulli (k - p)).natDegree ≤ k - p := by
              rw [Polynomial.bernoulli]
              exact (Polynomial.natDegree_sum_le _ _).trans <| Finset.sup_le fun i _ ↦
                (Polynomial.natDegree_monomial_le _).trans (Nat.sub_le _ _)
            exact Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hnat)
          have hmul_deg := Polynomial.degree_mul_le (Polynomial.X ^ (p - j) : Polynomial ℝ)
            ((Polynomial.bernoulli (k - p)).map (algebraMap ℚ ℝ))
          rw [Polynomial.degree_X_pow] at hmul_deg
          refine hmul_deg.trans_lt ?_
          have hle : ((p - j : ℕ) : WithBot ℕ) +
              ((Polynomial.bernoulli (k - p)).map (algebraMap ℚ ℝ)).degree ≤
              ((p - j : ℕ) : WithBot ℕ) + ((k - p : ℕ) : WithBot ℕ) :=
            add_le_add_right hdb _
          refine hle.trans_lt ?_
          have hadd : ((p - j : ℕ) : WithBot ℕ) + ((k - p : ℕ) : WithBot ℕ) =
              (((p - j) + (k - p) : ℕ) : WithBot ℕ) := rfl
          rw [hadd]
          exact WithBot.coe_lt_coe.mpr (by omega : p - j + (k - p) < r)
        have hfix_q : ∀ τ : ℝ, Polynomial.legendreProj r
            (fun σ ↦ σ ^ (p - j) * bernoulliFun (k - p) σ) τ =
            τ ^ (p - j) * bernoulliFun (k - p) τ := fun τ ↦ by
          have h := Polynomial.legendreProj_eval_eq_of_degree_lt hdeg_q τ
          simpa [bernoulliFun, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] using h
        have hint_q : IntervalIntegrable (fun τ : ℝ ↦ τ ^ (p - j) * bernoulliFun (k - p) τ)
            volume 0 1 :=
          ((continuous_pow (p - j)).mul (continuous_bernoulliFun (k - p))).intervalIntegrable 0 1
        rw [integral_legendreProj_mul r ((continuous_pow j).intervalIntegrable 0 1) hint_q]
        simp_rw [hfix_q]
        refine intervalIntegral.integral_congr fun τ _ ↦ ?_
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hjp]
    have hexpand : ∀ τ : ℝ,
        ∫ σ in (0 : ℝ)..1,
          legendreKernel r σ τ * ((σ - τ) ^ p / (p ! : ℝ)) *
            (bernoulliFun (k - p) τ / ((k - p)! : ℝ)) =
        (1 / ((p ! : ℝ) * ((k - p)! : ℝ))) *
          ∑ j ∈ Finset.range (p + 1),
            (p.choose j : ℝ) * (-1 : ℝ) ^ (p - j) *
              (Polynomial.legendreProj r (fun σ ↦ σ ^ j) τ *
                (τ ^ (p - j) * bernoulliFun (k - p) τ)) := by
      intro τ
      have hbin : ∀ σ : ℝ,
          legendreKernel r σ τ * ((σ - τ) ^ p / (p ! : ℝ)) *
            (bernoulliFun (k - p) τ / ((k - p)! : ℝ)) =
          ∑ j ∈ Finset.range (p + 1),
            ((1 / ((p ! : ℝ) * ((k - p)! : ℝ))) * ((p.choose j : ℝ) * (-1 : ℝ) ^ (p - j)) *
              (τ ^ (p - j) * bernoulliFun (k - p) τ)) *
              (legendreKernel r σ τ * σ ^ j) := fun σ ↦ by
        rw [sub_eq_add_neg, add_pow, Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [neg_pow]; ring
      simp_rw [hbin]
      have hint_j : ∀ j ∈ Finset.range (p + 1), IntervalIntegrable
          (fun σ ↦ ((1 / ((p ! : ℝ) * ((k - p)! : ℝ))) * ((p.choose j : ℝ) * (-1 : ℝ) ^ (p - j)) *
            (τ ^ (p - j) * bernoulliFun (k - p) τ)) *
            (legendreKernel r σ τ * σ ^ j)) volume 0 1 := fun j _ ↦
        (continuous_const.mul (((continuous_legendreKernel r).comp
          (continuous_id.prodMk continuous_const)).mul (continuous_pow j))).intervalIntegrable 0 1
      rw [intervalIntegral.integral_finsetSum hint_j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [intervalIntegral.integral_const_mul,
        ← legendreProj_eq_integral_kernel r ((continuous_pow j).intervalIntegrable 0 1) τ]
      ring
    simp_rw [hexpand]
    have hint_outer : ∀ j ∈ Finset.range (p + 1), IntervalIntegrable
        (fun τ ↦ (p.choose j : ℝ) * (-1 : ℝ) ^ (p - j) *
          (Polynomial.legendreProj r (fun σ ↦ σ ^ j) τ *
            (τ ^ (p - j) * bernoulliFun (k - p) τ))) volume 0 1 := fun j _ ↦
      (continuous_const.mul ((Polynomial.continuous_legendreProj r _).mul
        ((continuous_pow (p - j)).mul (continuous_bernoulliFun (k - p))))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hint_outer]
    have hsum_eq :
        ∑ j ∈ Finset.range (p + 1),
          ∫ τ in (0 : ℝ)..1,
            (p.choose j : ℝ) * (-1 : ℝ) ^ (p - j) *
              (Polynomial.legendreProj r (fun σ ↦ σ ^ j) τ *
                (τ ^ (p - j) * bernoulliFun (k - p) τ)) =
        (∑ j ∈ Finset.range (p + 1), (p.choose j : ℝ) * (-1 : ℝ) ^ (p - j)) *
          (∫ τ in (0 : ℝ)..1, τ ^ p * bernoulliFun (k - p) τ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [intervalIntegral.integral_const_mul, hsum_term j hj]
    have hbinom_zero : ∑ j ∈ Finset.range (p + 1), (p.choose j : ℝ) * (-1 : ℝ) ^ (p - j) = 0 := by
      have h := add_pow (1 : ℝ) (-1 : ℝ) p
      rw [add_neg_cancel, zero_pow (by omega : p ≠ 0)] at h
      rw [h]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [one_pow, one_mul, mul_comm]
    rw [hsum_eq, hbinom_zero, zero_mul, mul_zero]

/-! ### 2. All-Orders Shifted Euler–Maclaurin Formula on Grid Subintervals -/

private lemma periodicBernoulli_sub_eq_left (m : ℕ) {τ t : ℝ} (hτ : τ ∈ unitIcc)
    (ht : t ∈ Set.Ioo (0 : ℝ) τ) :
    Asymptotics.periodicBernoulli m (t - τ) = bernoulliFun m (t - τ + 1) := by
  have hmem : t - τ ∈ Set.Ico ((-1 : ℤ) : ℝ) ((-1 : ℤ) + 1) := by
    push_cast; exact ⟨by linarith [ht.1, hτ.2], by linarith [ht.2]⟩
  rw [Asymptotics.periodicBernoulli_eq_of_mem_Ico m hmem]
  push_cast; ring_nf

private lemma periodicBernoulli_sub_eq_right (m : ℕ) {τ t : ℝ} (hτ : τ ∈ unitIcc)
    (ht : t ∈ Set.Ioo τ 1) :
    Asymptotics.periodicBernoulli m (t - τ) = bernoulliFun m (t - τ) := by
  have hmem : t - τ ∈ Set.Ico ((0 : ℤ) : ℝ) ((0 : ℤ) + 1) := by
    push_cast; exact ⟨by linarith [ht.1], by linarith [ht.2, hτ.1]⟩
  rw [Asymptotics.periodicBernoulli_eq_of_mem_Ico m hmem]
  push_cast; ring_nf

private lemma intervalIntegrable_periodicBernoulli_sub_mul (m : ℕ) {τ : ℝ} (hτ : τ ∈ unitIcc)
    {g : ℝ → ℝ} (hg : ContinuousOn g unitIcc) :
    IntervalIntegrable (fun t ↦ Asymptotics.periodicBernoulli m (t - τ) * g t) volume 0 1 := by
  have hL : IntervalIntegrable (fun t ↦ Asymptotics.periodicBernoulli m (t - τ) * g t)
      volume 0 τ := by
    have hcont : ContinuousOn (fun t ↦ bernoulliFun m (t - τ + 1) * g t) (Set.Icc 0 τ) :=
      ((continuous_bernoulliFun m).comp
        ((continuous_id.sub continuous_const).add continuous_const)).continuousOn.mul
        (hg.mono (Icc_subset_Icc_right hτ.2))
    refine (hcont.intervalIntegrable_of_Icc hτ.1).congr_ae ?_
    rw [uIoc_of_le hτ.1, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
    rw [periodicBernoulli_sub_eq_left m hτ ht]
  have hR : IntervalIntegrable (fun t ↦ Asymptotics.periodicBernoulli m (t - τ) * g t)
      volume τ 1 := by
    have hcont : ContinuousOn (fun t ↦ bernoulliFun m (t - τ) * g t) (Set.Icc τ 1) :=
      ((continuous_bernoulliFun m).comp (continuous_id.sub continuous_const)).continuousOn.mul
        (hg.mono (Icc_subset_Icc_left hτ.1))
    refine (hcont.intervalIntegrable_of_Icc hτ.2).congr_ae ?_
    rw [uIoc_of_le hτ.2, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
    rw [periodicBernoulli_sub_eq_right m hτ ht]
  exact hL.trans hR

private lemma shifted_em_unit_step_zero {f f' : ℝ → ℝ} {τ : ℝ} (hτ : τ ∈ unitIcc)
    (hf_cont : ContinuousOn f unitIcc)
    (hf_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' unitIcc) :
    f τ - (∫ t in (0 : ℝ)..1, f t) - bernoulliFun 1 τ * (f 1 - f 0) =
      ∫ t in (0 : ℝ)..1, Asymptotics.periodicBernoulli 1 (t - τ) * f' t := by
  have h1 : ∀ a b c : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      (∫ t in a..b, f t) + (∫ t in a..b, (t - c) * f' t) =
        (b - c) * f b - (a - c) * f a := by
    intro a b c ha0 hab hb1
    have hsub : Set.Icc a b ⊆ unitIcc := Icc_subset_Icc ha0 hb1
    have hsub_oo : Set.Ioo a b ⊆ Set.Ioo (0 : ℝ) 1 := Ioo_subset_Ioo ha0 hb1
    have hint1 : IntervalIntegrable f volume a b :=
      (hf_cont.mono hsub).intervalIntegrable_of_Icc hab
    have hint2 : IntervalIntegrable (fun t ↦ (t - c) * f' t) volume a b :=
      ((continuousOn_id.sub continuousOn_const).mul (hf'_cont.mono hsub)).intervalIntegrable_of_Icc
        hab
    have hprod_cont : ContinuousOn (fun t ↦ (t - c) * f t) (Set.Icc a b) :=
      (continuousOn_id.sub continuousOn_const).mul (hf_cont.mono hsub)
    have hprod_deriv : ∀ t ∈ Set.Ioo a b,
        HasDerivAt (fun y ↦ (y - c) * f y) (f t + (t - c) * f' t) t := fun t ht ↦ by
      have hd1 : HasDerivAt (fun y : ℝ ↦ y - c) 1 t := (hasDerivAt_id' t).sub_const c
      simpa only [one_mul] using hd1.fun_mul (hf_deriv t (hsub_oo ht))
    rw [← integral_add hint1 hint2]
    exact integral_eq_sub_of_hasDerivAt_of_le hab hprod_cont hprod_deriv (hint1.add hint2)
  have hL := h1 0 τ (bernoulliFun 1 τ) le_rfl hτ.1 hτ.2
  have hR := h1 τ 1 (1 + bernoulliFun 1 τ) hτ.1 hτ.2 le_rfl
  have hint_0τ : IntervalIntegrable f volume 0 τ :=
    (hf_cont.mono (Icc_subset_Icc_right hτ.2)).intervalIntegrable_of_Icc hτ.1
  have hint_τ1 : IntervalIntegrable f volume τ 1 :=
    (hf_cont.mono (Icc_subset_Icc_left hτ.1)).intervalIntegrable_of_Icc hτ.2
  have hsum_f : (∫ t in (0 : ℝ)..τ, f t) + (∫ t in τ..1, f t) = ∫ t in (0 : ℝ)..1, f t :=
    integral_add_adjacent_intervals hint_0τ hint_τ1
  have hi_pb := intervalIntegrable_periodicBernoulli_sub_mul 1 hτ hf'_cont
  have hi_pb_L : IntervalIntegrable (fun t ↦ Asymptotics.periodicBernoulli 1 (t - τ) * f' t)
      volume 0 τ :=
    hi_pb.mono_set (by
      rw [uIcc_of_le hτ.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hτ.2)
  have hi_pb_R : IntervalIntegrable (fun t ↦ Asymptotics.periodicBernoulli 1 (t - τ) * f' t)
      volume τ 1 :=
    hi_pb.mono_set (by
      rw [uIcc_of_le hτ.2, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left hτ.1)
  have hL_pb : ∫ t in (0 : ℝ)..τ, Asymptotics.periodicBernoulli 1 (t - τ) * f' t =
      ∫ t in (0 : ℝ)..τ, (t - bernoulliFun 1 τ) * f' t :=
    intervalIntegral.integral_congr_Ioo_of_le hτ.1 fun t ht ↦ by
      rw [periodicBernoulli_sub_eq_left 1 hτ ht, bernoulliFun_one, bernoulliFun_one]; ring
  have hR_pb : ∫ t in τ..1, Asymptotics.periodicBernoulli 1 (t - τ) * f' t =
      ∫ t in τ..1, (t - (1 + bernoulliFun 1 τ)) * f' t :=
    intervalIntegral.integral_congr_Ioo_of_le hτ.2 fun t ht ↦ by
      rw [periodicBernoulli_sub_eq_right 1 hτ ht, bernoulliFun_one, bernoulliFun_one]; ring
  rw [← integral_add_adjacent_intervals hi_pb_L hi_pb_R, hL_pb, hR_pb]
  linarith

/-- Higher-order integration-by-parts step for shifted periodic Bernoulli kernels ($k \ge 1$):
for $\tau \in [0, 1]$ and $f \in C^1([0, 1])$,
$(-1)^{k+1} \frac{B_{k+1}(\tau)}{(k+1)!} (f(1) - f(0)) =
\frac{1}{k!} \int_0^1 \tilde{B}_k(t - \tau) f(t)\,dt +
\frac{1}{(k+1)!} \int_0^1 \tilde{B}_{k+1}(t - \tau) f'(t)\,dt$. -/
private lemma shifted_em_unit_step_succ {k : ℕ} (hk : 1 ≤ k) {f f' : ℝ → ℝ} {τ : ℝ}
    (hτ : τ ∈ unitIcc) (hf_cont : ContinuousOn f unitIcc)
    (hf_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' unitIcc) :
    ((-1 : ℝ) ^ (k + 1) * bernoulliFun (k + 1) τ / ((k + 1)! : ℝ)) * (f 1 - f 0) =
      (1 / (k ! : ℝ)) * (∫ t in (0 : ℝ)..1, Asymptotics.periodicBernoulli k (t - τ) * f t) +
      (1 / ((k + 1)! : ℝ)) *
        (∫ t in (0 : ℝ)..1, Asymptotics.periodicBernoulli (k + 1) (t - τ) * f' t) := by
  have hfac_k : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfac_k1 : ((k + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
  have hpiece : ∀ a b s : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      (1 / (k ! : ℝ)) * (∫ t in a..b, bernoulliFun k (t - s) * f t) +
      (1 / ((k + 1)! : ℝ)) * (∫ t in a..b, bernoulliFun (k + 1) (t - s) * f' t) =
      (bernoulliFun (k + 1) (b - s) * f b - bernoulliFun (k + 1) (a - s) * f a) /
        ((k + 1)! : ℝ) := by
    intro a b s ha0 hab hb1
    have hsub : Set.Icc a b ⊆ unitIcc := Icc_subset_Icc ha0 hb1
    have hsub_oo : Set.Ioo a b ⊆ Set.Ioo (0 : ℝ) 1 := Ioo_subset_Ioo ha0 hb1
    have h1_int : IntervalIntegrable
        (fun t ↦ (1 / (k ! : ℝ)) * (bernoulliFun k (t - s) * f t)) volume a b :=
      (continuousOn_const.mul (((continuous_bernoulliFun k).comp
        (continuous_id.sub continuous_const)).continuousOn.mul
          (hf_cont.mono hsub))).intervalIntegrable_of_Icc hab
    have h2_int : IntervalIntegrable
        (fun t ↦ (1 / ((k + 1)! : ℝ)) * (bernoulliFun (k + 1) (t - s) * f' t)) volume a b :=
      (continuousOn_const.mul (((continuous_bernoulliFun (k + 1)).comp
        (continuous_id.sub continuous_const)).continuousOn.mul
          (hf'_cont.mono hsub))).intervalIntegrable_of_Icc hab
    have hprod_cont : ContinuousOn
        (fun t ↦ bernoulliFun (k + 1) (t - s) / ((k + 1)! : ℝ) * f t) (Set.Icc a b) :=
      ((((continuous_bernoulliFun (k + 1)).comp
        (continuous_id.sub continuous_const)).div_const _).continuousOn).mul (hf_cont.mono hsub)
    have hprod_deriv : ∀ t ∈ Set.Ioo a b,
        HasDerivAt (fun y ↦ bernoulliFun (k + 1) (y - s) / ((k + 1)! : ℝ) * f y)
          ((1 / (k ! : ℝ)) * (bernoulliFun k (t - s) * f t) +
            (1 / ((k + 1)! : ℝ)) * (bernoulliFun (k + 1) (t - s) * f' t)) t := by
      intro t ht
      have hbp : HasDerivAt (fun y : ℝ ↦ bernoulliFun (k + 1) (y - s) / ((k + 1)! : ℝ))
          ((((k + 1 : ℕ) : ℝ) * bernoulliFun k (t - s)) / ((k + 1)! : ℝ)) t := by
        simpa only [Function.comp_def, id_eq, mul_one, Nat.add_sub_cancel] using
          ((hasDerivAt_bernoulliFun (k + 1) (t - s)).comp t
            ((hasDerivAt_id t).sub_const s)).div_const ((k + 1)! : ℝ)
      convert hbp.mul (hf_deriv t (hsub_oo ht)) using 1
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    have hftc := integral_eq_sub_of_hasDerivAt_of_le hab hprod_cont hprod_deriv (h1_int.add h2_int)
    rw [integral_add h1_int h2_int, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hftc
    rw [hftc]; ring
  have hL := hpiece 0 τ (τ - 1) le_rfl hτ.1 hτ.2
  have hR := hpiece τ 1 τ hτ.1 hτ.2 le_rfl
  have hend_eq : bernoulliFun (k + 1) 1 = bernoulliFun (k + 1) 0 :=
    bernoulliFun_endpoints_eq_of_ne_one (by omega : k + 1 ≠ 1)
  have hhi_k := intervalIntegrable_periodicBernoulli_sub_mul k hτ hf_cont
  have hhi_k1 := intervalIntegrable_periodicBernoulli_sub_mul (k + 1) hτ hf'_cont
  have hsplit_k : ∫ t in (0 : ℝ)..1, Asymptotics.periodicBernoulli k (t - τ) * f t =
      (∫ t in (0 : ℝ)..τ, bernoulliFun k (t - (τ - 1)) * f t) +
      (∫ t in τ..1, bernoulliFun k (t - τ) * f t) := by
    have hLk := hhi_k.mono_set (by
      rw [uIcc_of_le hτ.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hτ.2)
    have hRk := hhi_k.mono_set (by
      rw [uIcc_of_le hτ.2, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left hτ.1)
    rw [← integral_add_adjacent_intervals hLk hRk]
    congr 1
    · exact intervalIntegral.integral_congr_Ioo_of_le hτ.1 fun t ht ↦ by
        rw [periodicBernoulli_sub_eq_left k hτ ht, show t - τ + 1 = t - (τ - 1) by ring]
    · exact intervalIntegral.integral_congr_Ioo_of_le hτ.2 fun t ht ↦ by
        rw [periodicBernoulli_sub_eq_right k hτ ht]
  have hsplit_k1 : ∫ t in (0 : ℝ)..1, Asymptotics.periodicBernoulli (k + 1) (t - τ) * f' t =
      (∫ t in (0 : ℝ)..τ, bernoulliFun (k + 1) (t - (τ - 1)) * f' t) +
      (∫ t in τ..1, bernoulliFun (k + 1) (t - τ) * f' t) := by
    have hLk := hhi_k1.mono_set (by
      rw [uIcc_of_le hτ.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hτ.2)
    have hRk := hhi_k1.mono_set (by
      rw [uIcc_of_le hτ.2, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left hτ.1)
    rw [← integral_add_adjacent_intervals hLk hRk]
    congr 1
    · exact intervalIntegral.integral_congr_Ioo_of_le hτ.1 fun t ht ↦ by
        rw [periodicBernoulli_sub_eq_left (k + 1) hτ ht, show t - τ + 1 = t - (τ - 1) by ring]
    · exact intervalIntegral.integral_congr_Ioo_of_le hτ.2 fun t ht ↦ by
        rw [periodicBernoulli_sub_eq_right (k + 1) hτ ht]
  rw [hsplit_k, hsplit_k1]
  have hτ_sub : τ - (τ - 1) = 1 := by ring
  have h0_sub : (0 : ℝ) - (τ - 1) = 1 - τ := by ring
  rw [hτ_sub, h0_sub, hend_eq, bernoulliFun_eval_one_sub] at hL
  rw [sub_self, bernoulliFun_eval_one_sub] at hR
  linear_combination -hL - hR

/-- **Unit-interval all-orders shifted Euler–Maclaurin formula** for a derivative chain
$D : \mathbb{N} \to \mathbb{R} \to \mathbb{R}$ of order $m \ge 1$ on $[0, 1]$ and shift
$\tau \in [0, 1]$:
$$D_0(\tau) = \int_0^1 D_0(t)\,dt +
  \sum_{k=1}^{m} \frac{B_k(\tau)}{k!} \bigl(D_{k-1}(1) - D_{k-1}(0)\bigr) +
  \frac{(-1)^{m+1}}{m!} \int_0^1 \tilde{B}_m(t - \tau) D_m(t)\,dt.$$ -/
theorem shiftedEulerMaclaurin_unit_derivChain {D : ℕ → ℝ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    {τ : ℝ} (hτ : τ ∈ unitIcc)
    (hcont : ∀ k ≤ m, ContinuousOn (D k) unitIcc)
    (hderiv : ∀ k < m, ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (D k) (D (k + 1) t) t) :
    D 0 τ =
      (∫ t in (0 : ℝ)..1, D 0 t) +
      (∑ k ∈ Finset.Icc 1 m, (bernoulliFun k τ / (k ! : ℝ)) * (D (k - 1) 1 - D (k - 1) 0)) +
      ((-1 : ℝ) ^ (m + 1) / (m ! : ℝ)) *
        ∫ t in (0 : ℝ)..1, Asymptotics.periodicBernoulli m (t - τ) * D m t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction d with
  | zero =>
    have h0 := shifted_em_unit_step_zero hτ (hcont 0 (by omega)) (hderiv 0 (by omega))
      (hcont 1 (by omega))
    simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.factorial_one,
      Nat.cast_one, div_one, Nat.sub_self, show (-1 : ℝ) ^ (1 + 1) = 1 by norm_num, one_mul]
    linarith
  | succ j ih =>
    have hprev := ih (Nat.le_add_left 1 j) (fun k hk ↦ hcont k (by omega))
      (fun k hk t ht ↦ hderiv k (by omega) t ht)
    have hstep := shifted_em_unit_step_succ (k := j + 1) (by omega) hτ
      (hcont (j + 1) (by omega)) (hderiv (j + 1) (by omega)) (hcont (j + 2) (by omega))
    have hIcc : Finset.Icc 1 (j + 2) = insert (j + 2) (Finset.Icc 1 (j + 1)) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [show j + 1 + 1 = j + 2 by omega] at hstep ⊢
    rw [hIcc, Finset.sum_insert (by simp)]
    have hmul := congrArg (fun z : ℝ ↦ (-1 : ℝ) ^ (j + 2) * z) hstep
    have hsq : (-1 : ℝ) ^ (j + 2) * (-1 : ℝ) ^ (j + 2) = 1 := by rw [← mul_pow]; norm_num
    have hsign : (-1 : ℝ) ^ (j + 2 + 1) = -((-1 : ℝ) ^ (j + 2)) := by rw [pow_succ]; ring
    have hlhs : (-1 : ℝ) ^ (j + 2) *
        (((-1 : ℝ) ^ (j + 2) * bernoulliFun (j + 2) τ / ((j + 2)! : ℝ)) *
          (D (j + 1) 1 - D (j + 1) 0)) =
        (bernoulliFun (j + 2) τ / ((j + 2)! : ℝ)) * (D (j + 2 - 1) 1 - D (j + 2 - 1) 0) := by
      rw [show j + 2 - 1 = j + 1 by omega]
      calc (-1 : ℝ) ^ (j + 2) *
            (((-1 : ℝ) ^ (j + 2) * bernoulliFun (j + 2) τ / ((j + 2)! : ℝ)) *
              (D (j + 1) 1 - D (j + 1) 0))
          = ((-1 : ℝ) ^ (j + 2) * (-1 : ℝ) ^ (j + 2)) *
            ((bernoulliFun (j + 2) τ / ((j + 2)! : ℝ)) * (D (j + 1) 1 - D (j + 1) 0)) := by ring
        _ = (bernoulliFun (j + 2) τ / ((j + 2)! : ℝ)) * (D (j + 1) 1 - D (j + 1) 0) := by
            rw [hsq, one_mul]
    rw [hlhs] at hmul
    rw [hsign, neg_div]
    have h1 : (-1 : ℝ) ^ (j + 2) *
        ((1 / ((j + 1)! : ℝ)) *
          (∫ t in (0 : ℝ)..1, Asymptotics.periodicBernoulli (j + 1) (t - τ) * D (j + 1) t) +
        (1 / ((j + 2)! : ℝ)) *
          (∫ t in (0 : ℝ)..1, Asymptotics.periodicBernoulli (j + 2) (t - τ) * D (j + 2) t)) =
        ((-1 : ℝ) ^ (j + 2) / ((j + 1)! : ℝ)) *
          (∫ t in (0 : ℝ)..1, Asymptotics.periodicBernoulli (j + 1) (t - τ) * D (j + 1) t) +
        ((-1 : ℝ) ^ (j + 2) / ((j + 2)! : ℝ)) *
          (∫ t in (0 : ℝ)..1, Asymptotics.periodicBernoulli (j + 2) (t - τ) * D (j + 2) t) := by
      ring
    rw [h1] at hmul
    linarith

/-- Helper: interior differentiability of `iteratedDerivWithin k u (Icc a b)` for
`ContDiffOn ℝ m u (Icc a b)` when `k < m`. -/
private lemma hasDerivAt_iteratedDerivWithin_Ioo {u : ℝ → ℝ} {a b : ℝ} (hab : a < b) {m k : ℕ}
    (hkm : k < m) (hu : ContDiffOn ℝ m u (Set.Icc a b)) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    HasDerivAt (iteratedDerivWithin k u (Set.Icc a b))
      (iteratedDerivWithin (k + 1) u (Set.Icc a b) x) x := by
  have hd : DifferentiableWithinAt ℝ (iteratedDerivWithin k u (Set.Icc a b)) (Set.Icc a b) x :=
    hu.differentiableOn_iteratedDerivWithin (by exact_mod_cast hkm) (uniqueDiffOn_Icc hab) x
      ⟨hx.1.le, hx.2.le⟩
  have hda : DifferentiableAt ℝ (iteratedDerivWithin k u (Set.Icc a b)) x :=
    hd.differentiableAt (Icc_mem_nhds hx.1 hx.2)
  rw [iteratedDerivWithin_succ, derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
  exact hda.hasDerivAt

/-- **All-orders shifted Euler–Maclaurin formula on a grid subinterval `[k₁/n, k₂/n]`**:
for $m \ge 1$, $n \ge 1$, $k_1 \le k_2 \le n$, $\tau \in [0, 1]$, and
$u \in C^m([k_1/n, k_2/n])$,
$$h \sum_{j = k_1}^{k_2 - 1} u\Bigl(\frac{j + \tau}{n}\Bigr) =
  \int_{k_1/n}^{k_2/n} u(t)\,dt +
  \sum_{k=1}^{m} \frac{B_k(\tau)}{k!} \bigl(u^{(k-1)}(k_2/n) - u^{(k-1)}(k_1/n)\bigr) h^k +
  \frac{(-1)^{m+1} h^m}{m!} \int_{k_1/n}^{k_2/n} \tilde{B}_m(n t - \tau) u^{(m)}(t)\,dt.$$ -/
theorem shiftedEulerMaclaurin_range {u : ℝ → ℝ} {m n k₁ k₂ : ℕ} (hm : 1 ≤ m) (hn : 0 < n)
    (hk12 : k₁ ≤ k₂) {τ : ℝ} (hτ : τ ∈ unitIcc)
    (hu : ContDiffOn ℝ m u (Set.Icc (gridPt n k₁) (gridPt n k₂))) :
    gridStep n * (∑ j ∈ Finset.Ico k₁ k₂, u (cellMap n j τ)) =
      (∫ t in gridPt n k₁..gridPt n k₂, u t) +
      (∑ k ∈ Finset.Icc 1 m,
        (bernoulliFun k τ / (k ! : ℝ)) *
          (iteratedDerivWithin (k - 1) u (Set.Icc (gridPt n k₁) (gridPt n k₂)) (gridPt n k₂) -
            iteratedDerivWithin (k - 1) u (Set.Icc (gridPt n k₁) (gridPt n k₂)) (gridPt n k₁)) *
          (gridStep n) ^ k) +
      ((-1 : ℝ) ^ (m + 1) * (gridStep n) ^ m / (m ! : ℝ)) *
        ∫ t in gridPt n k₁..gridPt n k₂,
          Asymptotics.periodicBernoulli m ((n : ℝ) * t - τ) *
            iteratedDerivWithin m u (Set.Icc (gridPt n k₁) (gridPt n k₂)) t := by
  rcases hk12.eq_or_lt with rfl | hk_lt
  · simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hlt_ab : gridPt n k₁ < gridPt n k₂ := by
    rw [gridPt_def, gridPt_def]
    exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hk_lt) hn_pos
  have hcell_sub : ∀ j ∈ Finset.Ico k₁ k₂,
      cellIcc n j ⊆ Set.Icc (gridPt n k₁) (gridPt n k₂) := fun j hj ↦ by
    rw [Finset.mem_Ico] at hj
    exact Icc_subset_Icc (gridPt_mono n hj.1) (gridPt_mono n (Nat.succ_le_of_lt hj.2))
  have hcell_id : ∀ j ∈ Finset.Ico k₁ k₂,
      gridStep n * u (cellMap n j τ) =
        (∫ t in gridPt n j..gridPt n (j + 1), u t) +
        (∑ k ∈ Finset.Icc 1 m,
          (bernoulliFun k τ / (k ! : ℝ)) *
            (iteratedDerivWithin (k - 1) u (Set.Icc (gridPt n k₁) (gridPt n k₂))
                (gridPt n (j + 1)) -
              iteratedDerivWithin (k - 1) u (Set.Icc (gridPt n k₁) (gridPt n k₂))
                (gridPt n j)) *
            (gridStep n) ^ k) +
        ((-1 : ℝ) ^ (m + 1) * (gridStep n) ^ m / (m ! : ℝ)) *
          ∫ t in gridPt n j..gridPt n (j + 1),
            Asymptotics.periodicBernoulli m ((n : ℝ) * t - τ) *
              iteratedDerivWithin m u (Set.Icc (gridPt n k₁) (gridPt n k₂)) t := by
    intro j hj
    have hsub := hcell_sub j hj
    let D : ℕ → ℝ → ℝ := fun k x ↦
      (gridStep n) ^ k *
        iteratedDerivWithin k u (Set.Icc (gridPt n k₁) (gridPt n k₂)) (cellMap n j x)
    have haff_cont : Continuous (cellMap n j) :=
      (continuous_const.add continuous_id).div_const (n : ℝ)
    have hD_cont : ∀ k ≤ m, ContinuousOn (D k) unitIcc := fun k hk ↦
      continuousOn_const.mul ((hu.continuousOn_iteratedDerivWithin (by exact_mod_cast hk)
        (uniqueDiffOn_Icc hlt_ab)).comp haff_cont.continuousOn fun _ hx ↦
          hsub (cellMap_mem_cellIcc hn hx))
    have hD_deriv : ∀ k < m, ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (D k) (D (k + 1) x) x := by
      intro k hk x hx
      have hx_oo : cellMap n j x ∈ Set.Ioo (gridPt n k₁) (gridPt n k₂) := by
        rw [Finset.mem_Ico] at hj
        rw [Set.mem_Ioo, cellMap_def, gridPt_def, gridPt_def]
        exact ⟨div_lt_div_of_pos_right (by
            have : (k₁ : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj.1; linarith [hx.1]) hn_pos,
          div_lt_div_of_pos_right (by
            have : (j : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj.2
            linarith [hx.2]) hn_pos⟩
      have haff_d : HasDerivAt (cellMap n j) (gridStep n) x := by
        have h1 : HasDerivAt (fun v : ℝ ↦ ((j : ℝ) + v) / (n : ℝ)) (1 / (n : ℝ)) x := by
          simpa using ((hasDerivAt_id x).const_add (j : ℝ)).div_const (n : ℝ)
        exact h1
      have hud := hasDerivAt_iteratedDerivWithin_Ioo hlt_ab hk hu hx_oo
      have hcomp : HasDerivAt (D k)
          ((gridStep n) ^ k *
            (iteratedDerivWithin (k + 1) u (Set.Icc (gridPt n k₁) (gridPt n k₂)) (cellMap n j x) *
              gridStep n)) x :=
        (hud.comp x haff_d).const_mul ((gridStep n) ^ k)
      have hval : (gridStep n) ^ k *
          (iteratedDerivWithin (k + 1) u (Set.Icc (gridPt n k₁) (gridPt n k₂)) (cellMap n j x) *
            gridStep n) = D (k + 1) x := by
        dsimp only [D]; rw [pow_succ]; ring
      rwa [hval] at hcomp
    have hunit := shiftedEulerMaclaurin_unit_derivChain hm hτ hD_cont hD_deriv
    have hmul := congrArg (gridStep n * ·) hunit
    have hD0 : ∀ x, D 0 x = u (cellMap n j x) := fun x ↦ by
      simp [D, iteratedDerivWithin_zero]
    have hcm0 : cellMap n j 0 = gridPt n j := by simp [cellMap_def, gridPt_def]
    have hcm1 : cellMap n j 1 = gridPt n (j + 1) := by simp [cellMap_def, gridPt_def]
    have hint_u : gridStep n * ∫ x in (0 : ℝ)..1, D 0 x =
        ∫ t in gridPt n j..gridPt n (j + 1), u t := by
      simp_rw [hD0]; exact (integral_cell_eq_scaled hn u).symm
    have hint_rem : gridStep n *
        (((-1 : ℝ) ^ (m + 1) / (m ! : ℝ)) *
          ∫ x in (0 : ℝ)..1, Asymptotics.periodicBernoulli m (x - τ) * D m x) =
        ((-1 : ℝ) ^ (m + 1) * (gridStep n) ^ m / (m ! : ℝ)) *
          ∫ t in gridPt n j..gridPt n (j + 1),
            Asymptotics.periodicBernoulli m ((n : ℝ) * t - τ) *
              iteratedDerivWithin m u (Set.Icc (gridPt n k₁) (gridPt n k₂)) t := by
      have hpull : ∫ x in (0 : ℝ)..1, Asymptotics.periodicBernoulli m (x - τ) * D m x =
          (gridStep n) ^ m * ∫ x in (0 : ℝ)..1,
            Asymptotics.periodicBernoulli m ((n : ℝ) * cellMap n j x - τ) *
              iteratedDerivWithin m u (Set.Icc (gridPt n k₁) (gridPt n k₂)) (cellMap n j x) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        have hshift : (n : ℝ) * cellMap n j x - τ = (x - τ) + ((j : ℤ) : ℝ) := by
          rw [cellMap_def, mul_div_cancel₀ _ hn0]; push_cast; ring
        rw [hshift, Asymptotics.periodicBernoulli_add_intCast]
        dsimp only [D]; ring
      rw [hpull, integral_cell_eq_scaled hn (fun t ↦
        Asymptotics.periodicBernoulli m ((n : ℝ) * t - τ) *
          iteratedDerivWithin m u (Set.Icc (gridPt n k₁) (gridPt n k₂)) t)]
      ring
    have hsum_bd : gridStep n *
        (∑ k ∈ Finset.Icc 1 m, (bernoulliFun k τ / (k ! : ℝ)) * (D (k - 1) 1 - D (k - 1) 0)) =
        ∑ k ∈ Finset.Icc 1 m,
          (bernoulliFun k τ / (k ! : ℝ)) *
            (iteratedDerivWithin (k - 1) u (Set.Icc (gridPt n k₁) (gridPt n k₂))
                (gridPt n (j + 1)) -
              iteratedDerivWithin (k - 1) u (Set.Icc (gridPt n k₁) (gridPt n k₂))
                (gridPt n j)) *
            (gridStep n) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      dsimp only [D]; rw [hcm0, hcm1]
      have hpow : gridStep n * (gridStep n) ^ (k - 1) = (gridStep n) ^ k := by
        rw [← pow_succ', Nat.sub_add_cancel hk1]
      calc gridStep n * ((bernoulliFun k τ / (k ! : ℝ)) *
            ((gridStep n) ^ (k - 1) *
                iteratedDerivWithin (k - 1) u (Set.Icc (gridPt n k₁) (gridPt n k₂))
                  (gridPt n (j + 1)) -
              (gridStep n) ^ (k - 1) *
                iteratedDerivWithin (k - 1) u (Set.Icc (gridPt n k₁) (gridPt n k₂))
                  (gridPt n j)))
          = (bernoulliFun k τ / (k ! : ℝ)) *
            (iteratedDerivWithin (k - 1) u (Set.Icc (gridPt n k₁) (gridPt n k₂))
                (gridPt n (j + 1)) -
              iteratedDerivWithin (k - 1) u (Set.Icc (gridPt n k₁) (gridPt n k₂))
                (gridPt n j)) *
            (gridStep n * (gridStep n) ^ (k - 1)) := by ring
        _ = _ := by rw [hpow]
    rw [hD0 τ, mul_add, mul_add, hint_u, hsum_bd, hint_rem] at hmul
    exact hmul
  rw [Finset.mul_sum, Finset.sum_congr rfl hcell_id, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  have htel_nat : ∀ (g : ℕ → ℝ),
      ∑ j ∈ Finset.Ico k₁ k₂, (g (j + 1) - g j) = g k₂ - g k₁ := fun g ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk12
    clear hk12 hk_lt hlt_ab hu hcell_sub hcell_id
    induction d with
    | zero => simp
    | succ d ih =>
      have hIco : Finset.Ico k₁ (k₁ + (d + 1)) = insert (k₁ + d) (Finset.Ico k₁ (k₁ + d)) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp), ih, show k₁ + (d + 1) = k₁ + d + 1 by omega]
      ring
  have hsum_int : ∀ (f : ℝ → ℝ),
      (∀ j ∈ Finset.Ico k₁ k₂, IntervalIntegrable f volume (gridPt n j) (gridPt n (j + 1))) →
      ∑ j ∈ Finset.Ico k₁ k₂, ∫ t in gridPt n j..gridPt n (j + 1), f t =
        ∫ t in gridPt n k₁..gridPt n k₂, f t := fun f hf ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk12
    have h := intervalIntegral.sum_integral_adjacent_intervals (a := fun i ↦ gridPt n (k₁ + i))
      (n := d) (f := f) (μ := volume) fun i hi ↦ by
        rw [show k₁ + (i + 1) = (k₁ + i) + 1 by omega]
        exact hf (k₁ + i) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    rw [add_zero] at h
    rw [← h]
    refine Finset.sum_bij (fun j _ ↦ j - k₁) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Ico] at hj; exact Finset.mem_range.mpr (by omega)
    · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_Ico] at hj₁ hj₂; omega
    · intro i hi; rw [Finset.mem_range] at hi
      exact ⟨k₁ + i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; rw [Finset.mem_Ico] at hj
      rw [Nat.add_sub_cancel' hj.1, show k₁ + (j - k₁ + 1) = j + 1 by omega]
  have hint_u_all : ∑ j ∈ Finset.Ico k₁ k₂, ∫ t in gridPt n j..gridPt n (j + 1), u t =
      ∫ t in gridPt n k₁..gridPt n k₂, u t :=
    hsum_int u fun j hj ↦
      (hu.continuousOn.mono (hcell_sub j hj)).intervalIntegrable_of_Icc
        (gridPt_mono n (Nat.le_succ j))
  have hint_rem_all :
      ∑ j ∈ Finset.Ico k₁ k₂,
        ∫ t in gridPt n j..gridPt n (j + 1),
          Asymptotics.periodicBernoulli m ((n : ℝ) * t - τ) *
            iteratedDerivWithin m u (Set.Icc (gridPt n k₁) (gridPt n k₂)) t =
      ∫ t in gridPt n k₁..gridPt n k₂,
        Asymptotics.periodicBernoulli m ((n : ℝ) * t - τ) *
          iteratedDerivWithin m u (Set.Icc (gridPt n k₁) (gridPt n k₂)) t := by
    refine hsum_int _ fun j hj ↦ ?_
    have hcont_m := hu.continuousOn_iteratedDerivWithin (le_refl _) (uniqueDiffOn_Icc hlt_ab)
    have hcont_cell : ContinuousOn
        (fun x ↦ iteratedDerivWithin m u (Set.Icc (gridPt n k₁) (gridPt n k₂)) (cellMap n j x))
        unitIcc :=
      hcont_m.comp (((continuous_const.add continuous_id).div_const (n : ℝ)).continuousOn)
        fun _ hx ↦ hcell_sub j hj (cellMap_mem_cellIcc hn hx)
    have h01 := intervalIntegrable_periodicBernoulli_sub_mul m hτ hcont_cell
    have h1 : IntervalIntegrable
        (fun t ↦ Asymptotics.periodicBernoulli m (t - τ) *
          iteratedDerivWithin m u (Set.Icc (gridPt n k₁) (gridPt n k₂)) (t / (n : ℝ)))
        volume (0 - (-(j : ℝ))) (1 - (-(j : ℝ))) := by
      refine (h01.comp_add_right (-(j : ℝ))).congr_ae ?_
      filter_upwards with t
      have hshift : t + -(j : ℝ) - τ = (t - τ) + (((-(j : ℤ)) : ℤ) : ℝ) := by push_cast; ring
      rw [hshift, Asymptotics.periodicBernoulli_add_intCast m (t - τ) (-(j : ℤ)), cellMap_def,
        show (j : ℝ) + (t + -(j : ℝ)) = t by ring]
    have h2 := h1.comp_mul_left (c := (n : ℝ))
    have ha' : (0 - (-(j : ℝ))) / (n : ℝ) = gridPt n j := by rw [gridPt_def]; ring
    have hb' : (1 - (-(j : ℝ))) / (n : ℝ) = gridPt n (j + 1) := by
      rw [gridPt_def]; push_cast; ring
    rw [ha', hb'] at h2
    refine h2.congr_ae ?_
    filter_upwards with t
    rw [mul_div_cancel_left₀ t hn0]
  have hsum_bd_all :
      ∑ j ∈ Finset.Ico k₁ k₂, ∑ k ∈ Finset.Icc 1 m,
        (bernoulliFun k τ / (k ! : ℝ)) *
          (iteratedDerivWithin (k - 1) u (Set.Icc (gridPt n k₁) (gridPt n k₂))
              (gridPt n (j + 1)) -
            iteratedDerivWithin (k - 1) u (Set.Icc (gridPt n k₁) (gridPt n k₂))
              (gridPt n j)) *
          (gridStep n) ^ k =
      ∑ k ∈ Finset.Icc 1 m,
        (bernoulliFun k τ / (k ! : ℝ)) *
          (iteratedDerivWithin (k - 1) u (Set.Icc (gridPt n k₁) (gridPt n k₂)) (gridPt n k₂) -
            iteratedDerivWithin (k - 1) u (Set.Icc (gridPt n k₁) (gridPt n k₂)) (gridPt n k₁)) *
          (gridStep n) ^ k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfact : ∀ j ∈ Finset.Ico k₁ k₂,
        (bernoulliFun k τ / (k ! : ℝ)) *
          (iteratedDerivWithin (k - 1) u (Set.Icc (gridPt n k₁) (gridPt n k₂))
              (gridPt n (j + 1)) -
            iteratedDerivWithin (k - 1) u (Set.Icc (gridPt n k₁) (gridPt n k₂))
              (gridPt n j)) *
          (gridStep n) ^ k =
        ((bernoulliFun k τ / (k ! : ℝ)) * (gridStep n) ^ k) *
          (iteratedDerivWithin (k - 1) u (Set.Icc (gridPt n k₁) (gridPt n k₂))
              (gridPt n (j + 1)) -
            iteratedDerivWithin (k - 1) u (Set.Icc (gridPt n k₁) (gridPt n k₂))
              (gridPt n j)) := fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hfact, ← Finset.mul_sum,
      htel_nat (fun j ↦ iteratedDerivWithin (k - 1) u
        (Set.Icc (gridPt n k₁) (gridPt n k₂)) (gridPt n j))]
    ring
  rw [hint_u_all, hsum_bd_all, hint_rem_all]

/-- **Extended Euler–Maclaurin formula across a partition point $t_i = i / n$** (Kulkarni–Rane
2012, invoked in Section 2.3):
for $u_1 \in C^m([0, t_i])$ and $u_2 \in C^m([t_i, 1])$ agreeing with $u$ on $[0, t_i]$ and
$[t_i, 1]$ respectively,
$$h \sum_{j=0}^{n-1} u\Bigl(\frac{j + \tau}{n}\Bigr) =
  \int_0^1 u(t)\,dt +
  \sum_{k=1}^{m} \frac{B_k(\tau)}{k!} \Bigl(\bigl[u_2^{(k-1)}(1) - u_1^{(k-1)}(0)\bigr] -
    \bigl[u_2^{(k-1)}(t_i) - u_1^{(k-1)}(t_i)\bigr]\Bigr) h^k + R_m.$$ -/
theorem extendedEulerMaclaurin_partition {u₁ u₂ : ℝ → ℝ} {m n i : ℕ} (hm : 1 ≤ m) (hn : 0 < n)
    (hi : i ≤ n) {τ : ℝ} (hτ : τ ∈ unitIcc)
    (hu₁ : ContDiffOn ℝ m u₁ (Set.Icc 0 (gridPt n i)))
    (hu₂ : ContDiffOn ℝ m u₂ (Set.Icc (gridPt n i) 1)) :
    gridStep n * ((∑ j ∈ Finset.Ico 0 i, u₁ (cellMap n j τ)) +
        (∑ j ∈ Finset.Ico i n, u₂ (cellMap n j τ))) =
      ((∫ t in (0 : ℝ)..gridPt n i, u₁ t) + (∫ t in gridPt n i..1, u₂ t)) +
      (∑ k ∈ Finset.Icc 1 m,
        (bernoulliFun k τ / (k ! : ℝ)) *
          ((iteratedDerivWithin (k - 1) u₂ (Set.Icc (gridPt n i) 1) 1 -
              iteratedDerivWithin (k - 1) u₁ (Set.Icc 0 (gridPt n i)) 0) -
            (iteratedDerivWithin (k - 1) u₂ (Set.Icc (gridPt n i) 1) (gridPt n i) -
              iteratedDerivWithin (k - 1) u₁ (Set.Icc 0 (gridPt n i)) (gridPt n i))) *
          (gridStep n) ^ k) +
      ((-1 : ℝ) ^ (m + 1) * (gridStep n) ^ m / (m ! : ℝ)) *
        ((∫ t in (0 : ℝ)..gridPt n i,
            Asymptotics.periodicBernoulli m ((n : ℝ) * t - τ) *
              iteratedDerivWithin m u₁ (Set.Icc 0 (gridPt n i)) t) +
          (∫ t in gridPt n i..1,
            Asymptotics.periodicBernoulli m ((n : ℝ) * t - τ) *
              iteratedDerivWithin m u₂ (Set.Icc (gridPt n i) 1) t)) := by
  have h0 : gridPt n 0 = 0 := gridPt_zero n
  have h1 : gridPt n n = 1 := gridPt_self (Nat.ne_of_gt hn)
  have hL := shiftedEulerMaclaurin_range hm hn (Nat.zero_le i) hτ (by rwa [h0])
  have hR := shiftedEulerMaclaurin_range hm hn hi hτ (by rwa [h1])
  rw [h0] at hL
  rw [h1] at hR
  rw [mul_add, hL, hR]
  have hsum_combine :
      (∑ k ∈ Finset.Icc 1 m,
        (bernoulliFun k τ / (k ! : ℝ)) *
          (iteratedDerivWithin (k - 1) u₁ (Set.Icc 0 (gridPt n i)) (gridPt n i) -
            iteratedDerivWithin (k - 1) u₁ (Set.Icc 0 (gridPt n i)) 0) *
          (gridStep n) ^ k) +
      (∑ k ∈ Finset.Icc 1 m,
        (bernoulliFun k τ / (k ! : ℝ)) *
          (iteratedDerivWithin (k - 1) u₂ (Set.Icc (gridPt n i) 1) 1 -
            iteratedDerivWithin (k - 1) u₂ (Set.Icc (gridPt n i) 1) (gridPt n i)) *
          (gridStep n) ^ k) =
      ∑ k ∈ Finset.Icc 1 m,
        (bernoulliFun k τ / (k ! : ℝ)) *
          ((iteratedDerivWithin (k - 1) u₂ (Set.Icc (gridPt n i) 1) 1 -
              iteratedDerivWithin (k - 1) u₁ (Set.Icc 0 (gridPt n i)) 0) -
            (iteratedDerivWithin (k - 1) u₂ (Set.Icc (gridPt n i) 1) (gridPt n i) -
              iteratedDerivWithin (k - 1) u₁ (Set.Icc 0 (gridPt n i)) (gridPt n i))) *
          (gridStep n) ^ k := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  linarith

/-- Uniform remainder bound for the shifted Euler–Maclaurin remainder integral. -/
theorem abs_shiftedEulerMaclaurin_remainder_le {g : ℝ → ℝ} {m n : ℕ} {a b M : ℝ}
    (hab : a ≤ b) (τ : ℝ)
    (hg_bdd : ∀ t ∈ Set.Icc a b, |g t| ≤ M) :
    |((-1 : ℝ) ^ (m + 1) * (gridStep n) ^ m / (m ! : ℝ)) *
        ∫ t in a..b, Asymptotics.periodicBernoulli m ((n : ℝ) * t - τ) * g t| ≤
      (Asymptotics.bernoulliPolyBound m / (m ! : ℝ)) * M * (b - a) * (gridStep n) ^ m := by
  have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t ↦ Asymptotics.periodicBernoulli m ((n : ℝ) * t - τ) * g t) (a := a) (b := b)
    (C := Asymptotics.bernoulliPolyBound m * M) fun t ht ↦ by
      rw [uIoc_of_le hab] at ht
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (Asymptotics.abs_periodicBernoulli_le_bernoulliPolyBound m _)
        (hg_bdd t (Ioc_subset_Icc_self ht)) (abs_nonneg _)
        (Asymptotics.bernoulliPolyBound_nonneg m)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hint_bd
  rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
    abs_of_nonneg (gridStep_nonneg n), Nat.abs_cast]
  have hfac_nn : 0 ≤ (gridStep n) ^ m / (m ! : ℝ) :=
    div_nonneg (pow_nonneg (gridStep_nonneg n) m) (Nat.cast_nonneg _)
  calc ((gridStep n) ^ m / (m ! : ℝ)) *
        |∫ t in a..b, Asymptotics.periodicBernoulli m ((n : ℝ) * t - τ) * g t|
      ≤ ((gridStep n) ^ m / (m ! : ℝ)) * (Asymptotics.bernoulliPolyBound m * M * (b - a)) :=
        mul_le_mul_of_nonneg_left hint_bd hfac_nn
    _ = (Asymptotics.bernoulliPolyBound m / (m ! : ℝ)) * M * (b - a) * (gridStep n) ^ m := by ring

end Papers.arxiv_2012_08879
