module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Daneshi, A. Nezakati, S. Tahmasebi, M.
   Longobardi, "Inaccuracy measures for concomitants of GOS in Morgenstern family",
   arXiv:2009.01800 (v1), https://arxiv.org/abs/2009.01800. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ExtremeValue.OrderStatisticSpacing.ExponentialSpacings
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2009_01800.Defs

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import Papers.arxiv_2009_01800.EmpiricalCPI
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Asymptotic Normality of the Empirical Cumulative Past Inaccuracy (MTBGED, $\lambda = 1$)

This module formalizes Section 3, Theorem 2 of Daneshi, Nezakati, Tahmasebi, and Longobardi
(arXiv:2009.01800v1): for an i.i.d. sample $Y_0, Y_1, \dots$ from the exponential marginal
$\mathrm{Exp}(\theta_2)$ of the Morgenstern type bivariate generalized exponential distribution
(MTBGED) with $\lambda = 1$, the standardized empirical cumulative past inaccuracy for concomitants
of the $r$-th upper record value ($r \ge 1$, $|\alpha| \le 1$),
$$
Z_n := \frac{\widehat{I}(F_{R_{[r]}}, F_Y) - \mathbb{E}[\widehat{I}(F_{R_{[r]}}, F_Y)]}
  {\sqrt{\mathrm{Var}[\widehat{I}(F_{R_{[r]}}, F_Y)]}},
$$
converges in distribution to a standard normal random variable `gaussianReal 0 1` as $n \to \infty$.

Following the paper's proof:
1. Express $\widehat{I}(F_{R_{[r]}}, F_Y) = \sum_{j=1}^{n-1} W_{n,j}$ as a sum of independent
   exponentially distributed weighted order-statistic spacings, deriving exact formulas for their
   law, mean, variance, and third absolute central moment
   $\mathbb{E}[|W_{n,j} - \mathbb{E}[W_{n,j}]|^3] = 2 e^{-1} (6 - e) (\mathbb{E}[W_{n,j}])^3$.
2. Prove Riemann-sum convergence of the normalized second- and third-moment sums to the strictly
   positive integral constants $c_k = \int_0^1 \left(\frac{\log x}{1 - 1/x}\right)^k
   [1 + \alpha (2^{1 - r} - 1)(1 - x)]^k\,dx$, establishing both the exact $n^{-1/6}$ asymptotic
   for the cube-root Lyapunov ratio and convergence of the Lyapunov sum
   $\sum_{j=1}^{n-1} \mathbb{E}[|X_{n,j}|^3] \to 0$.
3. Apply Lyapunov's central limit theorem
   (`ProbabilityTheory.tendstoInDistribution_sum_of_lyapunov`) to conclude convergence in
   distribution to `gaussianReal 0 1`.

All proofs rely solely on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2009_01800

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators

/-! ### Definitions -/

/-- Standardized empirical cumulative past inaccuracy for concomitants of the $r$-th upper record
value on a sample $Y_0, \dots, Y_{n-1}$. -/
noncomputable def standardizedEmpiricalCPIRecord (r n : ℕ) (α : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  (empiricalCPIRecord r n α (fun k ↦ Y k ω) -
      ∫ ω', empiricalCPIRecord r n α (fun k ↦ Y k ω') ∂P) /
    Real.sqrt (ProbabilityTheory.variance (fun ω' ↦ empiricalCPIRecord r n α (fun k ↦ Y k ω')) P)

/-- Function-level unfolding of `standardizedEmpiricalCPIRecord`. -/
theorem standardizedEmpiricalCPIRecord_def (r n : ℕ) (α : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℕ → Ω → ℝ) :
    standardizedEmpiricalCPIRecord r n α P Y = fun ω ↦
      (empiricalCPIRecord r n α (fun k ↦ Y k ω) -
          ∫ ω', empiricalCPIRecord r n α (fun k ↦ Y k ω') ∂P) /
        Real.sqrt
          (ProbabilityTheory.variance (fun ω' ↦ empiricalCPIRecord r n α (fun k ↦ Y k ω')) P) :=
  (rfl)

/-- Pointwise evaluation of `standardizedEmpiricalCPIRecord`. -/
@[simp]
theorem standardizedEmpiricalCPIRecord_apply (r n : ℕ) (α : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℕ → Ω → ℝ) (ω : Ω) :
    standardizedEmpiricalCPIRecord r n α P Y ω =
      (empiricalCPIRecord r n α (fun k ↦ Y k ω) -
          ∫ ω', empiricalCPIRecord r n α (fun k ↦ Y k ω') ∂P) /
        Real.sqrt
          (ProbabilityTheory.variance (fun ω' ↦ empiricalCPIRecord r n α (fun k ↦ Y k ω')) P) :=
  (rfl)

/-- Integral constant
$c_k = \int_0^1 \left(\frac{\log x}{1 - 1/x}\right)^k
[1 + \alpha (2^{1 - r} - 1)(1 - x)]^k\,dx$
governing the asymptotic moments of the empirical cumulative past inaccuracy under exponential
marginals. -/
noncomputable def lyapunovLimitConst (k r : ℕ) (α : ℝ) : ℝ :=
  ∫ x in Set.Ioo (0 : ℝ) 1,
    (Real.log x / (1 - 1 / x)) ^ k *
      (1 + α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1) * (1 - x)) ^ k

/-- Definitional unfolding of `lyapunovLimitConst`. -/
theorem lyapunovLimitConst_def (k r : ℕ) (α : ℝ) :
    lyapunovLimitConst k r α =
      ∫ x in Set.Ioo (0 : ℝ) 1,
        (Real.log x / (1 - 1 / x)) ^ k *
          (1 + α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1) * (1 - x)) ^ k :=
  (rfl)

/-- Interval-integral representation of `lyapunovLimitConst` on `[0, 1]`. -/
theorem lyapunovLimitConst_eq_intervalIntegral (k r : ℕ) (α : ℝ) :
    lyapunovLimitConst k r α =
      ∫ x in (0 : ℝ)..1,
        (Real.log x / (1 - 1 / x)) ^ k *
          (1 + α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1) * (1 - x)) ^ k := by
  rw [lyapunovLimitConst_def, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-! ### Private Algebraic and Analytic Helpers -/

private lemma abs_record_coeff_lt_one {r : ℕ} (hr : 1 ≤ r) :
    |(2 : ℝ) ^ (1 - (r : ℤ)) - 1| < 1 := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (1 - (r : ℤ)) := zpow_pos two_pos _
  have hpow_le : (2 : ℝ) ^ (1 - (r : ℤ)) ≤ 1 :=
    zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  rw [abs_lt]
  constructor <;> linarith

private lemma abs_alpha_mul_record_coeff_lt_one {r : ℕ} {α : ℝ} (hr : 1 ≤ r) (hα : |α| ≤ 1) :
    |α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)| < 1 := by
  rw [abs_mul]
  calc
    |α| * |(2 : ℝ) ^ (1 - (r : ℤ)) - 1|
        ≤ 1 * |(2 : ℝ) ^ (1 - (r : ℤ)) - 1| :=
          mul_le_mul_of_nonneg_right hα (abs_nonneg _)
    _ = |(2 : ℝ) ^ (1 - (r : ℤ)) - 1| := one_mul _
    _ < 1 := abs_record_coeff_lt_one hr

private lemma log_div_one_sub_inv_eq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.log x / (1 - 1 / x) = x * (-Real.log x) / (1 - x) := by
  have hsub : 1 - x ≠ 0 := (sub_pos.mpr hx1).ne'
  have hrew : 1 - 1 / x = -(1 - x) / x := by
    field_simp [hx0.ne']
    ring
  rw [hrew]
  field_simp [hx0.ne', hsub]

private lemma le_log_div_one_sub_inv {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    x ≤ Real.log x / (1 - 1 / x) := by
  rw [log_div_one_sub_inv_eq hx0 hx1]
  have hlog : 1 - x ≤ -Real.log x := by linarith [Real.log_le_sub_one_of_pos hx0]
  have hmul : x * (1 - x) ≤ x * (-Real.log x) := mul_le_mul_of_nonneg_left hlog hx0.le
  exact (le_div_iff₀ (sub_pos.mpr hx1)).mpr hmul

private lemma log_div_one_sub_inv_le_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.log x / (1 - 1 / x) ≤ 1 := by
  rw [log_div_one_sub_inv_eq hx0 hx1]
  have hlog : -Real.log x ≤ x⁻¹ - 1 := by
    rw [← Real.log_inv]
    exact Real.log_le_sub_one_of_pos (inv_pos.mpr hx0)
  have hmul : x * (-Real.log x) ≤ 1 - x := by
    calc
      x * (-Real.log x) ≤ x * (x⁻¹ - 1) := mul_le_mul_of_nonneg_left hlog hx0.le
      _ = 1 - x := by field_simp [hx0.ne']
  exact (div_le_one (sub_pos.mpr hx1)).mpr hmul

private lemma lyapunovIntegrand_bounds {c x : ℝ} (hc : |c| < 1) (hx0 : 0 < x) (hx1 : x < 1) :
    (1 - |c|) * x ≤ (Real.log x / (1 - 1 / x)) * (1 + c * (1 - x)) ∧
      (Real.log x / (1 - 1 / x)) * (1 + c * (1 - x)) ≤ 2 := by
  have hq_lo : x ≤ Real.log x / (1 - 1 / x) := le_log_div_one_sub_inv hx0 hx1
  have hq_hi : Real.log x / (1 - 1 / x) ≤ 1 := log_div_one_sub_inv_le_one hx0 hx1
  have hq_pos : 0 < Real.log x / (1 - 1 / x) := lt_of_lt_of_le hx0 hq_lo
  have hsub0 : 0 < 1 - x := sub_pos.mpr hx1
  have hsub1 : 1 - x < 1 := by linarith
  have hc_lo : -|c| ≤ c := neg_abs_le c
  have hc_hi : c ≤ |c| := le_abs_self c
  have hfac_lo : 1 - |c| ≤ 1 + c * (1 - x) := by nlinarith
  have hfac_hi : 1 + c * (1 - x) ≤ 2 := by nlinarith
  have hfac_pos : 0 < 1 - |c| := sub_pos.mpr hc
  constructor
  · calc
      (1 - |c|) * x = x * (1 - |c|) := mul_comm _ _
      _ ≤ (Real.log x / (1 - 1 / x)) * (1 + c * (1 - x)) :=
          mul_le_mul hq_lo hfac_lo hfac_pos.le hq_pos.le
  · calc
      (Real.log x / (1 - 1 / x)) * (1 + c * (1 - x)) ≤ 1 * 2 :=
        mul_le_mul hq_hi hfac_hi (by linarith) zero_le_one
      _ = 2 := one_mul 2

private lemma expWeight_div_sub_eq_lyapunov {n j : ℕ} {c : ℝ} (hj1 : 1 ≤ j) (hjn : j < n) :
    empiricalCPIWeight n c j / ((n : ℝ) - (j : ℝ)) =
      (1 / (n : ℝ)) *
        ((Real.log ((j : ℝ) / (n : ℝ)) / (1 - 1 / ((j : ℝ) / (n : ℝ)))) *
          (1 + c * (1 - (j : ℝ) / (n : ℝ)))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx0 : 0 < (j : ℝ) / (n : ℝ) := div_pos hj_pos hn_pos
  have hx1 : (j : ℝ) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hjn)
  have hsub : (n : ℝ) - (j : ℝ) ≠ 0 := (sub_pos.mpr (Nat.cast_lt.mpr hjn)).ne'
  rw [empiricalCPIWeight_apply, log_div_one_sub_inv_eq hx0 hx1]
  have h1sub : 1 - (j : ℝ) / (n : ℝ) = ((n : ℝ) - (j : ℝ)) / (n : ℝ) := by
    field_simp [hn_pos.ne']
  rw [h1sub]
  field_simp [hn_pos.ne', hsub]

private lemma expWeight_mean_eq_paper_form {n j : ℕ} {θ₂ c : ℝ} (hj1 : 1 ≤ j) (hjn : j < n) :
    (1 / θ₂) * (empiricalCPIWeight n c j / ((n : ℝ) - (j : ℝ))) =
      (1 / ((n : ℝ) * θ₂ * (1 - 1 / ((j : ℝ) / (n : ℝ))))) *
        Real.log ((j : ℝ) / (n : ℝ)) * (1 + c * (1 - (j : ℝ) / (n : ℝ))) := by
  rw [expWeight_div_sub_eq_lyapunov hj1 hjn]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private lemma empiricalCPIRecord_eq_sum_expOrderSpacings {r : ℕ} (hr : 1 ≤ r) (n : ℕ) (α : ℝ)
    (x : ℕ → ℝ) :
    empiricalCPIRecord r n α x =
      ∑ j : Fin (n - 1),
        ProbabilityTheory.expOrderSpacings (fun i : Fin n ↦ x i) ⟨j.1 + 1, by omega⟩ *
          empiricalCPIWeight n (α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)) (j.1 + 1) := by
  rw [empiricalCPIRecord_eq hr n α x]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ProbabilityTheory.expOrderSpacings_apply_of_pos (fun i : Fin n ↦ x i) (by omega) (by omega)]
  simp

private lemma sum_range_sub_one_eq_sum_Ico {n : ℕ} (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range (n - 1), f (j + 1) = ∑ j ∈ Finset.Ico 1 n, f j := by
  refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Ico]
    omega
  · intro i _ j _ hij
    omega
  · intro m hm
    rw [Finset.mem_Ico] at hm
    exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _
    rfl

private lemma sum_fin_sub_one_eq_sum_range {n : ℕ} (f : ℕ → ℝ) :
    ∑ j : Fin (n - 1), f j.1 = ∑ j ∈ Finset.range (n - 1), f j :=
  Fin.sum_univ_eq_sum_range f (n - 1)

/-! ### 1. Exponential Law and Moments of the Empirical CPI Summands -/

/-- Integrability of the third absolute central moment for any exponentially distributed random
variable. -/
theorem integrable_abs_sub_mean_pow_three_of_hasLaw_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Ω → ℝ} {r : ℝ} (hr : 0 < r)
    (hW : ProbabilityTheory.HasLaw W (ProbabilityTheory.expMeasure r) P) :
    Integrable (fun ω ↦ |W ω - ∫ ω', W ω' ∂P| ^ (3 : ℕ)) P := by
  have hmean : ∫ ω', W ω' ∂P = r⁻¹ := by
    rw [hW.integral_eq, TauCeti.Probability.integral_id_expMeasure hr]
  rw [hmean]
  exact hW.integrable_comp (ProbabilityTheory.integrable_abs_sub_mean_pow_three_expMeasure hr)

/-- Third absolute central moment identity
$\mathbb{E}[|W - \mathbb{E}[W]|^3] = 2 e^{-1} (6 - e) (\mathbb{E}[W])^3$
for any exponentially distributed random variable $W \sim \mathrm{Exp}(r)$ ($r > 0$). -/
theorem integral_abs_sub_mean_pow_three_of_hasLaw_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Ω → ℝ} {r : ℝ} (hr : 0 < r)
    (hW : ProbabilityTheory.HasLaw W (ProbabilityTheory.expMeasure r) P) :
    ∫ ω, |W ω - ∫ ω', W ω' ∂P| ^ (3 : ℕ) ∂P =
      2 * Real.exp (-1) * (6 - Real.exp 1) * (∫ ω, W ω ∂P) ^ 3 := by
  have hmean : ∫ ω', W ω' ∂P = r⁻¹ := by
    rw [hW.integral_eq, TauCeti.Probability.integral_id_expMeasure hr]
  rw [hmean]
  change ∫ ω, ((fun x : ℝ ↦ |x - r⁻¹| ^ (3 : ℕ)) ∘ W) ω ∂P = _
  rw [hW.integral_comp
      (ProbabilityTheory.integrable_abs_sub_mean_pow_three_expMeasure hr).aestronglyMeasurable,
    ProbabilityTheory.integral_abs_sub_mean_pow_three_expMeasure hr, div_eq_mul_inv, inv_pow]

/-- Under i.i.d. $\mathrm{Exp}(\theta_2)$ marginals, each weighted order-statistic spacing
$W_{n,j} = U_{n,j} \cdot w_{n,j}$ ($1 \le j < n$) has an exponential distribution with rate
$\theta_2 (n - j) / w_{n,j}$. -/
theorem hasLaw_expOrderSpacings_mul_weight_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℕ → Ω → ℝ} {θ₂ α : ℝ} {r n j : ℕ}
    (hθ₂ : 0 < θ₂) (hα : |α| ≤ 1) (hr : 1 ≤ r) (hj1 : 1 ≤ j) (hjn : j < n)
    (hindep : ProbabilityTheory.iIndepFun (fun i : Fin n ↦ Y i) P)
    (hlaw : ∀ i : Fin n, ProbabilityTheory.HasLaw (Y i) (ProbabilityTheory.expMeasure θ₂) P) :
    ProbabilityTheory.HasLaw
      (fun ω ↦ ProbabilityTheory.expOrderSpacings (fun i : Fin n ↦ Y i ω) ⟨j, hjn⟩ *
        empiricalCPIWeight n (α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)) j)
      (ProbabilityTheory.expMeasure
        (θ₂ * ((n - j : ℕ) : ℝ) /
          empiricalCPIWeight n (α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)) j)) P := by
  let w : ℝ := empiricalCPIWeight n (α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)) j
  have hw_pos : 0 < w := empiricalCPIWeight_record_pos hr hj1 hjn hα
  have hU := ProbabilityTheory.hasLaw_expOrderSpacings_coord_iid_expMeasure hθ₂ hindep hlaw
    ⟨j, hjn⟩
  have hscale : ProbabilityTheory.HasLaw (fun u : ℝ ↦ w * u)
      (ProbabilityTheory.expMeasure (θ₂ * ((n - j : ℕ) : ℝ) / w))
      (ProbabilityTheory.expMeasure (θ₂ * ((n - j : ℕ) : ℝ))) :=
    ⟨(measurable_const_mul w).aemeasurable, TauCeti.Probability.expMeasure_map_const_mul hw_pos⟩
  have hmul : (fun ω ↦ ProbabilityTheory.expOrderSpacings (fun i : Fin n ↦ Y i ω) ⟨j, hjn⟩ * w) =
      fun ω ↦ w * ProbabilityTheory.expOrderSpacings (fun i : Fin n ↦ Y i ω) ⟨j, hjn⟩ := by
    ext ω
    ring
  rw [hmul]
  exact hscale.fun_comp hU

private lemma expSpacingWeightRate_pos {θ₂ α : ℝ} {r n j : ℕ}
    (hθ₂ : 0 < θ₂) (hα : |α| ≤ 1) (hr : 1 ≤ r) (hj1 : 1 ≤ j) (hjn : j < n) :
    0 < θ₂ * ((n - j : ℕ) : ℝ) /
      empiricalCPIWeight n (α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)) j :=
  div_pos (mul_pos hθ₂ (Nat.cast_pos.mpr (by omega)))
    (empiricalCPIWeight_record_pos hr hj1 hjn hα)

/-- Expectation formula for each summand $W_{n,j}$ ($1 \le j < n$) under i.i.d.
$\mathrm{Exp}(\theta_2)$ marginals. -/
theorem integral_expOrderSpacings_mul_weight_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℕ → Ω → ℝ} {θ₂ α : ℝ} {r n j : ℕ}
    (hθ₂ : 0 < θ₂) (hα : |α| ≤ 1) (hr : 1 ≤ r) (hj1 : 1 ≤ j) (hjn : j < n)
    (hindep : ProbabilityTheory.iIndepFun (fun i : Fin n ↦ Y i) P)
    (hlaw : ∀ i : Fin n, ProbabilityTheory.HasLaw (Y i) (ProbabilityTheory.expMeasure θ₂) P) :
    ∫ ω, ProbabilityTheory.expOrderSpacings (fun i : Fin n ↦ Y i ω) ⟨j, hjn⟩ *
        empiricalCPIWeight n (α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)) j ∂P =
      (1 / ((n : ℝ) * θ₂ * (1 - 1 / ((j : ℝ) / (n : ℝ))))) *
        Real.log ((j : ℝ) / (n : ℝ)) *
        (1 + α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1) * (1 - (j : ℝ) / (n : ℝ))) := by
  have hW := hasLaw_expOrderSpacings_mul_weight_expMeasure hθ₂ hα hr hj1 hjn hindep hlaw
  rw [hW.integral_eq,
    TauCeti.Probability.integral_id_expMeasure (expSpacingWeightRate_pos hθ₂ hα hr hj1 hjn),
    inv_div, Nat.cast_sub hjn.le, div_mul_eq_div_div, ← expWeight_mean_eq_paper_form hj1 hjn]
  ring

/-- Variance formula for each summand $W_{n,j}$ ($1 \le j < n$) under i.i.d.
$\mathrm{Exp}(\theta_2)$ marginals. -/
theorem variance_expOrderSpacings_mul_weight_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℕ → Ω → ℝ} {θ₂ α : ℝ} {r n j : ℕ}
    (hθ₂ : 0 < θ₂) (hα : |α| ≤ 1) (hr : 1 ≤ r) (hj1 : 1 ≤ j) (hjn : j < n)
    (hindep : ProbabilityTheory.iIndepFun (fun i : Fin n ↦ Y i) P)
    (hlaw : ∀ i : Fin n, ProbabilityTheory.HasLaw (Y i) (ProbabilityTheory.expMeasure θ₂) P) :
    ProbabilityTheory.variance
        (fun ω ↦ ProbabilityTheory.expOrderSpacings (fun i : Fin n ↦ Y i ω) ⟨j, hjn⟩ *
          empiricalCPIWeight n (α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)) j) P =
      ((1 / ((n : ℝ) * θ₂ * (1 - 1 / ((j : ℝ) / (n : ℝ))))) *
        Real.log ((j : ℝ) / (n : ℝ)) *
        (1 + α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1) * (1 - (j : ℝ) / (n : ℝ)))) ^ 2 := by
  have hW := hasLaw_expOrderSpacings_mul_weight_expMeasure hθ₂ hα hr hj1 hjn hindep hlaw
  rw [hW.variance_eq,
    TauCeti.Probability.variance_id_expMeasure (expSpacingWeightRate_pos hθ₂ hα hr hj1 hjn),
    ← inv_pow, inv_div, Nat.cast_sub hjn.le, div_mul_eq_div_div,
    ← expWeight_mean_eq_paper_form hj1 hjn]
  ring

/-- Third absolute central moment formula for each summand $W_{n,j}$ ($1 \le j < n$) under i.i.d.
$\mathrm{Exp}(\theta_2)$ marginals. -/
theorem integral_abs_sub_mean_pow_three_expOrderSpacings_mul_weight {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℕ → Ω → ℝ} {θ₂ α : ℝ} {r n j : ℕ}
    (hθ₂ : 0 < θ₂) (hα : |α| ≤ 1) (hr : 1 ≤ r) (hj1 : 1 ≤ j) (hjn : j < n)
    (hindep : ProbabilityTheory.iIndepFun (fun i : Fin n ↦ Y i) P)
    (hlaw : ∀ i : Fin n, ProbabilityTheory.HasLaw (Y i) (ProbabilityTheory.expMeasure θ₂) P) :
    ∫ ω, |ProbabilityTheory.expOrderSpacings (fun i : Fin n ↦ Y i ω) ⟨j, hjn⟩ *
          empiricalCPIWeight n (α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)) j -
        ∫ ω', ProbabilityTheory.expOrderSpacings (fun i : Fin n ↦ Y i ω') ⟨j, hjn⟩ *
          empiricalCPIWeight n (α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)) j ∂P| ^ (3 : ℕ) ∂P =
      2 * Real.exp (-1) * (6 - Real.exp 1) *
        ((1 / ((n : ℝ) * θ₂ * (1 - 1 / ((j : ℝ) / (n : ℝ))))) *
          Real.log ((j : ℝ) / (n : ℝ)) *
          (1 + α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1) * (1 - (j : ℝ) / (n : ℝ)))) ^ 3 := by
  have hW := hasLaw_expOrderSpacings_mul_weight_expMeasure hθ₂ hα hr hj1 hjn hindep hlaw
  rw [integral_abs_sub_mean_pow_three_of_hasLaw_expMeasure
      (expSpacingWeightRate_pos hθ₂ hα hr hj1 hjn) hW,
    integral_expOrderSpacings_mul_weight_expMeasure hθ₂ hα hr hj1 hjn hindep hlaw]

/-- Positivity of the variance of `empiricalCPIRecord` for $n \ge 2$ under i.i.d.
$\mathrm{Exp}(\theta_2)$ marginals. -/
theorem variance_empiricalCPIRecord_expMeasure_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {θ₂ α : ℝ} {r n : ℕ}
    (hθ₂ : 0 < θ₂) (hα : |α| ≤ 1) (hr : 1 ≤ r) (hn : 2 ≤ n)
    (hindep : ProbabilityTheory.iIndepFun (fun i : Fin n ↦ Y i) P)
    (hlaw : ∀ i : Fin n, ProbabilityTheory.HasLaw (Y i) (ProbabilityTheory.expMeasure θ₂) P) :
    0 < ProbabilityTheory.variance (fun ω ↦ empiricalCPIRecord r n α (fun k ↦ Y k ω)) P := by
  rw [variance_empiricalCPIRecord_expMeasure hθ₂ hr hindep hlaw]
  refine mul_pos (by positivity) (Finset.sum_pos (fun j hj ↦ ?_)
    ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩)
  obtain ⟨hj1, hjn⟩ := Finset.mem_Ico.mp hj
  have hterm : ((j : ℝ) / ((n : ℝ) * ((n : ℝ) - (j : ℝ)))) * (-Real.log ((j : ℝ) / (n : ℝ))) *
        (1 + α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1) * (1 - (j : ℝ) / (n : ℝ))) =
      empiricalCPIWeight n (α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)) j / ((n : ℝ) - (j : ℝ)) := by
    rw [empiricalCPIWeight_apply, div_mul_eq_div_div]
    ring
  rw [hterm]
  exact sq_pos_of_pos (div_pos (empiricalCPIWeight_record_pos hr hj1 hjn hα)
    (sub_pos.mpr (Nat.cast_lt.mpr hjn)))

/-! ### 2. Riemann Sum Convergence, Positivity of $c_k$, and Lyapunov Ratio Asymptotics -/

private lemma continuousAt_lyapunovIntegrand {c x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ContinuousAt (fun y : ℝ ↦ (Real.log y / (1 - 1 / y)) * (1 + c * (1 - y))) x := by
  have hden : 1 - 1 / x ≠ 0 := by
    have hsub : 1 - x ≠ 0 := (sub_pos.mpr hx1).ne'
    have hrew : 1 - 1 / x = -(1 - x) / x := by field_simp [hx0.ne']; ring
    rw [hrew]
    exact div_ne_zero (neg_ne_zero.mpr hsub) hx0.ne'
  have h1 : ContinuousAt (fun y : ℝ ↦ 1 - 1 / y) x :=
    continuousAt_const.sub (continuousAt_const.div continuousAt_id hx0.ne')
  have h2 : ContinuousAt (fun y : ℝ ↦ Real.log y / (1 - 1 / y)) x :=
    (Real.continuousAt_log hx0.ne').div h1 hden
  have h3 : ContinuousAt (fun y : ℝ ↦ 1 + c * (1 - y)) x :=
    continuousAt_const.add (continuousAt_const.mul (continuousAt_const.sub continuousAt_id))
  exact h2.mul h3

private lemma integrable_finset_sum_fun {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ _
  | cons a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := funext fun _ ↦ Finset.sum_cons _
    rw [h1]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hrest : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have h1 : (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := funext fun _ ↦ Finset.sum_cons _
    rw [h1, Finset.sum_cons, integral_add (hf a (Finset.mem_cons_self a s)) hrest,
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

private lemma pairwiseDisjoint_dyadic_Ico (n : ℕ) :
    Set.PairwiseDisjoint (Finset.Ico 1 n : Set ℕ) fun j ↦
      Set.Ico ((j : ℝ) / (n : ℝ)) (((j + 1 : ℕ) : ℝ) / (n : ℝ)) := by
  intro j₁ hj₁ j₂ hj₂ hne
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 < n := by
      have := Finset.mem_Ico.mp hj₁
      omega
    exact Nat.cast_pos.mpr (by omega)
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : ((j₁ + 1 : ℕ) : ℝ) / (n : ℝ) ≤ (j₂ : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hn_pos.le
    linarith [hx₁.2, hx₂.1]
  · have hle : ((j₂ + 1 : ℕ) : ℝ) / (n : ℝ) ≤ (j₁ : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hn_pos.le
    linarith [hx₂.2, hx₁.1]

/-- Positivity of the integral constant $c_k$ for all $k \in \mathbb{N}$, $r \ge 1$, and
$|\alpha| \le 1$. -/
theorem lyapunovLimitConst_pos (k : ℕ) {r : ℕ} {α : ℝ} (hr : 1 ≤ r) (hα : |α| ≤ 1) :
    0 < lyapunovLimitConst k r α := by
  let c : ℝ := α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)
  have hc : |c| < 1 := abs_alpha_mul_record_coeff_lt_one hr hα
  let g : ℝ → ℝ := fun x ↦ (Real.log x / (1 - 1 / x)) * (1 + c * (1 - x))
  have hfun : (fun x : ℝ ↦ (Real.log x / (1 - 1 / x)) ^ k * (1 + c * (1 - x)) ^ k) =
      fun x ↦ (g x) ^ k := by
    ext x
    dsimp only [g]
    rw [mul_pow]
  rw [lyapunovLimitConst_def]
  change 0 < ∫ x in Set.Ioo (0 : ℝ) 1,
    (Real.log x / (1 - 1 / x)) ^ k * (1 + c * (1 - x)) ^ k
  rw [hfun]
  have hg_cont : ContinuousOn (fun x ↦ (g x) ^ k) (Set.Ioo (0 : ℝ) 1) := fun x hx ↦
    ((continuousAt_lyapunovIntegrand hx.1 hx.2).pow k).continuousWithinAt
  have hg_int : IntegrableOn (fun x ↦ (g x) ^ k) (Set.Ioo (0 : ℝ) 1) volume := by
    refine Integrable.mono' (integrableOn_const (C := (2 : ℝ) ^ k) (hs := measure_Ioo_lt_top.ne))
      (hg_cont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    obtain ⟨hlo, hhi⟩ := lyapunovIntegrand_bounds hc hx.1 hx.2
    have hnn : 0 ≤ g x := le_trans (mul_nonneg (sub_pos.mpr hc).le hx.1.le) hlo
    rw [Real.norm_of_nonneg (pow_nonneg hnn k)]
    exact pow_le_pow_left₀ hnn hhi k
  have hsub : Set.Ioo (1 / 2 : ℝ) 1 ⊆ Set.Ioo (0 : ℝ) 1 :=
    Set.Ioo_subset_Ioo (by norm_num) le_rfl
  have hstep1 : ∫ x in Set.Ioo (1 / 2 : ℝ) 1, (g x) ^ k ≤
      ∫ x in Set.Ioo (0 : ℝ) 1, (g x) ^ k := by
    refine setIntegral_mono_set hg_int ?_ (Eventually.of_forall hsub)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    obtain ⟨hlo, _⟩ := lyapunovIntegrand_bounds hc hx.1 hx.2
    exact pow_nonneg (le_trans (mul_nonneg (sub_pos.mpr hc).le hx.1.le) hlo) k
  have hstep2 : ∫ x in Set.Ioo (1 / 2 : ℝ) 1, ((1 - |c|) / 2) ^ k ≤
      ∫ x in Set.Ioo (1 / 2 : ℝ) 1, (g x) ^ k := by
    refine setIntegral_mono_on
      (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      (hg_int.mono_set hsub) measurableSet_Ioo fun x hx ↦ ?_
    obtain ⟨hlo, _⟩ := lyapunovIntegrand_bounds hc (lt_trans (by norm_num) hx.1) hx.2
    have h1 : (1 - |c|) / 2 ≤ g x := by
      have hc_pos : 0 < 1 - |c| := sub_pos.mpr hc
      nlinarith [hx.1]
    exact pow_le_pow_left₀ (by linarith [sub_pos.mpr hc]) h1 k
  have hconst_pos : 0 < ∫ x in Set.Ioo (1 / 2 : ℝ) 1, ((1 - |c|) / 2) ^ k := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by norm_num)]
    have hc_pos : 0 < 1 - |c| := sub_pos.mpr hc
    positivity
  linarith

/-- Riemann-sum convergence of the $k$-th power moment summands to `lyapunovLimitConst k r α`. -/
theorem tendsto_riemannSum_lyapunovIntegrand (k : ℕ) {r : ℕ} {α : ℝ} (hr : 1 ≤ r) (hα : |α| ≤ 1) :
    Tendsto
      (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ j ∈ Finset.Ico 1 n,
        (Real.log ((j : ℝ) / (n : ℝ)) / (1 - 1 / ((j : ℝ) / (n : ℝ)))) ^ k *
          (1 + α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1) * (1 - (j : ℝ) / (n : ℝ))) ^ k)
      atTop (𝓝 (lyapunovLimitConst k r α)) := by
  let c : ℝ := α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)
  have hc : |c| < 1 := abs_alpha_mul_record_coeff_lt_one hr hα
  let g : ℝ → ℝ := fun x ↦ (Real.log x / (1 - 1 / x)) * (1 + c * (1 - x))
  let I : ℕ → ℕ → Set ℝ := fun n j ↦
    Set.Ico ((j : ℝ) / (n : ℝ)) (((j + 1 : ℕ) : ℝ) / (n : ℝ))
  let F : ℕ → ℝ → ℝ := fun n x ↦
    ∑ j ∈ Finset.Ico 1 n, (I n j).indicator (fun _ ↦ (g ((j : ℝ) / (n : ℝ))) ^ k) x
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    intro n
    refine (Finset.measurable_sum _ fun j _ ↦ ?_).aestronglyMeasurable
    exact measurable_const.indicator measurableSet_Ico
  have hF_bound : ∀ n : ℕ, ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ‖F n x‖ ≤ (2 : ℝ) ^ k := by
    intro n
    refine Eventually.of_forall fun x ↦ ?_
    by_cases hex : ∃ j ∈ Finset.Ico 1 n, x ∈ I n j
    · obtain ⟨j, hj, hxj⟩ := hex
      have hval : F n x = (g ((j : ℝ) / (n : ℝ))) ^ k := by
        dsimp only [F]
        rw [Finset.sum_eq_single j]
        · exact Set.indicator_of_mem hxj _
        · intro m hm hmj
          have hdisj := pairwiseDisjoint_dyadic_Ico n hm hj hmj
          exact Set.indicator_of_notMem (Set.disjoint_right.mp hdisj hxj) _
        · intro hnot
          exact absurd hj hnot
      rw [hval]
      obtain ⟨hj1, hjn⟩ := Finset.mem_Ico.mp hj
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
      have hx0 : 0 < (j : ℝ) / (n : ℝ) := div_pos hj_pos hn_pos
      have hx1 : (j : ℝ) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hjn)
      obtain ⟨hlo, hhi⟩ := lyapunovIntegrand_bounds hc hx0 hx1
      have hnn : 0 ≤ g ((j : ℝ) / (n : ℝ)) :=
        le_trans (mul_nonneg (sub_pos.mpr hc).le hx0.le) hlo
      rw [Real.norm_of_nonneg (pow_nonneg hnn k)]
      exact pow_le_pow_left₀ hnn hhi k
    · push Not at hex
      have hval : F n x = 0 := by
        dsimp only [F]
        exact Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem (hex j hj) _
      rw [hval, norm_zero]
      positivity
  have hF_lim : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      Tendsto (fun n : ℕ ↦ F n x) atTop (𝓝 ((g x) ^ k)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hfloor_lim : Tendsto (fun n : ℕ ↦ ((⌊(n : ℝ) * x⌋₊ : ℝ) / (n : ℝ))) atTop (𝓝 x) := by
      have hlo_lim : Tendsto (fun n : ℕ ↦ x - 1 / (n : ℝ)) atTop (𝓝 x) := by
        have hinv : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) := by
          simp_rw [one_div]
          exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        simpa only [sub_zero] using tendsto_const_nhds.sub hinv
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hlt : (n : ℝ) * x < (⌊(n : ℝ) * x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        rw [le_div_iff₀ hn_pos]
        have hmul : (x - 1 / (n : ℝ)) * (n : ℝ) = (n : ℝ) * x - 1 := by
          field_simp [hn_pos.ne']
        linarith
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hle : (⌊(n : ℝ) * x⌋₊ : ℝ) ≤ (n : ℝ) * x :=
          Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hx.1.le)
        exact (div_le_iff₀ hn_pos).mpr (by linarith)
    have hcomp : Tendsto (fun n : ℕ ↦ (g ((⌊(n : ℝ) * x⌋₊ : ℝ) / (n : ℝ))) ^ k)
        atTop (𝓝 ((g x) ^ k)) :=
      ((continuousAt_lyapunovIntegrand hx.1 hx.2).pow k).tendsto.comp hfloor_lim
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / x)
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn_gt : 1 / x < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
    have hnx_gt : 1 < (n : ℝ) * x := (div_lt_iff₀ hx.1).mp hn_gt
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 0 < 1 / x := div_pos one_pos hx.1
      linarith
    let j : ℕ := ⌊(n : ℝ) * x⌋₊
    have hj1 : 1 ≤ j := Nat.le_floor (by exact_mod_cast hnx_gt.le)
    have hjn : j < n := by
      have hle : (j : ℝ) ≤ (n : ℝ) * x :=
        Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hx.1.le)
      have hlt : (j : ℝ) < (n : ℝ) := lt_of_le_of_lt hle (by nlinarith [hx.2])
      exact Nat.cast_lt.mp hlt
    have hj_mem : j ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨hj1, hjn⟩
    have hxj : x ∈ I n j := by
      refine ⟨(div_le_iff₀ hn_pos).mpr ?_, (lt_div_iff₀ hn_pos).mpr ?_⟩
      · have := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hx.1.le)
        linarith
      · have := Nat.lt_floor_add_one ((n : ℝ) * x)
        push_cast
        linarith
    symm
    dsimp only [F]
    rw [Finset.sum_eq_single j]
    · exact Set.indicator_of_mem hxj _
    · intro m hm hmj
      have hdisj := pairwiseDisjoint_dyadic_Ico n hm hj_mem hmj
      exact Set.indicator_of_notMem (Set.disjoint_right.mp hdisj hxj) _
    · intro hnot
      exact absurd hj_mem hnot
  have hDCT := MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ (2 : ℝ) ^ k)
    hF_meas (integrableOn_const (hs := measure_Ioo_lt_top.ne)) hF_bound hF_lim
  have hF_int : ∀ n : ℕ, ∫ x in Set.Ioo (0 : ℝ) 1, F n x =
      (1 / (n : ℝ)) * ∑ j ∈ Finset.Ico 1 n,
        (Real.log ((j : ℝ) / (n : ℝ)) / (1 - 1 / ((j : ℝ) / (n : ℝ)))) ^ k *
          (1 + c * (1 - (j : ℝ) / (n : ℝ))) ^ k := by
    intro n
    dsimp only [F]
    rw [integral_finset_sum_fun]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      obtain ⟨hj1, hjn⟩ := Finset.mem_Ico.mp hj
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsub : I n j ⊆ Set.Ioo (0 : ℝ) 1 := by
        intro x hx
        refine ⟨lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr (by omega)) hn_pos) hx.1,
          lt_of_lt_of_le hx.2 ?_⟩
        exact (div_le_one hn_pos).mpr (Nat.cast_le.mpr (by omega))
      rw [MeasureTheory.setIntegral_indicator measurableSet_Ico, Set.inter_eq_right.mpr hsub,
        MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico]
      have hlen : (((j + 1 : ℕ) : ℝ) / (n : ℝ)) - ((j : ℝ) / (n : ℝ)) = 1 / (n : ℝ) := by
        push_cast
        ring
      rw [hlen, ENNReal.toReal_ofReal (by positivity)]
      dsimp only [g]
      rw [mul_pow]
    · intro j _
      exact (integrableOn_const (hs := measure_Ioo_lt_top.ne)).indicator measurableSet_Ico
  have hlim_eq : ∫ x in Set.Ioo (0 : ℝ) 1, (g x) ^ k = lyapunovLimitConst k r α := by
    rw [lyapunovLimitConst_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    dsimp only [g, c]
    rw [mul_pow]
  rw [← hlim_eq]
  exact hDCT.congr hF_int

/-- Scaled second-moment asymptotic:
$n \theta_2^2 \mathrm{Var}[\widehat{I}(F_{R_{[r]}}, F_Y)] \to c_2$ as $n \to \infty$. -/
theorem tendsto_scaled_variance_empiricalCPIRecord_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {θ₂ α : ℝ} {r : ℕ}
    (hθ₂ : 0 < θ₂) (hα : |α| ≤ 1) (hr : 1 ≤ r)
    (hindep : ProbabilityTheory.iIndepFun Y P)
    (hlaw : ∀ i : ℕ, ProbabilityTheory.HasLaw (Y i) (ProbabilityTheory.expMeasure θ₂) P) :
    Tendsto
      (fun n : ℕ ↦ (n : ℝ) * θ₂ ^ 2 *
        ProbabilityTheory.variance (fun ω ↦ empiricalCPIRecord r n α (fun k ↦ Y k ω)) P)
      atTop (𝓝 (lyapunovLimitConst 2 r α)) := by
  refine (tendsto_riemannSum_lyapunovIntegrand 2 hr hα).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [variance_empiricalCPIRecord_expMeasure hθ₂ hr (hindep.precomp Fin.val_injective)
    (fun i ↦ hlaw i.1)]
  have hmul : (n : ℝ) * θ₂ ^ 2 * (1 / θ₂ ^ 2) = (n : ℝ) := by field_simp [hθ₂.ne']
  rw [← mul_assoc, hmul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨hj1, hjn⟩ := Finset.mem_Ico.mp hj
  have hterm : ((j : ℝ) / ((n : ℝ) * ((n : ℝ) - (j : ℝ)))) * (-Real.log ((j : ℝ) / (n : ℝ))) *
        (1 + α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1) * (1 - (j : ℝ) / (n : ℝ))) =
      empiricalCPIWeight n (α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)) j / ((n : ℝ) - (j : ℝ)) := by
    rw [empiricalCPIWeight_apply, div_mul_eq_div_div]
    ring
  rw [hterm, expWeight_div_sub_eq_lyapunov hj1 hjn, mul_pow, mul_pow]
  field_simp [hn_pos.ne']

/-- Scaled third absolute central moment asymptotic:
$n^2 \theta_2^3 \sum_{j=1}^{n-1} \alpha_{j,3} \to 2 e^{-1} (6 - e) c_3$ as $n \to \infty$. -/
theorem tendsto_scaled_sum_thirdCentralMoment_expMeasure {θ₂ α : ℝ} {r : ℕ}
    (hθ₂ : 0 < θ₂) (hα : |α| ≤ 1) (hr : 1 ≤ r) :
    Tendsto
      (fun n : ℕ ↦ (n : ℝ) ^ 2 * θ₂ ^ 3 *
        ∑ j ∈ Finset.Ico 1 n,
          2 * Real.exp (-1) * (6 - Real.exp 1) *
            ((1 / θ₂) * (empiricalCPIWeight n (α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)) j /
              ((n : ℝ) - (j : ℝ)))) ^ 3)
      atTop (𝓝 (2 * Real.exp (-1) * (6 - Real.exp 1) * lyapunovLimitConst 3 r α)) := by
  have hlim := (tendsto_riemannSum_lyapunovIntegrand 3 hr hα).const_mul
    (2 * Real.exp (-1) * (6 - Real.exp 1))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨hj1, hjn⟩ := Finset.mem_Ico.mp hj
  rw [expWeight_div_sub_eq_lyapunov hj1 hjn, mul_pow, mul_pow, mul_pow]
  field_simp [hn_pos.ne', hθ₂.ne']

/-- Lyapunov $2 + 1 = 3$ moment sum convergence:
$\left(\sum_{j=1}^{n-1} \alpha_{j,3}\right) / \left(\sum_{j=1}^{n-1} \alpha_{j,2}\right)^{3/2}
\to 0$ as $n \to \infty$. -/
theorem tendsto_lyapunovSum_expMeasure {θ₂ α : ℝ} {r : ℕ}
    (hθ₂ : 0 < θ₂) (hα : |α| ≤ 1) (hr : 1 ≤ r) :
    Tendsto
      (fun n : ℕ ↦
        (∑ j ∈ Finset.Ico 1 n,
            2 * Real.exp (-1) * (6 - Real.exp 1) *
              ((1 / θ₂) * (empiricalCPIWeight n (α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)) j /
                ((n : ℝ) - (j : ℝ)))) ^ 3) /
          (Real.sqrt (∑ j ∈ Finset.Ico 1 n,
            ((1 / θ₂) * (empiricalCPIWeight n (α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)) j /
              ((n : ℝ) - (j : ℝ)))) ^ 2)) ^ 3)
      atTop (𝓝 0) := by
  let c : ℝ := α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)
  let A2 : ℕ → ℝ := fun n ↦
    ∑ j ∈ Finset.Ico 1 n, ((1 / θ₂) * (empiricalCPIWeight n c j / ((n : ℝ) - (j : ℝ)))) ^ 2
  let A3 : ℕ → ℝ := fun n ↦
    ∑ j ∈ Finset.Ico 1 n,
      2 * Real.exp (-1) * (6 - Real.exp 1) *
        ((1 / θ₂) * (empiricalCPIWeight n c j / ((n : ℝ) - (j : ℝ)))) ^ 3
  have hA2_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * θ₂ ^ 2 * A2 n) atTop
      (𝓝 (lyapunovLimitConst 2 r α)) := by
    refine (tendsto_riemannSum_lyapunovIntegrand 2 hr hα).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    dsimp only [A2, c]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hj1, hjn⟩ := Finset.mem_Ico.mp hj
    rw [expWeight_div_sub_eq_lyapunov hj1 hjn, mul_pow, mul_pow, mul_pow]
    field_simp [hn_pos.ne', hθ₂.ne']
  have hA3_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * θ₂ ^ 3 * A3 n) atTop
      (𝓝 (2 * Real.exp (-1) * (6 - Real.exp 1) * lyapunovLimitConst 3 r α)) :=
    tendsto_scaled_sum_thirdCentralMoment_expMeasure hθ₂ hα hr
  have hc2_pos : 0 < lyapunovLimitConst 2 r α := lyapunovLimitConst_pos 2 hr hα
  have hden_lim : Tendsto (fun n : ℕ ↦ (Real.sqrt ((n : ℝ) * θ₂ ^ 2 * A2 n)) ^ 3) atTop
      (𝓝 ((Real.sqrt (lyapunovLimitConst 2 r α)) ^ 3)) :=
    (Real.continuous_sqrt.tendsto _ |>.comp hA2_lim).pow 3
  have hden_ne : (Real.sqrt (lyapunovLimitConst 2 r α)) ^ 3 ≠ 0 :=
    pow_ne_zero 3 (Real.sqrt_pos.mpr hc2_pos).ne'
  have hinv_sqrt : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hprod : Tendsto
      (fun n : ℕ ↦
        ((n : ℝ) ^ 2 * θ₂ ^ 3 * A3 n) / (Real.sqrt ((n : ℝ) * θ₂ ^ 2 * A2 n)) ^ 3 *
          (Real.sqrt (n : ℝ))⁻¹)
      atTop
      (𝓝 ((2 * Real.exp (-1) * (6 - Real.exp 1) * lyapunovLimitConst 3 r α) /
        (Real.sqrt (lyapunovLimitConst 2 r α)) ^ 3 * 0)) :=
    (hA3_lim.div hden_lim hden_ne).mul hinv_sqrt
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA2_pos : 0 < A2 n := by
    refine Finset.sum_pos (fun j hj ↦ ?_) ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
    obtain ⟨hj1, hjn⟩ := Finset.mem_Ico.mp hj
    exact sq_pos_of_pos (mul_pos (one_div_pos.mpr hθ₂)
      (div_pos (empiricalCPIWeight_record_pos hr hj1 hjn hα)
        (sub_pos.mpr (Nat.cast_lt.mpr hjn))))
  have hsqrt_split : Real.sqrt ((n : ℝ) * θ₂ ^ 2 * A2 n) =
      Real.sqrt (n : ℝ) * θ₂ * Real.sqrt (A2 n) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hn_pos.le, Real.sqrt_sq hθ₂.le]
  have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqrt_A2_pos : 0 < Real.sqrt (A2 n) := Real.sqrt_pos.mpr hA2_pos
  have hsq_n : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  rw [hsqrt_split, mul_pow, mul_pow]
  have hpow4 : Real.sqrt (n : ℝ) ^ 3 * Real.sqrt (n : ℝ) = (n : ℝ) ^ 2 := by
    calc
      Real.sqrt (n : ℝ) ^ 3 * Real.sqrt (n : ℝ) = (Real.sqrt (n : ℝ) ^ 2) ^ 2 := by ring
      _ = (n : ℝ) ^ 2 := by rw [hsq_n]
  calc
    (n : ℝ) ^ 2 * θ₂ ^ 3 * A3 n / (Real.sqrt (n : ℝ) ^ 3 * θ₂ ^ 3 * Real.sqrt (A2 n) ^ 3) *
        (Real.sqrt (n : ℝ))⁻¹
        = (n : ℝ) ^ 2 * θ₂ ^ 3 * A3 n /
            ((Real.sqrt (n : ℝ) ^ 3 * Real.sqrt (n : ℝ)) * θ₂ ^ 3 * Real.sqrt (A2 n) ^ 3) := by
          field_simp [hsqrt_n_pos.ne', hθ₂.ne', hsqrt_A2_pos.ne']
    _ = (n : ℝ) ^ 2 * θ₂ ^ 3 * A3 n / ((n : ℝ) ^ 2 * θ₂ ^ 3 * Real.sqrt (A2 n) ^ 3) := by
          rw [hpow4]
    _ = A3 n / Real.sqrt (A2 n) ^ 3 := by
          field_simp [hn_pos.ne', hθ₂.ne', hsqrt_A2_pos.ne']

/-- Cube-root Lyapunov ratio convergence:
$\left(\sum_{j=1}^{n-1} \alpha_{j,3}\right)^{1/3} /
\left(\sum_{j=1}^{n-1} \alpha_{j,2}\right)^{1/2} \to 0$ as $n \to \infty$. -/
theorem tendsto_lyapunovRatio_expMeasure {θ₂ α : ℝ} {r : ℕ}
    (hθ₂ : 0 < θ₂) (hα : |α| ≤ 1) (hr : 1 ≤ r) :
    Tendsto
      (fun n : ℕ ↦
        (∑ j ∈ Finset.Ico 1 n,
            2 * Real.exp (-1) * (6 - Real.exp 1) *
              ((1 / θ₂) * (empiricalCPIWeight n (α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)) j /
                ((n : ℝ) - (j : ℝ)))) ^ 3) ^ ((1 : ℝ) / 3) /
          (∑ j ∈ Finset.Ico 1 n,
            ((1 / θ₂) * (empiricalCPIWeight n (α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)) j /
              ((n : ℝ) - (j : ℝ)))) ^ 2) ^ ((1 : ℝ) / 2))
      atTop (𝓝 0) := by
  have hsum := tendsto_lyapunovSum_expMeasure (θ₂ := θ₂) (α := α) (r := r) hθ₂ hα hr
  have hrpow : Tendsto
      (fun n : ℕ ↦
        ((∑ j ∈ Finset.Ico 1 n,
            2 * Real.exp (-1) * (6 - Real.exp 1) *
              ((1 / θ₂) * (empiricalCPIWeight n (α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)) j /
                ((n : ℝ) - (j : ℝ)))) ^ 3) /
          (Real.sqrt (∑ j ∈ Finset.Ico 1 n,
            ((1 / θ₂) * (empiricalCPIWeight n (α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)) j /
              ((n : ℝ) - (j : ℝ)))) ^ 2)) ^ 3) ^ ((1 : ℝ) / 3))
      atTop (𝓝 ((0 : ℝ) ^ ((1 : ℝ) / 3))) :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 3)).tendsto 0 |>.comp hsum
  rw [Real.zero_rpow (by norm_num)] at hrpow
  refine hrpow.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  let c : ℝ := α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)
  let A2 : ℝ :=
    ∑ j ∈ Finset.Ico 1 n, ((1 / θ₂) * (empiricalCPIWeight n c j / ((n : ℝ) - (j : ℝ)))) ^ 2
  let A3 : ℝ :=
    ∑ j ∈ Finset.Ico 1 n,
      2 * Real.exp (-1) * (6 - Real.exp 1) *
        ((1 / θ₂) * (empiricalCPIWeight n c j / ((n : ℝ) - (j : ℝ)))) ^ 3
  have h6e : 0 < 6 - Real.exp 1 := by linarith [Real.exp_one_lt_d9]
  have hA3_nn : 0 ≤ A3 := by
    refine Finset.sum_nonneg fun j hj ↦ ?_
    obtain ⟨hj1, hjn⟩ := Finset.mem_Ico.mp hj
    have hw : 0 < empiricalCPIWeight n c j := empiricalCPIWeight_record_pos hr hj1 hjn hα
    have hsub : 0 < (n : ℝ) - (j : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hjn)
    positivity
  have hA2_nn : 0 ≤ A2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  change (A3 / (Real.sqrt A2) ^ 3) ^ ((1 : ℝ) / 3) = A3 ^ ((1 : ℝ) / 3) / A2 ^ ((1 : ℝ) / 2)
  rw [Real.div_rpow hA3_nn (pow_nonneg (Real.sqrt_nonneg _) 3),
    ← Real.rpow_natCast (Real.sqrt A2) 3, ← Real.rpow_mul (Real.sqrt_nonneg A2),
    Nat.cast_ofNat, mul_one_div_cancel (by norm_num : (3 : ℝ) ≠ 0), Real.rpow_one,
    Real.sqrt_eq_rpow]

/-! ### 3. Asymptotic Normality (Lyapunov Central Limit Theorem) -/

/-- **Lyapunov central limit theorem for the empirical cumulative past inaccuracy**: for i.i.d.
$\mathrm{Exp}(\theta_2)$ random variables $Y_0, Y_1, \dots$ ($\theta_2 > 0$, $|\alpha| \le 1$,
$r \ge 1$), the standardized empirical CPI `standardizedEmpiricalCPIRecord r n α P Y` converges in
distribution to a standard normal variable `gaussianReal 0 1` as $n \to \infty$. -/
theorem tendstoInDistribution_standardizedEmpiricalCPIRecord_expMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {θ₂ α : ℝ} {r : ℕ}
    (hθ₂ : 0 < θ₂) (hα : |α| ≤ 1) (hr : 1 ≤ r)
    (hindep : ProbabilityTheory.iIndepFun Y P)
    (hlaw : ∀ i : ℕ, ProbabilityTheory.HasLaw (Y i) (ProbabilityTheory.expMeasure θ₂) P)
    (hZ : ProbabilityTheory.HasLaw Z (ProbabilityTheory.gaussianReal 0 1) P') :
    MeasureTheory.TendstoInDistribution
      (fun n ω ↦ standardizedEmpiricalCPIRecord r n α P Y ω) atTop Z (fun _ ↦ P) P' := by
  let c : ℝ := α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)
  let a : ℕ → ℕ → ℝ := fun n j ↦
    (1 / θ₂) * (empiricalCPIWeight n c (j + 1) / ((n : ℝ) - ((j + 1 : ℕ) : ℝ)))
  let s : ℕ → ℝ := fun n ↦
    Real.sqrt (ProbabilityTheory.variance (fun ω' ↦ empiricalCPIRecord r n α (fun k ↦ Y k ω')) P)
  let W : (n : ℕ) → ℕ → Ω → ℝ := fun n j ω ↦
    if h : j + 1 < n then
      ProbabilityTheory.expOrderSpacings (fun i : Fin n ↦ Y i ω) ⟨j + 1, h⟩ *
        empiricalCPIWeight n c (j + 1)
    else 0
  let X : (n : ℕ) → ℕ → Ω → ℝ := fun n j ω ↦ (W n j ω - a n j) / s n
  have hindep_fin : ∀ n : ℕ, ProbabilityTheory.iIndepFun (fun i : Fin n ↦ Y i) P := fun n ↦
    hindep.precomp Fin.val_injective
  have hlaw_fin : ∀ n : ℕ, ∀ i : Fin n,
      ProbabilityTheory.HasLaw (Y i) (ProbabilityTheory.expMeasure θ₂) P :=
    fun _ i ↦ hlaw i.1
  have hW_law : ∀ n : ℕ, ∀ j < n - 1,
      ProbabilityTheory.HasLaw (W n j)
        (ProbabilityTheory.expMeasure
          (θ₂ * ((n - (j + 1) : ℕ) : ℝ) / empiricalCPIWeight n c (j + 1))) P := by
    intro n j hj
    have hlt : j + 1 < n := by omega
    have hWeq : W n j = fun ω ↦
        ProbabilityTheory.expOrderSpacings (fun i : Fin n ↦ Y i ω) ⟨j + 1, hlt⟩ *
          empiricalCPIWeight n c (j + 1) := by
      ext ω
      simp [W, hlt]
    rw [hWeq]
    exact hasLaw_expOrderSpacings_mul_weight_expMeasure hθ₂ hα hr (by omega) hlt
      (hindep_fin n) (hlaw_fin n)
  have hrate_pos : ∀ n : ℕ, ∀ j < n - 1,
      0 < θ₂ * ((n - (j + 1) : ℕ) : ℝ) / empiricalCPIWeight n c (j + 1) := by
    intro n j hj
    exact div_pos (mul_pos hθ₂ (Nat.cast_pos.mpr (by omega)))
      (empiricalCPIWeight_record_pos hr (by omega) (by omega) hα)
  have hW_mean : ∀ n : ℕ, ∀ j < n - 1, ∫ ω, W n j ω ∂P = a n j := by
    intro n j hj
    have hlt : j + 1 < n := by omega
    rw [(hW_law n j hj).integral_eq, TauCeti.Probability.integral_id_expMeasure (hrate_pos n j hj),
      inv_div, Nat.cast_sub hlt.le, div_mul_eq_div_div]
    dsimp only [a]
    ring
  have hW_var : ∀ n : ℕ, ∀ j < n - 1, ∫ ω, (W n j ω - a n j) ^ 2 ∂P = (a n j) ^ 2 := by
    intro n j hj
    have hlt : j + 1 < n := by omega
    have hmem : MemLp (W n j) 2 P :=
      (hW_law n j hj).memLp (TauCeti.Probability.memLp_id_expMeasure (hrate_pos n j hj))
    have hv : ProbabilityTheory.variance (W n j) P = ∫ ω, (W n j ω - a n j) ^ 2 ∂P := by
      rw [ProbabilityTheory.variance_eq_integral hmem.aemeasurable, hW_mean n j hj]
    rw [← hv, (hW_law n j hj).variance_eq,
      TauCeti.Probability.variance_id_expMeasure (hrate_pos n j hj),
      ← inv_pow, inv_div, Nat.cast_sub hlt.le, div_mul_eq_div_div]
    dsimp only [a]
    ring
  have hW_m3_int : ∀ n : ℕ, ∀ j < n - 1, Integrable (fun ω ↦ |W n j ω - a n j| ^ (3 : ℕ)) P := by
    intro n j hj
    rw [← hW_mean n j hj]
    exact integrable_abs_sub_mean_pow_three_of_hasLaw_expMeasure (hrate_pos n j hj)
      (hW_law n j hj)
  have hW_m3 : ∀ n : ℕ, ∀ j < n - 1,
      ∫ ω, |W n j ω - a n j| ^ (3 : ℕ) ∂P =
        2 * Real.exp (-1) * (6 - Real.exp 1) * (a n j) ^ 3 := by
    intro n j hj
    rw [← hW_mean n j hj]
    exact integral_abs_sub_mean_pow_three_of_hasLaw_expMeasure (hrate_pos n j hj) (hW_law n j hj)
  have hs_pos : ∀ n : ℕ, 2 ≤ n → 0 < s n := fun n hn ↦
    Real.sqrt_pos.mpr
      (variance_empiricalCPIRecord_expMeasure_pos hθ₂ hα hr hn (hindep_fin n) (hlaw_fin n))
  have hs_sq : ∀ n : ℕ, (s n) ^ 2 = ∑ j ∈ Finset.range (n - 1), (a n j) ^ 2 := by
    intro n
    dsimp only [s]
    rw [Real.sq_sqrt (ProbabilityTheory.variance_nonneg _ _),
      variance_empiricalCPIRecord_expMeasure hθ₂ hr (hindep_fin n) (hlaw_fin n),
      ← sum_range_sub_one_eq_sum_Ico, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [a, c]
    rw [empiricalCPIWeight_apply, div_mul_eq_div_div, mul_pow]
    ring
  have hmean_sum : ∀ n : ℕ,
      ∫ ω', empiricalCPIRecord r n α (fun k ↦ Y k ω') ∂P = ∑ j ∈ Finset.range (n - 1), a n j := by
    intro n
    rw [integral_empiricalCPIRecord_expMeasure hθ₂ hr (hindep_fin n) (hlaw_fin n),
      ← sum_range_sub_one_eq_sum_Ico, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [a, c]
    rw [empiricalCPIWeight_apply, div_mul_eq_div_div]
    ring
  have hsum_eq : (fun n ω ↦ ∑ j ∈ Finset.range (n - 1), X n j ω) =
      fun n ω ↦ standardizedEmpiricalCPIRecord r n α P Y ω := by
    ext n ω
    rw [standardizedEmpiricalCPIRecord_apply, hmean_sum n,
      empiricalCPIRecord_eq_sum_expOrderSpacings hr n α]
    dsimp only [X]
    rw [← Finset.sum_div, Finset.sum_sub_distrib]
    congr 2
    rw [← sum_fin_sub_one_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlt : j.1 + 1 < n := by omega
    simp [W, hlt, c]
  have hX_meas : ∀ n : ℕ, ∀ j < n - 1, AEStronglyMeasurable (X n j) P := by
    intro n j hj
    have hmul : X n j = fun ω ↦ (W n j ω - a n j) * (s n)⁻¹ := by
      ext ω
      simp [X, div_eq_mul_inv]
    rw [hmul]
    exact ((hW_law n j hj).aemeasurable.aestronglyMeasurable.sub
      aestronglyMeasurable_const).mul_const (s n)⁻¹
  have hX_int : ∀ n : ℕ, ∀ j < n - 1, Integrable (fun ω ↦ |X n j ω| ^ ((2 : ℝ) + 1)) P := by
    intro n j hj
    have hpow : (fun ω ↦ |X n j ω| ^ ((2 : ℝ) + 1)) =
        fun ω ↦ (|s n| ^ (3 : ℕ))⁻¹ * |W n j ω - a n j| ^ (3 : ℕ) := by
      ext ω
      have h3 : (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) := by norm_num
      rw [h3, Real.rpow_natCast]
      dsimp only [X]
      rw [abs_div, div_pow, div_eq_inv_mul]
    rw [hpow]
    exact (hW_m3_int n j hj).const_mul _
  have hX_mean : ∀ n : ℕ, ∀ j < n - 1, ∫ ω, X n j ω ∂P = 0 := by
    intro n j hj
    have hW_int : Integrable (W n j) P :=
      ((hW_law n j hj).memLp
        (TauCeti.Probability.memLp_id_expMeasure (hrate_pos n j hj))).integrable one_le_two
    dsimp only [X]
    rw [integral_div, integral_sub hW_int (integrable_const _), integral_const, probReal_univ,
      one_smul, hW_mean n j hj, sub_self, zero_div]
  have hX_indep : ∀ n : ℕ,
      ProbabilityTheory.iIndepFun ((Finset.range (n - 1)).restrict (X n)) P := by
    intro n
    have hsp_indep :=
      ProbabilityTheory.iIndepFun_expOrderSpacings_iid_expMeasure hθ₂ (hindep_fin n) (hlaw_fin n)
    let g : ↥(Finset.range (n - 1)) → Fin n := fun j ↦
      ⟨j.1 + 1, by have := Finset.mem_range.mp j.2; omega⟩
    have hg_inj : Function.Injective g := by
      intro i j hij
      ext
      have hval := congrArg Fin.val hij
      dsimp only [g] at hval
      omega
    have hpre := hsp_indep.precomp hg_inj
    have hcomp := hpre.comp
      (fun j u ↦ (u * empiricalCPIWeight n c (j.1 + 1) - a n j.1) / s n)
      (fun j ↦ ((measurable_id.mul_const _).sub measurable_const).div_const _)
    have heq_fn : (fun j : ↥(Finset.range (n - 1)) ↦
          (fun u ↦ (u * empiricalCPIWeight n c (j.1 + 1) - a n j.1) / s n) ∘
            fun ω ↦ ProbabilityTheory.expOrderSpacings (fun i : Fin n ↦ Y i ω) (g j)) =
        (Finset.range (n - 1)).restrict (X n) := by
      ext j ω
      have hlt : j.1 + 1 < n := by have := Finset.mem_range.mp j.2; omega
      simp [Finset.restrict, X, W, g, hlt]
    rwa [heq_fn] at hcomp
  have hX_var : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range (n - 1), ∫ ω, X n j ω ^ 2 ∂P)
      atTop (𝓝 ((1 : NNReal) : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hsp : 0 < s n := hs_pos n hn
    have hterm : ∀ j ∈ Finset.range (n - 1),
        ∫ ω, X n j ω ^ 2 ∂P = (a n j) ^ 2 / (s n) ^ 2 := by
      intro j hj
      dsimp only [X]
      simp_rw [div_pow]
      rw [integral_div, hW_var n j (Finset.mem_range.mp hj)]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← hs_sq n,
      div_self (sq_pos_of_pos hsp).ne']
    rfl
  have hX_lyap : Tendsto
      (fun n : ℕ ↦ ∑ j ∈ Finset.range (n - 1), ∫ ω, |X n j ω| ^ ((2 : ℝ) + 1) ∂P)
      atTop (𝓝 0) := by
    refine (tendsto_lyapunovSum_expMeasure (θ₂ := θ₂) (α := α) (r := r) hθ₂ hα hr).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hsp : 0 < s n := hs_pos n hn
    have hterm : ∀ j ∈ Finset.range (n - 1),
        ∫ ω, |X n j ω| ^ ((2 : ℝ) + 1) ∂P =
          (2 * Real.exp (-1) * (6 - Real.exp 1) * (a n j) ^ 3) / (s n) ^ 3 := by
      intro j hj
      have h3 : (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) := by norm_num
      simp_rw [h3, Real.rpow_natCast]
      dsimp only [X]
      simp_rw [abs_div, abs_of_pos hsp, div_pow]
      rw [integral_div, hW_m3 n j (Finset.mem_range.mp hj)]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    have hnum : ∑ j ∈ Finset.range (n - 1),
          2 * Real.exp (-1) * (6 - Real.exp 1) * (a n j) ^ 3 =
        ∑ j ∈ Finset.Ico 1 n,
          2 * Real.exp (-1) * (6 - Real.exp 1) *
            ((1 / θ₂) * (empiricalCPIWeight n c j / ((n : ℝ) - (j : ℝ)))) ^ 3 :=
      sum_range_sub_one_eq_sum_Ico fun j ↦
        2 * Real.exp (-1) * (6 - Real.exp 1) *
          ((1 / θ₂) * (empiricalCPIWeight n c j / ((n : ℝ) - (j : ℝ)))) ^ 3
    have hden : s n = Real.sqrt (∑ j ∈ Finset.Ico 1 n,
        ((1 / θ₂) * (empiricalCPIWeight n c j / ((n : ℝ) - (j : ℝ)))) ^ 2) := by
      have hsq : (s n) ^ 2 = ∑ j ∈ Finset.Ico 1 n,
          ((1 / θ₂) * (empiricalCPIWeight n c j / ((n : ℝ) - (j : ℝ)))) ^ 2 := by
        rw [hs_sq n]
        exact sum_range_sub_one_eq_sum_Ico fun j ↦
          ((1 / θ₂) * (empiricalCPIWeight n c j / ((n : ℝ) - (j : ℝ)))) ^ 2
      rw [← hsq, Real.sqrt_sq hsp.le]
    rw [hnum, hden]
  have hclt := ProbabilityTheory.tendstoInDistribution_sum_of_lyapunov
    (X := X) (k := fun n ↦ n - 1) (P := fun _ ↦ P) (Z := Z) (v := 1) (δ := 1)
    one_pos hX_meas hX_int hX_lyap hX_indep hX_mean hX_var hZ
  rwa [hsum_eq] at hclt

end Papers.arxiv_2009_01800
