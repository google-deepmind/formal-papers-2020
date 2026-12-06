module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Daneshi, A. Nezakati, S. Tahmasebi, M.
   Longobardi, "Inaccuracy measures for concomitants of GOS in Morgenstern family",
   arXiv:2009.01800 (v1), https://arxiv.org/abs/2009.01800. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.CumulativeEntropy
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2009_01800.Defs
public import TauCeti.Data.Fin.Tuple.Spacing
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Probability.ExtremeValue.OrderStatisticSpacing.ExponentialSpacings
import Mathlib.Probability.Moments.Covariance
import TauCeti.Probability.Distributions.Dirichlet.Moments
import TauCeti.Probability.Distributions.Dirichlet.Spacing
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Empirical Cumulative Past Inaccuracy, Moment Formulas, and Strong Consistency

This module formalizes Section 3 (Equations (30)–(36), Examples 10–11, and Theorem 1) of
Daneshi, Nezakati, Tahmasebi, and Longobardi (arXiv:2009.01800v1):

1. **Empirical CPI decomposition**: Expresses `empiricalCPI`, `empiricalCPIOrderStat`, and
   `empiricalCPIRecord` as exact linear combinations of empirical cumulative entropy and squared
   empirical cumulative entropy via `InformationTheory.empiricalCumulativeEntropy_eq_sum_spacings`
   and `InformationTheory.empiricalCumulativeEntropy_sq_eq_sum_spacings`.
2. **Example 10 (MTBGED with $\lambda = 1$)**: Proves the exact mean and variance formulas for
   i.i.d. `expMeasure θ₂` samples using Rényi's exponential order-statistic spacing theorem,
   establishes strict monotonicity in $\alpha$ and $\theta_2$, and proves variance convergence to
   $0$ as $n \to \infty$.
3. **Example 11 (MTBUD with $\theta_1 = \theta_2 = 1$)**: Proves the exact mean and true variance
   formulas for i.i.d. `uniformMeasure 0 1` samples using the Dirichlet joint law of uniform
   order-statistic spacings, establishes non-independence of uniform spacings and the strict
   inequality disproving the paper's independent-spacings variance formula for $n \ge 3$ (with an
   instantiated counterexample at $n = 3, r = 2, \alpha = 0$), and proves mean monotonicity in
   $\alpha$ and variance convergence to $0$.
4. **Theorem 1 (Strong consistency)**: Proves almost-sure convergence of `empiricalCPIRecord` to
   the population cumulative past inaccuracy
   `InformationTheory.cumulativePastInaccuracy (concomitantRecordCdf (cdf Q) α r) (cdf Q)`.

All proofs rely solely on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2009_01800

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators

/-! ### Helper lemmas for indexing and empirical CPI weights -/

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

private lemma sum_fin_sub_one_eq_sum_Ico {n : ℕ} (f : ℕ → ℝ) :
    ∑ j : Fin (n - 1), f (j.1 + 1) = ∑ j ∈ Finset.Ico 1 n, f j := by
  refine Finset.sum_bij (fun (j : Fin (n - 1)) _ ↦ j.1 + 1) ?_ ?_ ?_ ?_
  · intro j _
    rw [Finset.mem_Ico]
    omega
  · intro i _ j _ hij
    ext
    omega
  · intro m hm
    rw [Finset.mem_Ico] at hm
    exact ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
  · intro _ _
    rfl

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
  have hc := abs_record_coeff_lt_one hr
  calc
    |α| * |(2 : ℝ) ^ (1 - (r : ℤ)) - 1|
        ≤ 1 * |(2 : ℝ) ^ (1 - (r : ℤ)) - 1| :=
          mul_le_mul_of_nonneg_right hα (abs_nonneg _)
    _ = |(2 : ℝ) ^ (1 - (r : ℤ)) - 1| := one_mul _
    _ < 1 := hc

private lemma mul_neg_log_div_one_sub_le_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    x * (-Real.log x) / (1 - x) ≤ 1 := by
  have hlog : -Real.log x ≤ x⁻¹ - 1 := by
    rw [← Real.log_inv]
    exact Real.log_le_sub_one_of_pos (inv_pos.mpr hx0)
  have hmul : x * (-Real.log x) ≤ 1 - x := by
    calc
      x * (-Real.log x) ≤ x * (x⁻¹ - 1) := mul_le_mul_of_nonneg_left hlog hx0.le
      _ = 1 - x := by field_simp [hx0.ne']
  exact (div_le_one (sub_pos.mpr hx1)).mpr hmul

/-- Positivity of `empiricalCPIWeight n c j` for `1 ≤ j < n` and `|c| < 1`. -/
theorem empiricalCPIWeight_pos {n j : ℕ} {c : ℝ} (hj1 : 1 ≤ j) (hjn : j < n) (hc : |c| < 1) :
    0 < empiricalCPIWeight n c j := by
  rw [empiricalCPIWeight_apply]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt : (j : ℝ) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hjn)
  have hpos : 0 < (j : ℝ) / (n : ℝ) := div_pos hj_pos hn_pos
  have hlog : 0 < -Real.log ((j : ℝ) / (n : ℝ)) :=
    neg_pos.mpr (Real.log_neg hpos hlt)
  have hfac : 0 < 1 + c * (1 - (j : ℝ) / (n : ℝ)) := by
    have h1 : |c * (1 - (j : ℝ) / (n : ℝ))| < 1 := by
      rw [abs_mul, abs_of_pos (sub_pos.mpr hlt)]
      calc
        |c| * (1 - (j : ℝ) / (n : ℝ)) ≤ |c| * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg c)
        _ = |c| := mul_one _
        _ < 1 := hc
    linarith [(abs_lt.mp h1).1]
  exact mul_pos (mul_pos hpos hlog) hfac

/-- Positivity of the record empirical CPI weight for `1 ≤ r`, `1 ≤ j < n`, and `|α| ≤ 1`. -/
theorem empiricalCPIWeight_record_pos {r n j : ℕ} {α : ℝ} (hr : 1 ≤ r) (hj1 : 1 ≤ j)
    (hjn : j < n) (hα : |α| ≤ 1) :
    0 < empiricalCPIWeight n (α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)) j :=
  empiricalCPIWeight_pos hj1 hjn (abs_alpha_mul_record_coeff_lt_one hr hα)

/-- Uniform upper bound `empiricalCPIWeight n c j ≤ 2` for `1 ≤ j < n` and `|c| ≤ 1`. -/
theorem empiricalCPIWeight_le_two {n j : ℕ} {c : ℝ} (hj1 : 1 ≤ j) (hjn : j < n) (hc : |c| ≤ 1) :
    empiricalCPIWeight n c j ≤ 2 := by
  rw [empiricalCPIWeight_apply]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx0 : 0 < (j : ℝ) / (n : ℝ) := div_pos hj_pos hn_pos
  have hx1 : (j : ℝ) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hjn)
  have h1 : ((j : ℝ) / (n : ℝ)) * (-Real.log ((j : ℝ) / (n : ℝ))) ≤ 1 := by
    have hb := InformationTheory.neg_mul_log_le_one_sub ⟨hx0.le, hx1.le⟩
    linarith
  have h1_nn : 0 ≤ ((j : ℝ) / (n : ℝ)) * (-Real.log ((j : ℝ) / (n : ℝ))) := by
    have hb := InformationTheory.neg_mul_log_nonneg_of_mem_Icc ⟨hx0.le, hx1.le⟩
    linarith
  have h2 : 1 + c * (1 - (j : ℝ) / (n : ℝ)) ≤ 2 := by
    have hc_le : c ≤ 1 := (abs_le.mp hc).2
    nlinarith
  nlinarith

/-- Uniform spacing-rate upper bound `empiricalCPIWeight n c j / (n - j) ≤ 2 / n` for `1 ≤ j < n`
and `|c| ≤ 1`. -/
theorem empiricalCPIWeight_div_sub_le {n j : ℕ} {c : ℝ} (hj1 : 1 ≤ j) (hjn : j < n)
    (hc : |c| ≤ 1) :
    empiricalCPIWeight n c j / ((n : ℝ) - (j : ℝ)) ≤ 2 / (n : ℝ) := by
  rw [empiricalCPIWeight_apply]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub_pos : (0 : ℝ) < (n : ℝ) - (j : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hjn)
  have hx0 : 0 < (j : ℝ) / (n : ℝ) := div_pos hj_pos hn_pos
  have hx1 : (j : ℝ) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hjn)
  have hrew :
      ((j : ℝ) / (n : ℝ)) * (-Real.log ((j : ℝ) / (n : ℝ))) *
          (1 + c * (1 - (j : ℝ) / (n : ℝ))) / ((n : ℝ) - (j : ℝ)) =
        (1 / (n : ℝ)) *
          (((j : ℝ) / (n : ℝ)) * (-Real.log ((j : ℝ) / (n : ℝ))) / (1 - (j : ℝ) / (n : ℝ))) *
          (1 + c * (1 - (j : ℝ) / (n : ℝ))) := by
    have h1sub : 1 - (j : ℝ) / (n : ℝ) = ((n : ℝ) - (j : ℝ)) / (n : ℝ) := by
      field_simp [hn_pos.ne']
    rw [h1sub]
    field_simp [hn_pos.ne', hsub_pos.ne']
  rw [hrew]
  have hq_le : ((j : ℝ) / (n : ℝ)) * (-Real.log ((j : ℝ) / (n : ℝ))) /
      (1 - (j : ℝ) / (n : ℝ)) ≤ 1 := mul_neg_log_div_one_sub_le_one hx0 hx1
  have hq_nn : 0 ≤ ((j : ℝ) / (n : ℝ)) * (-Real.log ((j : ℝ) / (n : ℝ))) /
      (1 - (j : ℝ) / (n : ℝ)) := by
    refine div_nonneg ?_ (sub_nonneg.mpr hx1.le)
    have hb := InformationTheory.neg_mul_log_nonneg_of_mem_Icc ⟨hx0.le, hx1.le⟩
    linarith
  have hfac_le : 1 + c * (1 - (j : ℝ) / (n : ℝ)) ≤ 2 := by
    have hc_le : c ≤ 1 := (abs_le.mp hc).2
    nlinarith
  have hfac_nn : 0 ≤ 1 + c * (1 - (j : ℝ) / (n : ℝ)) := by
    have hc_ge : -1 ≤ c := (abs_le.mp hc).1
    nlinarith
  calc
    (1 / (n : ℝ)) *
        (((j : ℝ) / (n : ℝ)) * (-Real.log ((j : ℝ) / (n : ℝ))) / (1 - (j : ℝ) / (n : ℝ))) *
        (1 + c * (1 - (j : ℝ) / (n : ℝ)))
        ≤ (1 / (n : ℝ)) * 1 * 2 := by
          refine mul_le_mul ?_ hfac_le hfac_nn (by positivity)
          exact mul_le_mul_of_nonneg_left hq_le (by positivity)
    _ = 2 / (n : ℝ) := by ring

/-- For $r \ge 2$ and $1 \le j < n$, the record weight `empiricalCPIWeight` is strictly decreasing
in $\alpha$. -/
theorem empiricalCPIWeight_record_strictAnti_alpha {r n j : ℕ} {α₁ α₂ : ℝ} (hr : 2 ≤ r)
    (hj1 : 1 ≤ j) (hjn : j < n) (hα : α₁ < α₂) :
    empiricalCPIWeight n (α₂ * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)) j <
      empiricalCPIWeight n (α₁ * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)) j := by
  rw [empiricalCPIWeight_apply, empiricalCPIWeight_apply]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx0 : 0 < (j : ℝ) / (n : ℝ) := div_pos hj_pos hn_pos
  have hx1 : (j : ℝ) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hjn)
  have hlog : 0 < -Real.log ((j : ℝ) / (n : ℝ)) := neg_pos.mpr (Real.log_neg hx0 hx1)
  have hrec_neg : (2 : ℝ) ^ (1 - (r : ℤ)) - 1 < 0 := by
    have h := gosCStar_record_neg n hr
    rwa [gosCStar_record n (by omega)] at h
  have hsub : 0 < 1 - (j : ℝ) / (n : ℝ) := sub_pos.mpr hx1
  refine mul_lt_mul_of_pos_left ?_ (mul_pos hx0 hlog)
  have hmul : α₂ * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1) < α₁ * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1) :=
    mul_lt_mul_of_neg_right hα hrec_neg
  nlinarith

/-! ### 1. Empirical CPI Decomposition (Eq. (30) and Cases 1–2) -/

/-- **Empirical CPI decomposition**: for $n \ge 1$ and nonnegative sample values
$x_0, \dots, x_{n-1}$, the empirical CPI $\widehat{I}(G_{Y_{[r,n,m,k]}}, F_Y)$ decomposes as
$(1 + \alpha C^*) \widehat{\mathcal{CE}}(Y)
- \frac{\alpha}{2} C^* \widehat{\mathcal{CE}}(Y_{(2:2)})$. -/
theorem empiricalCPI_eq_linear_comb {r n : ℕ} (hn : 1 ≤ n) {m k α : ℝ} {x : ℕ → ℝ}
    (hx : ∀ i < n, 0 ≤ x i) :
    empiricalCPI r n m k α x =
      (1 + α * gosCStar r n m k) * InformationTheory.empiricalCumulativeEntropy x (n - 1) -
        (α / 2) * gosCStar r n m k *
          InformationTheory.cumulativeEntropyFun
            (fun y ↦ ProbabilityTheory.empiricalCdf x (n - 1) y ^ 2) := by
  rw [empiricalCPI_def,
    InformationTheory.empiricalCumulativeEntropy_eq_sum_spacings hn hx,
    InformationTheory.empiricalCumulativeEntropy_sq_eq_sum_spacings hn hx]
  rw [mul_neg, mul_neg, sub_neg_eq_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [empiricalCPIWeight_apply, Real.log_pow, Nat.cast_ofNat]
  push_cast
  ring

/-- Empirical CPI decomposition for concomitants of ordinary order statistics ($m = 0, k = 1$)
when $1 \le n$ and $r \le n$. -/
theorem empiricalCPIOrderStat_eq_linear_comb {r n : ℕ} (hn : 1 ≤ n) (hrn : r ≤ n) {α : ℝ}
    {x : ℕ → ℝ} (hx : ∀ i < n, 0 ≤ x i) :
    empiricalCPIOrderStat r n α x =
      (1 + α * (((n : ℝ) - 2 * (r : ℝ) + 1) / ((n : ℝ) + 1))) *
          InformationTheory.empiricalCumulativeEntropy x (n - 1) -
        (α / 2) * (((n : ℝ) - 2 * (r : ℝ) + 1) / ((n : ℝ) + 1)) *
          InformationTheory.cumulativeEntropyFun
            (fun y ↦ ProbabilityTheory.empiricalCdf x (n - 1) y ^ 2) := by
  rw [empiricalCPIOrderStat_apply, empiricalCPI_eq_linear_comb hn hx,
    gosCStar_orderStat hrn]

/-- Empirical CPI decomposition for concomitants of upper record values ($m = -1, k = 1$)
when $1 \le r$ and $1 \le n$. -/
theorem empiricalCPIRecord_eq_linear_comb {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) {α : ℝ}
    {x : ℕ → ℝ} (hx : ∀ i < n, 0 ≤ x i) :
    empiricalCPIRecord r n α x =
      (1 + α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)) *
          InformationTheory.empiricalCumulativeEntropy x (n - 1) -
        (α / 2) * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1) *
          InformationTheory.cumulativeEntropyFun
            (fun y ↦ ProbabilityTheory.empiricalCdf x (n - 1) y ^ 2) := by
  rw [empiricalCPIRecord_apply, empiricalCPI_eq_linear_comb hn hx, gosCStar_record n hr]

/-! ### 2. Exponential Marginals (MTBGED with $\lambda = 1$) -/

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

private lemma expWeight_term_eq {n j : ℕ} {c : ℝ} :
    ((j : ℝ) / ((n : ℝ) * ((n : ℝ) - (j : ℝ)))) * (-Real.log ((j : ℝ) / (n : ℝ))) *
        (1 + c * (1 - (j : ℝ) / (n : ℝ))) =
      empiricalCPIWeight n c j / ((n : ℝ) - (j : ℝ)) := by
  rw [empiricalCPIWeight_apply, div_mul_eq_div_div]
  ring

private lemma expWeight_div_eq {n j : ℕ} {θ₂ c : ℝ} (hjn : j < n) :
    empiricalCPIWeight n c j / (θ₂ * ((n - j : ℕ) : ℝ)) =
      (1 / θ₂) * (((j : ℝ) / ((n : ℝ) * ((n : ℝ) - (j : ℝ)))) *
        (-Real.log ((j : ℝ) / (n : ℝ))) * (1 + c * (1 - (j : ℝ) / (n : ℝ)))) := by
  rw [expWeight_term_eq, Nat.cast_sub hjn.le, div_mul_eq_div_div]
  ring

/-- Expectation of $\widehat{I}(F_{R_{[r]}}, F_Y)$ for an i.i.d. sample
$Y_0, \dots, Y_{n-1} \sim \mathrm{Exp}(\theta_2)$ (MTBGED with $\lambda = 1$):
$\frac{1}{\theta_2} \sum_{j=1}^{n-1} \frac{j}{n(n-j)} (-\log \frac{j}{n})
[1 + \alpha(2^{1-r}-1)(1-\frac{j}{n})]$. -/
theorem integral_empiricalCPIRecord_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {θ₂ α : ℝ} {r n : ℕ}
    (hθ₂ : 0 < θ₂) (hr : 1 ≤ r)
    (hindep : ProbabilityTheory.iIndepFun (fun i : Fin n ↦ Y i) P)
    (hlaw : ∀ i : Fin n, ProbabilityTheory.HasLaw (Y i) (ProbabilityTheory.expMeasure θ₂) P) :
    ∫ ω, empiricalCPIRecord r n α (fun k ↦ Y k ω) ∂P =
      (1 / θ₂) * ∑ j ∈ Finset.Ico 1 n,
        ((j : ℝ) / ((n : ℝ) * ((n : ℝ) - (j : ℝ)))) * (-Real.log ((j : ℝ) / (n : ℝ))) *
          (1 + α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1) * (1 - (j : ℝ) / (n : ℝ))) := by
  have hsp_law := ProbabilityTheory.hasLaw_expOrderSpacings_coord_iid_expMeasure hθ₂ hindep hlaw
  simp_rw [empiricalCPIRecord_eq_sum_expOrderSpacings hr n α]
  have hint : ∀ j : Fin (n - 1), Integrable
      (fun ω ↦ ProbabilityTheory.expOrderSpacings (fun i : Fin n ↦ Y i ω) ⟨j.1 + 1, by omega⟩ *
        empiricalCPIWeight n (α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)) (j.1 + 1)) P := by
    intro j
    have hrate : 0 < θ₂ * ((n - (j.1 + 1) : ℕ) : ℝ) :=
      mul_pos hθ₂ (Nat.cast_pos.mpr (by omega))
    have hmem : MemLp
        (fun ω ↦ ProbabilityTheory.expOrderSpacings (fun i : Fin n ↦ Y i ω) ⟨j.1 + 1, by omega⟩)
        2 P :=
      (hsp_law ⟨j.1 + 1, by omega⟩).memLp (TauCeti.Probability.memLp_id_expMeasure hrate)
    exact (hmem.integrable one_le_two).mul_const _
  rw [integral_finset_sum_fun Finset.univ fun j _ ↦ hint j]
  have hterm : ∀ j : Fin (n - 1),
      (∫ ω, ProbabilityTheory.expOrderSpacings (fun i : Fin n ↦ Y i ω) ⟨j.1 + 1, by omega⟩ *
          empiricalCPIWeight n (α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)) (j.1 + 1) ∂P) =
        (1 / θ₂) * ((((j.1 + 1 : ℕ) : ℝ) / ((n : ℝ) * ((n : ℝ) - ((j.1 + 1 : ℕ) : ℝ)))) *
          (-Real.log (((j.1 + 1 : ℕ) : ℝ) / (n : ℝ))) *
          (1 + α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1) * (1 - ((j.1 + 1 : ℕ) : ℝ) / (n : ℝ)))) := by
    intro j
    have hrate : 0 < θ₂ * ((n - (j.1 + 1) : ℕ) : ℝ) :=
      mul_pos hθ₂ (Nat.cast_pos.mpr (by omega))
    rw [integral_mul_const, (hsp_law ⟨j.1 + 1, by omega⟩).integral_eq,
      TauCeti.Probability.integral_id_expMeasure hrate, inv_mul_eq_div]
    exact expWeight_div_eq (by omega)
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  exact sum_fin_sub_one_eq_sum_Ico (fun j ↦
    ((j : ℝ) / ((n : ℝ) * ((n : ℝ) - (j : ℝ)))) * (-Real.log ((j : ℝ) / (n : ℝ))) *
      (1 + α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1) * (1 - (j : ℝ) / (n : ℝ))))

/-- Variance of $\widehat{I}(F_{R_{[r]}}, F_Y)$ for an i.i.d. sample
$Y_0, \dots, Y_{n-1} \sim \mathrm{Exp}(\theta_2)$ (MTBGED with $\lambda = 1$):
$\frac{1}{\theta_2^2} \sum_{j=1}^{n-1}
\left(\frac{j}{n(n-j)} (-\log \frac{j}{n}) [1 + \alpha(2^{1-r}-1)(1-\frac{j}{n})]\right)^2$. -/
theorem variance_empiricalCPIRecord_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {θ₂ α : ℝ} {r n : ℕ}
    (hθ₂ : 0 < θ₂) (hr : 1 ≤ r)
    (hindep : ProbabilityTheory.iIndepFun (fun i : Fin n ↦ Y i) P)
    (hlaw : ∀ i : Fin n, ProbabilityTheory.HasLaw (Y i) (ProbabilityTheory.expMeasure θ₂) P) :
    ProbabilityTheory.variance (fun ω ↦ empiricalCPIRecord r n α (fun k ↦ Y k ω)) P =
      (1 / θ₂ ^ 2) * ∑ j ∈ Finset.Ico 1 n,
        (((j : ℝ) / ((n : ℝ) * ((n : ℝ) - (j : ℝ)))) * (-Real.log ((j : ℝ) / (n : ℝ))) *
          (1 + α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1) * (1 - (j : ℝ) / (n : ℝ)))) ^ 2 := by
  let c : ℝ := α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)
  let U : Fin (n - 1) → Ω → ℝ := fun j ω ↦
    ProbabilityTheory.expOrderSpacings (fun i : Fin n ↦ Y i ω) ⟨j.1 + 1, by omega⟩
  let W : Fin (n - 1) → Ω → ℝ := fun j ω ↦ U j ω * empiricalCPIWeight n c (j.1 + 1)
  have hsp_law := ProbabilityTheory.hasLaw_expOrderSpacings_coord_iid_expMeasure hθ₂ hindep hlaw
  have hsp_indep := ProbabilityTheory.iIndepFun_expOrderSpacings_iid_expMeasure hθ₂ hindep hlaw
  have hU_indep : iIndepFun U P := by
    refine hsp_indep.precomp (g := fun j : Fin (n - 1) ↦ (⟨j.1 + 1, by omega⟩ : Fin n)) ?_
    intro i j hij
    ext
    have hval := congrArg Fin.val hij
    dsimp only at hval
    omega
  have hW_indep : iIndepFun W P := by
    exact hU_indep.comp (fun j u ↦ u * empiricalCPIWeight n c (j.1 + 1))
      fun j ↦ measurable_id.mul_const _
  have hW_mem : ∀ j : Fin (n - 1), MemLp (W j) 2 P := by
    intro j
    have hrate : 0 < θ₂ * ((n - (j.1 + 1) : ℕ) : ℝ) :=
      mul_pos hθ₂ (Nat.cast_pos.mpr (by omega))
    exact ((hsp_law ⟨j.1 + 1, by omega⟩).memLp
      (TauCeti.Probability.memLp_id_expMeasure hrate)).mul_const _
  have heq : (fun ω ↦ empiricalCPIRecord r n α (fun k ↦ Y k ω)) = ∑ j : Fin (n - 1), W j := by
    ext ω
    rw [empiricalCPIRecord_eq_sum_expOrderSpacings hr n α, Finset.sum_apply]
  rw [heq, variance_sum hW_mem]
  have hcov : ∀ i : Fin (n - 1),
      ∑ j : Fin (n - 1), cov[W i, W j; P] = Var[W i; P] := by
    intro i
    rw [Finset.sum_eq_single i]
    · exact covariance_self (hW_mem i).aemeasurable
    · intro j _ hji
      exact (hW_indep.indepFun hji.symm).covariance_eq_zero (hW_mem i) (hW_mem j)
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  simp_rw [hcov]
  have hvar_term : ∀ j : Fin (n - 1),
      Var[W j; P] =
        (1 / θ₂ ^ 2) * ((((j.1 + 1 : ℕ) : ℝ) / ((n : ℝ) * ((n : ℝ) - ((j.1 + 1 : ℕ) : ℝ)))) *
          (-Real.log (((j.1 + 1 : ℕ) : ℝ) / (n : ℝ))) *
          (1 + c * (1 - ((j.1 + 1 : ℕ) : ℝ) / (n : ℝ)))) ^ 2 := by
    intro j
    have hrate : 0 < θ₂ * ((n - (j.1 + 1) : ℕ) : ℝ) :=
      mul_pos hθ₂ (Nat.cast_pos.mpr (by omega))
    have hW_mul : W j = fun ω ↦ empiricalCPIWeight n c (j.1 + 1) * U j ω := by
      ext ω; dsimp only [W]; ring
    rw [hW_mul, variance_const_mul, (hsp_law ⟨j.1 + 1, by omega⟩).variance_eq,
      TauCeti.Probability.variance_id_expMeasure hrate]
    have hdiv := expWeight_div_eq (n := n) (j := j.1 + 1) (θ₂ := θ₂) (c := c) (by omega)
    have hsq : empiricalCPIWeight n c (j.1 + 1) ^ 2 * ((θ₂ * ((n - (j.1 + 1) : ℕ) : ℝ)) ^ 2)⁻¹ =
        (empiricalCPIWeight n c (j.1 + 1) / (θ₂ * ((n - (j.1 + 1) : ℕ) : ℝ))) ^ 2 := by
      rw [div_pow, div_eq_mul_inv]
    rw [hsq, hdiv, mul_pow]
    ring
  simp_rw [hvar_term, ← Finset.mul_sum]
  congr 1
  exact sum_fin_sub_one_eq_sum_Ico (fun j ↦
    (((j : ℝ) / ((n : ℝ) * ((n : ℝ) - (j : ℝ)))) * (-Real.log ((j : ℝ) / (n : ℝ))) *
      (1 + c * (1 - (j : ℝ) / (n : ℝ)))) ^ 2)

/-- Strict decrease in $\alpha$ of the expectation of $\widehat{I}(F_{R_{[r]}}, F_Y)$ under
i.i.d. $\mathrm{Exp}(\theta_2)$ marginals for $r \ge 2$ and $n \ge 2$. -/
theorem integral_empiricalCPIRecord_expMeasure_strictAnti_alpha {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {θ₂ α₁ α₂ : ℝ} {r n : ℕ}
    (hθ₂ : 0 < θ₂) (hr : 2 ≤ r) (hn : 2 ≤ n) (hα : α₁ < α₂)
    (hindep : ProbabilityTheory.iIndepFun (fun i : Fin n ↦ Y i) P)
    (hlaw : ∀ i : Fin n, ProbabilityTheory.HasLaw (Y i) (ProbabilityTheory.expMeasure θ₂) P) :
    ∫ ω, empiricalCPIRecord r n α₂ (fun k ↦ Y k ω) ∂P <
      ∫ ω, empiricalCPIRecord r n α₁ (fun k ↦ Y k ω) ∂P := by
  rw [integral_empiricalCPIRecord_expMeasure hθ₂ (by omega) hindep hlaw,
    integral_empiricalCPIRecord_expMeasure hθ₂ (by omega) hindep hlaw]
  refine mul_lt_mul_of_pos_left ?_ (one_div_pos.mpr hθ₂)
  refine Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩ fun j hj ↦ ?_
  obtain ⟨hj1, hjn⟩ := Finset.mem_Ico.mp hj
  have hsub_pos : (0 : ℝ) < (n : ℝ) - (j : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hjn)
  have hlt := empiricalCPIWeight_record_strictAnti_alpha hr hj1 hjn hα
  have hdiv : empiricalCPIWeight n (α₂ * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)) j / ((n : ℝ) - (j : ℝ)) <
      empiricalCPIWeight n (α₁ * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)) j / ((n : ℝ) - (j : ℝ)) :=
    div_lt_div_of_pos_right hlt hsub_pos
  rw [expWeight_term_eq, expWeight_term_eq]
  exact hdiv

/-- Strict decrease in $\alpha$ of the variance of $\widehat{I}(F_{R_{[r]}}, F_Y)$ under i.i.d.
$\mathrm{Exp}(\theta_2)$ marginals for $r \ge 2$, $n \ge 2$, and $\alpha_1 < \alpha_2$ with
$|\alpha_2| \le 1$. -/
theorem variance_empiricalCPIRecord_expMeasure_strictAnti_alpha {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {θ₂ α₁ α₂ : ℝ} {r n : ℕ}
    (hθ₂ : 0 < θ₂) (hr : 2 ≤ r) (hn : 2 ≤ n) (hα₂ : |α₂| ≤ 1) (hα : α₁ < α₂)
    (hindep : ProbabilityTheory.iIndepFun (fun i : Fin n ↦ Y i) P)
    (hlaw : ∀ i : Fin n, ProbabilityTheory.HasLaw (Y i) (ProbabilityTheory.expMeasure θ₂) P) :
    ProbabilityTheory.variance (fun ω ↦ empiricalCPIRecord r n α₂ (fun k ↦ Y k ω)) P <
      ProbabilityTheory.variance (fun ω ↦ empiricalCPIRecord r n α₁ (fun k ↦ Y k ω)) P := by
  rw [variance_empiricalCPIRecord_expMeasure hθ₂ (by omega) hindep hlaw,
    variance_empiricalCPIRecord_expMeasure hθ₂ (by omega) hindep hlaw]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  refine Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩ fun j hj ↦ ?_
  obtain ⟨hj1, hjn⟩ := Finset.mem_Ico.mp hj
  have hsub_pos : (0 : ℝ) < (n : ℝ) - (j : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hjn)
  rw [expWeight_term_eq, expWeight_term_eq]
  have hpos₂ : 0 < empiricalCPIWeight n (α₂ * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)) j /
      ((n : ℝ) - (j : ℝ)) :=
    div_pos (empiricalCPIWeight_record_pos (by omega) hj1 hjn hα₂) hsub_pos
  have hlt : empiricalCPIWeight n (α₂ * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)) j / ((n : ℝ) - (j : ℝ)) <
      empiricalCPIWeight n (α₁ * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)) j / ((n : ℝ) - (j : ℝ)) :=
    div_lt_div_of_pos_right (empiricalCPIWeight_record_strictAnti_alpha hr hj1 hjn hα) hsub_pos
  nlinarith

/-- Strict decrease in the rate parameter $\theta_2$ of the expectation of
$\widehat{I}(F_{R_{[r]}}, F_Y)$ under i.i.d. exponential marginals for $r \ge 1$, $n \ge 2$,
$|\alpha| \le 1$, and $0 < \theta_1 < \theta_2$. -/
theorem integral_empiricalCPIRecord_expMeasure_strictAnti_rate {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {Y₁ : ℕ → Ω₁ → ℝ} {Y₂ : ℕ → Ω₂ → ℝ} {θ₁ θ₂ α : ℝ} {r n : ℕ}
    (hθ₁ : 0 < θ₁) (hθ : θ₁ < θ₂) (hr : 1 ≤ r) (hn : 2 ≤ n) (hα : |α| ≤ 1)
    (hindep₁ : ProbabilityTheory.iIndepFun (fun i : Fin n ↦ Y₁ i) P₁)
    (hlaw₁ : ∀ i : Fin n, ProbabilityTheory.HasLaw (Y₁ i) (ProbabilityTheory.expMeasure θ₁) P₁)
    (hindep₂ : ProbabilityTheory.iIndepFun (fun i : Fin n ↦ Y₂ i) P₂)
    (hlaw₂ : ∀ i : Fin n, ProbabilityTheory.HasLaw (Y₂ i) (ProbabilityTheory.expMeasure θ₂) P₂) :
    ∫ ω, empiricalCPIRecord r n α (fun k ↦ Y₂ k ω) ∂P₂ <
      ∫ ω, empiricalCPIRecord r n α (fun k ↦ Y₁ k ω) ∂P₁ := by
  have hθ₂ : 0 < θ₂ := lt_trans hθ₁ hθ
  rw [integral_empiricalCPIRecord_expMeasure hθ₂ hr hindep₂ hlaw₂,
    integral_empiricalCPIRecord_expMeasure hθ₁ hr hindep₁ hlaw₁]
  refine mul_lt_mul_of_pos_right (one_div_lt_one_div_of_lt hθ₁ hθ) ?_
  refine Finset.sum_pos (fun j hj ↦ ?_) ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨hj1, hjn⟩ := Finset.mem_Ico.mp hj
  rw [expWeight_term_eq]
  exact div_pos (empiricalCPIWeight_record_pos hr hj1 hjn hα)
    (sub_pos.mpr (Nat.cast_lt.mpr hjn))

/-- Strict decrease in the rate parameter $\theta_2$ of the variance of
$\widehat{I}(F_{R_{[r]}}, F_Y)$ under i.i.d. exponential marginals for $r \ge 1$, $n \ge 2$,
$|\alpha| \le 1$, and $0 < \theta_1 < \theta_2$. -/
theorem variance_empiricalCPIRecord_expMeasure_strictAnti_rate {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {Y₁ : ℕ → Ω₁ → ℝ} {Y₂ : ℕ → Ω₂ → ℝ} {θ₁ θ₂ α : ℝ} {r n : ℕ}
    (hθ₁ : 0 < θ₁) (hθ : θ₁ < θ₂) (hr : 1 ≤ r) (hn : 2 ≤ n) (hα : |α| ≤ 1)
    (hindep₁ : ProbabilityTheory.iIndepFun (fun i : Fin n ↦ Y₁ i) P₁)
    (hlaw₁ : ∀ i : Fin n, ProbabilityTheory.HasLaw (Y₁ i) (ProbabilityTheory.expMeasure θ₁) P₁)
    (hindep₂ : ProbabilityTheory.iIndepFun (fun i : Fin n ↦ Y₂ i) P₂)
    (hlaw₂ : ∀ i : Fin n, ProbabilityTheory.HasLaw (Y₂ i) (ProbabilityTheory.expMeasure θ₂) P₂) :
    ProbabilityTheory.variance (fun ω ↦ empiricalCPIRecord r n α (fun k ↦ Y₂ k ω)) P₂ <
      ProbabilityTheory.variance (fun ω ↦ empiricalCPIRecord r n α (fun k ↦ Y₁ k ω)) P₁ := by
  have hθ₂ : 0 < θ₂ := lt_trans hθ₁ hθ
  rw [variance_empiricalCPIRecord_expMeasure hθ₂ hr hindep₂ hlaw₂,
    variance_empiricalCPIRecord_expMeasure hθ₁ hr hindep₁ hlaw₁]
  refine mul_lt_mul_of_pos_right (one_div_lt_one_div_of_lt (sq_pos_of_pos hθ₁)
    (sq_lt_sq' (by linarith) hθ)) ?_
  refine Finset.sum_pos (fun j hj ↦ ?_) ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨hj1, hjn⟩ := Finset.mem_Ico.mp hj
  rw [expWeight_term_eq]
  exact sq_pos_of_pos (div_pos (empiricalCPIWeight_record_pos hr hj1 hjn hα)
    (sub_pos.mpr (Nat.cast_lt.mpr hjn)))

/-- Asymptotic variance decay: for i.i.d. `expMeasure θ₂` random variables,
$\lim_{n \to \infty} \mathrm{Var}[\widehat{I}(F_{R_{[r]}}, F_Y)] = 0$. -/
theorem tendsto_variance_empiricalCPIRecord_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {θ₂ α : ℝ} {r : ℕ}
    (hθ₂ : 0 < θ₂) (hr : 1 ≤ r) (hα : |α| ≤ 1)
    (hindep : ProbabilityTheory.iIndepFun Y P)
    (hlaw : ∀ i : ℕ, ProbabilityTheory.HasLaw (Y i) (ProbabilityTheory.expMeasure θ₂) P) :
    Tendsto
      (fun n ↦ ProbabilityTheory.variance (fun ω ↦ empiricalCPIRecord r n α (fun k ↦ Y k ω)) P)
      atTop (𝓝 0) := by
  have hbound : Tendsto (fun n : ℕ ↦ 4 / (θ₂ ^ 2 * (n : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (4 / θ₂ ^ 2) * ((n : ℝ))⁻¹) atTop (𝓝 ((4 / θ₂ ^ 2) * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun n ↦ variance_nonneg _ _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [variance_empiricalCPIRecord_expMeasure hθ₂ hr (hindep.precomp Fin.val_injective)
    (fun i ↦ hlaw i.1)]
  have hc : |α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)| ≤ 1 :=
    (abs_alpha_mul_record_coeff_lt_one hr hα).le
  have hsum_le :
      (∑ j ∈ Finset.Ico 1 n,
        (((j : ℝ) / ((n : ℝ) * ((n : ℝ) - (j : ℝ)))) * (-Real.log ((j : ℝ) / (n : ℝ))) *
          (1 + α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1) * (1 - (j : ℝ) / (n : ℝ)))) ^ 2) ≤
        ((n - 1 : ℕ) : ℝ) * (2 / (n : ℝ)) ^ 2 := by
    have hterm : ∀ j ∈ Finset.Ico 1 n,
        (((j : ℝ) / ((n : ℝ) * ((n : ℝ) - (j : ℝ)))) * (-Real.log ((j : ℝ) / (n : ℝ))) *
          (1 + α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1) * (1 - (j : ℝ) / (n : ℝ)))) ^ 2 ≤
          (2 / (n : ℝ)) ^ 2 := by
      intro j hj
      obtain ⟨hj1, hjn⟩ := Finset.mem_Ico.mp hj
      rw [expWeight_term_eq]
      have hnn : 0 ≤ empiricalCPIWeight n (α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)) j /
          ((n : ℝ) - (j : ℝ)) :=
        (div_pos (empiricalCPIWeight_record_pos hr hj1 hjn hα)
          (sub_pos.mpr (Nat.cast_lt.mpr hjn))).le
      have hle := empiricalCPIWeight_div_sub_le hj1 hjn hc
      nlinarith
    calc
      _ ≤ ∑ _j ∈ Finset.Ico 1 n, (2 / (n : ℝ)) ^ 2 := Finset.sum_le_sum hterm
      _ = ((n - 1 : ℕ) : ℝ) * (2 / (n : ℝ)) ^ 2 := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  calc
    (1 / θ₂ ^ 2) * ∑ j ∈ Finset.Ico 1 n,
        (((j : ℝ) / ((n : ℝ) * ((n : ℝ) - (j : ℝ)))) * (-Real.log ((j : ℝ) / (n : ℝ))) *
          (1 + α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1) * (1 - (j : ℝ) / (n : ℝ)))) ^ 2
        ≤ (1 / θ₂ ^ 2) * (((n - 1 : ℕ) : ℝ) * (2 / (n : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ ≤ (1 / θ₂ ^ 2) * ((n : ℝ) * (2 / (n : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn1_le (by positivity))
            (by positivity)
    _ = 4 / (θ₂ ^ 2 * (n : ℝ)) := by field_simp [hn_pos.ne', hθ₂.ne']; ring

/-! ### 3. Example 11: MTBUD with $\theta_1 = \theta_2 = 1$ (Uniform Marginals) -/

private lemma tupleSpacings_orderStatistic_eq_sub {n : ℕ} (x : Fin n → ℝ) (j : Fin (n - 1)) :
    TauCeti.tupleSpacings 0 1 (fun i : Fin n ↦ TauCeti.orderStatistic i x)
        ⟨j.1 + 1, by omega⟩ =
      TauCeti.orderStatistic ⟨j.1 + 1, by omega⟩ x -
        TauCeti.orderStatistic ⟨j.1, by omega⟩ x := by
  cases n with
  | zero => exact j.elim0
  | succ m =>
    have hj : j.1 < m := by omega
    exact TauCeti.tupleSpacings_castSucc_succ (0 : ℝ) 1
      (fun i : Fin (m + 1) ↦ TauCeti.orderStatistic i x) ⟨j.1, hj⟩

private lemma empiricalCPIRecord_eq_sum_tupleSpacings {r : ℕ} (hr : 1 ≤ r) (n : ℕ) (α : ℝ)
    (x : ℕ → ℝ) :
    empiricalCPIRecord r n α x =
      ∑ j : Fin (n - 1),
        (((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
            (TauCeti.tupleSpacings 0 1
              (fun i : Fin n ↦ TauCeti.orderStatistic i (fun k : Fin n ↦ x k))))
            ⟨j.1 + 1, by omega⟩) *
          empiricalCPIWeight n (α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)) (j.1 + 1) := by
  rw [empiricalCPIRecord_eq hr n α x]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← tupleSpacings_orderStatistic_eq_sub (fun i : Fin n ↦ x i) j]
  rfl

/-- For an i.i.d. sample $Y_0, \dots, Y_{n-1} \sim \mathrm{Uniform}(0, 1)$
(MTBUD with $\theta_1 = \theta_2 = 1$), the expectation of $\widehat{I}(F_{R_{[r]}}, F_Y)$ equals
$\frac{1}{n + 1} \sum_{j=1}^{n-1} \frac{j}{n} (-\log \frac{j}{n})
[1 + \alpha(2^{1-r}-1)(1-\frac{j}{n})]$. -/
theorem integral_empiricalCPIRecord_uniformMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {α : ℝ} {r n : ℕ} (hr : 1 ≤ r)
    (hindep : ProbabilityTheory.iIndepFun (fun i : Fin n ↦ Y i) P)
    (hlaw : ∀ i : Fin n,
      ProbabilityTheory.HasLaw (Y i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    ∫ ω, empiricalCPIRecord r n α (fun k ↦ Y k ω) ∂P =
      (1 / ((n : ℝ) + 1)) * ∑ j ∈ Finset.Ico 1 n,
        empiricalCPIWeight n (α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)) j := by
  let S : Ω → EuclideanSpace ℝ (Fin (n + 1)) := fun ω ↦
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
      (TauCeti.tupleSpacings 0 1
        (fun i : Fin n ↦ TauCeti.orderStatistic i (fun k : Fin n ↦ Y k ω)))
  have hS : HasLaw S (TauCeti.Probability.dirichletMeasure (fun _ : Fin (n + 1) ↦ (1 : ℝ))) P :=
    TauCeti.Probability.hasLaw_tupleSpacings_orderStatistics_iid_uniformMeasure hindep hlaw
  simp_rw [empiricalCPIRecord_eq_sum_tupleSpacings hr n α]
  have hint : ∀ j : Fin (n - 1), Integrable
      (fun ω ↦ S ω ⟨j.1 + 1, by omega⟩ *
        empiricalCPIWeight n (α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)) (j.1 + 1)) P := by
    intro j
    have hmem : MemLp (fun ω ↦ S ω ⟨j.1 + 1, by omega⟩) 2 P :=
      hS.memLp_comp (TauCeti.Probability.memLp_eval_dirichletMeasure
        (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) 2)
    exact (hmem.integrable one_le_two).mul_const _
  rw [integral_finset_sum_fun Finset.univ fun j _ ↦ hint j]
  have hterm : ∀ j : Fin (n - 1),
      (∫ ω, S ω ⟨j.1 + 1, by omega⟩ *
          empiricalCPIWeight n (α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)) (j.1 + 1) ∂P) =
        (1 / ((n : ℝ) + 1)) *
          empiricalCPIWeight n (α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)) (j.1 + 1) := by
    intro j
    rw [integral_mul_const]
    have heval : ∫ ω, S ω ⟨j.1 + 1, by omega⟩ ∂P = 1 / ((n : ℝ) + 1) := by
      let idx : Fin (n + 1) := ⟨j.1 + 1, by omega⟩
      change ∫ ω, ((fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x idx) ∘ S) ω ∂P = _
      rw [hS.integral_comp
        (TauCeti.Probability.memLp_eval_dirichletMeasure idx 2).aestronglyMeasurable,
        TauCeti.Probability.integral_eval_dirichletMeasure (fun _ ↦ one_pos) idx]
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [heval]
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  exact sum_fin_sub_one_eq_sum_Ico (empiricalCPIWeight n (α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)))

/-- Exact variance of $\widehat{I}(F_{R_{[r]}}, F_Y)$ for i.i.d. $\mathrm{Uniform}(0, 1)$ samples
accounting for the $\mathrm{Dirichlet}(1, \dots, 1)$ spacing covariances
$-1 / ((n + 1)^2 (n + 2))$, yielding
$\frac{(n + 1) \sum_{j=1}^{n-1} w_j^2 - (\sum_{j=1}^{n-1} w_j)^2}{(n + 1)^2 (n + 2)}$. -/
theorem variance_empiricalCPIRecord_uniformMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {α : ℝ} {r n : ℕ} (hr : 1 ≤ r)
    (hindep : ProbabilityTheory.iIndepFun (fun i : Fin n ↦ Y i) P)
    (hlaw : ∀ i : Fin n,
      ProbabilityTheory.HasLaw (Y i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    ProbabilityTheory.variance (fun ω ↦ empiricalCPIRecord r n α (fun k ↦ Y k ω)) P =
      (((n : ℝ) + 1) *
          (∑ j ∈ Finset.Ico 1 n,
            empiricalCPIWeight n (α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)) j ^ 2) -
        (∑ j ∈ Finset.Ico 1 n,
            empiricalCPIWeight n (α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)) j) ^ 2) /
        (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2)) := by
  let c : ℝ := α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)
  let w : ℕ → ℝ := empiricalCPIWeight n c
  let S : Ω → EuclideanSpace ℝ (Fin (n + 1)) := fun ω ↦
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
      (TauCeti.tupleSpacings 0 1
        (fun i : Fin n ↦ TauCeti.orderStatistic i (fun k : Fin n ↦ Y k ω)))
  let D := TauCeti.Probability.dirichletMeasure (fun _ : Fin (n + 1) ↦ (1 : ℝ))
  have hS : HasLaw S D P :=
    TauCeti.Probability.hasLaw_tupleSpacings_orderStatistics_iid_uniformMeasure hindep hlaw
  let W : Fin (n - 1) → Ω → ℝ := fun j ω ↦ w (j.1 + 1) * S ω ⟨j.1 + 1, by omega⟩
  have hW_mem : ∀ j : Fin (n - 1), MemLp (W j) 2 P := fun j ↦
    (hS.memLp_comp (TauCeti.Probability.memLp_eval_dirichletMeasure
      (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) 2)).const_mul _
  have heq : (fun ω ↦ empiricalCPIRecord r n α (fun k ↦ Y k ω)) = ∑ j : Fin (n - 1), W j := by
    ext ω
    rw [empiricalCPIRecord_eq_sum_tupleSpacings hr n α, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [W, S, w, c]
    ring
  rw [heq, variance_sum hW_mem]
  have hcov_pair : ∀ i j : Fin (n - 1),
      cov[W i, W j; P] =
        w (i.1 + 1) * w (j.1 + 1) *
          (((if i = j then (n : ℝ) + 1 else 0) - 1) / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2))) := by
    intro i j
    dsimp only [W]
    rw [covariance_const_mul_left, covariance_const_mul_right]
    let idxI : Fin (n + 1) := ⟨i.1 + 1, by omega⟩
    let idxJ : Fin (n + 1) := ⟨j.1 + 1, by omega⟩
    have hmap_cov : cov[fun ω ↦ S ω idxI, fun ω ↦ S ω idxJ; P] =
        cov[fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x idxI,
            fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x idxJ; D] := by
      rw [← hS.map_eq, covariance_map
        (by rw [hS.map_eq]; exact
          (TauCeti.Probability.memLp_eval_dirichletMeasure idxI 2).aestronglyMeasurable)
        (by rw [hS.map_eq]; exact
          (TauCeti.Probability.memLp_eval_dirichletMeasure idxJ 2).aestronglyMeasurable)
        hS.aemeasurable]
      rfl
    change w (i.1 + 1) * (w (j.1 + 1) * cov[fun ω ↦ S ω idxI, fun ω ↦ S ω idxJ; P]) = _
    rw [hmap_cov]
    have hsum1 : ∑ _k : Fin (n + 1), (1 : ℝ) = (n : ℝ) + 1 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, covariance_self
        (TauCeti.Probability.memLp_eval_dirichletMeasure idxI 2).aemeasurable,
        TauCeti.Probability.variance_eval_dirichletMeasure (fun _ ↦ one_pos) idxI, hsum1]
      ring
    · have hne : idxI ≠ idxJ := by
        intro h
        apply hij
        ext
        have hval := congrArg Fin.val h
        dsimp only [idxI, idxJ] at hval
        omega
      rw [ite_eq_right hij,
        TauCeti.Probability.covariance_eval_dirichletMeasure_of_ne (fun _ ↦ one_pos) hne, hsum1]
      ring
  simp_rw [hcov_pair]
  have hsum_split :
      (∑ i : Fin (n - 1), ∑ j : Fin (n - 1),
        w (i.1 + 1) * w (j.1 + 1) *
          (((if i = j then (n : ℝ) + 1 else 0) - 1) / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2)))) =
        (((n : ℝ) + 1) * (∑ i : Fin (n - 1), w (i.1 + 1) ^ 2) -
          (∑ i : Fin (n - 1), w (i.1 + 1)) ^ 2) / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2)) := by
    have h1 : ∀ i j : Fin (n - 1),
        w (i.1 + 1) * w (j.1 + 1) *
            (((if i = j then (n : ℝ) + 1 else 0) - 1) / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2))) =
          ((if i = j then ((n : ℝ) + 1) * w (i.1 + 1) ^ 2 else 0) - w (i.1 + 1) * w (j.1 + 1)) /
            (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2)) := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp only [ite_true]; ring
      · simp only [ite_eq_right hij]; ring
    simp_rw [h1, ← Finset.sum_div, Finset.sum_sub_distrib]
    congr 1
    have hdiag : (∑ i : Fin (n - 1), ∑ j : Fin (n - 1),
        if i = j then ((n : ℝ) + 1) * w (i.1 + 1) ^ 2 else 0) =
        ((n : ℝ) + 1) * ∑ i : Fin (n - 1), w (i.1 + 1) ^ 2 := by
      simp_rw [Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum]
    have hsq : (∑ i : Fin (n - 1), ∑ j : Fin (n - 1), w (i.1 + 1) * w (j.1 + 1)) =
        (∑ i : Fin (n - 1), w (i.1 + 1)) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
    rw [hdiag, hsq]
  rw [hsum_split, sum_fin_sub_one_eq_sum_Ico (fun j ↦ w j ^ 2), sum_fin_sub_one_eq_sum_Ico w]

/-- For i.i.d. $\mathrm{Uniform}(0, 1)$ samples of size $n \ge 2$, any two distinct
order-statistic spacings have strictly negative covariance $-1 / ((n + 1)^2 (n + 2))$ and are
therefore not independent. -/
theorem mtbud_spacings_not_indep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℕ → Ω → ℝ} {n : ℕ}
    (hindep : ProbabilityTheory.iIndepFun (fun i : Fin n ↦ Y i) P)
    (hlaw : ∀ i : Fin n,
      ProbabilityTheory.HasLaw (Y i) (TauCeti.Probability.uniformMeasure 0 1) P)
    {i j : Fin (n + 1)} (hij : i ≠ j) :
    cov[fun ω ↦ TauCeti.tupleSpacings 0 1
          (fun k : Fin n ↦ TauCeti.orderStatistic k (fun l : Fin n ↦ Y l ω)) i,
        fun ω ↦ TauCeti.tupleSpacings 0 1
          (fun k : Fin n ↦ TauCeti.orderStatistic k (fun l : Fin n ↦ Y l ω)) j; P] =
        -1 / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2)) ∧
      ¬ IndepFun
        (fun ω ↦ TauCeti.tupleSpacings 0 1
          (fun k : Fin n ↦ TauCeti.orderStatistic k (fun l : Fin n ↦ Y l ω)) i)
        (fun ω ↦ TauCeti.tupleSpacings 0 1
          (fun k : Fin n ↦ TauCeti.orderStatistic k (fun l : Fin n ↦ Y l ω)) j) P := by
  let S : Ω → EuclideanSpace ℝ (Fin (n + 1)) := fun ω ↦
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
      (TauCeti.tupleSpacings 0 1
        (fun k : Fin n ↦ TauCeti.orderStatistic k (fun l : Fin n ↦ Y l ω)))
  let D := TauCeti.Probability.dirichletMeasure (fun _ : Fin (n + 1) ↦ (1 : ℝ))
  have hS : HasLaw S D P :=
    TauCeti.Probability.hasLaw_tupleSpacings_orderStatistics_iid_uniformMeasure hindep hlaw
  have hcov : cov[fun ω ↦ S ω i, fun ω ↦ S ω j; P] = -1 / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2)) := by
    have hmap_cov : cov[fun ω ↦ S ω i, fun ω ↦ S ω j; P] =
        cov[fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x i,
            fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x j; D] := by
      rw [← hS.map_eq, covariance_map
        (by rw [hS.map_eq]; exact
          (TauCeti.Probability.memLp_eval_dirichletMeasure _ 2).aestronglyMeasurable)
        (by rw [hS.map_eq]; exact
          (TauCeti.Probability.memLp_eval_dirichletMeasure _ 2).aestronglyMeasurable)
        hS.aemeasurable]
      rfl
    rw [hmap_cov, TauCeti.Probability.covariance_eval_dirichletMeasure_of_ne (fun _ ↦ one_pos) hij]
    have hsum1 : ∑ _k : Fin (n + 1), (1 : ℝ) = (n : ℝ) + 1 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hsum1]
    ring
  have heval_eq : ∀ k : Fin (n + 1),
      (fun ω ↦ TauCeti.tupleSpacings 0 1
        (fun m : Fin n ↦ TauCeti.orderStatistic m (fun l : Fin n ↦ Y l ω)) k) =
        fun ω ↦ S ω k := fun k ↦ by
    ext ω; simp [S]
  rw [heval_eq i, heval_eq j]
  refine ⟨hcov, fun hind ↦ ?_⟩
  have hzero := hind.covariance_eq_zero
    (hS.memLp_comp (TauCeti.Probability.memLp_eval_dirichletMeasure i 2))
    (hS.memLp_comp (TauCeti.Probability.memLp_eval_dirichletMeasure j 2))
  rw [hcov] at hzero
  have hneg : -1 / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2)) < 0 := by
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  linarith

/-- For every $n \ge 3$, $r \ge 1$, and $|\alpha| \le 1$, the exact variance of
$\widehat{I}(F_{R_{[r]}}, F_Y)$ under MTBUD ($\theta_1 = \theta_2 = 1$) is strictly smaller than
the independent-spacings expression $\frac{n}{(n + 1)^2 (n + 2)} \sum_{j=1}^{n-1} w_j^2$. -/
theorem variance_empiricalCPIRecord_uniformMeasure_lt_claimed {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {α : ℝ} {r n : ℕ}
    (hr : 1 ≤ r) (hn : 3 ≤ n) (hα : |α| ≤ 1)
    (hindep : ProbabilityTheory.iIndepFun (fun i : Fin n ↦ Y i) P)
    (hlaw : ∀ i : Fin n,
      ProbabilityTheory.HasLaw (Y i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    ProbabilityTheory.variance (fun ω ↦ empiricalCPIRecord r n α (fun k ↦ Y k ω)) P <
      (n : ℝ) / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2)) *
        ∑ j ∈ Finset.Ico 1 n,
          empiricalCPIWeight n (α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)) j ^ 2 := by
  let w : ℕ → ℝ := empiricalCPIWeight n (α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1))
  rw [variance_empiricalCPIRecord_uniformMeasure hr hindep hlaw]
  change (((n : ℝ) + 1) * (∑ j ∈ Finset.Ico 1 n, w j ^ 2) -
        (∑ j ∈ Finset.Ico 1 n, w j) ^ 2) / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2)) <
      (n : ℝ) / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2)) * ∑ j ∈ Finset.Ico 1 n, w j ^ 2
  rw [div_mul_eq_mul_div]
  refine div_lt_div_of_pos_right ?_ (by positivity)
  have hsq_gt : ∑ j ∈ Finset.Ico 1 n, w j ^ 2 < (∑ j ∈ Finset.Ico 1 n, w j) ^ 2 := by
    have hsplit : (∑ j ∈ Finset.Ico 1 n, w j) ^ 2 =
        (∑ j ∈ Finset.Ico 1 n, w j ^ 2) +
          ∑ i ∈ Finset.Ico 1 n, ∑ j ∈ (Finset.Ico 1 n).erase i, w i * w j := by
      rw [sq, Finset.sum_mul_sum]
      calc
        ∑ i ∈ Finset.Ico 1 n, ∑ j ∈ Finset.Ico 1 n, w i * w j
            = ∑ i ∈ Finset.Ico 1 n, (w i * w i +
                ∑ j ∈ (Finset.Ico 1 n).erase i, w i * w j) := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              rw [← Finset.add_sum_erase _ _ hi]
        _ = (∑ i ∈ Finset.Ico 1 n, w i ^ 2) +
              ∑ i ∈ Finset.Ico 1 n, ∑ j ∈ (Finset.Ico 1 n).erase i, w i * w j := by
              simp_rw [sq]
              exact Finset.sum_add_distrib
    rw [hsplit]
    have hcross_pos : 0 < ∑ i ∈ Finset.Ico 1 n, ∑ j ∈ (Finset.Ico 1 n).erase i, w i * w j := by
      have hw_pos : ∀ j ∈ Finset.Ico 1 n, 0 < w j := fun j hj ↦
        empiricalCPIWeight_record_pos hr (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2 hα
      have h1_mem : 1 ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
      have h2_mem : 2 ∈ (Finset.Ico 1 n).erase 1 :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
      refine Finset.sum_pos' (fun i hi ↦ Finset.sum_nonneg fun j hj ↦
        mul_nonneg (hw_pos i hi).le (hw_pos j (Finset.mem_of_mem_erase hj)).le) ?_
      refine ⟨1, h1_mem, Finset.sum_pos' (fun j hj ↦
        mul_nonneg (hw_pos 1 h1_mem).le (hw_pos j (Finset.mem_of_mem_erase hj)).le) ?_⟩
      exact ⟨2, h2_mem, mul_pos (hw_pos 1 h1_mem) (hw_pos 2 (Finset.mem_of_mem_erase h2_mem))⟩
    linarith
  linarith

/-- Concrete counterexample at $n = 3, r = 2, \alpha = 0$: on the product space of three i.i.d.
$\mathrm{Uniform}(0, 1)$ random variables, the exact variance of $\widehat{I}(F_{R_{[2]}}, F_Y)$
differs from the independent-spacings formula. -/
theorem mtbud_variance_formula_counterexample :
    let P : Measure (Fin 3 → ℝ) :=
      Measure.pi fun _ : Fin 3 ↦ TauCeti.Probability.uniformMeasure 0 1
    let Y : ℕ → (Fin 3 → ℝ) → ℝ := fun k ω ↦ if h : k < 3 then ω ⟨k, h⟩ else 0
    ProbabilityTheory.variance (fun ω ↦ empiricalCPIRecord 2 3 0 (fun k ↦ Y k ω)) P ≠
      (3 : ℝ) / (((3 : ℝ) + 1) ^ 2 * ((3 : ℝ) + 2)) *
        ∑ j ∈ Finset.Ico 1 3,
          empiricalCPIWeight 3 ((0 : ℝ) * ((2 : ℝ) ^ (1 - (2 : ℤ)) - 1)) j ^ 2 := by
  intro P Y
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (0 : ℝ) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have _ : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  have hcoord : (fun i : Fin 3 ↦ Y i) = fun i ω ↦ ω i := by
    ext i ω; simp [Y, i.isLt]
  have hindep : ProbabilityTheory.iIndepFun (fun i : Fin 3 ↦ Y i) P := by
    rw [hcoord]
    exact ProbabilityTheory.iIndepFun_pi (X := fun _ (x : ℝ) ↦ x) fun _ ↦ aemeasurable_id
  have hlaw : ∀ i : Fin 3,
      ProbabilityTheory.HasLaw (Y i) (TauCeti.Probability.uniformMeasure 0 1) P := by
    intro i
    have hi : Y i = fun ω : Fin 3 → ℝ ↦ ω i := by ext ω; simp [Y, i.isLt]
    rw [hi]
    exact ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ : Fin 3 ↦ TauCeti.Probability.uniformMeasure (0 : ℝ) 1)
        i).map_eq⟩
  exact ne_of_lt (variance_empiricalCPIRecord_uniformMeasure_lt_claimed
    (r := 2) (n := 3) (α := 0) (by omega) le_rfl (by simp) hindep hlaw)

/-- For $r \ge 2$ and $n \ge 2$, the expectation of $\widehat{I}(F_{R_{[r]}}, F_Y)$ under MTBUD
($\theta_1 = \theta_2 = 1$) is strictly decreasing in $\alpha$. -/
theorem integral_empiricalCPIRecord_uniformMeasure_strictAnti_alpha {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {α₁ α₂ : ℝ} {r n : ℕ}
    (hr : 2 ≤ r) (hn : 2 ≤ n) (hα : α₁ < α₂)
    (hindep : ProbabilityTheory.iIndepFun (fun i : Fin n ↦ Y i) P)
    (hlaw : ∀ i : Fin n,
      ProbabilityTheory.HasLaw (Y i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    ∫ ω, empiricalCPIRecord r n α₂ (fun k ↦ Y k ω) ∂P <
      ∫ ω, empiricalCPIRecord r n α₁ (fun k ↦ Y k ω) ∂P := by
  rw [integral_empiricalCPIRecord_uniformMeasure (by omega) hindep hlaw,
    integral_empiricalCPIRecord_uniformMeasure (by omega) hindep hlaw]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  refine Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩ fun j hj ↦ ?_
  obtain ⟨hj1, hjn⟩ := Finset.mem_Ico.mp hj
  exact empiricalCPIWeight_record_strictAnti_alpha hr hj1 hjn hα

/-- For i.i.d. $\mathrm{Uniform}(0, 1)$ samples,
$\lim_{n \to \infty} \mathrm{Var}[\widehat{I}(F_{R_{[r]}}, F_Y)] = 0$. -/
theorem tendsto_variance_empiricalCPIRecord_uniformMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {α : ℝ} {r : ℕ}
    (hr : 1 ≤ r) (hα : |α| ≤ 1)
    (hindep : ProbabilityTheory.iIndepFun Y P)
    (hlaw : ∀ i : ℕ,
      ProbabilityTheory.HasLaw (Y i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    Tendsto
      (fun n ↦ ProbabilityTheory.variance (fun ω ↦ empiricalCPIRecord r n α (fun k ↦ Y k ω)) P)
      atTop (𝓝 0) := by
  have hbound : Tendsto (fun n : ℕ ↦ 4 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have hadd : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h1 : Tendsto (fun n : ℕ ↦ (4 : ℝ) * ((n : ℝ) + 2)⁻¹) atTop (𝓝 ((4 : ℝ) * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hadd)
    simpa [div_eq_mul_inv] using h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun n ↦ variance_nonneg _ _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [variance_empiricalCPIRecord_uniformMeasure hr (hindep.precomp Fin.val_injective)
    (fun i ↦ hlaw i.1)]
  let w : ℕ → ℝ := empiricalCPIWeight n (α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1))
  have hc : |α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)| ≤ 1 :=
    (abs_alpha_mul_record_coeff_lt_one hr hα).le
  have hsum_le : ∑ j ∈ Finset.Ico 1 n, w j ^ 2 ≤ ((n - 1 : ℕ) : ℝ) * 4 := by
    calc
      ∑ j ∈ Finset.Ico 1 n, w j ^ 2 ≤ ∑ _j ∈ Finset.Ico 1 n, (4 : ℝ) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        obtain ⟨hj1, hjn⟩ := Finset.mem_Ico.mp hj
        have hpos : 0 < w j := empiricalCPIWeight_record_pos hr hj1 hjn hα
        have hle : w j ≤ 2 := empiricalCPIWeight_le_two hj1 hjn hc
        nlinarith
      _ = ((n - 1 : ℕ) : ℝ) * 4 := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hn1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
    have : n - 1 ≤ n + 1 := by omega
    exact_mod_cast this
  have hden_pos : 0 < ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) := by positivity
  calc
    (((n : ℝ) + 1) * (∑ j ∈ Finset.Ico 1 n, w j ^ 2) - (∑ j ∈ Finset.Ico 1 n, w j) ^ 2) /
        (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2))
        ≤ (((n : ℝ) + 1) * (((n - 1 : ℕ) : ℝ) * 4)) / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2)) := by
          refine div_le_div_of_nonneg_right ?_ hden_pos.le
          have hsq_nn : 0 ≤ (∑ j ∈ Finset.Ico 1 n, w j) ^ 2 := sq_nonneg _
          nlinarith [mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    _ ≤ (((n : ℝ) + 1) * (((n : ℝ) + 1) * 4)) / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2)) := by
          refine div_le_div_of_nonneg_right ?_ hden_pos.le
          nlinarith [hn1_le]
    _ = 4 / ((n : ℝ) + 2) := by
          have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
          have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
          field_simp [hn1, hn2]

/-! ### 4. Theorem 1: Strong Consistency of the Empirical CPI -/

private lemma cumulativePastInaccuracy_concomitantRecordCdf_eq {Q : Measure ℝ}
    [IsProbabilityMeasure Q] {r : ℕ} (hr : 1 ≤ r) (α : ℝ)
    (h0 : Q (Set.Iio 0) = 0) (hint : Integrable id Q) :
    InformationTheory.cumulativePastInaccuracy
        (concomitantRecordCdf (ProbabilityTheory.cdf Q) α r) (ProbabilityTheory.cdf Q) =
      (1 + α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)) *
          InformationTheory.cumulativeEntropyFun (ProbabilityTheory.cdf Q) -
        (α / 2) * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1) *
          InformationTheory.cumulativeEntropyFun (fun y ↦ ProbabilityTheory.cdf Q y ^ 2) := by
  let c : ℝ := α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)
  have hint1 : IntegrableOn
      (fun y ↦ ProbabilityTheory.cdf Q y * Real.log (ProbabilityTheory.cdf Q y))
      (Set.Ioi 0) volume := InformationTheory.integrableOn_Ioi_cdf_mul_log h0 hint
  have hint2_double : IntegrableOn
      (fun y ↦ ProbabilityTheory.cdf Q y ^ 2 * Real.log (ProbabilityTheory.cdf Q y ^ 2))
      (Set.Ioi 0) volume :=
    InformationTheory.integrableOn_Ioi_sq_mul_log_of_mem_Icc
      (ProbabilityTheory.monotone_cdf Q).measurable.aemeasurable
      (fun y _ ↦ ⟨ProbabilityTheory.cdf_nonneg Q y, ProbabilityTheory.cdf_le_one Q y⟩) hint1
  have hint2 : IntegrableOn
      (fun y ↦ ProbabilityTheory.cdf Q y ^ 2 * Real.log (ProbabilityTheory.cdf Q y))
      (Set.Ioi 0) volume := by
    have hfun : (fun y ↦ ProbabilityTheory.cdf Q y ^ 2 * Real.log (ProbabilityTheory.cdf Q y)) =
        fun y ↦ (1 / 2 : ℝ) *
          (ProbabilityTheory.cdf Q y ^ 2 * Real.log (ProbabilityTheory.cdf Q y ^ 2)) := by
      ext y
      rw [Real.log_pow, Nat.cast_ofNat]
      ring
    rw [hfun]
    exact hint2_double.const_mul (1 / 2)
  rw [InformationTheory.cumulativePastInaccuracy_def, InformationTheory.cumulativeEntropyFun_def,
    InformationTheory.cumulativeEntropyFun_sq_eq (fun y _ ↦ ProbabilityTheory.cdf_nonneg Q y)]
  have hcongr :
      ∫ y in Set.Ioi (0 : ℝ),
          concomitantRecordCdf (ProbabilityTheory.cdf Q) α r y *
            Real.log (ProbabilityTheory.cdf Q y) =
        ∫ y in Set.Ioi (0 : ℝ),
          ((1 + c) * (ProbabilityTheory.cdf Q y * Real.log (ProbabilityTheory.cdf Q y)) -
            c * (ProbabilityTheory.cdf Q y ^ 2 * Real.log (ProbabilityTheory.cdf Q y))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    rw [concomitantRecordCdf_eq _ _ hr]
    dsimp only [c]
    ring
  rw [hcongr, integral_sub (hint1.const_mul (1 + c)) (hint2.const_mul c),
    integral_const_mul, integral_const_mul]
  dsimp only [c]
  ring

/-- Strong consistency: for a pairwise independent sequence of identically distributed
nonnegative integrable random variables with common law `Q`, the empirical CPI
$\widehat{I}(F_{R_{[r]}}, F_Y)$ converges almost surely to $I(F_{R_{[r]}}, F_Y)$ as
$n \to \infty$. -/
theorem tendsto_empiricalCPIRecord_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {Y : ℕ → Ω → ℝ} {r : ℕ} {α : ℝ} (hr : 1 ≤ r)
    (hY : ∀ i, Measurable (Y i)) (hmap : ∀ i, P.map (Y i) = Q)
    (hindep : Pairwise fun i j ↦ ProbabilityTheory.IndepFun (Y i) (Y j) P)
    (h0 : Q (Set.Iio 0) = 0) (hint : Integrable id Q) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ empiricalCPIRecord r n α (fun k ↦ Y k ω)) atTop
      (𝓝 (InformationTheory.cumulativePastInaccuracy
        (concomitantRecordCdf (ProbabilityTheory.cdf Q) α r) (ProbabilityTheory.cdf Q))) := by
  have hint0 : Integrable (Y 0) P := by
    have hi : Integrable id (P.map (Y 0)) := by rwa [hmap 0]
    exact (integrable_map_measure aestronglyMeasurable_id (hY 0).aemeasurable).mp hi
  have hae_nn : ∀ᵐ ω ∂P, ∀ i, 0 ≤ Y i ω := by
    rw [ae_all_iff]
    intro i
    rw [ae_iff]
    have hpre : {ω : Ω | ¬ 0 ≤ Y i ω} = Y i ⁻¹' Set.Iio 0 := by ext ω; simp [not_le]
    rw [hpre, ← Measure.map_apply (hY i) measurableSet_Iio, hmap i]
    exact h0
  have hce := InformationTheory.tendsto_empiricalCumulativeEntropy_ae hY hmap hindep h0 hint0
  have hce2 := InformationTheory.tendsto_empiricalCumulativeEntropy_sq_ae hY hmap hindep h0 hint0
  filter_upwards [hae_nn, hce, hce2] with ω hω_nn hω_ce hω_ce2
  rw [cumulativePastInaccuracy_concomitantRecordCdf_eq hr α h0 hint,
    ← tendsto_add_atTop_iff_nat 1]
  have hcomb : (fun n : ℕ ↦ empiricalCPIRecord r (n + 1) α (fun k ↦ Y k ω)) =
      fun n : ℕ ↦
        (1 + α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)) *
            InformationTheory.empiricalCumulativeEntropy (fun k ↦ Y k ω) n -
          (α / 2) * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1) *
            InformationTheory.cumulativeEntropyFun
              (fun y ↦ ProbabilityTheory.empiricalCdf (fun k ↦ Y k ω) n y ^ 2) := by
    ext n
    simpa only [Nat.add_sub_cancel] using
      empiricalCPIRecord_eq_linear_comb hr (Nat.le_add_left 1 n) (fun k _ ↦ hω_nn k)
  rw [hcomb]
  exact (tendsto_const_nhds.mul hω_ce).sub (tendsto_const_nhds.mul hω_ce2)

end Papers.arxiv_2009_01800
