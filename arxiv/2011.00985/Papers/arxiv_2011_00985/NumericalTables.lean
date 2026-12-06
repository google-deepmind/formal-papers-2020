module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristides Dasso, Ana Funes, Daniel Riesco,
   Germán Montejano, "Computing Power, Key Length and Cryptanalysis. An Unending Battle?",
   arXiv:2011.00985, https://arxiv.org/abs/2011.00985. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_00985.KeyLengthModel
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Verified Numerical Tables and Source Discrepancy Proofs

Formalizes the quantitative calculations in Tables 2–8 and Sections 3.2–5 of
Aristides Dasso, Ana Funes, Daniel Riesco, and Germán Montejano,
"Computing Power, Key Length and Cryptanalysis. An Unending Battle?" (`arXiv:2011.00985`),
together with standard-Lean-axioms disproofs and sharp repairs for three arithmetic discrepancies
found in the compiled preprint (`Table 7` / Section 5, `Table 2` / Section 3.2, and the
2039–2018 year difference in Section 5).

## Main definitions

* `Papers.arxiv_2011_00985.gnfsEffortApprox`, `effortRatioApprox`, `estimatedFactorTimeApprox`:
  GNFS effort, relative hardness, and estimated factoring time evaluated with the preprint's
  rounded leading constant `c = 1.923` (`Section 3.2`: `c = (64/9)^(1/3) ≈ 1.923`).

## Main results

* `table3_rsa512_speedup`, `table3_rsa768_bitlength_ratio`, `table3_rsa768_time_ratio`:
  historical factoring-time comparisons (Table 3, Section 4.1).
* `table4_projected_hours_18m`, `table4_implied_doubling_period`:
  Moore's law calibration on RSA-512 (1999 vs. 2015, Table 4, Section 4.2).
* `gnfsEffort_two_pow_*_bounds`, `gnfsEffort_bitLength_*_bounds`,
  `gnfsEffortApprox_bitLength_*_bounds`:
  rigorous interval enclosures for GNFS effort `L[n]` across RSA-512, RSA-768, RSA-1024, and
  RSA-2048 under both exact `c = (64/9)^(1/3)` and rounded `c = 1.923` (Table 5, Section 4.3).
* `table5_effortRatios_two_pow`, `table5_effortRatios_bitLength`,
  `table6_estimatedTimes_4h`, `table6_estimatedTimes_4h_bitLength`,
  `table8_oneMinute_rsa768_bounds`, `table8_oneMinute_rsa1024_gt_14_years`,
  `table8_oneMinute_rsa1024_worstCase_lt_14_years`,
  `table8_oneMinute_rsa1024_gt_14_years_of_sq_le`,
  `table8_oneMinute_rsa2048_gt_16_billion_years` (and `*_approx*` counterparts for `c = 1.923`),
  plus `table5_table6_table8_rounded_calibration`:
  verified relative hardness ratios and time projections (Tables 5, 6, 8; Sections 4.3–6).
* `table7_row4_2021_disproof`, `table7_row5_2027_disproof`, `table7_row6_2039_disproof`,
  `table7_row7_2063_disproof`, `table7_row8_2111_disproof`, `table7_corrected_halving_schedule`,
  `table7_one_minute_threshold`, `table7_inverse_linear_artifact`:
  disproofs and exact repairs for Table 7 and Section 5.
* `table2_mpqs_to_nfs_factor`, `table2_rsa155_extrapolation_disproof`,
  `section5_year_diff_2039_2018`:
  factor-of-5 MPQS-to-NFS improvement and disproofs/repairs for the RSA-155 extrapolation ratio
  (Section 3.2 vs. Table 2) and the 2039–2018 year span (Section 5).
-/

public section

namespace Papers.arxiv_2011_00985

open Finset

/-! ### Private Elementary Real-Interval Helpers -/

private theorem log_five_bounds :
    (16094379123 : ℝ) / 10000000000 < Real.log 5 ∧
      Real.log 5 < (16094379126 : ℝ) / 10000000000 := by
  have h := abs_sub_le_iff.mp Real.log_five_near_10
  constructor <;> linarith

private theorem log_ten_bounds :
    (2302585092 : ℝ) / 1000000000 < Real.log 10 ∧
      Real.log 10 < (2302585094 : ℝ) / 1000000000 := by
  have h10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  have ⟨h5lo, h5hi⟩ := log_five_bounds
  constructor <;> linarith

private theorem log_seven_bounds :
    (194591014 : ℝ) / 100000000 < Real.log 7 ∧ Real.log 7 < (194591016 : ℝ) / 100000000 := by
  have h7 : Real.log 7 = 3 * Real.log 2 + Real.log (1 - (1 : ℝ) / 8) := by
    have hmul : (7 : ℝ) = (2 : ℝ) ^ (3 : ℕ) * (1 - (1 : ℝ) / 8) := by norm_num
    rw [hmul, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hz := Real.abs_log_sub_add_sum_range_le (x := (1 : ℝ) / 8) (by norm_num) 8
  norm_num [Finset.sum_range_succ] at hz
  have habs := abs_le.mp hz
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  constructor <;> linarith

private theorem log_log_two_bounds :
    -(366514 : ℝ) / 1000000 < Real.log (Real.log 2) ∧
      Real.log (Real.log 2) < -(366512 : ℝ) / 1000000 := by
  have h2lo := Real.log_two_gt_d9; have h2hi := Real.log_two_lt_d9
  have h3lo := Real.log_three_gt_d9; have h3hi := Real.log_three_lt_d9
  have hlo_arg : (2 : ℝ) / 3 / (1 - 382033 / 10000000) < Real.log 2 := by
    have : (2 : ℝ) / 3 / (1 - 382033 / 10000000) < 0.6931471803 := by norm_num
    linarith
  have hhi_arg : Real.log 2 < (2 : ℝ) / 3 / (1 - 382034 / 10000000) := by
    have : (0.6931471808 : ℝ) < (2 : ℝ) / 3 / (1 - 382034 / 10000000) := by norm_num
    linarith
  have hlog_lo := Real.log_lt_log (by positivity) hlo_arg
  have hlog_hi := Real.log_lt_log (Real.log_pos (by norm_num)) hhi_arg
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
    at hlog_lo hlog_hi
  have h1 := abs_le.mp (Real.abs_log_sub_add_sum_range_le (x := (382033 : ℝ) / 10000000)
    (by norm_num) 5)
  have h2 := abs_le.mp (Real.abs_log_sub_add_sum_range_le (x := (382034 : ℝ) / 10000000)
    (by norm_num) 5)
  norm_num [Finset.sum_range_succ] at h1 h2
  constructor <;> linarith

private theorem log_one_sub_small_bounds {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 500) :
    -(x + 2 * x ^ 2) < Real.log (1 - x) ∧ Real.log (1 - x) < -x := by
  have hz := Real.abs_log_sub_add_sum_range_le (x := x)
    (by rw [abs_of_pos hx0]; linarith) 1
  rw [abs_of_pos hx0, Finset.sum_range_one] at hz
  norm_num at hz
  have habs := abs_le.mp hz
  have hdiv : x ^ 2 / (1 - x) < 2 * x ^ 2 := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  constructor
  · linarith
  · have hle := Real.log_le_sub_one_of_pos (show 0 < 1 - x by linarith)
    have hne : Real.log (1 - x) ≠ -x := by
      intro heq
      have h1 : Real.exp (Real.log (1 - x)) = Real.exp (-x) := congrArg Real.exp heq
      rw [Real.exp_log (by linarith)] at h1
      have hstrict := Real.add_one_lt_exp (neg_ne_zero.mpr hx0.ne')
      linarith
    exact lt_of_le_of_ne (by linarith) hne

private theorem rpow_one_third_bounds {x lo hi : ℝ} (hlo0 : 0 ≤ lo) (hlo : lo ^ 3 < x)
    (hhi : x < hi ^ 3) : lo < x ^ ((1 : ℝ) / 3) ∧ x ^ ((1 : ℝ) / 3) < hi := by
  have hx0 : 0 ≤ x := le_trans (pow_nonneg hlo0 3) hlo.le
  have hhi0 : 0 ≤ hi := by
    by_contra hneg
    push Not at hneg
    have : hi ^ 3 < 0 := Odd.pow_neg (by decide) hneg
    linarith
  have hlo' : lo ^ (3 : ℝ) < x := by
    rwa [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hhi' : x < hi ^ (3 : ℝ) := by
    rwa [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  constructor
  · have h := Real.rpow_lt_rpow (by positivity) hlo' (show (0 : ℝ) < 1 / 3 by norm_num)
    rwa [← Real.rpow_mul hlo0, show (3 : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at h
  · have h := Real.rpow_lt_rpow hx0 hhi' (show (0 : ℝ) < 1 / 3 by norm_num)
    rwa [← Real.rpow_mul hhi0, show (3 : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at h

private theorem rpow_two_thirds_bounds {x lo hi : ℝ} (hx0 : 0 ≤ x) (hlo0 : 0 ≤ lo)
    (hlo : lo ^ 3 < x ^ 2) (hhi : x ^ 2 < hi ^ 3) :
    lo < x ^ ((2 : ℝ) / 3) ∧ x ^ ((2 : ℝ) / 3) < hi := by
  have h23 : x ^ ((2 : ℝ) / 3) = (x ^ 2) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx0]
    norm_num
  rw [h23]
  exact rpow_one_third_bounds hlo0 hlo hhi

private theorem exp_range7_bounds {r r_lo r_hi : ℝ} (hr0 : 0 ≤ r_lo) (hlo : r_lo ≤ r)
    (hhi : r ≤ r_hi) (hr1 : r_hi ≤ 1) :
    (∑ m ∈ Finset.range 7, r_lo ^ m / (m.factorial : ℝ)) ≤ Real.exp r ∧
      Real.exp r ≤
        (∑ m ∈ Finset.range 7, r_hi ^ m / (m.factorial : ℝ)) +
          r_hi ^ 7 * (7 + 1 : ℝ) / ((Nat.factorial 7 : ℝ) * 7) := by
  constructor
  · exact le_trans (Real.sum_le_exp_of_nonneg hr0 7) (Real.exp_le_exp.mpr hlo)
  · exact le_trans (Real.exp_le_exp.mpr hhi)
      (Real.exp_bound' (le_trans hr0 (le_trans hlo hhi)) hr1 (by norm_num))

/-- GNFS effort evaluated with the preprint's rounded constant `c = 1.923`
(Section 3.2: `c = (64/9)^(1/3) ≈ 1.923`). -/
@[expose] noncomputable def gnfsEffortApprox (n : ℝ) : ℝ :=
  lNotation n gnfsExponent (1923 / 1000)

/-- Relative GNFS factoring hardness `L[n₁, 1/3, 1.923] / L[n₀, 1/3, 1.923]`
with the rounded constant `c = 1.923` ("Times harder" in Table 5). -/
@[expose] noncomputable def effortRatioApprox (n₀ n₁ : ℝ) : ℝ :=
  gnfsEffortApprox n₁ / gnfsEffortApprox n₀

/-- Static estimated factoring time using the rounded constant `c = 1.923`
(Tables 6 & 8). -/
@[expose] noncomputable def estimatedFactorTimeApprox (T₀ n₀ n₁ : ℝ) : ℝ :=
  T₀ * effortRatioApprox n₀ n₁

/-- Rounded-constant GNFS effort is strictly positive for all real arguments. -/
theorem gnfsEffortApprox_pos (n : ℝ) : 0 < gnfsEffortApprox n :=
  lNotation_pos n gnfsExponent (1923 / 1000)

/-- Rounded-constant GNFS effort is strictly increasing on `(e, ∞)`. -/
theorem gnfsEffortApprox_strictMono {n₁ n₂ : ℝ} (hn₁ : Real.exp 1 < n₁) (h12 : n₁ < n₂) :
    gnfsEffortApprox n₁ < gnfsEffortApprox n₂ := by
  have hge : gnfsExponent = (1 : ℝ) / 3 := rfl
  exact lNotation_strictMono_n (by rw [hge]; norm_num) (by rw [hge]; norm_num)
    (by norm_num) hn₁ h12

/-- Rounded-constant GNFS effort is monotone on `(e, ∞)`. -/
theorem gnfsEffortApprox_mono {n₁ n₂ : ℝ} (hn₁ : Real.exp 1 < n₁) (h12 : n₁ ≤ n₂) :
    gnfsEffortApprox n₁ ≤ gnfsEffortApprox n₂ := by
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · exact le_rfl
  · exact (gnfsEffortApprox_strictMono hn₁ hlt).le

/-- For `n > e`, `gnfsEffort n < gnfsEffortApprox n` since `(64/9)^(1/3) < 1.923`. -/
theorem gnfsEffort_lt_gnfsEffortApprox {n : ℝ} (hn : Real.exp 1 < n) :
    gnfsEffort n < gnfsEffortApprox n :=
  lNotation_strictMono_c hn gnfsConstant_bounds.2

/-- Lower-bound equivalence for `effortRatioApprox`. -/
theorem lt_effortRatioApprox_iff {x n₀ n₁ : ℝ} :
    x < effortRatioApprox n₀ n₁ ↔ x * gnfsEffortApprox n₀ < gnfsEffortApprox n₁ := by
  unfold effortRatioApprox
  exact lt_div_iff₀ (gnfsEffortApprox_pos n₀)

/-- Upper-bound equivalence for `effortRatioApprox`. -/
theorem effortRatioApprox_lt_iff {x n₀ n₁ : ℝ} :
    effortRatioApprox n₀ n₁ < x ↔ gnfsEffortApprox n₁ < x * gnfsEffortApprox n₀ := by
  unfold effortRatioApprox
  exact div_lt_iff₀ (gnfsEffortApprox_pos n₀)

/-- Unit baseline time simplification for `estimatedFactorTimeApprox`. -/
@[simp] theorem estimatedFactorTimeApprox_one (n₀ n₁ : ℝ) :
    estimatedFactorTimeApprox 1 n₀ n₁ = effortRatioApprox n₀ n₁ := by
  simp [estimatedFactorTimeApprox]

/-- Scaling the baseline factoring time scales `estimatedFactorTimeApprox` linearly. -/
theorem estimatedFactorTimeApprox_scale (s T₀ n₀ n₁ : ℝ) :
    estimatedFactorTimeApprox (s * T₀) n₀ n₁ = s * estimatedFactorTimeApprox T₀ n₀ n₁ := by
  unfold estimatedFactorTimeApprox
  ring

/-- Compact GNFS effort interval wrapper from rational bounds on `ln n` and `ln ln n`
for any `c ∈ (1.922999, 1.923]`. -/
private theorem lNotation_gnfs_bounds_compact {c n ln_lo ln_hi ll_lo ll_hi a_lo a_hi b_lo b_hi
    r_lo r_hi m_lo m_hi : ℝ} {k : ℕ}
    (hc_lo : (1922999 : ℝ) / 1000000 < c) (hc_hi : c ≤ 1923 / 1000)
    (hln : ln_lo < Real.log n ∧ Real.log n < ln_hi)
    (hll : ll_lo < Real.log (Real.log n) ∧ Real.log (Real.log n) < ll_hi)
    (hrat : 0 < ln_lo ∧ 0 < ll_lo ∧ 0 ≤ a_lo ∧ a_lo ^ 3 < ln_lo ∧ ln_hi < a_hi ^ 3 ∧
      0 ≤ b_lo ∧ b_lo ^ 3 < ll_lo ^ 2 ∧ ll_hi ^ 2 < b_hi ^ 3 ∧
      0 ≤ r_lo ∧ r_hi ≤ 1 ∧
      (k : ℝ) * (2302585094 / 1000000000) + r_lo ≤ (1922999 / 1000000) * a_lo * b_lo ∧
      (1923 / 1000) * a_hi * b_hi ≤ (k : ℝ) * (2302585092 / 1000000000) + r_hi ∧
      m_lo < ∑ m ∈ Finset.range 7, r_lo ^ m / (m.factorial : ℝ) ∧
      (∑ m ∈ Finset.range 7, r_hi ^ m / (m.factorial : ℝ)) +
        r_hi ^ 7 * (7 + 1 : ℝ) / ((Nat.factorial 7 : ℝ) * 7) < m_hi) :
    m_lo * (10 : ℝ) ^ k < lNotation n gnfsExponent c ∧
      lNotation n gnfsExponent c < m_hi * (10 : ℝ) ^ k := by
  rcases hrat with ⟨hln0, hll0, ha0, ha_lo, ha_hi, hb0, hb_lo, hb_hi, hr0, hr1, hy_lo, hy_hi,
    hm_lo, hm_hi⟩
  have ⟨h10_lo, h10_hi⟩ := log_ten_bounds
  have hlog_pos : 0 < Real.log n := lt_trans hln0 hln.1
  have hll_pos : 0 < Real.log (Real.log n) := lt_trans hll0 hll.1
  have ⟨ha1, ha2⟩ := rpow_one_third_bounds ha0 (lt_trans ha_lo hln.1) (lt_trans hln.2 ha_hi)
  have ⟨hb1, hb2⟩ := rpow_two_thirds_bounds hll_pos.le hb0
    (lt_trans hb_lo (by nlinarith)) (lt_trans (by nlinarith) hb_hi)
  set y : ℝ := c * (Real.log n) ^ ((1 : ℝ) / 3) * (Real.log (Real.log n)) ^ ((2 : ℝ) / 3)
  have hya_lo : (1922999 / 1000000) * a_lo * b_lo < y := by
    have : (1922999 / 1000000) * a_lo < c * (Real.log n) ^ ((1 : ℝ) / 3) := by
      have : (0 : ℝ) < (Real.log n) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hlog_pos _; nlinarith
    have : (0 : ℝ) < (Real.log (Real.log n)) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hll_pos _
    nlinarith
  have hya_hi : y < (1923 / 1000) * a_hi * b_hi := by
    have ha_hi_pos : 0 < a_hi := lt_trans (lt_of_le_of_lt ha0 ha1) ha2
    have : c * (Real.log n) ^ ((1 : ℝ) / 3) < (1923 / 1000) * a_hi := by
      have : (0 : ℝ) < (Real.log n) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hlog_pos _; nlinarith
    have : (0 : ℝ) < (Real.log (Real.log n)) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hll_pos _
    nlinarith
  set r : ℝ := y - (k : ℝ) * Real.log 10
  have hr_lo : r_lo ≤ r := by
    have := mul_le_mul_of_nonneg_left h10_hi.le (Nat.cast_nonneg k); linarith
  have hr_hi : r ≤ r_hi := by
    have := mul_le_mul_of_nonneg_left h10_lo.le (Nat.cast_nonneg k); linarith
  have ⟨he_lo, he_hi⟩ := exp_range7_bounds hr0 hr_lo hr_hi hr1
  have hl_eq : lNotation n gnfsExponent c = Real.exp r * (10 : ℝ) ^ k := by
    have hexp_def : lNotation n gnfsExponent c = Real.exp (c * (Real.log n) ^ ((1 : ℝ) / 3) *
        (Real.log (Real.log n)) ^ (1 - (1 : ℝ) / 3)) := rfl
    rw [hexp_def, show (1 : ℝ) - (1 : ℝ) / 3 = (2 : ℝ) / 3 by norm_num,
      show c * (Real.log n) ^ ((1 : ℝ) / 3) * (Real.log (Real.log n)) ^ ((2 : ℝ) / 3) =
        r + (k : ℝ) * Real.log 10 by simp only [y, r]; ring,
      Real.exp_add, ← Real.log_pow, Real.exp_log (by positivity)]
  rw [hl_eq]
  have h10k : (0 : ℝ) < (10 : ℝ) ^ k := by positivity
  exact ⟨mul_lt_mul_of_pos_right (lt_of_lt_of_le hm_lo he_lo) h10k,
    mul_lt_mul_of_pos_right (lt_of_le_of_lt he_hi hm_hi) h10k⟩

/-! ### Table 3 & Section 4.1: Historical RSA Factoring Comparisons -/

/-- RSA-512 in 2015 (4 hours) took `1,260` times fewer hours than RSA-512 in 1999 (5,040 hours)
(Table 3 & Section 4.1). -/
theorem table3_rsa512_speedup : (5040 : ℝ) / 4 = 1260 := by norm_num

/-- RSA-768 is `1.5` times longer in bits than RSA-512 (Section 4.1). -/
theorem table3_rsa768_bitlength_ratio : (768 : ℝ) / 512 = 3 / 2 := by norm_num

/-- RSA-768 in 2009 (21,600 hours) took `30 / 7 ∈ (4.285, 4.286)` times longer than RSA-512 in
1999 (5,040 hours), rounding to `4.29` (Table 3) and `4.3` (Section 4.1). -/
theorem table3_rsa768_time_ratio :
    (4285 : ℝ) / 1000 < (21600 : ℝ) / 5040 ∧ (21600 : ℝ) / 5040 < 4286 / 1000 := by norm_num

/-! ### Table 4 & Section 4.2: Moore's Law Calibration (1999 vs. 2015) -/

/-- There are `192` months between 1999 and 2015 (Table 4 & Section 4.2). -/
theorem table4_months_between : (2015 - 1999) * 12 = 192 := by norm_num

/-- There are `32 / 3 ≈ 10.67` periods of 18 months in 192 months (Section 4.2). -/
theorem table4_periods_18m : (192 : ℝ) / 18 = 32 / 3 := by norm_num

/-- Under 18-month doubling from 5,040 hours in 1999, the projected 2015 factoring time
`5040 * 2^(-(192 / 18))` lies in `(3.10058, 3.10059)` hours, matching Table 4's `3.10059`
(Table 4 & Section 4.2). -/
theorem table4_projected_hours_18m :
    (310058 : ℝ) / 100000 < mooreTime 5040 18 192 ∧
      mooreTime 5040 18 192 < 310059 / 100000 := by
  have heq : mooreTime 5040 18 192 = (315 : ℝ) / (64 * (4 : ℝ) ^ ((1 : ℝ) / 3)) := by
    rw [mooreTime_eq_div_two_rpow,
      show (192 / 18 : ℝ) = (10 : ℝ) + (2 / 3 : ℝ) by norm_num,
      Real.rpow_add (by norm_num)]
    have h10 : (2 : ℝ) ^ (10 : ℝ) = 1024 := by
      rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    have h23 : (2 : ℝ) ^ ((2 : ℝ) / 3) = (4 : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h10, h23]
    ring
  rw [heq]
  have ⟨h4lo, h4hi⟩ := rpow_one_third_bounds (x := (4 : ℝ))
    (lo := 1587400 / 1000000) (hi := 1587402 / 1000000) (by norm_num) (by norm_num) (by norm_num)
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith

/-- The empirical doubling period `192 / log₂(5040 / 4)` from 1999 (5,040 hours) to 2015
(4 hours) lies in `(18.6422, 18.6423)` months, matching Table 4's `18.6422`
(Table 4 & Section 4.2). -/
theorem table4_implied_doubling_period :
    (186422 : ℝ) / 10000 < impliedDoublingPeriod 5040 4 192 ∧
      impliedDoublingPeriod 5040 4 192 < 186423 / 10000 := by
  rw [impliedDoublingPeriod_eq_mul_log_div, show (5040 : ℝ) / 4 = 1260 by norm_num]
  have h1260 : Real.log 1260 = 2 * Real.log 2 + 2 * Real.log 3 + Real.log 5 + Real.log 7 := by
    have hfac : (1260 : ℝ) = ((2 : ℝ) ^ (2 : ℕ) * (3 : ℝ) ^ (2 : ℕ)) * (5 * 7) := by norm_num
    rw [hfac, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    norm_num
    ring
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  have h3lo := Real.log_three_gt_d9
  have h3hi := Real.log_three_lt_d9
  have ⟨h5lo, h5hi⟩ := log_five_bounds
  have ⟨h7lo, h7hi⟩ := log_seven_bounds
  have h1260_lo : (7138866 : ℝ) / 1000000 < Real.log 1260 := by rw [h1260]; linarith
  have h1260_hi : Real.log 1260 < (7138868 : ℝ) / 1000000 := by rw [h1260]; linarith
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hlog1260_pos : 0 < Real.log 1260 := by linarith
  constructor
  · rw [lt_div_iff₀ hlog1260_pos]; nlinarith
  · rw [div_lt_iff₀ hlog1260_pos]; nlinarith

/-! ### Tables 5, 6, and 8: GNFS Effort and Time Bounds for RSA-512, 768, 1024, 2048 -/

private theorem lNotation_gnfs_two_pow_512_bounds {c : ℝ}
    (hc_lo : (1922999 : ℝ) / 1000000 < c) (hc_hi : c ≤ 1923 / 1000) :
    (17549 : ℝ) / 10000 * (10 : ℝ) ^ (19 : ℕ) <
        lNotation ((2 : ℝ) ^ (512 : ℕ)) gnfsExponent c ∧
      lNotation ((2 : ℝ) ^ (512 : ℕ)) gnfsExponent c <
        (17586 : ℝ) / 10000 * (10 : ℝ) ^ (19 : ℕ) := by
  have h2lo := Real.log_two_gt_d9; have h2hi := Real.log_two_lt_d9
  have ⟨hll2_lo, hll2_hi⟩ := log_log_two_bounds
  have hln : Real.log ((2 : ℝ) ^ (512 : ℕ)) = 512 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have hll : Real.log (Real.log ((2 : ℝ) ^ (512 : ℕ))) =
      9 * Real.log 2 + Real.log (Real.log 2) := by
    rw [hln, Real.log_mul (by norm_num) (Real.log_pos (by norm_num)).ne',
      show (512 : ℝ) = (2 : ℝ) ^ (9 : ℕ) by norm_num, Real.log_pow]; norm_num
  exact lNotation_gnfs_bounds_compact hc_lo hc_hi
    (ln_lo := 354891 / 1000) (ln_hi := 354892 / 1000) (ll_lo := 58718 / 10000)
    (ll_hi := 58719 / 10000) (a_lo := 70799 / 10000) (a_hi := 70800 / 10000)
    (b_lo := 32547 / 10000) (b_hi := 32548 / 10000) (r_lo := 56245 / 100000)
    (r_hi := 56447 / 100000) (k := 19) ⟨by rw [hln]; linarith, by rw [hln]; linarith⟩
    ⟨by rw [hll]; linarith, by rw [hll]; linarith⟩
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

/-- GNFS effort enclosure at `2^512`: `L[2^512] ∈ (1.7549e19, 1.7586e19)`. -/
theorem gnfsEffort_two_pow_512_bounds :
    (17549 : ℝ) / 10000 * (10 : ℝ) ^ (19 : ℕ) < gnfsEffort ((2 : ℝ) ^ (512 : ℕ)) ∧
      gnfsEffort ((2 : ℝ) ^ (512 : ℕ)) < (17586 : ℝ) / 10000 * (10 : ℝ) ^ (19 : ℕ) :=
  lNotation_gnfs_two_pow_512_bounds gnfsConstant_bounds.1 gnfsConstant_bounds.2.le

private theorem lNotation_gnfs_two_pow_511_bounds {c : ℝ}
    (hc_lo : (1922999 : ℝ) / 1000000 < c) (hc_hi : c ≤ 1923 / 1000) :
    (16866 : ℝ) / 10000 * (10 : ℝ) ^ (19 : ℕ) <
        lNotation ((2 : ℝ) ^ (511 : ℕ)) gnfsExponent c ∧
      lNotation ((2 : ℝ) ^ (511 : ℕ)) gnfsExponent c <
        (16925 : ℝ) / 10000 * (10 : ℝ) ^ (19 : ℕ) := by
  have h2lo := Real.log_two_gt_d9; have h2hi := Real.log_two_lt_d9
  have ⟨hll2_lo, hll2_hi⟩ := log_log_two_bounds
  have ⟨hs_lo, hs_hi⟩ := log_one_sub_small_bounds (x := (1 : ℝ) / 512) (by norm_num) (by norm_num)
  have hln : Real.log ((2 : ℝ) ^ (511 : ℕ)) = 511 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have hll : Real.log (Real.log ((2 : ℝ) ^ (511 : ℕ))) =
      9 * Real.log 2 + Real.log (1 - (1 : ℝ) / 512) + Real.log (Real.log 2) := by
    rw [hln, Real.log_mul (by norm_num) (Real.log_pos (by norm_num)).ne',
      show (511 : ℝ) = (2 : ℝ) ^ (9 : ℕ) * (1 - (1 : ℝ) / 512) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  exact lNotation_gnfs_bounds_compact hc_lo hc_hi
    (ln_lo := 354198 / 1000) (ln_hi := 354199 / 1000) (ll_lo := 58698 / 10000)
    (ll_hi := 58699 / 10000) (a_lo := 70753 / 10000) (a_hi := 70754 / 10000)
    (b_lo := 32539 / 10000) (b_hi := 32541 / 10000) (r_lo := 52277 / 100000)
    (r_hi := 52615 / 100000) (k := 19) ⟨by rw [hln]; linarith, by rw [hln]; linarith⟩
    ⟨by rw [hll]; linarith, by rw [hll]; linarith⟩
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

/-- GNFS effort enclosure at `2^511`: `L[2^511] ∈ (1.6866e19, 1.6925e19)`. -/
theorem gnfsEffort_two_pow_511_bounds :
    (16866 : ℝ) / 10000 * (10 : ℝ) ^ (19 : ℕ) < gnfsEffort ((2 : ℝ) ^ (511 : ℕ)) ∧
      gnfsEffort ((2 : ℝ) ^ (511 : ℕ)) < (16925 : ℝ) / 10000 * (10 : ℝ) ^ (19 : ℕ) :=
  lNotation_gnfs_two_pow_511_bounds gnfsConstant_bounds.1 gnfsConstant_bounds.2.le

private theorem lNotation_gnfs_two_pow_768_bounds {c : ℝ}
    (hc_lo : (1922999 : ℝ) / 1000000 < c) (hc_hi : c ≤ 1923 / 1000) :
    (10757 : ℝ) / 10000 * (10 : ℝ) ^ (23 : ℕ) <
        lNotation ((2 : ℝ) ^ (768 : ℕ)) gnfsExponent c ∧
      lNotation ((2 : ℝ) ^ (768 : ℕ)) gnfsExponent c <
        (10782 : ℝ) / 10000 * (10 : ℝ) ^ (23 : ℕ) := by
  have h2lo := Real.log_two_gt_d9; have h2hi := Real.log_two_lt_d9
  have h3lo := Real.log_three_gt_d9; have h3hi := Real.log_three_lt_d9
  have ⟨hll2_lo, hll2_hi⟩ := log_log_two_bounds
  have hln : Real.log ((2 : ℝ) ^ (768 : ℕ)) = 768 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have hll : Real.log (Real.log ((2 : ℝ) ^ (768 : ℕ))) =
      Real.log 3 + 8 * Real.log 2 + Real.log (Real.log 2) := by
    rw [hln, Real.log_mul (by norm_num) (Real.log_pos (by norm_num)).ne',
      show (768 : ℝ) = 3 * (2 : ℝ) ^ (8 : ℕ) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  exact lNotation_gnfs_bounds_compact hc_lo hc_hi
    (ln_lo := 532337 / 1000) (ln_hi := 532338 / 1000) (ll_lo := 62772 / 10000)
    (ll_hi := 62773 / 10000) (a_lo := 81045 / 10000) (a_hi := 81046 / 10000)
    (b_lo := 34028 / 10000) (b_hi := 34029 / 10000) (r_lo := 7299 / 100000)
    (r_hi := 7524 / 100000) (k := 23) ⟨by rw [hln]; linarith, by rw [hln]; linarith⟩
    ⟨by rw [hll]; linarith, by rw [hll]; linarith⟩
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

/-- GNFS effort enclosure at `2^768`: `L[2^768] ∈ (1.0757e23, 1.0782e23)`. -/
theorem gnfsEffort_two_pow_768_bounds :
    (10757 : ℝ) / 10000 * (10 : ℝ) ^ (23 : ℕ) < gnfsEffort ((2 : ℝ) ^ (768 : ℕ)) ∧
      gnfsEffort ((2 : ℝ) ^ (768 : ℕ)) < (10782 : ℝ) / 10000 * (10 : ℝ) ^ (23 : ℕ) :=
  lNotation_gnfs_two_pow_768_bounds gnfsConstant_bounds.1 gnfsConstant_bounds.2.le

private theorem lNotation_gnfs_two_pow_767_bounds {c : ℝ}
    (hc_lo : (1922999 : ℝ) / 1000000 < c) (hc_hi : c ≤ 1923 / 1000) :
    (10432 : ℝ) / 10000 * (10 : ℝ) ^ (23 : ℕ) <
        lNotation ((2 : ℝ) ^ (767 : ℕ)) gnfsExponent c ∧
      lNotation ((2 : ℝ) ^ (767 : ℕ)) gnfsExponent c <
        (10472 : ℝ) / 10000 * (10 : ℝ) ^ (23 : ℕ) := by
  have h2lo := Real.log_two_gt_d9; have h2hi := Real.log_two_lt_d9
  have h3lo := Real.log_three_gt_d9; have h3hi := Real.log_three_lt_d9
  have ⟨hll2_lo, hll2_hi⟩ := log_log_two_bounds
  have ⟨hs_lo, hs_hi⟩ := log_one_sub_small_bounds (x := (1 : ℝ) / 768) (by norm_num) (by norm_num)
  have hln : Real.log ((2 : ℝ) ^ (767 : ℕ)) = 767 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have hll : Real.log (Real.log ((2 : ℝ) ^ (767 : ℕ))) =
      Real.log 3 + 8 * Real.log 2 + Real.log (1 - (1 : ℝ) / 768) + Real.log (Real.log 2) := by
    rw [hln, Real.log_mul (by norm_num) (Real.log_pos (by norm_num)).ne',
      show (767 : ℝ) = (3 * (2 : ℝ) ^ (8 : ℕ)) * (1 - (1 : ℝ) / 768) by norm_num,
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  exact lNotation_gnfs_bounds_compact hc_lo hc_hi
    (ln_lo := 531643 / 1000) (ln_hi := 531644 / 1000) (ll_lo := 62759 / 10000)
    (ll_hi := 62760 / 10000) (a_lo := 81010 / 10000) (a_hi := 81011 / 10000)
    (b_lo := 34023 / 10000) (b_hi := 34025 / 10000) (r_lo := 4230 / 100000)
    (r_hi := 4611 / 100000) (k := 23) ⟨by rw [hln]; linarith, by rw [hln]; linarith⟩
    ⟨by rw [hll]; linarith, by rw [hll]; linarith⟩
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

/-- GNFS effort enclosure at `2^767`: `L[2^767] ∈ (1.0432e23, 1.0472e23)`. -/
theorem gnfsEffort_two_pow_767_bounds :
    (10432 : ℝ) / 10000 * (10 : ℝ) ^ (23 : ℕ) < gnfsEffort ((2 : ℝ) ^ (767 : ℕ)) ∧
      gnfsEffort ((2 : ℝ) ^ (767 : ℕ)) < (10472 : ℝ) / 10000 * (10 : ℝ) ^ (23 : ℕ) :=
  lNotation_gnfs_two_pow_767_bounds gnfsConstant_bounds.1 gnfsConstant_bounds.2.le

private theorem lNotation_gnfs_two_pow_1024_bounds {c : ℝ}
    (hc_lo : (1922999 : ℝ) / 1000000 < c) (hc_hi : c ≤ 1923 / 1000) :
    (13140 : ℝ) / 10000 * (10 : ℝ) ^ (26 : ℕ) <
        lNotation ((2 : ℝ) ^ (1024 : ℕ)) gnfsExponent c ∧
      lNotation ((2 : ℝ) ^ (1024 : ℕ)) gnfsExponent c <
        (13173 : ℝ) / 10000 * (10 : ℝ) ^ (26 : ℕ) := by
  have h2lo := Real.log_two_gt_d9; have h2hi := Real.log_two_lt_d9
  have ⟨hll2_lo, hll2_hi⟩ := log_log_two_bounds
  have hln : Real.log ((2 : ℝ) ^ (1024 : ℕ)) = 1024 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have hll : Real.log (Real.log ((2 : ℝ) ^ (1024 : ℕ))) =
      10 * Real.log 2 + Real.log (Real.log 2) := by
    rw [hln, Real.log_mul (by norm_num) (Real.log_pos (by norm_num)).ne',
      show (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) by norm_num, Real.log_pow]; norm_num
  exact lNotation_gnfs_bounds_compact hc_lo hc_hi
    (ln_lo := 709782 / 1000) (ln_hi := 709783 / 1000) (ll_lo := 65649 / 10000)
    (ll_hi := 65650 / 10000) (a_lo := 89202 / 10000) (a_hi := 89203 / 10000)
    (b_lo := 35060 / 10000) (b_hi := 35061 / 10000) (r_lo := 27308 / 100000)
    (r_hi := 27551 / 100000) (k := 26) ⟨by rw [hln]; linarith, by rw [hln]; linarith⟩
    ⟨by rw [hll]; linarith, by rw [hll]; linarith⟩
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

/-- GNFS effort enclosure at `2^1024`: `L[2^1024] ∈ (1.3140e26, 1.3173e26)`. -/
theorem gnfsEffort_two_pow_1024_bounds :
    (13140 : ℝ) / 10000 * (10 : ℝ) ^ (26 : ℕ) < gnfsEffort ((2 : ℝ) ^ (1024 : ℕ)) ∧
      gnfsEffort ((2 : ℝ) ^ (1024 : ℕ)) < (13173 : ℝ) / 10000 * (10 : ℝ) ^ (26 : ℕ) :=
  lNotation_gnfs_two_pow_1024_bounds gnfsConstant_bounds.1 gnfsConstant_bounds.2.le

private theorem lNotation_gnfs_two_pow_1023_bounds {c : ℝ}
    (hc_lo : (1922999 : ℝ) / 1000000 < c) (hc_hi : c ≤ 1923 / 1000) :
    (12797 : ℝ) / 10000 * (10 : ℝ) ^ (26 : ℕ) <
        lNotation ((2 : ℝ) ^ (1023 : ℕ)) gnfsExponent c ∧
      lNotation ((2 : ℝ) ^ (1023 : ℕ)) gnfsExponent c <
        (12851 : ℝ) / 10000 * (10 : ℝ) ^ (26 : ℕ) := by
  have h2lo := Real.log_two_gt_d9; have h2hi := Real.log_two_lt_d9
  have ⟨hll2_lo, hll2_hi⟩ := log_log_two_bounds
  have ⟨hs_lo, hs_hi⟩ := log_one_sub_small_bounds (x := (1 : ℝ) / 1024) (by norm_num) (by norm_num)
  have hln : Real.log ((2 : ℝ) ^ (1023 : ℕ)) = 1023 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have hll : Real.log (Real.log ((2 : ℝ) ^ (1023 : ℕ))) =
      10 * Real.log 2 + Real.log (1 - (1 : ℝ) / 1024) + Real.log (Real.log 2) := by
    rw [hln, Real.log_mul (by norm_num) (Real.log_pos (by norm_num)).ne',
      show (1023 : ℝ) = (2 : ℝ) ^ (10 : ℕ) * (1 - (1 : ℝ) / 1024) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  exact lNotation_gnfs_bounds_compact hc_lo hc_hi
    (ln_lo := 709089 / 1000) (ln_hi := 709090 / 1000) (ll_lo := 65639 / 10000)
    (ll_hi := 65640 / 10000) (a_lo := 89173 / 10000) (a_hi := 89174 / 10000)
    (b_lo := 35056 / 10000) (b_hi := 35058 / 10000) (r_lo := 24667 / 100000)
    (r_hi := 25081 / 100000) (k := 26) ⟨by rw [hln]; linarith, by rw [hln]; linarith⟩
    ⟨by rw [hll]; linarith, by rw [hll]; linarith⟩
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

/-- GNFS effort enclosure at `2^1023`: `L[2^1023] ∈ (1.2797e26, 1.2851e26)`. -/
theorem gnfsEffort_two_pow_1023_bounds :
    (12797 : ℝ) / 10000 * (10 : ℝ) ^ (26 : ℕ) < gnfsEffort ((2 : ℝ) ^ (1023 : ℕ)) ∧
      gnfsEffort ((2 : ℝ) ^ (1023 : ℕ)) < (12851 : ℝ) / 10000 * (10 : ℝ) ^ (26 : ℕ) :=
  lNotation_gnfs_two_pow_1023_bounds gnfsConstant_bounds.1 gnfsConstant_bounds.2.le

private theorem lNotation_gnfs_two_pow_2048_bounds {c : ℝ}
    (hc_lo : (1922999 : ℝ) / 1000000 < c) (hc_hi : c ≤ 1923 / 1000) :
    (15318 : ℝ) / 10000 * (10 : ℝ) ^ (35 : ℕ) <
        lNotation ((2 : ℝ) ^ (2048 : ℕ)) gnfsExponent c ∧
      lNotation ((2 : ℝ) ^ (2048 : ℕ)) gnfsExponent c <
        (15364 : ℝ) / 10000 * (10 : ℝ) ^ (35 : ℕ) := by
  have h2lo := Real.log_two_gt_d9; have h2hi := Real.log_two_lt_d9
  have ⟨hll2_lo, hll2_hi⟩ := log_log_two_bounds
  have hln : Real.log ((2 : ℝ) ^ (2048 : ℕ)) = 2048 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have hll : Real.log (Real.log ((2 : ℝ) ^ (2048 : ℕ))) =
      11 * Real.log 2 + Real.log (Real.log 2) := by
    rw [hln, Real.log_mul (by norm_num) (Real.log_pos (by norm_num)).ne',
      show (2048 : ℝ) = (2 : ℝ) ^ (11 : ℕ) by norm_num, Real.log_pow]; norm_num
  exact lNotation_gnfs_bounds_compact hc_lo hc_hi
    (ln_lo := 1419565 / 1000) (ln_hi := 1419566 / 1000) (ll_lo := 72581 / 10000)
    (ll_hi := 72582 / 10000) (a_lo := 112387 / 10000) (a_hi := 112388 / 10000)
    (b_lo := 37487 / 10000) (b_hi := 37488 / 10000) (r_lo := 42645 / 100000)
    (r_hi := 42939 / 100000) (k := 35) ⟨by rw [hln]; linarith, by rw [hln]; linarith⟩
    ⟨by rw [hll]; linarith, by rw [hll]; linarith⟩
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

/-- GNFS effort enclosure at `2^2048`: `L[2^2048] ∈ (1.5318e35, 1.5364e35)`. -/
theorem gnfsEffort_two_pow_2048_bounds :
    (15318 : ℝ) / 10000 * (10 : ℝ) ^ (35 : ℕ) < gnfsEffort ((2 : ℝ) ^ (2048 : ℕ)) ∧
      gnfsEffort ((2 : ℝ) ^ (2048 : ℕ)) < (15364 : ℝ) / 10000 * (10 : ℝ) ^ (35 : ℕ) :=
  lNotation_gnfs_two_pow_2048_bounds gnfsConstant_bounds.1 gnfsConstant_bounds.2.le

private theorem lNotation_gnfs_two_pow_2047_bounds {c : ℝ}
    (hc_lo : (1922999 : ℝ) / 1000000 < c) (hc_hi : c ≤ 1923 / 1000) :
    (15055 : ℝ) / 10000 * (10 : ℝ) ^ (35 : ℕ) <
        lNotation ((2 : ℝ) ^ (2047 : ℕ)) gnfsExponent c ∧
      lNotation ((2 : ℝ) ^ (2047 : ℕ)) gnfsExponent c <
        (15100 : ℝ) / 10000 * (10 : ℝ) ^ (35 : ℕ) := by
  have h2lo := Real.log_two_gt_d9; have h2hi := Real.log_two_lt_d9
  have ⟨hll2_lo, hll2_hi⟩ := log_log_two_bounds
  have ⟨hs_lo, hs_hi⟩ := log_one_sub_small_bounds (x := (1 : ℝ) / 2048) (by norm_num) (by norm_num)
  have hln : Real.log ((2 : ℝ) ^ (2047 : ℕ)) = 2047 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have hll : Real.log (Real.log ((2 : ℝ) ^ (2047 : ℕ))) =
      11 * Real.log 2 + Real.log (1 - (1 : ℝ) / 2048) + Real.log (Real.log 2) := by
    rw [hln, Real.log_mul (by norm_num) (Real.log_pos (by norm_num)).ne',
      show (2047 : ℝ) = (2 : ℝ) ^ (11 : ℕ) * (1 - (1 : ℝ) / 2048) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  exact lNotation_gnfs_bounds_compact hc_lo hc_hi
    (ln_lo := 1418872 / 1000) (ln_hi := 1418873 / 1000) (ll_lo := 72576 / 10000)
    (ll_hi := 72577 / 10000) (a_lo := 112369 / 10000) (a_hi := 112370 / 10000)
    (b_lo := 37485 / 10000) (b_hi := 37486 / 10000) (r_lo := 40916 / 100000)
    (r_hi := 41209 / 100000) (k := 35) ⟨by rw [hln]; linarith, by rw [hln]; linarith⟩
    ⟨by rw [hll]; linarith, by rw [hll]; linarith⟩
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

/-- GNFS effort enclosure at `2^2047`: `L[2^2047] ∈ (1.5055e35, 1.5100e35)`. -/
theorem gnfsEffort_two_pow_2047_bounds :
    (15055 : ℝ) / 10000 * (10 : ℝ) ^ (35 : ℕ) < gnfsEffort ((2 : ℝ) ^ (2047 : ℕ)) ∧
      gnfsEffort ((2 : ℝ) ^ (2047 : ℕ)) < (15100 : ℝ) / 10000 * (10 : ℝ) ^ (35 : ℕ) :=
  lNotation_gnfs_two_pow_2047_bounds gnfsConstant_bounds.1 gnfsConstant_bounds.2.le

private theorem exp_one_lt_two_pow {b : ℕ} (hb : 2 ≤ b) : Real.exp 1 < (2 : ℝ) ^ b := by
  calc Real.exp 1 < 3 := Real.exp_one_lt_three
    _ < (2 : ℝ) ^ (2 : ℕ) := by norm_num
    _ ≤ (2 : ℝ) ^ b := pow_le_pow_right₀ (by norm_num) hb

private theorem lNotation_gnfs_mono {c n₁ n₂ : ℝ} (hc_pos : 0 < c)
    (hn₁ : Real.exp 1 < n₁) (h12 : n₁ ≤ n₂) :
    lNotation n₁ gnfsExponent c ≤ lNotation n₂ gnfsExponent c := by
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · exact le_rfl
  · have hge : gnfsExponent = (1 : ℝ) / 3 := rfl
    exact (lNotation_strictMono_n (by rw [hge]; norm_num)
      (by rw [hge]; norm_num) hc_pos hn₁ hlt).le

private theorem lNotation_gnfs_bitLength_of_endpoints {c n a b lb ub : ℝ}
    (hc_pos : 0 < c) (ha_exp : Real.exp 1 < a)
    (ha_lb : lb < lNotation a gnfsExponent c) (hb_ub : lNotation b gnfsExponent c < ub)
    (hlo : a ≤ n) (hhi : n ≤ b) :
    lb < lNotation n gnfsExponent c ∧ lNotation n gnfsExponent c < ub :=
  ⟨lt_of_lt_of_le ha_lb (lNotation_gnfs_mono hc_pos ha_exp hlo),
    lt_of_le_of_lt (lNotation_gnfs_mono hc_pos (lt_of_lt_of_le ha_exp hlo) hhi) hb_ub⟩

private theorem lNotation_gnfs_bitLength_512_bounds {c n : ℝ}
    (hc_lo : (1922999 : ℝ) / 1000000 < c) (hc_hi : c ≤ 1923 / 1000)
    (hlo : (2 : ℝ) ^ (511 : ℕ) ≤ n) (hhi : n ≤ (2 : ℝ) ^ (512 : ℕ)) :
    (16866 : ℝ) / 10000 * (10 : ℝ) ^ (19 : ℕ) < lNotation n gnfsExponent c ∧
      lNotation n gnfsExponent c < (17586 : ℝ) / 10000 * (10 : ℝ) ^ (19 : ℕ) :=
  lNotation_gnfs_bitLength_of_endpoints (by linarith) (exp_one_lt_two_pow (by omega))
    (lNotation_gnfs_two_pow_511_bounds hc_lo hc_hi).1
    (lNotation_gnfs_two_pow_512_bounds hc_lo hc_hi).2 hlo hhi

private theorem lNotation_gnfs_bitLength_768_bounds {c n : ℝ}
    (hc_lo : (1922999 : ℝ) / 1000000 < c) (hc_hi : c ≤ 1923 / 1000)
    (hlo : (2 : ℝ) ^ (767 : ℕ) ≤ n) (hhi : n ≤ (2 : ℝ) ^ (768 : ℕ)) :
    (10432 : ℝ) / 10000 * (10 : ℝ) ^ (23 : ℕ) < lNotation n gnfsExponent c ∧
      lNotation n gnfsExponent c < (10782 : ℝ) / 10000 * (10 : ℝ) ^ (23 : ℕ) :=
  lNotation_gnfs_bitLength_of_endpoints (by linarith) (exp_one_lt_two_pow (by omega))
    (lNotation_gnfs_two_pow_767_bounds hc_lo hc_hi).1
    (lNotation_gnfs_two_pow_768_bounds hc_lo hc_hi).2 hlo hhi

private theorem lNotation_gnfs_bitLength_1024_bounds {c n : ℝ}
    (hc_lo : (1922999 : ℝ) / 1000000 < c) (hc_hi : c ≤ 1923 / 1000)
    (hlo : (2 : ℝ) ^ (1023 : ℕ) ≤ n) (hhi : n ≤ (2 : ℝ) ^ (1024 : ℕ)) :
    (12797 : ℝ) / 10000 * (10 : ℝ) ^ (26 : ℕ) < lNotation n gnfsExponent c ∧
      lNotation n gnfsExponent c < (13173 : ℝ) / 10000 * (10 : ℝ) ^ (26 : ℕ) :=
  lNotation_gnfs_bitLength_of_endpoints (by linarith) (exp_one_lt_two_pow (by omega))
    (lNotation_gnfs_two_pow_1023_bounds hc_lo hc_hi).1
    (lNotation_gnfs_two_pow_1024_bounds hc_lo hc_hi).2 hlo hhi

private theorem lNotation_gnfs_bitLength_2048_bounds {c n : ℝ}
    (hc_lo : (1922999 : ℝ) / 1000000 < c) (hc_hi : c ≤ 1923 / 1000)
    (hlo : (2 : ℝ) ^ (2047 : ℕ) ≤ n) (hhi : n ≤ (2 : ℝ) ^ (2048 : ℕ)) :
    (15055 : ℝ) / 10000 * (10 : ℝ) ^ (35 : ℕ) < lNotation n gnfsExponent c ∧
      lNotation n gnfsExponent c < (15364 : ℝ) / 10000 * (10 : ℝ) ^ (35 : ℕ) :=
  lNotation_gnfs_bitLength_of_endpoints (by linarith) (exp_one_lt_two_pow (by omega))
    (lNotation_gnfs_two_pow_2047_bounds hc_lo hc_hi).1
    (lNotation_gnfs_two_pow_2048_bounds hc_lo hc_hi).2 hlo hhi

/-- Uniform GNFS effort enclosure for every 512-bit modulus `n ∈ [2^511, 2^512]`
(Table 5: `1.73671977e19`). -/
theorem gnfsEffort_bitLength_512_bounds {n : ℝ}
    (hlo : (2 : ℝ) ^ (511 : ℕ) ≤ n) (hhi : n ≤ (2 : ℝ) ^ (512 : ℕ)) :
    (16866 : ℝ) / 10000 * (10 : ℝ) ^ (19 : ℕ) < gnfsEffort n ∧
      gnfsEffort n < (17586 : ℝ) / 10000 * (10 : ℝ) ^ (19 : ℕ) :=
  lNotation_gnfs_bitLength_512_bounds gnfsConstant_bounds.1 gnfsConstant_bounds.2.le hlo hhi

/-- Uniform rounded-constant (`c = 1.923`) GNFS effort enclosure on `[2^511, 2^512]`. -/
theorem gnfsEffortApprox_bitLength_512_bounds {n : ℝ}
    (hlo : (2 : ℝ) ^ (511 : ℕ) ≤ n) (hhi : n ≤ (2 : ℝ) ^ (512 : ℕ)) :
    (16866 : ℝ) / 10000 * (10 : ℝ) ^ (19 : ℕ) < gnfsEffortApprox n ∧
      gnfsEffortApprox n < (17586 : ℝ) / 10000 * (10 : ℝ) ^ (19 : ℕ) :=
  lNotation_gnfs_bitLength_512_bounds (by norm_num) le_rfl hlo hhi

/-- Uniform GNFS effort enclosure for every 768-bit modulus `n ∈ [2^767, 2^768]`
(Table 5: `1.06663813e23`). -/
theorem gnfsEffort_bitLength_768_bounds {n : ℝ}
    (hlo : (2 : ℝ) ^ (767 : ℕ) ≤ n) (hhi : n ≤ (2 : ℝ) ^ (768 : ℕ)) :
    (10432 : ℝ) / 10000 * (10 : ℝ) ^ (23 : ℕ) < gnfsEffort n ∧
      gnfsEffort n < (10782 : ℝ) / 10000 * (10 : ℝ) ^ (23 : ℕ) :=
  lNotation_gnfs_bitLength_768_bounds gnfsConstant_bounds.1 gnfsConstant_bounds.2.le hlo hhi

/-- Uniform rounded-constant (`c = 1.923`) GNFS effort enclosure on `[2^767, 2^768]`. -/
theorem gnfsEffortApprox_bitLength_768_bounds {n : ℝ}
    (hlo : (2 : ℝ) ^ (767 : ℕ) ≤ n) (hhi : n ≤ (2 : ℝ) ^ (768 : ℕ)) :
    (10432 : ℝ) / 10000 * (10 : ℝ) ^ (23 : ℕ) < gnfsEffortApprox n ∧
      gnfsEffortApprox n < (10782 : ℝ) / 10000 * (10 : ℝ) ^ (23 : ℕ) :=
  lNotation_gnfs_bitLength_768_bounds (by norm_num) le_rfl hlo hhi

/-- Uniform GNFS effort enclosure for every 1024-bit modulus `n ∈ [2^1023, 2^1024]`
(Table 5: `1.30207587e26`). -/
theorem gnfsEffort_bitLength_1024_bounds {n : ℝ}
    (hlo : (2 : ℝ) ^ (1023 : ℕ) ≤ n) (hhi : n ≤ (2 : ℝ) ^ (1024 : ℕ)) :
    (12797 : ℝ) / 10000 * (10 : ℝ) ^ (26 : ℕ) < gnfsEffort n ∧
      gnfsEffort n < (13173 : ℝ) / 10000 * (10 : ℝ) ^ (26 : ℕ) :=
  lNotation_gnfs_bitLength_1024_bounds gnfsConstant_bounds.1 gnfsConstant_bounds.2.le hlo hhi

/-- Uniform rounded-constant (`c = 1.923`) GNFS effort enclosure on `[2^1023, 2^1024]`. -/
theorem gnfsEffortApprox_bitLength_1024_bounds {n : ℝ}
    (hlo : (2 : ℝ) ^ (1023 : ℕ) ≤ n) (hhi : n ≤ (2 : ℝ) ^ (1024 : ℕ)) :
    (12797 : ℝ) / 10000 * (10 : ℝ) ^ (26 : ℕ) < gnfsEffortApprox n ∧
      gnfsEffortApprox n < (13173 : ℝ) / 10000 * (10 : ℝ) ^ (26 : ℕ) :=
  lNotation_gnfs_bitLength_1024_bounds (by norm_num) le_rfl hlo hhi

/-- Uniform GNFS effort enclosure for every 2048-bit modulus `n ∈ [2^2047, 2^2048]`
(Table 5: `1.52377537e35`). -/
theorem gnfsEffort_bitLength_2048_bounds {n : ℝ}
    (hlo : (2 : ℝ) ^ (2047 : ℕ) ≤ n) (hhi : n ≤ (2 : ℝ) ^ (2048 : ℕ)) :
    (15055 : ℝ) / 10000 * (10 : ℝ) ^ (35 : ℕ) < gnfsEffort n ∧
      gnfsEffort n < (15364 : ℝ) / 10000 * (10 : ℝ) ^ (35 : ℕ) :=
  lNotation_gnfs_bitLength_2048_bounds gnfsConstant_bounds.1 gnfsConstant_bounds.2.le hlo hhi

/-- Uniform rounded-constant (`c = 1.923`) GNFS effort enclosure on `[2^2047, 2^2048]`. -/
theorem gnfsEffortApprox_bitLength_2048_bounds {n : ℝ}
    (hlo : (2 : ℝ) ^ (2047 : ℕ) ≤ n) (hhi : n ≤ (2 : ℝ) ^ (2048 : ℕ)) :
    (15055 : ℝ) / 10000 * (10 : ℝ) ^ (35 : ℕ) < gnfsEffortApprox n ∧
      gnfsEffortApprox n < (15364 : ℝ) / 10000 * (10 : ℝ) ^ (35 : ℕ) :=
  lNotation_gnfs_bitLength_2048_bounds (by norm_num) le_rfl hlo hhi

private theorem ratio_bounds_of_bounds {a b a_lo a_hi b_lo b_hi lo hi : ℝ}
    (ha : a_lo < a ∧ a < a_hi) (hb : b_lo < b ∧ b < b_hi) (hb0 : 0 < b)
    (hlo_pos : 0 < lo) (hhi_pos : 0 < hi) (hlo : lo * b_hi ≤ a_lo) (hhi : a_hi ≤ hi * b_lo) :
    lo < a / b ∧ a / b < hi :=
  ⟨(lt_div_iff₀ hb0).mpr
      ((lt_of_lt_of_le (mul_lt_mul_of_pos_left hb.2 hlo_pos) hlo).trans ha.1),
    (div_lt_iff₀ hb0).mpr
      (ha.2.trans (lt_of_le_of_lt hhi (mul_lt_mul_of_pos_left hb.1 hhi_pos)))⟩

private theorem ratio_bounds_of_le {a b a_lo a_hi b_lo b_hi lo hi : ℝ}
    (ha : a_lo ≤ a ∧ a ≤ a_hi) (hb : b_lo ≤ b ∧ b ≤ b_hi) (hb0 : 0 < b)
    (hlo_pos : 0 < lo) (hhi_pos : 0 < hi) (hlo : lo * b_hi < a_lo) (hhi : a_hi < hi * b_lo) :
    lo < a / b ∧ a / b < hi :=
  ⟨(lt_div_iff₀ hb0).mpr
      ((lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb.2 hlo_pos.le) hlo).trans_le ha.1),
    (div_lt_iff₀ hb0).mpr
      (ha.2.trans_lt (lt_of_lt_of_le hhi (mul_le_mul_of_nonneg_left hb.1 hhi_pos.le)))⟩

/-- **Table 5 relative hardness ratios** for the `2^b` bit-length benchmarks:
- `L[2^768] / L[2^512] ∈ (6116, 6144)` (Table 5: `6.1417e3`),
- `L[2^1024] / L[2^512] ∈ (7.47e6, 7.51e6)` (Table 5: `7.4973e6`),
- `L[2^2048] / L[2^512] ∈ (8.71e15, 8.76e15)` (Table 5: `8.7739e15`). -/
theorem table5_effortRatios_two_pow :
    ((6116 : ℝ) < effortRatio ((2 : ℝ) ^ (512 : ℕ)) ((2 : ℝ) ^ (768 : ℕ)) ∧
      effortRatio ((2 : ℝ) ^ (512 : ℕ)) ((2 : ℝ) ^ (768 : ℕ)) < 6144) ∧
    ((747 : ℝ) / 100 * (10 : ℝ) ^ (6 : ℕ) <
        effortRatio ((2 : ℝ) ^ (512 : ℕ)) ((2 : ℝ) ^ (1024 : ℕ)) ∧
      effortRatio ((2 : ℝ) ^ (512 : ℕ)) ((2 : ℝ) ^ (1024 : ℕ)) <
        (751 : ℝ) / 100 * (10 : ℝ) ^ (6 : ℕ)) ∧
    ((871 : ℝ) / 100 * (10 : ℝ) ^ (15 : ℕ) <
        effortRatio ((2 : ℝ) ^ (512 : ℕ)) ((2 : ℝ) ^ (2048 : ℕ)) ∧
      effortRatio ((2 : ℝ) ^ (512 : ℕ)) ((2 : ℝ) ^ (2048 : ℕ)) <
        (876 : ℝ) / 100 * (10 : ℝ) ^ (15 : ℕ)) := by
  have h512 := gnfsEffort_two_pow_512_bounds
  have hp := gnfsEffort_pos ((2 : ℝ) ^ (512 : ℕ))
  refine ⟨ratio_bounds_of_bounds gnfsEffort_two_pow_768_bounds h512 hp (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    ratio_bounds_of_bounds gnfsEffort_two_pow_1024_bounds h512 hp (by positivity) (by positivity)
      (by norm_num) (by norm_num),
    ratio_bounds_of_bounds gnfsEffort_two_pow_2048_bounds h512 hp (by positivity) (by positivity)
      (by norm_num) (by norm_num)⟩

/-- **Table 6 time estimations** calibrated from RSA-512 = 4 h:
- RSA-768: `24,464 < T < 24,576` hours (`~2.80` years), exceeding the actual 21,600 hours by
  between `13%` and `14%` ("only approximately 14% more", Section 4.3),
- RSA-1024: `29,880,000 < T < 30,040,000` hours (`3,410 < T/8760 < 3,430` years),
- RSA-2048: `3.484e16 < T < 3.504e16` hours (`3.97e12 < T/8760 < 4.00e12` years). -/
theorem table6_estimatedTimes_4h :
    ((24464 : ℝ) < estimatedFactorTime 4 ((2 : ℝ) ^ (512 : ℕ)) ((2 : ℝ) ^ (768 : ℕ)) ∧
      estimatedFactorTime 4 ((2 : ℝ) ^ (512 : ℕ)) ((2 : ℝ) ^ (768 : ℕ)) < 24576 ∧
      (113 : ℝ) / 100 <
        estimatedFactorTime 4 ((2 : ℝ) ^ (512 : ℕ)) ((2 : ℝ) ^ (768 : ℕ)) / 21600 ∧
      estimatedFactorTime 4 ((2 : ℝ) ^ (512 : ℕ)) ((2 : ℝ) ^ (768 : ℕ)) / 21600 <
        114 / 100) ∧
    ((3410 : ℝ) <
        estimatedFactorTime 4 ((2 : ℝ) ^ (512 : ℕ)) ((2 : ℝ) ^ (1024 : ℕ)) / 8760 ∧
      estimatedFactorTime 4 ((2 : ℝ) ^ (512 : ℕ)) ((2 : ℝ) ^ (1024 : ℕ)) / 8760 < 3430) ∧
    ((397 : ℝ) / 100 * (10 : ℝ) ^ (12 : ℕ) <
        estimatedFactorTime 4 ((2 : ℝ) ^ (512 : ℕ)) ((2 : ℝ) ^ (2048 : ℕ)) / 8760 ∧
      estimatedFactorTime 4 ((2 : ℝ) ^ (512 : ℕ)) ((2 : ℝ) ^ (2048 : ℕ)) / 8760 <
        4 * (10 : ℝ) ^ (12 : ℕ)) := by
  have ⟨⟨h768_lo, h768_hi⟩, ⟨h1024_lo, h1024_hi⟩, ⟨h2048_lo, h2048_hi⟩⟩ :=
    table5_effortRatios_two_pow
  have h4 (n₀ n₁ : ℝ) : estimatedFactorTime 4 n₀ n₁ = 4 * effortRatio n₀ n₁ := by
    simpa only [mul_one, estimatedFactorTime_one] using estimatedFactorTime_scale 4 1 n₀ n₁
  rw [h4, h4, h4]
  refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- **Table 8 & Section 5**:
if RSA-512 takes `1` minute, then RSA-1024 (`2^1024` vs. `2^512`) takes strictly more than `14`
years (`1` year = `60 * 8760` minutes). -/
theorem table8_oneMinute_rsa1024_gt_14_years :
    (14 : ℝ) <
      estimatedFactorTime 1 ((2 : ℝ) ^ (512 : ℕ)) ((2 : ℝ) ^ (1024 : ℕ)) / (60 * 8760) := by
  have h1024_lo := table5_effortRatios_two_pow.2.1.1
  rw [estimatedFactorTime_one]
  linarith

/-- **Table 8, Section 5 & Section 6**:
if **any** 512-bit modulus `n₅₁₂ ∈ [2^511, 2^512]` takes `1` minute, then **every** 2048-bit
modulus `n₂₀₄₈ ∈ [2^2047, 2^2048]` takes strictly more than `16` billion years. -/
theorem table8_oneMinute_rsa2048_gt_16_billion_years {n₅₁₂ n₂₀₄₈ : ℝ}
    (h512_lo : (2 : ℝ) ^ (511 : ℕ) ≤ n₅₁₂) (h512_hi : n₅₁₂ ≤ (2 : ℝ) ^ (512 : ℕ))
    (h2048_lo : (2 : ℝ) ^ (2047 : ℕ) ≤ n₂₀₄₈) (h2048_hi : n₂₀₄₈ ≤ (2 : ℝ) ^ (2048 : ℕ)) :
    (16 : ℝ) * (10 : ℝ) ^ (9 : ℕ) <
      estimatedFactorTime 1 n₅₁₂ n₂₀₄₈ / (60 * 8760) := by
  have h512_ub := (gnfsEffort_bitLength_512_bounds h512_lo h512_hi).2
  have h2048_lb := (gnfsEffort_bitLength_2048_bounds h2048_lo h2048_hi).1
  rw [estimatedFactorTime_one, lt_div_iff₀ (by norm_num), lt_effortRatio_iff]
  calc (16 : ℝ) * (10 : ℝ) ^ (9 : ℕ) * (60 * 8760) * gnfsEffort n₅₁₂
      < (16 : ℝ) * (10 : ℝ) ^ (9 : ℕ) * (60 * 8760) *
          ((17586 : ℝ) / 10000 * (10 : ℝ) ^ (19 : ℕ)) :=
        mul_lt_mul_of_pos_left h512_ub (by positivity)
    _ ≤ (15055 : ℝ) / 10000 * (10 : ℝ) ^ (35 : ℕ) := by norm_num
    _ < gnfsEffort n₂₀₄₈ := h2048_lb

private theorem lNotation_table5_effortRatios_bitLength {c n₅₁₂ n₇₆₈ n₁₀₂₄ n₂₀₄₈ : ℝ}
    (hc_lo : (1922999 : ℝ) / 1000000 < c) (hc_hi : c ≤ 1923 / 1000)
    (h512_lo : (2 : ℝ) ^ (511 : ℕ) ≤ n₅₁₂) (h512_hi : n₅₁₂ ≤ (2 : ℝ) ^ (512 : ℕ))
    (h768_lo : (2 : ℝ) ^ (767 : ℕ) ≤ n₇₆₈) (h768_hi : n₇₆₈ ≤ (2 : ℝ) ^ (768 : ℕ))
    (h1024_lo : (2 : ℝ) ^ (1023 : ℕ) ≤ n₁₀₂₄) (h1024_hi : n₁₀₂₄ ≤ (2 : ℝ) ^ (1024 : ℕ))
    (h2048_lo : (2 : ℝ) ^ (2047 : ℕ) ≤ n₂₀₄₈) (h2048_hi : n₂₀₄₈ ≤ (2 : ℝ) ^ (2048 : ℕ)) :
    ((5931 : ℝ) < lNotation n₇₆₈ gnfsExponent c / lNotation n₅₁₂ gnfsExponent c ∧
      lNotation n₇₆₈ gnfsExponent c / lNotation n₅₁₂ gnfsExponent c < 6393) ∧
    ((727 : ℝ) / 100 * (10 : ℝ) ^ (6 : ℕ) <
        lNotation n₁₀₂₄ gnfsExponent c / lNotation n₅₁₂ gnfsExponent c ∧
      lNotation n₁₀₂₄ gnfsExponent c / lNotation n₅₁₂ gnfsExponent c <
        (782 : ℝ) / 100 * (10 : ℝ) ^ (6 : ℕ)) ∧
    ((856 : ℝ) / 100 * (10 : ℝ) ^ (15 : ℕ) <
        lNotation n₂₀₄₈ gnfsExponent c / lNotation n₅₁₂ gnfsExponent c ∧
      lNotation n₂₀₄₈ gnfsExponent c / lNotation n₅₁₂ gnfsExponent c <
        (911 : ℝ) / 100 * (10 : ℝ) ^ (15 : ℕ)) := by
  have h512 := lNotation_gnfs_bitLength_512_bounds hc_lo hc_hi h512_lo h512_hi
  have hp := lNotation_pos n₅₁₂ gnfsExponent c
  refine ⟨ratio_bounds_of_bounds (lNotation_gnfs_bitLength_768_bounds hc_lo hc_hi h768_lo h768_hi)
      h512 hp (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    ratio_bounds_of_bounds (lNotation_gnfs_bitLength_1024_bounds hc_lo hc_hi h1024_lo h1024_hi)
      h512 hp (by positivity) (by positivity) (by norm_num) (by norm_num),
    ratio_bounds_of_bounds (lNotation_gnfs_bitLength_2048_bounds hc_lo hc_hi h2048_lo h2048_hi)
      h512 hp (by positivity) (by positivity) (by norm_num) (by norm_num)⟩

/-- **Uniform Table 5 relative hardness ratios** across all `b`-bit moduli
`n₅₁₂ ∈ [2^511, 2^512]`, `n₇₆₈ ∈ [2^767, 2^768]`, `n₁₀₂₄ ∈ [2^1023, 2^1024]`,
and `n₂₀₄₈ ∈ [2^2047, 2^2048]` (containing Table 5's `6.1417e3`, `7.4973e6`, and
`8.7739e15`). -/
theorem table5_effortRatios_bitLength {n₅₁₂ n₇₆₈ n₁₀₂₄ n₂₀₄₈ : ℝ}
    (h512_lo : (2 : ℝ) ^ (511 : ℕ) ≤ n₅₁₂) (h512_hi : n₅₁₂ ≤ (2 : ℝ) ^ (512 : ℕ))
    (h768_lo : (2 : ℝ) ^ (767 : ℕ) ≤ n₇₆₈) (h768_hi : n₇₆₈ ≤ (2 : ℝ) ^ (768 : ℕ))
    (h1024_lo : (2 : ℝ) ^ (1023 : ℕ) ≤ n₁₀₂₄) (h1024_hi : n₁₀₂₄ ≤ (2 : ℝ) ^ (1024 : ℕ))
    (h2048_lo : (2 : ℝ) ^ (2047 : ℕ) ≤ n₂₀₄₈) (h2048_hi : n₂₀₄₈ ≤ (2 : ℝ) ^ (2048 : ℕ)) :
    ((5931 : ℝ) < effortRatio n₅₁₂ n₇₆₈ ∧ effortRatio n₅₁₂ n₇₆₈ < 6393) ∧
    ((727 : ℝ) / 100 * (10 : ℝ) ^ (6 : ℕ) < effortRatio n₅₁₂ n₁₀₂₄ ∧
      effortRatio n₅₁₂ n₁₀₂₄ < (782 : ℝ) / 100 * (10 : ℝ) ^ (6 : ℕ)) ∧
    ((856 : ℝ) / 100 * (10 : ℝ) ^ (15 : ℕ) < effortRatio n₅₁₂ n₂₀₄₈ ∧
      effortRatio n₅₁₂ n₂₀₄₈ < (911 : ℝ) / 100 * (10 : ℝ) ^ (15 : ℕ)) :=
  lNotation_table5_effortRatios_bitLength gnfsConstant_bounds.1 gnfsConstant_bounds.2.le
    h512_lo h512_hi h768_lo h768_hi h1024_lo h1024_hi h2048_lo h2048_hi

/-- **Uniform Table 5 relative hardness ratios (`c = 1.923`)** across all `b`-bit moduli
`n₅₁₂ ∈ [2^511, 2^512]`, `n₇₆₈ ∈ [2^767, 2^768]`, `n₁₀₂₄ ∈ [2^1023, 2^1024]`,
and `n₂₀₄₈ ∈ [2^2047, 2^2048]`. -/
theorem table5_effortRatios_approx_bitLength {n₅₁₂ n₇₆₈ n₁₀₂₄ n₂₀₄₈ : ℝ}
    (h512_lo : (2 : ℝ) ^ (511 : ℕ) ≤ n₅₁₂) (h512_hi : n₅₁₂ ≤ (2 : ℝ) ^ (512 : ℕ))
    (h768_lo : (2 : ℝ) ^ (767 : ℕ) ≤ n₇₆₈) (h768_hi : n₇₆₈ ≤ (2 : ℝ) ^ (768 : ℕ))
    (h1024_lo : (2 : ℝ) ^ (1023 : ℕ) ≤ n₁₀₂₄) (h1024_hi : n₁₀₂₄ ≤ (2 : ℝ) ^ (1024 : ℕ))
    (h2048_lo : (2 : ℝ) ^ (2047 : ℕ) ≤ n₂₀₄₈) (h2048_hi : n₂₀₄₈ ≤ (2 : ℝ) ^ (2048 : ℕ)) :
    ((5931 : ℝ) < effortRatioApprox n₅₁₂ n₇₆₈ ∧ effortRatioApprox n₅₁₂ n₇₆₈ < 6393) ∧
    ((727 : ℝ) / 100 * (10 : ℝ) ^ (6 : ℕ) < effortRatioApprox n₅₁₂ n₁₀₂₄ ∧
      effortRatioApprox n₅₁₂ n₁₀₂₄ < (782 : ℝ) / 100 * (10 : ℝ) ^ (6 : ℕ)) ∧
    ((856 : ℝ) / 100 * (10 : ℝ) ^ (15 : ℕ) < effortRatioApprox n₅₁₂ n₂₀₄₈ ∧
      effortRatioApprox n₅₁₂ n₂₀₄₈ < (911 : ℝ) / 100 * (10 : ℝ) ^ (15 : ℕ)) :=
  lNotation_table5_effortRatios_bitLength (by norm_num) le_rfl
    h512_lo h512_hi h768_lo h768_hi h1024_lo h1024_hi h2048_lo h2048_hi

private theorem table6_4h_of_ratios {r₇₆₈ r₁₀₂₄ r₂₀₄₈ : ℝ}
    (h768 : 5931 < r₇₆₈ ∧ r₇₆₈ < 6393)
    (h1024 : (727 : ℝ) / 100 * (10 : ℝ) ^ (6 : ℕ) < r₁₀₂₄ ∧
      r₁₀₂₄ < (782 : ℝ) / 100 * (10 : ℝ) ^ (6 : ℕ))
    (h2048 : (856 : ℝ) / 100 * (10 : ℝ) ^ (15 : ℕ) < r₂₀₄₈ ∧
      r₂₀₄₈ < (911 : ℝ) / 100 * (10 : ℝ) ^ (15 : ℕ)) :
    ((23724 : ℝ) < 4 * r₇₆₈ ∧ 4 * r₇₆₈ < 25572 ∧
      (270 : ℝ) / 100 < 4 * r₇₆₈ / 8760 ∧ 4 * r₇₆₈ / 8760 < 292 / 100 ∧
      (109 : ℝ) / 100 < 4 * r₇₆₈ / 21600 ∧ 4 * r₇₆₈ / 21600 < 119 / 100) ∧
    ((3319 : ℝ) < 4 * r₁₀₂₄ / 8760 ∧ 4 * r₁₀₂₄ / 8760 < 3571) ∧
    ((390 : ℝ) / 100 * (10 : ℝ) ^ (12 : ℕ) < 4 * r₂₀₄₈ / 8760 ∧
      4 * r₂₀₄₈ / 8760 < (416 : ℝ) / 100 * (10 : ℝ) ^ (12 : ℕ)) :=
  ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- **Uniform Table 6 time estimations** calibrated from RSA-512 = 4 h across all
`b`-bit moduli (`n₅₁₂ ∈ [2^511, 2^512]`, etc.). Contains Table 6's `24,567` hours (`2.80` years),
`29,989,314` hours (`3,423` years), and `3.5095e16` hours (`4.006e12` years). -/
theorem table6_estimatedTimes_4h_bitLength {n₅₁₂ n₇₆₈ n₁₀₂₄ n₂₀₄₈ : ℝ}
    (h512_lo : (2 : ℝ) ^ (511 : ℕ) ≤ n₅₁₂) (h512_hi : n₅₁₂ ≤ (2 : ℝ) ^ (512 : ℕ))
    (h768_lo : (2 : ℝ) ^ (767 : ℕ) ≤ n₇₆₈) (h768_hi : n₇₆₈ ≤ (2 : ℝ) ^ (768 : ℕ))
    (h1024_lo : (2 : ℝ) ^ (1023 : ℕ) ≤ n₁₀₂₄) (h1024_hi : n₁₀₂₄ ≤ (2 : ℝ) ^ (1024 : ℕ))
    (h2048_lo : (2 : ℝ) ^ (2047 : ℕ) ≤ n₂₀₄₈) (h2048_hi : n₂₀₄₈ ≤ (2 : ℝ) ^ (2048 : ℕ)) :
    ((23724 : ℝ) < estimatedFactorTime 4 n₅₁₂ n₇₆₈ ∧
      estimatedFactorTime 4 n₅₁₂ n₇₆₈ < 25572 ∧
      (270 : ℝ) / 100 < estimatedFactorTime 4 n₅₁₂ n₇₆₈ / 8760 ∧
      estimatedFactorTime 4 n₅₁₂ n₇₆₈ / 8760 < 292 / 100 ∧
      (109 : ℝ) / 100 < estimatedFactorTime 4 n₅₁₂ n₇₆₈ / 21600 ∧
      estimatedFactorTime 4 n₅₁₂ n₇₆₈ / 21600 < 119 / 100) ∧
    ((3319 : ℝ) < estimatedFactorTime 4 n₅₁₂ n₁₀₂₄ / 8760 ∧
      estimatedFactorTime 4 n₅₁₂ n₁₀₂₄ / 8760 < 3571) ∧
    ((390 : ℝ) / 100 * (10 : ℝ) ^ (12 : ℕ) <
        estimatedFactorTime 4 n₅₁₂ n₂₀₄₈ / 8760 ∧
      estimatedFactorTime 4 n₅₁₂ n₂₀₄₈ / 8760 <
        (416 : ℝ) / 100 * (10 : ℝ) ^ (12 : ℕ)) := by
  have ⟨h768, h1024, h2048⟩ := table5_effortRatios_bitLength
    h512_lo h512_hi h768_lo h768_hi h1024_lo h1024_hi h2048_lo h2048_hi
  have h4 (a b : ℝ) : estimatedFactorTime 4 a b = 4 * effortRatio a b := by
    simpa only [mul_one, estimatedFactorTime_one] using estimatedFactorTime_scale 4 1 a b
  rw [h4, h4, h4]; exact table6_4h_of_ratios h768 h1024 h2048

/-- **Uniform Table 6 time estimations (`c = 1.923`)** calibrated from RSA-512 = 4 h. -/
theorem table6_estimatedTimes_4h_approx_bitLength {n₅₁₂ n₇₆₈ n₁₀₂₄ n₂₀₄₈ : ℝ}
    (h512_lo : (2 : ℝ) ^ (511 : ℕ) ≤ n₅₁₂) (h512_hi : n₅₁₂ ≤ (2 : ℝ) ^ (512 : ℕ))
    (h768_lo : (2 : ℝ) ^ (767 : ℕ) ≤ n₇₆₈) (h768_hi : n₇₆₈ ≤ (2 : ℝ) ^ (768 : ℕ))
    (h1024_lo : (2 : ℝ) ^ (1023 : ℕ) ≤ n₁₀₂₄) (h1024_hi : n₁₀₂₄ ≤ (2 : ℝ) ^ (1024 : ℕ))
    (h2048_lo : (2 : ℝ) ^ (2047 : ℕ) ≤ n₂₀₄₈) (h2048_hi : n₂₀₄₈ ≤ (2 : ℝ) ^ (2048 : ℕ)) :
    ((23724 : ℝ) < estimatedFactorTimeApprox 4 n₅₁₂ n₇₆₈ ∧
      estimatedFactorTimeApprox 4 n₅₁₂ n₇₆₈ < 25572 ∧
      (270 : ℝ) / 100 < estimatedFactorTimeApprox 4 n₅₁₂ n₇₆₈ / 8760 ∧
      estimatedFactorTimeApprox 4 n₅₁₂ n₇₆₈ / 8760 < 292 / 100 ∧
      (109 : ℝ) / 100 < estimatedFactorTimeApprox 4 n₅₁₂ n₇₆₈ / 21600 ∧
      estimatedFactorTimeApprox 4 n₅₁₂ n₇₆₈ / 21600 < 119 / 100) ∧
    ((3319 : ℝ) < estimatedFactorTimeApprox 4 n₅₁₂ n₁₀₂₄ / 8760 ∧
      estimatedFactorTimeApprox 4 n₅₁₂ n₁₀₂₄ / 8760 < 3571) ∧
    ((390 : ℝ) / 100 * (10 : ℝ) ^ (12 : ℕ) <
        estimatedFactorTimeApprox 4 n₅₁₂ n₂₀₄₈ / 8760 ∧
      estimatedFactorTimeApprox 4 n₅₁₂ n₂₀₄₈ / 8760 <
        (416 : ℝ) / 100 * (10 : ℝ) ^ (12 : ℕ)) := by
  have ⟨h768, h1024, h2048⟩ := table5_effortRatios_approx_bitLength
    h512_lo h512_hi h768_lo h768_hi h1024_lo h1024_hi h2048_lo h2048_hi
  have h4 (a b : ℝ) : estimatedFactorTimeApprox 4 a b = 4 * effortRatioApprox a b := by
    simpa only [mul_one, estimatedFactorTimeApprox_one] using
      estimatedFactorTimeApprox_scale 4 1 a b
  rw [h4, h4, h4]; exact table6_4h_of_ratios h768 h1024 h2048

/-- **Table 8 (RSA-768 row)**: if RSA-512 takes `1` minute, then any 768-bit modulus
`n₇₆₈ ∈ [2^767, 2^768]` takes between `98` and `107` hours (`0.011 < T / (60 * 8760) < 0.013`
years; Table 8 reports `6,141.68` min, `102.3613737` h, `0.01` yr). -/
theorem table8_oneMinute_rsa768_bounds {n₅₁₂ n₇₆₈ : ℝ}
    (h512_lo : (2 : ℝ) ^ (511 : ℕ) ≤ n₅₁₂) (h512_hi : n₅₁₂ ≤ (2 : ℝ) ^ (512 : ℕ))
    (h768_lo : (2 : ℝ) ^ (767 : ℕ) ≤ n₇₆₈) (h768_hi : n₇₆₈ ≤ (2 : ℝ) ^ (768 : ℕ)) :
    ((5931 : ℝ) < estimatedFactorTime 1 n₅₁₂ n₇₆₈ ∧
      estimatedFactorTime 1 n₅₁₂ n₇₆₈ < 6393) ∧
    ((98 : ℝ) < estimatedFactorTime 1 n₅₁₂ n₇₆₈ / 60 ∧
      estimatedFactorTime 1 n₅₁₂ n₇₆₈ / 60 < 107) ∧
    ((11 : ℝ) / 1000 < estimatedFactorTime 1 n₅₁₂ n₇₆₈ / (60 * 8760) ∧
      estimatedFactorTime 1 n₅₁₂ n₇₆₈ / (60 * 8760) < 13 / 1000) := by
  have ⟨⟨h768_lo', h768_hi'⟩, _, _⟩ :=
    table5_effortRatios_bitLength h512_lo h512_hi h768_lo h768_hi
      le_rfl (pow_le_pow_right₀ (by norm_num) (by decide))
      le_rfl (pow_le_pow_right₀ (by norm_num) (by decide))
  rw [estimatedFactorTime_one]
  exact ⟨⟨h768_lo', h768_hi'⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem lNotation_rsa1024_bitLength_years {c n₅₁₂ n₁₀₂₄ : ℝ}
    (hc_lo : (1922999 : ℝ) / 1000000 < c) (hc_hi : c ≤ 1923 / 1000)
    (h512_lo : (2 : ℝ) ^ (511 : ℕ) ≤ n₅₁₂) (h512_hi : n₅₁₂ ≤ (2 : ℝ) ^ (512 : ℕ))
    (h1024_lo : (2 : ℝ) ^ (1023 : ℕ) ≤ n₁₀₂₄) (h1024_hi : n₁₀₂₄ ≤ (2 : ℝ) ^ (1024 : ℕ)) :
    (1384 : ℝ) / 100 < lNotation n₁₀₂₄ gnfsExponent c / lNotation n₅₁₂ gnfsExponent c /
        (60 * 8760) ∧
      lNotation n₁₀₂₄ gnfsExponent c / lNotation n₅₁₂ gnfsExponent c / (60 * 8760) <
        1488 / 100 := by
  have hr := ratio_bounds_of_bounds (lo := (1384 : ℝ) / 100 * (60 * 8760))
    (hi := (1488 : ℝ) / 100 * (60 * 8760))
    (lNotation_gnfs_bitLength_1024_bounds hc_lo hc_hi h1024_lo h1024_hi)
    (lNotation_gnfs_bitLength_512_bounds hc_lo hc_hi h512_lo h512_hi)
    (lNotation_pos _ _ _) (by positivity) (by positivity) (by norm_num) (by norm_num)
  exact ⟨by linarith, by linarith⟩

/-- **Table 8 (RSA-1024 uniform enclosure)**: over the unconstrained `b`-bit product
`[2^511, 2^512] × [2^1023, 2^1024]`, 1-minute RSA-512 yields `(13.84, 14.88)` years for RSA-1024
under both exact `c = (64/9)^(1/3)` and rounded `c = 1.923`. -/
theorem table8_oneMinute_rsa1024_bitLength_bounds {n₅₁₂ n₁₀₂₄ : ℝ}
    (h512_lo : (2 : ℝ) ^ (511 : ℕ) ≤ n₅₁₂) (h512_hi : n₅₁₂ ≤ (2 : ℝ) ^ (512 : ℕ))
    (h1024_lo : (2 : ℝ) ^ (1023 : ℕ) ≤ n₁₀₂₄) (h1024_hi : n₁₀₂₄ ≤ (2 : ℝ) ^ (1024 : ℕ)) :
    ((1384 : ℝ) / 100 < estimatedFactorTime 1 n₅₁₂ n₁₀₂₄ / (60 * 8760) ∧
      estimatedFactorTime 1 n₅₁₂ n₁₀₂₄ / (60 * 8760) < 1488 / 100) ∧
    ((1384 : ℝ) / 100 < estimatedFactorTimeApprox 1 n₅₁₂ n₁₀₂₄ / (60 * 8760) ∧
      estimatedFactorTimeApprox 1 n₅₁₂ n₁₀₂₄ / (60 * 8760) < 1488 / 100) := by
  rw [estimatedFactorTime_one, estimatedFactorTimeApprox_one]
  exact ⟨lNotation_rsa1024_bitLength_years gnfsConstant_bounds.1 gnfsConstant_bounds.2.le
      h512_lo h512_hi h1024_lo h1024_hi,
    lNotation_rsa1024_bitLength_years (by norm_num) le_rfl h512_lo h512_hi h1024_lo h1024_hi⟩

/-- **Worst-case RSA-1024 corner on `[2^511, 2^512] × [2^1023, 2^1024]`**:
at `(n₅₁₂, n₁₀₂₄) = (2^512, 2^1023)`, 1-minute RSA-512 gives strictly **less** than `14` years
(`≈ 13.89` years) under both `c = (64/9)^(1/3)` and `c = 1.923`, explaining why `> 14` years
cannot hold uniformly over the unconstrained box without a comparable-scaling hypothesis. -/
theorem table8_oneMinute_rsa1024_worstCase_lt_14_years :
    estimatedFactorTime 1 ((2 : ℝ) ^ (512 : ℕ)) ((2 : ℝ) ^ (1023 : ℕ)) / (60 * 8760) < 14 ∧
      estimatedFactorTimeApprox 1 ((2 : ℝ) ^ (512 : ℕ)) ((2 : ℝ) ^ (1023 : ℕ)) /
        (60 * 8760) < 14 := by
  have h1 : 13 * (60 * 8760) < effortRatio ((2 : ℝ) ^ (512 : ℕ)) ((2 : ℝ) ^ (1023 : ℕ)) ∧
      effortRatio ((2 : ℝ) ^ (512 : ℕ)) ((2 : ℝ) ^ (1023 : ℕ)) < 14 * (60 * 8760) :=
    ratio_bounds_of_bounds gnfsEffort_two_pow_1023_bounds gnfsEffort_two_pow_512_bounds
      (gnfsEffort_pos _) (by positivity) (by positivity) (by norm_num) (by norm_num)
  have h2 : 13 * (60 * 8760) <
        effortRatioApprox ((2 : ℝ) ^ (512 : ℕ)) ((2 : ℝ) ^ (1023 : ℕ)) ∧
      effortRatioApprox ((2 : ℝ) ^ (512 : ℕ)) ((2 : ℝ) ^ (1023 : ℕ)) < 14 * (60 * 8760) :=
    ratio_bounds_of_bounds (lNotation_gnfs_two_pow_1023_bounds (by norm_num) le_rfl)
      (lNotation_gnfs_two_pow_512_bounds (by norm_num) le_rfl)
      (lNotation_pos _ _ _) (by positivity) (by positivity) (by norm_num) (by norm_num)
  rw [estimatedFactorTime_one, estimatedFactorTimeApprox_one]
  exact ⟨by linarith, by linarith⟩

private theorem log_log_bit512_bounds {x : ℝ}
    (hx_lo : (2 : ℝ) ^ (511 : ℕ) ≤ x) (hx_hi : x ≤ (2 : ℝ) ^ (512 : ℕ)) :
    (58698 : ℝ) / 10000 < Real.log (Real.log x) ∧
      Real.log (Real.log x) < (58719 : ℝ) / 10000 := by
  have h2lo := Real.log_two_gt_d9; have h2hi := Real.log_two_lt_d9
  have ⟨hll2_lo, hll2_hi⟩ := log_log_two_bounds
  have ⟨hs_lo, hs_hi⟩ := log_one_sub_small_bounds (x := (1 : ℝ) / 512) (by norm_num) (by norm_num)
  have h511_pos : (0 : ℝ) < (2 : ℝ) ^ (511 : ℕ) := by positivity
  have hlog511_pos : 0 < Real.log ((2 : ℝ) ^ (511 : ℕ)) := by rw [Real.log_pow]; positivity
  have hll511 : Real.log (Real.log ((2 : ℝ) ^ (511 : ℕ))) =
      9 * Real.log 2 + Real.log (1 - (1 : ℝ) / 512) + Real.log (Real.log 2) := by
    rw [Real.log_pow, show ((511 : ℕ) : ℝ) = (2 : ℝ) ^ (9 : ℕ) * (1 - (1 : ℝ) / 512) by norm_num,
      Real.log_mul (by norm_num) (Real.log_pos (by norm_num)).ne',
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have hll512 : Real.log (Real.log ((2 : ℝ) ^ (512 : ℕ))) =
      9 * Real.log 2 + Real.log (Real.log 2) := by
    rw [Real.log_pow, show ((512 : ℕ) : ℝ) = (2 : ℝ) ^ (9 : ℕ) by norm_num,
      Real.log_mul (by norm_num) (Real.log_pos (by norm_num)).ne', Real.log_pow]; norm_num
  have hlo := Real.log_le_log hlog511_pos (Real.log_le_log h511_pos hx_lo)
  have hhi := Real.log_le_log (lt_of_lt_of_le hlog511_pos (Real.log_le_log h511_pos hx_lo))
    (Real.log_le_log (lt_of_lt_of_le h511_pos hx_lo) hx_hi)
  constructor <;> linarith

private theorem log_log_bit1024_bounds {x : ℝ}
    (hx_lo : (2 : ℝ) ^ (1023 : ℕ) ≤ x) (hx_hi : x ≤ (2 : ℝ) ^ (1024 : ℕ)) :
    (65639 : ℝ) / 10000 < Real.log (Real.log x) ∧
      Real.log (Real.log x) < (65650 : ℝ) / 10000 := by
  have h2lo := Real.log_two_gt_d9; have h2hi := Real.log_two_lt_d9
  have ⟨hll2_lo, hll2_hi⟩ := log_log_two_bounds
  have ⟨hs_lo, hs_hi⟩ := log_one_sub_small_bounds (x := (1 : ℝ) / 1024) (by norm_num) (by norm_num)
  have h1023_pos : (0 : ℝ) < (2 : ℝ) ^ (1023 : ℕ) := by positivity
  have hlog1023_pos : 0 < Real.log ((2 : ℝ) ^ (1023 : ℕ)) := by rw [Real.log_pow]; positivity
  have hll1023 : Real.log (Real.log ((2 : ℝ) ^ (1023 : ℕ))) =
      10 * Real.log 2 + Real.log (1 - (1 : ℝ) / 1024) + Real.log (Real.log 2) := by
    rw [Real.log_pow,
      show ((1023 : ℕ) : ℝ) = (2 : ℝ) ^ (10 : ℕ) * (1 - (1 : ℝ) / 1024) by norm_num,
      Real.log_mul (by norm_num) (Real.log_pos (by norm_num)).ne',
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have hll1024 : Real.log (Real.log ((2 : ℝ) ^ (1024 : ℕ))) =
      10 * Real.log 2 + Real.log (Real.log 2) := by
    rw [Real.log_pow, show ((1024 : ℕ) : ℝ) = (2 : ℝ) ^ (10 : ℕ) by norm_num,
      Real.log_mul (by norm_num) (Real.log_pos (by norm_num)).ne', Real.log_pow]; norm_num
  have hlo := Real.log_le_log hlog1023_pos (Real.log_le_log h1023_pos hx_lo)
  have hhi := Real.log_le_log (lt_of_lt_of_le hlog1023_pos (Real.log_le_log h1023_pos hx_lo))
    (Real.log_le_log (lt_of_lt_of_le h1023_pos hx_lo) hx_hi)
  constructor <;> linarith

private theorem lNotation_gnfs_512_grid_ub {c : ℝ}
    (hc_lo : (1922999 : ℝ) / 1000000 < c) (hc_hi : c ≤ 1923 / 1000) :
    lNotation (3 * (2 : ℝ) ^ (510 : ℕ)) gnfsExponent c <
        (17378 : ℝ) / 10000 * (10 : ℝ) ^ (19 : ℕ) ∧
      lNotation ((2 : ℝ) ^ (514 : ℕ) / 5) gnfsExponent c <
        (17421 : ℝ) / 10000 * (10 : ℝ) ^ (19 : ℕ) ∧
      lNotation (7 * (2 : ℝ) ^ (509 : ℕ)) gnfsExponent c <
        (17487 : ℝ) / 10000 * (10 : ℝ) ^ (19 : ℕ) := by
  have h2lo := Real.log_two_gt_d9; have h2hi := Real.log_two_lt_d9
  have h3lo := Real.log_three_gt_d9; have h3hi := Real.log_three_lt_d9
  have ⟨h5lo, h5hi⟩ := log_five_bounds; have ⟨h7lo, h7hi⟩ := log_seven_bounds
  refine ⟨?_, ?_, ?_⟩
  · have hx_lo : (2 : ℝ) ^ (511 : ℕ) ≤ 3 * (2 : ℝ) ^ (510 : ℕ) := by
      rw [show (511 : ℕ) = 1 + 510 by rfl, pow_add]; gcongr; norm_num
    have hx_hi : 3 * (2 : ℝ) ^ (510 : ℕ) ≤ (2 : ℝ) ^ (512 : ℕ) := by
      rw [show (512 : ℕ) = 2 + 510 by rfl, pow_add]; gcongr; norm_num
    have hln : Real.log (3 * (2 : ℝ) ^ (510 : ℕ)) = 510 * Real.log 2 + Real.log 3 := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num; ring
    exact (lNotation_gnfs_bounds_compact hc_lo hc_hi (m_lo := 1)
      (ln_lo := 354603 / 1000) (ln_hi := 354604 / 1000) (ll_lo := 58698 / 10000)
      (ll_hi := 58719 / 10000) (a_lo := 70780 / 10000) (a_hi := 70781 / 10000)
      (b_lo := 32539 / 10000) (b_hi := 32548 / 10000) (r_lo := 53967 / 100000)
      (r_hi := 55258 / 100000) (k := 19) ⟨by rw [hln]; linarith, by rw [hln]; linarith⟩
      (log_log_bit512_bounds hx_lo hx_hi)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])).2
  · have hx_lo : (2 : ℝ) ^ (511 : ℕ) ≤ (2 : ℝ) ^ (514 : ℕ) / 5 := by
      rw [show (514 : ℕ) = 511 + 3 by rfl, pow_add, mul_div_assoc]
      exact le_mul_of_one_le_right (by positivity) (by norm_num)
    have hx_hi : (2 : ℝ) ^ (514 : ℕ) / 5 ≤ (2 : ℝ) ^ (512 : ℕ) := by
      rw [show (514 : ℕ) = 512 + 2 by rfl, pow_add, mul_div_assoc]
      exact mul_le_of_le_one_right (by positivity) (by norm_num)
    have hln : Real.log ((2 : ℝ) ^ (514 : ℕ) / 5) = 514 * Real.log 2 - Real.log 5 := by
      rw [Real.log_div (by positivity) (by norm_num), Real.log_pow]; norm_num
    exact (lNotation_gnfs_bounds_compact hc_lo hc_hi (m_lo := 1)
      (ln_lo := 354668 / 1000) (ln_hi := 354669 / 1000) (ll_lo := 58698 / 10000)
      (ll_hi := 58719 / 10000) (a_lo := 70784 / 10000) (a_hi := 70785 / 10000)
      (b_lo := 32539 / 10000) (b_hi := 32548 / 10000) (r_lo := 54217 / 100000)
      (r_hi := 55508 / 100000) (k := 19) ⟨by rw [hln]; linarith, by rw [hln]; linarith⟩
      (log_log_bit512_bounds hx_lo hx_hi)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])).2
  · have hx_lo : (2 : ℝ) ^ (511 : ℕ) ≤ 7 * (2 : ℝ) ^ (509 : ℕ) := by
      rw [show (511 : ℕ) = 2 + 509 by rfl, pow_add]; gcongr; norm_num
    have hx_hi : 7 * (2 : ℝ) ^ (509 : ℕ) ≤ (2 : ℝ) ^ (512 : ℕ) := by
      rw [show (512 : ℕ) = 3 + 509 by rfl, pow_add]; gcongr; norm_num
    have hln : Real.log (7 * (2 : ℝ) ^ (509 : ℕ)) = 509 * Real.log 2 + Real.log 7 := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num; ring
    exact (lNotation_gnfs_bounds_compact hc_lo hc_hi (m_lo := 1)
      (ln_lo := 354757 / 1000) (ln_hi := 354758 / 1000) (ll_lo := 58698 / 10000)
      (ll_hi := 58719 / 10000) (a_lo := 70790 / 10000) (a_hi := 70791 / 10000)
      (b_lo := 32539 / 10000) (b_hi := 32548 / 10000) (r_lo := 54593 / 100000)
      (r_hi := 55884 / 100000) (k := 19) ⟨by rw [hln]; linarith, by rw [hln]; linarith⟩
      (log_log_bit512_bounds hx_lo hx_hi)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])).2

private theorem lNotation_gnfs_1024_grid_lb {c : ℝ}
    (hc_lo : (1922999 : ℝ) / 1000000 < c) (hc_hi : c ≤ 1923 / 1000) :
    (12832 : ℝ) / 10000 * (10 : ℝ) ^ (26 : ℕ) <
        lNotation (9 * (2 : ℝ) ^ (1020 : ℕ)) gnfsExponent c ∧
      (12884 : ℝ) / 10000 * (10 : ℝ) ^ (26 : ℕ) <
        lNotation ((2 : ℝ) ^ (1028 : ℕ) / 25) gnfsExponent c ∧
      (12945 : ℝ) / 10000 * (10 : ℝ) ^ (26 : ℕ) <
        lNotation (49 * (2 : ℝ) ^ (1018 : ℕ)) gnfsExponent c := by
  have h2lo := Real.log_two_gt_d9; have h2hi := Real.log_two_lt_d9
  have h3lo := Real.log_three_gt_d9; have h3hi := Real.log_three_lt_d9
  have ⟨h5lo, h5hi⟩ := log_five_bounds; have ⟨h7lo, h7hi⟩ := log_seven_bounds
  refine ⟨?_, ?_, ?_⟩
  · have hx_lo : (2 : ℝ) ^ (1023 : ℕ) ≤ 9 * (2 : ℝ) ^ (1020 : ℕ) := by
      rw [show (1023 : ℕ) = 3 + 1020 by rfl, pow_add]; gcongr; norm_num
    have hx_hi : 9 * (2 : ℝ) ^ (1020 : ℕ) ≤ (2 : ℝ) ^ (1024 : ℕ) := by
      rw [show (1024 : ℕ) = 4 + 1020 by rfl, pow_add]; gcongr; norm_num
    have hln : Real.log (9 * (2 : ℝ) ^ (1020 : ℕ)) = 1020 * Real.log 2 + 2 * Real.log 3 := by
      rw [Real.log_mul (by norm_num) (by positivity),
        show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Real.log_pow]; norm_num; ring
    exact (lNotation_gnfs_bounds_compact hc_lo hc_hi (m_hi := 2)
      (ln_lo := 709207 / 1000) (ln_hi := 709208 / 1000) (ll_lo := 65639 / 10000)
      (ll_hi := 65650 / 10000) (a_lo := 89177 / 10000) (a_hi := 89179 / 10000)
      (b_lo := 35056 / 10000) (b_hi := 35061 / 10000) (r_lo := 24936 / 100000)
      (r_hi := 25933 / 100000) (k := 26) ⟨by rw [hln]; linarith, by rw [hln]; linarith⟩
      (log_log_bit1024_bounds hx_lo hx_hi)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])).1
  · have hx_lo : (2 : ℝ) ^ (1023 : ℕ) ≤ (2 : ℝ) ^ (1028 : ℕ) / 25 := by
      rw [show (1028 : ℕ) = 1023 + 5 by rfl, pow_add, mul_div_assoc]
      exact le_mul_of_one_le_right (by positivity) (by norm_num)
    have hx_hi : (2 : ℝ) ^ (1028 : ℕ) / 25 ≤ (2 : ℝ) ^ (1024 : ℕ) := by
      rw [show (1028 : ℕ) = 1024 + 4 by rfl, pow_add, mul_div_assoc]
      exact mul_le_of_le_one_right (by positivity) (by norm_num)
    have hln : Real.log ((2 : ℝ) ^ (1028 : ℕ) / 25) = 1028 * Real.log 2 - 2 * Real.log 5 := by
      rw [Real.log_div (by positivity) (by norm_num),
        show (25 : ℝ) = (5 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Real.log_pow]; norm_num
    exact (lNotation_gnfs_bounds_compact hc_lo hc_hi (m_hi := 2)
      (ln_lo := 709336 / 1000) (ln_hi := 709337 / 1000) (ll_lo := 65639 / 10000)
      (ll_hi := 65650 / 10000) (a_lo := 89183 / 10000) (a_hi := 89184 / 10000)
      (b_lo := 35056 / 10000) (b_hi := 35061 / 10000) (r_lo := 25341 / 100000)
      (r_hi := 26270 / 100000) (k := 26) ⟨by rw [hln]; linarith, by rw [hln]; linarith⟩
      (log_log_bit1024_bounds hx_lo hx_hi)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])).1
  · have hx_lo : (2 : ℝ) ^ (1023 : ℕ) ≤ 49 * (2 : ℝ) ^ (1018 : ℕ) := by
      rw [show (1023 : ℕ) = 5 + 1018 by rfl, pow_add]; gcongr; norm_num
    have hx_hi : 49 * (2 : ℝ) ^ (1018 : ℕ) ≤ (2 : ℝ) ^ (1024 : ℕ) := by
      rw [show (1024 : ℕ) = 6 + 1018 by rfl, pow_add]; gcongr; norm_num
    have hln : Real.log (49 * (2 : ℝ) ^ (1018 : ℕ)) = 1018 * Real.log 2 + 2 * Real.log 7 := by
      rw [Real.log_mul (by norm_num) (by positivity),
        show (49 : ℝ) = (7 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Real.log_pow]; norm_num; ring
    exact (lNotation_gnfs_bounds_compact hc_lo hc_hi (m_hi := 2)
      (ln_lo := 709515 / 1000) (ln_hi := 709516 / 1000) (ll_lo := 65639 / 10000)
      (ll_hi := 65650 / 10000) (a_lo := 89190 / 10000) (a_hi := 89191 / 10000)
      (b_lo := 35056 / 10000) (b_hi := 35061 / 10000) (r_lo := 25813 / 100000)
      (r_hi := 26742 / 100000) (k := 26) ⟨by rw [hln]; linarith, by rw [hln]; linarith⟩
      (log_log_bit1024_bounds hx_lo hx_hi)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])).1

private theorem lNotation_gnfs_1024_gt_14_of_sq_le {c n₅₁₂ n₁₀₂₄ : ℝ}
    (hc_lo : (1922999 : ℝ) / 1000000 < c) (hc_hi : c ≤ 1923 / 1000)
    (h512_lo : (2 : ℝ) ^ (511 : ℕ) ≤ n₅₁₂) (h512_hi : n₅₁₂ ≤ (2 : ℝ) ^ (512 : ℕ))
    (h1024_lo : (2 : ℝ) ^ (1023 : ℕ) ≤ n₁₀₂₄) (hsq : n₅₁₂ ^ 2 ≤ n₁₀₂₄) :
    (14 : ℝ) * (60 * 8760) * lNotation n₅₁₂ gnfsExponent c <
      lNotation n₁₀₂₄ gnfsExponent c := by
  have he512 : Real.exp 1 < (2 : ℝ) ^ (511 : ℕ) := exp_one_lt_two_pow (by omega)
  have he1024 : Real.exp 1 < (2 : ℝ) ^ (1023 : ℕ) := exp_one_lt_two_pow (by omega)
  have hc_pos : 0 < c := by linarith
  have he_n₅₁₂ : Real.exp 1 < n₅₁₂ := lt_of_lt_of_le he512 h512_lo
  have ⟨hg1, hg2, hg3⟩ := lNotation_gnfs_512_grid_ub hc_lo hc_hi
  have ⟨hl1, hl2, hl3⟩ := lNotation_gnfs_1024_grid_lb hc_lo hc_hi
  have step {u₅₁₂ u₁₀₂₄ : ℝ} (h5 : lNotation n₅₁₂ gnfsExponent c < u₅₁₂)
      (h10 : u₁₀₂₄ < lNotation n₁₀₂₄ gnfsExponent c)
      (hnum : (14 : ℝ) * (60 * 8760) * u₅₁₂ ≤ u₁₀₂₄) :
      (14 : ℝ) * (60 * 8760) * lNotation n₅₁₂ gnfsExponent c < lNotation n₁₀₂₄ gnfsExponent c :=
    (mul_lt_mul_of_pos_left h5 (by positivity)).trans (hnum.trans_lt h10)
  by_cases h1 : n₅₁₂ ≤ 3 * (2 : ℝ) ^ (510 : ℕ)
  · exact step ((lNotation_gnfs_mono hc_pos he_n₅₁₂ h1).trans_lt hg1)
      ((lNotation_gnfs_two_pow_1023_bounds hc_lo hc_hi).1.trans_le
        (lNotation_gnfs_mono hc_pos he1024 h1024_lo)) (by norm_num)
  · push Not at h1
    by_cases h2 : n₅₁₂ ≤ (2 : ℝ) ^ (514 : ℕ) / 5
    · have h9_le : 9 * (2 : ℝ) ^ (1020 : ℕ) ≤ n₁₀₂₄ := calc
        9 * (2 : ℝ) ^ (1020 : ℕ) = (3 * (2 : ℝ) ^ (510 : ℕ)) ^ 2 := by
          rw [mul_pow, ← pow_mul]; norm_num
        _ ≤ n₅₁₂ ^ 2 := pow_le_pow_left₀ (by positivity) h1.le 2
        _ ≤ n₁₀₂₄ := hsq
      have h9_gt : (2 : ℝ) ^ (1023 : ℕ) ≤ 9 * (2 : ℝ) ^ (1020 : ℕ) := by
        rw [show (1023 : ℕ) = 3 + 1020 by rfl, pow_add]; gcongr; norm_num
      exact step ((lNotation_gnfs_mono hc_pos he_n₅₁₂ h2).trans_lt hg2)
        (hl1.trans_le (lNotation_gnfs_mono hc_pos (he1024.trans_le h9_gt) h9_le)) (by norm_num)
    · push Not at h2
      by_cases h3 : n₅₁₂ ≤ 7 * (2 : ℝ) ^ (509 : ℕ)
      · have h25_le : (2 : ℝ) ^ (1028 : ℕ) / 25 ≤ n₁₀₂₄ := calc
          (2 : ℝ) ^ (1028 : ℕ) / 25 = ((2 : ℝ) ^ (514 : ℕ) / 5) ^ 2 := by
            rw [div_pow, ← pow_mul]; norm_num
          _ ≤ n₅₁₂ ^ 2 := pow_le_pow_left₀ (by positivity) h2.le 2
          _ ≤ n₁₀₂₄ := hsq
        have h25_gt : (2 : ℝ) ^ (1023 : ℕ) ≤ (2 : ℝ) ^ (1028 : ℕ) / 25 := by
          rw [show (1028 : ℕ) = 1023 + 5 by rfl, pow_add, mul_div_assoc]
          exact le_mul_of_one_le_right (by positivity) (by norm_num)
        exact step ((lNotation_gnfs_mono hc_pos he_n₅₁₂ h3).trans_lt hg3)
          (hl2.trans_le (lNotation_gnfs_mono hc_pos (he1024.trans_le h25_gt) h25_le)) (by norm_num)
      · push Not at h3
        have h49_le : 49 * (2 : ℝ) ^ (1018 : ℕ) ≤ n₁₀₂₄ := calc
          49 * (2 : ℝ) ^ (1018 : ℕ) = (7 * (2 : ℝ) ^ (509 : ℕ)) ^ 2 := by
            rw [mul_pow, ← pow_mul]; norm_num
          _ ≤ n₅₁₂ ^ 2 := pow_le_pow_left₀ (by positivity) h3.le 2
          _ ≤ n₁₀₂₄ := hsq
        have h49_gt : (2 : ℝ) ^ (1023 : ℕ) ≤ 49 * (2 : ℝ) ^ (1018 : ℕ) := by
          rw [show (1023 : ℕ) = 5 + 1018 by rfl, pow_add]; gcongr; norm_num
        exact step ((lNotation_gnfs_mono hc_pos he_n₅₁₂ h512_hi).trans_lt
            (lNotation_gnfs_two_pow_512_bounds hc_lo hc_hi).2)
          (hl3.trans_le (lNotation_gnfs_mono hc_pos (he1024.trans_le h49_gt) h49_le)) (by norm_num)

/-- **Table 8 & Section 5 (uniform 14-year threshold under comparable bit-scaling)**:
if `n₅₁₂ ∈ [2^511, 2^512]` and `n₁₀₂₄ ∈ [2^1023, 2^1024]` satisfy `n₅₁₂ ^ 2 ≤ n₁₀₂₄` (including
`(2^512, 2^1024)`, `(2^511, 2^1023)`, and the RSA-512/RSA-1024 Challenge pair), then 1-minute
RSA-512 implies strictly more than `14` years for RSA-1024 under both `c = (64/9)^(1/3)` and
`c = 1.923`. -/
theorem table8_oneMinute_rsa1024_gt_14_years_of_sq_le {n₅₁₂ n₁₀₂₄ : ℝ}
    (h512_lo : (2 : ℝ) ^ (511 : ℕ) ≤ n₅₁₂) (h512_hi : n₅₁₂ ≤ (2 : ℝ) ^ (512 : ℕ))
    (h1024_lo : (2 : ℝ) ^ (1023 : ℕ) ≤ n₁₀₂₄) (hsq : n₅₁₂ ^ 2 ≤ n₁₀₂₄) :
    (14 : ℝ) < estimatedFactorTime 1 n₅₁₂ n₁₀₂₄ / (60 * 8760) ∧
      (14 : ℝ) < estimatedFactorTimeApprox 1 n₅₁₂ n₁₀₂₄ / (60 * 8760) := by
  constructor
  · rw [estimatedFactorTime_one, lt_div_iff₀ (by norm_num), lt_effortRatio_iff]
    exact lNotation_gnfs_1024_gt_14_of_sq_le gnfsConstant_bounds.1 gnfsConstant_bounds.2.le
      h512_lo h512_hi h1024_lo hsq
  · rw [estimatedFactorTimeApprox_one, lt_div_iff₀ (by norm_num), lt_effortRatioApprox_iff]
    exact lNotation_gnfs_1024_gt_14_of_sq_le (by norm_num) le_rfl h512_lo h512_hi h1024_lo hsq

/-- **Table 8, Section 5 & Section 6 (`c = 1.923`)**:
under the rounded constant `c = 1.923`, if any 512-bit modulus takes `1` minute then every
2048-bit modulus takes strictly more than `16` billion years. -/
theorem table8_oneMinute_rsa2048_approx_gt_16_billion_years {n₅₁₂ n₂₀₄₈ : ℝ}
    (h512_lo : (2 : ℝ) ^ (511 : ℕ) ≤ n₅₁₂) (h512_hi : n₅₁₂ ≤ (2 : ℝ) ^ (512 : ℕ))
    (h2048_lo : (2 : ℝ) ^ (2047 : ℕ) ≤ n₂₀₄₈) (h2048_hi : n₂₀₄₈ ≤ (2 : ℝ) ^ (2048 : ℕ)) :
    (16 : ℝ) * (10 : ℝ) ^ (9 : ℕ) <
      estimatedFactorTimeApprox 1 n₅₁₂ n₂₀₄₈ / (60 * 8760) := by
  have h512_ub := (gnfsEffortApprox_bitLength_512_bounds h512_lo h512_hi).2
  have h2048_lb := (gnfsEffortApprox_bitLength_2048_bounds h2048_lo h2048_hi).1
  rw [estimatedFactorTimeApprox_one, lt_div_iff₀ (by norm_num), lt_effortRatioApprox_iff]
  calc (16 : ℝ) * (10 : ℝ) ^ (9 : ℕ) * (60 * 8760) * gnfsEffortApprox n₅₁₂
      < (16 : ℝ) * (10 : ℝ) ^ (9 : ℕ) * (60 * 8760) *
          ((17586 : ℝ) / 10000 * (10 : ℝ) ^ (19 : ℕ)) :=
        mul_lt_mul_of_pos_left h512_ub (by positivity)
    _ ≤ (15055 : ℝ) / 10000 * (10 : ℝ) ^ (35 : ℕ) := by norm_num
    _ < gnfsEffortApprox n₂₀₄₈ := h2048_lb

/-- **Internal consistency & realizability of Tables 5, 6, and 8 (`c = 1.923`)**:
1. Table 5's four reported `L` values (`1.73671977e19`, `1.06663813e23`, `1.30207587e26`,
   `1.52377537e35`) each lie strictly between `gnfsEffortApprox (2^(b-1))` and
   `gnfsEffortApprox (2^b)` for `b ∈ {512, 768, 1024, 2048}`, and hence are realized by `b`-bit
   real arguments in `(2^(b-1), 2^b)`.
2. For any `(n₅₁₂, n₇₆₈, n₁₀₂₄, n₂₀₄₈)` matching Table 5's rounded `L` values within half-ulp
   (`± 5` in the 9th significant digit), `effortRatioApprox`, `estimatedFactorTimeApprox 4`, and
   `estimatedFactorTimeApprox 1` reproduce the displayed Table 5 ratios, Table 6 hours/years, and
   Table 8 minutes/hours/years. -/
theorem table5_table6_table8_rounded_calibration :
    (gnfsEffortApprox ((2 : ℝ) ^ (511 : ℕ)) <
        (173671977 : ℝ) / 10 ^ 8 * (10 : ℝ) ^ (19 : ℕ) ∧
      (173671977 : ℝ) / 10 ^ 8 * (10 : ℝ) ^ (19 : ℕ) <
        gnfsEffortApprox ((2 : ℝ) ^ (512 : ℕ))) ∧
    (gnfsEffortApprox ((2 : ℝ) ^ (767 : ℕ)) <
        (106663813 : ℝ) / 10 ^ 8 * (10 : ℝ) ^ (23 : ℕ) ∧
      (106663813 : ℝ) / 10 ^ 8 * (10 : ℝ) ^ (23 : ℕ) <
        gnfsEffortApprox ((2 : ℝ) ^ (768 : ℕ))) ∧
    (gnfsEffortApprox ((2 : ℝ) ^ (1023 : ℕ)) <
        (130207587 : ℝ) / 10 ^ 8 * (10 : ℝ) ^ (26 : ℕ) ∧
      (130207587 : ℝ) / 10 ^ 8 * (10 : ℝ) ^ (26 : ℕ) <
        gnfsEffortApprox ((2 : ℝ) ^ (1024 : ℕ))) ∧
    (gnfsEffortApprox ((2 : ℝ) ^ (2047 : ℕ)) <
        (152377537 : ℝ) / 10 ^ 8 * (10 : ℝ) ^ (35 : ℕ) ∧
      (152377537 : ℝ) / 10 ^ 8 * (10 : ℝ) ^ (35 : ℕ) <
        gnfsEffortApprox ((2 : ℝ) ^ (2048 : ℕ))) ∧
    (∀ {n₅₁₂ n₇₆₈ n₁₀₂₄ n₂₀₄₈ : ℝ},
      (1736719765 : ℝ) / 10 ^ 9 * (10 : ℝ) ^ (19 : ℕ) ≤ gnfsEffortApprox n₅₁₂ →
      gnfsEffortApprox n₅₁₂ ≤ (1736719775 : ℝ) / 10 ^ 9 * (10 : ℝ) ^ (19 : ℕ) →
      (1066638125 : ℝ) / 10 ^ 9 * (10 : ℝ) ^ (23 : ℕ) ≤ gnfsEffortApprox n₇₆₈ →
      gnfsEffortApprox n₇₆₈ ≤ (1066638135 : ℝ) / 10 ^ 9 * (10 : ℝ) ^ (23 : ℕ) →
      (1302075865 : ℝ) / 10 ^ 9 * (10 : ℝ) ^ (26 : ℕ) ≤ gnfsEffortApprox n₁₀₂₄ →
      gnfsEffortApprox n₁₀₂₄ ≤ (1302075875 : ℝ) / 10 ^ 9 * (10 : ℝ) ^ (26 : ℕ) →
      (1523775365 : ℝ) / 10 ^ 9 * (10 : ℝ) ^ (35 : ℕ) ≤ gnfsEffortApprox n₂₀₄₈ →
      gnfsEffortApprox n₂₀₄₈ ≤ (1523775375 : ℝ) / 10 ^ 9 * (10 : ℝ) ^ (35 : ℕ) →
      ((6141682 : ℝ) / 1000 < effortRatioApprox n₅₁₂ n₇₆₈ ∧
        effortRatioApprox n₅₁₂ n₇₆₈ < (6141683 : ℝ) / 1000) ∧
      ((7497328 : ℝ) < effortRatioApprox n₅₁₂ n₁₀₂₄ ∧
        effortRatioApprox n₅₁₂ n₁₀₂₄ < (7497329 : ℝ)) ∧
      ((87738700 : ℝ) / 10 ^ 7 * (10 : ℝ) ^ (15 : ℕ) < effortRatioApprox n₅₁₂ n₂₀₄₈ ∧
        effortRatioApprox n₅₁₂ n₂₀₄₈ < (87738702 : ℝ) / 10 ^ 7 * (10 : ℝ) ^ (15 : ℕ)) ∧
      ((245667 : ℝ) / 10 < estimatedFactorTimeApprox 4 n₅₁₂ n₇₆₈ ∧
        estimatedFactorTimeApprox 4 n₅₁₂ n₇₆₈ < (245668 : ℝ) / 10) ∧
      ((29989313 : ℝ) < estimatedFactorTimeApprox 4 n₅₁₂ n₁₀₂₄ ∧
        estimatedFactorTimeApprox 4 n₅₁₂ n₁₀₂₄ < (29989315 : ℝ)) ∧
      ((35095480 : ℝ) / 10 ^ 7 * (10 : ℝ) ^ (16 : ℕ) <
          estimatedFactorTimeApprox 4 n₅₁₂ n₂₀₄₈ ∧
        estimatedFactorTimeApprox 4 n₅₁₂ n₂₀₄₈ <
          (35095481 : ℝ) / 10 ^ 7 * (10 : ℝ) ^ (16 : ℕ)) ∧
      ((1023613 : ℝ) / 10000 < estimatedFactorTimeApprox 1 n₅₁₂ n₇₆₈ / 60 ∧
        estimatedFactorTimeApprox 1 n₅₁₂ n₇₆₈ / 60 < (1023614 : ℝ) / 10000) ∧
      ((14264 : ℝ) / 1000 < estimatedFactorTimeApprox 1 n₅₁₂ n₁₀₂₄ / (60 * 8760) ∧
        estimatedFactorTimeApprox 1 n₅₁₂ n₁₀₂₄ / (60 * 8760) < (14265 : ℝ) / 1000) ∧
      ((16693055 : ℝ) / 10 ^ 7 * (10 : ℝ) ^ (10 : ℕ) <
          estimatedFactorTimeApprox 1 n₅₁₂ n₂₀₄₈ / (60 * 8760) ∧
        estimatedFactorTimeApprox 1 n₅₁₂ n₂₀₄₈ / (60 * 8760) <
          (16693056 : ℝ) / 10 ^ 7 * (10 : ℝ) ^ (10 : ℕ))) := by
  refine ⟨⟨(lNotation_gnfs_two_pow_511_bounds (c := 1923 / 1000)
        (by norm_num) le_rfl).2.trans (by norm_num),
      (by norm_num : (173671977 : ℝ) / 10 ^ 8 * (10 : ℝ) ^ (19 : ℕ) <
          (17549 : ℝ) / 10000 * (10 : ℝ) ^ (19 : ℕ)).trans
        (lNotation_gnfs_two_pow_512_bounds (c := 1923 / 1000) (by norm_num) le_rfl).1⟩,
    ⟨(lNotation_gnfs_two_pow_767_bounds (c := 1923 / 1000)
        (by norm_num) le_rfl).2.trans (by norm_num),
      (by norm_num : (106663813 : ℝ) / 10 ^ 8 * (10 : ℝ) ^ (23 : ℕ) <
          (10757 : ℝ) / 10000 * (10 : ℝ) ^ (23 : ℕ)).trans
        (lNotation_gnfs_two_pow_768_bounds (c := 1923 / 1000) (by norm_num) le_rfl).1⟩,
    ⟨(lNotation_gnfs_two_pow_1023_bounds (c := 1923 / 1000)
        (by norm_num) le_rfl).2.trans (by norm_num),
      (by norm_num : (130207587 : ℝ) / 10 ^ 8 * (10 : ℝ) ^ (26 : ℕ) <
          (13140 : ℝ) / 10000 * (10 : ℝ) ^ (26 : ℕ)).trans
        (lNotation_gnfs_two_pow_1024_bounds (c := 1923 / 1000) (by norm_num) le_rfl).1⟩,
    ⟨(lNotation_gnfs_two_pow_2047_bounds (c := 1923 / 1000)
        (by norm_num) le_rfl).2.trans (by norm_num),
      (by norm_num : (152377537 : ℝ) / 10 ^ 8 * (10 : ℝ) ^ (35 : ℕ) <
          (15318 : ℝ) / 10000 * (10 : ℝ) ^ (35 : ℕ)).trans
        (lNotation_gnfs_two_pow_2048_bounds (c := 1923 / 1000) (by norm_num) le_rfl).1⟩, ?_⟩
  intro n₅₁₂ n₇₆₈ n₁₀₂₄ n₂₀₄₈ h5l h5u h7l h7u h10l h10u h20l h20u
  have hp := gnfsEffortApprox_pos n₅₁₂
  have hr768 : (6141682 : ℝ) / 1000 < effortRatioApprox n₅₁₂ n₇₆₈ ∧
      effortRatioApprox n₅₁₂ n₇₆₈ < (6141683 : ℝ) / 1000 :=
    ratio_bounds_of_le ⟨h7l, h7u⟩ ⟨h5l, h5u⟩ hp (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hr1024' : (74973284 : ℝ) / 10 < effortRatioApprox n₅₁₂ n₁₀₂₄ ∧
      effortRatioApprox n₅₁₂ n₁₀₂₄ < (74973286 : ℝ) / 10 :=
    ratio_bounds_of_le ⟨h10l, h10u⟩ ⟨h5l, h5u⟩ hp (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hr1024 : (7497328 : ℝ) < effortRatioApprox n₅₁₂ n₁₀₂₄ ∧
      effortRatioApprox n₅₁₂ n₁₀₂₄ < (7497329 : ℝ) :=
    ⟨by linarith [hr1024'.1], by linarith [hr1024'.2]⟩
  have hr2048 : (87738700 : ℝ) / 10 ^ 7 * (10 : ℝ) ^ (15 : ℕ) < effortRatioApprox n₅₁₂ n₂₀₄₈ ∧
      effortRatioApprox n₅₁₂ n₂₀₄₈ < (87738702 : ℝ) / 10 ^ 7 * (10 : ℝ) ^ (15 : ℕ) :=
    ratio_bounds_of_le ⟨h20l, h20u⟩ ⟨h5l, h5u⟩ hp (by positivity) (by positivity)
      (by norm_num) (by norm_num)
  have h4 (a b : ℝ) : estimatedFactorTimeApprox 4 a b = 4 * effortRatioApprox a b := by
    simpa only [mul_one, estimatedFactorTimeApprox_one] using
      estimatedFactorTimeApprox_scale 4 1 a b
  rw [h4, h4, h4, estimatedFactorTimeApprox_one, estimatedFactorTimeApprox_one,
    estimatedFactorTimeApprox_one]
  refine ⟨hr768, hr1024, hr2048,
    ⟨by linarith, by linarith⟩, ⟨by linarith [hr1024'.1], by linarith [hr1024'.2]⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith [hr1024'.1], by linarith [hr1024'.2]⟩, ⟨by linarith, by linarith⟩⟩

/-! ### Verified Discrepancies and Repairs (`## Formalization Notes`) -/

/-- Table 7, Row 1: in 2015 (`t = 0`), RSA-512 takes `240` minutes (`4` hours). -/
theorem table7_row1_2015 : mooreTime 240 (3 / 2) 0 = 240 := mooreTime_zero 240 (3 / 2)

/-- Table 7, Row 2: after `1.5` years (2016.5), RSA-512 takes `120` minutes. -/
theorem table7_row2_2016_5 : mooreTime 240 (3 / 2) (3 / 2) = 120 := by
  have h := mooreTime_nat_mul_period 240 (show (3 / 2 : ℝ) ≠ 0 by norm_num) 1
  norm_num at h; exact h

/-- Table 7, Row 3: after `3` years (2018), RSA-512 takes `60` minutes. -/
theorem table7_row3_2018 : mooreTime 240 (3 / 2) 3 = 60 := by
  have h := mooreTime_nat_mul_period 240 (show (3 / 2 : ℝ) ≠ 0 by norm_num) 2
  norm_num at h; exact h

/-- **Disproof of Table 7, Row 4**: under 1.5-year doubling from 240 minutes in
2015, after `6` years (2021) four doublings have occurred, giving `240 / 16 = 15` minutes
rather than the table's `30` minutes. -/
theorem table7_row4_2021_disproof :
    mooreTime 240 (3 / 2) 6 = 15 ∧ mooreTime 240 (3 / 2) 6 ≠ 30 := by
  have h := mooreTime_nat_mul_period 240 (show (3 / 2 : ℝ) ≠ 0 by norm_num) 4
  norm_num at h; exact ⟨h, by linarith⟩

/-- **Disproof of Table 7, Row 5**: under 1.5-year doubling, after `12` years
(2027) eight doublings give `240 / 256 = 15 / 16` minutes rather than `15` minutes. -/
theorem table7_row5_2027_disproof :
    mooreTime 240 (3 / 2) 12 = 15 / 16 ∧ mooreTime 240 (3 / 2) 12 ≠ 15 := by
  have h := mooreTime_nat_mul_period 240 (show (3 / 2 : ℝ) ≠ 0 by norm_num) 8
  norm_num at h; exact ⟨h, by linarith⟩

/-- **Disproof of Table 7, Row 6 and Section 5**:
under 1.5-year doubling from 240 minutes in 2015, after `24` years (2039) sixteen doublings give
`240 / 65536 = 15 / 4096 ≈ 0.00366` minutes, contradicting the claimed `7.5` minutes. -/
theorem table7_row6_2039_disproof :
    mooreTime 240 (3 / 2) 24 = 15 / 4096 ∧ mooreTime 240 (3 / 2) 24 ≠ 15 / 2 := by
  have h := mooreTime_nat_mul_period 240 (show (3 / 2 : ℝ) ≠ 0 by norm_num) 16
  norm_num at h; exact ⟨h, by linarith⟩

/-- **Disproof of Table 7, Row 7**: after `48` years (2063), 32 doublings give
`240 / 2^32` minutes rather than `3.75` minutes. -/
theorem table7_row7_2063_disproof :
    mooreTime 240 (3 / 2) 48 = 240 / (2 : ℝ) ^ (32 : ℕ) ∧
      mooreTime 240 (3 / 2) 48 ≠ 15 / 4 := by
  have h := mooreTime_nat_mul_period 240 (show (3 / 2 : ℝ) ≠ 0 by norm_num) 32
  rw [show (3 / 2 : ℝ) * (32 : ℕ) = 48 by norm_num] at h
  exact ⟨h, by rw [h]; norm_num⟩

/-- **Disproof of Table 7, Row 8**: after `96` years (2111), 64 doublings give
`240 / 2^64` minutes rather than `1.875` minutes. -/
theorem table7_row8_2111_disproof :
    mooreTime 240 (3 / 2) 96 = 240 / (2 : ℝ) ^ (64 : ℕ) ∧
      mooreTime 240 (3 / 2) 96 ≠ 15 / 8 := by
  have h := mooreTime_nat_mul_period 240 (show (3 / 2 : ℝ) ≠ 0 by norm_num) 64
  rw [show (3 / 2 : ℝ) * (64 : ℕ) = 96 by norm_num] at h
  exact ⟨h, by rw [h]; norm_num⟩

/-- **Sharp repair of Table 7**: under 1.5-year doubling starting at 240
minutes, the halving sequence `240 / 2^k` (`240, 120, 60, 30, 15, 7.5, 3.75, 1.875` minutes)
occurs at linearly spaced elapsed times `1.5 * k` years (`0, 1.5, 3, 4.5, 6, 7.5, 9, 10.5`),
i.e., years `2015` through `2025.5`. -/
theorem table7_corrected_halving_schedule (k : ℕ) :
    mooreTime 240 (3 / 2) ((3 / 2 : ℝ) * k) = 240 / (2 : ℝ) ^ k :=
  mooreTime_nat_mul_period 240 (by norm_num) k

/-- Under 1.5-year doubling from 240 minutes in 2015, RSA-512 reaches `1` minute at
`t = (3 / 2) * log₂(240) ∈ (11.86, 11.87)` years (late 2026). -/
theorem table7_one_minute_threshold :
    mooreTime 240 (3 / 2) ((3 / 2 : ℝ) * Real.logb 2 240) = 1 ∧
      (1186 : ℝ) / 100 < (3 / 2 : ℝ) * Real.logb 2 240 ∧
      (3 / 2 : ℝ) * Real.logb 2 240 < 1187 / 100 := by
  have h1 := mooreTime_logb_eq_one (by norm_num : (0 : ℝ) < 240) (by norm_num : (3 / 2 : ℝ) ≠ 0)
  have h240 : Real.log 240 = 4 * Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (240 : ℝ) = (2 : ℝ) ^ (4 : ℕ) * (3 * 5) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; norm_num; ring
  have h2lo := Real.log_two_gt_d9; have h2hi := Real.log_two_lt_d9
  have h3lo := Real.log_three_gt_d9; have h3hi := Real.log_three_lt_d9
  have ⟨h5lo, h5hi⟩ := log_five_bounds
  have hlog2_pos : 0 < Real.log 2 := by linarith
  refine ⟨h1, ?_, ?_⟩
  · rw [Real.logb, mul_div_assoc', lt_div_iff₀ hlog2_pos, h240]; nlinarith
  · rw [Real.logb, mul_div_assoc', div_lt_iff₀ hlog2_pos, h240]; nlinarith

/-- Diagnosis of the arithmetic slip in Table 7: doubling the cumulative
elapsed years `1.5 * 2^(k - 1)` alongside halving the time `240 / 2^k` produces an
inverse-linear product `t * T = 180` for every `k ≥ 1` rather than exponential decay. -/
theorem table7_inverse_linear_artifact {k : ℕ} (hk : 1 ≤ k) :
    ((3 / 2 : ℝ) * (2 : ℝ) ^ (k - 1)) * (240 / (2 : ℝ) ^ k) = 180 := by
  cases k with
  | zero => omega
  | succ m =>
    have hpow : (2 : ℝ) ^ m ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel, pow_succ]; field_simp [hpow]; ring

/-- **Table 2 (Section 3.2)**: GNFS reduced RSA-130 effort from `5,000` (MPQS) to `1,000`
MIPS-years, a `5`-fold improvement. -/
theorem table2_mpqs_to_nfs_factor : (5000 : ℝ) / 1000 = 5 := by norm_num

/-- **Disproof and repair of the RSA-155 extrapolation ratio (Section 3.2 vs. Table 2)**:
relative to RSA-155's actual effort (`8,400` MIPS-years), the RSA-140 extrapolation
(`16,800`) is `2` times larger, whereas the RSA-130 extrapolation (`33,600`) is `4` times larger
— not `33.6` times (`33.6 = 33,600 / 1,000` is the ratio to RSA-130's effort). -/
theorem table2_rsa155_extrapolation_disproof :
    (16800 : ℝ) / 8400 = 2 ∧ (33600 : ℝ) / 8400 = 4 ∧
      (33600 : ℝ) / 8400 ≠ 336 / 10 ∧ (33600 : ℝ) / 1000 = 336 / 10 := by
  norm_num

/-- **Disproof and repair of the Section 5 year difference (Section 5)**:
the span from 2018 to 2039 is `21` years, not `22` years. -/
theorem section5_year_diff_2039_2018 : 2039 - 2018 = 21 ∧ 2039 - 2018 ≠ 22 := by
  norm_num

end Papers.arxiv_2011_00985
