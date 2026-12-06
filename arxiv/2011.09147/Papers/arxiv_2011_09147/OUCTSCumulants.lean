module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Cufaro Petroni, Piergiacomo Sabino,
   "Tempered stable distributions and finite variation Ornstein-Uhlenbeck processes",
   arXiv:2011.09147v1, https://arxiv.org/abs/2011.09147. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_09147.OUCTS
public import Papers.arxiv_2011_09147.OUCTSGammaAndBilateral

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# OU-CTS Transition Cumulants, Benchmarks, and Small-$\Delta t$ Asymptotic
(`arXiv:2011.09147v1`, Section 7.2)

Formalization of Section 7.2 (`eq:cumulants:oucts`, `Tables/ou_cts_{1,30}_365.tex`,
Approximation 2, and small-$\Delta t$ expansion) of Nicola Cufaro Petroni and Piergiacomo Sabino,
*Tempered stable distributions and finite variation Ornstein-Uhlenbeck processes*
(`arXiv:2011.09147v1`):

1. **Exact OU-CTS transition cumulants**: `cumulant_id_ouCtsTransition` (repairing
   `eq:cumulants:oucts`) and counterexample `printedOuCtsCumulant_ne_true`.
2. **Approximation 2 analysis**: `cumulant_id_approx2_doubleScaled`,
   `cumulant_id_approx2_unscaledRate`, and `approx2_doubleScaled_cumulant_ne_table`.
3. **Table benchmarks and small-$\Delta t$ intensity**: `benchmark_ou_cts_1_365_ig`,
   `benchmark_ou_cts_30_365_ig`, `tendsto_ouCtsRemIntensity_div_sq`, and
   `ouCtsRemIntensity_sub_littleO_sq`.

## Main declarations

* `Papers.arxiv_2011_09147.cumulant_id_ouCtsTransition`,
  `Papers.arxiv_2011_09147.printedOuCtsCumulant`,
  `Papers.arxiv_2011_09147.printedOuCtsCumulant_ne_true`.
* `Papers.arxiv_2011_09147.cumulant_id_approx2_doubleScaled`,
  `Papers.arxiv_2011_09147.cumulant_id_approx2_unscaledRate`,
  `Papers.arxiv_2011_09147.approx2_doubleScaled_cumulant_ne_table`.
* `Papers.arxiv_2011_09147.benchmark_ou_cts_1_365_ig`,
  `Papers.arxiv_2011_09147.benchmark_ou_cts_30_365_ig`,
  `Papers.arxiv_2011_09147.tendsto_ouCtsRemIntensity_div_sq`,
  `Papers.arxiv_2011_09147.ouCtsRemIntensity_sub_littleO_sq`.

## Source correspondence

* `Cufaro_Sabino_CTSOUCTS.tex`: Section 7.2
  (`\label{eq:cumulants:oucts}` and small-$\Delta t$ expansion).
* `Tables/ou_cts_1_365.tex`,
  `Tables/ou_cts_30_365.tex`.

## Formalization notes

1. Equation `eq:cumulants:oucts` (`Cufaro_Sabino_CTSOUCTS.tex` line 1588) prints
   $1 - e^{-k \Delta t}$ instead of $1 - e^{-k b \Delta t}$ (`printedOuCtsCumulant_ne_true`).
2. Section 7.2 (`Cufaro_Sabino_CTSOUCTS.tex` lines 1631–1633) prints Approximation 2 as
   $e^{-k t} L(t)$ with $L(t) \sim \mathcal{CTS}(\alpha, \beta/a, c t)$, whereas the table errors in
   `Tables/ou_cts_30_365.tex` match unscaled $a L(\Delta t)$ with
   $L(\Delta t) \sim \mathcal{CTS}(\alpha, \beta, c \Delta t)$
   (`approx2_doubleScaled_cumulant_ne_table`).
-/

@[expose] public section
noncomputable section

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2011_09147

section CumulantsAndBenchmarks

/-- **Exact OU-CTS transition cumulants** (repairing `eq:cumulants:oucts`, Section 7.2):
$c_{X, k}(x_0, \Delta t) = x_0 e^{-b \Delta t} \delta_{k, 1}
  + \frac{c (1 - e^{-k b \Delta t})}{T b k \beta^{k - \alpha}} \Gamma(k - \alpha)$. -/
theorem cumulant_id_ouCtsTransition {T b c α β Δt : ℝ} (hα1 : α < 1) (hβ : 0 < β) (hc : 0 ≤ c)
    (hT : 0 < T) (hb : 0 < b) (hΔt : 0 ≤ Δt) (x₀ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    cumulant id k (ouTransitionMeasure (ouCtsInnovationMeasure T b α β c Δt) b Δt x₀) =
      (if k = 1 then x₀ * Real.exp (-b * Δt) else 0) +
        (c * (1 - Real.exp (-(k : ℝ) * b * Δt)) / (T * b * (k : ℝ) * β ^ ((k : ℝ) - α))) *
          Real.Gamma ((k : ℝ) - α) := by
  have hmeas := measurable_ctsLevyDensity α β c; have hnn := ctsLevyDensity_nonneg α β hc
  have hzero := fun y ↦ ctsLevyDensity_of_nonpos α β c (x := y)
  have hsub : IsSubordinatorLevyMeasure
      (volume.withDensity fun y ↦ ENNReal.ofReal (ctsLevyDensity α β c y)) :=
    ctsLevyMeasure_def α β c ▸ isSubordinatorLevyMeasure_ctsLevyMeasure hα1 hβ hc
  have hint : Integrable (fun y : ℝ ↦ Real.exp ((β / 2) * y) - 1)
      (volume.withDensity fun y ↦ ENNReal.ofReal (ctsLevyDensity α β c y)) :=
    ctsLevyMeasure_def α β c ▸
      integrable_exp_mul_sub_one_ctsLevyMeasure hα1 hβ hc (r := β / 2) (by linarith)
  have hL_eq : pureJumpLevyMeasure 0
      (volume.withDensity fun y ↦ ENNReal.ofReal (ctsLevyDensity α β c y))
      (isSubordinatorLevyMeasure_iff_finiteVariation.mp hsub).2 = ctsLaw α β c := by
    rw [ctsLaw_eq_pureJumpLevyMeasure hα1 hβ hc]
    simp only [pureJumpLevyMeasure_def, ctsLevyMeasure_def]
  rw [ouCtsInnovationMeasure_eq_pureJumpLevyMeasure hα1 hβ hc hT hb hΔt]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hpow_inv : β ^ (α - (k : ℝ)) = 1 / β ^ ((k : ℝ) - α) := by
    rw [show α - (k : ℝ) = -((k : ℝ) - α) by ring, Real.rpow_neg hβ.le, one_div]
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [cumulant_id_ouTransitionMeasure_bdlp_one hmeas hnn hzero hsub (half_pos hβ) hint hT hb
      hΔt, hL_eq, cumulant_id_ctsLaw hα1 hβ hc le_rfl, ite_eq_left rfl, hpow_inv]
    simp only [Nat.cast_one, neg_mul, one_mul]
    field_simp [hT.ne', hb.ne', (Real.rpow_pos_of_pos hβ ((1 : ℝ) - α)).ne']
  · rw [cumulant_id_ouTransitionMeasure_bdlp_of_two_le hmeas hnn hzero hsub (half_pos hβ) hint hT
      hb hΔt hk2, hL_eq, cumulant_id_ctsLaw hα1 hβ hc hk, ite_eq_right (ne_of_lt hk2).symm,
      zero_add, hpow_inv]
    field_simp [hT.ne', hb.ne', hk_pos.ne', (Real.rpow_pos_of_pos hβ ((k : ℝ) - α)).ne']

/-- Literally printed cumulant formula in `eq:cumulants:oucts` (Section 7.2, line 1588), writing
$1 - e^{-k \Delta t}$ instead of $1 - e^{-k b \Delta t}$. -/
def printedOuCtsCumulant (T b c α β x₀ Δt : ℝ) (k : ℕ) : ℝ :=
  (if k = 1 then x₀ * Real.exp (-b * Δt) else 0) +
    (c * (1 - Real.exp (-(k : ℝ) * Δt)) / (T * b * (k : ℝ) * β ^ ((k : ℝ) - α))) *
      Real.Gamma ((k : ℝ) - α)

/-- Definitional unfolding of `printedOuCtsCumulant`. -/
theorem printedOuCtsCumulant_def (T b c α β x₀ Δt : ℝ) (k : ℕ) :
    printedOuCtsCumulant T b c α β x₀ Δt k =
      (if k = 1 then x₀ * Real.exp (-b * Δt) else 0) +
        (c * (1 - Real.exp (-(k : ℝ) * Δt)) / (T * b * (k : ℝ) * β ^ ((k : ℝ) - α))) *
          Real.Gamma ((k : ℝ) - α) := rfl

/-- **Erratum 7.2a (`eq:cumulants:oucts`, line 1588)**: at $(T, b, c, \beta, \alpha, \Delta t, k) =
(1, 10, 0.8, 1.4, 0.5, 1/365, 1)$, the printed formula omitting $b$ strictly disagrees with the
true OU-CTS first cumulant. -/
theorem printedOuCtsCumulant_ne_true :
    printedOuCtsCumulant 1 10 0.8 0.5 1.4 0 (1 / 365) 1 ≠
      cumulant id 1
        (ouTransitionMeasure (ouCtsInnovationMeasure 1 10 0.5 1.4 0.8 (1 / 365)) 10 (1 / 365)
          0) := by
  rw [cumulant_id_ouCtsTransition (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 0 le_rfl, printedOuCtsCumulant_def]
  simp only [ite_true, zero_mul, zero_add, Nat.cast_one]
  have hexp_lt : Real.exp (-1 * 10 * (1 / 365 : ℝ)) < Real.exp (-1 * (1 / 365 : ℝ)) :=
    Real.exp_lt_exp.mpr (by norm_num)
  have hΓ_pos : 0 < Real.Gamma ((1 : ℝ) - 0.5) := Real.Gamma_pos_of_pos (by norm_num)
  have hβ_pos : 0 < (1.4 : ℝ) ^ ((1 : ℝ) - 0.5) := Real.rpow_pos_of_pos (by norm_num) _
  exact ne_of_lt (mul_lt_mul_of_pos_right (div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (by linarith) (by norm_num)) (by positivity)) hΓ_pos)

/-- Cumulants of the double-scaled Approximation 2 law $e^{-b \Delta t} L(\Delta t)$ with
$L(\Delta t) \sim \mathcal{CTS}(\alpha, \beta/a, c \Delta t)$ (`Section 7.2`, line 1632). -/
theorem cumulant_id_approx2_doubleScaled {b c α β Δt : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hβ : 0 < β) (hc : 0 ≤ c) (hΔt : 0 ≤ Δt) {k : ℕ} (hk : 1 ≤ k) :
    let a := Real.exp (-b * Δt)
    cumulant id k ((ctsLaw α (β / a) (c * Δt)).map (a * ·)) =
      (c * Δt * a ^ k) * (β / a) ^ (α - k) * Real.Gamma (k - α) ∧
    (c * Δt * a ^ k) * (β / a) ^ (α - k) * Real.Gamma (k - α) =
      (c * Δt * a ^ (2 * (k : ℝ) - α)) * β ^ (α - k) * Real.Gamma (k - α) := by
  intro a; have ha0 : 0 < a := Real.exp_pos _
  refine ⟨?_, ?_⟩
  · rw [ctsLaw_map_const_mul hα0 hα1 (div_pos hβ ha0) (mul_nonneg hc hΔt) ha0,
      cumulant_id_ctsLaw hα1 (div_pos (div_pos hβ ha0) ha0)
        (mul_nonneg (mul_nonneg hc hΔt) (Real.rpow_nonneg ha0.le α)) hk,
      div_eq_mul_inv (β / a) a, Real.mul_rpow (div_pos hβ ha0).le (inv_pos.mpr ha0).le,
      Real.inv_rpow ha0.le, ← Real.rpow_neg ha0.le]
    congr 1
    calc c * Δt * a ^ α * ((β / a) ^ (α - (k : ℝ)) * a ^ (-(α - (k : ℝ))))
        = (c * Δt * (a ^ α * a ^ (-(α - (k : ℝ))))) * (β / a) ^ (α - (k : ℝ)) := by ring
      _ = (c * Δt * a ^ k) * (β / a) ^ (α - k) := by
          rw [← Real.rpow_add ha0, show α + -(α - (k : ℝ)) = (k : ℝ) by ring, Real.rpow_natCast]
  · rw [div_eq_mul_inv β a, Real.mul_rpow hβ.le (inv_pos.mpr ha0).le,
      Real.inv_rpow ha0.le, ← Real.rpow_neg ha0.le, ← Real.rpow_natCast a k]
    congr 1
    calc c * Δt * a ^ (k : ℝ) * (β ^ (α - (k : ℝ)) * a ^ (-(α - (k : ℝ))))
        = (c * Δt * (a ^ (k : ℝ) * a ^ (-(α - (k : ℝ))))) * β ^ (α - (k : ℝ)) := by ring
      _ = (c * Δt * a ^ (2 * (k : ℝ) - α)) * β ^ (α - (k : ℝ)) := by
          rw [← Real.rpow_add ha0, show (k : ℝ) + -(α - (k : ℝ)) = 2 * (k : ℝ) - α by ring]

/-- Cumulants of the unscaled-rate Approximation 2 law $e^{-b \Delta t} L(\Delta t)$ with
$L(\Delta t) \sim \mathcal{CTS}(\alpha, \beta, c \Delta t)$ (`Section 7.2`). -/
theorem cumulant_id_approx2_unscaledRate {b c α β Δt : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hβ : 0 < β) (hc : 0 ≤ c) (hΔt : 0 ≤ Δt) {k : ℕ} (hk : 1 ≤ k) :
    let a := Real.exp (-b * Δt)
    cumulant id k ((ctsLaw α β (c * Δt)).map (a * ·)) =
      (c * Δt * a ^ k) * β ^ (α - k) * Real.Gamma (k - α) := by
  intro a; have ha0 : 0 < a := Real.exp_pos _
  rw [ctsLaw_map_const_mul hα0 hα1 hβ (mul_nonneg hc hΔt) ha0,
    cumulant_id_ctsLaw hα1 (div_pos hβ ha0)
      (mul_nonneg (mul_nonneg hc hΔt) (Real.rpow_nonneg ha0.le α)) hk,
    div_eq_mul_inv β a, Real.mul_rpow hβ.le (inv_pos.mpr ha0).le,
    Real.inv_rpow ha0.le, ← Real.rpow_neg ha0.le]
  congr 1
  calc c * Δt * a ^ α * (β ^ (α - (k : ℝ)) * a ^ (-(α - (k : ℝ))))
      = (c * Δt * (a ^ α * a ^ (-(α - (k : ℝ))))) * β ^ (α - (k : ℝ)) := by ring
    _ = (c * Δt * a ^ k) * β ^ (α - k) := by
        rw [← Real.rpow_add ha0, show α + -(α - (k : ℝ)) = (k : ℝ) by ring, Real.rpow_natCast]

private lemma sqrt_five_pi_div_seven_bounds :
    (149799 / 100000 : ℝ) < Real.sqrt (5 * Real.pi / 7) ∧
      Real.sqrt (5 * Real.pi / 7) < 149800 / 100000 :=
  ⟨(Real.lt_sqrt (by norm_num)).mpr (by linarith [Real.pi_gt_d6]),
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith [Real.pi_lt_d6])⟩

private lemma exp_neg_bounds_unit {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {n : ℕ} (hn : 0 < n) :
    ((∑ m ∈ Finset.range n, x ^ m / m.factorial) + x ^ n * (n + 1) / (n.factorial * n))⁻¹ ≤
        Real.exp (-x) ∧
      Real.exp (-x) ≤ (∑ m ∈ Finset.range n, x ^ m / m.factorial)⁻¹ := by
  have hs_pos : 0 < ∑ m ∈ Finset.range n, x ^ m / m.factorial := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [Finset.sum_range_succ']
    have hrest : 0 ≤ ∑ m ∈ Finset.range k, x ^ (m + 1) / (m + 1).factorial :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_self one_ne_zero]; linarith
  rw [Real.exp_neg]
  exact ⟨inv_anti₀ (Real.exp_pos x) (Real.exp_bound' hx0 hx1 hn),
    inv_anti₀ hs_pos (Real.sum_le_exp_of_nonneg hx0 n)⟩

private lemma exp_neg_two_73_bounds :
    (972974 / 1000000 : ℝ) < Real.exp (-(2 / 73 : ℝ)) ∧
      Real.exp (-(2 / 73 : ℝ)) < 972975 / 1000000 := by
  obtain ⟨h1, h2⟩ := exp_neg_bounds_unit (x := 2 / 73) (by norm_num) (by norm_num) (n := 5)
    (by decide)
  norm_num [Finset.sum_range_succ] at h1 h2; exact ⟨by linarith, by linarith⟩

private lemma exp_neg_60_73_bounds :
    (43958 / 100000 : ℝ) < Real.exp (-(60 / 73 : ℝ)) ∧
      Real.exp (-(60 / 73 : ℝ)) < 43960 / 100000 := by
  obtain ⟨h1, h2⟩ := exp_neg_bounds_unit (x := 60 / 73) (by norm_num) (by norm_num) (n := 7)
    (by decide)
  norm_num [Finset.sum_range_succ] at h1 h2; exact ⟨by linarith, by linarith⟩

private lemma gamma_half_div_rpow_eq :
    (1.4 : ℝ) ^ (-(0.5 : ℝ)) * Real.Gamma (0.5 : ℝ) = Real.sqrt (5 * Real.pi / 7) := by
  rw [show (0.5 : ℝ) = 1 / 2 by norm_num, Real.Gamma_one_half_eq, Real.rpow_neg (by norm_num),
    ← Real.inv_rpow (by norm_num), show (1.4 : ℝ)⁻¹ = 5 / 7 by norm_num, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_mul (by norm_num), show (5 / 7 : ℝ) * Real.pi = 5 * Real.pi / 7 by ring]

/-- **Erratum 7.2b (`Section 7.2` Approximation 2 vs `Tables/ou_cts_30_365.tex`)**: at
$(T, b, c, \beta, \alpha, \Delta t) = (1, 10, 0.8, 1.4, 0.5, 30/365)$, the unscaled-rate
Approximation 2 relative errors for $k = 1, 2, 3, 4$ lie in $(35.5\%, 35.6\%)$, $(60.6\%, 60.7\%)$,
$(77.1\%, 77.2\%)$, $(87.2\%, 87.3\%)$ (matching `Tables/ou_cts_30_365.tex`), whereas the printed
double-scaled rate $\beta/a$ gives `100 * κ₁ < 2.88` (vs table `4.34`) and strictly differs from
the unscaled-rate cumulant. -/
theorem approx2_doubleScaled_cumulant_ne_table :
    let a := Real.exp (-10 * (30 / 365 : ℝ))
    let trueK := fun k : ℕ ↦ cumulant id k
      (ouTransitionMeasure (ouCtsInnovationMeasure 1 10 0.5 1.4 0.8 (30 / 365)) 10 (30 / 365) 0)
    let appUnscaled := fun k : ℕ ↦ cumulant id k ((ctsLaw 0.5 1.4 (0.8 * (30 / 365))).map (a * ·))
    let appDouble := fun k : ℕ ↦
      cumulant id k ((ctsLaw 0.5 (1.4 / a) (0.8 * (30 / 365))).map (a * ·))
    appDouble 1 ≠ appUnscaled 1 ∧
      100 * appDouble 1 < 2.88 ∧
      (0.355 < (trueK 1 - appUnscaled 1) / trueK 1 ∧
        (trueK 1 - appUnscaled 1) / trueK 1 < 0.356) ∧
      (0.606 < (trueK 2 - appUnscaled 2) / trueK 2 ∧
        (trueK 2 - appUnscaled 2) / trueK 2 < 0.607) ∧
      (0.771 < (trueK 3 - appUnscaled 3) / trueK 3 ∧
        (trueK 3 - appUnscaled 3) / trueK 3 < 0.772) ∧
      (0.872 < (trueK 4 - appUnscaled 4) / trueK 4 ∧
        (trueK 4 - appUnscaled 4) / trueK 4 < 0.873) := by
  intro a trueK appUnscaled appDouble
  have ha_eq : a = Real.exp (-(60 / 73 : ℝ)) := by dsimp [a]; congr 1; norm_num
  obtain ⟨ha_lo, ha_hi⟩ := ha_eq ▸ exp_neg_60_73_bounds
  obtain ⟨_, hsq_hi⟩ := sqrt_five_pi_div_seven_bounds; have ha0 : 0 < a := by linarith
  have ha_half_lt : a ^ (1.5 : ℝ) < (0.6631 : ℝ) ^ 3 := by
    have hrp : a ^ (1 / 2 : ℝ) < 0.6631 := by
      rw [← Real.sqrt_eq_rpow]; exact (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
    rw [show a ^ (1.5 : ℝ) = (a ^ (1 / 2 : ℝ)) ^ 3 by
      rw [← Real.rpow_natCast (a ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul ha0.le]; norm_num]
    exact pow_lt_pow_left₀ hrp (Real.rpow_nonneg ha0.le _) (by norm_num)
  have hd1 : appDouble 1 = (0.8 * (30 / 365 : ℝ) * a ^ (1.5 : ℝ)) *
      Real.sqrt (5 * Real.pi / 7) := by
    have h := cumulant_id_approx2_doubleScaled (b := 10) (c := 0.8) (α := 0.5) (β := 1.4)
      (Δt := 30 / 365) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (k := 1) le_rfl
    dsimp [appDouble]; rw [h.1, h.2, mul_assoc, Nat.cast_one,
      show (2 * (1 : ℝ) - 0.5) = 1.5 by norm_num, show (0.5 : ℝ) - 1 = -0.5 by norm_num,
      show (1 : ℝ) - 0.5 = 0.5 by norm_num, gamma_half_div_rpow_eq]
  have hu_k : ∀ k : ℕ, 1 ≤ k → appUnscaled k =
      (0.8 * (30 / 365 : ℝ) * a ^ k) * (1.4 : ℝ) ^ (0.5 - (k : ℝ)) * Real.Gamma ((k : ℝ) - 0.5) :=
    fun _ hk ↦ cumulant_id_approx2_unscaledRate (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hk
  have ht_k : ∀ k : ℕ, 1 ≤ k → trueK k =
      (0.8 * (1 - a ^ k) / (10 * (k : ℝ))) * (1.4 : ℝ) ^ (0.5 - (k : ℝ)) *
        Real.Gamma ((k : ℝ) - 0.5) := fun k hk ↦ by
    dsimp [trueK]
    rw [cumulant_id_ouCtsTransition (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) 0 hk,
      show (if k = 1 then 0 * Real.exp (-10 * (30 / 365 : ℝ)) else 0) = 0 by simp, zero_add,
      show Real.exp (-(k : ℝ) * 10 * (30 / 365 : ℝ)) = a ^ k by
        dsimp [a]; rw [← Real.exp_nat_mul]; congr 1; ring,
      show (1.4 : ℝ) ^ (0.5 - (k : ℝ)) = 1 / (1.4 : ℝ) ^ ((k : ℝ) - 0.5) by
        rw [show (0.5 : ℝ) - k = -((k : ℝ) - 0.5) by ring, Real.rpow_neg (by norm_num), one_div],
      one_mul]
    field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1.4) ((k : ℝ) - 0.5)).ne']
  have hrel : ∀ k : ℕ, 1 ≤ k →
      (trueK k - appUnscaled k) / trueK k = 1 - (k : ℝ) * (60 / 73 : ℝ) * a ^ k / (1 - a ^ k) :=
    fun k hk ↦ by
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hsub_pos : 0 < 1 - a ^ k :=
        sub_pos.mpr (pow_lt_one₀ ha0.le (by linarith) (Nat.pos_iff_ne_zero.mp hk))
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hΓk : 0 < Real.Gamma ((k : ℝ) - 0.5) := Real.Gamma_pos_of_pos (by linarith)
      have hβk : 0 < (1.4 : ℝ) ^ (0.5 - (k : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
      rw [ht_k k hk, hu_k k hk]
      field_simp [hk_pos.ne', hsub_pos.ne', hΓk.ne', hβk.ne']; ring
  have hne : appDouble 1 ≠ appUnscaled 1 := by
    have hu1 : appUnscaled 1 = (0.8 * (30 / 365 : ℝ) * a) * Real.sqrt (5 * Real.pi / 7) := by
      rw [hu_k 1 le_rfl, Nat.cast_one, pow_one, mul_assoc, show (0.5 : ℝ) - 1 = -0.5 by norm_num,
        show (1 : ℝ) - 0.5 = 0.5 by norm_num, gamma_half_div_rpow_eq]
    rw [hd1, hu1]
    have h15 : a ^ (1.5 : ℝ) < a := by
      conv_rhs => rw [← Real.rpow_one a]
      exact Real.rpow_lt_rpow_of_exponent_gt ha0 (by linarith) (by norm_num)
    exact ne_of_lt (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h15 (by norm_num))
      (Real.sqrt_pos.mpr (by positivity)))
  have hd1_bd : 100 * appDouble 1 < 2.88 := by
    rw [hd1]; have hp1 : 0 ≤ a ^ (1.5 : ℝ) := Real.rpow_nonneg ha0.le _
    calc 100 * (0.8 * (30 / 365 : ℝ) * a ^ (1.5 : ℝ) * Real.sqrt (5 * Real.pi / 7))
        < 100 * (0.8 * (30 / 365 : ℝ) * (0.6631 : ℝ) ^ 3 * (149800 / 100000)) := by gcongr
      _ < 2.88 := by norm_num
  have hrat : ∀ (k : ℕ), 1 ≤ k →
      1 - (k : ℝ) * (60 / 73 : ℝ) * (43960 / 100000) ^ k / (1 - (43960 / 100000) ^ k) <
        (trueK k - appUnscaled k) / trueK k ∧
      (trueK k - appUnscaled k) / trueK k <
        1 - (k : ℝ) * (60 / 73 : ℝ) * (43958 / 100000) ^ k / (1 - (43958 / 100000) ^ k) := by
    intro k hk; rw [hrel k hk]; have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have h1 : (43958 / 100000 : ℝ) ^ k < a ^ k :=
      pow_lt_pow_left₀ ha_lo (by norm_num) (Nat.pos_iff_ne_zero.mp hk)
    have h2 : a ^ k < (43960 / 100000 : ℝ) ^ k :=
      pow_lt_pow_left₀ ha_hi ha0.le (Nat.pos_iff_ne_zero.mp hk)
    have hhi : (43960 / 100000 : ℝ) ^ k < 1 :=
      pow_lt_one₀ (by norm_num) (by norm_num) (Nat.pos_iff_ne_zero.mp hk)
    have hq1 : (k : ℝ) * (60 / 73 : ℝ) * (43958 / 100000) ^ k / (1 - (43958 / 100000) ^ k) <
        (k : ℝ) * (60 / 73 : ℝ) * a ^ k / (1 - a ^ k) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith [mul_pos hk_pos (by norm_num : (0 : ℝ) < 60 / 73)]
    have hq2 : (k : ℝ) * (60 / 73 : ℝ) * a ^ k / (1 - a ^ k) <
        (k : ℝ) * (60 / 73 : ℝ) * (43960 / 100000) ^ k / (1 - (43960 / 100000) ^ k) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith [mul_pos hk_pos (by norm_num : (0 : ℝ) < 60 / 73)]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨r1l, r1h⟩ := hrat 1 le_rfl; obtain ⟨r2l, r2h⟩ := hrat 2 (by norm_num)
  obtain ⟨r3l, r3h⟩ := hrat 3 (by norm_num); obtain ⟨r4l, r4h⟩ := hrat 4 (by norm_num)
  norm_num at r1l r1h r2l r2h r3l r3h r4l r4h
  exact ⟨hne, hd1_bd, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma ouCts_ig_cumulant_closed_form {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    let μ := ouTransitionMeasure (ouCtsInnovationMeasure 1 10 0.5 1.4 0.8 Δt) 10 Δt 0
    let a := Real.exp (-10 * Δt)
    cumulant id 1 μ = (2 / 25) * Real.sqrt (5 * Real.pi / 7) * (1 - a ^ 1) ∧
      cumulant id 2 μ = (1 / 70) * Real.sqrt (5 * Real.pi / 7) * (1 - a ^ 2) ∧
      cumulant id 3 μ = (1 / 98) * Real.sqrt (5 * Real.pi / 7) * (1 - a ^ 3) ∧
      cumulant id 4 μ = (75 / 5488) * Real.sqrt (5 * Real.pi / 7) * (1 - a ^ 4) := by
  intro μ a
  have hc_k : ∀ k : ℕ, 1 ≤ k → cumulant id k μ =
      (0.8 / (10 * (k : ℝ))) * (1.4 : ℝ) ^ (0.5 - (k : ℝ)) * Real.Gamma ((k : ℝ) - 0.5) *
        (1 - a ^ k) := fun k hk ↦ by
    dsimp [μ]
    rw [cumulant_id_ouCtsTransition (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hΔt 0 hk, show (if k = 1 then 0 * Real.exp (-10 * Δt) else 0) = 0 by simp,
      zero_add, show Real.exp (-(k : ℝ) * 10 * Δt) = a ^ k by
        dsimp [a]; rw [← Real.exp_nat_mul]; congr 1; ring,
      show (1.4 : ℝ) ^ (0.5 - (k : ℝ)) = 1 / (1.4 : ℝ) ^ ((k : ℝ) - 0.5) by
        rw [show (0.5 : ℝ) - k = -((k : ℝ) - 0.5) by ring, Real.rpow_neg (by norm_num), one_div],
      one_mul]
    field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1.4) ((k : ℝ) - 0.5)).ne']
  have hpow : ∀ m : ℕ, (1.4 : ℝ) ^ ((0.5 : ℝ) - ((m + 1 : ℕ) : ℝ)) =
      (5 / 7 : ℝ) ^ m * (1.4 : ℝ) ^ (-(0.5 : ℝ)) := fun m ↦ by
    rw [show (0.5 : ℝ) - ((m + 1 : ℕ) : ℝ) = -(m : ℝ) + -(0.5 : ℝ) by push_cast; ring,
      Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow,
      show (1.4 : ℝ)⁻¹ = 5 / 7 by norm_num]
  have g1 : Real.Gamma (1.5 : ℝ) = (1 / 2) * Real.Gamma 0.5 := by
    rw [show (1.5 : ℝ) = 0.5 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]; ring
  have g2 : Real.Gamma (2.5 : ℝ) = (3 / 4) * Real.Gamma 0.5 := by
    rw [show (2.5 : ℝ) = 1.5 + 1 by norm_num, Real.Gamma_add_one (by norm_num), g1]; ring
  have g3 : Real.Gamma (3.5 : ℝ) = (15 / 8) * Real.Gamma 0.5 := by
    rw [show (3.5 : ℝ) = 2.5 + 1 by norm_num, Real.Gamma_add_one (by norm_num), g2]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hc_k 1 le_rfl, Nat.cast_one, show (0.5 : ℝ) - 1 = -0.5 by norm_num,
      show (1 : ℝ) - 0.5 = 0.5 by norm_num, mul_assoc (0.8 / _), gamma_half_div_rpow_eq]; ring
  · rw [hc_k 2 (by norm_num), show ((2 : ℕ) : ℝ) = ((1 + 1 : ℕ) : ℝ) by norm_num, hpow 1,
      show (((1 + 1 : ℕ) : ℝ)) = 2 by norm_num, show (2 : ℝ) - 0.5 = 1.5 by norm_num, g1]
    linear_combination (1 / 70 : ℝ) * (1 - a ^ 2) * gamma_half_div_rpow_eq
  · rw [hc_k 3 (by norm_num), show ((3 : ℕ) : ℝ) = ((2 + 1 : ℕ) : ℝ) by norm_num, hpow 2,
      show (((2 + 1 : ℕ) : ℝ)) = 3 by norm_num, show (3 : ℝ) - 0.5 = 2.5 by norm_num, g2]
    linear_combination (1 / 98 : ℝ) * (1 - a ^ 3) * gamma_half_div_rpow_eq
  · rw [hc_k 4 (by norm_num), show ((4 : ℕ) : ℝ) = ((3 + 1 : ℕ) : ℝ) by norm_num, hpow 3,
      show (((3 + 1 : ℕ) : ℝ)) = 4 by norm_num, show (4 : ℝ) - 0.5 = 3.5 by norm_num, g3]
    linear_combination (75 / 5488 : ℝ) * (1 - a ^ 4) * gamma_half_div_rpow_eq

private lemma ig_scaled_abs_lt {scale c target a alo ahi : ℝ} (hs : 0 < scale) (hc : 0 < c)
    (halo0 : 0 < alo) (halo : alo < a) (hahi : a < ahi) (hahi1 : ahi < 1) {k : ℕ} (hk : 1 ≤ k)
    (hlo : target - 0.005 < scale * (c * (149799 / 100000) * (1 - ahi ^ k)))
    (hhi : scale * (c * (149800 / 100000) * (1 - alo ^ k)) < target + 0.005) :
    |scale * (c * Real.sqrt (5 * Real.pi / 7) * (1 - a ^ k)) - target| < 0.005 := by
  obtain ⟨hsq_lo, hsq_hi⟩ := sqrt_five_pi_div_seven_bounds
  have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
  have h1 : alo ^ k < a ^ k := pow_lt_pow_left₀ halo halo0.le hk0
  have h2 : a ^ k < ahi ^ k := pow_lt_pow_left₀ hahi (halo0.trans halo).le hk0
  have h3 : 0 < 1 - ahi ^ k := sub_pos.mpr (pow_lt_one₀ (by linarith) hahi1 hk0)
  have hlow : scale * (c * (149799 / 100000) * (1 - ahi ^ k)) <
      scale * (c * Real.sqrt (5 * Real.pi / 7) * (1 - a ^ k)) := by gcongr
  have hhigh : scale * (c * Real.sqrt (5 * Real.pi / 7) * (1 - a ^ k)) <
      scale * (c * (149800 / 100000) * (1 - alo ^ k)) := by
    have : 0 ≤ 1 - a ^ k := by linarith
    gcongr
  exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩

/-- **Benchmark verification (`Tables/ou_cts_1_365.tex`, $\alpha = 0.5$)**:
$1000 \, c_{X, k}(0, 1/365)$ rounds to $(3.24, 1.14, 1.21, 2.12)$ within $< 0.005$. -/
theorem benchmark_ou_cts_1_365_ig :
    let μ := ouTransitionMeasure (ouCtsInnovationMeasure 1 10 0.5 1.4 0.8 (1 / 365)) 10 (1 / 365) 0
    |1000 * cumulant id 1 μ - 3.24| < 0.005 ∧
      |1000 * cumulant id 2 μ - 1.14| < 0.005 ∧
      |1000 * cumulant id 3 μ - 1.21| < 0.005 ∧
      |1000 * cumulant id 4 μ - 2.12| < 0.005 := by
  intro μ
  obtain ⟨c1, c2, c3, c4⟩ := ouCts_ig_cumulant_closed_form (Δt := 1 / 365) (by norm_num)
  have ha_eq : Real.exp (-10 * (1 / 365 : ℝ)) = Real.exp (-(2 / 73 : ℝ)) := by congr 1; norm_num
  obtain ⟨hlo, hhi⟩ := ha_eq ▸ exp_neg_two_73_bounds; rw [c1, c2, c3, c4]
  exact ⟨ig_scaled_abs_lt (by norm_num) (by norm_num) (by norm_num) hlo hhi (by norm_num) le_rfl
      (by norm_num) (by norm_num),
    ig_scaled_abs_lt (by norm_num) (by norm_num) (by norm_num) hlo hhi (by norm_num) (by decide)
      (by norm_num) (by norm_num),
    ig_scaled_abs_lt (by norm_num) (by norm_num) (by norm_num) hlo hhi (by norm_num) (by decide)
      (by norm_num) (by norm_num),
    ig_scaled_abs_lt (by norm_num) (by norm_num) (by norm_num) hlo hhi (by norm_num) (by decide)
      (by norm_num) (by norm_num)⟩

/-- **Benchmark verification (`Tables/ou_cts_30_365.tex`, $\alpha = 0.5$)**:
$100 \, c_{X, k}(0, 30/365)$ rounds to $(6.72, 1.73, 1.40, 1.97)$ within $< 0.005$. -/
theorem benchmark_ou_cts_30_365_ig :
    let μ := ouTransitionMeasure
      (ouCtsInnovationMeasure 1 10 0.5 1.4 0.8 (30 / 365)) 10 (30 / 365) 0
    |100 * cumulant id 1 μ - 6.72| < 0.005 ∧
      |100 * cumulant id 2 μ - 1.73| < 0.005 ∧
      |100 * cumulant id 3 μ - 1.40| < 0.005 ∧
      |100 * cumulant id 4 μ - 1.97| < 0.005 := by
  intro μ
  obtain ⟨c1, c2, c3, c4⟩ := ouCts_ig_cumulant_closed_form (Δt := 30 / 365) (by norm_num)
  have ha_eq : Real.exp (-10 * (30 / 365 : ℝ)) = Real.exp (-(60 / 73 : ℝ)) := by congr 1; norm_num
  obtain ⟨hlo, hhi⟩ := ha_eq ▸ exp_neg_60_73_bounds; rw [c1, c2, c3, c4]
  exact ⟨ig_scaled_abs_lt (by norm_num) (by norm_num) (by norm_num) hlo hhi (by norm_num) le_rfl
      (by norm_num) (by norm_num),
    ig_scaled_abs_lt (by norm_num) (by norm_num) (by norm_num) hlo hhi (by norm_num) (by decide)
      (by norm_num) (by norm_num),
    ig_scaled_abs_lt (by norm_num) (by norm_num) (by norm_num) hlo hhi (by norm_num) (by decide)
      (by norm_num) (by norm_num),
    ig_scaled_abs_lt (by norm_num) (by norm_num) (by norm_num) hlo hhi (by norm_num) (by decide)
      (by norm_num) (by norm_num)⟩

/-- **Small-$\Delta t$ second-order asymptotic** (`Section 7.2`, line 1659):
$\Lambda_{e^{-b \Delta t}} = \frac{c \Gamma(1 - \alpha) b \beta^\alpha}{2 T} (\Delta t)^2
  + o((\Delta t)^2)$ as $\Delta t \to 0^+$. -/
theorem tendsto_ouCtsRemIntensity_div_sq {T b c α β : ℝ} (hT : T ≠ 0) (hb : b ≠ 0) (hα0 : α ≠ 0) :
    Tendsto (fun dt ↦ ouCtsRemIntensity T b c α β (Real.exp (-b * dt)) / dt ^ 2) (𝓝[>] 0)
      (𝓝 (c * Real.Gamma (1 - α) * b * β ^ α / (2 * T))) := by
  have hz_0 : Tendsto (fun dt : ℝ ↦ -(α * b * dt)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((by fun_prop : Continuous fun dt : ℝ ↦ -(α * b * dt)).continuousWithinAt
      (s := Ioi 0) (x := (0 : ℝ))).tendsto
  have hz_tend : Tendsto (fun dt : ℝ ↦ -(α * b * dt)) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz_0, by
      filter_upwards [self_mem_nhdsWithin] with dt (hdt : 0 < dt)
      exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hα0 hb) hdt.ne')⟩
  have hexp_lim : Tendsto (fun dt : ℝ ↦ Real.exp (-b * dt) ^ α) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun dt : ℝ ↦ Real.exp (-(α * b * dt))) (𝓝[>] 0) (𝓝 1) := by
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hz_0
    refine h1.congr' (Eventually.of_forall fun dt ↦ ?_)
    dsimp only; rw [← Real.exp_mul]; congr 1; ring
  have hcomb := ((tendsto_const_nhds (x := c * β ^ α * Real.Gamma (1 - α) * b / T)).div hexp_lim
    one_ne_zero).mul (tendsto_one_sub_exp_add_mul_exp_div_sq.comp hz_tend)
  rw [show (c * β ^ α * Real.Gamma (1 - α) * b / T / 1) * (1 / 2) =
      c * Real.Gamma (1 - α) * b * β ^ α / (2 * T) by field_simp [hT]] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with dt (hdt : 0 < dt)
  dsimp only [Function.comp_apply, Pi.div_apply]
  have hexp_α : Real.exp (-b * dt) ^ α = Real.exp (-(α * b * dt)) := by
    rw [← Real.exp_mul]; congr 1; ring
  rw [ouCtsRemIntensity_def, hexp_α, Real.log_exp]
  field_simp [hT, hb, hα0, hdt.ne', (Real.exp_pos (-(α * b * dt))).ne']

/-- Little-$o$ form of the small-$\Delta t$ intensity expansion (`Section 7.2`, line 1659). -/
theorem ouCtsRemIntensity_sub_littleO_sq {T b c α β : ℝ} (hT : T ≠ 0) (hb : b ≠ 0) (hα0 : α ≠ 0) :
    (fun dt ↦ ouCtsRemIntensity T b c α β (Real.exp (-b * dt)) -
        (c * Real.Gamma (1 - α) * b * β ^ α / (2 * T)) * dt ^ 2) =o[𝓝[>] 0]
      fun dt ↦ dt ^ 2 := by
  rw [isLittleO_iff_tendsto' (by
    filter_upwards [self_mem_nhdsWithin] with dt (hdt : 0 < dt) h0
    exact absurd (sq_eq_zero_iff.mp h0) hdt.ne')]
  have hsub := (tendsto_ouCtsRemIntensity_div_sq (c := c) (β := β) hT hb hα0).sub
    (tendsto_const_nhds (x := c * Real.Gamma (1 - α) * b * β ^ α / (2 * T)))
  rw [sub_self] at hsub
  refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with dt (hdt : 0 < dt)
  field_simp [hdt.ne']

end CumulantsAndBenchmarks

end Papers.arxiv_2011_09147

end
