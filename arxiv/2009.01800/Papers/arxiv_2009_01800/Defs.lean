module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Daneshi, A. Nezakati, S. Tahmasebi, M.
   Longobardi, "Inaccuracy measures for concomitants of GOS in Morgenstern family",
   arXiv:2009.01800 (v1), https://arxiv.org/abs/2009.01800. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Dependence.Copula.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Data.Fin.Tuple.OrderStatistic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Core Definitions for Concomitants of Generalized Order Statistics in the Morgenstern Family

This module defines the generalized order statistic (GOS) parameter $\gamma_r$ and scaling
constant $C^*(r, n, m, k)$, the Morgenstern (Farlie-Gumbel-Morgenstern) bivariate distribution
and concomitant densities and distribution functions, and the auxiliary quantile and empirical
cumulative past inaccuracy (CPI) functionals studied in Daneshi, Nezakati, Tahmasebi, and
Longobardi (arXiv:2009.01800v1).

All proofs rely solely on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2009_01800

open Filter MeasureTheory Set Topology
open scoped BigOperators

/-! ### Generalized order statistic parameters and $C^*(r, n, m, k)$ -/

/-- The $r$-th generalized order statistic parameter $\gamma_r = k + (n - r)(m + 1)$. -/
def gosGamma (n : ℕ) (m k : ℝ) (r : ℕ) : ℝ :=
  k + ((n : ℝ) - (r : ℝ)) * (m + 1)

/-- Function-level unfolding of `gosGamma`. -/
theorem gosGamma_def (n : ℕ) (m k : ℝ) :
    gosGamma n m k = fun r : ℕ ↦ k + ((n : ℝ) - (r : ℝ)) * (m + 1) :=
  (rfl)

/-- Pointwise evaluation of `gosGamma`. -/
@[simp]
theorem gosGamma_apply (n : ℕ) (m k : ℝ) (r : ℕ) :
    gosGamma n m k r = k + ((n : ℝ) - (r : ℝ)) * (m + 1) :=
  (rfl)

/-- Specialization of $\gamma_r$ to ordinary order statistics ($m = 0, k = 1$). -/
theorem gosGamma_orderStat (n r : ℕ) :
    gosGamma n 0 1 r = (n : ℝ) - (r : ℝ) + 1 := by
  simp [gosGamma]
  ring

/-- Specialization of $\gamma_r$ to upper record values ($m = -1, k = 1$). -/
theorem gosGamma_record (n r : ℕ) :
    gosGamma n (-1) 1 r = 1 := by
  simp [gosGamma]

/-- The GOS concomitant constant
$C^*(r, n, m, k) = \frac{2 \prod_{j=1}^r \gamma_j}{\prod_{j=1}^r (\gamma_j + 1)} - 1$. -/
noncomputable def gosCStar (r n : ℕ) (m k : ℝ) : ℝ :=
  2 * (∏ j ∈ Finset.Icc 1 r, gosGamma n m k j) /
      (∏ j ∈ Finset.Icc 1 r, (gosGamma n m k j + 1)) - 1

/-- Definitional unfolding of `gosCStar`. -/
theorem gosCStar_def (r n : ℕ) (m k : ℝ) :
    gosCStar r n m k =
      2 * (∏ j ∈ Finset.Icc 1 r, gosGamma n m k j) /
        (∏ j ∈ Finset.Icc 1 r, (gosGamma n m k j + 1)) - 1 :=
  (rfl)

private lemma prod_gosGamma_lt_prod_add_one {r n : ℕ} {m k : ℝ} (hr : 1 ≤ r)
    (hγ : ∀ j ∈ Finset.Icc 1 r, 0 < gosGamma n m k j) :
    (∏ j ∈ Finset.Icc 1 r, gosGamma n m k j) <
      ∏ j ∈ Finset.Icc 1 r, (gosGamma n m k j + 1) :=
  Finset.prod_lt_prod₀ hγ (fun j hj ↦ by linarith [hγ j hj])
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hr⟩, by linarith⟩

/-- Whenever $r \ge 1$ and $\gamma_j > 0$ for $1 \le j \le r$, $C^*(r, n, m, k) \in (-1, 1)$. -/
theorem gosCStar_mem_Ioo {r n : ℕ} {m k : ℝ} (hr : 1 ≤ r)
    (hγ : ∀ j ∈ Finset.Icc 1 r, 0 < gosGamma n m k j) :
    gosCStar r n m k ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [gosCStar_def, Set.mem_Ioo]
  have hnum : 0 < ∏ j ∈ Finset.Icc 1 r, gosGamma n m k j :=
    Finset.prod_pos hγ
  have hden : 0 < ∏ j ∈ Finset.Icc 1 r, (gosGamma n m k j + 1) :=
    Finset.prod_pos fun j hj ↦ by linarith [hγ j hj]
  have hlt :
      (∏ j ∈ Finset.Icc 1 r, gosGamma n m k j) <
        ∏ j ∈ Finset.Icc 1 r, (gosGamma n m k j + 1) :=
    prod_gosGamma_lt_prod_add_one hr hγ
  constructor
  · have hpos : 0 < 2 * (∏ j ∈ Finset.Icc 1 r, gosGamma n m k j) /
        (∏ j ∈ Finset.Icc 1 r, (gosGamma n m k j + 1)) :=
      div_pos (mul_pos zero_lt_two hnum) hden
    linarith
  · have hlt2 : 2 * (∏ j ∈ Finset.Icc 1 r, gosGamma n m k j) /
        (∏ j ∈ Finset.Icc 1 r, (gosGamma n m k j + 1)) < 2 := by
      rw [div_lt_iff₀ hden]
      linarith
    linarith

/-- Whenever $r \ge 1$ and $\gamma_j > 0$ for $1 \le j \le r$, $|C^*(r, n, m, k)| < 1$. -/
theorem abs_gosCStar_lt_one {r n : ℕ} {m k : ℝ} (hr : 1 ≤ r)
    (hγ : ∀ j ∈ Finset.Icc 1 r, 0 < gosGamma n m k j) :
    |gosCStar r n m k| < 1 :=
  abs_lt.mpr (gosCStar_mem_Ioo hr hγ)

private lemma prod_orderStat_ratio :
    ∀ r n : ℕ, r ≤ n →
      (∏ j ∈ Finset.Icc 1 r, ((n : ℝ) - (j : ℝ) + 1)) =
        (((n : ℝ) - (r : ℝ) + 1) / ((n : ℝ) + 1)) *
          ∏ j ∈ Finset.Icc 1 r, ((n : ℝ) - (j : ℝ) + 2) := by
  intro r
  induction r with
  | zero =>
    intro n _
    have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
    simp [div_self hpos]
  | succ r ih =>
    intro n hrn
    have hrn' : r ≤ n := Nat.le_of_succ_le hrn
    have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : r + 1 ∉ Finset.Icc 1 r := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.prod_insert hnotmem, Finset.prod_insert hnotmem, ih n hrn']
    push_cast
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hnr : (n : ℝ) - (r : ℝ) + 1 ≠ 0 := by
      have : (r : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hrn'
      linarith
    field_simp [hn1, hnr]
    ring

/-- Closed form of $C^*(r, n, 0, 1)$ for ordinary order statistics ($m = 0, k = 1$). -/
theorem gosCStar_orderStat {r n : ℕ} (hrn : r ≤ n) :
    gosCStar r n 0 1 = ((n : ℝ) - 2 * (r : ℝ) + 1) / ((n : ℝ) + 1) := by
  rw [gosCStar_def]
  have hnum : (∏ j ∈ Finset.Icc 1 r, gosGamma n 0 1 j) =
      ∏ j ∈ Finset.Icc 1 r, ((n : ℝ) - (j : ℝ) + 1) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact gosGamma_orderStat n j
  have hden_eq : (∏ j ∈ Finset.Icc 1 r, (gosGamma n 0 1 j + 1)) =
      ∏ j ∈ Finset.Icc 1 r, ((n : ℝ) - (j : ℝ) + 2) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [gosGamma_orderStat]
    ring
  rw [hnum, hden_eq, prod_orderStat_ratio r n hrn]
  have hden_pos : 0 < ∏ j ∈ Finset.Icc 1 r, ((n : ℝ) - (j : ℝ) + 2) := by
    refine Finset.prod_pos fun j hj ↦ ?_
    have hjr : j ≤ r := (Finset.mem_Icc.mp hj).2
    have hjn : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans hjr hrn)
    linarith
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hden_ne : (∏ j ∈ Finset.Icc 1 r, ((n : ℝ) - (j : ℝ) + 2)) ≠ 0 := ne_of_gt hden_pos
  field_simp [hn1, hden_ne]
  ring

/-- Closed form of $C^*(r, n, -1, 1)$ for upper record values ($m = -1, k = 1$). -/
theorem gosCStar_record {r : ℕ} (n : ℕ) (hr : 1 ≤ r) :
    gosCStar r n (-1) 1 = (2 : ℝ) ^ (1 - (r : ℤ)) - 1 := by
  rw [gosCStar_def]
  have hcard : (Finset.Icc 1 r).card = r := by
    rw [Nat.card_Icc]
    omega
  have hnum : (∏ j ∈ Finset.Icc 1 r, gosGamma n (-1) 1 j) = 1 := by
    simp
  have hden : (∏ j ∈ Finset.Icc 1 r, (gosGamma n (-1) 1 j + 1)) = (2 : ℝ) ^ r := by
    calc
      (∏ j ∈ Finset.Icc 1 r, (gosGamma n (-1) 1 j + 1))
          = ∏ _j ∈ Finset.Icc 1 r, (2 : ℝ) := by
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            rw [gosGamma_record]
            norm_num
      _ = (2 : ℝ) ^ r := by rw [Finset.prod_const, hcard]
  rw [hnum, hden]
  have hpow : (2 : ℝ) * 1 / (2 : ℝ) ^ r = (2 : ℝ) ^ (1 - (r : ℤ)) := by
    rw [mul_one, zpow_sub₀ two_ne_zero, zpow_one, zpow_natCast]
  rw [hpow]

/-- Symmetry of $C^*(r, n, 0, 1)$ under reflection $r \mapsto n + 1 - r$. -/
theorem gosCStar_orderStat_symm {r n : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    gosCStar (n + 1 - r) n 0 1 = -gosCStar r n 0 1 := by
  have hrn' : n + 1 - r ≤ n := by omega
  rw [gosCStar_orderStat hrn', gosCStar_orderStat hrn]
  have hsub : ((n + 1 - r : ℕ) : ℝ) = (n : ℝ) + 1 - (r : ℝ) := by
    have hle : r ≤ n + 1 := by omega
    rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
  rw [hsub]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn1]
  ring

/-- Extreme-order-statistic specialization $C^*(1, n, 0, 1) = (n - 1) / (n + 1)$. -/
theorem gosCStar_orderStat_one {n : ℕ} (hn : 1 ≤ n) :
    gosCStar 1 n 0 1 = ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
  rw [gosCStar_orderStat hn]
  push_cast
  ring

/-- Extreme-order-statistic specialization $C^*(n, n, 0, 1) = -C^*(1, n, 0, 1)$. -/
theorem gosCStar_orderStat_last {n : ℕ} (hn : 1 ≤ n) :
    gosCStar n n 0 1 = -(((n : ℝ) - 1) / ((n : ℝ) + 1)) := by
  have hsym := gosCStar_orderStat_symm (r := 1) (n := n) le_rfl hn
  have hsub : n + 1 - 1 = n := by omega
  rw [hsub, gosCStar_orderStat_one hn] at hsym
  exact hsym

/-- Scale invariance of $C^*(r, n, 0, 1)$ under $(r, n) \mapsto (r \lambda, (n + 1)\lambda - 1)$. -/
theorem gosCStar_orderStat_scale {r n lam : ℕ} (hrn : r ≤ n) (hlam : 1 ≤ lam) :
    gosCStar (r * lam) ((n + 1) * lam - 1) 0 1 = gosCStar r n 0 1 := by
  have hprod_pos : 1 ≤ (n + 1) * lam := Nat.mul_pos (by omega) hlam
  have hrn_lam : r * lam ≤ (n + 1) * lam - 1 := by
    have hlt : r * lam < (n + 1) * lam := by
      exact (Nat.mul_lt_mul_right (by omega : 0 < lam)).mpr (by omega)
    omega
  rw [gosCStar_orderStat hrn_lam, gosCStar_orderStat hrn]
  have hcast_n : (((n + 1) * lam - 1 : ℕ) : ℝ) = ((n : ℝ) + 1) * (lam : ℝ) - 1 := by
    rw [Nat.cast_sub hprod_pos, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [hcast_n, Nat.cast_mul]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hlam0 : (lam : ℝ) ≠ 0 := by positivity
  have hden : ((n : ℝ) + 1) * (lam : ℝ) - 1 + 1 = ((n : ℝ) + 1) * (lam : ℝ) := by ring
  rw [hden]
  field_simp [hn1, hlam0]
  ring

/-- For $r = 1$, $C^*(1, n, -1, 1) = 0$. -/
@[simp]
theorem gosCStar_record_one (n : ℕ) :
    gosCStar 1 n (-1) 1 = 0 := by
  rw [gosCStar_record n le_rfl]
  norm_num

/-- For $r \ge 1$, the record constant satisfies $C^*(r, n, -1, 1) \le 0$. -/
theorem gosCStar_record_nonpos {r : ℕ} (n : ℕ) (hr : 1 ≤ r) :
    gosCStar r n (-1) 1 ≤ 0 := by
  rw [gosCStar_record n hr]
  have hexp : 1 - (r : ℤ) ≤ 0 := by omega
  have hle : (2 : ℝ) ^ (1 - (r : ℤ)) ≤ 1 :=
    zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) hexp
  linarith

/-- For $r \ge 2$, the record constant satisfies $C^*(r, n, -1, 1) < 0$. -/
theorem gosCStar_record_neg {r : ℕ} (n : ℕ) (hr : 2 ≤ r) :
    gosCStar r n (-1) 1 < 0 := by
  rw [gosCStar_record n (by omega)]
  have hexp : 1 - (r : ℤ) < 0 := by omega
  have hlt : (2 : ℝ) ^ (1 - (r : ℤ)) < 1 :=
    zpow_lt_one_of_neg₀ (by norm_num : (1 : ℝ) < 2) hexp
  linarith

/-- For $2 r \le n + 1$, $C^*(r, n, 0, 1) \ge 0$. -/
theorem gosCStar_orderStat_nonneg {r n : ℕ} (hrn : 2 * r ≤ n + 1) :
    0 ≤ gosCStar r n 0 1 := by
  have hrle : r ≤ n := by omega
  rw [gosCStar_orderStat hrle]
  apply div_nonneg
  · have hcast : (2 : ℝ) * (r : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hrn
    linarith
  · positivity

/-- Positivity of $1 + \alpha C^*(r, n, m, k) (1 - 2 u)$ and $1 + \alpha C^*(r, n, m, k) (1 - u)$
on $u \in [0, 1]$ whenever $|\alpha| \le 1$ and $\gamma_j > 0$. -/
theorem one_add_mul_gosCStar_pos {α : ℝ} {r n : ℕ} {m k u : ℝ}
    (hα : |α| ≤ 1) (hr : 1 ≤ r)
    (hγ : ∀ j ∈ Finset.Icc 1 r, 0 < gosGamma n m k j)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 < 1 + α * gosCStar r n m k * (1 - 2 * u) ∧
      0 < 1 + α * gosCStar r n m k * (1 - u) := by
  have hc : |gosCStar r n m k| < 1 := abs_gosCStar_lt_one hr hγ
  have hαc : |α * gosCStar r n m k| < 1 := by
    rw [abs_mul]
    by_cases hα0 : |α| = 0
    · rw [hα0, zero_mul]
      exact zero_lt_one
    · have hαpos : 0 < |α| := lt_of_le_of_ne (abs_nonneg α) (Ne.symm hα0)
      calc
        |α| * |gosCStar r n m k| < |α| * 1 := mul_lt_mul_of_pos_left hc hαpos
        _ = |α| := mul_one _
        _ ≤ 1 := hα
  rcases hu with ⟨hu0, hu1⟩
  have hu2 : |1 - 2 * u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hu1' : |1 - u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  constructor
  · have h1 : |α * gosCStar r n m k * (1 - 2 * u)| < 1 := by
      rw [abs_mul]
      calc
        |α * gosCStar r n m k| * |1 - 2 * u|
            ≤ |α * gosCStar r n m k| * 1 :=
              mul_le_mul_of_nonneg_left hu2 (abs_nonneg _)
        _ = |α * gosCStar r n m k| := mul_one _
        _ < 1 := hαc
    linarith [(abs_lt.mp h1).1]
  · have h2 : |α * gosCStar r n m k * (1 - u)| < 1 := by
      rw [abs_mul]
      calc
        |α * gosCStar r n m k| * |1 - u|
            ≤ |α * gosCStar r n m k| * 1 :=
              mul_le_mul_of_nonneg_left hu1' (abs_nonneg _)
        _ = |α * gosCStar r n m k| := mul_one _
        _ < 1 := hαc
    linarith [(abs_lt.mp h2).1]

/-! ### Morgenstern (FGM) bivariate family and concomitant densities/CDFs -/

/-- Joint CDF of the Morgenstern (FGM) bivariate family:
$F_{X,Y}(x, y) = F_X(x) F_Y(y) [1 + \alpha (1 - F_X(x))(1 - F_Y(y))]$. -/
def fgmJointCdf (FX FY : ℝ → ℝ) (α x y : ℝ) : ℝ :=
  FX x * FY y * (1 + α * (1 - FX x) * (1 - FY y))

/-- Function-level unfolding of `fgmJointCdf`. -/
theorem fgmJointCdf_def (FX FY : ℝ → ℝ) (α : ℝ) :
    fgmJointCdf FX FY α = fun x y ↦ FX x * FY y * (1 + α * (1 - FX x) * (1 - FY y)) :=
  (rfl)

/-- Pointwise evaluation of `fgmJointCdf`. -/
@[simp]
theorem fgmJointCdf_apply (FX FY : ℝ → ℝ) (α x y : ℝ) :
    fgmJointCdf FX FY α x y = FX x * FY y * (1 + α * (1 - FX x) * (1 - FY y)) :=
  (rfl)

/-- Bridge identifying `fgmJointCdf` with Sklar's composition of `ProbabilityTheory.Copula.fgm`. -/
theorem fgmJointCdf_eq_copula_fgm (FX FY : ℝ → ℝ) {α x y : ℝ}
    (hα : α ∈ Set.Icc (-1 : ℝ) 1)
    (hx : FX x ∈ Set.Icc (0 : ℝ) 1) (hy : FY y ∈ Set.Icc (0 : ℝ) 1) :
    fgmJointCdf FX FY α x y =
      ProbabilityTheory.Copula.fgm α hα ⟨FX x, hx⟩ ⟨FY y, hy⟩ := by
  rw [fgmJointCdf_apply, ProbabilityTheory.Copula.fgm_apply]
  ring

/-- Joint PDF of the Morgenstern (FGM) bivariate family:
$f_{X,Y}(x, y) = f_X(x) f_Y(y) [1 + \alpha (2 F_X(x) - 1)(2 F_Y(y) - 1)]$. -/
def fgmJointPDF (fX fY FX FY : ℝ → ℝ) (α x y : ℝ) : ℝ :=
  fX x * fY y * (1 + α * (2 * FX x - 1) * (2 * FY y - 1))

/-- Function-level unfolding of `fgmJointPDF`. -/
theorem fgmJointPDF_def (fX fY FX FY : ℝ → ℝ) (α : ℝ) :
    fgmJointPDF fX fY FX FY α =
      fun x y ↦ fX x * fY y * (1 + α * (2 * FX x - 1) * (2 * FY y - 1)) :=
  (rfl)

/-- Pointwise evaluation of `fgmJointPDF`. -/
@[simp]
theorem fgmJointPDF_apply (fX fY FX FY : ℝ → ℝ) (α x y : ℝ) :
    fgmJointPDF fX fY FX FY α x y =
      fX x * fY y * (1 + α * (2 * FX x - 1) * (2 * FY y - 1)) :=
  (rfl)

/-- Density $g_{[r,n,m,k]}(y)$ of the concomitant of the $r$-th GOS in the Morgenstern family. -/
noncomputable def concomitantGOSPDF (fY FY : ℝ → ℝ) (α : ℝ) (r n : ℕ) (m k y : ℝ) : ℝ :=
  fY y * (1 + α * gosCStar r n m k * (1 - 2 * FY y))

/-- Function-level unfolding of `concomitantGOSPDF`. -/
theorem concomitantGOSPDF_def (fY FY : ℝ → ℝ) (α : ℝ) (r n : ℕ) (m k : ℝ) :
    concomitantGOSPDF fY FY α r n m k =
      fun y ↦ fY y * (1 + α * gosCStar r n m k * (1 - 2 * FY y)) :=
  (rfl)

/-- Pointwise evaluation of `concomitantGOSPDF`. -/
@[simp]
theorem concomitantGOSPDF_apply (fY FY : ℝ → ℝ) (α : ℝ) (r n : ℕ) (m k y : ℝ) :
    concomitantGOSPDF fY FY α r n m k y =
      fY y * (1 + α * gosCStar r n m k * (1 - 2 * FY y)) :=
  (rfl)

/-- CDF $G_{[r,n,m,k]}(y)$ of the concomitant of the $r$-th GOS in the Morgenstern family. -/
noncomputable def concomitantGOSCdf (FY : ℝ → ℝ) (α : ℝ) (r n : ℕ) (m k y : ℝ) : ℝ :=
  FY y * (1 + α * gosCStar r n m k * (1 - FY y))

/-- Function-level unfolding of `concomitantGOSCdf`. -/
theorem concomitantGOSCdf_def (FY : ℝ → ℝ) (α : ℝ) (r n : ℕ) (m k : ℝ) :
    concomitantGOSCdf FY α r n m k =
      fun y ↦ FY y * (1 + α * gosCStar r n m k * (1 - FY y)) :=
  (rfl)

/-- Pointwise evaluation of `concomitantGOSCdf`. -/
@[simp]
theorem concomitantGOSCdf_apply (FY : ℝ → ℝ) (α : ℝ) (r n : ℕ) (m k y : ℝ) :
    concomitantGOSCdf FY α r n m k y =
      FY y * (1 + α * gosCStar r n m k * (1 - FY y)) :=
  (rfl)

/-- Density $f_{Y_{[r:n]}}(y)$ of the concomitant of the $r$-th order statistic. -/
noncomputable def concomitantOrderStatPDF (fY FY : ℝ → ℝ) (α : ℝ) (r n : ℕ) (y : ℝ) : ℝ :=
  concomitantGOSPDF fY FY α r n 0 1 y

/-- Function-level unfolding of `concomitantOrderStatPDF`. -/
theorem concomitantOrderStatPDF_def (fY FY : ℝ → ℝ) (α : ℝ) (r n : ℕ) :
    concomitantOrderStatPDF fY FY α r n = concomitantGOSPDF fY FY α r n 0 1 :=
  (rfl)

/-- Pointwise evaluation of `concomitantOrderStatPDF` as a GOS concomitant density. -/
@[simp]
theorem concomitantOrderStatPDF_apply (fY FY : ℝ → ℝ) (α : ℝ) (r n : ℕ) (y : ℝ) :
    concomitantOrderStatPDF fY FY α r n y = concomitantGOSPDF fY FY α r n 0 1 y :=
  (rfl)

/-- Closed-form expression for `concomitantOrderStatPDF` when $r \le n$. -/
theorem concomitantOrderStatPDF_eq (fY FY : ℝ → ℝ) (α : ℝ) {r n : ℕ}
    (hrn : r ≤ n) (y : ℝ) :
    concomitantOrderStatPDF fY FY α r n y =
      fY y * (1 + α * (((n : ℝ) - 2 * (r : ℝ) + 1) / ((n : ℝ) + 1)) * (1 - 2 * FY y)) := by
  rw [concomitantOrderStatPDF_apply, concomitantGOSPDF_apply, gosCStar_orderStat hrn]

/-- CDF $F_{Y_{[r:n]}}(y)$ of the concomitant of the $r$-th order statistic. -/
noncomputable def concomitantOrderStatCdf (FY : ℝ → ℝ) (α : ℝ) (r n : ℕ) (y : ℝ) : ℝ :=
  concomitantGOSCdf FY α r n 0 1 y

/-- Function-level unfolding of `concomitantOrderStatCdf`. -/
theorem concomitantOrderStatCdf_def (FY : ℝ → ℝ) (α : ℝ) (r n : ℕ) :
    concomitantOrderStatCdf FY α r n = concomitantGOSCdf FY α r n 0 1 :=
  (rfl)

/-- Pointwise evaluation of `concomitantOrderStatCdf` as a GOS concomitant CDF. -/
@[simp]
theorem concomitantOrderStatCdf_apply (FY : ℝ → ℝ) (α : ℝ) (r n : ℕ) (y : ℝ) :
    concomitantOrderStatCdf FY α r n y = concomitantGOSCdf FY α r n 0 1 y :=
  (rfl)

/-- Closed-form expression for `concomitantOrderStatCdf` when $r \le n$. -/
theorem concomitantOrderStatCdf_eq (FY : ℝ → ℝ) (α : ℝ) {r n : ℕ}
    (hrn : r ≤ n) (y : ℝ) :
    concomitantOrderStatCdf FY α r n y =
      FY y * (1 + α * (((n : ℝ) - 2 * (r : ℝ) + 1) / ((n : ℝ) + 1)) * (1 - FY y)) := by
  rw [concomitantOrderStatCdf_apply, concomitantGOSCdf_apply, gosCStar_orderStat hrn]

/-- Density $f_{R_{[r]}}(y)$ of the concomitant of the $r$-th upper record value. -/
noncomputable def concomitantRecordPDF (fY FY : ℝ → ℝ) (α : ℝ) (r : ℕ) (y : ℝ) : ℝ :=
  concomitantGOSPDF fY FY α r r (-1) 1 y

/-- Function-level unfolding of `concomitantRecordPDF`. -/
theorem concomitantRecordPDF_def (fY FY : ℝ → ℝ) (α : ℝ) (r : ℕ) :
    concomitantRecordPDF fY FY α r = concomitantGOSPDF fY FY α r r (-1) 1 :=
  (rfl)

/-- Pointwise evaluation of `concomitantRecordPDF` as a GOS concomitant density. -/
@[simp]
theorem concomitantRecordPDF_apply (fY FY : ℝ → ℝ) (α : ℝ) (r : ℕ) (y : ℝ) :
    concomitantRecordPDF fY FY α r y = concomitantGOSPDF fY FY α r r (-1) 1 y :=
  (rfl)

/-- Closed-form expression for `concomitantRecordPDF` when $1 \le r$. -/
theorem concomitantRecordPDF_eq (fY FY : ℝ → ℝ) (α : ℝ) {r : ℕ} (hr : 1 ≤ r) (y : ℝ) :
    concomitantRecordPDF fY FY α r y =
      fY y * (1 + α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1) * (1 - 2 * FY y)) := by
  rw [concomitantRecordPDF_apply, concomitantGOSPDF_apply, gosCStar_record r hr]

/-- CDF $F_{R_{[r]}}(y)$ of the concomitant of the $r$-th upper record value. -/
noncomputable def concomitantRecordCdf (FY : ℝ → ℝ) (α : ℝ) (r : ℕ) (y : ℝ) : ℝ :=
  concomitantGOSCdf FY α r r (-1) 1 y

/-- Function-level unfolding of `concomitantRecordCdf`. -/
theorem concomitantRecordCdf_def (FY : ℝ → ℝ) (α : ℝ) (r : ℕ) :
    concomitantRecordCdf FY α r = concomitantGOSCdf FY α r r (-1) 1 :=
  (rfl)

/-- Pointwise evaluation of `concomitantRecordCdf` as a GOS concomitant CDF. -/
@[simp]
theorem concomitantRecordCdf_apply (FY : ℝ → ℝ) (α : ℝ) (r : ℕ) (y : ℝ) :
    concomitantRecordCdf FY α r y = concomitantGOSCdf FY α r r (-1) 1 y :=
  (rfl)

/-- Closed-form expression for `concomitantRecordCdf` when $1 \le r$. -/
theorem concomitantRecordCdf_eq (FY : ℝ → ℝ) (α : ℝ) {r : ℕ} (hr : 1 ≤ r) (y : ℝ) :
    concomitantRecordCdf FY α r y =
      FY y * (1 + α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1) * (1 - FY y)) := by
  rw [concomitantRecordCdf_apply, concomitantGOSCdf_apply, gosCStar_record r hr]

/-- Density $f_{[1:n]}(y)$ of the concomitant of the minimum for INID Morgenstern vectors
with common marginals and association parameters $\alpha_1, \dots, \alpha_n$. -/
noncomputable def inidConcomitantMinPDF (fY FY : ℝ → ℝ) (n : ℕ) (α : Fin n → ℝ) (y : ℝ) : ℝ :=
  fY y * (1 + ((n : ℝ) - 1) / (((n : ℝ) + 1) * (n : ℝ)) * (∑ j : Fin n, α j) * (1 - 2 * FY y))

/-- Function-level unfolding of `inidConcomitantMinPDF`. -/
theorem inidConcomitantMinPDF_def (fY FY : ℝ → ℝ) (n : ℕ) (α : Fin n → ℝ) :
    inidConcomitantMinPDF fY FY n α = fun y ↦
      fY y * (1 + ((n : ℝ) - 1) / (((n : ℝ) + 1) * (n : ℝ)) *
        (∑ j : Fin n, α j) * (1 - 2 * FY y)) :=
  (rfl)

/-- Pointwise evaluation of `inidConcomitantMinPDF`. -/
@[simp]
theorem inidConcomitantMinPDF_apply (fY FY : ℝ → ℝ) (n : ℕ) (α : Fin n → ℝ) (y : ℝ) :
    inidConcomitantMinPDF fY FY n α y =
      fY y * (1 + ((n : ℝ) - 1) / (((n : ℝ) + 1) * (n : ℝ)) *
        (∑ j : Fin n, α j) * (1 - 2 * FY y)) :=
  (rfl)

/-- Density $f_{[n:n]}(y)$ of the concomitant of the maximum for INID Morgenstern vectors
with common marginals and association parameters $\alpha_1, \dots, \alpha_n$. -/
noncomputable def inidConcomitantMaxPDF (fY FY : ℝ → ℝ) (n : ℕ) (α : Fin n → ℝ) (y : ℝ) : ℝ :=
  fY y * (1 - ((n : ℝ) - 1) / (((n : ℝ) + 1) * (n : ℝ)) * (∑ j : Fin n, α j) * (1 - 2 * FY y))

/-- Function-level unfolding of `inidConcomitantMaxPDF`. -/
theorem inidConcomitantMaxPDF_def (fY FY : ℝ → ℝ) (n : ℕ) (α : Fin n → ℝ) :
    inidConcomitantMaxPDF fY FY n α = fun y ↦
      fY y * (1 - ((n : ℝ) - 1) / (((n : ℝ) + 1) * (n : ℝ)) *
        (∑ j : Fin n, α j) * (1 - 2 * FY y)) :=
  (rfl)

/-- Pointwise evaluation of `inidConcomitantMaxPDF`. -/
@[simp]
theorem inidConcomitantMaxPDF_apply (fY FY : ℝ → ℝ) (n : ℕ) (α : Fin n → ℝ) (y : ℝ) :
    inidConcomitantMaxPDF fY FY n α y =
      fY y * (1 - ((n : ℝ) - 1) / (((n : ℝ) + 1) * (n : ℝ)) *
        (∑ j : Fin n, α j) * (1 - 2 * FY y)) :=
  (rfl)

/-! ### Validity API for concomitant densities and CDFs -/

/-- Nonnegativity of the GOS concomitant density $g_{[r,n,m,k]}(y)$. -/
theorem concomitantGOSPDF_nonneg {fY FY : ℝ → ℝ} {α : ℝ} {r n : ℕ} {m k y : ℝ}
    (hfY : 0 ≤ fY y) (hFY : FY y ∈ Set.Icc (0 : ℝ) 1) (hα : |α| ≤ 1)
    (hr : 1 ≤ r) (hγ : ∀ j ∈ Finset.Icc 1 r, 0 < gosGamma n m k j) :
    0 ≤ concomitantGOSPDF fY FY α r n m k y := by
  rw [concomitantGOSPDF_apply]
  exact mul_nonneg hfY (le_of_lt (one_add_mul_gosCStar_pos hα hr hγ hFY).1)

/-- Range bound $G_{[r,n,m,k]}(y) \in [0, 1]$ for the GOS concomitant CDF. -/
theorem concomitantGOSCdf_mem_Icc {FY : ℝ → ℝ} {α : ℝ} {r n : ℕ} {m k y : ℝ}
    (hFY : FY y ∈ Set.Icc (0 : ℝ) 1) (hα : |α| ≤ 1)
    (hr : 1 ≤ r) (hγ : ∀ j ∈ Finset.Icc 1 r, 0 < gosGamma n m k j) :
    concomitantGOSCdf FY α r n m k y ∈ Set.Icc (0 : ℝ) 1 := by
  rw [concomitantGOSCdf_apply]
  have hc : |gosCStar r n m k| < 1 := abs_gosCStar_lt_one hr hγ
  have hθabs : |α * gosCStar r n m k| ≤ 1 := by
    rw [abs_mul]
    calc
      |α| * |gosCStar r n m k| ≤ 1 * 1 :=
        mul_le_mul hα (le_of_lt hc) (abs_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  have hθ : α * gosCStar r n m k ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hθabs
  rcases hFY with ⟨hu0, hu1⟩
  constructor
  · exact mul_nonneg hu0 (le_of_lt (one_add_mul_gosCStar_pos hα hr hγ ⟨hu0, hu1⟩).2)
  · have hsub :
        1 - FY y * (1 + α * gosCStar r n m k * (1 - FY y)) =
          (1 - FY y) * (1 - α * gosCStar r n m k * FY y) := by
      ring
    have h1 : 0 ≤ 1 - FY y := by linarith
    have h2 : 0 ≤ 1 - α * gosCStar r n m k * FY y := by
      have hle1 : α * gosCStar r n m k ≤ 1 := hθ.2
      nlinarith
    have hprod : 0 ≤ (1 - FY y) * (1 - α * gosCStar r n m k * FY y) := mul_nonneg h1 h2
    linarith

/-- Derivative relation $G'_{[r,n,m,k]}(y) = g_{[r,n,m,k]}(y)$ whenever $F'_Y(y) = f_Y(y)$. -/
theorem hasDerivAt_concomitantGOSCdf {fY FY : ℝ → ℝ} {α : ℝ} {r n : ℕ} {m k y : ℝ}
    (hFY : HasDerivAt FY (fY y) y) :
    HasDerivAt (concomitantGOSCdf FY α r n m k) (concomitantGOSPDF fY FY α r n m k y) y := by
  rw [concomitantGOSCdf_def, concomitantGOSPDF_apply]
  have hsub : HasDerivAt (fun t ↦ 1 - FY t) (0 - fY y) y :=
    (hasDerivAt_const y (1 : ℝ)).sub hFY
  have hmul : HasDerivAt (fun t ↦ α * gosCStar r n m k * (1 - FY t))
      (α * gosCStar r n m k * (0 - fY y)) y :=
    hsub.const_mul (α * gosCStar r n m k)
  have hadd : HasDerivAt (fun t ↦ 1 + α * gosCStar r n m k * (1 - FY t))
      (0 + α * gosCStar r n m k * (0 - fY y)) y :=
    (hasDerivAt_const y (1 : ℝ)).add hmul
  have hprod := hFY.mul hadd
  convert hprod using 1
  ring

/-- Normalization $\int_0^\infty g_{[r,n,m,k]}(y)\,dy = 1$ for a parent distribution supported
on $[0, \infty)$ with $F_Y(0) = 0$ and $\lim_{y \to \infty} F_Y(y) = 1$. -/
theorem integral_concomitantGOSPDF {fY FY : ℝ → ℝ} (α : ℝ) (r n : ℕ) (m k : ℝ)
    (hcont : ContinuousOn FY (Set.Ici 0))
    (hF0 : FY 0 = 0)
    (hlim : Tendsto FY atTop (𝓝 1))
    (hderiv : ∀ y : ℝ, 0 < y → HasDerivAt FY (fY y) y)
    (hint1 : IntegrableOn fY (Set.Ioi 0))
    (hint2 : IntegrableOn (fun y ↦ fY y * FY y) (Set.Ioi 0)) :
    ∫ y in Set.Ioi (0 : ℝ), concomitantGOSPDF fY FY α r n m k y = 1 := by
  have hGcont : ContinuousWithinAt (concomitantGOSCdf FY α r n m k) (Set.Ici 0) 0 := by
    have hFY0 : ContinuousWithinAt FY (Set.Ici 0) 0 := hcont 0 (Set.mem_Ici.mpr le_rfl)
    rw [concomitantGOSCdf_def]
    exact hFY0.mul (continuousWithinAt_const.add
      (continuousWithinAt_const.mul (continuousWithinAt_const.sub hFY0)))
  have hG0 : concomitantGOSCdf FY α r n m k 0 = 0 := by
    simp [concomitantGOSCdf_apply, hF0]
  have hGlim : Tendsto (concomitantGOSCdf FY α r n m k) atTop (𝓝 1) := by
    have htarget : (1 : ℝ) = 1 * (1 + α * gosCStar r n m k * (1 - 1)) := by ring
    rw [htarget, concomitantGOSCdf_def]
    exact hlim.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.sub hlim)))
  have hGderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (concomitantGOSCdf FY α r n m k) (concomitantGOSPDF fY FY α r n m k x) x :=
    fun x hx ↦ hasDerivAt_concomitantGOSCdf (hderiv x hx)
  have hGint : IntegrableOn (concomitantGOSPDF fY FY α r n m k) (Set.Ioi 0) := by
    have heq : concomitantGOSPDF fY FY α r n m k =
        fun y ↦ (1 + α * gosCStar r n m k) * fY y -
          (2 * α * gosCStar r n m k) * (fY y * FY y) := by
      ext y
      simp only [concomitantGOSPDF_apply]
      ring
    rw [heq]
    exact (hint1.const_mul (1 + α * gosCStar r n m k)).sub
      (hint2.const_mul (2 * α * gosCStar r n m k))
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto hGcont hGderiv hGint hGlim
  rw [hFTC, hG0, sub_zero]

/-! ### Auxiliary quantile functionals and empirical CPI definitions -/

/-- Auxiliary integral $\int_0^\infty f_Y(y) F_Y(y) \log f_Y(y)\,dy$. -/
noncomputable def phiFunctional (fY FY : ℝ → ℝ) : ℝ :=
  ∫ y in Set.Ioi (0 : ℝ), fY y * FY y * Real.log (fY y)

/-- Definitional unfolding of `phiFunctional`. -/
theorem phiFunctional_def (fY FY : ℝ → ℝ) :
    phiFunctional fY FY = ∫ y in Set.Ioi (0 : ℝ), fY y * FY y * Real.log (fY y) :=
  (rfl)

/-- Quantile representation $\phi_f = \int_0^1 u \log f_Y(Q(u))\,du$. -/
noncomputable def phiQuantile (fY Q : ℝ → ℝ) : ℝ :=
  ∫ u in Set.Ioo (0 : ℝ) 1, u * Real.log (fY (Q u))

/-- Definitional unfolding of `phiQuantile`. -/
theorem phiQuantile_def (fY Q : ℝ → ℝ) :
    phiQuantile fY Q = ∫ u in Set.Ioo (0 : ℝ) 1, u * Real.log (fY (Q u)) :=
  (rfl)

/-- Weight $\frac{j}{n} (-\log \frac{j}{n}) [1 + c (1 - \frac{j}{n})]$ in the empirical CPI. -/
noncomputable def empiricalCPIWeight (n : ℕ) (c : ℝ) (j : ℕ) : ℝ :=
  ((j : ℝ) / (n : ℝ)) * (-Real.log ((j : ℝ) / (n : ℝ))) * (1 + c * (1 - (j : ℝ) / (n : ℝ)))

/-- Function-level unfolding of `empiricalCPIWeight`. -/
theorem empiricalCPIWeight_def (n : ℕ) (c : ℝ) :
    empiricalCPIWeight n c = fun j : ℕ ↦
      ((j : ℝ) / (n : ℝ)) * (-Real.log ((j : ℝ) / (n : ℝ))) *
        (1 + c * (1 - (j : ℝ) / (n : ℝ))) :=
  (rfl)

/-- Pointwise evaluation of `empiricalCPIWeight`. -/
@[simp]
theorem empiricalCPIWeight_apply (n : ℕ) (c : ℝ) (j : ℕ) :
    empiricalCPIWeight n c j =
      ((j : ℝ) / (n : ℝ)) * (-Real.log ((j : ℝ) / (n : ℝ))) *
        (1 + c * (1 - (j : ℝ) / (n : ℝ))) :=
  (rfl)

/-- Empirical cumulative past inaccuracy $\widehat{I}(G_{Y_{[r,n,m,k]}}, F_Y)$ based on the
sample spacings $U_j = X_{(j+1:n)} - X_{(j:n)}$ of a sample $x_0, \dots, x_{n-1}$. -/
noncomputable def empiricalCPI (r n : ℕ) (m k α : ℝ) (x : ℕ → ℝ) : ℝ :=
  ∑ j : Fin (n - 1),
    (TauCeti.orderStatistic ⟨j.1 + 1, by omega⟩ (fun i : Fin n ↦ x i) -
      TauCeti.orderStatistic ⟨j.1, by omega⟩ (fun i : Fin n ↦ x i)) *
      empiricalCPIWeight n (α * gosCStar r n m k) (j.1 + 1)

/-- Definitional unfolding of `empiricalCPI`. -/
theorem empiricalCPI_def (r n : ℕ) (m k α : ℝ) (x : ℕ → ℝ) :
    empiricalCPI r n m k α x =
      ∑ j : Fin (n - 1),
        (TauCeti.orderStatistic ⟨j.1 + 1, by omega⟩ (fun i : Fin n ↦ x i) -
          TauCeti.orderStatistic ⟨j.1, by omega⟩ (fun i : Fin n ↦ x i)) *
          empiricalCPIWeight n (α * gosCStar r n m k) (j.1 + 1) :=
  (rfl)

/-- Empirical cumulative past inaccuracy $\widehat{I}(F_{Y_{[r:n]}}, F_Y)$ for order statistics
($m = 0, k = 1$). -/
noncomputable def empiricalCPIOrderStat (r n : ℕ) (α : ℝ) (x : ℕ → ℝ) : ℝ :=
  empiricalCPI r n 0 1 α x

/-- Function-level unfolding of `empiricalCPIOrderStat`. -/
theorem empiricalCPIOrderStat_def (r n : ℕ) (α : ℝ) :
    empiricalCPIOrderStat r n α = empiricalCPI r n 0 1 α :=
  (rfl)

/-- Pointwise evaluation of `empiricalCPIOrderStat` as a specialization of `empiricalCPI`. -/
@[simp]
theorem empiricalCPIOrderStat_apply (r n : ℕ) (α : ℝ) (x : ℕ → ℝ) :
    empiricalCPIOrderStat r n α x = empiricalCPI r n 0 1 α x :=
  (rfl)

/-- Closed-form spacing sum for `empiricalCPIOrderStat` when $r \le n$. -/
theorem empiricalCPIOrderStat_eq {r n : ℕ} (hrn : r ≤ n) (α : ℝ) (x : ℕ → ℝ) :
    empiricalCPIOrderStat r n α x =
      ∑ j : Fin (n - 1),
        (TauCeti.orderStatistic ⟨j.1 + 1, by omega⟩ (fun i : Fin n ↦ x i) -
          TauCeti.orderStatistic ⟨j.1, by omega⟩ (fun i : Fin n ↦ x i)) *
          empiricalCPIWeight n (α * (((n : ℝ) - 2 * (r : ℝ) + 1) / ((n : ℝ) + 1))) (j.1 + 1) := by
  rw [empiricalCPIOrderStat_apply, empiricalCPI_def, gosCStar_orderStat hrn]

/-- Empirical cumulative past inaccuracy $\widehat{I}(F_{R_{[r]}}, F_Y)$ for upper record values
($m = -1, k = 1$), evaluated on a sample of size $n$. -/
noncomputable def empiricalCPIRecord (r n : ℕ) (α : ℝ) (x : ℕ → ℝ) : ℝ :=
  empiricalCPI r n (-1) 1 α x

/-- Function-level unfolding of `empiricalCPIRecord`. -/
theorem empiricalCPIRecord_def (r n : ℕ) (α : ℝ) :
    empiricalCPIRecord r n α = empiricalCPI r n (-1) 1 α :=
  (rfl)

/-- Pointwise evaluation of `empiricalCPIRecord` as a specialization of `empiricalCPI`. -/
@[simp]
theorem empiricalCPIRecord_apply (r n : ℕ) (α : ℝ) (x : ℕ → ℝ) :
    empiricalCPIRecord r n α x = empiricalCPI r n (-1) 1 α x :=
  (rfl)

/-- Closed-form spacing sum for `empiricalCPIRecord` when $1 \le r$. -/
theorem empiricalCPIRecord_eq {r : ℕ} (hr : 1 ≤ r) (n : ℕ) (α : ℝ) (x : ℕ → ℝ) :
    empiricalCPIRecord r n α x =
      ∑ j : Fin (n - 1),
        (TauCeti.orderStatistic ⟨j.1 + 1, by omega⟩ (fun i : Fin n ↦ x i) -
          TauCeti.orderStatistic ⟨j.1, by omega⟩ (fun i : Fin n ↦ x i)) *
          empiricalCPIWeight n (α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)) (j.1 + 1) := by
  rw [empiricalCPIRecord_apply, empiricalCPI_def, gosCStar_record n hr]

end Papers.arxiv_2009_01800
