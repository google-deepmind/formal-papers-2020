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

public import Papers.arxiv_2012_01178.BinetLimits
public import Papers.arxiv_2012_01178.LagrangeSeries
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Open-Disc Convergence and Real-Analytic Cramer Evaluation

Analytic convergence of `tSeriesZ ℝ`, `invOneSubTSeriesZ ℝ`, `uSeriesZ ℝ`, `fSeries ℝ k`,
`gSeries ℝ k`, `phiSeries ℝ k`, and `psiSeries ℝ k` on the open disc $|z| < (4 / 27)^{1/3}$,
exact evaluations at points $z \in \mathbb{R}$ satisfying $z^3 = t(1 - t)^2$ for $0 < t < 1 / 3$,
real `tsum` closed-form formulas, and bridges to the `h → ∞` Cramer determinant limits from
`BinetLimits`.

## Main declarations

* `Papers.arxiv_2012_01178.onOpenDisc_invOneSubTSeriesZ`,
  `Papers.arxiv_2012_01178.onOpenDisc_series`, `Papers.arxiv_2012_01178.onOpenDisc_tSeries`:
  convergence on the open disc of radius $(4 / 27)^{1/3}$ and $4 / 27$.
* `Papers.arxiv_2012_01178.summable_aSeq_mul_pow`, `Papers.arxiv_2012_01178.tsum_aSeq_mul_pow_eq`,
  `Papers.arxiv_2012_01178.tendsto_cramer_prodingerStarMat_div_eq_tsum_aSeq`: summability,
  closed-form sum, and Cramer-limit bridge for $\sum_{n \ge 0} a_{n,k} z^n$.
* `Papers.arxiv_2012_01178.summable_bSeq_mul_pow`, `Papers.arxiv_2012_01178.tsum_bSeq_mul_pow_eq`:
  summability and closed-form sum for $\sum_{n \ge 0} b_{n,k} z^n$.
* `Papers.arxiv_2012_01178.summable_dSeq_mul_pow`, `Papers.arxiv_2012_01178.tsum_dSeq_mul_pow_eq`,
  `Papers.arxiv_2012_01178.tendsto_cramer_prodingerTransMat_div_eq_tsum_dSeq`: summability,
  Binet closed-form sum, and Cramer-limit bridge for $\sum_{n \ge 0} d_{n,k} z^n$.
* `Papers.arxiv_2012_01178.summable_cSeq_mul_pow`,
  `Papers.arxiv_2012_01178.tsum_cSeq_mul_pow_zero_eq`,
  `Papers.arxiv_2012_01178.tsum_cSeq_mul_pow_succ_eq`: summability and closed-form sums for
  $\sum_{n \ge 0} c_{n,k} z^n$.

## Source correspondence

Sections 2 and 3 of `main.tex` (`arXiv:2012.01178v2`):
* Section 2 (`lines 293–304`): `tsum_aSeq_mul_pow_eq`,
  `tendsto_cramer_prodingerStarMat_div_eq_tsum_aSeq`, `tsum_bSeq_mul_pow_eq`.
* Section 3 (`lines 394–396, 413–421`): `tsum_dSeq_mul_pow_eq`,
  `tendsto_cramer_prodingerTransMat_div_eq_tsum_dSeq`, `tsum_cSeq_mul_pow_zero_eq`,
  `tsum_cSeq_mul_pow_succ_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2012_01178

open scoped PowerSeries Topology NNReal ENNReal
open Filter

section Helpers

private theorem mul_raneyCatalan_three_eq_choose (m : ℕ) :
    (2 * m + 1) * Nat.raneyCatalan 3 m = (3 * m).choose m := by
  have hpos : 0 < 3 * m + 1 := Nat.succ_pos _
  apply Nat.eq_of_mul_eq_mul_left hpos
  have h1 : (3 * m + 1).choose (m + 1) * (m + 1) = (3 * m + 1).choose m * (2 * m + 1) := by
    have h := Nat.choose_succ_right_eq (3 * m + 1) m
    rwa [show 3 * m + 1 - m = 2 * m + 1 by omega] at h
  have h2 : (3 * m + 1) * (3 * m).choose m = (3 * m + 1).choose (m + 1) * (m + 1) :=
    Nat.add_one_mul_choose_eq (3 * m) m
  calc (3 * m + 1) * ((2 * m + 1) * Nat.raneyCatalan 3 m)
      = (2 * m + 1) * ((3 * m + 1) * Nat.raneyCatalan 3 m) := by ring
    _ = (2 * m + 1) * (3 * m + 1).choose m := by rw [Nat.mul_raneyCatalan_eq_choose]
    _ = (3 * m + 1) * (3 * m).choose m := by rw [mul_comm, ← h1, ← h2]

private theorem raneyCatalan_three_le_rpow (m : ℕ) :
    (Nat.raneyCatalan 3 m : ℝ) ≤ (27 / 4 : ℝ) ^ m := by
  have hle : (Nat.raneyCatalan 3 m : ℝ) ≤ ((3 * m).choose m : ℝ) := by
    exact_mod_cast
      (calc Nat.raneyCatalan 3 m ≤ (2 * m + 1) * Nat.raneyCatalan 3 m :=
            Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        _ = (3 * m).choose m := mul_raneyCatalan_three_eq_choose m)
  have hmem : m ∈ Finset.range (3 * m + 1) := Finset.mem_range.mpr (by omega)
  have hpow : (1 / 3 : ℝ) ^ m * (2 / 3 : ℝ) ^ (3 * m - m) = (4 / 27 : ℝ) ^ m := by
    rw [show 3 * m - m = 2 * m by omega, pow_mul, ← mul_pow]
    norm_num
  have hbin : ((3 * m).choose m : ℝ) * (4 / 27 : ℝ) ^ m ≤ 1 := by
    calc ((3 * m).choose m : ℝ) * (4 / 27 : ℝ) ^ m
        = (1 / 3 : ℝ) ^ m * (2 / 3 : ℝ) ^ (3 * m - m) * ((3 * m).choose m : ℝ) := by
          rw [hpow, mul_comm]
      _ ≤ ∑ k ∈ Finset.range (3 * m + 1),
            (1 / 3 : ℝ) ^ k * (2 / 3 : ℝ) ^ (3 * m - k) * ((3 * m).choose k : ℝ) :=
          Finset.single_le_sum
            (f := fun k ↦ (1 / 3 : ℝ) ^ k * (2 / 3 : ℝ) ^ (3 * m - k) * ((3 * m).choose k : ℝ))
            (fun _ _ ↦ by positivity) hmem
      _ = ((1 / 3 : ℝ) + (2 / 3 : ℝ)) ^ (3 * m) := (add_pow _ _ _).symm
      _ = 1 := by norm_num
  calc (Nat.raneyCatalan 3 m : ℝ) ≤ ((3 * m).choose m : ℝ) := hle
    _ = ((3 * m).choose m : ℝ) * (4 / 27 : ℝ) ^ m * (27 / 4 : ℝ) ^ m := by
        rw [mul_assoc, ← mul_pow, show (4 / 27 : ℝ) * (27 / 4 : ℝ) = 1 by norm_num, one_pow,
          mul_one]
    _ ≤ 1 * (27 / 4 : ℝ) ^ m := by gcongr
    _ = (27 / 4 : ℝ) ^ m := one_mul _

private theorem rpow_three_sub_mul_one_sub_sq (t : ℝ) :
    4 - 27 * (t * (1 - t) ^ 2) = (1 - 3 * t) ^ 2 * (4 - 3 * t) := by ring

private noncomputable def critRadius : ℝ := (4 / 27 : ℝ) ^ (1 / 3 : ℝ)

private theorem critRadius_pos : 0 < critRadius := by
  unfold critRadius; positivity

private theorem critRadius_pow_three : critRadius ^ 3 = 4 / 27 := by
  unfold critRadius
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

private theorem ne_zero_of_cube_eq {t z : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3)
    (hz : z ^ 3 = t * (1 - t) ^ 2) : z ≠ 0 := by
  intro h0
  rw [h0, zero_pow (by decide)] at hz
  have h1t : 0 < 1 - t := by linarith
  have hpos : 0 < t * (1 - t) ^ 2 := by positivity
  linarith

end Helpers

section OpenDiscConvergence

/-- `invOneSubTSeriesZ ℝ` lies on the open disc of radius `(4 / 27) ^ (1 / 3)`. -/
theorem onOpenDisc_invOneSubTSeriesZ :
    (invOneSubTSeriesZ ℝ).OnOpenDisc ((4 / 27 : ℝ) ^ (1 / 3 : ℝ)) := by
  refine PowerSeries.onOpenDisc_iff.mpr fun r hr hrR ↦ ?_
  have hr3 : r ^ 3 < 4 / 27 := by
    calc r ^ 3 < critRadius ^ 3 := pow_lt_pow_left₀ hrR hr.le (by decide)
      _ = 4 / 27 := critRadius_pow_three
  let q : ℝ := (27 / 4 : ℝ) * r ^ 3
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hlim_div : Tendsto (fun n : ℕ ↦ q ^ (n / 3)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp
      (tendsto_atTop_atTop.mpr fun N ↦ ⟨3 * N, fun n hn ↦ by omega⟩)
  rw [PowerSeries.isRestricted_iff']
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hlim_div
  rw [coeff_invOneSubTSeriesZ]
  split_ifs with h3
  · obtain ⟨m, rfl⟩ := h3
    rw [Real.norm_natCast, Nat.mul_div_cancel_left _ (by decide)]
    calc (Nat.raneyCatalan 3 m : ℝ) * r ^ (3 * m)
        ≤ (27 / 4 : ℝ) ^ m * (r ^ 3) ^ m := by
          rw [pow_mul]; gcongr; exact raneyCatalan_three_le_rpow m
      _ = q ^ m := by rw [← mul_pow]
  · simp [hq0, pow_nonneg]

/-- `tSeriesZ ℝ`, `uSeriesZ ℝ`, `fSeries ℝ k`, `gSeries ℝ k`, `phiSeries ℝ k`, and `psiSeries ℝ k`
all lie on the open disc of radius `(4 / 27) ^ (1 / 3)`. -/
theorem onOpenDisc_series (k : ℕ) :
    (tSeriesZ ℝ).OnOpenDisc ((4 / 27 : ℝ) ^ (1 / 3 : ℝ)) ∧
      (uSeriesZ ℝ).OnOpenDisc ((4 / 27 : ℝ) ^ (1 / 3 : ℝ)) ∧
      (fSeries ℝ k).OnOpenDisc ((4 / 27 : ℝ) ^ (1 / 3 : ℝ)) ∧
      (gSeries ℝ k).OnOpenDisc ((4 / 27 : ℝ) ^ (1 / 3 : ℝ)) ∧
      (phiSeries ℝ k).OnOpenDisc ((4 / 27 : ℝ) ^ (1 / 3 : ℝ)) ∧
      (psiSeries ℝ k).OnOpenDisc ((4 / 27 : ℝ) ^ (1 / 3 : ℝ)) := by
  have hinv := onOpenDisc_invOneSubTSeriesZ
  have hu : (uSeriesZ ℝ).OnOpenDisc ((4 / 27 : ℝ) ^ (1 / 3 : ℝ)) := by
    rw [uSeriesZ_def]; exact hinv.pow 2
  have htz : (tSeriesZ ℝ).OnOpenDisc ((4 / 27 : ℝ) ^ (1 / 3 : ℝ)) := by
    rw [tSeriesZ_eq_X_pow_three_mul_uSeriesZ]; exact (PowerSeries.onOpenDisc_X.pow 3).mul hu
  have hf : (fSeries ℝ k).OnOpenDisc ((4 / 27 : ℝ) ^ (1 / 3 : ℝ)) := by
    rw [(fSeries_eq_closed ℝ k).1]
    exact ((PowerSeries.onOpenDisc_X.pow (2 * k)).mul (hu.pow k)).mul hinv
  have hg : (gSeries ℝ k).OnOpenDisc ((4 / 27 : ℝ) ^ (1 / 3 : ℝ)) := by
    rw [(gSeries_eq_closed ℝ k).1]
    exact (PowerSeries.onOpenDisc_X.pow (2 * k + 1)).mul (hu.pow (k + 1))
  have hdick : ∀ m : ℕ, (dicksonTwoT (tSeriesZ ℝ) m).OnOpenDisc ((4 / 27 : ℝ) ^ (1 / 3 : ℝ)) := by
    intro m
    induction m using Nat.twoStepInduction with
    | zero => simp
    | one =>
      rw [dicksonTwoT_one]
      exact (PowerSeries.onOpenDisc_C 2).sub htz
    | more m ih0 ih1 =>
      rw [dicksonTwoT_add_two]
      exact (((PowerSeries.onOpenDisc_C 2).sub htz).mul ih1).sub
        (((PowerSeries.onOpenDisc_one.sub htz).pow 2).mul ih0)
  have hpsi : (psiSeries ℝ k).OnOpenDisc ((4 / 27 : ℝ) ^ (1 / 3 : ℝ)) := by
    rw [(psiSeries_phiSeries_eq_closed ℝ k).1]
    exact (((PowerSeries.onOpenDisc_X.pow (k + 2)).mul (hu.pow (k + 1))).mul hinv).mul (hdick k)
  have hphi : (phiSeries ℝ k).OnOpenDisc ((4 / 27 : ℝ) ^ (1 / 3 : ℝ)) := by
    rw [(psiSeries_phiSeries_eq_closed ℝ k).2]
    cases k with
    | zero => exact hinv
    | succ k' =>
      exact (((PowerSeries.onOpenDisc_X.pow (k' + 1)).mul (hu.pow (k' + 1))).mul hinv).mul
        ((hdick (k' + 1)).sub ((PowerSeries.onOpenDisc_one.sub htz).mul (hdick k')))
  exact ⟨htz, hu, hf, hg, hphi, hpsi⟩

/-- `tSeries ℝ` lies on the open disc of radius `4 / 27`. -/
theorem onOpenDisc_tSeries : (tSeries ℝ).OnOpenDisc (4 / 27 : ℝ) := by
  refine PowerSeries.onOpenDisc_iff.mpr fun r hr hrR ↦ ?_
  have hr_root_pos : 0 < r ^ (1 / 3 : ℝ) := by positivity
  have hr_root_lt : |r ^ (1 / 3 : ℝ)| < (4 / 27 : ℝ) ^ (1 / 3 : ℝ) := by
    rw [abs_of_pos hr_root_pos]
    exact Real.rpow_lt_rpow hr.le hrR (by norm_num)
  have htz : (tSeriesZ ℝ).IsRestricted (r ^ (1 / 3 : ℝ)) :=
    (onOpenDisc_series 0).1.isRestricted hr_root_lt
  rw [PowerSeries.isRestricted_iff'] at htz ⊢
  have hcomp : Tendsto (fun m : ℕ ↦ ‖PowerSeries.coeff (3 * m) (tSeriesZ ℝ)‖ *
      (r ^ (1 / 3 : ℝ)) ^ (3 * m)) atTop (𝓝 0) :=
    htz.comp (tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun n hn ↦ by omega⟩)
  refine hcomp.congr fun m ↦ ?_
  have hrpow : (r ^ (1 / 3 : ℝ)) ^ (3 * m) = r ^ m := by
    rw [pow_mul, ← Real.rpow_natCast (r ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hr.le]
    norm_num
  rw [coeff_tSeriesZ, ite_eq_left ⟨m, rfl⟩, Nat.mul_div_cancel_left _ (by decide), hrpow]

private theorem norm_lt_critRadius {t z : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3)
    (hz : z ^ 3 = t * (1 - t) ^ 2) : ‖z‖ < critRadius := by
  have h1t : 0 < 1 - t := by linarith
  have hz3_pos : 0 < z ^ 3 := by rw [hz]; positivity
  have hz_pos : 0 < z := by
    by_contra h
    have hle : z ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) (le_of_not_gt h)
    linarith
  have hz3_lt : z ^ 3 < 4 / 27 := by
    have h4 : 0 < 4 - 27 * (t * (1 - t) ^ 2) := by
      rw [rpow_three_sub_mul_one_sub_sq]
      have h13 : 0 < 1 - 3 * t := by linarith
      have h43 : 0 < 4 - 3 * t := by linarith
      positivity
    linarith [hz]
  rw [Real.norm_of_nonneg hz_pos.le]
  exact lt_of_pow_lt_pow_left₀ 3 critRadius_pos.le (by rw [critRadius_pow_three]; exact hz3_lt)

private theorem evalAt_tSeries_lt_third {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 4 / 27) :
    (tSeries ℝ).evalAt x < 1 / 3 := by
  let g : ℝ → ℝ := fun u ↦ (tSeries ℝ).evalAt u
  have hrad : ((4 / 27 : ℝ≥0) : ℝ≥0∞) ≤
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦ PowerSeries.coeff n (tSeries ℝ)).radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hr_real : (r : ℝ) < 4 / 27 := by exact_mod_cast hr
    have hres : (tSeries ℝ).IsRestricted (r : ℝ) := by
      rcases eq_or_lt_of_le (NNReal.coe_nonneg r) with hr0 | hrpos
      · rw [← hr0, PowerSeries.isRestricted_iff']
        exact tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ by
          rw [zero_pow (by omega), mul_zero]
      · exact onOpenDisc_tSeries.isRestricted (by rwa [abs_of_pos hrpos])
    obtain ⟨C, _, hC⟩ := hres.exists_nonneg_norm_coeff_mul_pow_le
    exact FormalMultilinearSeries.le_radius_of_bound _ C fun n ↦ by
      simpa [FormalMultilinearSeries.ofScalars_norm] using hC n
  have hrad_pos : 0 < (FormalMultilinearSeries.ofScalars ℝ
      fun n ↦ PowerSeries.coeff n (tSeries ℝ)).radius :=
    lt_of_lt_of_le (by positivity) hrad
  have hg_an : AnalyticOnNhd ℝ g (Metric.ball 0 (4 / 27)) := by
    intro y hy
    have hy' : ‖y‖ₑ < ((4 / 27 : ℝ≥0) : ℝ≥0∞) := by
      rw [Metric.mem_ball, dist_zero_right] at hy
      rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by simpa using hy)
    have hps := (FormalMultilinearSeries.ofScalars ℝ
      fun n ↦ PowerSeries.coeff n (tSeries ℝ)).hasFPowerSeriesOnBall hrad_pos
    have heq : Set.EqOn (FormalMultilinearSeries.ofScalars ℝ
        fun n ↦ PowerSeries.coeff n (tSeries ℝ)).sum g (Metric.ball 0 (4 / 27)) :=
      fun u _ ↦ (PowerSeries.evalAt_eq_ofScalarsSum (tSeries ℝ) u).symm
    have hps' := hps.mono (by positivity) hrad
    have hmem : y ∈ Metric.eball 0 ((4 / 27 : ℝ≥0) : ℝ≥0∞) := by
      simpa [Metric.mem_eball, edist_zero_right] using hy'
    exact (hps'.analyticAt_of_mem hmem).congr
      (Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hy) fun u hu ↦ heq hu)
  have hg_cont : ContinuousOn g (Set.Icc 0 x) :=
    hg_an.continuousOn.mono fun u hu ↦ by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hu.1]
      exact hu.2.trans_lt hx1
  have hg0 : g 0 = 0 := by
    dsimp [g]
    rw [PowerSeries.evalAt_at_zero, Algebra.algebraMap_self, RingHom.id_apply,
      constantCoeff_tSeries]
  by_contra hnot
  have hge : 1 / 3 ≤ g x := not_lt.mp hnot
  have hmem : (1 / 3 : ℝ) ∈ Set.Icc (g 0) (g x) := ⟨by linarith [hg0], hge⟩
  obtain ⟨y, hyIcc, hy_eq⟩ := intermediate_value_Icc hx0 hg_cont hmem
  have hy_norm : ‖y‖ < 4 / 27 := by
    rw [Real.norm_of_nonneg hyIcc.1]
    exact hyIcc.2.trans_lt hx1
  have hpol : g y * (1 - g y) ^ 2 = y := by
    let S := PowerSeries.OnOpenDisc.subring ℝ (4 / 27)
    let tEl : S := ⟨tSeries ℝ, PowerSeries.OnOpenDisc.mem_subring.mpr onOpenDisc_tSeries⟩
    have hid : tEl * (1 - tEl) ^ 2 = PowerSeries.OnOpenDisc.polynomialHom Polynomial.X :=
      Subtype.ext (by simpa using tSeries_mul_one_sub_sq ℝ)
    have hev := congrArg (PowerSeries.OnOpenDisc.evalAtHom ℝ (R₀ := 4 / 27) (b := y) hy_norm) hid
    simp only [map_mul, map_pow, map_sub, map_one, PowerSeries.OnOpenDisc.evalAtHom_apply,
      PowerSeries.OnOpenDisc.coe_polynomialHom, Polynomial.coe_X, PowerSeries.evalAt_X] at hev
    exact hev
  rw [hy_eq] at hpol
  linarith [hyIcc.2, hx1]

private theorem evalAt_tSeriesZ_eq {t z : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3)
    (hz : z ^ 3 = t * (1 - t) ^ 2) : (tSeriesZ ℝ).evalAt z = t := by
  have hnorm : ‖z‖ < critRadius := norm_lt_critRadius ht0 ht1 hz
  have htz := (onOpenDisc_series 0).1
  let S := PowerSeries.OnOpenDisc.subring ℝ critRadius
  let tEl : S := ⟨tSeriesZ ℝ, PowerSeries.OnOpenDisc.mem_subring.mpr htz⟩
  have hid : tEl * (1 - tEl) ^ 2 =
      (PowerSeries.OnOpenDisc.polynomialHom Polynomial.X) ^ 3 :=
    Subtype.ext (by simpa using tSeriesZ_mul_one_sub_sq ℝ)
  have hev := congrArg
    (PowerSeries.OnOpenDisc.evalAtHom ℝ (R₀ := critRadius) (b := z) hnorm) hid
  have hpoly : (tSeriesZ ℝ).evalAt z * (1 - (tSeriesZ ℝ).evalAt z) ^ 2 = z ^ 3 := by
    simp only [map_mul, map_pow, map_sub, map_one, PowerSeries.OnOpenDisc.evalAtHom_apply,
      PowerSeries.OnOpenDisc.coe_polynomialHom, Polynomial.coe_X, PowerSeries.evalAt_X] at hev
    exact hev
  have hz3_lt : z ^ 3 < 4 / 27 := by
    rw [hz]
    have h4 : 0 < 4 - 27 * (t * (1 - t) ^ 2) := by
      rw [rpow_three_sub_mul_one_sub_sq]
      have h13 : 0 < 1 - 3 * t := by linarith
      have h43 : 0 < 4 - 3 * t := by linarith
      positivity
    linarith
  have hx0 : 0 ≤ z ^ 3 := by
    rw [hz]
    have h1t : 0 < 1 - t := by linarith
    positivity
  have heval_eq : (tSeriesZ ℝ).evalAt z = (tSeries ℝ).evalAt (z ^ 3) := by
    have hsumZ := htz.hasSum_evalAt hnorm
    have hsumX := onOpenDisc_tSeries.hasSum_evalAt (b := z ^ 3)
      (by rwa [Real.norm_of_nonneg hx0])
    have hinj : Function.Injective (fun m : ℕ ↦ 3 * m) := fun _ _ h ↦
      Nat.eq_of_mul_eq_mul_left (by decide) h
    have hsumZ' : HasSum (fun m : ℕ ↦ PowerSeries.coeff m (tSeries ℝ) * (z ^ 3) ^ m)
        ((tSeriesZ ℝ).evalAt z) := by
      refine ((hinj.hasSum_iff fun n hn ↦ ?_).mpr
        (hsumZ.congr_fun fun _ ↦ (smul_eq_mul _ _).symm)).congr_fun fun k ↦ ?_
      · simp only [coeff_tSeriesZ]
        by_cases h3 : 3 ∣ n
        · obtain ⟨m, hm⟩ := h3
          exact absurd ⟨m, hm.symm⟩ hn
        · rw [ite_eq_right h3, zero_mul]
      · simp only [Function.comp_apply, coeff_tSeriesZ, ite_eq_left (dvd_mul_right 3 k),
          Nat.mul_div_cancel_left k (Nat.succ_pos 2), pow_mul]
    exact hsumZ'.unique (by simpa [smul_eq_mul] using hsumX)
  have hlt : (tSeriesZ ℝ).evalAt z < 1 / 3 := by
    rw [heval_eq]
    exact evalAt_tSeries_lt_third hx0 hz3_lt
  have hfac : ((tSeriesZ ℝ).evalAt z - t) *
      ((tSeriesZ ℝ).evalAt z ^ 2 - (2 - t) * (tSeriesZ ℝ).evalAt z + (1 - t) ^ 2) = 0 := by
    linear_combination hpoly + hz
  rcases mul_eq_zero.mp hfac with h0 | hquad
  · linarith
  · exfalso
    set τ := (tSeriesZ ℝ).evalAt z
    have hnn : 0 ≤ τ := by
      dsimp [τ]
      rw [PowerSeries.evalAt_def]
      refine tsum_nonneg fun n ↦ ?_
      rw [smul_eq_mul, coeff_tSeriesZ]
      split_ifs with h3
      · have hpos : 0 ≤ PowerSeries.coeff (n / 3) (tSeries ℝ) := by
          rcases hm : n / 3 with _ | m
          · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_tSeries]
          · have hlb := PowerSeries.coeff_succ_lagrangeSeries ((PowerSeries.mk 1 : ℝ⟦X⟧) ^ 2)
              (isUnit_constantCoeff_mk_one_sq ℝ) m
            rw [← tSeries_def] at hlb
            rw [hlb, ← pow_mul, show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
              PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_mk]
            positivity
        have hz_pos : 0 ≤ z := by
          by_contra h
          have : z ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) (le_of_not_ge h)
          have h1t : 0 < 1 - t := by linarith
          linarith [show 0 < z ^ 3 by rw [hz]; positivity]
        exact mul_nonneg hpos (pow_nonneg hz_pos n)
      · simp
    have hquad_pos : 0 < τ ^ 2 - (2 - t) * τ + (1 - t) ^ 2 := by
      have hid : τ ^ 2 - (2 - t) * τ + (1 - t) ^ 2 =
          (1 / 3 - τ) * (5 / 3 - t - τ) + (1 - 3 * t) * (4 - 3 * t) / 9 := by ring
      rw [hid]
      have ha : 0 < 1 / 3 - τ := by linarith
      have hb : 0 < 5 / 3 - t - τ := by linarith
      have hc : 0 < 1 - 3 * t := by linarith
      have hd : 0 < 4 - 3 * t := by linarith
      positivity
    linarith

end OpenDiscConvergence

section RealAnalyticEvaluation

/-- Summability of $\sum_{n \ge 0} a_{n,k} z^n$ for $0 < t < 1 / 3$ and $z^3 = t(1 - t)^2$. -/
theorem summable_aSeq_mul_pow {t z : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3)
    (hz : z ^ 3 = t * (1 - t) ^ 2) (k : ℕ) :
    Summable fun n : ℕ ↦ (aSeq n k : ℝ) * z ^ n := by
  simpa [smul_eq_mul, coeff_fSeries] using
    (onOpenDisc_series k).2.2.1.hasSum_evalAt (norm_lt_critRadius ht0 ht1 hz) |>.summable

/-- Closed-form sum $\sum_{n \ge 0} a_{n,k} z^n = t^k / (z^k (1 - t))$ for $0 < t < 1 / 3$ and
$z^3 = t(1 - t)^2$ (`main.tex:295`). -/
theorem tsum_aSeq_mul_pow_eq {t z : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3)
    (hz : z ^ 3 = t * (1 - t) ^ 2) (k : ℕ) :
    (∑' n : ℕ, (aSeq n k : ℝ) * z ^ n) = t ^ k / (z ^ k * (1 - t)) := by
  have hnorm : ‖z‖ < critRadius := norm_lt_critRadius ht0 ht1 hz
  have hz0 : z ≠ 0 := ne_zero_of_cube_eq ht0 ht1 hz
  have hsum := (onOpenDisc_series k).2.2.1.hasSum_evalAt hnorm
  have htsum : (∑' n : ℕ, (aSeq n k : ℝ) * z ^ n) = (fSeries ℝ k).evalAt z := by
    simpa [smul_eq_mul, coeff_fSeries] using hsum.tsum_eq
  let S := PowerSeries.OnOpenDisc.subring ℝ critRadius
  let fEl : S := ⟨fSeries ℝ k, PowerSeries.OnOpenDisc.mem_subring.mpr (onOpenDisc_series k).2.2.1⟩
  let tEl : S := ⟨tSeriesZ ℝ, PowerSeries.OnOpenDisc.mem_subring.mpr (onOpenDisc_series 0).1⟩
  have hid : (PowerSeries.OnOpenDisc.polynomialHom Polynomial.X) ^ k * (1 - tEl) * fEl =
      tEl ^ k := Subtype.ext (by simpa using (fSeries_eq_closed ℝ k).2)
  have hev := congrArg
    (PowerSeries.OnOpenDisc.evalAtHom ℝ (R₀ := critRadius) (b := z) hnorm) hid
  simp only [map_mul, map_pow, map_sub, map_one, PowerSeries.OnOpenDisc.evalAtHom_apply,
    PowerSeries.OnOpenDisc.coe_polynomialHom, Polynomial.coe_X, PowerSeries.evalAt_X] at hev
  dsimp only [fEl, tEl] at hev
  rw [evalAt_tSeriesZ_eq ht0 ht1 hz] at hev
  rw [htsum]
  have hden : z ^ k * (1 - t) ≠ 0 := mul_ne_zero (pow_ne_zero k hz0) (by linarith)
  exact eq_div_of_mul_eq hden (by linarith)

/-- Bridge to Section 2 Cramer limit (`main.tex:293–296`): for $0 < t < 1 / 3$ and
$z^3 = t(1 - t)^2$, the $h \to \infty$ Cramer quotient converges to $\sum_{n \ge 0} a_{n,i} z^n$. -/
theorem tendsto_cramer_prodingerStarMat_div_eq_tsum_aSeq {t z : ℝ} (ht0 : 0 < t)
    (ht1 : t < 1 / 3) (hz : z ^ 3 = t * (1 - t) ^ 2) (i : ℕ) :
    Tendsto (fun h : ℕ ↦
      (if hn : i < h then
        ((prodingerStarMat z h).cramer (Pi.single ⟨0, Nat.zero_lt_of_lt hn⟩ 1)) ⟨i, hn⟩
      else 0) / prodingerStarDet z h)
      atTop (𝓝 (∑' n : ℕ, (aSeq n i : ℝ) * z ^ n)) := by
  have hz0 : z ≠ 0 := ne_zero_of_cube_eq ht0 ht1 hz
  rw [tsum_aSeq_mul_pow_eq ht0 ht1 hz i]
  exact tendsto_cramer_prodingerStarMat_div ht0 ht1 hz hz0 i

/-- Summability of $\sum_{n \ge 0} b_{n,k} z^n$ for $0 < t < 1 / 3$ and $z^3 = t(1 - t)^2$. -/
theorem summable_bSeq_mul_pow {t z : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3)
    (hz : z ^ 3 = t * (1 - t) ^ 2) (k : ℕ) :
    Summable fun n : ℕ ↦ (bSeq n k : ℝ) * z ^ n := by
  simpa [smul_eq_mul, coeff_gSeries] using
    (onOpenDisc_series k).2.2.2.1.hasSum_evalAt (norm_lt_critRadius ht0 ht1 hz) |>.summable

/-- Closed-form sum $\sum_{n \ge 0} b_{n,k} z^n = t^{k+1} / z^{k+2}$ for $0 < t < 1 / 3$ and
$z^3 = t(1 - t)^2$ (`main.tex:303`). -/
theorem tsum_bSeq_mul_pow_eq {t z : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3)
    (hz : z ^ 3 = t * (1 - t) ^ 2) (k : ℕ) :
    (∑' n : ℕ, (bSeq n k : ℝ) * z ^ n) = t ^ (k + 1) / z ^ (k + 2) := by
  have hnorm : ‖z‖ < critRadius := norm_lt_critRadius ht0 ht1 hz
  have hz0 : z ≠ 0 := ne_zero_of_cube_eq ht0 ht1 hz
  have hsum := (onOpenDisc_series k).2.2.2.1.hasSum_evalAt hnorm
  have htsum : (∑' n : ℕ, (bSeq n k : ℝ) * z ^ n) = (gSeries ℝ k).evalAt z := by
    simpa [smul_eq_mul, coeff_gSeries] using hsum.tsum_eq
  let S := PowerSeries.OnOpenDisc.subring ℝ critRadius
  let gEl : S := ⟨gSeries ℝ k, PowerSeries.OnOpenDisc.mem_subring.mpr (onOpenDisc_series k).2.2.2.1⟩
  let tEl : S := ⟨tSeriesZ ℝ, PowerSeries.OnOpenDisc.mem_subring.mpr (onOpenDisc_series 0).1⟩
  have hid : (PowerSeries.OnOpenDisc.polynomialHom Polynomial.X) ^ (k + 2) * gEl =
      tEl ^ (k + 1) := Subtype.ext (by simpa using (gSeries_eq_closed ℝ k).2)
  have hev := congrArg
    (PowerSeries.OnOpenDisc.evalAtHom ℝ (R₀ := critRadius) (b := z) hnorm) hid
  simp only [map_mul, map_pow, PowerSeries.OnOpenDisc.evalAtHom_apply,
    PowerSeries.OnOpenDisc.coe_polynomialHom, Polynomial.coe_X, PowerSeries.evalAt_X] at hev
  dsimp only [gEl, tEl] at hev
  rw [evalAt_tSeriesZ_eq ht0 ht1 hz] at hev
  rw [htsum]
  exact eq_div_of_mul_eq (pow_ne_zero _ hz0) (by linarith)

/-- Summability of $\sum_{n \ge 0} d_{n,k} z^n$ for $0 < t < 1 / 3$ and $z^3 = t(1 - t)^2$. -/
theorem summable_dSeq_mul_pow {t z : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3)
    (hz : z ^ 3 = t * (1 - t) ^ 2) (k : ℕ) :
    Summable fun n : ℕ ↦ (dSeq n k : ℝ) * z ^ n := by
  simpa [smul_eq_mul, coeff_psiSeries] using
    (onOpenDisc_series k).2.2.2.2.2.hasSum_evalAt (norm_lt_critRadius ht0 ht1 hz) |>.summable

/-- Binet closed-form sum for $\sum_{n \ge 0} d_{n,k} z^n$ for $0 < t < 1 / 3$ and
$z^3 = t(1 - t)^2$ (`main.tex:413–414`). -/
theorem tsum_dSeq_mul_pow_eq {t z : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3)
    (hz : z ^ 3 = t * (1 - t) ^ 2) (k : ℕ) :
    (∑' n : ℕ, (dSeq n k : ℝ) * z ^ n) =
      t ^ (k + 1) / (z ^ (2 * k + 1) * (1 - t)) *
        ((mu3 t ^ (k + 1) - mu2 t ^ (k + 1)) / (mu3 t - mu2 t)) := by
  have hnorm : ‖z‖ < critRadius := norm_lt_critRadius ht0 ht1 hz
  have hz0 : z ≠ 0 := ne_zero_of_cube_eq ht0 ht1 hz
  have hsum := (onOpenDisc_series k).2.2.2.2.2.hasSum_evalAt hnorm
  have htsum : (∑' n : ℕ, (dSeq n k : ℝ) * z ^ n) = (psiSeries ℝ k).evalAt z := by
    simpa [smul_eq_mul, coeff_psiSeries] using hsum.tsum_eq
  let S := PowerSeries.OnOpenDisc.subring ℝ critRadius
  let psiEl : S := ⟨psiSeries ℝ k, PowerSeries.OnOpenDisc.mem_subring.mpr
    (onOpenDisc_series k).2.2.2.2.2⟩
  let tEl : S := ⟨tSeriesZ ℝ, PowerSeries.OnOpenDisc.mem_subring.mpr (onOpenDisc_series 0).1⟩
  have hbin : dicksonTwoT t k = (mu3 t ^ (k + 1) - mu2 t ^ (k + 1)) / (mu3 t - mu2 t) := by
    have htau := tauDiffSeq_eq_dickson z t hz (Nat.succ_pos k)
    rw [Nat.add_one_sub_one] at htau
    rw [dicksonTwoT_def, ← htau, tauDiffSeq_eq_binet ht0 ht1 hz (k + 1), mu3_sub_mu2]
  have hid : (PowerSeries.OnOpenDisc.polynomialHom Polynomial.X) ^ (2 * k + 1) *
      (1 - tEl) * psiEl = tEl ^ (k + 1) * dicksonTwoT tEl k := by
    refine Subtype.ext ?_
    have he := psiSeries_eq_closed ℝ k
    have hsub : ((dicksonTwoT tEl k : S) : ℝ⟦X⟧) = dicksonTwoT (tSeriesZ ℝ) k :=
      map_dicksonTwoT S.subtype tEl k
    simpa [psiEl, tEl, PowerSeries.OnOpenDisc.coe_polynomialHom, Polynomial.coe_X, hsub] using he
  have hev := congrArg
    (PowerSeries.OnOpenDisc.evalAtHom ℝ (R₀ := critRadius) (b := z) hnorm) hid
  simp only [map_mul, map_pow, map_sub, map_one, PowerSeries.OnOpenDisc.evalAtHom_apply,
    PowerSeries.OnOpenDisc.coe_polynomialHom, Polynomial.coe_X, PowerSeries.evalAt_X,
    map_dicksonTwoT] at hev
  dsimp only [psiEl, tEl] at hev
  rw [evalAt_tSeriesZ_eq ht0 ht1 hz, hbin] at hev
  rw [htsum]
  have hden : z ^ (2 * k + 1) * (1 - t) ≠ 0 := mul_ne_zero (pow_ne_zero _ hz0) (by linarith)
  rw [div_mul_eq_mul_div]
  exact eq_div_of_mul_eq hden (by linarith)

/-- Bridge to Section 3 Cramer limit (`main.tex:394–396, 413–414`): for $0 < t < 1 / 3$ and
$z^3 = t(1 - t)^2$, multiplying the $n \to \infty$ Cramer quotient by $z^2 / (1 - t)$ yields
$\sum_{n \ge 0} d_{n,k} z^n$. -/
theorem tendsto_cramer_prodingerTransMat_div_eq_tsum_dSeq {t z : ℝ} (ht0 : 0 < t)
    (ht1 : t < 1 / 3) (hz : z ^ 3 = t * (1 - t) ^ 2) (k : ℕ) :
    Tendsto (fun n : ℕ ↦
      z ^ 2 / (1 - t) *
        ((if hn : k < n then
          ((prodingerTransMat z n).cramer (Pi.single ⟨0, Nat.zero_lt_of_lt hn⟩ 1)) ⟨k, hn⟩
        else 0) / prodingerDet z n))
      atTop (𝓝 (∑' n : ℕ, (dSeq n k : ℝ) * z ^ n)) := by
  have hz0 : z ≠ 0 := ne_zero_of_cube_eq ht0 ht1 hz
  have hlim := (tendsto_const_nhds (x := z ^ 2 / (1 - t))).mul
    (tendsto_cramer_prodingerTransMat_div ht0 ht1 hz hz0 (i := k + 1) (Nat.succ_pos k))
  simp only [Nat.add_sub_cancel] at hlim
  refine hlim.congr' (Eventually.of_forall fun _ ↦ rfl) |>.mono_right ?_
  have hval : z ^ 2 / (1 - t) *
      (t ^ (k + 1) / z ^ (2 * (k + 1) + 1) *
        ((mu3 t ^ (k + 1) - mu2 t ^ (k + 1)) / radW t)) =
      ∑' n : ℕ, (dSeq n k : ℝ) * z ^ n := by
    rw [tsum_dSeq_mul_pow_eq ht0 ht1 hz k, mu3_sub_mu2]
    have hpow : z ^ (2 * (k + 1) + 1) = z ^ 2 * z ^ (2 * k + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    have h1t : 1 - t ≠ 0 := by linarith
    have hz2k1 : z ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ hz0
    field_simp [hz0, h1t, hz2k1]
  rw [hval]

/-- Summability of $\sum_{n \ge 0} c_{n,k} z^n$ for $0 < t < 1 / 3$ and $z^3 = t(1 - t)^2$. -/
theorem summable_cSeq_mul_pow {t z : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3)
    (hz : z ^ 3 = t * (1 - t) ^ 2) (k : ℕ) :
    Summable fun n : ℕ ↦ (cSeq n k : ℝ) * z ^ n := by
  simpa [smul_eq_mul, coeff_phiSeries] using
    (onOpenDisc_series k).2.2.2.2.1.hasSum_evalAt (norm_lt_critRadius ht0 ht1 hz) |>.summable

/-- Closed-form sum $\sum_{n \ge 0} c_{n,0} z^n = 1 / (1 - t)$ for $0 < t < 1 / 3$ and
$z^3 = t(1 - t)^2$ (`main.tex:420`). -/
theorem tsum_cSeq_mul_pow_zero_eq {t z : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3)
    (hz : z ^ 3 = t * (1 - t) ^ 2) :
    (∑' n : ℕ, (cSeq n 0 : ℝ) * z ^ n) = 1 / (1 - t) := by
  simp_rw [← aSeq_zero_eq_cSeq_zero]
  simpa using tsum_aSeq_mul_pow_eq ht0 ht1 hz 0

/-- Relation expressing $\sum_{n \ge 0} c_{n,k+1} z^n$ in terms of $\sum_{n \ge 0} d_{n,k} z^n$
and (for $k \ge 1$) $\sum_{n \ge 0} d_{n,k-1} z^n$ for $0 < t < 1 / 3$ and $z^3 = t(1 - t)^2$
(`main.tex:418–419`). -/
theorem tsum_cSeq_mul_pow_succ_eq {t z : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3)
    (hz : z ^ 3 = t * (1 - t) ^ 2) (k : ℕ) :
    (∑' n : ℕ, (cSeq n (k + 1) : ℝ) * z ^ n) =
      1 / z * (∑' n : ℕ, (dSeq n k : ℝ) * z ^ n) -
        if k = 0 then 0 else ∑' n : ℕ, (dSeq n (k - 1) : ℝ) * z ^ n := by
  have hnorm : ‖z‖ < critRadius := norm_lt_critRadius ht0 ht1 hz
  have hz0 : z ≠ 0 := ne_zero_of_cube_eq ht0 ht1 hz
  have hc_sum := (onOpenDisc_series (k + 1)).2.2.2.2.1.hasSum_evalAt hnorm
  have hd_sum := (onOpenDisc_series k).2.2.2.2.2.hasSum_evalAt hnorm
  have hc_tsum : (∑' n : ℕ, (cSeq n (k + 1) : ℝ) * z ^ n) = (phiSeries ℝ (k + 1)).evalAt z := by
    simpa [smul_eq_mul, coeff_phiSeries] using hc_sum.tsum_eq
  have hd_tsum : (∑' n : ℕ, (dSeq n k : ℝ) * z ^ n) = (psiSeries ℝ k).evalAt z := by
    simpa [smul_eq_mul, coeff_psiSeries] using hd_sum.tsum_eq
  let S := PowerSeries.OnOpenDisc.subring ℝ critRadius
  cases k with
  | zero =>
    let phiEl : S := ⟨phiSeries ℝ 1, PowerSeries.OnOpenDisc.mem_subring.mpr
      (onOpenDisc_series 1).2.2.2.2.1⟩
    let psiEl : S := ⟨psiSeries ℝ 0, PowerSeries.OnOpenDisc.mem_subring.mpr
      (onOpenDisc_series 0).2.2.2.2.2⟩
    have hid : PowerSeries.OnOpenDisc.polynomialHom Polynomial.X * phiEl = psiEl :=
      Subtype.ext (by simpa using phiSeries_succ_eq_psiSeries ℝ 0)
    have hev := congrArg
      (PowerSeries.OnOpenDisc.evalAtHom ℝ (R₀ := critRadius) (b := z) hnorm) hid
    simp only [map_mul, PowerSeries.OnOpenDisc.evalAtHom_apply,
      PowerSeries.OnOpenDisc.coe_polynomialHom, Polynomial.coe_X, PowerSeries.evalAt_X] at hev
    dsimp only [phiEl, psiEl] at hev
    rw [hc_tsum, hd_tsum, ite_eq_left rfl, sub_zero, one_div_mul_eq_div]
    exact eq_div_of_mul_eq hz0 (by linarith)
  | succ k' =>
    let phiEl : S := ⟨phiSeries ℝ (k' + 2), PowerSeries.OnOpenDisc.mem_subring.mpr
      (onOpenDisc_series (k' + 2)).2.2.2.2.1⟩
    let psiEl1 : S := ⟨psiSeries ℝ (k' + 1), PowerSeries.OnOpenDisc.mem_subring.mpr
      (onOpenDisc_series (k' + 1)).2.2.2.2.2⟩
    let psiEl0 : S := ⟨psiSeries ℝ k', PowerSeries.OnOpenDisc.mem_subring.mpr
      (onOpenDisc_series k').2.2.2.2.2⟩
    have hid : PowerSeries.OnOpenDisc.polynomialHom Polynomial.X * phiEl =
        psiEl1 - PowerSeries.OnOpenDisc.polynomialHom Polynomial.X * psiEl0 :=
      Subtype.ext (by simpa using phiSeries_succ_eq_psiSeries ℝ (k' + 1))
    have hev := congrArg
      (PowerSeries.OnOpenDisc.evalAtHom ℝ (R₀ := critRadius) (b := z) hnorm) hid
    simp only [map_mul, map_sub, PowerSeries.OnOpenDisc.evalAtHom_apply,
      PowerSeries.OnOpenDisc.coe_polynomialHom, Polynomial.coe_X, PowerSeries.evalAt_X] at hev
    dsimp only [phiEl, psiEl1, psiEl0] at hev
    have hd0_tsum : (∑' n : ℕ, (dSeq n k' : ℝ) * z ^ n) = (psiSeries ℝ k').evalAt z := by
      simpa [smul_eq_mul, coeff_psiSeries] using
        ((onOpenDisc_series k').2.2.2.2.2.hasSum_evalAt hnorm).tsum_eq
    rw [hc_tsum, hd_tsum, ite_eq_right (Nat.succ_ne_zero k'), Nat.add_sub_cancel, hd0_tsum]
    field_simp [hz0]
    linarith

end RealAnalyticEvaluation

end Papers.arxiv_2012_01178
