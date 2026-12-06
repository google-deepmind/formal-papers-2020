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
public import Papers.arxiv_2009_01800.Defs
public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Cumulative Past Inaccuracy for Concomitants of Generalized Order Statistics

This module formalizes Section 2.1 of S. Daneshi, A. Nezakati, S. Tahmasebi, and M. Longobardi,
*Inaccuracy measures for concomitants of generalized order statistics in Morgenstern family*
(`arXiv:2009.01800v1`):

- **General GOS CPI formula (Eq. (22))**: `cpi_concomitantGOSCdf_integral`,
  `cpi_concomitantGOSCdf`, and `cpi_concomitantGOSCdf_cdf` (expressing $\mathcal{CE}(Y_{(2:2)})$
  via `InformationTheory.maxOrderStatMeasure 2 μ`).
- **Reverse CPI representation (Remark 4)**: `cpi_parent_concomitantGOSCdf`, expressing
  $I(F_Y, G_{[r,n,m,k]})$ in terms of $\mathcal{CE}(Y)$ and an expectation under
  `TauCeti.Probability.uniformMeasure 0 1`.
- **Case 1 (Order statistics) and Proposition 1**: `cpi_concomitantOrderStatCdf_integral`,
  `cpi_concomitantOrderStatCdf`, `cpi_concomitantOrderStatCdf_cdf`,
  `cpi_concomitantOrderStatCdf_le_cumulativeEntropy`,
  `cumulativeEntropy_le_cpi_concomitantOrderStatCdf`, and their `ProbabilityTheory.cdf` forms.
- **Case 2 (Upper record values) and Proposition 2**: `cpi_concomitantRecordCdf_integral`,
  `cpi_concomitantRecordCdf`, `cpi_concomitantRecordCdf_cdf`,
  `cpi_concomitantRecordCdf_le_cumulativeEntropy`, `cumulativeEntropy_le_cpi_concomitantRecordCdf`,
  and their `ProbabilityTheory.cdf` forms.

Worked examples for MTBUD, GBED, and Morgenstern bivariate inverse Weibull distributions
(Examples 7–9) are formalized in `Papers.arxiv_2009_01800.CumulativePastInaccuracyExamples`.

All proofs rely solely on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2009_01800

open Filter MeasureTheory Set Topology

/-! ### General GOS cumulative past inaccuracy (Eq. (22)) -/

private lemma integrableOn_Ioi_sq_mul_log {FY : ℝ → ℝ}
    (hFm : AEMeasurable FY (volume.restrict (Set.Ioi (0 : ℝ))))
    (hFY : ∀ y ∈ Set.Ioi (0 : ℝ), FY y ∈ Set.Icc (0 : ℝ) 1)
    (hint : IntegrableOn (fun y ↦ FY y * Real.log (FY y)) (Set.Ioi 0)) :
    IntegrableOn (fun y ↦ FY y ^ 2 * Real.log (FY y)) (Set.Ioi 0) := by
  have h2 := InformationTheory.integrableOn_Ioi_sq_mul_log_of_mem_Icc hFm hFY hint
  have heq : (fun y ↦ FY y ^ 2 * Real.log (FY y)) =
      fun y ↦ (1 / 2 : ℝ) * (FY y ^ 2 * Real.log (FY y ^ 2)) := by
    ext y
    rw [Real.log_pow, Nat.cast_ofNat]
    ring
  rw [heq]
  exact h2.const_mul (1 / 2)

/-- Intermediate integral expansion of the cumulative past inaccuracy $I(G_{[r,n,m,k]}, F_Y)$
in terms of $\mathcal{CE}(F_Y)$ and $\int_0^\infty F_Y(y)^2 \log F_Y(y)\,dy$. -/
theorem cpi_concomitantGOSCdf_integral {FY : ℝ → ℝ} (α : ℝ) (r n : ℕ) (m k : ℝ)
    (hFm : AEMeasurable FY (volume.restrict (Set.Ioi (0 : ℝ))))
    (hFY : ∀ y ∈ Set.Ioi (0 : ℝ), FY y ∈ Set.Icc (0 : ℝ) 1)
    (hint : IntegrableOn (fun y ↦ FY y * Real.log (FY y)) (Set.Ioi 0)) :
    InformationTheory.cumulativePastInaccuracy (concomitantGOSCdf FY α r n m k) FY =
      (1 + α * gosCStar r n m k) * InformationTheory.cumulativeEntropyFun FY +
        α * gosCStar r n m k * ∫ y in Set.Ioi (0 : ℝ), FY y ^ 2 * Real.log (FY y) := by
  have hsq : IntegrableOn (fun y ↦ FY y ^ 2 * Real.log (FY y)) (Set.Ioi 0) :=
    integrableOn_Ioi_sq_mul_log hFm hFY hint
  rw [InformationTheory.cumulativePastInaccuracy_def, InformationTheory.cumulativeEntropyFun_def]
  have heq : (fun y ↦ concomitantGOSCdf FY α r n m k y * Real.log (FY y)) =
      fun y ↦ (1 + α * gosCStar r n m k) * (FY y * Real.log (FY y)) -
        (α * gosCStar r n m k) * (FY y ^ 2 * Real.log (FY y)) := by
    ext y
    rw [concomitantGOSCdf_apply]
    ring
  rw [heq, integral_sub (hint.const_mul _) (hsq.const_mul _),
    integral_const_mul, integral_const_mul]
  ring

/-- Cumulative past inaccuracy $I(G_{[r,n,m,k]}, F_Y)$ expressed via $\mathcal{CE}(F_Y)$ and
$\mathcal{CE}(F_Y^2)$. -/
theorem cpi_concomitantGOSCdf {FY : ℝ → ℝ} (α : ℝ) (r n : ℕ) (m k : ℝ)
    (hFm : AEMeasurable FY (volume.restrict (Set.Ioi (0 : ℝ))))
    (hFY : ∀ y ∈ Set.Ioi (0 : ℝ), FY y ∈ Set.Icc (0 : ℝ) 1)
    (hint : IntegrableOn (fun y ↦ FY y * Real.log (FY y)) (Set.Ioi 0)) :
    InformationTheory.cumulativePastInaccuracy (concomitantGOSCdf FY α r n m k) FY =
      (1 + α * gosCStar r n m k) * InformationTheory.cumulativeEntropyFun FY -
        (α / 2) * gosCStar r n m k *
          InformationTheory.cumulativeEntropyFun (fun y ↦ FY y ^ 2) := by
  rw [cpi_concomitantGOSCdf_integral α r n m k hFm hFY hint,
    InformationTheory.cumulativeEntropyFun_sq_eq (fun y hy ↦ (hFY y hy).1)]
  ring

/-- Cumulative past inaccuracy $I(G_{[r,n,m,k]}, F_Y)$ for a probability measure $\mu$ on
$\mathbb{R}$, identifying $\mathcal{CE}(Y_{(2:2)})$ with
`InformationTheory.maxOrderStatMeasure 2 μ`. -/
theorem cpi_concomitantGOSCdf_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (α : ℝ) (r n : ℕ) (m k : ℝ)
    (hint : IntegrableOn
      (fun y ↦ ProbabilityTheory.cdf μ y * Real.log (ProbabilityTheory.cdf μ y))
      (Set.Ioi 0)) :
    InformationTheory.cumulativePastInaccuracy
        (concomitantGOSCdf (ProbabilityTheory.cdf μ) α r n m k)
        (ProbabilityTheory.cdf μ) =
      (1 + α * gosCStar r n m k) *
          InformationTheory.cumulativeEntropyFun (ProbabilityTheory.cdf μ) -
        (α / 2) * gosCStar r n m k *
          InformationTheory.cumulativeEntropyFun
            (ProbabilityTheory.cdf (PaperLib.InformationTheory.maxOrderStatMeasure 2 μ)) := by
  rw [InformationTheory.cumulativeEntropyFun_maxOrderStatMeasure_two]
  exact cpi_concomitantGOSCdf α r n m k
    (ProbabilityTheory.monotone_cdf μ).measurable.aemeasurable
    (fun y _ ↦ ⟨ProbabilityTheory.cdf_nonneg μ y, ProbabilityTheory.cdf_le_one μ y⟩) hint

private lemma cpi_concomitantGOSCdf_sub_cumulativeEntropy {FY : ℝ → ℝ} (α : ℝ) (r n : ℕ) (m k : ℝ)
    (hFm : AEMeasurable FY (volume.restrict (Set.Ioi (0 : ℝ))))
    (hFY : ∀ y ∈ Set.Ioi (0 : ℝ), FY y ∈ Set.Icc (0 : ℝ) 1)
    (hint : IntegrableOn (fun y ↦ FY y * Real.log (FY y)) (Set.Ioi 0)) :
    InformationTheory.cumulativePastInaccuracy (concomitantGOSCdf FY α r n m k) FY -
        InformationTheory.cumulativeEntropyFun FY =
      (α * gosCStar r n m k) *
        (InformationTheory.cumulativeEntropyFun FY -
          (1 / 2 : ℝ) * InformationTheory.cumulativeEntropyFun (fun y ↦ FY y ^ 2)) := by
  rw [cpi_concomitantGOSCdf α r n m k hFm hFY hint]
  ring

private lemma cumulativeEntropy_sub_half_sq_nonneg {FY : ℝ → ℝ}
    (hFY : ∀ y ∈ Set.Ioi (0 : ℝ), FY y ∈ Set.Icc (0 : ℝ) 1)
    (hint : IntegrableOn (fun y ↦ FY y * Real.log (FY y)) (Set.Ioi 0)) :
    0 ≤ InformationTheory.cumulativeEntropyFun FY -
      (1 / 2 : ℝ) * InformationTheory.cumulativeEntropyFun (fun y ↦ FY y ^ 2) := by
  linarith [InformationTheory.cumulativeEntropyFun_sq_le_two_mul hFY hint]

/-! ### Reverse cumulative past inaccuracy (Remark 4) -/

private lemma abs_mul_gosCStar_lt_one {α : ℝ} {r n : ℕ} {m k : ℝ}
    (hα : |α| ≤ 1) (hr : 1 ≤ r)
    (hγ : ∀ j ∈ Finset.Icc 1 r, 0 < gosGamma n m k j) :
    |α * gosCStar r n m k| < 1 := by
  have hc : |gosCStar r n m k| < 1 := abs_gosCStar_lt_one hr hγ
  rw [abs_mul]
  by_cases hα0 : |α| = 0
  · rw [hα0, zero_mul]
    exact zero_lt_one
  · have hαpos : 0 < |α| := lt_of_le_of_ne (abs_nonneg α) (Ne.symm hα0)
    calc
      |α| * |gosCStar r n m k| < |α| * 1 := mul_lt_mul_of_pos_left hc hαpos
      _ = |α| := mul_one _
      _ ≤ 1 := hα

private lemma abs_mul_log_one_add_le {c u : ℝ} (hc : |c| < 1) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    |u * Real.log (1 + c * (1 - u))| ≤ (|c| / (1 - |c|)) * -(u * Real.log u) := by
  have h1c_pos : 0 < 1 - |c| := sub_pos.mpr hc
  have h1c_le : 1 - |c| ≤ 1 := by linarith [abs_nonneg c]
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  have hu1_le : 1 - u ≤ 1 := by linarith [hu.1]
  set t : ℝ := c * (1 - u)
  have ht_abs : |t| = |c| * (1 - u) := by
    rw [abs_mul, abs_of_pos hu1]
  have ht_le : |t| ≤ |c| := by
    rw [ht_abs]
    nlinarith [abs_nonneg c]
  have h1t_ge : 1 - |c| ≤ 1 + t := by
    have hlow : -|t| ≤ t := neg_abs_le t
    linarith
  have h1t_pos : 0 < 1 + t := lt_of_lt_of_le h1c_pos h1t_ge
  have hlog_bound : |Real.log (1 + t)| ≤ |t| / (1 - |c|) := by
    by_cases ht0 : 0 ≤ t
    · have hlog_nn : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
      rw [abs_of_nonneg hlog_nn]
      have h1 : Real.log (1 + t) ≤ t := by
        linarith [Real.log_le_sub_one_of_pos h1t_pos]
      have h2 : t ≤ |t| / (1 - |c|) := by
        rw [abs_of_nonneg ht0, le_div_iff₀ h1c_pos]
        nlinarith
      exact h1.trans h2
    · push Not at ht0
      have hlog_np : Real.log (1 + t) ≤ 0 := Real.log_nonpos h1t_pos.le (by linarith)
      rw [abs_of_nonpos hlog_np, ← Real.log_inv]
      have h1 : Real.log (1 + t)⁻¹ ≤ (1 + t)⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr h1t_pos)
      have h2 : (1 + t)⁻¹ - 1 = |t| / (1 + t) := by
        rw [abs_of_neg ht0]
        field_simp [h1t_pos.ne']
        ring
      have h3 : |t| / (1 + t) ≤ |t| / (1 - |c|) :=
        div_le_div_of_nonneg_left (abs_nonneg t) h1c_pos h1t_ge
      linarith
  have hlog_u : 1 - u ≤ -Real.log u := by
    linarith [Real.log_le_sub_one_of_pos hu.1]
  have hu_mul : u * (1 - u) ≤ -(u * Real.log u) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_u hu.1.le
    linarith
  calc
    |u * Real.log (1 + t)| = u * |Real.log (1 + t)| := by
      rw [abs_mul, abs_of_pos hu.1]
    _ ≤ u * (|t| / (1 - |c|)) := mul_le_mul_of_nonneg_left hlog_bound hu.1.le
    _ = (|c| / (1 - |c|)) * (u * (1 - u)) := by
      rw [ht_abs]
      ring
    _ ≤ (|c| / (1 - |c|)) * -(u * Real.log u) :=
      mul_le_mul_of_nonneg_left hu_mul (div_nonneg (abs_nonneg c) h1c_pos.le)

private lemma strictMonoOn_Ici_of_hasDerivAt_pos {FY fY : ℝ → ℝ}
    (hcont : ContinuousOn FY (Set.Ici 0))
    (hderiv : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt FY (fY y) y)
    (hfpos : ∀ y ∈ Set.Ioi (0 : ℝ), 0 < fY y) :
    StrictMonoOn FY (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont fun y hy ↦ ?_
  rw [interior_Ici] at hy
  rw [(hderiv y hy).deriv]
  exact hfpos y hy

private lemma image_Ioi_eq_Ioo_of_cdf {FY : ℝ → ℝ}
    (hcont : ContinuousOn FY (Set.Ici 0))
    (hmono : StrictMonoOn FY (Set.Ici 0))
    (hF0 : FY 0 = 0)
    (hlim : Tendsto FY atTop (𝓝 1)) :
    FY '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
  ext u
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy0 : 0 < y := Set.mem_Ioi.mp hy
    refine ⟨?_, ?_⟩
    · rw [← hF0]
      exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy0.le) hy0
    · have hy1 : FY y < FY (y + 1) :=
        hmono (Set.mem_Ici.mpr hy0.le) (Set.mem_Ici.mpr (by linarith)) (by linarith)
      have hle1 : FY (y + 1) ≤ 1 := by
        refine ge_of_tendsto hlim ?_
        filter_upwards [Filter.eventually_ge_atTop (y + 1)] with w hw
        exact hmono.monotoneOn (Set.mem_Ici.mpr (by linarith))
          (Set.mem_Ici.mpr (by linarith)) hw
      exact lt_of_lt_of_le hy1 hle1
  · intro hu
    have hev : ∀ᶠ y in atTop, u < FY y := hlim.eventually (Ioi_mem_nhds hu.2)
    obtain ⟨b₀, hb₀⟩ := Filter.eventually_atTop.mp hev
    set b : ℝ := max b₀ 1
    have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_right b₀ 1)
    have hFb : u < FY b := hb₀ b (le_max_left b₀ 1)
    have hmem : u ∈ Set.Icc (FY 0) (FY b) := ⟨by rw [hF0]; exact hu.1.le, hFb.le⟩
    obtain ⟨y, hy, hFy⟩ := intermediate_value_Icc hb_pos.le
      (hcont.mono (Set.Icc_subset_Ici_self)) hmem
    refine ⟨y, ?_, hFy⟩
    rcases eq_or_lt_of_le hy.1 with rfl | hypos
    · linarith [hF0, hu.1]
    · exact hypos

/-- Reverse cumulative past inaccuracy between the parent CDF $F_Y$ and the concomitant CDF
$G_{[r,n,m,k]}$ expressed via $\mathcal{CE}(Y)$ and a uniform expectation over
$U \sim \mathrm{Uniform}(0, 1)$. -/
theorem cpi_parent_concomitantGOSCdf {FY fY Q : ℝ → ℝ} {α : ℝ} {r n : ℕ} {m k : ℝ}
    (hcont : ContinuousOn FY (Set.Ici 0))
    (hF0 : FY 0 = 0)
    (hlim : Tendsto FY atTop (𝓝 1))
    (hderiv : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt FY (fY y) y)
    (hfpos : ∀ y ∈ Set.Ioi (0 : ℝ), 0 < fY y)
    (hQpos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < Q u)
    (hQ : ∀ u ∈ Set.Ioo (0 : ℝ) 1, FY (Q u) = u)
    (hα : |α| ≤ 1)
    (hr : 1 ≤ r)
    (hγ : ∀ j ∈ Finset.Icc 1 r, 0 < gosGamma n m k j)
    (hint : IntegrableOn (fun y ↦ FY y * Real.log (FY y)) (Set.Ioi 0)) :
    InformationTheory.cumulativePastInaccuracy FY (concomitantGOSCdf FY α r n m k) =
      InformationTheory.cumulativeEntropyFun FY -
        ∫ u, (u * Real.log (1 + α * gosCStar r n m k * (1 - u))) / fY (Q u)
          ∂TauCeti.Probability.uniformMeasure 0 1 := by
  have hmono : StrictMonoOn FY (Set.Ici 0) :=
    strictMonoOn_Ici_of_hasDerivAt_pos hcont hderiv hfpos
  have himg : FY '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 :=
    image_Ioi_eq_Ioo_of_cdf hcont hmono hF0 hlim
  have hFY_Ioo : ∀ y ∈ Set.Ioi (0 : ℝ), FY y ∈ Set.Ioo (0 : ℝ) 1 := by
    intro y hy
    rw [← himg]
    exact ⟨y, hy, rfl⟩
  set c : ℝ := α * gosCStar r n m k
  have hc : |c| < 1 := abs_mul_gosCStar_lt_one hα hr hγ
  have hsplit : Set.EqOn
      (fun y ↦ FY y * Real.log (concomitantGOSCdf FY α r n m k y))
      (fun y ↦ FY y * Real.log (FY y) + FY y * Real.log (1 + c * (1 - FY y)))
      (Set.Ioi (0 : ℝ)) := by
    intro y hy
    have hFy : FY y ∈ Set.Ioo (0 : ℝ) 1 := hFY_Ioo y hy
    have hfac : 0 < 1 + c * (1 - FY y) :=
      (one_add_mul_gosCStar_pos hα hr hγ ⟨hFy.1.le, hFy.2.le⟩).2
    dsimp only
    rw [concomitantGOSCdf_apply, Real.log_mul hFy.1.ne' hfac.ne']
    ring
  have hint_pert : IntegrableOn
      (fun y ↦ FY y * Real.log (1 + c * (1 - FY y))) (Set.Ioi 0) := by
    have hcont_Ioi : ContinuousOn FY (Set.Ioi 0) := hcont.mono Set.Ioi_subset_Ici_self
    have hmeas : AEStronglyMeasurable
        (fun y ↦ FY y * Real.log (1 + c * (1 - FY y)))
        (volume.restrict (Set.Ioi (0 : ℝ))) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine hcont_Ioi.mul (ContinuousOn.log ?_ ?_)
      · exact continuousOn_const.add (continuousOn_const.mul (continuousOn_const.sub hcont_Ioi))
      · intro y hy
        have hFy : FY y ∈ Set.Ioo (0 : ℝ) 1 := hFY_Ioo y hy
        exact (one_add_mul_gosCStar_pos hα hr hγ ⟨hFy.1.le, hFy.2.le⟩).2.ne'
    refine (hint.neg.const_mul (|c| / (1 - |c|))).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_eq_abs, Pi.neg_apply]
    exact abs_mul_log_one_add_le hc (hFY_Ioo y hy)
  have hcov :
      ∫ u, (u * Real.log (1 + c * (1 - u))) / fY (Q u)
          ∂TauCeti.Probability.uniformMeasure 0 1 =
        ∫ y in Set.Ioi (0 : ℝ), FY y * Real.log (1 + c * (1 - FY y)) := by
    rw [TauCeti.Probability.integral_uniformMeasure (by norm_num : (0 : ℝ) ≤ 1)]
    simp only [sub_zero, inv_one, one_smul]
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      MeasureTheory.integral_Ioc_eq_integral_Ioo, ← himg]
    rw [MeasureTheory.integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi
      (fun y hy ↦ (hderiv y hy).hasDerivWithinAt)
      (hmono.monotoneOn.mono Set.Ioi_subset_Ici_self)]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    have hFy : FY y ∈ Set.Ioo (0 : ℝ) 1 := hFY_Ioo y hy
    have hQFy : Q (FY y) = y := by
      refine hmono.injOn (Set.mem_Ici.mpr (hQpos (FY y) hFy).le)
        (Set.mem_Ici.mpr hy.le) (hQ (FY y) hFy)
    have hfne : fY y ≠ 0 := (hfpos y hy).ne'
    simp only [smul_eq_mul, hQFy]
    field_simp [hfne]
  rw [InformationTheory.cumulativePastInaccuracy_def, InformationTheory.cumulativeEntropyFun_def,
    setIntegral_congr_fun measurableSet_Ioi hsplit, integral_add hint hint_pert, hcov]
  ring

/-! ### Concomitants of order statistics ($m = 0, k = 1$) -/

/-- Intermediate integral expansion of the cumulative past inaccuracy $I(F_{Y_{[r:n]}}, F_Y)$ for
the concomitant of the $r$-th order statistic. -/
theorem cpi_concomitantOrderStatCdf_integral {FY : ℝ → ℝ} (α : ℝ) {r n : ℕ}
    (hrn : r ≤ n)
    (hFm : AEMeasurable FY (volume.restrict (Set.Ioi (0 : ℝ))))
    (hFY : ∀ y ∈ Set.Ioi (0 : ℝ), FY y ∈ Set.Icc (0 : ℝ) 1)
    (hint : IntegrableOn (fun y ↦ FY y * Real.log (FY y)) (Set.Ioi 0)) :
    InformationTheory.cumulativePastInaccuracy (concomitantOrderStatCdf FY α r n) FY =
      (1 + α * (((n : ℝ) - 2 * (r : ℝ) + 1) / ((n : ℝ) + 1))) *
          InformationTheory.cumulativeEntropyFun FY +
        α * (((n : ℝ) - 2 * (r : ℝ) + 1) / ((n : ℝ) + 1)) *
          ∫ y in Set.Ioi (0 : ℝ), FY y ^ 2 * Real.log (FY y) := by
  rw [concomitantOrderStatCdf_def, cpi_concomitantGOSCdf_integral α r n 0 1 hFm hFY hint,
    gosCStar_orderStat hrn]

/-- Cumulative past inaccuracy $I(F_{Y_{[r:n]}}, F_Y)$ for the concomitant of the $r$-th order
statistic expressed via $\mathcal{CE}(F_Y)$ and $\mathcal{CE}(F_Y^2)$. -/
theorem cpi_concomitantOrderStatCdf {FY : ℝ → ℝ} (α : ℝ) {r n : ℕ}
    (hrn : r ≤ n)
    (hFm : AEMeasurable FY (volume.restrict (Set.Ioi (0 : ℝ))))
    (hFY : ∀ y ∈ Set.Ioi (0 : ℝ), FY y ∈ Set.Icc (0 : ℝ) 1)
    (hint : IntegrableOn (fun y ↦ FY y * Real.log (FY y)) (Set.Ioi 0)) :
    InformationTheory.cumulativePastInaccuracy (concomitantOrderStatCdf FY α r n) FY =
      (1 + α * (((n : ℝ) - 2 * (r : ℝ) + 1) / ((n : ℝ) + 1))) *
          InformationTheory.cumulativeEntropyFun FY -
        α * (((n : ℝ) - 2 * (r : ℝ) + 1) / (2 * ((n : ℝ) + 1))) *
          InformationTheory.cumulativeEntropyFun (fun y ↦ FY y ^ 2) := by
  rw [concomitantOrderStatCdf_def, cpi_concomitantGOSCdf α r n 0 1 hFm hFY hint,
    gosCStar_orderStat hrn]
  field_simp

/-- Cumulative past inaccuracy $I(F_{Y_{[r:n]}}, F_Y)$ for a probability measure $\mu$,
identifying $\mathcal{CE}(Y_{(2:2)})$ with `maxOrderStatMeasure 2 μ`. -/
theorem cpi_concomitantOrderStatCdf_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (α : ℝ) {r n : ℕ} (hrn : r ≤ n)
    (hint : IntegrableOn
      (fun y ↦ ProbabilityTheory.cdf μ y * Real.log (ProbabilityTheory.cdf μ y))
      (Set.Ioi 0)) :
    InformationTheory.cumulativePastInaccuracy
        (concomitantOrderStatCdf (ProbabilityTheory.cdf μ) α r n)
        (ProbabilityTheory.cdf μ) =
      (1 + α * (((n : ℝ) - 2 * (r : ℝ) + 1) / ((n : ℝ) + 1))) *
          InformationTheory.cumulativeEntropyFun (ProbabilityTheory.cdf μ) -
        α * (((n : ℝ) - 2 * (r : ℝ) + 1) / (2 * ((n : ℝ) + 1))) *
          InformationTheory.cumulativeEntropyFun
            (ProbabilityTheory.cdf (PaperLib.InformationTheory.maxOrderStatMeasure 2 μ)) := by
  rw [InformationTheory.cumulativeEntropyFun_maxOrderStatMeasure_two]
  exact cpi_concomitantOrderStatCdf α hrn
    (ProbabilityTheory.monotone_cdf μ).measurable.aemeasurable
    (fun y _ ↦ ⟨ProbabilityTheory.cdf_nonneg μ y, ProbabilityTheory.cdf_le_one μ y⟩) hint

private lemma cpi_concomitantGOSCdf_le_cumulativeEntropy_of_mul_nonpos {FY : ℝ → ℝ}
    {α m k : ℝ} {r n : ℕ} (hmul : α * gosCStar r n m k ≤ 0)
    (hFm : AEMeasurable FY (volume.restrict (Set.Ioi (0 : ℝ))))
    (hFY : ∀ y ∈ Set.Ioi (0 : ℝ), FY y ∈ Set.Icc (0 : ℝ) 1)
    (hint : IntegrableOn (fun y ↦ FY y * Real.log (FY y)) (Set.Ioi 0)) :
    InformationTheory.cumulativePastInaccuracy (concomitantGOSCdf FY α r n m k) FY ≤
      InformationTheory.cumulativeEntropyFun FY := by
  rw [cpi_concomitantGOSCdf α r n m k hFm hFY hint]
  have hce := InformationTheory.cumulativeEntropyFun_sq_le_two_mul hFY hint
  have hprod : α * gosCStar r n m k *
      (InformationTheory.cumulativeEntropyFun FY -
        (1 / 2 : ℝ) * InformationTheory.cumulativeEntropyFun (fun y ↦ FY y ^ 2)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hmul (by linarith)
  linarith

private lemma cumulativeEntropy_le_cpi_concomitantGOSCdf_of_mul_nonneg {FY : ℝ → ℝ}
    {α m k : ℝ} {r n : ℕ} (hmul : 0 ≤ α * gosCStar r n m k)
    (hFm : AEMeasurable FY (volume.restrict (Set.Ioi (0 : ℝ))))
    (hFY : ∀ y ∈ Set.Ioi (0 : ℝ), FY y ∈ Set.Icc (0 : ℝ) 1)
    (hint : IntegrableOn (fun y ↦ FY y * Real.log (FY y)) (Set.Ioi 0)) :
    InformationTheory.cumulativeEntropyFun FY ≤
      InformationTheory.cumulativePastInaccuracy (concomitantGOSCdf FY α r n m k) FY := by
  rw [cpi_concomitantGOSCdf α r n m k hFm hFY hint]
  have hce := InformationTheory.cumulativeEntropyFun_sq_le_two_mul hFY hint
  have hprod : 0 ≤ α * gosCStar r n m k *
      (InformationTheory.cumulativeEntropyFun FY -
        (1 / 2 : ℝ) * InformationTheory.cumulativeEntropyFun (fun y ↦ FY y ^ 2)) :=
    mul_nonneg hmul (by linarith)
  linarith

/-- Comparison bound under negative association: for $2 r \le n + 1$ and $\alpha \le 0$ (in
particular $-1 \le \alpha < 0$), $I(F_{Y_{[r:n]}}, F_Y) \le \mathcal{CE}(Y)$. -/
theorem cpi_concomitantOrderStatCdf_le_cumulativeEntropy {FY : ℝ → ℝ} {α : ℝ} {r n : ℕ}
    (hα : α ≤ 0) (hrn : 2 * r ≤ n + 1)
    (hFm : AEMeasurable FY (volume.restrict (Set.Ioi (0 : ℝ))))
    (hFY : ∀ y ∈ Set.Ioi (0 : ℝ), FY y ∈ Set.Icc (0 : ℝ) 1)
    (hint : IntegrableOn (fun y ↦ FY y * Real.log (FY y)) (Set.Ioi 0)) :
    InformationTheory.cumulativePastInaccuracy (concomitantOrderStatCdf FY α r n) FY ≤
      InformationTheory.cumulativeEntropyFun FY := by
  rw [concomitantOrderStatCdf_def]
  exact cpi_concomitantGOSCdf_le_cumulativeEntropy_of_mul_nonpos
    (mul_nonpos_of_nonpos_of_nonneg hα (gosCStar_orderStat_nonneg hrn)) hFm hFY hint

/-- Comparison bound under positive association: for $2 r \le n + 1$ and $\alpha \ge 0$ (in
particular $0 < \alpha \le 1$), $\mathcal{CE}(Y) \le I(F_{Y_{[r:n]}}, F_Y)$. -/
theorem cumulativeEntropy_le_cpi_concomitantOrderStatCdf {FY : ℝ → ℝ} {α : ℝ} {r n : ℕ}
    (hα : 0 ≤ α) (hrn : 2 * r ≤ n + 1)
    (hFm : AEMeasurable FY (volume.restrict (Set.Ioi (0 : ℝ))))
    (hFY : ∀ y ∈ Set.Ioi (0 : ℝ), FY y ∈ Set.Icc (0 : ℝ) 1)
    (hint : IntegrableOn (fun y ↦ FY y * Real.log (FY y)) (Set.Ioi 0)) :
    InformationTheory.cumulativeEntropyFun FY ≤
      InformationTheory.cumulativePastInaccuracy (concomitantOrderStatCdf FY α r n) FY := by
  rw [concomitantOrderStatCdf_def]
  exact cumulativeEntropy_le_cpi_concomitantGOSCdf_of_mul_nonneg
    (mul_nonneg hα (gosCStar_orderStat_nonneg hrn)) hFm hFY hint

/-- Measure-CDF form of the order-statistic CPI upper bound for $\alpha \le 0$ and
$2 r \le n + 1$. -/
theorem cpi_concomitantOrderStatCdf_cdf_le_cumulativeEntropy {μ : Measure ℝ}
    {α : ℝ} {r n : ℕ} (hα : α ≤ 0) (hrn : 2 * r ≤ n + 1)
    (hint : IntegrableOn
      (fun y ↦ ProbabilityTheory.cdf μ y * Real.log (ProbabilityTheory.cdf μ y))
      (Set.Ioi 0)) :
    InformationTheory.cumulativePastInaccuracy
        (concomitantOrderStatCdf (ProbabilityTheory.cdf μ) α r n)
        (ProbabilityTheory.cdf μ) ≤
      InformationTheory.cumulativeEntropyFun (ProbabilityTheory.cdf μ) :=
  cpi_concomitantOrderStatCdf_le_cumulativeEntropy hα hrn
    (ProbabilityTheory.monotone_cdf μ).measurable.aemeasurable
    (fun y _ ↦ ⟨ProbabilityTheory.cdf_nonneg μ y, ProbabilityTheory.cdf_le_one μ y⟩) hint

/-- Measure-CDF form of the order-statistic CPI lower bound for $\alpha \ge 0$ and
$2 r \le n + 1$. -/
theorem cumulativeEntropy_le_cpi_concomitantOrderStatCdf_cdf {μ : Measure ℝ}
    {α : ℝ} {r n : ℕ} (hα : 0 ≤ α) (hrn : 2 * r ≤ n + 1)
    (hint : IntegrableOn
      (fun y ↦ ProbabilityTheory.cdf μ y * Real.log (ProbabilityTheory.cdf μ y))
      (Set.Ioi 0)) :
    InformationTheory.cumulativeEntropyFun (ProbabilityTheory.cdf μ) ≤
      InformationTheory.cumulativePastInaccuracy
        (concomitantOrderStatCdf (ProbabilityTheory.cdf μ) α r n)
        (ProbabilityTheory.cdf μ) :=
  cumulativeEntropy_le_cpi_concomitantOrderStatCdf hα hrn
    (ProbabilityTheory.monotone_cdf μ).measurable.aemeasurable
    (fun y _ ↦ ⟨ProbabilityTheory.cdf_nonneg μ y, ProbabilityTheory.cdf_le_one μ y⟩) hint

/-! ### Concomitants of upper record values ($m = -1, k = 1$) -/

/-- Intermediate integral expansion of the cumulative past inaccuracy $I(F_{R_{[r]}}, F_Y)$ for
the concomitant of the $r$-th upper record value. -/
theorem cpi_concomitantRecordCdf_integral {FY : ℝ → ℝ} (α : ℝ) {r : ℕ} (hr : 1 ≤ r)
    (hFm : AEMeasurable FY (volume.restrict (Set.Ioi (0 : ℝ))))
    (hFY : ∀ y ∈ Set.Ioi (0 : ℝ), FY y ∈ Set.Icc (0 : ℝ) 1)
    (hint : IntegrableOn (fun y ↦ FY y * Real.log (FY y)) (Set.Ioi 0)) :
    InformationTheory.cumulativePastInaccuracy (concomitantRecordCdf FY α r) FY =
      (1 + α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)) *
          InformationTheory.cumulativeEntropyFun FY +
        α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1) *
          ∫ y in Set.Ioi (0 : ℝ), FY y ^ 2 * Real.log (FY y) := by
  rw [concomitantRecordCdf_def, cpi_concomitantGOSCdf_integral α r r (-1) 1 hFm hFY hint,
    gosCStar_record r hr]

/-- Cumulative past inaccuracy $I(F_{R_{[r]}}, F_Y)$ for the concomitant of the $r$-th upper
record value expressed via $\mathcal{CE}(F_Y)$ and $\mathcal{CE}(F_Y^2)$. -/
theorem cpi_concomitantRecordCdf {FY : ℝ → ℝ} (α : ℝ) {r : ℕ} (hr : 1 ≤ r)
    (hFm : AEMeasurable FY (volume.restrict (Set.Ioi (0 : ℝ))))
    (hFY : ∀ y ∈ Set.Ioi (0 : ℝ), FY y ∈ Set.Icc (0 : ℝ) 1)
    (hint : IntegrableOn (fun y ↦ FY y * Real.log (FY y)) (Set.Ioi 0)) :
    InformationTheory.cumulativePastInaccuracy (concomitantRecordCdf FY α r) FY =
      (1 + α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)) *
          InformationTheory.cumulativeEntropyFun FY -
        (α / 2) * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1) *
          InformationTheory.cumulativeEntropyFun (fun y ↦ FY y ^ 2) := by
  rw [concomitantRecordCdf_def, cpi_concomitantGOSCdf α r r (-1) 1 hFm hFY hint,
    gosCStar_record r hr]

/-- Cumulative past inaccuracy $I(F_{R_{[r]}}, F_Y)$ for a probability measure $\mu$,
identifying $\mathcal{CE}(Y_{(2:2)})$ with `maxOrderStatMeasure 2 μ`. -/
theorem cpi_concomitantRecordCdf_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (α : ℝ) {r : ℕ} (hr : 1 ≤ r)
    (hint : IntegrableOn
      (fun y ↦ ProbabilityTheory.cdf μ y * Real.log (ProbabilityTheory.cdf μ y))
      (Set.Ioi 0)) :
    InformationTheory.cumulativePastInaccuracy
        (concomitantRecordCdf (ProbabilityTheory.cdf μ) α r)
        (ProbabilityTheory.cdf μ) =
      (1 + α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)) *
          InformationTheory.cumulativeEntropyFun (ProbabilityTheory.cdf μ) -
        (α / 2) * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1) *
          InformationTheory.cumulativeEntropyFun
            (ProbabilityTheory.cdf (PaperLib.InformationTheory.maxOrderStatMeasure 2 μ)) := by
  rw [InformationTheory.cumulativeEntropyFun_maxOrderStatMeasure_two]
  exact cpi_concomitantRecordCdf α hr
    (ProbabilityTheory.monotone_cdf μ).measurable.aemeasurable
    (fun y _ ↦ ⟨ProbabilityTheory.cdf_nonneg μ y, ProbabilityTheory.cdf_le_one μ y⟩) hint

/-- Comparison bound for upper-record concomitants under positive association: for $r \ge 1$ and
$\alpha \ge 0$ (in particular $0 < \alpha \le 1$), $I(F_{R_{[r]}}, F_Y) \le \mathcal{CE}(Y)$. -/
theorem cpi_concomitantRecordCdf_le_cumulativeEntropy {FY : ℝ → ℝ} {α : ℝ} {r : ℕ}
    (hα : 0 ≤ α) (hr : 1 ≤ r)
    (hFm : AEMeasurable FY (volume.restrict (Set.Ioi (0 : ℝ))))
    (hFY : ∀ y ∈ Set.Ioi (0 : ℝ), FY y ∈ Set.Icc (0 : ℝ) 1)
    (hint : IntegrableOn (fun y ↦ FY y * Real.log (FY y)) (Set.Ioi 0)) :
    InformationTheory.cumulativePastInaccuracy (concomitantRecordCdf FY α r) FY ≤
      InformationTheory.cumulativeEntropyFun FY := by
  rw [concomitantRecordCdf_def]
  exact cpi_concomitantGOSCdf_le_cumulativeEntropy_of_mul_nonpos
    (mul_nonpos_of_nonneg_of_nonpos hα (gosCStar_record_nonpos r hr)) hFm hFY hint

/-- Comparison bound for upper-record concomitants under negative association: for $r \ge 1$ and
$\alpha \le 0$ (in particular $-1 \le \alpha < 0$), $\mathcal{CE}(Y) \le I(F_{R_{[r]}}, F_Y)$. -/
theorem cumulativeEntropy_le_cpi_concomitantRecordCdf {FY : ℝ → ℝ} {α : ℝ} {r : ℕ}
    (hα : α ≤ 0) (hr : 1 ≤ r)
    (hFm : AEMeasurable FY (volume.restrict (Set.Ioi (0 : ℝ))))
    (hFY : ∀ y ∈ Set.Ioi (0 : ℝ), FY y ∈ Set.Icc (0 : ℝ) 1)
    (hint : IntegrableOn (fun y ↦ FY y * Real.log (FY y)) (Set.Ioi 0)) :
    InformationTheory.cumulativeEntropyFun FY ≤
      InformationTheory.cumulativePastInaccuracy (concomitantRecordCdf FY α r) FY := by
  rw [concomitantRecordCdf_def]
  exact cumulativeEntropy_le_cpi_concomitantGOSCdf_of_mul_nonneg
    (mul_nonneg_of_nonpos_of_nonpos hα (gosCStar_record_nonpos r hr)) hFm hFY hint

/-- Measure-CDF form of the upper-record CPI upper bound for $\alpha \ge 0$ and $r \ge 1$. -/
theorem cpi_concomitantRecordCdf_cdf_le_cumulativeEntropy {μ : Measure ℝ}
    {α : ℝ} {r : ℕ} (hα : 0 ≤ α) (hr : 1 ≤ r)
    (hint : IntegrableOn
      (fun y ↦ ProbabilityTheory.cdf μ y * Real.log (ProbabilityTheory.cdf μ y))
      (Set.Ioi 0)) :
    InformationTheory.cumulativePastInaccuracy
        (concomitantRecordCdf (ProbabilityTheory.cdf μ) α r)
        (ProbabilityTheory.cdf μ) ≤
      InformationTheory.cumulativeEntropyFun (ProbabilityTheory.cdf μ) :=
  cpi_concomitantRecordCdf_le_cumulativeEntropy hα hr
    (ProbabilityTheory.monotone_cdf μ).measurable.aemeasurable
    (fun y _ ↦ ⟨ProbabilityTheory.cdf_nonneg μ y, ProbabilityTheory.cdf_le_one μ y⟩) hint

/-- Measure-CDF form of the upper-record CPI lower bound for $\alpha \le 0$ and $r \ge 1$. -/
theorem cumulativeEntropy_le_cpi_concomitantRecordCdf_cdf {μ : Measure ℝ}
    {α : ℝ} {r : ℕ} (hα : α ≤ 0) (hr : 1 ≤ r)
    (hint : IntegrableOn
      (fun y ↦ ProbabilityTheory.cdf μ y * Real.log (ProbabilityTheory.cdf μ y))
      (Set.Ioi 0)) :
    InformationTheory.cumulativeEntropyFun (ProbabilityTheory.cdf μ) ≤
      InformationTheory.cumulativePastInaccuracy
        (concomitantRecordCdf (ProbabilityTheory.cdf μ) α r)
        (ProbabilityTheory.cdf μ) :=
  cumulativeEntropy_le_cpi_concomitantRecordCdf hα hr
    (ProbabilityTheory.monotone_cdf μ).measurable.aemeasurable
    (fun y _ ↦ ⟨ProbabilityTheory.cdf_nonneg μ y, ProbabilityTheory.cdf_le_one μ y⟩) hint

end Papers.arxiv_2009_01800
