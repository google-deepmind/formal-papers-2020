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
# Kerridge Inaccuracy Measures for Concomitants of Generalized Order Statistics

This module formalizes the general inaccuracy results in Section 2 of S. Daneshi, A. Nezakati,
S. Tahmasebi, and M. Longobardi, *Inaccuracy measures for concomitants of generalized order
statistics in Morgenstern family* (`arXiv:2009.01800v1`):

- **General GOS inaccuracy (Eq. (6))**: `kerridgeInaccuracy_concomitantGOSPDF_integral`,
  `phiFunctional_eq_phiQuantile`, and `kerridgeInaccuracy_concomitantGOSPDF_quantile`.
- **Case 1 (Concomitants of order statistics, Eq. (7))**:
  `kerridgeInaccuracy_concomitantOrderStatPDF_integral`,
  `kerridgeInaccuracy_concomitantOrderStatPDF_quantile`, and
  `kerridgeInaccuracy_concomitantOrderStatPDF_eq_two`.
- **Remark 1 (Mean of extreme concomitants)**: `kerridgeInaccuracy_orderStat_mean_extremes`.
- **Remark 2 (Scale invariance in $(r, n)$)**: `kerridgeInaccuracy_concomitantOrderStatPDF_scale`.
- **Example 5 (INID Morgenstern extremes, Eqs. (16)–(17))**:
  `kerridgeInaccuracy_inidConcomitantMinPDF`, `kerridgeInaccuracy_inidConcomitantMinPDF_quantile`,
  `kerridgeInaccuracy_inidConcomitantMaxPDF`, `kerridgeInaccuracy_inidConcomitantMaxPDF_quantile`,
  `inidConcomitant_inaccuracy_diff`, `inidConcomitant_inaccuracy_diff_neg_of_pos`,
  `inidConcomitant_inaccuracy_diff_pos_of_neg`, and `inidConcomitant_inaccuracy_add`.
- **Case 2 (Concomitants of upper record values, Eq. (18))**:
  `kerridgeInaccuracy_concomitantRecordPDF_integral` and
  `kerridgeInaccuracy_concomitantRecordPDF_quantile`.
- **Remark 3 (Reverse inaccuracy $I(f_Y, g_{[r,n,m,k]})$)**:
  `kerridgeInaccuracy_parent_concomitantGOSPDF`.
- **Quantile-based inaccuracy representation (Eq. (21))**:
  `kerridgeInaccuracy_concomitantGOSPDF_quantileDensity`.

Worked parametric examples (Examples 1–4 and 6) are formalized in
`Papers.arxiv_2009_01800.InaccuracyExponential`,
`Papers.arxiv_2009_01800.InaccuracyLogistic`,
`Papers.arxiv_2009_01800.InaccuracyRayleigh`, and
`Papers.arxiv_2009_01800.InaccuracyGeneralizedExp`.

All proofs rely solely on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2009_01800

open Filter MeasureTheory Set Topology
open scoped BigOperators

/-! ### Private analytic helpers -/

private lemma integrableOn_Ioi_pdf_mul_cdf_mul_log {fY FY : ℝ → ℝ}
    (hFm : AEMeasurable FY (volume.restrict (Set.Ioi (0 : ℝ))))
    (hFY : ∀ y ∈ Set.Ioi (0 : ℝ), FY y ∈ Set.Icc (0 : ℝ) 1)
    (hint : IntegrableOn (fun y ↦ fY y * Real.log (fY y)) (Set.Ioi 0)) :
    IntegrableOn (fun y ↦ fY y * FY y * Real.log (fY y)) (Set.Ioi 0) := by
  have hmeas : AEStronglyMeasurable (fun y ↦ fY y * FY y * Real.log (fY y))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have heq : (fun y ↦ fY y * FY y * Real.log (fY y)) =
        fun y ↦ FY y * (fY y * Real.log (fY y)) := by
      ext y
      ring
    rw [heq]
    exact hFm.aestronglyMeasurable.mul hint.aestronglyMeasurable
  refine hint.norm.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hFy : FY y ∈ Set.Icc (0 : ℝ) 1 := hFY y hy
  have hrew : fY y * FY y * Real.log (fY y) = FY y * (fY y * Real.log (fY y)) := by ring
  rw [hrew, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hFy.1]
  exact mul_le_of_le_one_left (abs_nonneg _) hFy.2

private lemma kerridgeInaccuracy_linearPerturb {fY FY : ℝ → ℝ} (c : ℝ)
    (hFm : AEMeasurable FY (volume.restrict (Set.Ioi (0 : ℝ))))
    (hFY : ∀ y ∈ Set.Ioi (0 : ℝ), FY y ∈ Set.Icc (0 : ℝ) 1)
    (hint : IntegrableOn (fun y ↦ fY y * Real.log (fY y)) (Set.Ioi 0)) :
    InformationTheory.kerridgeInaccuracy (fun y ↦ fY y * (1 + c * (1 - 2 * FY y))) fY =
      (1 + c) * InformationTheory.kerridgeInaccuracy fY fY +
        2 * c * phiFunctional fY FY := by
  have hint2 : IntegrableOn (fun y ↦ fY y * FY y * Real.log (fY y)) (Set.Ioi 0) :=
    integrableOn_Ioi_pdf_mul_cdf_mul_log hFm hFY hint
  rw [InformationTheory.kerridgeInaccuracy_def, InformationTheory.kerridgeInaccuracy_def,
    phiFunctional_def]
  have heq : (fun y ↦ fY y * (1 + c * (1 - 2 * FY y)) * Real.log (fY y)) =
      fun y ↦ (1 + c) * (fY y * Real.log (fY y)) -
        (2 * c) * (fY y * FY y * Real.log (fY y)) := by
    ext y
    ring
  rw [heq, integral_sub (hint.const_mul _) (hint2.const_mul _),
    integral_const_mul, integral_const_mul]
  ring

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
      (hcont.mono Set.Icc_subset_Ici_self) hmem
    refine ⟨y, ?_, hFy⟩
    rcases eq_or_lt_of_le hy.1 with rfl | hypos
    · linarith [hF0, hu.1]
    · exact hypos

private lemma quantile_comp_cdf_eq {FY Q : ℝ → ℝ}
    (hmono : StrictMonoOn FY (Set.Ici 0))
    (hFY_Ioo : ∀ y ∈ Set.Ioi (0 : ℝ), FY y ∈ Set.Ioo (0 : ℝ) 1)
    (hQpos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < Q u)
    (hQ : ∀ u ∈ Set.Ioo (0 : ℝ) 1, FY (Q u) = u)
    {y : ℝ} (hy : y ∈ Set.Ioi (0 : ℝ)) :
    Q (FY y) = y := by
  have hFy : FY y ∈ Set.Ioo (0 : ℝ) 1 := hFY_Ioo y hy
  have hQFy_pos : 0 < Q (FY y) := hQpos (FY y) hFy
  exact hmono.injOn (Set.mem_Ici.mpr hQFy_pos.le)
    (Set.mem_Ici.mpr (Set.mem_Ioi.mp hy).le) (hQ (FY y) hFy)

private lemma integral_uniformMeasure_zero_one (g : ℝ → ℝ) :
    ∫ u, g u ∂TauCeti.Probability.uniformMeasure 0 1 =
      ∫ u in Set.Ioo (0 : ℝ) 1, g u := by
  rw [TauCeti.Probability.integral_uniformMeasure (by norm_num : (0 : ℝ) ≤ 1)]
  simp only [sub_zero, inv_one, one_smul]
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

private lemma cdf_image_and_mem_Ioo {FY fY : ℝ → ℝ}
    (hcont : ContinuousOn FY (Set.Ici 0))
    (hF0 : FY 0 = 0)
    (hlim : Tendsto FY atTop (𝓝 1))
    (hderiv : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt FY (fY y) y)
    (hfpos : ∀ y ∈ Set.Ioi (0 : ℝ), 0 < fY y) :
    StrictMonoOn FY (Set.Ici 0) ∧
      FY '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 ∧
      ∀ y ∈ Set.Ioi (0 : ℝ), FY y ∈ Set.Ioo (0 : ℝ) 1 := by
  have hmono : StrictMonoOn FY (Set.Ici 0) :=
    strictMonoOn_Ici_of_hasDerivAt_pos hcont hderiv hfpos
  have himg : FY '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 :=
    image_Ioi_eq_Ioo_of_cdf hcont hmono hF0 hlim
  refine ⟨hmono, himg, fun y hy ↦ ?_⟩
  rw [← himg]
  exact ⟨y, hy, rfl⟩

private lemma cdf_aemeasurable_and_mem_Icc {FY fY : ℝ → ℝ}
    (hcont : ContinuousOn FY (Set.Ici 0))
    (hF0 : FY 0 = 0)
    (hlim : Tendsto FY atTop (𝓝 1))
    (hderiv : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt FY (fY y) y)
    (hfpos : ∀ y ∈ Set.Ioi (0 : ℝ), 0 < fY y) :
    AEMeasurable FY (volume.restrict (Set.Ioi (0 : ℝ))) ∧
      ∀ y ∈ Set.Ioi (0 : ℝ), FY y ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨_, _, hFY_Ioo⟩ := cdf_image_and_mem_Ioo hcont hF0 hlim hderiv hfpos
  exact ⟨(hcont.mono Set.Ioi_subset_Ici_self).aemeasurable measurableSet_Ioi,
    fun y hy ↦ ⟨(hFY_Ioo y hy).1.le, (hFY_Ioo y hy).2.le⟩⟩

/-! ### General GOS inaccuracy -/

/-- Kerridge inaccuracy between the $r$-th GOS concomitant density $g_{[r,n,m,k]}$ and the parent
density $f_Y$, expressed via the Shannon entropy $H(Y)$ and the auxiliary integral
$\phi_f = \int_0^\infty f_Y(y) F_Y(y) \log f_Y(y)\,dy$. -/
theorem kerridgeInaccuracy_concomitantGOSPDF_integral {fY FY : ℝ → ℝ}
    (α : ℝ) (r n : ℕ) (m k : ℝ)
    (hFm : AEMeasurable FY (volume.restrict (Set.Ioi (0 : ℝ))))
    (hFY : ∀ y ∈ Set.Ioi (0 : ℝ), FY y ∈ Set.Icc (0 : ℝ) 1)
    (hint : IntegrableOn (fun y ↦ fY y * Real.log (fY y)) (Set.Ioi 0)) :
    InformationTheory.kerridgeInaccuracy (concomitantGOSPDF fY FY α r n m k) fY =
      (1 + α * gosCStar r n m k) * InformationTheory.kerridgeInaccuracy fY fY +
        2 * α * gosCStar r n m k * phiFunctional fY FY := by
  rw [concomitantGOSPDF_def]
  have h := kerridgeInaccuracy_linearPerturb (α * gosCStar r n m k) hFm hFY hint
  linarith

/-- Change-of-variables identity equating the integral functional
$\int_0^\infty f_Y(y) F_Y(y) \log f_Y(y)\,dy$ with the quantile representation
$\int_0^1 u \log f_Y(Q(u))\,du$ for a smooth strictly increasing CDF $F_Y$ on $[0, \infty)$. -/
theorem phiFunctional_eq_phiQuantile {FY fY Q : ℝ → ℝ}
    (hcont : ContinuousOn FY (Set.Ici 0))
    (hF0 : FY 0 = 0)
    (hlim : Tendsto FY atTop (𝓝 1))
    (hderiv : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt FY (fY y) y)
    (hfpos : ∀ y ∈ Set.Ioi (0 : ℝ), 0 < fY y)
    (hQpos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < Q u)
    (hQ : ∀ u ∈ Set.Ioo (0 : ℝ) 1, FY (Q u) = u) :
    phiFunctional fY FY = phiQuantile fY Q := by
  obtain ⟨hmono, himg, hFY_Ioo⟩ := cdf_image_and_mem_Ioo hcont hF0 hlim hderiv hfpos
  rw [phiFunctional_def, phiQuantile_def, ← himg,
    MeasureTheory.integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi
      (fun y hy ↦ (hderiv y hy).hasDerivWithinAt)
      (hmono.monotoneOn.mono Set.Ioi_subset_Ici_self)]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  have hQFy : Q (FY y) = y := quantile_comp_cdf_eq hmono hFY_Ioo hQpos hQ hy
  simp only [smul_eq_mul, hQFy]
  ring

/-- Kerridge inaccuracy between the $r$-th GOS concomitant density $g_{[r,n,m,k]}$ and the parent
density $f_Y$, expressed via the quantile functional $\phi_f = \int_0^1 u \log f_Y(Q(u))\,du$. -/
theorem kerridgeInaccuracy_concomitantGOSPDF_quantile {FY fY Q : ℝ → ℝ}
    (α : ℝ) (r n : ℕ) (m k : ℝ)
    (hcont : ContinuousOn FY (Set.Ici 0))
    (hF0 : FY 0 = 0)
    (hlim : Tendsto FY atTop (𝓝 1))
    (hderiv : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt FY (fY y) y)
    (hfpos : ∀ y ∈ Set.Ioi (0 : ℝ), 0 < fY y)
    (hQpos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < Q u)
    (hQ : ∀ u ∈ Set.Ioo (0 : ℝ) 1, FY (Q u) = u)
    (hint : IntegrableOn (fun y ↦ fY y * Real.log (fY y)) (Set.Ioi 0)) :
    InformationTheory.kerridgeInaccuracy (concomitantGOSPDF fY FY α r n m k) fY =
      (1 + α * gosCStar r n m k) * InformationTheory.kerridgeInaccuracy fY fY +
        2 * α * gosCStar r n m k * phiQuantile fY Q := by
  obtain ⟨hFm, hFY⟩ := cdf_aemeasurable_and_mem_Icc hcont hF0 hlim hderiv hfpos
  rw [kerridgeInaccuracy_concomitantGOSPDF_integral α r n m k hFm hFY hint,
    phiFunctional_eq_phiQuantile hcont hF0 hlim hderiv hfpos hQpos hQ]

/-! ### Concomitants of ordinary order statistics -/

/-- Kerridge inaccuracy between the concomitant density $f_{Y_{[r:n]}}$ of the $r$-th order
statistic and the parent density $f_Y$, expressed via `phiFunctional`. -/
theorem kerridgeInaccuracy_concomitantOrderStatPDF_integral {fY FY : ℝ → ℝ}
    (α : ℝ) {r n : ℕ} (hrn : r ≤ n)
    (hFm : AEMeasurable FY (volume.restrict (Set.Ioi (0 : ℝ))))
    (hFY : ∀ y ∈ Set.Ioi (0 : ℝ), FY y ∈ Set.Icc (0 : ℝ) 1)
    (hint : IntegrableOn (fun y ↦ fY y * Real.log (fY y)) (Set.Ioi 0)) :
    InformationTheory.kerridgeInaccuracy (concomitantOrderStatPDF fY FY α r n) fY =
      (1 + α * (((n : ℝ) - 2 * (r : ℝ) + 1) / ((n : ℝ) + 1))) *
          InformationTheory.kerridgeInaccuracy fY fY +
        2 * α * (((n : ℝ) - 2 * (r : ℝ) + 1) / ((n : ℝ) + 1)) * phiFunctional fY FY := by
  rw [concomitantOrderStatPDF_def,
    kerridgeInaccuracy_concomitantGOSPDF_integral α r n 0 1 hFm hFY hint,
    gosCStar_orderStat hrn]

/-- Kerridge inaccuracy between the concomitant density $f_{Y_{[r:n]}}$ of the $r$-th order
statistic and the parent density $f_Y$, expressed via `phiQuantile`. -/
theorem kerridgeInaccuracy_concomitantOrderStatPDF_quantile {FY fY Q : ℝ → ℝ}
    (α : ℝ) {r n : ℕ} (hrn : r ≤ n)
    (hcont : ContinuousOn FY (Set.Ici 0))
    (hF0 : FY 0 = 0)
    (hlim : Tendsto FY atTop (𝓝 1))
    (hderiv : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt FY (fY y) y)
    (hfpos : ∀ y ∈ Set.Ioi (0 : ℝ), 0 < fY y)
    (hQpos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < Q u)
    (hQ : ∀ u ∈ Set.Ioo (0 : ℝ) 1, FY (Q u) = u)
    (hint : IntegrableOn (fun y ↦ fY y * Real.log (fY y)) (Set.Ioi 0)) :
    InformationTheory.kerridgeInaccuracy (concomitantOrderStatPDF fY FY α r n) fY =
      (1 + α * (((n : ℝ) - 2 * (r : ℝ) + 1) / ((n : ℝ) + 1))) *
          InformationTheory.kerridgeInaccuracy fY fY +
        2 * α * (((n : ℝ) - 2 * (r : ℝ) + 1) / ((n : ℝ) + 1)) * phiQuantile fY Q := by
  rw [concomitantOrderStatPDF_def,
    kerridgeInaccuracy_concomitantGOSPDF_quantile α r n 0 1 hcont hF0 hlim hderiv hfpos hQpos hQ
      hint,
    gosCStar_orderStat hrn]

/-- Reduction of $I(f_{Y_{[r:n]}}, f_Y)$ to $H(Y)$ and the two-sample difference
$I(f_{Y_{[1:2]}}, f_Y) - I(f_{Y_{[2:2]}}, f_Y)$. -/
theorem kerridgeInaccuracy_concomitantOrderStatPDF_eq_two {fY FY : ℝ → ℝ}
    (α : ℝ) {r n : ℕ} (hrn : r ≤ n)
    (hFm : AEMeasurable FY (volume.restrict (Set.Ioi (0 : ℝ))))
    (hFY : ∀ y ∈ Set.Ioi (0 : ℝ), FY y ∈ Set.Icc (0 : ℝ) 1)
    (hint : IntegrableOn (fun y ↦ fY y * Real.log (fY y)) (Set.Ioi 0)) :
    InformationTheory.kerridgeInaccuracy (concomitantOrderStatPDF fY FY α r n) fY =
      InformationTheory.kerridgeInaccuracy fY fY +
        (3 * ((n : ℝ) - 2 * (r : ℝ) + 1) / (2 * ((n : ℝ) + 1))) *
          (InformationTheory.kerridgeInaccuracy (concomitantOrderStatPDF fY FY α 1 2) fY -
            InformationTheory.kerridgeInaccuracy (concomitantOrderStatPDF fY FY α 2 2) fY) := by
  rw [kerridgeInaccuracy_concomitantOrderStatPDF_integral α hrn hFm hFY hint,
    kerridgeInaccuracy_concomitantOrderStatPDF_integral α (r := 1) (n := 2) (by omega)
      hFm hFY hint,
    kerridgeInaccuracy_concomitantOrderStatPDF_integral α (r := 2) (n := 2) (by omega)
      hFm hFY hint]
  push_cast
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn1]
  ring

/-- The parent Shannon entropy equals the arithmetic mean of the inaccuracies of the maximum and
minimum order-statistic concomitants. -/
theorem kerridgeInaccuracy_orderStat_mean_extremes {fY FY : ℝ → ℝ}
    (α : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hFm : AEMeasurable FY (volume.restrict (Set.Ioi (0 : ℝ))))
    (hFY : ∀ y ∈ Set.Ioi (0 : ℝ), FY y ∈ Set.Icc (0 : ℝ) 1)
    (hint : IntegrableOn (fun y ↦ fY y * Real.log (fY y)) (Set.Ioi 0)) :
    InformationTheory.kerridgeInaccuracy fY fY =
      (InformationTheory.kerridgeInaccuracy (concomitantOrderStatPDF fY FY α n n) fY +
        InformationTheory.kerridgeInaccuracy (concomitantOrderStatPDF fY FY α 1 n) fY) / 2 := by
  rw [kerridgeInaccuracy_concomitantOrderStatPDF_integral α le_rfl hFm hFY hint,
    kerridgeInaccuracy_concomitantOrderStatPDF_integral α hn hFm hFY hint]
  push_cast
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn1]
  ring

/-- Scale invariance of $I(f_{Y_{[r:n]}}, f_Y)$ under replacing $(r, n)$ with
$(r \lambda, (n + 1)\lambda - 1)$ for any positive integer $\lambda \ge 1$. -/
theorem kerridgeInaccuracy_concomitantOrderStatPDF_scale (fY FY : ℝ → ℝ) (α : ℝ)
    {r n lam : ℕ} (hrn : r ≤ n) (hlam : 1 ≤ lam) :
    InformationTheory.kerridgeInaccuracy (concomitantOrderStatPDF fY FY α r n) fY =
      InformationTheory.kerridgeInaccuracy
        (concomitantOrderStatPDF fY FY α (r * lam) ((n + 1) * lam - 1)) fY := by
  have heq : concomitantOrderStatPDF fY FY α (r * lam) ((n + 1) * lam - 1) =
      concomitantOrderStatPDF fY FY α r n := by
    ext y
    rw [concomitantOrderStatPDF_apply, concomitantOrderStatPDF_apply,
      concomitantGOSPDF_apply, concomitantGOSPDF_apply, gosCStar_orderStat_scale hrn hlam]
  rw [heq]

/-! ### INID Morgenstern extremes -/

/-- Kerridge inaccuracy between the INID minimum-concomitant density $f_{[1:n]}$ and the parent
density $f_Y$, expressed via `phiFunctional`. -/
theorem kerridgeInaccuracy_inidConcomitantMinPDF {fY FY : ℝ → ℝ}
    (n : ℕ) (α : Fin n → ℝ)
    (hFm : AEMeasurable FY (volume.restrict (Set.Ioi (0 : ℝ))))
    (hFY : ∀ y ∈ Set.Ioi (0 : ℝ), FY y ∈ Set.Icc (0 : ℝ) 1)
    (hint : IntegrableOn (fun y ↦ fY y * Real.log (fY y)) (Set.Ioi 0)) :
    InformationTheory.kerridgeInaccuracy (inidConcomitantMinPDF fY FY n α) fY =
      (1 + ((n : ℝ) - 1) / (((n : ℝ) + 1) * (n : ℝ)) * (∑ j : Fin n, α j)) *
          InformationTheory.kerridgeInaccuracy fY fY +
        2 * (((n : ℝ) - 1) / (((n : ℝ) + 1) * (n : ℝ))) * (∑ j : Fin n, α j) *
          phiFunctional fY FY := by
  rw [inidConcomitantMinPDF_def]
  have h := kerridgeInaccuracy_linearPerturb
    (((n : ℝ) - 1) / (((n : ℝ) + 1) * (n : ℝ)) * (∑ j : Fin n, α j)) hFm hFY hint
  linarith

/-- Kerridge inaccuracy between the INID minimum-concomitant density $f_{[1:n]}$ and the parent
density $f_Y$, expressed via `phiQuantile`. -/
theorem kerridgeInaccuracy_inidConcomitantMinPDF_quantile {FY fY Q : ℝ → ℝ}
    (n : ℕ) (α : Fin n → ℝ)
    (hcont : ContinuousOn FY (Set.Ici 0))
    (hF0 : FY 0 = 0)
    (hlim : Tendsto FY atTop (𝓝 1))
    (hderiv : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt FY (fY y) y)
    (hfpos : ∀ y ∈ Set.Ioi (0 : ℝ), 0 < fY y)
    (hQpos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < Q u)
    (hQ : ∀ u ∈ Set.Ioo (0 : ℝ) 1, FY (Q u) = u)
    (hint : IntegrableOn (fun y ↦ fY y * Real.log (fY y)) (Set.Ioi 0)) :
    InformationTheory.kerridgeInaccuracy (inidConcomitantMinPDF fY FY n α) fY =
      (1 + ((n : ℝ) - 1) / (((n : ℝ) + 1) * (n : ℝ)) * (∑ j : Fin n, α j)) *
          InformationTheory.kerridgeInaccuracy fY fY +
        2 * (((n : ℝ) - 1) / (((n : ℝ) + 1) * (n : ℝ))) * (∑ j : Fin n, α j) *
          phiQuantile fY Q := by
  obtain ⟨hFm, hFY⟩ := cdf_aemeasurable_and_mem_Icc hcont hF0 hlim hderiv hfpos
  rw [kerridgeInaccuracy_inidConcomitantMinPDF n α hFm hFY hint,
    phiFunctional_eq_phiQuantile hcont hF0 hlim hderiv hfpos hQpos hQ]

/-- Kerridge inaccuracy between the INID maximum-concomitant density $f_{[n:n]}$ and the parent
density $f_Y$, expressed via `phiFunctional`. -/
theorem kerridgeInaccuracy_inidConcomitantMaxPDF {fY FY : ℝ → ℝ}
    (n : ℕ) (α : Fin n → ℝ)
    (hFm : AEMeasurable FY (volume.restrict (Set.Ioi (0 : ℝ))))
    (hFY : ∀ y ∈ Set.Ioi (0 : ℝ), FY y ∈ Set.Icc (0 : ℝ) 1)
    (hint : IntegrableOn (fun y ↦ fY y * Real.log (fY y)) (Set.Ioi 0)) :
    InformationTheory.kerridgeInaccuracy (inidConcomitantMaxPDF fY FY n α) fY =
      (1 - ((n : ℝ) - 1) / (((n : ℝ) + 1) * (n : ℝ)) * (∑ j : Fin n, α j)) *
          InformationTheory.kerridgeInaccuracy fY fY -
        2 * (((n : ℝ) - 1) / (((n : ℝ) + 1) * (n : ℝ))) * (∑ j : Fin n, α j) *
          phiFunctional fY FY := by
  have heq : inidConcomitantMaxPDF fY FY n α =
      fun y ↦ fY y * (1 + (-(((n : ℝ) - 1) / (((n : ℝ) + 1) * (n : ℝ)) *
        (∑ j : Fin n, α j))) * (1 - 2 * FY y)) := by
    ext y
    rw [inidConcomitantMaxPDF_apply]
    ring
  rw [heq]
  have h := kerridgeInaccuracy_linearPerturb
    (-(((n : ℝ) - 1) / (((n : ℝ) + 1) * (n : ℝ)) * (∑ j : Fin n, α j))) hFm hFY hint
  linarith

/-- Kerridge inaccuracy between the INID maximum-concomitant density $f_{[n:n]}$ and the parent
density $f_Y$, expressed via `phiQuantile`. -/
theorem kerridgeInaccuracy_inidConcomitantMaxPDF_quantile {FY fY Q : ℝ → ℝ}
    (n : ℕ) (α : Fin n → ℝ)
    (hcont : ContinuousOn FY (Set.Ici 0))
    (hF0 : FY 0 = 0)
    (hlim : Tendsto FY atTop (𝓝 1))
    (hderiv : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt FY (fY y) y)
    (hfpos : ∀ y ∈ Set.Ioi (0 : ℝ), 0 < fY y)
    (hQpos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < Q u)
    (hQ : ∀ u ∈ Set.Ioo (0 : ℝ) 1, FY (Q u) = u)
    (hint : IntegrableOn (fun y ↦ fY y * Real.log (fY y)) (Set.Ioi 0)) :
    InformationTheory.kerridgeInaccuracy (inidConcomitantMaxPDF fY FY n α) fY =
      (1 - ((n : ℝ) - 1) / (((n : ℝ) + 1) * (n : ℝ)) * (∑ j : Fin n, α j)) *
          InformationTheory.kerridgeInaccuracy fY fY -
        2 * (((n : ℝ) - 1) / (((n : ℝ) + 1) * (n : ℝ))) * (∑ j : Fin n, α j) *
          phiQuantile fY Q := by
  obtain ⟨hFm, hFY⟩ := cdf_aemeasurable_and_mem_Icc hcont hF0 hlim hderiv hfpos
  rw [kerridgeInaccuracy_inidConcomitantMaxPDF n α hFm hFY hint,
    phiFunctional_eq_phiQuantile hcont hF0 hlim hderiv hfpos hQpos hQ]

/-- Difference $A_n = I(f_{[n:n]}, f_Y) - I(f_{[1:n]}, f_Y)$ for INID Morgenstern extremes. -/
theorem inidConcomitant_inaccuracy_diff {fY FY : ℝ → ℝ}
    (n : ℕ) (α : Fin n → ℝ)
    (hFm : AEMeasurable FY (volume.restrict (Set.Ioi (0 : ℝ))))
    (hFY : ∀ y ∈ Set.Ioi (0 : ℝ), FY y ∈ Set.Icc (0 : ℝ) 1)
    (hint : IntegrableOn (fun y ↦ fY y * Real.log (fY y)) (Set.Ioi 0)) :
    InformationTheory.kerridgeInaccuracy (inidConcomitantMaxPDF fY FY n α) fY -
        InformationTheory.kerridgeInaccuracy (inidConcomitantMinPDF fY FY n α) fY =
      -(2 * ((n : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) + 1))) *
        (InformationTheory.kerridgeInaccuracy fY fY * (∑ j : Fin n, α j) +
          2 * (∑ j : Fin n, α j) * phiFunctional fY FY) := by
  rw [kerridgeInaccuracy_inidConcomitantMaxPDF n α hFm hFY hint,
    kerridgeInaccuracy_inidConcomitantMinPDF n α hFm hFY hint]
  ring

/-- For $n \ge 2$, if $\Delta = H(Y)\sum_j \alpha_j + 2(\sum_j \alpha_j)\phi_f > 0$, then
$I(f_{[n:n]}, f_Y) - I(f_{[1:n]}, f_Y) < 0$. -/
theorem inidConcomitant_inaccuracy_diff_neg_of_pos {fY FY : ℝ → ℝ}
    {n : ℕ} (hn : 2 ≤ n) (α : Fin n → ℝ)
    (hFm : AEMeasurable FY (volume.restrict (Set.Ioi (0 : ℝ))))
    (hFY : ∀ y ∈ Set.Ioi (0 : ℝ), FY y ∈ Set.Icc (0 : ℝ) 1)
    (hint : IntegrableOn (fun y ↦ fY y * Real.log (fY y)) (Set.Ioi 0))
    (hΔ : 0 < InformationTheory.kerridgeInaccuracy fY fY * (∑ j : Fin n, α j) +
      2 * (∑ j : Fin n, α j) * phiFunctional fY FY) :
    InformationTheory.kerridgeInaccuracy (inidConcomitantMaxPDF fY FY n α) fY -
      InformationTheory.kerridgeInaccuracy (inidConcomitantMinPDF fY FY n α) fY < 0 := by
  rw [inidConcomitant_inaccuracy_diff n α hFm hFY hint]
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hfac : 0 < 2 * ((n : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) + 1)) := by
    apply div_pos <;> nlinarith
  nlinarith

/-- For $n \ge 2$, if $\Delta = H(Y)\sum_j \alpha_j + 2(\sum_j \alpha_j)\phi_f < 0$, then
$I(f_{[n:n]}, f_Y) - I(f_{[1:n]}, f_Y) > 0$. -/
theorem inidConcomitant_inaccuracy_diff_pos_of_neg {fY FY : ℝ → ℝ}
    {n : ℕ} (hn : 2 ≤ n) (α : Fin n → ℝ)
    (hFm : AEMeasurable FY (volume.restrict (Set.Ioi (0 : ℝ))))
    (hFY : ∀ y ∈ Set.Ioi (0 : ℝ), FY y ∈ Set.Icc (0 : ℝ) 1)
    (hint : IntegrableOn (fun y ↦ fY y * Real.log (fY y)) (Set.Ioi 0))
    (hΔ : InformationTheory.kerridgeInaccuracy fY fY * (∑ j : Fin n, α j) +
      2 * (∑ j : Fin n, α j) * phiFunctional fY FY < 0) :
    0 < InformationTheory.kerridgeInaccuracy (inidConcomitantMaxPDF fY FY n α) fY -
      InformationTheory.kerridgeInaccuracy (inidConcomitantMinPDF fY FY n α) fY := by
  rw [inidConcomitant_inaccuracy_diff n α hFm hFY hint]
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hfac : 0 < 2 * ((n : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) + 1)) := by
    apply div_pos <;> nlinarith
  nlinarith

/-- Sum identity $I(f_{[n:n]}, f_Y) + I(f_{[1:n]}, f_Y) = 2 H(Y)$ for INID Morgenstern extremes. -/
theorem inidConcomitant_inaccuracy_add {fY FY : ℝ → ℝ}
    (n : ℕ) (α : Fin n → ℝ)
    (hFm : AEMeasurable FY (volume.restrict (Set.Ioi (0 : ℝ))))
    (hFY : ∀ y ∈ Set.Ioi (0 : ℝ), FY y ∈ Set.Icc (0 : ℝ) 1)
    (hint : IntegrableOn (fun y ↦ fY y * Real.log (fY y)) (Set.Ioi 0)) :
    InformationTheory.kerridgeInaccuracy (inidConcomitantMaxPDF fY FY n α) fY +
        InformationTheory.kerridgeInaccuracy (inidConcomitantMinPDF fY FY n α) fY =
      2 * InformationTheory.kerridgeInaccuracy fY fY := by
  rw [kerridgeInaccuracy_inidConcomitantMaxPDF n α hFm hFY hint,
    kerridgeInaccuracy_inidConcomitantMinPDF n α hFm hFY hint]
  ring

/-! ### Concomitants of upper record values -/

/-- Kerridge inaccuracy between the concomitant density $f_{R_{[r]}}$ of the $r$-th upper record
value and the parent density $f_Y$, expressed via `phiFunctional`. -/
theorem kerridgeInaccuracy_concomitantRecordPDF_integral {fY FY : ℝ → ℝ}
    (α : ℝ) {r : ℕ} (hr : 1 ≤ r)
    (hFm : AEMeasurable FY (volume.restrict (Set.Ioi (0 : ℝ))))
    (hFY : ∀ y ∈ Set.Ioi (0 : ℝ), FY y ∈ Set.Icc (0 : ℝ) 1)
    (hint : IntegrableOn (fun y ↦ fY y * Real.log (fY y)) (Set.Ioi 0)) :
    InformationTheory.kerridgeInaccuracy (concomitantRecordPDF fY FY α r) fY =
      (1 + α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)) * InformationTheory.kerridgeInaccuracy fY fY +
        2 * α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1) * phiFunctional fY FY := by
  rw [concomitantRecordPDF_def,
    kerridgeInaccuracy_concomitantGOSPDF_integral α r r (-1) 1 hFm hFY hint,
    gosCStar_record r hr]

/-- Kerridge inaccuracy between the concomitant density $f_{R_{[r]}}$ of the $r$-th upper record
value and the parent density $f_Y$, expressed via `phiQuantile`. -/
theorem kerridgeInaccuracy_concomitantRecordPDF_quantile {FY fY Q : ℝ → ℝ}
    (α : ℝ) {r : ℕ} (hr : 1 ≤ r)
    (hcont : ContinuousOn FY (Set.Ici 0))
    (hF0 : FY 0 = 0)
    (hlim : Tendsto FY atTop (𝓝 1))
    (hderiv : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt FY (fY y) y)
    (hfpos : ∀ y ∈ Set.Ioi (0 : ℝ), 0 < fY y)
    (hQpos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < Q u)
    (hQ : ∀ u ∈ Set.Ioo (0 : ℝ) 1, FY (Q u) = u)
    (hint : IntegrableOn (fun y ↦ fY y * Real.log (fY y)) (Set.Ioi 0)) :
    InformationTheory.kerridgeInaccuracy (concomitantRecordPDF fY FY α r) fY =
      (1 + α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1)) * InformationTheory.kerridgeInaccuracy fY fY +
        2 * α * ((2 : ℝ) ^ (1 - (r : ℤ)) - 1) * phiQuantile fY Q := by
  rw [concomitantRecordPDF_def,
    kerridgeInaccuracy_concomitantGOSPDF_quantile α r r (-1) 1 hcont hF0 hlim hderiv hfpos hQpos
      hQ hint,
    gosCStar_record r hr]

/-! ### Reverse inaccuracy and quantile-density representation -/

/-- Reverse Kerridge inaccuracy between the parent density $f_Y$ and the GOS concomitant density
$g_{[r,n,m,k]}$, expressed via the parent Shannon entropy $H(Y)$ and a uniform expectation over
$U \sim \mathrm{Uniform}(0, 1)$. -/
theorem kerridgeInaccuracy_parent_concomitantGOSPDF {FY fY : ℝ → ℝ}
    {α : ℝ} {r n : ℕ} {m k : ℝ}
    (hcont : ContinuousOn FY (Set.Ici 0))
    (hF0 : FY 0 = 0)
    (hlim : Tendsto FY atTop (𝓝 1))
    (hderiv : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt FY (fY y) y)
    (hfpos : ∀ y ∈ Set.Ioi (0 : ℝ), 0 < fY y)
    (hα : |α| ≤ 1)
    (hr : 1 ≤ r)
    (hγ : ∀ j ∈ Finset.Icc 1 r, 0 < gosGamma n m k j)
    (hint : IntegrableOn (fun y ↦ fY y * Real.log (fY y)) (Set.Ioi 0)) :
    InformationTheory.kerridgeInaccuracy fY (concomitantGOSPDF fY FY α r n m k) =
      InformationTheory.kerridgeInaccuracy fY fY -
        ∫ u, Real.log (1 + α * gosCStar r n m k * (1 - 2 * u))
          ∂TauCeti.Probability.uniformMeasure 0 1 := by
  obtain ⟨hmono, himg, hFY_Ioo⟩ := cdf_image_and_mem_Ioo hcont hF0 hlim hderiv hfpos
  set c : ℝ := α * gosCStar r n m k
  have hsplit : Set.EqOn
      (fun y ↦ fY y * Real.log (concomitantGOSPDF fY FY α r n m k y))
      (fun y ↦ fY y * Real.log (fY y) + fY y * Real.log (1 + c * (1 - 2 * FY y)))
      (Set.Ioi (0 : ℝ)) := by
    intro y hy
    have hFy : FY y ∈ Set.Ioo (0 : ℝ) 1 := hFY_Ioo y hy
    have hfac : 0 < 1 + c * (1 - 2 * FY y) :=
      (one_add_mul_gosCStar_pos hα hr hγ ⟨hFy.1.le, hFy.2.le⟩).1
    dsimp only
    rw [concomitantGOSPDF_apply, Real.log_mul (hfpos y hy).ne' hfac.ne']
    ring
  have hlog_int_Ioo : IntegrableOn (fun u ↦ Real.log (1 + c * (1 - 2 * u))) (Set.Ioo 0 1) := by
    have hcont_Icc : ContinuousOn (fun u ↦ Real.log (1 + c * (1 - 2 * u))) (Set.Icc 0 1) := by
      refine ContinuousOn.log ?_ ?_
      · exact continuousOn_const.add
          (continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)))
      · intro u hu
        exact (one_add_mul_gosCStar_pos hα hr hγ hu).1.ne'
    exact (hcont_Icc.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hint_pert : IntegrableOn
      (fun y ↦ fY y * Real.log (1 + c * (1 - 2 * FY y))) (Set.Ioi 0) := by
    have hiff := MeasureTheory.integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
      measurableSet_Ioi
      (fun y hy ↦ (hderiv y hy).hasDerivWithinAt)
      (hmono.monotoneOn.mono Set.Ioi_subset_Ici_self)
      (fun u ↦ Real.log (1 + c * (1 - 2 * u)))
    rw [himg] at hiff
    simpa only [smul_eq_mul] using hiff.mp hlog_int_Ioo
  have hcov :
      ∫ u, Real.log (1 + c * (1 - 2 * u)) ∂TauCeti.Probability.uniformMeasure 0 1 =
        ∫ y in Set.Ioi (0 : ℝ), fY y * Real.log (1 + c * (1 - 2 * FY y)) := by
    rw [integral_uniformMeasure_zero_one, ← himg,
      MeasureTheory.integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi
        (fun y hy ↦ (hderiv y hy).hasDerivWithinAt)
        (hmono.monotoneOn.mono Set.Ioi_subset_Ici_self)]
    simp only [smul_eq_mul]
  rw [InformationTheory.kerridgeInaccuracy_def, InformationTheory.kerridgeInaccuracy_def,
    setIntegral_congr_fun measurableSet_Ioi hsplit,
    integral_add hint hint_pert, hcov]
  ring

/-- Quantile-density representation of $I(g_{[r,n,m,k]}, f_Y)$ in terms of a quantile density
function $q$ satisfying $q(u) f_Y(Q(u)) = 1$ on $(0, 1)$, expressed as expectations under
$U \sim \mathrm{Uniform}(0, 1)$. -/
theorem kerridgeInaccuracy_concomitantGOSPDF_quantileDensity {FY fY Q q : ℝ → ℝ}
    (α : ℝ) (r n : ℕ) (m k : ℝ)
    (hcont : ContinuousOn FY (Set.Ici 0))
    (hF0 : FY 0 = 0)
    (hlim : Tendsto FY atTop (𝓝 1))
    (hderiv : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt FY (fY y) y)
    (hfpos : ∀ y ∈ Set.Ioi (0 : ℝ), 0 < fY y)
    (hQpos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < Q u)
    (hQ : ∀ u ∈ Set.Ioo (0 : ℝ) 1, FY (Q u) = u)
    (hq : ∀ u ∈ Set.Ioo (0 : ℝ) 1, q u * fY (Q u) = 1)
    (hint : IntegrableOn (fun y ↦ fY y * Real.log (fY y)) (Set.Ioi 0)) :
    InformationTheory.kerridgeInaccuracy (concomitantGOSPDF fY FY α r n m k) fY =
      (∫ u, Real.log (q u) ∂TauCeti.Probability.uniformMeasure 0 1) +
        α * gosCStar r n m k *
          ∫ u, (1 - 2 * u) * Real.log (q u) ∂TauCeti.Probability.uniformMeasure 0 1 := by
  obtain ⟨hmono, himg, hFY_Ioo⟩ := cdf_image_and_mem_Ioo hcont hF0 hlim hderiv hfpos
  obtain ⟨hFm, hFY⟩ := cdf_aemeasurable_and_mem_Icc hcont hF0 hlim hderiv hfpos
  have hlog_q : ∀ y ∈ Set.Ioi (0 : ℝ), Real.log (q (FY y)) = -Real.log (fY y) := by
    intro y hy
    have hFy : FY y ∈ Set.Ioo (0 : ℝ) 1 := hFY_Ioo y hy
    have hQFy : Q (FY y) = y := quantile_comp_cdf_eq hmono hFY_Ioo hQpos hQ hy
    have hmul : q (FY y) * fY y = 1 := by
      have h1 := hq (FY y) hFy
      rwa [hQFy] at h1
    have hqeq : q (FY y) = (fY y)⁻¹ := eq_inv_of_mul_eq_one_left hmul
    rw [hqeq, Real.log_inv]
  have h1 :
      ∫ u, Real.log (q u) ∂TauCeti.Probability.uniformMeasure 0 1 =
        InformationTheory.kerridgeInaccuracy fY fY := by
    rw [integral_uniformMeasure_zero_one, ← himg,
      MeasureTheory.integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi
        (fun y hy ↦ (hderiv y hy).hasDerivWithinAt)
        (hmono.monotoneOn.mono Set.Ioi_subset_Ici_self),
      InformationTheory.kerridgeInaccuracy_def, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    simp only [smul_eq_mul, hlog_q y hy]
    ring
  have h2 :
      ∫ u, (1 - 2 * u) * Real.log (q u) ∂TauCeti.Probability.uniformMeasure 0 1 =
        InformationTheory.kerridgeInaccuracy fY fY + 2 * phiFunctional fY FY := by
    have hint2 : IntegrableOn (fun y ↦ fY y * FY y * Real.log (fY y)) (Set.Ioi 0) :=
      integrableOn_Ioi_pdf_mul_cdf_mul_log hFm hFY hint
    rw [integral_uniformMeasure_zero_one, ← himg,
      MeasureTheory.integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi
        (fun y hy ↦ (hderiv y hy).hasDerivWithinAt)
        (hmono.monotoneOn.mono Set.Ioi_subset_Ici_self),
      InformationTheory.kerridgeInaccuracy_def, phiFunctional_def]
    have hcongr :
        ∫ y in Set.Ioi (0 : ℝ), fY y • ((1 - 2 * FY y) * Real.log (q (FY y))) =
          ∫ y in Set.Ioi (0 : ℝ),
            (2 * (fY y * FY y * Real.log (fY y)) - fY y * Real.log (fY y)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      simp only [smul_eq_mul, hlog_q y hy]
      ring
    rw [hcongr, integral_sub (hint2.const_mul 2) hint, integral_const_mul]
    ring
  rw [kerridgeInaccuracy_concomitantGOSPDF_integral α r n m k hFm hFY hint, h1, h2]
  ring

/-- Quantile-density representation of $I(g_{[r,n,m,k]}, f_Y)$ using the actual derivative
`deriv Q` of a differentiable quantile function $Q$ satisfying $F_Y(Q(u)) = u$ on $(0, 1)$. -/
theorem kerridgeInaccuracy_concomitantGOSPDF_deriv_quantile {FY fY Q : ℝ → ℝ}
    (α : ℝ) (r n : ℕ) (m k : ℝ)
    (hcont : ContinuousOn FY (Set.Ici 0))
    (hF0 : FY 0 = 0)
    (hlim : Tendsto FY atTop (𝓝 1))
    (hderiv : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt FY (fY y) y)
    (hfpos : ∀ y ∈ Set.Ioi (0 : ℝ), 0 < fY y)
    (hQpos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < Q u)
    (hQ : ∀ u ∈ Set.Ioo (0 : ℝ) 1, FY (Q u) = u)
    (hQdiff : ∀ u ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ Q u)
    (hint : IntegrableOn (fun y ↦ fY y * Real.log (fY y)) (Set.Ioi 0)) :
    InformationTheory.kerridgeInaccuracy (concomitantGOSPDF fY FY α r n m k) fY =
      (∫ u, Real.log (deriv Q u) ∂TauCeti.Probability.uniformMeasure 0 1) +
        α * gosCStar r n m k *
          ∫ u, (1 - 2 * u) * Real.log (deriv Q u) ∂TauCeti.Probability.uniformMeasure 0 1 := by
  refine kerridgeInaccuracy_concomitantGOSPDF_quantileDensity α r n m k hcont hF0 hlim hderiv
    hfpos hQpos hQ (fun u hu ↦ ?_) hint
  have hcomp : HasDerivAt (FY ∘ Q) (fY (Q u) * deriv Q u) u :=
    (hderiv (Q u) (hQpos u hu)).comp u (hQdiff u hu).hasDerivAt
  have hev : (FY ∘ Q) =ᶠ[𝓝 u] id := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    exact hQ v hv
  have hid : HasDerivAt (FY ∘ Q) 1 u := (hasDerivAt_id u).congr_of_eventuallyEq hev
  have hmul : fY (Q u) * deriv Q u = 1 := hcomp.unique hid
  linarith

end Papers.arxiv_2009_01800
