/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2011_05246.Spectral

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.UniformConvergence
import PaperLib.Analysis.Fourier.CosineSeries
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Spatial Constancy After Detachment and Repaired Detached Mode Decay

This module proves the main theorem and the sharp repaired energy-decay corollary for dissipative
weak solutions of the adhesive beam equation (`Papers.arxiv_2011_05246.IsDissipativeSolution`):

1. `Papers.arxiv_2011_05246.IsDissipativeSolution.eq_const_at_zero_of_ae_eq_const` and
   `Papers.arxiv_2011_05246.IsDissipativeSolution.eq_const_of_pos_modeCoeff_eq_zero`: spatial
   identification
   from Fourier cosine coordinates and continuous spatial slices.
2. `Papers.arxiv_2011_05246.IsDissipativeSolution.preCrossing_of_const_init_of_detached`: given
spatially
   constant initial data `(c₀, c₁)` with `|c₀| < 1` and a detached time `t̄ > 0` where
   `|u(t̄, x)| > 1` on `[0, L]`, isolates the first threshold-crossing time `t_* ∈ (0, t̄)`, shows
   that `u` is spatially constant on `[0, t_*]` with `|u(t_*, x)| = 1` and strictly nonzero
   mean velocity `σ * v₀(t_*) > 0`.
3. `Papers.arxiv_2011_05246.IsDissipativeSolution.spatially_const_after_detachment` (`Theorem
1.1`): under
   constant initial data with `|v₀| < 1`, detachment at `t̄ > 0`, `C¹` regularity
   (`IsC1BeamReg`), and energy preservation (`IsEnergyPreserving`), proves that `u(t, ·)` is
   spatially constant for every `t ≥ t̄`.
4. `Papers.arxiv_2011_05246.IsDissipativeSolution.mode_decay_of_detached_from` (`Corollary 2.1`,
repaired):
   for any dissipative solution detached on `(t₀, ∞)`, proves the mean-velocity bound
   `C₁² ≤ 2 E[u](0) - L κ₂²`, the finite `H²` series bound `∑_{n=1}^∞ Bₙ² n⁴ < ∞`, `o(n⁻²)` mode
   decay, and the sharp conditional `O(n^{-5/2})` rate under antitonicity of `n ↦ Bₙ² n⁴`.

## Main declarations

* `Papers.arxiv_2011_05246.IsDissipativeSolution.eq_const_at_zero_of_ae_eq_const`,
  `Papers.arxiv_2011_05246.IsDissipativeSolution.eq_const_of_pos_modeCoeff_eq_zero`,
  `Papers.arxiv_2011_05246.IsDissipativeSolution.preCrossing_of_const_init_of_detached`.
* `Papers.arxiv_2011_05246.IsDissipativeSolution.spatially_const_after_detachment`.
* `Papers.arxiv_2011_05246.IsDissipativeSolution.mode_decay_of_detached_from`,
  `Papers.arxiv_2011_05246.IsDissipativeSolution.detached_const_init_bounds`.

## Source correspondence

In `Scale_coupling-fin.tex`:
* `\label{th:main}`:
  `Papers.arxiv_2011_05246.IsDissipativeSolution.spatially_const_after_detachment`.
* `\label{cor:1}`: `Papers.arxiv_2011_05246.IsDissipativeSolution.mode_decay_of_detached_from` and
  `Papers.arxiv_2011_05246.IsDissipativeSolution.detached_const_init_bounds`.

## Formalization Notes

* `\label{cor:1}` assumes `¬(1.10)` alongside `(1.8)` and `(1.9)`, which is impossible for
  dissipative solutions, and infers `Bₙ ≲ n^{-5/2}` solely from `∑_{n=1}^∞ Bₙ² n⁴ < ∞`;
  `mode_decay_of_detached_from` formalizes the sharp `o(n⁻²)` conclusion unconditionally in the
  detached regime and isolates antitonicity of `n ↦ Bₙ² n⁴` for `O(n^{-5/2})`.
-/

public section

noncomputable section

namespace Papers.arxiv_2011_05246

open MeasureTheory Set Filter intervalIntegral
open scoped Real Interval RealInnerProductSpace Topology

section SpatialIdentification

/-- Interval integral of `(g x) * cos(k π x / L)` vanishes iff the `k`-th cosine mode coefficient
vanishes. -/
private lemma integral_mul_cos_eq_zero_of_mode {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    {k : ℕ} (hk : ∫ x in (0 : ℝ)..L, g x * FourierSeries.intervalCosineMode 0 L k x = 0) :
    ∫ x in (0 : ℝ)..L, g x * Real.cos ((k : ℝ) * π * (x - 0) / (L - 0)) = 0 := by
  by_cases hk0 : k = 0
  · subst hk0
    have hc : ∫ x in (0 : ℝ)..L, g x * FourierSeries.intervalCosineMode 0 L 0 x =
        (1 / Real.sqrt L) * ∫ x in (0 : ℝ)..L, g x := by
      simp_rw [FourierSeries.intervalCosineMode_zero, sub_zero, mul_comm (g _) (1 / Real.sqrt L)]
      exact intervalIntegral.integral_const_mul _ _
    rw [hc] at hk
    have hpos : (1 / Real.sqrt L) ≠ 0 := by positivity
    simpa using (mul_eq_zero.mp hk).resolve_left hpos
  · have hfn : (fun x ↦ g x * FourierSeries.intervalCosineMode 0 L k x) =
        fun x ↦ Real.sqrt (2 / L) *
          (g x * Real.cos ((k : ℝ) * π * (x - 0) / (L - 0))) := by
      ext x
      rw [FourierSeries.intervalCosineMode_ne_zero hk0, FourierSeries.intervalCosineWaveNumber_def,
          sub_zero]
      ring_nf
    rw [hfn, intervalIntegral.integral_const_mul] at hk
    have hpos : Real.sqrt (2 / L) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    exact (mul_eq_zero.mp hk).resolve_left hpos

/-- If `v₀ =ᵐ c₀` on `(0, L)`, then the continuous initial slice `u 0` equals `c₀` everywhere on
`[0, L]`. -/
theorem IsDissipativeSolution.eq_const_at_zero_of_ae_eq_const
    {L κ₁ κ₂ : ℝ} {hL : 0 < L}
    {v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {u : ℝ → ℝ → ℝ}
    {uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {h_u : ℝ → ℝ → ℝ}
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u) {c₀ : ℝ}
    (hv₀ : (TauCeti.Wkp.value 2 v₀ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)] fun _ ↦ c₀) :
    ∀ x ∈ Icc (0 : ℝ) L, u 0 x = c₀ := by
  have hmem : MemLp (fun x ↦ u 0 x - c₀) 2 (volume.restrict (Ioc 0 L)) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact
      ((h.continuousOn_space le_rfl).sub continuousOn_const)
      isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self 2
  have horth : ∀ k : ℕ,
      ∫ x in (0 : ℝ)..L, (u 0 x - c₀) * Real.cos ((k : ℝ) * π * (x - 0) / (L - 0)) = 0 := by
    intro k
    refine integral_mul_cos_eq_zero_of_mode hL ?_
    have hi1 : IntervalIntegrable (fun x ↦ u 0 x * FourierSeries.intervalCosineMode 0 L k x)
        volume 0 L :=
      ((h.continuousOn_space le_rfl).mul
        (FourierSeries.continuous_intervalCosineMode 0 L k).continuousOn).intervalIntegrable_of_Icc
        hL.le
    have hi2 : IntervalIntegrable (fun x ↦ c₀ * FourierSeries.intervalCosineMode 0 L k x)
        volume 0 L :=
      (continuous_const.mul (FourierSeries.continuous_intervalCosineMode 0 L
          k)).intervalIntegrable _ _
    have hsub : (fun x ↦ (u 0 x - c₀) * FourierSeries.intervalCosineMode 0 L k x) =
        fun x ↦ u 0 x * FourierSeries.intervalCosineMode 0 L k x -
          c₀ * FourierSeries.intervalCosineMode 0 L k x := by
      ext x; ring
    rw [hsub, intervalIntegral.integral_sub hi1 hi2, ← modeCoeff_def, h.modeCoeff_zero_eq k]
    have hv₀_eq : TauCeti.Wkp.value 2 v₀ = constLp L c₀ :=
      Lp.ext (hv₀.trans (coeFn_constLp L c₀).symm)
    rw [hv₀_eq, intervalCosineBasis_repr_constLp hL,
      ← modeCoeff_const (t := 0) hL c₀ k, modeCoeff_def, sub_self]
  have hae := TauCeti.ae_eq_zero_of_forall_integral_mul_cos_eq_zero hmem horth
  have hae_u : u 0 =ᵐ[volume.restrict (Icc 0 L)] fun _ ↦ c₀ := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    filter_upwards [hae] with x hx
    exact sub_eq_zero.mp hx
  have heq := Measure.eqOn_Icc_of_ae_eq volume hL.ne hae_u (h.continuousOn_space le_rfl)
    continuousOn_const
  exact fun x hx ↦ heq hx

/-- At any time `t ≥ 0`, if all positive cosine coordinates `modeCoeff L u n t` (`n ≥ 1`) vanish,
then `u t` is identically equal to `modeCoeff L u 0 t / √L` on `[0, L]`. -/
theorem IsDissipativeSolution.eq_const_of_pos_modeCoeff_eq_zero
    {L κ₁ κ₂ : ℝ} {hL : 0 < L}
    {v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {u : ℝ → ℝ → ℝ}
    {uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {h_u : ℝ → ℝ → ℝ}
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u) {t : ℝ} (ht : 0 ≤ t)
    (hzero : ∀ n : ℕ, 0 < n → modeCoeff L u n t = 0) :
    ∀ x ∈ Icc (0 : ℝ) L, u t x = modeCoeff L u 0 t / Real.sqrt L := by
  have hmem : MemLp (u t) 2 (volume.restrict (Ioc 0 L)) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact (h.continuousOn_space ht) isCompact_Icc
      measurableSet_Ioc Ioc_subset_Icc_self 2
  have hae := TauCeti.ae_eq_const_of_forall_pos_integral_mul_cos_eq_zero hL hmem fun k hk ↦
    integral_mul_cos_eq_zero_of_mode hL (by rw [← modeCoeff_def]; exact hzero k hk)
  have havg : (∫ x in (0 : ℝ)..L, u t x) / (L - 0) = modeCoeff L u 0 t / Real.sqrt L := by
    have hα : modeCoeff L u 0 t = (1 / Real.sqrt L) * ∫ x in (0 : ℝ)..L, u t x := by
      rw [modeCoeff_def]
      simp_rw [FourierSeries.intervalCosineMode_zero, sub_zero, mul_comm (u t _) (1 / Real.sqrt L)]
      exact intervalIntegral.integral_const_mul _ _
    have hne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
    have hLsq : L = Real.sqrt L * Real.sqrt L := (Real.mul_self_sqrt hL.le).symm
    rw [hα, sub_zero]
    calc
      (∫ x in (0 : ℝ)..L, u t x) / L
          = (∫ x in (0 : ℝ)..L, u t x) / (Real.sqrt L * Real.sqrt L) := by rw [← hLsq]
      _ = ((1 / Real.sqrt L) * ∫ x in (0 : ℝ)..L, u t x) / Real.sqrt L := by
        field_simp [hne]
  rw [havg] at hae
  have hae_icc : u t =ᵐ[volume.restrict (Icc 0 L)] fun _ ↦ modeCoeff L u 0 t / Real.sqrt L := by
    rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hae
  have heq := Measure.eqOn_Icc_of_ae_eq volume hL.ne hae_icc (h.continuousOn_space ht)
    continuousOn_const
  exact fun x hx ↦ heq hx

end SpatialIdentification

section PreCrossingAnalysis

/-- **First-crossing and pre-detachment analysis:**
Given spatially constant initial data `(c₀, c₁)` with `|c₀| < 1` and a time `tbar > 0` where
`|u tbar x| > 1` on `[0, L]`, there exists a first crossing time `tStar ∈ (0, tbar)` and a sign
`σ ∈ {1, -1}` such that:
1. `|u t x| < 1` for all `t ∈ [0, tStar)` and `x ∈ [0, L]`;
2. `u t x = α₀(t) / √L` is spatially constant for all `t ∈ [0, tStar]` and `x ∈ [0, L]`;
3. `α₀(tStar) = σ √L`, `αₙ(tStar) = 0`, `vₙ(tStar) = 0` for all `n ≥ 1`;
4. `v₀(tStar)² = L (c₁² + κ₂² c₀² - κ₂²)` and `0 < σ * v₀(tStar)`. -/
theorem IsDissipativeSolution.preCrossing_of_const_init_of_detached
    {L κ₁ κ₂ : ℝ} {hL : 0 < L} (hκ₁ : 0 < κ₁)
    {v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {u : ℝ → ℝ → ℝ}
    {uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {h_u : ℝ → ℝ → ℝ}
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u)
    {c₀ c₁ : ℝ} (hc₀ : |c₀| < 1)
    (hv₀ : (TauCeti.Wkp.value 2 v₀ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)] fun _ ↦ c₀)
    (hv₁ : (v₁ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)] fun _ ↦ c₁)
    {tbar : ℝ} (htbar : 0 < tbar)
    (hdet : ∀ x ∈ Icc (0 : ℝ) L, 1 < |u tbar x|) :
    ∃ tStar ∈ Ioo (0 : ℝ) tbar, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (∀ t ∈ Ico (0 : ℝ) tStar, ∀ x ∈ Icc (0 : ℝ) L, |u t x| < 1) ∧
      (∀ t ∈ Icc (0 : ℝ) tStar, ∀ x ∈ Icc (0 : ℝ) L,
        u t x = modeCoeff L u 0 t / Real.sqrt L) ∧
      modeCoeff L u 0 tStar = σ * Real.sqrt L ∧
      (∀ n : ℕ, 0 < n →
        modeCoeff L u n tStar = 0 ∧ modeVelocity L κ₁ hL v₁ u h_u n tStar = 0) ∧
      modeVelocity L κ₁ hL v₁ u h_u 0 tStar ^ 2 = L * (c₁ ^ 2 + κ₂ ^ 2 * c₀ ^ 2 - κ₂ ^ 2) ∧
      0 < σ * modeVelocity L κ₁ hL v₁ u h_u 0 tStar := by
  have hu0 := h.eq_const_at_zero_of_ae_eq_const hv₀
  have huc : UniformContinuousOn (Function.uncurry u) (Icc 0 tbar ×ˢ Icc 0 L) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (h.continuousOn.mono (Set.prod_mono Icc_subset_Ici_self Subset.rfl))
  let K : Set (ℝ × ℝ) := {p ∈ Icc 0 tbar ×ˢ Icc 0 L | 1 ≤ |u p.1 p.2|}
  have hK_comp : IsCompact K := by
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ |Function.uncurry u p|)
        (Icc 0 tbar ×ˢ Icc 0 L) :=
      (h.continuousOn.mono (Set.prod_mono Icc_subset_Ici_self Subset.rfl)).abs
    have hclosed : IsClosed K :=
      hcont.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) isClosed_Ici
    exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed fun _ hx ↦ hx.1
  let S : Set ℝ := Prod.fst '' K
  have hS_comp : IsCompact S := hK_comp.image continuous_fst
  have htbar_S : tbar ∈ S := by
    refine ⟨(tbar, 0), ⟨⟨⟨htbar.le, le_rfl⟩, ⟨le_rfl, hL.le⟩⟩, (hdet 0 ⟨le_rfl, hL.le⟩).le⟩, rfl⟩
  have hS_ne : S.Nonempty := ⟨tbar, htbar_S⟩
  have hS_bdd : BddBelow S := ⟨0, fun t ⟨p, hp, hpt⟩ ↦ hpt ▸ hp.1.1.1⟩
  let tStar : ℝ := sInf S
  have htStar_S : tStar ∈ S := hS_comp.isClosed.csInf_mem hS_ne hS_bdd
  obtain ⟨⟨tStar', x₀⟩, ⟨⟨⟨htStar_0, htStar_tb⟩, hx₀⟩, hux₀⟩, hteq⟩ := htStar_S
  dsimp only at hteq
  rw [hteq] at htStar_0 htStar_tb hux₀
  have htStar_lt : ∀ t ∈ Ico (0 : ℝ) tStar, ∀ x ∈ Icc (0 : ℝ) L, |u t x| < 1 := by
    intro t ht x hx
    by_contra hge
    have ht_S : t ∈ S :=
      ⟨(t, x), ⟨⟨⟨ht.1, ht.2.le.trans htStar_tb⟩, hx⟩, not_lt.mp hge⟩, rfl⟩
    exact not_lt_of_ge (csInf_le hS_bdd ht_S) ht.2
  have htStar_pos : 0 < tStar := by
    by_contra hle
    have ht0 : tStar = 0 := le_antisymm (not_lt.mp hle) htStar_0
    rw [ht0, hu0 x₀ hx₀] at hux₀
    linarith
  have htStar_lt_tb : tStar < tbar := by
    have hcont_tbar : ContinuousOn (fun x ↦ |u tbar x|) (Icc 0 L) :=
      (h.continuousOn_space htbar.le).abs
    obtain ⟨x_min, hx_min, hx_isMin⟩ :=
      isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.2 hL.le⟩ hcont_tbar
    let ε : ℝ := (|u tbar x_min| - 1) / 2
    have hε : 0 < ε := by
      have hm := hdet x_min hx_min
      dsimp only [ε]
      linarith
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
    let t₁ : ℝ := max (tbar / 2) (tbar - δ / 2)
    have ht₁_pos : 0 < t₁ := lt_max_of_lt_left (half_pos htbar)
    have ht₁_lt : t₁ < tbar := max_lt (half_lt_self htbar) (by linarith)
    have hlt_S : tStar ≤ t₁ := by
      have ht₁_S : t₁ ∈ S := by
        refine ⟨(t₁, 0), ⟨⟨⟨ht₁_pos.le, ht₁_lt.le⟩, ⟨le_rfl, hL.le⟩⟩, ?_⟩, rfl⟩
        have hdist : dist (t₁, (0 : ℝ)) (tbar, (0 : ℝ)) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
            abs_of_neg (sub_neg.mpr ht₁_lt)]
          have : tbar - δ / 2 ≤ t₁ := le_max_right _ _
          linarith
        have hdiff := hδ_uc (t₁, (0 : ℝ)) ⟨⟨ht₁_pos.le, ht₁_lt.le⟩, ⟨le_rfl, hL.le⟩⟩
          (tbar, (0 : ℝ)) ⟨⟨htbar.le, le_rfl⟩, ⟨le_rfl, hL.le⟩⟩ hdist
        rw [Real.dist_eq] at hdiff
        dsimp only [Function.uncurry] at hdiff ⊢
        have h1 : 1 + 2 * ε ≤ |u tbar 0| := by
          have hmin : |u tbar x_min| ≤ |u tbar 0| := hx_isMin ⟨le_rfl, hL.le⟩
          dsimp only [ε]
          linarith
        have h2 := abs_sub_abs_le_abs_sub (u tbar 0) (u t₁ 0)
        rw [abs_sub_comm] at h2
        linarith [(abs_lt.mp hdiff).2]
      exact csInf_le hS_bdd ht₁_S
    exact lt_of_le_of_lt hlt_S ht₁_lt
  have hmodes_le : ∀ n : ℕ, 0 < n → ∀ t ∈ Icc (0 : ℝ) tStar,
      modeCoeff L u n t = 0 ∧ modeVelocity L κ₁ hL v₁ u h_u n t = 0 := by
    intro n hn t ht
    have hω : attachedFreq L κ₁ κ₂ n ≠ 0 := (attachedFreq_pos_of_pos hL hκ₁.ne' hn).ne'
    have hsubIcc : Icc (0 : ℝ) tStar ⊆ Ici 0 := Icc_subset_Ici_self
    have hv₀_n : modeVelocity L κ₁ hL v₁ u h_u n 0 = 0 := by
      rw [modeVelocity_zero]
      have hv₁_eq : v₁ = constLp L c₁ := Lp.ext (hv₁.trans (coeFn_constLp L c₁).symm)
      rw [hv₁_eq, intervalCosineBasis_repr_constLp hL]
      simp [hn.ne']
    have hα₀_n : modeCoeff L u n 0 = 0 := by
      rw [h.modeCoeff_zero_eq n]
      have hv₀_eq : TauCeti.Wkp.value 2 v₀ = constLp L c₀ :=
        Lp.ext (hv₀.trans (coeFn_constLp L c₀).symm)
      rw [hv₀_eq, intervalCosineBasis_repr_constLp hL]
      simp [hn.ne']
    exact ode_harmonic_zero_eq_of_integral htStar_pos.le (w := attachedFreq L κ₁ κ₂ n)
      ((continuousOn_modeCoeff hL h.continuousOn n).mono hsubIcc)
      ((h.continuousOn_modeVelocity n).mono hsubIcc)
      (fun s r hs hr _ ↦ h.modeCoeff_sub_eq_integral n hs hr)
      (fun s r hs hr hr_le ↦ h.modeVelocity_sub_attached le_rfl
        (fun τ hτ x hx ↦ htStar_lt τ ⟨hτ.1.le, hτ.2⟩ x (Ioo_subset_Icc_self hx))
        n hs hr hr_le)
      hα₀_n hv₀_n t ht
  have hconst_le : ∀ t ∈ Icc (0 : ℝ) tStar, ∀ x ∈ Icc (0 : ℝ) L,
      u t x = modeCoeff L u 0 t / Real.sqrt L :=
    fun t ht ↦ h.eq_const_of_pos_modeCoeff_eq_zero ht.1 fun n hn ↦ (hmodes_le n hn t ht).1
  have hux₀_le : |u tStar x₀| ≤ 1 := by
    have hlim : Tendsto (fun t ↦ |u t x₀|) (𝓝[<] tStar) (𝓝 |u tStar x₀|) := by
      have hc : ContinuousWithinAt (fun t ↦ |u t x₀|) (Iio tStar) tStar := by
        have hcomp : ContinuousOn (fun t ↦ |u t x₀|) (Icc 0 tStar) :=
          ((h.continuousOn.comp (continuousOn_id.prodMk continuousOn_const :
            ContinuousOn (fun t : ℝ ↦ (t, x₀)) (Icc 0 tStar))
            fun t ht ↦ ⟨ht.1, hx₀⟩).abs)
        exact (hcomp.continuousWithinAt ⟨htStar_pos.le, le_rfl⟩).mono_of_mem_nhdsWithin
          (by
            rw [mem_nhdsWithin]
            exact ⟨Ioi 0, isOpen_Ioi, htStar_pos, fun t ⟨ht0, hlt⟩ ↦ ⟨ht0.le, hlt.le⟩⟩)
      exact hc
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT htStar_pos] with t ht
    exact (htStar_lt t ⟨ht.1.le, ht.2⟩ x₀ hx₀).le
  have hux₀_eq : |u tStar x₀| = 1 := le_antisymm hux₀_le hux₀
  have hα_abs : |modeCoeff L u 0 tStar| = Real.sqrt L := by
    have h1 := hconst_le tStar ⟨htStar_pos.le, le_rfl⟩ x₀ hx₀
    have hposL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
    calc
      |modeCoeff L u 0 tStar|
          = |u tStar x₀ * Real.sqrt L| := by rw [h1, div_mul_cancel₀ _ hposL.ne']
      _ = |u tStar x₀| * Real.sqrt L := by rw [abs_mul, abs_of_nonneg hposL.le]
      _ = Real.sqrt L := by rw [hux₀_eq, one_mul]
  let σ : ℝ := if 0 < modeCoeff L u 0 tStar then 1 else -1
  have hσ_eq : σ = 1 ∨ σ = -1 := by
    dsimp only [σ]; split_ifs <;> simp
  have hα_σ : modeCoeff L u 0 tStar = σ * Real.sqrt L := by
    dsimp only [σ]
    split_ifs with hpos
    · rw [one_mul, ← abs_of_pos hpos, hα_abs]
    · have hneg : modeCoeff L u 0 tStar < 0 :=
        lt_of_le_of_ne (not_lt.mp hpos) fun h0 ↦ by
          rw [h0, abs_zero] at hα_abs
          exact (Real.sqrt_pos.mpr hL).ne' hα_abs.symm
      rw [← hα_abs, abs_of_neg hneg]; ring
  have hE₀ : modeVelocity L κ₁ hL v₁ u h_u 0 tStar ^ 2 =
      L * (c₁ ^ 2 + κ₂ ^ 2 * c₀ ^ 2 - κ₂ ^ 2) := by
    let y := modeCoeff L u 0
    let v := modeVelocity L κ₁ hL v₁ u h_u 0
    let E : ℝ → ℝ := fun t ↦ v t ^ 2 + κ₂ ^ 2 * y t ^ 2
    have hyc : ContinuousOn y (Icc 0 tStar) :=
      (continuousOn_modeCoeff hL h.continuousOn 0).mono Icc_subset_Ici_self
    have hvc : ContinuousOn v (Icc 0 tStar) :=
      (h.continuousOn_modeVelocity 0).mono Icc_subset_Ici_self
    have hEc : ContinuousOn E (Icc 0 tStar) :=
      (hvc.pow 2).add (continuousOn_const.mul (hyc.pow 2))
    have hyd : ∀ r ∈ Ioo (0 : ℝ) tStar, HasDerivAt y (v r) r := fun r hr ↦
      (h.hasDerivWithinAt_modeCoeff 0 hr.1.le).hasDerivAt (Ici_mem_nhds hr.1)
    have hvd : ∀ r ∈ Ioo (0 : ℝ) tStar, HasDerivAt v (-(κ₂ ^ 2 * y r)) r := fun r hr ↦ by
      have hint : IntervalIntegrable (fun s ↦ -(κ₂ ^ 2 * y s)) volume 0 tStar :=
        (continuousOn_const.mul hyc).neg.intervalIntegrable_of_Icc htStar_pos.le
      have hmeas : StronglyMeasurableAtFilter (fun s ↦ -(κ₂ ^ 2 * y s)) (𝓝 r) volume :=
        ((continuousOn_const.mul hyc).neg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter
          isOpen_Ioo r hr
      have hprim : HasDerivAt (fun s ↦ v 0 + ∫ x in (0 : ℝ)..s, -(κ₂ ^ 2 * y x))
          (-(κ₂ ^ 2 * y r)) r := by
        have h1 := intervalIntegral.integral_hasDerivAt_right
          (hint.mono_set (uIcc_subset_uIcc left_mem_uIcc
            (Icc_subset_uIcc (Ioo_subset_Icc_self hr))))
          hmeas ((continuousOn_const.mul hyc).neg.continuousAt (Icc_mem_nhds hr.1 hr.2))
        simpa using h1.const_add (v 0)
      refine hprim.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
      have hsub := h.modeVelocity_sub_attached le_rfl
        (fun τ hτ x hx ↦ htStar_lt τ ⟨hτ.1.le, hτ.2⟩ x (Ioo_subset_Icc_self hx))
        0 le_rfl hs.1.le hs.2.le
      simp only [attachedFreq_zero, sq_abs] at hsub
      linarith
    have hEd : ∀ r ∈ Ioo (0 : ℝ) tStar, HasDerivAt E 0 r := fun r hr ↦ by
      have hd := ((hvd r hr).pow 2).add (((hyd r hr).pow 2).const_mul (κ₂ ^ 2))
      convert hd using 1
      norm_num
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htStar_pos.le hEc hEd
      intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at hftc
    have hy0 : y 0 = c₀ * Real.sqrt L := by
      change modeCoeff L u 0 0 = c₀ * Real.sqrt L
      rw [h.modeCoeff_zero_eq 0, Lp.ext (hv₀.trans (coeFn_constLp L c₀).symm),
        intervalCosineBasis_repr_constLp hL]
      simp
    have hv0 : v 0 = c₁ * Real.sqrt L := by
      change modeVelocity L κ₁ hL v₁ u h_u 0 0 = c₁ * Real.sqrt L
      rw [modeVelocity_zero, Lp.ext (hv₁.trans (coeFn_constLp L c₁).symm),
        intervalCosineBasis_repr_constLp hL]
      simp
    have hyS : y tStar ^ 2 = L := by
      change modeCoeff L u 0 tStar ^ 2 = L
      rw [← sq_abs, hα_abs, Real.sq_sqrt hL.le]
    have hE_eq : E tStar = E 0 := by linarith
    dsimp only [E] at hE_eq
    rw [hyS, hv0, hy0] at hE_eq
    have hv_sq : v 0 ^ 2 = c₁ ^ 2 * L := by
      rw [hv0, mul_pow, Real.sq_sqrt hL.le]
    have hy_sq : y 0 ^ 2 = c₀ ^ 2 * L := by
      rw [hy0, mul_pow, Real.sq_sqrt hL.le]
    nlinarith [Real.sq_sqrt hL.le]
  have hv_ne : modeVelocity L κ₁ hL v₁ u h_u 0 tStar ≠ 0 := by
    intro hzero
    rw [hzero, zero_pow two_ne_zero] at hE₀
    have hEinit : beamInitialEnergy L κ₁ κ₂ v₀ v₁ = L * κ₂ ^ 2 / 2 := by
      rw [beamInitialEnergy_const hL hv₀ hv₁, phiPotential_of_abs_le hc₀.le]
      nlinarith
    let U_det : Set ℝ := {t ∈ Icc 0 tbar | ∀ s ∈ Icc t tbar, ∀ x ∈ Icc (0 : ℝ) L, 1 < |u s x|}
    have htbar_U : tbar ∈ U_det := by
      refine ⟨⟨htbar.le, le_rfl⟩, fun s hs x hx ↦ ?_⟩
      rw [le_antisymm hs.2 hs.1]
      exact hdet x hx
    have hU_ne : U_det.Nonempty := ⟨tbar, htbar_U⟩
    have hU_bdd : BddBelow U_det := ⟨0, fun _ ht ↦ ht.1.1⟩
    let T_last : ℝ := sInf U_det
    have hT_nonneg : 0 ≤ T_last := le_csInf hU_ne fun _ ht ↦ ht.1.1
    have hT_le : T_last ≤ tbar := csInf_le hU_bdd htbar_U
    have hT_lt : T_last < tbar := by
      have hcont_tb : ContinuousOn (fun x ↦ |u tbar x|) (Icc 0 L) :=
        (h.continuousOn_space htbar.le).abs
      obtain ⟨xm, hxm, hxm_min⟩ :=
        isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.2 hL.le⟩ hcont_tb
      let ε : ℝ := (|u tbar xm| - 1) / 2
      have hε : 0 < ε := by
        have hm := hdet xm hxm
        dsimp only [ε]
        linarith
      obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
      let t₁ : ℝ := max (tbar / 2) (tbar - δ / 2)
      have ht₁_pos : 0 < t₁ := lt_max_of_lt_left (half_pos htbar)
      have ht₁_lt : t₁ < tbar := max_lt (half_lt_self htbar) (by linarith)
      have ht₁_U : t₁ ∈ U_det := by
        refine ⟨⟨ht₁_pos.le, ht₁_lt.le⟩, fun s hs x hx ↦ ?_⟩
        have hdist : dist (s, x) (tbar, x) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
            abs_of_nonpos (sub_nonpos.mpr hs.2)]
          have : tbar - δ / 2 ≤ t₁ := le_max_right _ _
          linarith [hs.1]
        have hdiff := hδ_uc (s, x) ⟨⟨ht₁_pos.le.trans hs.1, hs.2⟩, hx⟩
          (tbar, x) ⟨⟨htbar.le, le_rfl⟩, hx⟩ hdist
        rw [Real.dist_eq] at hdiff
        dsimp only [Function.uncurry] at hdiff
        have h1 : 1 + 2 * ε ≤ |u tbar x| := by
          have hmin : |u tbar xm| ≤ |u tbar x| := hxm_min hx
          dsimp only [ε]
          linarith
        have h2 := abs_sub_abs_le_abs_sub (u tbar x) (u s x)
        rw [abs_sub_comm] at h2
        linarith [(abs_lt.mp hdiff).2]
      exact lt_of_le_of_lt (csInf_le hU_bdd ht₁_U) ht₁_lt
    have hT_pos : 0 < T_last := by
      obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc ((1 - |c₀|) / 2) (by linarith)
      have hnot_U : ∀ t ∈ Ico 0 (min δ tbar), t ∉ U_det := by
        intro t ht hmem
        have h1 := hmem.2 t ⟨le_rfl, ht.2.le.trans (min_le_right _ _)⟩ 0 ⟨le_rfl, hL.le⟩
        have hdist : dist (t, (0 : ℝ)) ((0 : ℝ), (0 : ℝ)) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero,
            abs_of_nonneg ht.1]
          exact lt_of_lt_of_le ht.2 (min_le_left _ _)
        have hdiff := hδ_uc (t, (0 : ℝ)) ⟨⟨ht.1, ht.2.le.trans (min_le_right _ _)⟩, ⟨le_rfl, hL.le⟩⟩
          ((0 : ℝ), (0 : ℝ)) ⟨⟨le_rfl, htbar.le⟩, ⟨le_rfl, hL.le⟩⟩ hdist
        rw [Real.dist_eq] at hdiff
        dsimp only [Function.uncurry] at hdiff
        rw [hu0 0 ⟨le_rfl, hL.le⟩] at hdiff
        have h2 := abs_sub_abs_le_abs_sub (u t 0) c₀
        linarith [(abs_lt.mp hdiff).2]
      have hle_T : min δ tbar / 2 ≤ T_last := by
        refine le_csInf hU_ne fun t htU ↦ ?_
        by_contra hlt
        exact hnot_U t ⟨htU.1.1, by linarith [half_le_self (lt_min hδ htbar).le]⟩ htU
      linarith [half_pos (lt_min hδ htbar)]
    have hdet_open : ∀ t ∈ Ioo T_last tbar, ∀ x ∈ Icc (0 : ℝ) L, 1 < |u t x| := by
      intro t ht x hx
      obtain ⟨t', ht'U, ht'lt⟩ := exists_lt_of_csInf_lt hU_ne ht.1
      exact ht'U.2 t ⟨ht'lt.le, ht.2.le⟩ x hx
    have hvel_zero_ae : ∀ n : ℕ, ∀ᵐ t ∂(volume.restrict (Ioo T_last tbar)),
        modeVelocity L κ₁ hL v₁ u h_u n t = 0 := by
      intro n
      have hsubIoi : Ioo T_last tbar ⊆ Ioi (0 : ℝ) := fun _ ht ↦ lt_of_le_of_lt hT_nonneg ht.1
      have hdis := ae_restrict_of_ae_restrict_of_subset hsubIoi h.energy_dissip
      have hvel :=
        ae_restrict_of_ae_restrict_of_subset hsubIoi (h.modeVelCoeff_ae_eq_modeVelocity n)
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hdis, hvel] with t ht ht_ed ht_v
      have hphi_int : IntervalIntegrable (fun x ↦ phiPotential κ₂ (u t x)) volume 0 L :=
        ((continuous_phiPotential κ₂).comp_continuousOn
          (h.continuousOn_space (hT_nonneg.trans ht.1.le))).intervalIntegrable_of_Icc hL.le
      have hphi_eq : ∫ x in (0 : ℝ)..L, phiPotential κ₂ (u t x) = L * κ₂ ^ 2 / 2 := by
        have hae_phi : (fun x ↦ phiPotential κ₂ (u t x)) =ᵐ[volume.restrict (Ioo 0 L)]
            fun _ ↦ κ₂ ^ 2 / 2 := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          exact phiPotential_of_one_lt_abs (hdet_open t ht x (Ioo_subset_Icc_self hx))
        rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo,
          integral_congr_ae hae_phi, MeasureTheory.integral_const, measureReal_def,
          Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal hL.le, smul_eq_mul]
        ring
      have hsplit := beamEnergy_eq_split (κ₁ := κ₁) hL (u_t t)
        (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (uH2 t))) hphi_int
      rw [hsplit, hphi_eq, hEinit] at ht_ed
      have huxx_nn : 0 ≤ κ₁ ^ 2 * ∫ x in (0 : ℝ)..L,
          TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (uH2 t)) x ^ 2 :=
        mul_nonneg (sq_nonneg _) (intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _)
      have hut_le : ∫ x in (0 : ℝ)..L, (u_t t : ℝ → ℝ) x ^ 2 ≤ 0 := by linarith
      have hut_nn : 0 ≤ ∫ x in (0 : ℝ)..L, (u_t t : ℝ → ℝ) x ^ 2 :=
        intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _
      have hut_zero : ∫ x in (0 : ℝ)..L, (u_t t : ℝ → ℝ) x ^ 2 = 0 := le_antisymm hut_le hut_nn
      have hhs := FourierSeries.hasSum_intervalCosineBasis_repr_sq hL (u_t t)
      rw [hut_zero] at hhs
      have hterm0 := congrFun ((hasSum_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)).mp hhs) n
      simp only [Pi.zero_apply] at hterm0
      rw [← modeVelCoeff_def L hL u_t n t, ht_v] at hterm0
      exact sq_eq_zero_iff.mp hterm0
    have hcoeff_eq : ∀ n : ℕ, modeCoeff L u n T_last = modeCoeff L u n tbar := by
      intro n
      have hcont_v : ContinuousOn (modeVelocity L κ₁ hL v₁ u h_u n) (Icc T_last tbar) :=
        (h.continuousOn_modeVelocity n).mono fun _ hx ↦ hT_nonneg.trans hx.1
      have hzero_on : ∀ t ∈ Icc T_last tbar, modeVelocity L κ₁ hL v₁ u h_u n t = 0 := by
        have heq := Measure.eqOn_Icc_of_ae_eq volume hT_lt.ne
          (by rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]; exact hvel_zero_ae n)
          hcont_v continuousOn_const
        exact fun t ht ↦ heq ht
      have hsub := h.modeCoeff_sub_eq_integral n hT_nonneg hT_le
      have hint0 : ∫ r in T_last..tbar, modeVelocity L κ₁ hL v₁ u h_u n r = 0 := by
        rw [intervalIntegral.integral_congr fun r hr ↦ hzero_on r (uIcc_of_le hT_le ▸ hr),
          intervalIntegral.integral_zero]
      linarith
    have huT_eq : ∀ x ∈ Icc (0 : ℝ) L, u T_last x = u tbar x := by
      have hmem : MemLp (fun x ↦ u T_last x - u tbar x) 2 (volume.restrict (Ioc 0 L)) :=
        ContinuousOn.memLp_restrict_of_subset_isCompact
          ((h.continuousOn_space hT_nonneg).sub (h.continuousOn_space htbar.le))
          isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self 2
      have horth : ∀ k : ℕ,
          ∫ x in (0 : ℝ)..L,
            (u T_last x - u tbar x) * Real.cos ((k : ℝ) * π * (x - 0) / (L - 0)) = 0 := by
        intro k
        refine integral_mul_cos_eq_zero_of_mode hL ?_
        have hi1 : IntervalIntegrable (fun x ↦ u T_last x *
            FourierSeries.intervalCosineMode 0 L k x)
            volume 0 L :=
          ((h.continuousOn_space hT_nonneg).mul
            (FourierSeries.continuous_intervalCosineMode 0 L
                k).continuousOn).intervalIntegrable_of_Icc
            hL.le
        have hi2 : IntervalIntegrable (fun x ↦ u tbar x * FourierSeries.intervalCosineMode 0 L k x)
            volume 0 L :=
          ((h.continuousOn_space htbar.le).mul
            (FourierSeries.continuous_intervalCosineMode 0 L
                k).continuousOn).intervalIntegrable_of_Icc
            hL.le
        have hsub : (fun x ↦ (u T_last x - u tbar x) * FourierSeries.intervalCosineMode 0 L k x) =
            fun x ↦ u T_last x * FourierSeries.intervalCosineMode 0 L k x -
              u tbar x * FourierSeries.intervalCosineMode 0 L k x := by
          ext x; ring
        rw [hsub, intervalIntegral.integral_sub hi1 hi2, ← modeCoeff_def, ← modeCoeff_def,
          hcoeff_eq k, sub_self]
      have hae := TauCeti.ae_eq_zero_of_forall_integral_mul_cos_eq_zero hmem horth
      have hae_u : u T_last =ᵐ[volume.restrict (Icc 0 L)] u tbar := by
        rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
        filter_upwards [hae] with x hx
        exact sub_eq_zero.mp hx
      exact fun x hx ↦ Measure.eqOn_Icc_of_ae_eq volume hL.ne hae_u
        (h.continuousOn_space hT_nonneg) (h.continuousOn_space htbar.le) hx
    have hcont_T : ContinuousOn (fun x ↦ |u T_last x|) (Icc 0 L) :=
      (h.continuousOn_space hT_nonneg).abs
    obtain ⟨xm, hxm, hxm_min⟩ :=
      isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.2 hL.le⟩ hcont_T
    let ε : ℝ := (|u T_last xm| - 1) / 2
    have hε : 0 < ε := by
      have hm := hdet xm hxm
      rw [← huT_eq xm hxm] at hm
      dsimp only [ε]
      linarith
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
    let t₁ : ℝ := max (T_last / 2) (T_last - δ / 2)
    have ht₁_pos : 0 ≤ t₁ := (half_pos hT_pos).le.trans (le_max_left _ _)
    have ht₁_lt : t₁ < T_last := max_lt (half_lt_self hT_pos) (by linarith)
    have ht₁_U : t₁ ∈ U_det := by
      refine ⟨⟨ht₁_pos, ht₁_lt.le.trans hT_le⟩, fun s hs x hx ↦ ?_⟩
      by_cases hsT : s ≤ T_last
      · have hdist : dist (s, x) (T_last, x) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
            abs_of_nonpos (sub_nonpos.mpr hsT)]
          have : T_last - δ / 2 ≤ t₁ := le_max_right _ _
          linarith [hs.1]
        have hdiff := hδ_uc (s, x) ⟨⟨ht₁_pos.trans hs.1, hs.2⟩, hx⟩
          (T_last, x) ⟨⟨hT_nonneg, hT_le⟩, hx⟩ hdist
        rw [Real.dist_eq] at hdiff
        dsimp only [Function.uncurry] at hdiff
        have h1 : 1 + 2 * ε ≤ |u T_last x| := by
          have hmin : |u T_last xm| ≤ |u T_last x| := hxm_min hx
          dsimp only [ε]
          linarith
        have h2 := abs_sub_abs_le_abs_sub (u T_last x) (u s x)
        rw [abs_sub_comm] at h2
        linarith [(abs_lt.mp hdiff).2]
      · have hlt := not_le.mp hsT
        by_cases hstb : s = tbar
        · rw [hstb]; exact hdet x hx
        · exact hdet_open s ⟨hlt, lt_of_le_of_ne hs.2 hstb⟩ x hx
    exact absurd (csInf_le hU_bdd ht₁_U) (not_le.mpr ht₁_lt)
  have hv_sign : 0 < σ * modeVelocity L κ₁ hL v₁ u h_u 0 tStar := by
    have hd : HasDerivAt (fun t ↦ σ * modeCoeff L u 0 t)
        (σ * modeVelocity L κ₁ hL v₁ u h_u 0 tStar) tStar :=
      ((h.hasDerivWithinAt_modeCoeff 0 htStar_pos.le).hasDerivAt
        (Ici_mem_nhds htStar_pos)).const_mul σ
    have hge : 0 ≤ σ * modeVelocity L κ₁ hL v₁ u h_u 0 tStar := by
      have hlim := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
        (nhdsWithin_mono (0 : ℝ) (s := Iio (0 : ℝ)) fun _ (ht : _ < 0) ↦ ht.ne)
      have hneg_slope : ∀ᶠ t in 𝓝[<] (0 : ℝ),
          0 ≤ (t⁻¹ : ℝ) • (σ * modeCoeff L u 0 (tStar + t) - σ * modeCoeff L u 0 tStar) := by
        filter_upwards [Ioo_mem_nhdsLT (by linarith : (-tStar : ℝ) < 0)] with t ht
        have ht_in : tStar + t ∈ Ico (0 : ℝ) tStar := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hlt1 : |u (tStar + t) 0| < 1 := htStar_lt (tStar + t) ht_in 0 ⟨le_rfl, hL.le⟩
        have hlt_α : |modeCoeff L u 0 (tStar + t)| < Real.sqrt L := by
          have hposL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
          have hu_eq := hconst_le (tStar + t) ⟨ht_in.1, ht_in.2.le⟩ 0 ⟨le_rfl, hL.le⟩
          rw [hu_eq, abs_div, abs_of_pos hposL] at hlt1
          exact (div_lt_one hposL).mp hlt1
        have hσ_α : σ * modeCoeff L u 0 (tStar + t) < Real.sqrt L := by
          rcases hσ_eq with h1 | h1
          · rw [h1, one_mul]; exact (abs_lt.mp hlt_α).2
          · rw [h1]; linarith [(abs_lt.mp hlt_α).1]
        have hσ_S : σ * modeCoeff L u 0 tStar = Real.sqrt L := by
          rw [hα_σ, ← mul_assoc]
          rcases hσ_eq with h1 | h1 <;> simp [h1]
        rw [smul_eq_mul, hσ_S]
        exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr ht.2.le) (by linarith)
      exact ge_of_tendsto hlim hneg_slope
    have hne0 : σ * modeVelocity L κ₁ hL v₁ u h_u 0 tStar ≠ 0 := by
      rcases hσ_eq with h1 | h1 <;> simp [h1, hv_ne]
    exact lt_of_le_of_ne hge (Ne.symm hne0)
  refine ⟨tStar, ⟨htStar_pos, htStar_lt_tb⟩, σ, hσ_eq, htStar_lt, hconst_le, hα_σ,
    fun n hn ↦ hmodes_le n hn tStar ⟨htStar_pos.le, le_rfl⟩, hE₀, hv_sign⟩

end PreCrossingAnalysis

section MainTheorem

/-- **Main regularity-and-constancy theorem:**
Let `u` be a dissipative weak solution of the adhesive beam equation with `0 < κ₁` satisfying:
1. constant initial data `(v₀, v₁)` with `|v₀| < 1`;
2. detachment `|u(t̄, x)| > 1` for all `x ∈ [0, L]` at some `t̄ > 0`;
3. joint `C¹([0, ∞) × [0, L])` regularity (`IsC1BeamReg L u`);
4. energy preservation (`IsEnergyPreserving`).
Then `u(t, ·)` is spatially constant for every `t ≥ t̄`. -/
theorem IsDissipativeSolution.spatially_const_after_detachment
    {L κ₁ κ₂ : ℝ} {hL : 0 < L} (hκ₁ : 0 < κ₁)
    {v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {u : ℝ → ℝ → ℝ}
    {uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {h_u : ℝ → ℝ → ℝ}
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u)
    {c₀ c₁ : ℝ} (hc₀ : |c₀| < 1)
    (hv₀ : (TauCeti.Wkp.value 2 v₀ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)] fun _ ↦ c₀)
    (hv₁ : (v₁ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)] fun _ ↦ c₁)
    {tbar : ℝ} (htbar : 0 < tbar)
    (hdet : ∀ x ∈ Icc (0 : ℝ) L, 1 < |u tbar x|)
    (hc1 : IsC1BeamReg L u)
    (hcons : IsEnergyPreserving L κ₁ κ₂ v₀ v₁ u uH2 u_t) :
    ∀ t ≥ tbar, ∃ c : ℝ, ∀ x ∈ Icc (0 : ℝ) L, u t x = c := by
  obtain ⟨tStar, htStar, σ, hσ, htStar_lt, hconst_le, hα_σ, hmodes_star, hE₀, hv_sign⟩ :=
    h.preCrossing_of_const_init_of_detached hκ₁ hc₀ hv₀ hv₁ htbar hdet
  obtain ⟨ut, hut_cont, hut_deriv⟩ := hc1.exists_continuousOn_timeDeriv hL
  have hposL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hut_pre : ∀ t ∈ Ioo (0 : ℝ) tStar, ∀ x ∈ Icc (0 : ℝ) L,
      ut t x = modeVelocity L κ₁ hL v₁ u h_u 0 t / Real.sqrt L := by
    intro t ht x hx
    have hd_u : HasDerivAt (fun s ↦ u s x) (ut t x) t :=
      (hut_deriv t ht.1.le x hx).hasDerivAt (Ici_mem_nhds ht.1)
    have hd_m : HasDerivAt (fun s ↦ modeCoeff L u 0 s / Real.sqrt L)
        (modeVelocity L κ₁ hL v₁ u h_u 0 t / Real.sqrt L) t :=
      ((h.hasDerivWithinAt_modeCoeff 0 ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)).div_const _
    have hu_nhds : (fun s ↦ u s x) =ᶠ[𝓝 t] fun s ↦ modeCoeff L u 0 s / Real.sqrt L := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact hconst_le s ⟨hs.1.le, hs.2.le⟩ x hx
    exact (hd_u.congr_of_eventuallyEq hu_nhds.symm).unique hd_m
  have hut_star : ∀ x ∈ Icc (0 : ℝ) L,
      ut tStar x = modeVelocity L κ₁ hL v₁ u h_u 0 tStar / Real.sqrt L := by
    intro x hx
    have hlim_u : Tendsto (fun t ↦ ut t x) (𝓝[<] tStar) (𝓝 (ut tStar x)) := by
      have hc : ContinuousWithinAt (fun t ↦ ut t x) (Iio tStar) tStar := by
        have hcomp : ContinuousOn (fun t ↦ ut t x) (Icc 0 tStar) :=
          hut_cont.comp (continuousOn_id.prodMk continuousOn_const :
            ContinuousOn (fun t : ℝ ↦ (t, x)) (Icc 0 tStar)) fun t ht ↦ ⟨ht.1, hx⟩
        exact (hcomp.continuousWithinAt ⟨htStar.1.le, le_rfl⟩).mono_of_mem_nhdsWithin
          (by
            rw [mem_nhdsWithin]
            exact ⟨Ioi 0, isOpen_Ioi, htStar.1, fun t ⟨ht0, hlt⟩ ↦ ⟨ht0.le, hlt.le⟩⟩)
      exact hc
    have hlim_v : Tendsto (fun t ↦ modeVelocity L κ₁ hL v₁ u h_u 0 t / Real.sqrt L)
        (𝓝[<] tStar) (𝓝 (modeVelocity L κ₁ hL v₁ u h_u 0 tStar / Real.sqrt L)) := by
      have hc : ContinuousWithinAt (fun t ↦ modeVelocity L κ₁ hL v₁ u h_u 0 t / Real.sqrt L)
          (Iio tStar) tStar := by
        have hcomp : ContinuousOn (fun t ↦ modeVelocity L κ₁ hL v₁ u h_u 0 t / Real.sqrt L)
            (Icc 0 tStar) :=
          ((h.continuousOn_modeVelocity 0).mono Icc_subset_Ici_self).div_const _
        exact (hcomp.continuousWithinAt ⟨htStar.1.le, le_rfl⟩).mono_of_mem_nhdsWithin
          (by
            rw [mem_nhdsWithin]
            exact ⟨Ioi 0, isOpen_Ioi, htStar.1, fun t ⟨ht0, hlt⟩ ↦ ⟨ht0.le, hlt.le⟩⟩)
      exact hc
    refine tendsto_nhds_unique_of_eventuallyEq hlim_u hlim_v ?_
    filter_upwards [Ioo_mem_nhdsLT htStar.1] with t ht
    exact hut_pre t ht x hx
  let m : ℝ := σ * modeVelocity L κ₁ hL v₁ u h_u 0 tStar / Real.sqrt L
  have hm : 0 < m := div_pos hv_sign hposL
  have huc_ut : UniformContinuousOn (Function.uncurry ut) (Icc tStar (tStar + 1) ×ˢ Icc 0 L) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (hut_cont.mono (Set.prod_mono (fun _ ht ↦ htStar.1.le.trans ht.1) Subset.rfl))
  obtain ⟨δ', hδ', hδ'_uc⟩ := Metric.uniformContinuousOn_iff.mp huc_ut (m / 2) (half_pos hm)
  let δ : ℝ := min (δ' / 2) 1
  have hδ : 0 < δ := lt_min (half_pos hδ') zero_lt_one
  have hδ_le1 : δ ≤ 1 := min_le_right _ _
  have hut_lb : ∀ t ∈ Icc tStar (tStar + δ), ∀ x ∈ Icc (0 : ℝ) L, m / 2 ≤ σ * ut t x := by
    intro t ht x hx
    have hdist : dist (t, x) (tStar, x) < δ' := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr ht.1)]
      exact lt_of_le_of_lt (by linarith [ht.2])
        (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ'))
    have hdiff := hδ'_uc (t, x) ⟨⟨ht.1, ht.2.trans (by linarith)⟩, hx⟩
      (tStar, x) ⟨⟨le_rfl, by linarith⟩, hx⟩ hdist
    rw [Real.dist_eq] at hdiff
    dsimp only [Function.uncurry] at hdiff
    have hutx : σ * ut tStar x = m := by rw [hut_star x hx, mul_div_assoc']
    have hσ_diff : |σ * ut t x - σ * ut tStar x| < m / 2 := by
      rw [← mul_sub, abs_mul]
      rcases hσ with h1 | h1 <;> simpa [h1] using hdiff
    linarith [(abs_lt.mp hσ_diff).1]
  have hdet_loc : ∀ t ∈ Ioc tStar (tStar + δ), ∀ x ∈ Icc (0 : ℝ) L, 1 < |u t x| := by
    intro t ht x hx
    have hcont : ContinuousOn (fun s ↦ σ * u s x) (Icc tStar t) :=
      continuousOn_const.mul ((h.continuousOn.comp (continuousOn_id.prodMk continuousOn_const :
        ContinuousOn (fun s : ℝ ↦ (s, x)) (Icc tStar t))
        fun s hs ↦ ⟨htStar.1.le.trans hs.1, hx⟩))
    have hder : ∀ s ∈ Ioo tStar t, HasDerivAt (fun r ↦ σ * u r x) (σ * ut s x) s := by
      intro s hs
      exact ((hut_deriv s (htStar.1.le.trans hs.1.le) x hx).hasDerivAt
        (Ici_mem_nhds (htStar.1.trans hs.1))).const_mul σ
    have hut_int : IntervalIntegrable (fun s ↦ σ * ut s x) volume tStar t :=
      (continuousOn_const.mul
        ((hut_cont.comp (continuousOn_id.prodMk continuousOn_const :
          ContinuousOn (fun s : ℝ ↦ (s, x)) (Icc tStar t))
          fun s hs ↦ ⟨htStar.1.le.trans hs.1, hx⟩))).intervalIntegrable_of_Icc ht.1.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le hcont hder hut_int
    have hlow : (m / 2) * (t - tStar) ≤ ∫ s in tStar..t, σ * ut s x := by
      have hconst_eq : (m / 2) * (t - tStar) = ∫ _ in tStar..t, (m / 2 : ℝ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rw [hconst_eq]
      refine intervalIntegral.integral_mono_on ht.1.le intervalIntegrable_const hut_int
        fun s hs ↦ hut_lb s ⟨hs.1, hs.2.trans ht.2⟩ x hx
    have hσ_star : σ * u tStar x = 1 := by
      rw [hconst_le tStar ⟨htStar.1.le, le_rfl⟩ x hx, hα_σ, mul_div_assoc', ← mul_assoc,
        (by rcases hσ with h1 | h1 <;> simp [h1] : σ * σ = 1), one_mul,
        div_self hposL.ne']
    have hgt1 : 1 < σ * u t x := by
      have : 0 < (m / 2) * (t - tStar) := mul_pos (half_pos hm) (sub_pos.mpr ht.1)
      linarith
    rcases hσ with h1 | h1
    · rw [h1, one_mul] at hgt1; exact lt_of_lt_of_le hgt1 (le_abs_self _)
    · rw [h1] at hgt1; linarith [neg_le_abs (u t x)]
  have hdet_all : ∀ t ∈ Ioi tStar, ∀ x ∈ Icc (0 : ℝ) L, 1 < |u t x| := by
    by_contra hnot
    push Not at hnot
    obtain ⟨t_fail, ht_fail, x_fail, hx_fail, hfail⟩ := hnot
    have hfail_ge : tStar + δ < t_fail := by
      by_contra hle
      have h1 := hdet_loc t_fail ⟨ht_fail, not_lt.mp hle⟩ x_fail hx_fail
      linarith
    let F_set : Set ℝ := {t ∈ Icc (tStar + δ) t_fail | ∃ x ∈ Icc (0 : ℝ) L, |u t x| ≤ 1}
    let KF : Set (ℝ × ℝ) := {p ∈ Icc (tStar + δ) t_fail ×ˢ Icc 0 L | |u p.1 p.2| ≤ 1}
    have hKF_comp : IsCompact KF := by
      have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ |Function.uncurry u p|)
          (Icc (tStar + δ) t_fail ×ˢ Icc 0 L) :=
        (h.continuousOn.mono (Set.prod_mono
          (fun _ hx ↦ htStar.1.le.trans (by linarith [hx.1])) Subset.rfl)).abs
      have hclosed : IsClosed KF :=
        hcont.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) isClosed_Iic
      exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed fun _ hx ↦ hx.1
    have hF_comp : IsCompact F_set := by
      have hF_eq : F_set = Prod.fst '' KF := by
        ext t
        constructor
        · rintro ⟨ht, x, hx, hle⟩
          exact ⟨(t, x), ⟨⟨ht, hx⟩, hle⟩, rfl⟩
        · rintro ⟨⟨s, x⟩, ⟨⟨ht, hx⟩, hle⟩, hst⟩
          dsimp only at hst
          subst hst
          exact ⟨ht, x, hx, hle⟩
      rw [hF_eq]
      exact hKF_comp.image continuous_fst
    have hF_ne : F_set.Nonempty := ⟨t_fail, ⟨hfail_ge.le, le_rfl⟩, x_fail, hx_fail, hfail⟩
    have hF_bdd : BddBelow F_set := ⟨tStar + δ, fun _ ht ↦ ht.1.1⟩
    let T₁ : ℝ := sInf F_set
    have hT₁_F : T₁ ∈ F_set := hF_comp.isClosed.csInf_mem hF_ne hF_bdd
    have hT₁_gt : tStar + δ < T₁ := by
      have hge : tStar + δ ≤ T₁ := hT₁_F.1.1
      refine lt_of_le_of_ne hge fun heq ↦ ?_
      obtain ⟨_, x, hx, hle⟩ := hT₁_F
      rw [← heq] at hle
      exact absurd (hdet_loc (tStar + δ) ⟨by linarith, le_rfl⟩ x hx) (not_lt.mpr hle)
    have hdet_open : ∀ t ∈ Ioo tStar T₁, ∀ x ∈ Ioo (0 : ℝ) L, 1 < |u t x| := by
      intro t ht x hx
      by_cases htd : t ≤ tStar + δ
      · exact hdet_loc t ⟨ht.1, htd⟩ x (Ioo_subset_Icc_self hx)
      · by_contra hle
        have ht_F : t ∈ F_set :=
          ⟨⟨(not_le.mp htd).le, ht.2.le.trans hT₁_F.1.2⟩, x, Ioo_subset_Icc_self hx, not_lt.mp hle⟩
        exact absurd (csInf_le hF_bdd ht_F) (not_le.mpr ht.2)
    have hmodes_T₁ : ∀ n : ℕ, 0 < n → modeCoeff L u n T₁ = 0 := by
      intro n hn
      have hsubIcc : Icc tStar T₁ ⊆ Ici 0 := fun _ ht ↦ htStar.1.le.trans ht.1
      have hres := ode_harmonic_zero_eq_of_integral (by linarith : tStar ≤ T₁)
        (w := detachedFreq L κ₁ n)
        ((continuousOn_modeCoeff hL h.continuousOn n).mono hsubIcc)
        ((h.continuousOn_modeVelocity n).mono hsubIcc)
        (fun s r hs hr _ ↦ h.modeCoeff_sub_eq_integral n (htStar.1.le.trans hs) hr)
        (fun s r hs hr hrT₁ ↦ h.modeVelocity_sub_detached htStar.1.le hdet_open n hs hr hrT₁)
        (hmodes_star n hn).1 (hmodes_star n hn).2 T₁ ⟨by linarith, le_rfl⟩
      exact hres.1
    have h0_T₁ : modeCoeff L u 0 T₁ =
        modeCoeff L u 0 tStar + modeVelocity L κ₁ hL v₁ u h_u 0 tStar * (T₁ - tStar) := by
      have hres := ode_linear_eq_of_integral (t₁ := tStar) (t₂ := T₁)
        (fun s r hs hr _ ↦ h.modeCoeff_sub_eq_integral 0 (htStar.1.le.trans hs) hr)
        (fun s r hs hr hrT₁ ↦ by
          have hsub := h.modeVelocity_sub_detached htStar.1.le hdet_open 0 hs hr hrT₁
          simpa [detachedFreq_zero] using hsub)
        T₁ ⟨by linarith, le_rfl⟩
      exact hres.1
    have huT₁_const : ∀ x ∈ Icc (0 : ℝ) L, u T₁ x = modeCoeff L u 0 T₁ / Real.sqrt L :=
      h.eq_const_of_pos_modeCoeff_eq_zero (by linarith [htStar.1]) hmodes_T₁
    have hgt1_T₁ : ∀ x ∈ Icc (0 : ℝ) L, 1 < |u T₁ x| := by
      intro x hx
      have hσ_prod : σ * modeCoeff L u 0 T₁ > Real.sqrt L := by
        rw [h0_T₁, mul_add, hα_σ, ← mul_assoc]
        have hσ2 : σ * σ = 1 := by rcases hσ with h1 | h1 <;> simp [h1]
        rw [hσ2, one_mul, ← mul_assoc]
        have : 0 < (σ * modeVelocity L κ₁ hL v₁ u h_u 0 tStar) * (T₁ - tStar) :=
          mul_pos hv_sign (by linarith)
        linarith
      have h1 : 1 < σ * u T₁ x := by
        rw [huT₁_const x hx, mul_div_assoc']
        exact (one_lt_div hposL).mpr hσ_prod
      rcases hσ with h1' | h1'
      · rw [h1', one_mul] at h1; exact lt_of_lt_of_le h1 (le_abs_self _)
      · rw [h1'] at h1; linarith [neg_le_abs (u T₁ x)]
    obtain ⟨_, x, hx, hle⟩ := hT₁_F
    exact absurd (hgt1_T₁ x hx) (not_lt.mpr hle)
  obtain ⟨B, ψ, C₀, C₁, hB, _, _, _, htraj, hE_det⟩ :=
    h.detached_spectral_decomposition_from hκ₁ htStar.1.le
      (fun t ht x _ ↦ hdet_all t ht x (Ioo_subset_Icc_self ‹_›))
  have hB_zero : ∀ n : ℕ, B (n + 1) = 0 := by
    have hsubIoi : Ioi tStar ⊆ Ioi (0 : ℝ) := fun _ ht ↦ htStar.1.trans ht
    rw [isEnergyPreserving_iff] at hcons
    have hcons' := ae_restrict_of_ae_restrict_of_subset hsubIoi hcons
    have hne : (ae (volume.restrict (Ioi tStar))).NeBot :=
      ae_restrict_neBot.2 (by simp)
    obtain ⟨t, ht_det, ht_cons⟩ := (hE_det.and hcons').exists
    have hEinit : beamInitialEnergy L κ₁ κ₂ v₀ v₁ =
        L * κ₂ ^ 2 / 2 + modeVelocity L κ₁ hL v₁ u h_u 0 tStar ^ 2 / 2 := by
      rw [beamInitialEnergy_const hL hv₀ hv₁, phiPotential_of_abs_le hc₀.le, hE₀]
      ring
    have hC₁ : C₁ = modeVelocity L κ₁ hL v₁ u h_u 0 tStar := (htraj tStar le_rfl).2.1.symm
    rw [ht_cons, hEinit, ← hC₁, sub_self] at ht_det
    have hzero_term := (hasSum_zero_iff_of_nonneg fun n ↦ by positivity).mp ht_det
    intro n
    have hn := congrFun hzero_term n
    simp only [Pi.zero_apply] at hn
    have hν : detachedFreq L κ₁ (n + 1) ≠ 0 :=
      (detachedFreq_pos hL hκ₁.ne' (Nat.succ_pos n)).ne'
    have hsq : B (n + 1) ^ 2 = 0 := by
      by_contra hnz
      have hpos : 0 < (1 / 2 : ℝ) * B (n + 1) ^ 2 * detachedFreq L κ₁ (n + 1) ^ 2 := by
        have hBpos : 0 < B (n + 1) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hnz)
        have hνpos : 0 < detachedFreq L κ₁ (n + 1) ^ 2 := sq_pos_of_ne_zero hν
        positivity
      linarith
    exact sq_eq_zero_iff.mp hsq
  intro t ht
  have ht_star : tStar ≤ t := htStar.2.le.trans ht
  refine ⟨modeCoeff L u 0 t / Real.sqrt L,
    h.eq_const_of_pos_modeCoeff_eq_zero (htStar.1.le.trans ht_star) fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [((htraj t ht_star).2.2 (m + 1) hn).1, hB_zero m, zero_mul]

end MainTheorem

section RepairedModeDecay

/-- **Repaired energy-dissipation mode-decay theorem in the detached regime:**
For any dissipative weak solution with `0 < κ₁` that is detached (`|u| > 1`) on `(t₀, ∞) × (0, L)`:
1. The detached mode decomposition holds from `t₀` onward with `C₁² ≤ 2 E[u](0) - L κ₂²`.
2. `∑_{n=1}^∞ Bₙ² n⁴ ≤ ((2 E[u](0) - L κ₂²) L⁴) / (π⁴ κ₁²) < ∞`.
3. `Bₙ` satisfies `o(n⁻²)` (`n² |Bₙ| → 0`) and `|Bₙ| ≤ √M · n⁻²` for all `n ≥ 1`.
4. If additionally `n ↦ Bₙ² n⁴` is antitone on `Ici 1`, then `|Bₙ| ≤ √M · n^{-5/2}` for all
   `n ≥ 1`. -/
theorem IsDissipativeSolution.mode_decay_of_detached_from
    {L κ₁ κ₂ : ℝ} {hL : 0 < L} (hκ₁ : 0 < κ₁)
    {v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {u : ℝ → ℝ → ℝ}
    {uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {h_u : ℝ → ℝ → ℝ}
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hdet : ∀ t ∈ Ioi t₀, ∀ x ∈ Ioo (0 : ℝ) L, 1 < |u t x|) :
    ∃ B ψ : ℕ → ℝ, ∃ C₀ C₁ : ℝ,
      (∀ n, 0 ≤ B n) ∧
      (∀ t ∈ Ici t₀,
        modeCoeff L u 0 t = C₀ + C₁ * (t - t₀) ∧
        ∀ n : ℕ, 0 < n →
          modeCoeff L u n t = B n * Real.cos (detachedFreq L κ₁ n * (t - t₀) + ψ n)) ∧
      C₁ ^ 2 ≤ 2 * beamInitialEnergy L κ₁ κ₂ v₀ v₁ - L * κ₂ ^ 2 ∧
      Summable (fun n : ℕ ↦ B (n + 1) ^ 2 * ((n + 1 : ℝ) ^ 4)) ∧
      (∑' n : ℕ, B (n + 1) ^ 2 * ((n + 1 : ℝ) ^ 4)) ≤
        (2 * beamInitialEnergy L κ₁ κ₂ v₀ v₁ - L * κ₂ ^ 2) * L ^ 4 / (π ^ 4 * κ₁ ^ 2) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * |B n|) atTop (𝓝 0) ∧
      (∃ C ≥ 0, ∀ n : ℕ, 0 < n → |B n| ≤ C * (n : ℝ)⁻¹ ^ 2) ∧
      (AntitoneOn (fun n : ℕ ↦ B n ^ 2 * (n : ℝ) ^ 4) (Ici 1) →
        ∃ C ≥ 0, ∀ n : ℕ, 0 < n → |B n| ≤ C * (n : ℝ) ^ (-(5 / 2 : ℝ))) := by
  obtain ⟨B, ψ, C₀, C₁, hB, _, _, _, htraj, hE⟩ :=
    h.detached_spectral_decomposition_from hκ₁ ht₀ hdet
  have hsubIoi : Ioi t₀ ⊆ Ioi (0 : ℝ) := fun _ ht ↦ lt_of_le_of_lt ht₀ ht
  have hdis := ae_restrict_of_ae_restrict_of_subset hsubIoi h.energy_dissip
  have hne : (ae (volume.restrict (Ioi t₀))).NeBot := ae_restrict_neBot.2 (by simp)
  obtain ⟨t, ht_E, ht_dis⟩ := (hE.and hdis).exists
  let E₀ : ℝ := beamInitialEnergy L κ₁ κ₂ v₀ v₁
  have hsum_le : (∑' n : ℕ, (1 / 2 : ℝ) * B (n + 1) ^ 2 * detachedFreq L κ₁ (n + 1) ^ 2) ≤
      E₀ - (L * κ₂ ^ 2 / 2 + C₁ ^ 2 / 2) := by
    rw [ht_E.tsum_eq]
    exact sub_le_sub_right ht_dis _
  have hsum_nn : 0 ≤ ∑' n : ℕ, (1 / 2 : ℝ) * B (n + 1) ^ 2 * detachedFreq L κ₁ (n + 1) ^ 2 :=
    tsum_nonneg fun _ ↦ by positivity
  have hC₁_bd : C₁ ^ 2 ≤ 2 * E₀ - L * κ₂ ^ 2 := by linarith
  have hscale : ∀ n : ℕ,
      B (n + 1) ^ 2 * ((n + 1 : ℝ) ^ 4) =
        (2 * L ^ 4 / (π ^ 4 * κ₁ ^ 2)) *
          ((1 / 2 : ℝ) * B (n + 1) ^ 2 * detachedFreq L κ₁ (n + 1) ^ 2) := by
    intro n
    rw [detachedFreq_sq, FourierSeries.intervalCosineWaveNumber_def, sub_zero]
    field_simp [hL.ne', Real.pi_ne_zero, hκ₁.ne']
    push_cast
    ring
  have hsum_scaled :
      HasSum (fun n : ℕ ↦ B (n + 1) ^ 2 * ((n + 1 : ℝ) ^ 4))
        ((2 * L ^ 4 / (π ^ 4 * κ₁ ^ 2)) *
          (beamEnergy L κ₁ κ₂ (u_t t)
              (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (uH2 t))) (u t) -
            (L * κ₂ ^ 2 / 2 + C₁ ^ 2 / 2))) := by
    have hm := ht_E.mul_left (2 * L ^ 4 / (π ^ 4 * κ₁ ^ 2))
    refine hm.congr_fun fun n ↦ ?_
    exact hscale n
  have hsumm : Summable (fun n : ℕ ↦ B (n + 1) ^ 2 * ((n + 1 : ℝ) ^ 4)) :=
    hsum_scaled.summable
  let M : ℝ := (2 * E₀ - L * κ₂ ^ 2) * L ^ 4 / (π ^ 4 * κ₁ ^ 2)
  have hM_nn : 0 ≤ M := by
    have : 0 ≤ 2 * E₀ - L * κ₂ ^ 2 := by linarith [sq_nonneg C₁]
    positivity
  have htsum_bd : (∑' n : ℕ, B (n + 1) ^ 2 * ((n + 1 : ℝ) ^ 4)) ≤ M := by
    rw [hsum_scaled.tsum_eq]
    have hdiff : beamEnergy L κ₁ κ₂ (u_t t)
        (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (uH2 t))) (u t) -
        (L * κ₂ ^ 2 / 2 + C₁ ^ 2 / 2) ≤ (2 * E₀ - L * κ₂ ^ 2) / 2 := by
      linarith [sq_nonneg C₁]
    calc
      (2 * L ^ 4 / (π ^ 4 * κ₁ ^ 2)) *
          (beamEnergy L κ₁ κ₂ (u_t t)
              (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (uH2 t))) (u t) -
            (L * κ₂ ^ 2 / 2 + C₁ ^ 2 / 2))
          ≤ (2 * L ^ 4 / (π ^ 4 * κ₁ ^ 2)) * ((2 * E₀ - L * κ₂ ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = M := by simp only [M]; ring
  have hlim0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * |B n|) atTop (𝓝 0) := by
    have hlim_sq : Tendsto (fun n : ℕ ↦ B (n + 1) ^ 2 * ((n + 1 : ℝ) ^ 4)) atTop (𝓝 0) :=
      hsumm.tendsto_atTop_zero
    have hlim_shift : Tendsto (fun n : ℕ ↦ B n ^ 2 * (n : ℝ) ^ 4) atTop (𝓝 0) :=
      (Filter.tendsto_add_atTop_iff_nat 1).mp
        (by simpa only [Nat.cast_add, Nat.cast_one] using hlim_sq)
    have hlim_sqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (B n ^ 2 * (n : ℝ) ^ 4)) atTop (𝓝 0) := by
      have hc := (Real.continuous_sqrt.tendsto 0).comp hlim_shift
      rwa [Real.sqrt_zero] at hc
    refine hlim_sqrt.congr fun n ↦ ?_
    have hsq : B n ^ 2 * (n : ℝ) ^ 4 = ((n : ℝ) ^ 2 * |B n|) ^ 2 := by
      rw [mul_pow, ← pow_mul, sq_abs]; ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hbd2 : ∃ C ≥ 0, ∀ n : ℕ, 0 < n → |B n| ≤ C * (n : ℝ)⁻¹ ^ 2 := by
    refine ⟨Real.sqrt M, Real.sqrt_nonneg M, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hterm_le : B (m + 1) ^ 2 * ((m + 1 : ℝ) ^ 4) ≤ M :=
      (hsumm.le_tsum m fun _ _ ↦ by positivity).trans htsum_bd
    have hsq : ((m + 1 : ℝ) ^ 2 * |B (m + 1)|) ^ 2 ≤ Real.sqrt M ^ 2 := by
      rw [Real.sq_sqrt hM_nn]
      simpa only [mul_pow, ← pow_mul, sq_abs, mul_comm, Nat.cast_add, Nat.cast_one] using hterm_le
    have hprod_le : (m + 1 : ℝ) ^ 2 * |B (m + 1)| ≤ Real.sqrt M :=
      le_of_sq_le_sq hsq (Real.sqrt_nonneg M)
    have hpos_m : (0 : ℝ) < (m + 1 : ℝ) ^ 2 := by positivity
    calc
      |B (m + 1)| = ((m + 1 : ℝ) ^ 2 * |B (m + 1)|) * ((m + 1 : ℝ)⁻¹ ^ 2) := by
        rw [inv_pow]; field_simp [hpos_m.ne']
      _ ≤ Real.sqrt M * ((m + 1 : ℝ)⁻¹ ^ 2) :=
        mul_le_mul_of_nonneg_right hprod_le (by positivity)
      _ = Real.sqrt M * (((m + 1 : ℕ) : ℝ)⁻¹ ^ 2) := by push_cast; rfl
  have hanti : AntitoneOn (fun n : ℕ ↦ B n ^ 2 * (n : ℝ) ^ 4) (Ici 1) →
      ∃ C ≥ 0, ∀ n : ℕ, 0 < n → |B n| ≤ C * (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
    intro h_ant
    refine ⟨Real.sqrt M, Real.sqrt_nonneg M, fun n hn ↦ ?_⟩
    have hsum_n : ∑ i ∈ Finset.range n, (B n ^ 2 * (n : ℝ) ^ 4) ≤
        ∑ i ∈ Finset.range n, (B (i + 1) ^ 2 * ((i + 1 : ℝ) ^ 4)) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have h1 : (i + 1 : ℕ) ∈ Ici (1 : ℕ) := Nat.succ_le_succ (Nat.zero_le i)
      have h2 : (i + 1 : ℕ) ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
      simpa only [Nat.cast_add, Nat.cast_one] using h_ant h1 hn h2
    have htsum_n := (hsumm.sum_le_tsum (Finset.range n) fun _ _ ↦ by positivity).trans htsum_bd
    have hmul_le : (n : ℝ) * (B n ^ 2 * (n : ℝ) ^ 4) ≤ M := by
      have := hsum_n.trans htsum_n
      simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using this
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hpow5 : (|B n| * (n : ℝ) ^ (5 / 2 : ℝ)) ^ 2 = (n : ℝ) * (B n ^ 2 * (n : ℝ) ^ 4) := by
      rw [mul_pow, sq_abs, ← Real.rpow_natCast ((n : ℝ) ^ (5 / 2 : ℝ)) 2,
        ← Real.rpow_mul hn_pos.le,
        show (5 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    have hsq : (|B n| * (n : ℝ) ^ (5 / 2 : ℝ)) ^ 2 ≤ Real.sqrt M ^ 2 := by
      rw [hpow5, Real.sq_sqrt hM_nn]
      exact hmul_le
    have hprod_le : |B n| * (n : ℝ) ^ (5 / 2 : ℝ) ≤ Real.sqrt M :=
      le_of_sq_le_sq hsq (Real.sqrt_nonneg M)
    calc
      |B n| = (|B n| * (n : ℝ) ^ (5 / 2 : ℝ)) * (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
        rw [mul_assoc, ← Real.rpow_add hn_pos]; simp
      _ ≤ Real.sqrt M * (n : ℝ) ^ (-(5 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hprod_le (Real.rpow_nonneg hn_pos.le _)
  refine ⟨B, ψ, C₀, C₁, hB, fun t ht ↦ ⟨(htraj t ht).1, fun n hn ↦ ((htraj t ht).2.2 n hn).1⟩,
    hC₁_bd, hsumm, htsum_bd, hlim0, hbd2, hanti⟩

/-- Specialization of the repaired energy-dissipation estimates to spatially constant initial data
`(c₀, c₁)` with `|c₀| < 1` (linking `(B, ψ, C₀, C₁)` to `modeCoeff L u` on `Ici t₀` and
recovering `|C₁| ≤ |κ₂| √(A₀² - L)` when `A₀² = L(c₀² + (c₁/κ₂)²)`). -/
theorem IsDissipativeSolution.detached_const_init_bounds
    {L κ₁ κ₂ : ℝ} {hL : 0 < L} (hκ₁ : 0 < κ₁) (hκ₂ : κ₂ ≠ 0)
    {v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {u : ℝ → ℝ → ℝ}
    {uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {h_u : ℝ → ℝ → ℝ}
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u)
    {c₀ c₁ : ℝ} (hc₀ : |c₀| < 1)
    (hv₀ : (TauCeti.Wkp.value 2 v₀ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)] fun _ ↦ c₀)
    (hv₁ : (v₁ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)] fun _ ↦ c₁)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hdet : ∀ t ∈ Ioi t₀, ∀ x ∈ Ioo (0 : ℝ) L, 1 < |u t x|)
    {A₀ : ℝ} (hA₀_def : A₀ = Real.sqrt (L * (c₀ ^ 2 + (c₁ / κ₂) ^ 2))) :
    ∃ B ψ : ℕ → ℝ, ∃ C₀ C₁ : ℝ,
      (∀ n, 0 ≤ B n) ∧
      (∀ t ∈ Ici t₀,
        modeCoeff L u 0 t = C₀ + C₁ * (t - t₀) ∧
        ∀ n : ℕ, 0 < n →
          modeCoeff L u n t = B n * Real.cos (detachedFreq L κ₁ n * (t - t₀) + ψ n)) ∧
      |C₁| ≤ |κ₂| * Real.sqrt (A₀ ^ 2 - L) ∧
      Summable (fun n : ℕ ↦ B (n + 1) ^ 2 * ((n + 1 : ℝ) ^ 4)) ∧
      (∑' n : ℕ, B (n + 1) ^ 2 * ((n + 1 : ℝ) ^ 4)) ≤
        κ₂ ^ 2 * (A₀ ^ 2 - L) * L ^ 4 / (π ^ 4 * κ₁ ^ 2) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * |B n|) atTop (𝓝 0) ∧
      (∃ C ≥ 0, ∀ n : ℕ, 0 < n → |B n| ≤ C * (n : ℝ)⁻¹ ^ 2) ∧
      (AntitoneOn (fun n : ℕ ↦ B n ^ 2 * (n : ℝ) ^ 4) (Ici 1) →
        ∃ C ≥ 0, ∀ n : ℕ, 0 < n → |B n| ≤ C * (n : ℝ) ^ (-(5 / 2 : ℝ))) := by
  obtain ⟨B, ψ, C₀, C₁, hB, htraj, hC₁, hsumm, _, hlim0, hbd2, hanti⟩ :=
    h.mode_decay_of_detached_from hκ₁ ht₀ hdet
  have hEinit : beamInitialEnergy L κ₁ κ₂ v₀ v₁ = L * (c₁ ^ 2 / 2 + κ₂ ^ 2 * c₀ ^ 2 / 2) := by
    rw [beamInitialEnergy_const hL hv₀ hv₁, phiPotential_of_abs_le hc₀.le]
  have hA₀_sq : κ₂ ^ 2 * (A₀ ^ 2 - L) = 2 * beamInitialEnergy L κ₁ κ₂ v₀ v₁ - L * κ₂ ^ 2 := by
    have hnn : 0 ≤ L * (c₀ ^ 2 + (c₁ / κ₂) ^ 2) := by positivity
    have hA₀ : A₀ ^ 2 = L * (c₀ ^ 2 + (c₁ / κ₂) ^ 2) := by rw [hA₀_def, Real.sq_sqrt hnn]
    rw [hA₀, hEinit]
    field_simp [hκ₂]
    ring
  refine ⟨B, ψ, C₀, C₁, hB, htraj, ?_, hsumm, by rwa [hA₀_sq], hlim0, hbd2, hanti⟩
  have hdiff_nn : 0 ≤ A₀ ^ 2 - L := by
    have h0 : 0 ≤ κ₂ ^ 2 * (A₀ ^ 2 - L) := by
      rw [hA₀_sq]; exact le_trans (sq_nonneg C₁) hC₁
    exact nonneg_of_mul_nonneg_right h0 (sq_pos_of_ne_zero hκ₂)
  have hsq : |C₁| ^ 2 ≤ (|κ₂| * Real.sqrt (A₀ ^ 2 - L)) ^ 2 := by
    rw [sq_abs, mul_pow, sq_abs, Real.sq_sqrt hdiff_nn, hA₀_sq]
    exact hC₁
  exact le_of_sq_le_sq hsq (mul_nonneg (abs_nonneg κ₂) (Real.sqrt_nonneg _))

end RepairedModeDecay

end Papers.arxiv_2011_05246

end
