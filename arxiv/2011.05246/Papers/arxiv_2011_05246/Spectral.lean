/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2011_05246.WeakModalODE

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# Spectral Decomposition of Attached and Detached Adhesive Beam Regimes

This module derives the spectral modal decompositions of dissipative weak solutions
(`Papers.arxiv_2011_05246.IsDissipativeSolution`) in the attached (`|u| < 1`) and detached (`|u| >
1`)
regimes:

1. Higher-order Neumann boundary identities `uₙ'''(0) = uₙ'''(L) = 0` for the interval cosine modes
   `FourierSeries.intervalCosineMode 0 L n`.
2. Local-interval and global attached spectral decomposition (`|u| < 1`): modal harmonic oscillator
   evolution `αₙ(t) = Aₙ cos(ωₙ t + φₙ)` (`ωₙ = √(κ₁² λₙ⁴ + κ₂²)`), initial `L²` cosine
   expansions of `(v₀, v₁)`, and the conserved energy series `E[u](t) = ∑ (1/2) Aₙ² ωₙ²`.
3. Local-interval and global detached spectral decomposition (`|u| > 1`): affine mean mode
   `α₀(t) = C₀ + C₁(t - t₀)`, free-beam harmonic modes `αₙ(t) = Bₙ cos(νₙ(t - t₀) + ψₙ)`
   (`νₙ = |κ₁| λₙ²`) for `n ≥ 1`, initial `L²` decompositions with the repaired detached
   frequencies `νₙ` in the velocity expansion, and the detached energy series.

## Main declarations

* `Papers.arxiv_2011_05246.iteratedDeriv_three_intervalCosineMode`,
  `Papers.arxiv_2011_05246.iteratedDeriv_three_intervalCosineMode_left`,
  `Papers.arxiv_2011_05246.iteratedDeriv_three_intervalCosineMode_right`.
* `Papers.arxiv_2011_05246.IsDissipativeSolution.modeVelocity_sub_attached`,
  `Papers.arxiv_2011_05246.IsDissipativeSolution.attached_modal_on_Icc`,
  `Papers.arxiv_2011_05246.IsDissipativeSolution.attached_spectral_decomposition`.
* `Papers.arxiv_2011_05246.IsDissipativeSolution.modeVelocity_sub_detached`,
  `Papers.arxiv_2011_05246.IsDissipativeSolution.detached_spectral_decomposition_from`,
  `Papers.arxiv_2011_05246.IsDissipativeSolution.detached_spectral_decomposition`.

## Source correspondence

In `Scale_coupling-fin.tex`:
* `\label{eq:sp1}`: `Papers.arxiv_2011_05246.iteratedDeriv_three_intervalCosineMode_left`,
  `Papers.arxiv_2011_05246.iteratedDeriv_three_intervalCosineMode_right`.
* `\label{lm:<1}`: `Papers.arxiv_2011_05246.IsDissipativeSolution.attached_spectral_decomposition`
  (with local-interval counterparts `modeVelocity_sub_attached` and `attached_modal_on_Icc`).
* `\label{lm:>1}`: `Papers.arxiv_2011_05246.IsDissipativeSolution.detached_spectral_decomposition`
  (repairing `ωₙ` to `νₙ` in the velocity expansion; local counterpart
  `detached_spectral_decomposition_from`).

## Formalization Notes

* In `\label{lm:>1}`, the printed initial velocity expansion uses the attached frequency `ωₙ`
  instead of the detached frequency `νₙ = |κ₁| (n π / L)²`; `detached_spectral_decomposition`
  uses the sharp detached frequency `νₙ`.
-/

public section

noncomputable section

namespace Papers.arxiv_2011_05246

open MeasureTheory Set Filter intervalIntegral
open scoped Real Interval RealInnerProductSpace ContDiff

section EigenmodeBoundary

/-- Third spatial derivative of `FourierSeries.intervalCosineMode a b n`:
`eₙ'''(x) = -λₙ² eₙ'(x)`. -/
theorem iteratedDeriv_three_intervalCosineMode (a b : ℝ) (n : ℕ) (x : ℝ) :
    iteratedDeriv 3 (FourierSeries.intervalCosineMode a b n) x =
      -(FourierSeries.intervalCosineWaveNumber a b n ^ 2) *
        deriv (FourierSeries.intervalCosineMode a b n) x := by
  have h2 : iteratedDeriv 2 (FourierSeries.intervalCosineMode a b n) =
      fun y ↦ -(FourierSeries.intervalCosineWaveNumber a b n ^ 2) *
        FourierSeries.intervalCosineMode a b n y := by
    ext y
    exact FourierSeries.iteratedDeriv_two_intervalCosineMode a b n y
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, h2]
  exact deriv_const_mul _
    ((FourierSeries.contDiff_intervalCosineMode a b n (k := 1)).differentiable one_ne_zero x)

/-- Third-order homogeneous Neumann boundary condition `eₙ'''(a) = 0` at the left endpoint. -/
@[simp, grind =]
theorem iteratedDeriv_three_intervalCosineMode_left (a b : ℝ) (n : ℕ) :
    iteratedDeriv 3 (FourierSeries.intervalCosineMode a b n) a = 0 := by
  rw [iteratedDeriv_three_intervalCosineMode, FourierSeries.deriv_intervalCosineMode_left, mul_zero]

/-- Third-order homogeneous Neumann boundary condition `eₙ'''(b) = 0` at the right endpoint. -/
@[simp, grind =]
theorem iteratedDeriv_three_intervalCosineMode_right {a b : ℝ} (hab : a ≠ b) (n : ℕ) :
    iteratedDeriv 3 (FourierSeries.intervalCosineMode a b n) b = 0 := by
  rw [iteratedDeriv_three_intervalCosineMode, FourierSeries.deriv_intervalCosineMode_right hab,
      mul_zero]

end EigenmodeBoundary

section ModalFubiniHelpers

/-- Pointwise a.e. Filippov compatibility sliced on any subinterval `(t₁, t₂) ⊆ (0, ∞)`. -/
private lemma IsDissipativeSolution.ae_inFilippov_slice {L κ₁ κ₂ : ℝ} {hL : 0 < L}
    {v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {u : ℝ → ℝ → ℝ}
    {uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {h_u : ℝ → ℝ → ℝ}
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) :
    ∀ᵐ r ∂(volume.restrict (Ioo t₁ t₂)),
      ∀ᵐ x ∂(volume.restrict (Ioo 0 L)), InFilippovSubdiffPhiPrime κ₂ (u r x) (h_u r x) := by
  have : IsFiniteMeasure (volume.restrict (Ioo t₁ t₂)) := ⟨by simp⟩
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) L)) := ⟨by simp⟩
  have hsub : Ioo t₁ t₂ ×ˢ Ioo (0 : ℝ) L ⊆ Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) L :=
    Set.prod_mono (fun _ hx ↦ lt_of_le_of_lt ht₁ hx.1) Subset.rfl
  have hf := ae_restrict_of_ae_restrict_of_subset hsub h.inFilippov
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hf
  exact Measure.ae_ae_of_ae_prod hf

/-- Interval congruence helper on `(0, L)` from a.e. equality on `Ioo 0 L`. -/
private lemma intervalIntegral_congr_ae_Ioo {L : ℝ} (hL : 0 < L) {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Ioo (0 : ℝ) L)] g) :
    ∫ x in (0 : ℝ)..L, f x = ∫ x in (0 : ℝ)..L, g x := by
  rw [intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae h

end ModalFubiniHelpers

section AttachedRegime

/-- In the attached regime `|u| < 1` on `(t₁, t₂) × (0, L)`, the Filippov reaction reduces a.e. to
`κ₂² αₙ(r)`. -/
private lemma IsDissipativeSolution.ae_integral_hu_mode_eq_of_abs_lt
    {L κ₁ κ₂ : ℝ} {hL : 0 < L}
    {v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {u : ℝ → ℝ → ℝ}
    {uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {h_u : ℝ → ℝ → ℝ}
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (n : ℕ)
    (hatt : ∀ t ∈ Ioo t₁ t₂, ∀ x ∈ Ioo (0 : ℝ) L, |u t x| < 1) :
    ∀ᵐ r ∂(volume.restrict (Ioo t₁ t₂)),
      ∫ x in (0 : ℝ)..L, h_u r x * FourierSeries.intervalCosineMode 0 L n x =
        κ₂ ^ 2 * modeCoeff L u n r := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo, h.ae_inFilippov_slice ht₁]
    with r hr hfil
  have hae : (fun x ↦ h_u r x * FourierSeries.intervalCosineMode 0 L n x)
      =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ κ₂ ^ 2 * (u r x * FourierSeries.intervalCosineMode 0 L n x) := by
    filter_upwards [hfil, ae_restrict_mem measurableSet_Ioo] with x hx_fil hx_Ioo
    have hhu : h_u r x = κ₂ ^ 2 * u r x :=
      (inFilippovSubdiffPhiPrime_of_abs_lt (hatt r hr x hx_Ioo)).mp hx_fil
    rw [hhu]
    ring
  rw [intervalIntegral_congr_ae_Ioo hL hae, intervalIntegral.integral_const_mul, ← modeCoeff_def]

/-- Local-interval attached modal acceleration identity: when `|u| < 1` on `(t₁, t₂) × (0, L)`,
`vₙ(t) - vₙ(s) = ∫ r in s..t, -(ωₙ² αₙ(r))` for all `t₁ ≤ s ≤ t ≤ t₂`. -/
theorem IsDissipativeSolution.modeVelocity_sub_attached
    {L κ₁ κ₂ : ℝ} {hL : 0 < L}
    {v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {u : ℝ → ℝ → ℝ}
    {uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {h_u : ℝ → ℝ → ℝ}
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁)
    (hatt : ∀ t ∈ Ioo t₁ t₂, ∀ x ∈ Ioo (0 : ℝ) L, |u t x| < 1)
    (n : ℕ) {s t : ℝ} (hs₁ : t₁ ≤ s) (hst : s ≤ t) (ht₂ : t ≤ t₂) :
    modeVelocity L κ₁ hL v₁ u h_u n t - modeVelocity L κ₁ hL v₁ u h_u n s =
      ∫ r in s..t, -(attachedFreq L κ₁ κ₂ n ^ 2 * modeCoeff L u n r) := by
  rw [h.modeVelocity_sub n (ht₁.trans hs₁) hst, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr_ae ?_
  have hae := (ae_restrict_iff' measurableSet_Ioo).mp
    (h.ae_integral_hu_mode_eq_of_abs_lt ht₁ n hatt)
  filter_upwards [hae, volume.ae_ne t₂] with r hr hne hrI
  rw [uIoc_of_le hst] at hrI
  rw [hr ⟨lt_of_le_of_lt hs₁ hrI.1, lt_of_le_of_ne (hrI.2.trans ht₂) hne⟩, attachedFreq_sq]
  ring

/-- Local-interval attached modal solution on `[t₁, t₂]`: whenever `|u| < 1` on
`(t₁, t₂) × (0, L)` and `ωₙ > 0`, the `n`-th Fourier mode satisfies
`αₙ(t) = A cos(ωₙ(t - t₁) + φ)` and `vₙ(t) = -A ωₙ sin(ωₙ(t - t₁) + φ)` on `[t₁, t₂]`. -/
theorem IsDissipativeSolution.attached_modal_on_Icc
    {L κ₁ κ₂ : ℝ} {hL : 0 < L}
    {v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {u : ℝ → ℝ → ℝ}
    {uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {h_u : ℝ → ℝ → ℝ}
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (h₁₂ : t₁ ≤ t₂)
    (hatt : ∀ t ∈ Ioo t₁ t₂, ∀ x ∈ Ioo (0 : ℝ) L, |u t x| < 1)
    {n : ℕ} (hω : attachedFreq L κ₁ κ₂ n ≠ 0) :
    ∃ A ≥ 0, ∃ φ : ℝ,
      A * Real.cos φ = modeCoeff L u n t₁ ∧
      -(A * attachedFreq L κ₁ κ₂ n * Real.sin φ) = modeVelocity L κ₁ hL v₁ u h_u n t₁ ∧
      ∀ t ∈ Icc t₁ t₂,
        modeCoeff L u n t = A * Real.cos (attachedFreq L κ₁ κ₂ n * (t - t₁) + φ) ∧
        modeVelocity L κ₁ hL v₁ u h_u n t =
          -(A * attachedFreq L κ₁ κ₂ n * Real.sin (attachedFreq L κ₁ κ₂ n * (t - t₁) + φ)) := by
  have hsubIcc : Icc t₁ t₂ ⊆ Ici 0 := fun _ ht ↦ ht₁.trans ht.1
  exact ode_harmonic_polar_of_integral h₁₂ hω
    ((continuousOn_modeCoeff hL h.continuousOn n).mono hsubIcc)
    ((h.continuousOn_modeVelocity n).mono hsubIcc)
    (fun s t hs₁ hst _ ↦ h.modeCoeff_sub_eq_integral n (ht₁.trans hs₁) hst)
    (fun s t hs₁ hst ht₂ ↦ h.modeVelocity_sub_attached ht₁ hatt n hs₁ hst ht₂)

/-- Helper: when `κ₂ = 0` and `|u| < 1` globally on `(0, ∞) × (0, L)`, boundedness of `α₀(t)`
forces `v₀(t) = 0` and `α₀(t) = α₀(0)` for all `t ≥ 0`. -/
private lemma IsDissipativeSolution.modeCoeff_zero_const_of_κ₂_zero_of_abs_lt
    {L κ₁ : ℝ} {hL : 0 < L}
    {v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {u : ℝ → ℝ → ℝ}
    {uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {h_u : ℝ → ℝ → ℝ}
    (h : IsDissipativeSolution L κ₁ 0 hL v₀ v₁ u uH2 u_t h_u)
    (hatt : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ioo (0 : ℝ) L, |u t x| < 1) :
    ∀ t ∈ Ici (0 : ℝ),
      modeCoeff L u 0 t = modeCoeff L u 0 0 ∧
      modeVelocity L κ₁ hL v₁ u h_u 0 t = 0 := by
  have hlin : ∀ t ∈ Ici (0 : ℝ),
      modeCoeff L u 0 t = modeCoeff L u 0 0 + modeVelocity L κ₁ hL v₁ u h_u 0 0 * t ∧
      modeVelocity L κ₁ hL v₁ u h_u 0 t = modeVelocity L κ₁ hL v₁ u h_u 0 0 := by
    intro t ht
    simpa only [sub_zero] using ode_linear_eq_of_integral (t₁ := 0) (t₂ := t)
      (fun r₁ r₂ hr₁ hr12 _ ↦ h.modeCoeff_sub_eq_integral 0 hr₁ hr12)
      (fun r₁ r₂ hr₁ hr12 hr₂t ↦ by
        have hsub := h.modeVelocity_sub_attached le_rfl
          (fun s hs x hx ↦ hatt s hs.1 x hx) 0 hr₁ hr12 hr₂t
        simpa [attachedFreq_zero] using hsub)
      t ⟨ht, le_rfl⟩
  have hv0 : modeVelocity L κ₁ hL v₁ u h_u 0 0 = 0 := by
    by_contra hne
    let t : ℝ := (|modeCoeff L u 0 0| + Real.sqrt L + 1) / |modeVelocity L κ₁ hL v₁ u h_u 0 0|
    have ht_pos : 0 < t := by positivity
    have hαt := (hlin t ht_pos.le).1
    have hbd_int : |modeCoeff L u 0 t| ≤ Real.sqrt L := by
      rw [modeCoeff_def, intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
      calc
        |∫ x in Ioo (0 : ℝ) L, u t x * FourierSeries.intervalCosineMode 0 L 0 x|
            = ‖∫ x in Ioo (0 : ℝ) L, u t x * FourierSeries.intervalCosineMode 0 L 0 x‖ :=
          (Real.norm_eq_abs _).symm
        _ ≤ ∫ x in Ioo (0 : ℝ) L, ‖u t x * FourierSeries.intervalCosineMode 0 L 0 x‖ :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Ioo (0 : ℝ) L, (1 / Real.sqrt L) := by
          have hint_u : Integrable (fun x ↦ u t x * FourierSeries.intervalCosineMode 0 L 0 x)
              (volume.restrict (Ioo 0 L)) :=
            ((h.continuousOn_space ht_pos.le).mul
              (FourierSeries.continuous_intervalCosineMode 0 L
                  0).continuousOn).integrableOn_Icc.mono_set
              Ioo_subset_Icc_self
          have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) L)) := ⟨by simp⟩
          refine integral_mono_ae hint_u.norm (integrableOn_const (by simp)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          rw [FourierSeries.intervalCosineMode_zero, sub_zero, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg L))]
          exact mul_le_of_le_one_left (div_nonneg zero_le_one (Real.sqrt_nonneg L))
            (hatt t ht_pos x hx).le
        _ = Real.sqrt L := by
          rw [MeasureTheory.integral_const, measureReal_def, Measure.restrict_apply_univ,
            Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hL.le, smul_eq_mul]
          have hneL : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
          calc
            L * (1 / Real.sqrt L) = (Real.sqrt L * Real.sqrt L) * (1 / Real.sqrt L) := by
              rw [Real.mul_self_sqrt hL.le]
            _ = Real.sqrt L := by field_simp [hneL]
    have hmul : |modeVelocity L κ₁ hL v₁ u h_u 0 0| * t =
        |modeCoeff L u 0 0| + Real.sqrt L + 1 := by
      simp only [t]
      exact mul_div_cancel₀ _ (abs_ne_zero.mpr hne)
    have hlow : Real.sqrt L + 1 ≤ |modeCoeff L u 0 t| := by
      rw [hαt, add_comm (modeCoeff L u 0 0)]
      have htri := abs_sub_abs_le_abs_add (modeVelocity L κ₁ hL v₁ u h_u 0 0 * t)
        (modeCoeff L u 0 0)
      rw [abs_mul, abs_of_nonneg ht_pos.le, hmul] at htri
      linarith
    linarith
  intro t ht
  obtain ⟨h1, h2⟩ := hlin t ht
  rw [hv0, zero_mul, add_zero] at h1
  rw [hv0] at h2
  exact ⟨h1, h2⟩

/-- **Attached spectral decomposition:**
If `u` is a dissipative weak solution with `0 < κ₁` satisfying `|u| < 1` on `(0, ∞) × (0, L)`,
then there exist `Aₙ ≥ 0` and phases `φₙ` such that:
1. `v₀ = ∑_{n=0}^∞ Aₙ cos(φₙ) eₙ` and `v₁ = -∑_{n=0}^∞ Aₙ ωₙ sin(φₙ) eₙ` in `L²(0, L)`;
2. `αₙ(t) = Aₙ cos(ωₙ t + φₙ)` for all `t ≥ 0` and all `n : ℕ`, where `ωₙ = attachedFreq L κ₁ κ₂ n`;
3. `HasSum (fun n ↦ (1/2) Aₙ² ωₙ²) E[u](t)` for almost every `t > 0`. -/
theorem IsDissipativeSolution.attached_spectral_decomposition
    {L κ₁ κ₂ : ℝ} {hL : 0 < L} (hκ₁ : 0 < κ₁)
    {v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {u : ℝ → ℝ → ℝ}
    {uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {h_u : ℝ → ℝ → ℝ}
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u)
    (hatt : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ioo (0 : ℝ) L, |u t x| < 1) :
    ∃ A φ : ℕ → ℝ,
      (∀ n, 0 ≤ A n) ∧
      HasSum (fun n ↦ (A n * Real.cos (φ n)) • FourierSeries.intervalCosineModeLp 0 L n)
        (TauCeti.Wkp.value 2 v₀) ∧
      HasSum (fun n ↦ (-(A n * attachedFreq L κ₁ κ₂ n * Real.sin (φ n))) •
        FourierSeries.intervalCosineModeLp 0 L n) v₁ ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ n : ℕ,
        modeCoeff L u n t = A n * Real.cos (attachedFreq L κ₁ κ₂ n * t + φ n)) ∧
      (∀ᵐ t ∂(volume.restrict (Ioi 0)),
        HasSum (fun n ↦ (1 / 2 : ℝ) * A n ^ 2 * attachedFreq L κ₁ κ₂ n ^ 2)
          (beamEnergy L κ₁ κ₂ (u_t t)
            (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (uH2 t))) (u t))) := by
  have hatt_loc : ∀ T : ℝ, ∀ t ∈ Ioo (0 : ℝ) T, ∀ x ∈ Ioo (0 : ℝ) L, |u t x| < 1 :=
    fun _ t ht x hx ↦ hatt t ht.1 x hx
  have hmode : ∀ n : ℕ, ∃ A_n ≥ 0, ∃ φ_n : ℝ,
      A_n * Real.cos φ_n = modeCoeff L u n 0 ∧
      -(A_n * attachedFreq L κ₁ κ₂ n * Real.sin φ_n) = modeVelocity L κ₁ hL v₁ u h_u n 0 ∧
      ∀ t ∈ Ici (0 : ℝ),
        modeCoeff L u n t = A_n * Real.cos (attachedFreq L κ₁ κ₂ n * t + φ_n) ∧
        modeVelocity L κ₁ hL v₁ u h_u n t =
          -(A_n * attachedFreq L κ₁ κ₂ n * Real.sin (attachedFreq L κ₁ κ₂ n * t + φ_n)) := by
    intro n
    by_cases hω : attachedFreq L κ₁ κ₂ n = 0
    · obtain ⟨hn0, hκ₂0⟩ : n = 0 ∧ κ₂ = 0 := by
        have hsq : κ₁ ^ 2 * FourierSeries.intervalCosineWaveNumber 0 L n ^ 4 + κ₂ ^ 2 = 0 := by
          simp only [← attachedFreq_sq, hω, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow]
        have hlam0 : FourierSeries.intervalCosineWaveNumber 0 L n = 0 := by
          by_contra hne
          have hpos : 0 < κ₁ ^ 2 * FourierSeries.intervalCosineWaveNumber 0 L n ^ 4 + κ₂ ^ 2 := by
            have := pow_pos (by positivity : 0 < FourierSeries.intervalCosineWaveNumber 0 L n ^ 2) 2
            positivity
          linarith
        have hn0' : n = 0 := by
          by_contra hn
          have := FourierSeries.intervalCosineWaveNumber_pos hL (Nat.pos_of_ne_zero hn)
          linarith
        have hκ₂0' : κ₂ = 0 := by
          have : κ₂ ^ 2 ≤ 0 := by
            nlinarith [sq_nonneg (κ₁ * FourierSeries.intervalCosineWaveNumber 0 L n ^ 2)]
          exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _))
        exact ⟨hn0', hκ₂0'⟩
      subst hn0 hκ₂0
      have hc := h.modeCoeff_zero_const_of_κ₂_zero_of_abs_lt hatt
      refine ⟨|modeCoeff L u 0 0|, abs_nonneg _,
        if 0 ≤ modeCoeff L u 0 0 then 0 else π, ?_, ?_, fun t ht ↦ ?_⟩
      · split_ifs with h0
        · simp [abs_of_nonneg h0]
        · simp [abs_of_neg (not_le.mp h0)]
      · simp [(hc 0 le_rfl).2]
      · refine ⟨?_, ?_⟩
        · simp only [attachedFreq_zero, abs_zero, zero_mul, zero_add]
          rw [(hc t ht).1]
          split_ifs with h0
          · simp [abs_of_nonneg h0]
          · simp [abs_of_neg (not_le.mp h0)]
        · simp [(hc t ht).2]
    · obtain ⟨A_n, hA_n, φ_n, hcos, hsin, _⟩ :=
        h.attached_modal_on_Icc le_rfl zero_le_one (hatt_loc 1) hω
      refine ⟨A_n, hA_n, φ_n, hcos, hsin, fun t ht ↦ ?_⟩
      let T : ℝ := max t 1
      have hT : (0 : ℝ) ≤ T := le_max_of_le_right zero_le_one
      let w := attachedFreq L κ₁ κ₂ n
      let y₀ : ℝ → ℝ := fun s ↦ A_n * Real.cos (w * s + φ_n)
      let v₀' : ℝ → ℝ := fun s ↦ -(A_n * w * Real.sin (w * s + φ_n))
      have hy₀d : ∀ r : ℝ, HasDerivAt y₀ (v₀' r) r := fun r ↦ by
        have harg : HasDerivAt (fun s ↦ w * s + φ_n) w r := by
          simpa using ((hasDerivAt_id r).const_mul w).add_const φ_n
        convert (harg.cos.const_mul A_n) using 1
        simp only [v₀']
        ring
      have hv₀d : ∀ r : ℝ, HasDerivAt v₀' (-(w ^ 2 * y₀ r)) r := fun r ↦ by
        have harg : HasDerivAt (fun s ↦ w * s + φ_n) w r := by
          simpa using ((hasDerivAt_id r).const_mul w).add_const φ_n
        have hfun : v₀' = fun s ↦ -(A_n * w) * Real.sin (w * s + φ_n) := by
          ext s; simp only [v₀']; ring
        rw [hfun]
        convert (harg.sin.const_mul (-(A_n * w))) using 1
        simp only [y₀]
        ring
      have hy₀c : Continuous y₀ := by fun_prop
      have hv₀c : Continuous v₀' := by fun_prop
      have hsubIcc : Icc 0 T ⊆ Ici 0 := Icc_subset_Ici_self
      have hdiff := ode_harmonic_zero_eq_of_integral hT (w := w)
        (y := modeCoeff L u n - y₀) (v := modeVelocity L κ₁ hL v₁ u h_u n - v₀')
        (((continuousOn_modeCoeff hL h.continuousOn n).mono hsubIcc).sub hy₀c.continuousOn)
        (((h.continuousOn_modeVelocity n).mono hsubIcc).sub hv₀c.continuousOn)
        (fun s r hs hr _ ↦ by
          have h1 := h.modeCoeff_sub_eq_integral n hs hr
          have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hy₀d x)
            (hv₀c.intervalIntegrable s r)
          have hi1 : IntervalIntegrable (modeVelocity L κ₁ hL v₁ u h_u n) volume s r :=
            ((h.continuousOn_modeVelocity n).mono
              (fun z (hz : z ∈ Icc s r) ↦ hs.trans hz.1)).intervalIntegrable_of_Icc hr
          change (modeCoeff L u n r - y₀ r) - (modeCoeff L u n s - y₀ s) =
            ∫ x in s..r, (modeVelocity L κ₁ hL v₁ u h_u n x - v₀' x)
          rw [intervalIntegral.integral_sub hi1 (hv₀c.intervalIntegrable s r)]
          linarith)
        (fun s r hs hr hrT ↦ by
          have h1 := h.modeVelocity_sub_attached le_rfl (hatt_loc T) n hs hr hrT
          have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hv₀d x)
            ((continuous_const.mul hy₀c).neg.intervalIntegrable s r)
          have hi1 : IntervalIntegrable (fun x ↦ -(w ^ 2 * modeCoeff L u n x)) volume s r :=
            ((continuousOn_const.mul
              ((continuousOn_modeCoeff hL h.continuousOn n).mono
                (fun z (hz : z ∈ Icc s r) ↦ hs.trans hz.1))).neg).intervalIntegrable_of_Icc hr
          have hi2 : IntervalIntegrable (fun x ↦ -(w ^ 2 * y₀ x)) volume s r :=
            (continuous_const.mul hy₀c).neg.intervalIntegrable s r
          have hcongr : (fun x ↦ -(w ^ 2 * (modeCoeff L u n - y₀) x)) =
              fun x ↦ -(w ^ 2 * modeCoeff L u n x) - -(w ^ 2 * y₀ x) := by
            ext x; simp only [Pi.sub_apply]; ring
          change (modeVelocity L κ₁ hL v₁ u h_u n r - v₀' r) -
            (modeVelocity L κ₁ hL v₁ u h_u n s - v₀' s) =
              ∫ x in s..r, -(w ^ 2 * (modeCoeff L u n - y₀) x)
          rw [hcongr, intervalIntegral.integral_sub hi1 hi2]
          linarith)
        (by simp [y₀, hcos])
        (by simp only [Pi.sub_apply, v₀', mul_zero, zero_add]; rw [← hsin]; ring)
        t ⟨ht, le_max_left t 1⟩
      exact ⟨sub_eq_zero.mp hdiff.1, sub_eq_zero.mp hdiff.2⟩
  choose A hA φ hcos hsin htraj using hmode
  refine ⟨A, φ, hA, ?_, ?_, fun t ht n ↦ (htraj n t ht).1, ?_⟩
  · have hs := (FourierSeries.intervalCosineBasis hL).hasSum_repr (TauCeti.Wkp.value 2 v₀)
    refine hs.congr_fun fun n ↦ ?_
    rw [← h.modeCoeff_zero_eq n, ← hcos n, FourierSeries.intervalCosineBasis_apply]
  · have hs := (FourierSeries.intervalCosineBasis hL).hasSum_repr v₁
    refine hs.congr_fun fun n ↦ ?_
    rw [← modeVelocity_zero L κ₁ hL v₁ u h_u n, ← hsin n, FourierSeries.intervalCosineBasis_apply]
  · have hvel_ae : ∀ᵐ t ∂(volume.restrict (Ioi 0)), ∀ n : ℕ,
        modeVelCoeff L hL u_t n t = modeVelocity L κ₁ hL v₁ u h_u n t :=
      ae_all_iff.mpr h.modeVelCoeff_ae_eq_modeVelocity
    filter_upwards [ae_restrict_mem measurableSet_Ioi, h.ae_value_eq, h.ae_neumann,
      hvel_ae] with t ht ht_val ⟨ht_bc0, ht_bcL⟩ ht_vel
    have hE := hasSum_beamEnergy_attached (κ₁ := κ₁) (κ₂ := κ₂) hL (uH2 t) ht_bc0 ht_bcL
      (u_t t) (h.continuousOn_space ht.le) ht_val
      (fun x hx ↦ (hatt t ht x hx).le)
    refine hE.congr_fun fun n ↦ ?_
    have hα : (FourierSeries.intervalCosineBasis hL).repr (TauCeti.Wkp.value 2 (uH2 t)) n =
        A n * Real.cos (attachedFreq L κ₁ κ₂ n * t + φ n) := by
      rw [← modeCoeff_eq_repr_of_ae hL ht_val n, (htraj n t ht.le).1]
    have hv : (FourierSeries.intervalCosineBasis hL).repr (u_t t) n =
        -(A n * attachedFreq L κ₁ κ₂ n * Real.sin (attachedFreq L κ₁ κ₂ n * t + φ n)) := by
      rw [← modeVelCoeff_def L hL u_t n t, ht_vel n, (htraj n t ht.le).2]
    rw [hα, hv]
    have htrig := Real.sin_sq_add_cos_sq (attachedFreq L κ₁ κ₂ n * t + φ n)
    calc
      (1 / 2 : ℝ) * A n ^ 2 * attachedFreq L κ₁ κ₂ n ^ 2
          = (1 / 2 : ℝ) * A n ^ 2 * attachedFreq L κ₁ κ₂ n ^ 2 *
              (Real.sin (attachedFreq L κ₁ κ₂ n * t + φ n) ^ 2 +
                Real.cos (attachedFreq L κ₁ κ₂ n * t + φ n) ^ 2) := by rw [htrig, mul_one]
      _ = ((-(A n * attachedFreq L κ₁ κ₂ n * Real.sin (attachedFreq L κ₁ κ₂ n * t + φ n))) ^ 2 +
            attachedFreq L κ₁ κ₂ n ^ 2 *
              (A n * Real.cos (attachedFreq L κ₁ κ₂ n * t + φ n)) ^ 2) / 2 := by ring

end AttachedRegime

section DetachedRegime

/-- In the detached regime `|u| > 1` on `(t₁, t₂) × (0, L)`, the Filippov reaction vanishes
a.e. against every cosine mode. -/
private lemma IsDissipativeSolution.ae_integral_hu_mode_eq_zero_of_one_lt_abs
    {L κ₁ κ₂ : ℝ} {hL : 0 < L}
    {v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {u : ℝ → ℝ → ℝ}
    {uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {h_u : ℝ → ℝ → ℝ}
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (n : ℕ)
    (hdet : ∀ t ∈ Ioo t₁ t₂, ∀ x ∈ Ioo (0 : ℝ) L, 1 < |u t x|) :
    ∀ᵐ r ∂(volume.restrict (Ioo t₁ t₂)),
      ∫ x in (0 : ℝ)..L, h_u r x * FourierSeries.intervalCosineMode 0 L n x = 0 := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo, h.ae_inFilippov_slice ht₁]
    with r hr hfil
  have hae : (fun x ↦ h_u r x * FourierSeries.intervalCosineMode 0 L n x)
      =ᵐ[volume.restrict (Ioo 0 L)]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [hfil, ae_restrict_mem measurableSet_Ioo] with x hx_fil hx_Ioo
    have hhu : h_u r x = 0 :=
      (inFilippovSubdiffPhiPrime_of_one_lt_abs (hdet r hr x hx_Ioo)).mp hx_fil
    simp [hhu]
  rw [intervalIntegral_congr_ae_Ioo hL hae, intervalIntegral.integral_zero]

/-- Local-interval detached modal acceleration identity: when `|u| > 1` on `(t₁, t₂) × (0, L)`,
`vₙ(t) - vₙ(s) = ∫ r in s..t, -(νₙ² αₙ(r))` for all `t₁ ≤ s ≤ t ≤ t₂`. -/
theorem IsDissipativeSolution.modeVelocity_sub_detached
    {L κ₁ κ₂ : ℝ} {hL : 0 < L}
    {v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {u : ℝ → ℝ → ℝ}
    {uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {h_u : ℝ → ℝ → ℝ}
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁)
    (hdet : ∀ t ∈ Ioo t₁ t₂, ∀ x ∈ Ioo (0 : ℝ) L, 1 < |u t x|)
    (n : ℕ) {s t : ℝ} (hs₁ : t₁ ≤ s) (hst : s ≤ t) (ht₂ : t ≤ t₂) :
    modeVelocity L κ₁ hL v₁ u h_u n t - modeVelocity L κ₁ hL v₁ u h_u n s =
      ∫ r in s..t, -(detachedFreq L κ₁ n ^ 2 * modeCoeff L u n r) := by
  rw [h.modeVelocity_sub n (ht₁.trans hs₁) hst, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr_ae ?_
  have hae := (ae_restrict_iff' measurableSet_Ioo).mp
    (h.ae_integral_hu_mode_eq_zero_of_one_lt_abs ht₁ n hdet)
  filter_upwards [hae, volume.ae_ne t₂] with r hr hne hrI
  rw [uIoc_of_le hst] at hrI
  rw [hr ⟨lt_of_le_of_lt hs₁ hrI.1, lt_of_le_of_ne (hrI.2.trans ht₂) hne⟩, detachedFreq_sq]
  ring

/-- Local-interval detached spectral decomposition starting at any time `t₀ ≥ 0`: whenever
`0 < κ₁` and `|u| > 1` on `(t₀, ∞) × (0, L)`, the mean mode `n = 0` evolves linearly from `t₀`,
every spatial mode `n ≥ 1` oscillates at detached frequency `νₙ = |κ₁| (n π / L)²`, and the
energy is preserved from `t₀` onward. -/
theorem IsDissipativeSolution.detached_spectral_decomposition_from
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
      C₀ = modeCoeff L u 0 t₀ ∧
      C₁ = modeVelocity L κ₁ hL v₁ u h_u 0 t₀ ∧
      (∀ n : ℕ, 0 < n →
        B n * Real.cos (ψ n) = modeCoeff L u n t₀ ∧
        -(B n * detachedFreq L κ₁ n * Real.sin (ψ n)) = modeVelocity L κ₁ hL v₁ u h_u n t₀) ∧
      (∀ t ∈ Ici t₀,
        modeCoeff L u 0 t = C₀ + C₁ * (t - t₀) ∧
        modeVelocity L κ₁ hL v₁ u h_u 0 t = C₁ ∧
        ∀ n : ℕ, 0 < n →
          modeCoeff L u n t = B n * Real.cos (detachedFreq L κ₁ n * (t - t₀) + ψ n) ∧
          modeVelocity L κ₁ hL v₁ u h_u n t =
            -(B n * detachedFreq L κ₁ n * Real.sin (detachedFreq L κ₁ n * (t - t₀) + ψ n))) ∧
      (∀ᵐ t ∂(volume.restrict (Ioi t₀)),
        HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) * B (n + 1) ^ 2 * detachedFreq L κ₁ (n + 1) ^ 2)
          (beamEnergy L κ₁ κ₂ (u_t t)
              (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (uH2 t))) (u t) -
            (L * κ₂ ^ 2 / 2 + C₁ ^ 2 / 2))) := by
  have hdet_loc : ∀ T : ℝ, ∀ t ∈ Ioo t₀ T, ∀ x ∈ Ioo (0 : ℝ) L, 1 < |u t x| :=
    fun _ t ht x hx ↦ hdet t ht.1 x hx
  have hzero : ∀ t ∈ Ici t₀,
      modeCoeff L u 0 t = modeCoeff L u 0 t₀ + modeVelocity L κ₁ hL v₁ u h_u 0 t₀ * (t - t₀) ∧
      modeVelocity L κ₁ hL v₁ u h_u 0 t = modeVelocity L κ₁ hL v₁ u h_u 0 t₀ := by
    intro t ht
    refine ode_linear_eq_of_integral (t₁ := t₀) (t₂ := t)
      (fun r₁ r₂ hr₁ hr12 _ ↦ h.modeCoeff_sub_eq_integral 0 (ht₀.trans hr₁) hr12)
      (fun r₁ r₂ hr₁ hr12 hr₂t ↦ ?_) t ⟨ht, le_rfl⟩
    have hsub := h.modeVelocity_sub_detached ht₀ (hdet_loc t) 0 hr₁ hr12 hr₂t
    simpa [detachedFreq_zero] using hsub
  have hmode : ∀ n : ℕ, ∃ B_n ≥ 0, ∃ ψ_n : ℝ,
      (0 < n →
        B_n * Real.cos ψ_n = modeCoeff L u n t₀ ∧
        -(B_n * detachedFreq L κ₁ n * Real.sin ψ_n) = modeVelocity L κ₁ hL v₁ u h_u n t₀) ∧
      (∀ t ∈ Ici t₀, 0 < n →
        modeCoeff L u n t = B_n * Real.cos (detachedFreq L κ₁ n * (t - t₀) + ψ_n) ∧
        modeVelocity L κ₁ hL v₁ u h_u n t =
          -(B_n * detachedFreq L κ₁ n * Real.sin (detachedFreq L κ₁ n * (t - t₀) + ψ_n))) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, le_rfl, 0, fun h0 ↦ absurd h0 (lt_irrefl 0), fun _ _ h0 ↦ absurd h0 (lt_irrefl 0)⟩
    · have hν : detachedFreq L κ₁ n ≠ 0 := (detachedFreq_pos hL hκ₁.ne' hn).ne'
      have hsubIcc : Icc t₀ (t₀ + 1) ⊆ Ici 0 := fun _ ht ↦ ht₀.trans ht.1
      obtain ⟨B_n, hB_n, ψ_n, hcos, hsin, _⟩ := ode_harmonic_polar_of_integral
        (by linarith : t₀ ≤ t₀ + 1) hν
        ((continuousOn_modeCoeff hL h.continuousOn n).mono hsubIcc)
        ((h.continuousOn_modeVelocity n).mono hsubIcc)
        (fun s r hs hr _ ↦ h.modeCoeff_sub_eq_integral n (ht₀.trans hs) hr)
        (fun s r hs hr hr' ↦ h.modeVelocity_sub_detached ht₀ (hdet_loc (t₀ + 1)) n hs hr hr')
      refine ⟨B_n, hB_n, ψ_n, fun _ ↦ ⟨hcos, hsin⟩, fun t ht _ ↦ ?_⟩
      let T : ℝ := max t (t₀ + 1)
      have hT : t₀ ≤ T := le_max_of_le_right (by linarith)
      let w := detachedFreq L κ₁ n
      let y₀ : ℝ → ℝ := fun s ↦ B_n * Real.cos (w * (s - t₀) + ψ_n)
      let v₀' : ℝ → ℝ := fun s ↦ -(B_n * w * Real.sin (w * (s - t₀) + ψ_n))
      have hy₀d : ∀ r : ℝ, HasDerivAt y₀ (v₀' r) r := fun r ↦ by
        have harg : HasDerivAt (fun s ↦ w * (s - t₀) + ψ_n) w r := by
          simpa using (((hasDerivAt_id r).sub_const t₀).const_mul w).add_const ψ_n
        convert (harg.cos.const_mul B_n) using 1
        simp only [v₀']
        ring
      have hv₀d : ∀ r : ℝ, HasDerivAt v₀' (-(w ^ 2 * y₀ r)) r := fun r ↦ by
        have harg : HasDerivAt (fun s ↦ w * (s - t₀) + ψ_n) w r := by
          simpa using (((hasDerivAt_id r).sub_const t₀).const_mul w).add_const ψ_n
        have hfun : v₀' = fun s ↦ -(B_n * w) * Real.sin (w * (s - t₀) + ψ_n) := by
          ext s; simp only [v₀']; ring
        rw [hfun]
        convert (harg.sin.const_mul (-(B_n * w))) using 1
        simp only [y₀]
        ring
      have hy₀c : Continuous y₀ := by fun_prop
      have hv₀c : Continuous v₀' := by fun_prop
      have hsubIccT : Icc t₀ T ⊆ Ici 0 := fun _ hx ↦ ht₀.trans hx.1
      have hdiff := ode_harmonic_zero_eq_of_integral hT (w := w)
        (y := modeCoeff L u n - y₀) (v := modeVelocity L κ₁ hL v₁ u h_u n - v₀')
        (((continuousOn_modeCoeff hL h.continuousOn n).mono hsubIccT).sub hy₀c.continuousOn)
        (((h.continuousOn_modeVelocity n).mono hsubIccT).sub hv₀c.continuousOn)
        (fun s r hs hr _ ↦ by
          have h1 := h.modeCoeff_sub_eq_integral n (ht₀.trans hs) hr
          have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hy₀d x)
            (hv₀c.intervalIntegrable s r)
          have hi1 : IntervalIntegrable (modeVelocity L κ₁ hL v₁ u h_u n) volume s r :=
            ((h.continuousOn_modeVelocity n).mono
              (fun z (hz : z ∈ Icc s r) ↦
                ht₀.trans (hs.trans hz.1))).intervalIntegrable_of_Icc hr
          change (modeCoeff L u n r - y₀ r) - (modeCoeff L u n s - y₀ s) =
            ∫ x in s..r, (modeVelocity L κ₁ hL v₁ u h_u n x - v₀' x)
          rw [intervalIntegral.integral_sub hi1 (hv₀c.intervalIntegrable s r)]
          linarith)
        (fun s r hs hr hrT ↦ by
          have h1 := h.modeVelocity_sub_detached ht₀ (hdet_loc T) n hs hr hrT
          have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hv₀d x)
            ((continuous_const.mul hy₀c).neg.intervalIntegrable s r)
          have hi1 : IntervalIntegrable (fun x ↦ -(w ^ 2 * modeCoeff L u n x)) volume s r :=
            ((continuousOn_const.mul
              ((continuousOn_modeCoeff hL h.continuousOn n).mono
                (fun z (hz : z ∈ Icc s r) ↦
                  ht₀.trans (hs.trans hz.1)))).neg).intervalIntegrable_of_Icc hr
          have hi2 : IntervalIntegrable (fun x ↦ -(w ^ 2 * y₀ x)) volume s r :=
            (continuous_const.mul hy₀c).neg.intervalIntegrable s r
          have hcongr : (fun x ↦ -(w ^ 2 * (modeCoeff L u n - y₀) x)) =
              fun x ↦ -(w ^ 2 * modeCoeff L u n x) - -(w ^ 2 * y₀ x) := by
            ext x; simp only [Pi.sub_apply]; ring
          change (modeVelocity L κ₁ hL v₁ u h_u n r - v₀' r) -
            (modeVelocity L κ₁ hL v₁ u h_u n s - v₀' s) =
              ∫ x in s..r, -(w ^ 2 * (modeCoeff L u n - y₀) x)
          rw [hcongr, intervalIntegral.integral_sub hi1 hi2]
          linarith)
        (by simp [y₀, hcos])
        (by simp only [Pi.sub_apply, v₀', sub_self, mul_zero, zero_add]; rw [← hsin]; ring)
        t ⟨ht, le_max_left t (t₀ + 1)⟩
      exact ⟨sub_eq_zero.mp hdiff.1, sub_eq_zero.mp hdiff.2⟩
  choose B hB ψ hinit htraj using hmode
  let C₀ : ℝ := modeCoeff L u 0 t₀
  let C₁ : ℝ := modeVelocity L κ₁ hL v₁ u h_u 0 t₀
  refine ⟨B, ψ, C₀, C₁, hB, rfl, rfl, hinit,
    fun t ht ↦ ⟨(hzero t ht).1, (hzero t ht).2, fun n hn ↦ htraj n t ht hn⟩, ?_⟩
  have hsubIoi : Ioi t₀ ⊆ Ioi (0 : ℝ) := fun _ ht ↦ lt_of_le_of_lt ht₀ ht
  have hvel_ae : ∀ᵐ t ∂(volume.restrict (Ioi t₀)), ∀ n : ℕ,
      modeVelCoeff L hL u_t n t = modeVelocity L κ₁ hL v₁ u h_u n t :=
    ae_restrict_of_ae_restrict_of_subset hsubIoi (ae_all_iff.mpr h.modeVelCoeff_ae_eq_modeVelocity)
  have hval_ae := ae_restrict_of_ae_restrict_of_subset hsubIoi h.ae_value_eq
  have hbc_ae := ae_restrict_of_ae_restrict_of_subset hsubIoi h.ae_neumann
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hval_ae, hbc_ae, hvel_ae]
    with t ht ht_val ⟨ht_bc0, ht_bcL⟩ ht_vel
  have hphi_int : IntervalIntegrable (fun x ↦ phiPotential κ₂ (u t x)) volume 0 L :=
    ((continuous_phiPotential κ₂).comp_continuousOn
      (h.continuousOn_space (ht₀.trans ht.le))).intervalIntegrable_of_Icc hL.le
  have hphi_eq : ∫ x in (0 : ℝ)..L, phiPotential κ₂ (u t x) = L * κ₂ ^ 2 / 2 := by
    have hae_phi : (fun x ↦ phiPotential κ₂ (u t x)) =ᵐ[volume.restrict (Ioo 0 L)]
        fun _ ↦ κ₂ ^ 2 / 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact phiPotential_of_one_lt_abs (hdet t ht x hx)
    rw [intervalIntegral_congr_ae_Ioo hL hae_phi, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul]
    ring
  have hE_eq : beamEnergy L κ₁ κ₂ (u_t t)
        (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (uH2 t))) (u t) -
        (L * κ₂ ^ 2 / 2 + C₁ ^ 2 / 2) =
      (((∫ x in (0 : ℝ)..L, u_t t x ^ 2) +
          κ₁ ^ 2 * ∫ x in (0 : ℝ)..L,
            TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (uH2 t)) x ^ 2) / 2) -
        C₁ ^ 2 / 2 := by
    rw [beamEnergy_eq_split hL (u_t t)
      (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (uH2 t))) hphi_int, hphi_eq]
    ring
  have hkb := hasSum_kinetic_plus_bending (κ₁ := κ₁) hL (uH2 t) ht_bc0 ht_bcL (u_t t)
  have hterm : (fun n : ℕ ↦
      ((FourierSeries.intervalCosineBasis hL).repr (u_t t) n ^ 2 +
        κ₁ ^ 2 * FourierSeries.intervalCosineWaveNumber 0 L n ^ 4 *
          (FourierSeries.intervalCosineBasis hL).repr (TauCeti.Wkp.value 2 (uH2 t)) n ^ 2) / 2) =
      fun n : ℕ ↦ if n = 0 then C₁ ^ 2 / 2 else
        (1 / 2 : ℝ) * B n ^ 2 * detachedFreq L κ₁ n ^ 2 := by
    ext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hv0 : (FourierSeries.intervalCosineBasis hL).repr (u_t t) 0 = C₁ := by
        rw [← modeVelCoeff_def L hL u_t 0 t, ht_vel 0, (hzero t ht.le).2]
      simp [hv0]
    · have hα : (FourierSeries.intervalCosineBasis hL).repr (TauCeti.Wkp.value 2 (uH2 t)) n =
          B n * Real.cos (detachedFreq L κ₁ n * (t - t₀) + ψ n) := by
        rw [← modeCoeff_eq_repr_of_ae hL ht_val n, (htraj n t ht.le hn).1]
      have hv : (FourierSeries.intervalCosineBasis hL).repr (u_t t) n =
          -(B n * detachedFreq L κ₁ n * Real.sin (detachedFreq L κ₁ n * (t - t₀) + ψ n)) := by
        rw [← modeVelCoeff_def L hL u_t n t, ht_vel n, (htraj n t ht.le hn).2]
      simp only [hn.ne', ↓reduceIte]
      rw [hα, hv, ← detachedFreq_sq]
      have htrig := Real.sin_sq_add_cos_sq (detachedFreq L κ₁ n * (t - t₀) + ψ n)
      calc
        ((-(B n * detachedFreq L κ₁ n * Real.sin (detachedFreq L κ₁ n * (t - t₀) + ψ n))) ^ 2 +
            detachedFreq L κ₁ n ^ 2 *
              (B n * Real.cos (detachedFreq L κ₁ n * (t - t₀) + ψ n)) ^ 2) / 2
            = (1 / 2 : ℝ) * B n ^ 2 * detachedFreq L κ₁ n ^ 2 *
                (Real.sin (detachedFreq L κ₁ n * (t - t₀) + ψ n) ^ 2 +
                  Real.cos (detachedFreq L κ₁ n * (t - t₀) + ψ n) ^ 2) := by ring
        _ = (1 / 2 : ℝ) * B n ^ 2 * detachedFreq L κ₁ n ^ 2 := by rw [htrig, mul_one]
  rw [hterm] at hkb
  have hshift := (hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦
    if n = 0 then C₁ ^ 2 / 2 else (1 / 2 : ℝ) * B n ^ 2 * detachedFreq L κ₁ n ^ 2)).mpr hkb
  simp only [Finset.sum_range_one, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    at hshift
  rwa [hE_eq]

/-- **Detached spectral decomposition (repaired velocity frequency):**
If `u` is a dissipative weak solution with `0 < κ₁` satisfying `|u| > 1` on `(0, ∞) × (0, L)`,
then there exist `Bₙ ≥ 0`, `ψₙ`, `C₀`, and `C₁` such that:
1. `v₀ = C₀ e₀ + ∑'_{n ≥ 1} Bₙ cos(ψₙ) eₙ` and `v₁ = C₁ e₀ - ∑'_{n ≥ 1} Bₙ νₙ sin(ψₙ) eₙ` in
   `L²(0, L)` (using the detached frequency `νₙ = |κ₁| (n π / L)²`);
2. `α₀(t) = C₀ + C₁ t` and `αₙ(t) = Bₙ cos(νₙ t + ψₙ)` (`n ≥ 1`) for all `t ≥ 0`;
3. `E[u](t) = L κ₂² / 2 + C₁² / 2 + ∑'_{n=0}^∞ (1/2) B_{n+1}² ν_{n+1}²` for a.e. `t > 0`. -/
theorem IsDissipativeSolution.detached_spectral_decomposition
    {L κ₁ κ₂ : ℝ} {hL : 0 < L} (hκ₁ : 0 < κ₁)
    {v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {u : ℝ → ℝ → ℝ}
    {uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    {h_u : ℝ → ℝ → ℝ}
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u)
    (hdet : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ioo (0 : ℝ) L, 1 < |u t x|) :
    ∃ B ψ : ℕ → ℝ, ∃ C₀ C₁ : ℝ,
      (∀ n, 0 ≤ B n) ∧
      HasSum (fun n : ℕ ↦ (B (n + 1) * Real.cos (ψ (n + 1))) •
          FourierSeries.intervalCosineModeLp 0 L (n + 1))
        (TauCeti.Wkp.value 2 v₀ - C₀ • FourierSeries.intervalCosineModeLp 0 L 0) ∧
      HasSum (fun n : ℕ ↦
          (-(B (n + 1) * detachedFreq L κ₁ (n + 1) * Real.sin (ψ (n + 1)))) •
          FourierSeries.intervalCosineModeLp 0 L (n + 1))
        (v₁ - C₁ • FourierSeries.intervalCosineModeLp 0 L 0) ∧
      (∀ t ∈ Ici (0 : ℝ),
        modeCoeff L u 0 t = C₀ + C₁ * t ∧
        ∀ n : ℕ, 0 < n →
          modeCoeff L u n t = B n * Real.cos (detachedFreq L κ₁ n * t + ψ n)) ∧
      (∀ᵐ t ∂(volume.restrict (Ioi 0)),
        beamEnergy L κ₁ κ₂ (u_t t)
            (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (uH2 t))) (u t) =
          L * κ₂ ^ 2 / 2 + C₁ ^ 2 / 2 +
            ∑' n : ℕ, (1 / 2 : ℝ) * B (n + 1) ^ 2 * detachedFreq L κ₁ (n + 1) ^ 2) := by
  obtain ⟨B, ψ, C₀, C₁, hB, hC₀, hC₁, hinit, htraj, hE⟩ :=
    h.detached_spectral_decomposition_from hκ₁ le_rfl hdet
  refine ⟨B, ψ, C₀, C₁, hB, ?_, ?_, fun t ht ↦ ?_, ?_⟩
  · have hs := (FourierSeries.intervalCosineBasis hL).hasSum_repr (TauCeti.Wkp.value 2 v₀)
    have hs1 := (hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦
      (FourierSeries.intervalCosineBasis hL).repr (TauCeti.Wkp.value 2 v₀) n •
        FourierSeries.intervalCosineBasis hL n)).mpr hs
    simp only [Finset.sum_range_one] at hs1
    rw [FourierSeries.intervalCosineBasis_apply, ← h.modeCoeff_zero_eq 0, ← hC₀] at hs1
    refine hs1.congr_fun fun n ↦ ?_
    rw [← h.modeCoeff_zero_eq (n + 1), ← (hinit (n + 1) n.succ_pos).1,
      FourierSeries.intervalCosineBasis_apply]
  · have hs := (FourierSeries.intervalCosineBasis hL).hasSum_repr v₁
    have hs1 := (hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦
      (FourierSeries.intervalCosineBasis hL).repr v₁ n • FourierSeries.intervalCosineBasis hL
          n)).mpr hs
    simp only [Finset.sum_range_one] at hs1
    rw [FourierSeries.intervalCosineBasis_apply, ← modeVelocity_zero L κ₁ hL v₁ u h_u 0,
        ← hC₁] at hs1
    refine hs1.congr_fun fun n ↦ ?_
    rw [← modeVelocity_zero L κ₁ hL v₁ u h_u (n + 1), ← (hinit (n + 1) n.succ_pos).2,
      FourierSeries.intervalCosineBasis_apply]
  · obtain ⟨h0, _, hn⟩ := htraj t ht
    simp only [sub_zero] at h0 hn
    exact ⟨h0, fun n hnp ↦ (hn n hnp).1⟩
  · filter_upwards [hE] with t ht
    rw [ht.tsum_eq]
    ring

end DetachedRegime

end Papers.arxiv_2011_05246

end
