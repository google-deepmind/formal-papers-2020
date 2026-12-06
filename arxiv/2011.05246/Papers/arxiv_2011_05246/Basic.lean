/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fourier.IntervalCosine
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Nonlinear Adhesive Beam Equation: Core Formulation and Spectral Energy

This module formalizes the foundational mathematical setup of the fourth-order Bernoulli--Navier
beam equation with elastic-breakable substrate adhesion on `(0, L)` (`L > 0`):

`u_{tt} + κ₁² u_{xxxx} + ∂Φ'(u) ∋ 0`, with homogeneous Neumann BCs `u_x = u_{xxx} = 0`
at `x = 0, L` and initial data `(v₀, v₁) ∈ H²(0, L) × L²(0, L)`.

It supplies:
1. The elastic-breakable potential `Φ`, its regular derivative `Φ'`, the Filippov subdifferential
   `∂Φ'(u)` capturing the jump discontinuity at `|u| = 1`, and modal frequencies `ωₙ` (`attached`)
   and `νₙ` (`detached`).
2. The beam energy functional `E[u](t)`, initial energy `E[u](0)`, Parseval spectral energy
   identities under homogeneous Neumann boundary conditions, and canonical constant `L²`/`H²`
   builders (`constLp`, `constWkp`).
3. The dissipative weak-solution predicate (`IsDissipativeSolution`), joint `C¹([0, ∞) × [0, L])`
   regularity (`IsC1BeamReg`) with continuous time derivative extraction, and energy preservation
   (`IsEnergyPreserving`), together with `_def` / `_iff` and projection APIs.

## Main declarations

* `Papers.arxiv_2011_05246.phiPotential`, `Papers.arxiv_2011_05246.phiDeriv`,
  `Papers.arxiv_2011_05246.InFilippovSubdiffPhiPrime`,
  `Papers.arxiv_2011_05246.attachedFreq`, `Papers.arxiv_2011_05246.detachedFreq`.
* `Papers.arxiv_2011_05246.constLp`, `Papers.arxiv_2011_05246.constWkp`,
  `Papers.arxiv_2011_05246.beamEnergy`,
  `Papers.arxiv_2011_05246.beamInitialEnergy`,
  `Papers.arxiv_2011_05246.hasSum_kinetic_plus_bending`,
  `Papers.arxiv_2011_05246.hasSum_beamEnergy_attached`,
  `Papers.arxiv_2011_05246.beamEnergy_eq_tsum_detached`,
  `Papers.arxiv_2011_05246.beamInitialEnergy_const`.
* `Papers.arxiv_2011_05246.IsDissipativeSolution`, `Papers.arxiv_2011_05246.IsC1BeamReg`,
  `Papers.arxiv_2011_05246.IsC1BeamReg.exists_continuousOn_timeDeriv`,
  `Papers.arxiv_2011_05246.IsEnergyPreserving`.

## Source correspondence

In `Scale_coupling-fin.tex`:
* `\label{eq:equation}`, `\label{ass:init}`: domain, Neumann boundary conditions, and `H² × L²`
  initial data on `(0, L)`.
* `\label{eq:Phi}`, `\label{eq:Phi'}`: `Papers.arxiv_2011_05246.phiPotential`,
  `Papers.arxiv_2011_05246.phiDeriv`,
  `Papers.arxiv_2011_05246.InFilippovSubdiffPhiPrime`.
* `\label{en}`: `Papers.arxiv_2011_05246.beamEnergy`,
  `Papers.arxiv_2011_05246.beamInitialEnergy`.
* `\label{def:sol}`, `\label{eq:energydissip}`:
  `Papers.arxiv_2011_05246.IsDissipativeSolution` (recording the right-hand potential integrand of
  `\label{eq:energydissip}` with initial datum `v₀`).
* `\label{ass:iii}`, `\label{ass:iv}`: `Papers.arxiv_2011_05246.IsC1BeamReg`,
  `Papers.arxiv_2011_05246.IsEnergyPreserving`.
-/

public section

noncomputable section

namespace Papers.arxiv_2011_05246

open MeasureTheory Set Filter intervalIntegral
open scoped Real Interval RealInnerProductSpace ContDiff

section PotentialAndFreq

/-- Elastic-breakable adhesive potential `Φ(u) = κ₂² u² / 2` for `|u| ≤ 1`,
`κ₂² / 2` for `|u| > 1`. -/
def phiPotential (κ₂ u : ℝ) : ℝ :=
  if |u| ≤ 1 then κ₂ ^ 2 * u ^ 2 / 2 else κ₂ ^ 2 / 2

/-- Definitional formula for `Papers.arxiv_2011_05246.phiPotential`. -/
theorem phiPotential_def (κ₂ u : ℝ) :
    phiPotential κ₂ u = if |u| ≤ 1 then κ₂ ^ 2 * u ^ 2 / 2 else κ₂ ^ 2 / 2 := (rfl)

@[simp, grind =]
theorem phiPotential_of_abs_le {κ₂ u : ℝ} (hu : |u| ≤ 1) :
    phiPotential κ₂ u = κ₂ ^ 2 * u ^ 2 / 2 := by
  simp [phiPotential_def, hu]

@[simp, grind =]
theorem phiPotential_of_one_lt_abs {κ₂ u : ℝ} (hu : 1 < |u|) :
    phiPotential κ₂ u = κ₂ ^ 2 / 2 := by
  simp [phiPotential_def, not_le.mpr hu]

/-- Nonnegativity of `phiPotential`. -/
theorem phiPotential_nonneg (κ₂ u : ℝ) : 0 ≤ phiPotential κ₂ u := by
  rw [phiPotential_def]
  split_ifs <;> positivity

/-- Upper bound `phiPotential κ₂ u ≤ κ₂ ^ 2 / 2` for every `u : ℝ`. -/
theorem phiPotential_le (κ₂ u : ℝ) : phiPotential κ₂ u ≤ κ₂ ^ 2 / 2 := by
  rw [phiPotential_def]
  split_ifs with h
  · have hsq : u ^ 2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg u]
    nlinarith [sq_nonneg κ₂]
  · exact le_rfl

/-- Continuity of `u ↦ phiPotential κ₂ u` on `ℝ`. -/
theorem continuous_phiPotential (κ₂ : ℝ) : Continuous (phiPotential κ₂) := by
  have hfn : phiPotential κ₂ = fun u ↦ κ₂ ^ 2 * (min |u| 1) ^ 2 / 2 := by
    ext u
    rw [phiPotential_def]
    split_ifs with h
    · rw [min_eq_left h, sq_abs]
    · rw [min_eq_right (not_le.mp h).le, one_pow, mul_one]
  rw [hfn]
  fun_prop

/-- Regular derivative `Φ'(u) = κ₂² u` for `|u| < 1` and `0` otherwise. -/
def phiDeriv (κ₂ u : ℝ) : ℝ :=
  if |u| < 1 then κ₂ ^ 2 * u else 0

/-- Definitional formula for `Papers.arxiv_2011_05246.phiDeriv`. -/
theorem phiDeriv_def (κ₂ u : ℝ) :
    phiDeriv κ₂ u = if |u| < 1 then κ₂ ^ 2 * u else 0 := (rfl)

@[simp, grind =]
theorem phiDeriv_of_abs_lt {κ₂ u : ℝ} (hu : |u| < 1) :
    phiDeriv κ₂ u = κ₂ ^ 2 * u := by
  simp [phiDeriv_def, hu]

@[simp, grind =]
theorem phiDeriv_of_one_lt_abs {κ₂ u : ℝ} (hu : 1 < |u|) :
    phiDeriv κ₂ u = 0 := by
  simp [phiDeriv_def, not_lt.mpr hu.le]

/-- Filippov subdifferential `h ∈ ∂Φ'(u)`: single-valued `κ₂² u` for `|u| < 1`, `0` for `|u| > 1`,
`[0, κ₂²]` at `u = 1`, and `[-κ₂², 0]` at `u = -1`. -/
def InFilippovSubdiffPhiPrime (κ₂ u h : ℝ) : Prop :=
  if |u| < 1 then h = κ₂ ^ 2 * u
  else if 1 < |u| then h = 0
  else if u = 1 then h ∈ Set.Icc 0 (κ₂ ^ 2)
  else h ∈ Set.Icc (-(κ₂ ^ 2)) 0

/-- Definitional formula for `Papers.arxiv_2011_05246.InFilippovSubdiffPhiPrime`. -/
theorem inFilippovSubdiffPhiPrime_def (κ₂ u h : ℝ) :
    InFilippovSubdiffPhiPrime κ₂ u h =
      (if |u| < 1 then h = κ₂ ^ 2 * u
      else if 1 < |u| then h = 0
      else if u = 1 then h ∈ Set.Icc 0 (κ₂ ^ 2)
      else h ∈ Set.Icc (-(κ₂ ^ 2)) 0) := (rfl)

@[simp, grind =]
theorem inFilippovSubdiffPhiPrime_iff (κ₂ u h : ℝ) :
    InFilippovSubdiffPhiPrime κ₂ u h ↔
      if |u| < 1 then h = κ₂ ^ 2 * u
      else if 1 < |u| then h = 0
      else if u = 1 then h ∈ Set.Icc 0 (κ₂ ^ 2)
      else h ∈ Set.Icc (-(κ₂ ^ 2)) 0 := Iff.rfl

/-- Evaluation of `InFilippovSubdiffPhiPrime` in the attached regime `|u| < 1`. -/
theorem inFilippovSubdiffPhiPrime_of_abs_lt {κ₂ u h : ℝ} (hu : |u| < 1) :
    InFilippovSubdiffPhiPrime κ₂ u h ↔ h = κ₂ ^ 2 * u := by
  simp [hu]

/-- Evaluation of `InFilippovSubdiffPhiPrime` in the detached regime `1 < |u|`. -/
theorem inFilippovSubdiffPhiPrime_of_one_lt_abs {κ₂ u h : ℝ} (hu : 1 < |u|) :
    InFilippovSubdiffPhiPrime κ₂ u h ↔ h = 0 := by
  simp [not_lt.mpr hu.le, hu]

/-- Every Filippov subdifferential selection `h ∈ ∂Φ'(u)` satisfies `|h| ≤ κ₂²`. -/
theorem abs_le_sq_of_inFilippovSubdiffPhiPrime {κ₂ u h : ℝ}
    (hh : InFilippovSubdiffPhiPrime κ₂ u h) : |h| ≤ κ₂ ^ 2 := by
  rw [inFilippovSubdiffPhiPrime_iff] at hh
  split_ifs at hh with h1 h2 h3
  · rw [hh, abs_mul, abs_of_nonneg (sq_nonneg κ₂)]
    exact mul_le_of_le_one_right (sq_nonneg κ₂) h1.le
  · simp [hh, sq_nonneg κ₂]
  · rw [abs_le]
    exact ⟨by linarith [hh.1, sq_nonneg κ₂], hh.2⟩
  · rw [abs_le]
    exact ⟨hh.1, by linarith [hh.2, sq_nonneg κ₂]⟩

/-- Attached modal frequency `ωₙ = √(κ₁² (n π / L)⁴ + κ₂²)`. -/
def attachedFreq (L κ₁ κ₂ : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (κ₁ ^ 2 * FourierSeries.intervalCosineWaveNumber 0 L n ^ 4 + κ₂ ^ 2)

/-- Definitional formula for `Papers.arxiv_2011_05246.attachedFreq`. -/
theorem attachedFreq_def (L κ₁ κ₂ : ℝ) (n : ℕ) :
    attachedFreq L κ₁ κ₂ n =
      Real.sqrt (κ₁ ^ 2 * FourierSeries.intervalCosineWaveNumber 0 L n ^ 4 + κ₂ ^ 2) := (rfl)

/-- Squared attached modal frequency identity `ωₙ² = κ₁² λₙ⁴ + κ₂²`. -/
theorem attachedFreq_sq (L κ₁ κ₂ : ℝ) (n : ℕ) :
    attachedFreq L κ₁ κ₂ n ^ 2 =
      κ₁ ^ 2 * FourierSeries.intervalCosineWaveNumber 0 L n ^ 4 + κ₂ ^ 2 := by
  rw [attachedFreq_def, Real.sq_sqrt (by positivity)]

@[simp, grind =]
theorem attachedFreq_zero (L κ₁ κ₂ : ℝ) : attachedFreq L κ₁ κ₂ 0 = |κ₂| := by
  simp [attachedFreq_def, Real.sqrt_sq_eq_abs]

/-- Nonnegativity of `attachedFreq`. -/
theorem attachedFreq_nonneg (L κ₁ κ₂ : ℝ) (n : ℕ) : 0 ≤ attachedFreq L κ₁ κ₂ n :=
  Real.sqrt_nonneg _

/-- Strict positivity of `attachedFreq` when `κ₁ ≠ 0` and `0 < n`. -/
theorem attachedFreq_pos_of_pos {L κ₁ κ₂ : ℝ} (hL : 0 < L) (hκ₁ : κ₁ ≠ 0) {n : ℕ} (hn : 0 < n) :
    0 < attachedFreq L κ₁ κ₂ n := by
  rw [attachedFreq_def]
  have hlam : 0 < FourierSeries.intervalCosineWaveNumber 0 L n :=
    FourierSeries.intervalCosineWaveNumber_pos hL hn
  exact Real.sqrt_pos.mpr (by positivity)

/-- Detached modal frequency `νₙ = |κ₁| (n π / L)²`. -/
def detachedFreq (L κ₁ : ℝ) (n : ℕ) : ℝ :=
  |κ₁| * FourierSeries.intervalCosineWaveNumber 0 L n ^ 2

/-- Definitional formula for `Papers.arxiv_2011_05246.detachedFreq`. -/
theorem detachedFreq_def (L κ₁ : ℝ) (n : ℕ) :
    detachedFreq L κ₁ n = |κ₁| * FourierSeries.intervalCosineWaveNumber 0 L n ^ 2 := (rfl)

/-- Squared detached modal frequency identity `νₙ² = κ₁² λₙ⁴`. -/
theorem detachedFreq_sq (L κ₁ : ℝ) (n : ℕ) :
    detachedFreq L κ₁ n ^ 2 = κ₁ ^ 2 * FourierSeries.intervalCosineWaveNumber 0 L n ^ 4 := by
  rw [detachedFreq_def, mul_pow, sq_abs]
  ring

@[simp, grind =]
theorem detachedFreq_zero (L κ₁ : ℝ) : detachedFreq L κ₁ 0 = 0 := by
  simp [detachedFreq_def]

/-- Nonnegativity of `detachedFreq`. -/
theorem detachedFreq_nonneg (L κ₁ : ℝ) (n : ℕ) : 0 ≤ detachedFreq L κ₁ n := by
  rw [detachedFreq_def]
  positivity

/-- Strict positivity of `detachedFreq` when `0 < L`, `κ₁ ≠ 0`, and `0 < n`. -/
theorem detachedFreq_pos {L κ₁ : ℝ} (hL : 0 < L) (hκ₁ : κ₁ ≠ 0) {n : ℕ} (hn : 0 < n) :
    0 < detachedFreq L κ₁ n := by
  rw [detachedFreq_def]
  have hlam : 0 < FourierSeries.intervalCosineWaveNumber 0 L n :=
    FourierSeries.intervalCosineWaveNumber_pos hL hn
  positivity

end PotentialAndFreq

section EnergyAndConstBuilders

private lemma memLp_const_Ioo (L c : ℝ) :
    MemLp (fun _ : ℝ ↦ c) 2 (volume.restrict (Ioo (0 : ℝ) L)) :=
  (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ c) (Icc 0 L)).memLp_restrict_of_subset_isCompact
    isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2

/-- Constant function `x ↦ c` as an element of `L²(0, L)`. -/
def constLp (L c : ℝ) : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L)) :=
  (memLp_const_Ioo L c).toLp (fun _ ↦ c)

/-- Almost-everywhere evaluation of `constLp L c` on `(0, L)`. -/
theorem coeFn_constLp (L c : ℝ) :
    (constLp L c : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) L)] fun _ ↦ c :=
  (memLp_const_Ioo L c).coeFn_toLp

/-- Scalar homogeneity `constLp L c = c • constLp L 1`. -/
theorem constLp_eq_smul (L c : ℝ) : constLp L c = c • constLp L 1 := by
  apply Lp.ext
  filter_upwards [coeFn_constLp L c, Lp.coeFn_smul c (constLp L 1), coeFn_constLp L 1]
    with x hc hs h1
  rw [hc, hs, Pi.smul_apply, h1, smul_eq_mul, mul_one]

/-- Fourier cosine coordinates of the constant `L²(0, L)` function `constLp L c`. -/
theorem intervalCosineBasis_repr_constLp {L : ℝ} (hL : 0 < L) (c : ℝ) (n : ℕ) :
    (FourierSeries.intervalCosineBasis hL).repr (constLp L c) n =
      if n = 0 then c * Real.sqrt L else 0 := by
  simpa [constLp, sub_zero] using
    FourierSeries.intervalCosineBasis_repr_const hL c (memLp_const_Ioo L c) n

private def constW1p (L c : ℝ) : TauCeti.W1p volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 :=
  TauCeti.W1p.mk (constLp L c) 0 <| by
    refine TauCeti.hasWeakFDerivOn_iff.2 fun v ↦ ?_
    have hc : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩
        (fun _ : ℝ ↦ c) 0 v := TauCeti.hasWeakLineDerivOn_const c
    refine (hc.congr_ae (coeFn_constLp L c).symm).congr_ae_deriv ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))] with x hx
    rw [hx, Pi.zero_apply, map_zero, zero_apply]

private lemma constW1p_val (L c : ℝ) :
    TauCeti.W1p.value (constW1p L c) = constLp L c :=
  TauCeti.W1p.value_mk _ _ _

private lemma constW1p_grad (L c : ℝ) :
    TauCeti.W1p.gradient (constW1p L c) = 0 :=
  TauCeti.W1p.gradient_mk _ _ _

private lemma constWkp_hasWeakFDeriv (L c : ℝ) :
    TauCeti.HasWeakFDerivOn volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩
      (TauCeti.Wkp.iteratedGradient 0
        (constW1p L c : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 1))
      (0 : Lp (ℝ →L[ℝ] ℝ) 2 (volume.restrict (Ioo (0 : ℝ) L))) := by
  have h0 := TauCeti.Wkp.iteratedGradient_zero
    (constW1p L c : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 1)
  rw [h0, constW1p_grad]
  refine ((TauCeti.hasWeakFDerivOn_zero).congr_ae
    (Lp.coeFn_zero (E := ℝ) 2 _).symm).congr_ae_deriv ?_
  filter_upwards [Lp.coeFn_zero (E := ℝ →L[ℝ] ℝ) 2 (volume.restrict (Ioo (0 : ℝ) L))] with x hx
  rw [hx]

/-- Constant function `x ↦ c` as an element of `H²(0, L)`. -/
def constWkp (L c : ℝ) : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2 :=
  TauCeti.Wkp.mk 0 (constW1p L c : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 1)
    (0 : Lp (ℝ →L[ℝ] ℝ) 2 (volume.restrict (Ioo (0 : ℝ) L))) (constWkp_hasWeakFDeriv L c)

/-- The `L²(0, L)` value of `constWkp L c` is `constLp L c`. -/
@[simp, grind =]
theorem value_constWkp (L c : ℝ) :
    TauCeti.Wkp.value 2 (constWkp L c) = constLp L c := by
  have h1 := TauCeti.Wkp.value_mk 0
    (constW1p L c : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 1)
    (0 : Lp (ℝ →L[ℝ] ℝ) 2 (volume.restrict (Ioo (0 : ℝ) L)))
    (constWkp_hasWeakFDeriv L c)
  have h2 := TauCeti.Wkp.value_one (constW1p L c)
  rw [constWkp, h1, h2, constW1p_val]

/-- Scalar homogeneity `constWkp L c = c • constWkp L 1`. -/
theorem constWkp_eq_smul (L c : ℝ) : constWkp L c = c • constWkp L 1 := by
  apply TauCeti.Wkp.ext 2
  rw [value_constWkp, ← TauCeti.Wkp.valueL_apply, map_smul, TauCeti.Wkp.valueL_apply,
    value_constWkp, constLp_eq_smul]

/-- The weak second derivative `u''` of `constWkp L c` vanishes in `L²(0, L)`. -/
theorem gradient_derivW1pL_constWkp (L c : ℝ) :
    TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (constWkp L c)) = 0 := by
  apply Lp.ext
  have hae := TauCeti.Wkp.gradient_derivW1pL_ae (a := 0) (b := L) (p := 2) (constWkp L c)
  have h0 : TauCeti.Wkp.iteratedGradient 1 (constWkp L c) = 0 :=
    TauCeti.Wkp.iteratedGradient_mk 0
      (constW1p L c : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 1)
      (0 : Lp (ℝ →L[ℝ] ℝ) 2 (volume.restrict (Ioo (0 : ℝ) L)))
      (constWkp_hasWeakFDeriv L c)
  have hzero : (fun x ↦ TauCeti.Wkp.iteratedGradient 1 (constWkp L c) x 1) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) L)] (0 : ℝ → ℝ) := by
    filter_upwards [Lp.coeFn_zero (E := ℝ →L[ℝ] ℝ) 2 (volume.restrict (Ioo (0 : ℝ) L))]
      with x hx
    rw [h0, hx]
    rfl
  exact hae.trans (hzero.trans (Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))).symm)

/-- The derivative trace representative of `constWkp L c` vanishes identically on `[0, L]`. -/
theorem derivIntervalRepresentativeL_constWkp {L : ℝ} (hL : 0 < L) (c : ℝ)
    (x : Icc (0 : ℝ) L) :
    TauCeti.Wkp.derivIntervalRepresentativeL hL (constWkp L c) x = 0 := by
  have heq : TauCeti.Wkp.derivIntervalRepresentativeL hL (constWkp L c) =
      ContinuousMap.const (Icc 0 L) 0 := by
    rw [TauCeti.Wkp.derivIntervalRepresentativeL_def,
      TauCeti.W1p.intervalRepresentativeL_eq_iff hL, TauCeti.Wkp.value_derivW1pL]
    have hlow := TauCeti.Wkp.lowerOrder_mk 0
      (constW1p L c : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 1)
      (0 : Lp (ℝ →L[ℝ] ℝ) 2 (volume.restrict (Ioo (0 : ℝ) L)))
      (constWkp_hasWeakFDeriv L c)
    have hgrad : TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (constWkp L c)) = 0 := by
      rw [constWkp, hlow, constW1p_grad]
    rw [hgrad]
    exact Lp.coeFn_zero ℝ 2 _
  rw [heq]
  rfl

/-- Instantaneous beam energy `∫₀ᴸ ((u_t² + κ₁² u_{xx}²) / 2 + Φ(u)) dx`. -/
def beamEnergy (L κ₁ κ₂ : ℝ) (ut uxx : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L)))
    (u : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, ((ut x ^ 2 + κ₁ ^ 2 * uxx x ^ 2) / 2 + phiPotential κ₂ (u x))

/-- Definitional formula for `Papers.arxiv_2011_05246.beamEnergy`. -/
theorem beamEnergy_def (L κ₁ κ₂ : ℝ) (ut uxx : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L)))
    (u : ℝ → ℝ) :
    beamEnergy L κ₁ κ₂ ut uxx u =
      ∫ x in (0 : ℝ)..L, ((ut x ^ 2 + κ₁ ^ 2 * uxx x ^ 2) / 2 + phiPotential κ₂ (u x)) := (rfl)

/-- Initial beam energy `E[u](0)` computed from initial data `(v₀, v₁) ∈ H²(0, L) × L²(0, L)`. -/
def beamInitialEnergy (L κ₁ κ₂ : ℝ)
    (v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2)
    (v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))) : ℝ :=
  beamEnergy L κ₁ κ₂ v₁ (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 v₀))
    (TauCeti.Wkp.value 2 v₀)

/-- Definitional formula for `Papers.arxiv_2011_05246.beamInitialEnergy`. -/
theorem beamInitialEnergy_def (L κ₁ κ₂ : ℝ)
    (v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2)
    (v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))) :
    beamInitialEnergy L κ₁ κ₂ v₀ v₁ =
      beamEnergy L κ₁ κ₂ v₁ (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 v₀))
        (TauCeti.Wkp.value 2 v₀) := (rfl)

private lemma intervalIntegral_congr_ae_Ioo {L : ℝ} (hL : 0 < L) {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Ioo (0 : ℝ) L)] g) :
    ∫ x in (0 : ℝ)..L, f x = ∫ x in (0 : ℝ)..L, g x := by
  rw [intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae h

private lemma intervalIntegrable_sq_of_memLp {L : ℝ} (hL : 0 < L)
    (f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))) :
    IntervalIntegrable (fun x ↦ f x ^ 2) volume 0 L :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).mpr (Lp.memLp f).integrable_sq

/-- Splitting `beamEnergy` into kinetic, bending, and adhesive potential integrals when
`phiPotential κ₂ ∘ u` is interval integrable on `[0, L]`. -/
theorem beamEnergy_eq_split {L κ₁ κ₂ : ℝ} (hL : 0 < L)
    (ut uxx : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))) {u : ℝ → ℝ}
    (hphi : IntervalIntegrable (fun x ↦ phiPotential κ₂ (u x)) volume 0 L) :
    beamEnergy L κ₁ κ₂ ut uxx u =
      ((∫ x in (0 : ℝ)..L, ut x ^ 2) + κ₁ ^ 2 * ∫ x in (0 : ℝ)..L, uxx x ^ 2) / 2 +
        ∫ x in (0 : ℝ)..L, phiPotential κ₂ (u x) := by
  have hut : IntervalIntegrable (fun x ↦ ut x ^ 2) volume 0 L :=
    intervalIntegrable_sq_of_memLp hL ut
  have huxx : IntervalIntegrable (fun x ↦ uxx x ^ 2) volume 0 L :=
    intervalIntegrable_sq_of_memLp hL uxx
  have hkin : IntervalIntegrable (fun x ↦ (ut x ^ 2 + κ₁ ^ 2 * uxx x ^ 2) / 2) volume 0 L :=
    (hut.add (huxx.const_mul (κ₁ ^ 2))).div_const 2
  rw [beamEnergy_def, intervalIntegral.integral_add hkin hphi,
    intervalIntegral.integral_div, intervalIntegral.integral_add hut (huxx.const_mul _),
    intervalIntegral.integral_const_mul]

/-- Exact spectral Parseval `HasSum` for `(1/2) ∫ (u_t² + κ₁² u_{xx}²)` under homogeneous Neumann
boundary conditions `u'(0) = u'(L) = 0`. -/
theorem hasSum_kinetic_plus_bending {L κ₁ : ℝ} (hL : 0 < L)
    (uH2 : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2)
    (ha : TauCeti.Wkp.derivIntervalRepresentativeL hL uH2 ⟨0, left_mem_Icc.2 hL.le⟩ = 0)
    (hb : TauCeti.Wkp.derivIntervalRepresentativeL hL uH2 ⟨L, right_mem_Icc.2 hL.le⟩ = 0)
    (ut : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))) :
    HasSum (fun n ↦
        ((FourierSeries.intervalCosineBasis hL).repr ut n ^ 2 +
          κ₁ ^ 2 * FourierSeries.intervalCosineWaveNumber 0 L n ^ 4 *
            (FourierSeries.intervalCosineBasis hL).repr (TauCeti.Wkp.value 2 uH2) n ^ 2) / 2)
      (((∫ x in (0 : ℝ)..L, ut x ^ 2) +
        κ₁ ^ 2 * ∫ x in (0 : ℝ)..L,
          TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 uH2) x ^ 2) / 2) := by
  have hs1 := FourierSeries.hasSum_intervalCosineBasis_repr_sq hL ut
  have hs2 := FourierSeries.hasSum_waveNumber_four_mul_repr_sq_of_neumann hL uH2 ha hb
  have hint2 : ∫ x in (0 : ℝ)..L, TauCeti.Wkp.iteratedGradient 1 uH2 x 1 ^ 2 =
      ∫ x in (0 : ℝ)..L, TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 uH2) x ^ 2 := by
    refine intervalIntegral_congr_ae_Ioo hL ?_
    filter_upwards [TauCeti.Wkp.gradient_derivW1pL_ae uH2] with x hx
    rw [hx]
  rw [hint2] at hs2
  have hcomb := (hs1.add (hs2.mul_left (κ₁ ^ 2))).div_const 2
  refine hcomb.congr_fun fun n ↦ ?_
  dsimp only
  ring

/-- Spectral `HasSum` energy identity in the attached regime `|u(x)| ≤ 1` on `(0, L)`:
`E[u] = ∑_{n=0}^∞ (⟪u_t, eₙ⟫² + ωₙ² ⟪u, eₙ⟫²) / 2`. -/
theorem hasSum_beamEnergy_attached {L κ₁ κ₂ : ℝ} (hL : 0 < L)
    (uH2 : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2)
    (ha : TauCeti.Wkp.derivIntervalRepresentativeL hL uH2 ⟨0, left_mem_Icc.2 hL.le⟩ = 0)
    (hb : TauCeti.Wkp.derivIntervalRepresentativeL hL uH2 ⟨L, right_mem_Icc.2 hL.le⟩ = 0)
    (ut : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))) {u : ℝ → ℝ}
    (hcont : ContinuousOn u (Icc 0 L))
    (hae : (TauCeti.Wkp.value 2 uH2 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) L)] u)
    (hatt : ∀ x ∈ Ioo (0 : ℝ) L, |u x| ≤ 1) :
    HasSum (fun n ↦
        ((FourierSeries.intervalCosineBasis hL).repr ut n ^ 2 +
          attachedFreq L κ₁ κ₂ n ^ 2 *
            (FourierSeries.intervalCosineBasis hL).repr (TauCeti.Wkp.value 2 uH2) n ^ 2) / 2)
      (beamEnergy L κ₁ κ₂ ut (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 uH2)) u) := by
  have hphi_int : IntervalIntegrable (fun x ↦ phiPotential κ₂ (u x)) volume 0 L :=
    ((continuous_phiPotential κ₂).comp_continuousOn hcont).intervalIntegrable_of_Icc hL.le
  have hphi_eq : ∫ x in (0 : ℝ)..L, phiPotential κ₂ (u x) =
      κ₂ ^ 2 * (∫ x in (0 : ℝ)..L, TauCeti.Wkp.value 2 uH2 x ^ 2) / 2 := by
    have hae_phi : (fun x ↦ phiPotential κ₂ (u x)) =ᵐ[volume.restrict (Ioo (0 : ℝ) L)]
        fun x ↦ κ₂ ^ 2 * TauCeti.Wkp.value 2 uH2 x ^ 2 / 2 := by
      filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with x hx hxI
      rw [phiPotential_of_abs_le (hatt x hxI), hx]
    rw [intervalIntegral_congr_ae_Ioo hL hae_phi, intervalIntegral.integral_div,
      intervalIntegral.integral_const_mul]
  have hs_kb := hasSum_kinetic_plus_bending (κ₁ := κ₁) hL uH2 ha hb ut
  have hs_phi :=
    ((FourierSeries.hasSum_intervalCosineBasis_repr_sq hL (TauCeti.Wkp.value 2 uH2)).mul_left
      (κ₂ ^ 2)).div_const 2
  rw [← hphi_eq] at hs_phi
  have hsum := hs_kb.add hs_phi
  rw [← beamEnergy_eq_split hL ut (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 uH2)) hphi_int]
    at hsum
  refine hsum.congr_fun fun n ↦ ?_
  dsimp only
  rw [attachedFreq_sq]
  ring

/-- Spectral energy identity in the detached regime `|u(x)| > 1` on `(0, L)`:
`E[u] = L κ₂² / 2 + ⟪u_t, e₀⟫² / 2 + ∑'_{n=0}^∞ (⟪u_t, e_{n+1}⟫² + ν_{n+1}² ⟪u, e_{n+1}⟫²) / 2`,
with `HasSum` convergence of the non-zero-mode energy series. -/
theorem beamEnergy_eq_tsum_detached {L κ₁ κ₂ : ℝ} (hL : 0 < L)
    (uH2 : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2)
    (ha : TauCeti.Wkp.derivIntervalRepresentativeL hL uH2 ⟨0, left_mem_Icc.2 hL.le⟩ = 0)
    (hb : TauCeti.Wkp.derivIntervalRepresentativeL hL uH2 ⟨L, right_mem_Icc.2 hL.le⟩ = 0)
    (ut : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))) {u : ℝ → ℝ}
    (hcont : ContinuousOn u (Icc 0 L))
    (hdet : ∀ x ∈ Ioo (0 : ℝ) L, 1 < |u x|) :
    HasSum (fun n : ℕ ↦ ((FourierSeries.intervalCosineBasis hL).repr ut (n + 1) ^ 2 +
        detachedFreq L κ₁ (n + 1) ^ 2 *
          (FourierSeries.intervalCosineBasis hL).repr (TauCeti.Wkp.value 2 uH2) (n + 1) ^ 2) / 2)
      (beamEnergy L κ₁ κ₂ ut (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 uH2)) u -
        (L * κ₂ ^ 2 / 2 + (FourierSeries.intervalCosineBasis hL).repr ut 0 ^ 2 / 2)) ∧
    beamEnergy L κ₁ κ₂ ut (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 uH2)) u =
      L * κ₂ ^ 2 / 2 + (FourierSeries.intervalCosineBasis hL).repr ut 0 ^ 2 / 2 +
        ∑' n : ℕ, ((FourierSeries.intervalCosineBasis hL).repr ut (n + 1) ^ 2 +
          detachedFreq L κ₁ (n + 1) ^ 2 *
            (FourierSeries.intervalCosineBasis hL).repr (TauCeti.Wkp.value 2 uH2) (n +
                1) ^ 2) / 2 := by
  have hphi_int : IntervalIntegrable (fun x ↦ phiPotential κ₂ (u x)) volume 0 L :=
    ((continuous_phiPotential κ₂).comp_continuousOn hcont).intervalIntegrable_of_Icc hL.le
  have hphi_eq : ∫ x in (0 : ℝ)..L, phiPotential κ₂ (u x) = L * κ₂ ^ 2 / 2 := by
    have hae_phi : (fun x ↦ phiPotential κ₂ (u x)) =ᵐ[volume.restrict (Ioo (0 : ℝ) L)]
        fun _ ↦ κ₂ ^ 2 / 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hxI
      exact phiPotential_of_one_lt_abs (hdet x hxI)
    rw [intervalIntegral_congr_ae_Ioo hL hae_phi, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul]
    ring
  have hs_kb := hasSum_kinetic_plus_bending (κ₁ := κ₁) hL uH2 ha hb ut
  have hs_det : HasSum (fun n ↦
      ((FourierSeries.intervalCosineBasis hL).repr ut n ^ 2 +
        detachedFreq L κ₁ n ^ 2 *
          (FourierSeries.intervalCosineBasis hL).repr (TauCeti.Wkp.value 2 uH2) n ^ 2) / 2)
      (((∫ x in (0 : ℝ)..L, ut x ^ 2) +
        κ₁ ^ 2 * ∫ x in (0 : ℝ)..L,
          TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 uH2) x ^ 2) / 2) := by
    refine hs_kb.congr_fun fun n ↦ ?_
    dsimp only
    rw [detachedFreq_sq]
  have hs_shift := (hasSum_nat_add_iff' 1).mpr hs_det
  simp only [Finset.sum_range_one, detachedFreq_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_mul, add_zero] at hs_shift
  have hsplit : (((∫ x in (0 : ℝ)..L, ut x ^ 2) +
        κ₁ ^ 2 * ∫ x in (0 : ℝ)..L,
          TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 uH2) x ^ 2) / 2) -
      (FourierSeries.intervalCosineBasis hL).repr ut 0 ^ 2 / 2 =
      beamEnergy L κ₁ κ₂ ut (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 uH2)) u -
        (L * κ₂ ^ 2 / 2 + (FourierSeries.intervalCosineBasis hL).repr ut 0 ^ 2 / 2) := by
    rw [beamEnergy_eq_split hL ut (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 uH2)) hphi_int,
      hphi_eq]
    ring
  rw [hsplit] at hs_shift
  exact ⟨hs_shift, by rw [hs_shift.tsum_eq]; ring⟩

/-- Initial energy `beamInitialEnergy` for spatially constant initial data `(c₀, c₁)`. -/
theorem beamInitialEnergy_const {L κ₁ κ₂ c₀ c₁ : ℝ} (hL : 0 < L)
    {v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
    {v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
    (hv₀ : (TauCeti.Wkp.value 2 v₀ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) L)] fun _ ↦ c₀)
    (hv₁ : (v₁ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) L)] fun _ ↦ c₁) :
    beamInitialEnergy L κ₁ κ₂ v₀ v₁ = L * (c₁ ^ 2 / 2 + phiPotential κ₂ c₀) := by
  have hv₀_eq : v₀ = constWkp L c₀ := by
    apply TauCeti.Wkp.ext 2
    rw [value_constWkp]
    exact Lp.ext (hv₀.trans (coeFn_constLp L c₀).symm)
  rw [beamInitialEnergy_def, hv₀_eq, gradient_derivW1pL_constWkp, value_constWkp, beamEnergy_def]
  have hae : (fun x ↦ ((v₁ x ^ 2 + κ₁ ^ 2 * (0 : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))) x ^ 2) /
      2 + phiPotential κ₂ ((constLp L c₀ : ℝ → ℝ) x))) =ᵐ[volume.restrict (Ioo (0 : ℝ) L)]
      fun _ ↦ c₁ ^ 2 / 2 + phiPotential κ₂ c₀ := by
    filter_upwards [hv₁, coeFn_constLp L c₀,
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))] with x h1 h0 hz
    rw [h1, h0, hz, Pi.zero_apply]
    ring_nf
  rw [intervalIntegral_congr_ae_Ioo hL hae, intervalIntegral.integral_const, sub_zero, smul_eq_mul]

@[simp, grind =]
theorem constLp_zero (L : ℝ) : constLp L 0 = 0 := by
  rw [constLp_eq_smul, zero_smul]

@[simp, grind =]
theorem constWkp_zero (L : ℝ) : constWkp L 0 = 0 := by
  rw [constWkp_eq_smul, zero_smul]

/-- Instantaneous energy `beamEnergy` of a spatially constant state `(c₀, c₁)` on `(0, L)`. -/
theorem beamEnergy_const {L κ₁ κ₂ c₀ c₁ : ℝ} (hL : 0 < L) :
    beamEnergy L κ₁ κ₂ (constLp L c₁)
        (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (constWkp L c₀)))
        (fun _ ↦ c₀) =
      L * (c₁ ^ 2 / 2 + phiPotential κ₂ c₀) := by
  have hconst := beamInitialEnergy_const (κ₁ := κ₁) (κ₂ := κ₂) (v₀ := constWkp L c₀)
    (v₁ := constLp L c₁) hL (by simpa [value_constWkp] using coeFn_constLp L c₀)
    (coeFn_constLp L c₁)
  rw [beamInitialEnergy_def, value_constWkp, beamEnergy_def] at hconst
  rw [← hconst, beamEnergy_def]
  refine intervalIntegral_congr_ae_Ioo hL ?_
  filter_upwards [coeFn_constLp L c₀] with x hx
  rw [hx]

end EnergyAndConstBuilders

section SolutionDefinitions

/-- **Dissipative weak solution of the adhesive beam IBVP:**
For domain length `L > 0`, stiffness parameters `κ₁, κ₂`, and initial data `(v₀, v₁) ∈ H² × L²`,
states that `(u, uH2, u_t, h_u)` satisfies `(i)` continuity of `u` on `[0, ∞) × [0, L]` and a.e.
compatibility with `uH2`, `(ii)` `u_t, u_{xx} ∈ L^∞(0, ∞; L²)` and `uH2 ∈ L^∞(0, T; H²)` for all
`T > 0`, `(iii)` homogeneous Neumann BCs a.e. in `t > 0`, `(iv)` Filippov inclusion `h_u ∈ ∂Φ'(u)`
and the weak PDE formulation against `φ ∈ C_c^\infty(ℝ²)` with `φ_x(·, 0) = φ_x(·, L) = 0`,
and `(v)` energy dissipation `E[u](t) ≤ E[u](0)` for a.e. `t > 0`. -/
def IsDissipativeSolution (L κ₁ κ₂ : ℝ) (hL : 0 < L)
    (v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2)
    (v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L)))
    (u : ℝ → ℝ → ℝ)
    (uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2)
    (u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L)))
    (h_u : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ Icc 0 L) ∧
  (∀ᵐ t ∂(volume.restrict (Ioi 0)),
    (TauCeti.Wkp.value 2 (uH2 t) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)] u t) ∧
  TauCeti.HasWeakLineDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩
    (fun t ↦ TauCeti.Wkp.value 2 (uH2 t)) u_t 1 ∧
  MemLp u_t ⊤ (volume.restrict (Ioi 0)) ∧
  MemLp (fun t ↦ TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (uH2 t))) ⊤
    (volume.restrict (Ioi 0)) ∧
  (∀ T > 0, MemLp uH2 ⊤ (volume.restrict (Ioo 0 T))) ∧
  (∀ᵐ t ∂(volume.restrict (Ioi 0)),
    TauCeti.Wkp.derivIntervalRepresentativeL hL (uH2 t) ⟨0, left_mem_Icc.2 hL.le⟩ = 0 ∧
    TauCeti.Wkp.derivIntervalRepresentativeL hL (uH2 t) ⟨L, right_mem_Icc.2 hL.le⟩ = 0) ∧
  AEStronglyMeasurable (Function.uncurry h_u) (volume.restrict (Ioi 0 ×ˢ Ioo 0 L)) ∧
  (∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) L)),
    InFilippovSubdiffPhiPrime κ₂ (u p.1 p.2) (h_u p.1 p.2)) ∧
  (∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∀ t : ℝ, deriv (fun x ↦ φ (t, x)) 0 = 0 ∧ deriv (fun x ↦ φ (t, x)) L = 0) →
    (∫ t in Ioi (0 : ℝ), ∫ x in (0 : ℝ)..L,
      (u t x * iteratedDeriv 2 (fun s ↦ φ (s, x)) t +
        κ₁ ^ 2 * TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (uH2 t)) x *
          iteratedDeriv 2 (fun y ↦ φ (t, y)) x +
        h_u t x * φ (t, x))) -
      (∫ x in (0 : ℝ)..L, v₁ x * φ (0, x)) +
      (∫ x in (0 : ℝ)..L, TauCeti.Wkp.value 2 v₀ x * deriv (fun s ↦ φ (s, x)) 0) = 0) ∧
  (∀ᵐ t ∂(volume.restrict (Ioi 0)),
    beamEnergy L κ₁ κ₂ (u_t t)
        (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (uH2 t))) (u t) ≤
      beamInitialEnergy L κ₁ κ₂ v₀ v₁)

/-- Definitional formula for `Papers.arxiv_2011_05246.IsDissipativeSolution`. -/
theorem isDissipativeSolution_def (L κ₁ κ₂ : ℝ) (hL : 0 < L)
    (v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2)
    (v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L)))
    (u : ℝ → ℝ → ℝ)
    (uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2)
    (u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L)))
    (h_u : ℝ → ℝ → ℝ) :
    IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u =
      (ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ Icc 0 L) ∧
      (∀ᵐ t ∂(volume.restrict (Ioi 0)),
        (TauCeti.Wkp.value 2 (uH2 t) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)] u t) ∧
      TauCeti.HasWeakLineDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩
        (fun t ↦ TauCeti.Wkp.value 2 (uH2 t)) u_t 1 ∧
      MemLp u_t ⊤ (volume.restrict (Ioi 0)) ∧
      MemLp (fun t ↦ TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (uH2 t))) ⊤
        (volume.restrict (Ioi 0)) ∧
      (∀ T > 0, MemLp uH2 ⊤ (volume.restrict (Ioo 0 T))) ∧
      (∀ᵐ t ∂(volume.restrict (Ioi 0)),
        TauCeti.Wkp.derivIntervalRepresentativeL hL (uH2 t) ⟨0, left_mem_Icc.2 hL.le⟩ = 0 ∧
        TauCeti.Wkp.derivIntervalRepresentativeL hL (uH2 t) ⟨L, right_mem_Icc.2 hL.le⟩ = 0) ∧
      AEStronglyMeasurable (Function.uncurry h_u) (volume.restrict (Ioi 0 ×ˢ Ioo 0 L)) ∧
      (∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) L)),
        InFilippovSubdiffPhiPrime κ₂ (u p.1 p.2) (h_u p.1 p.2)) ∧
      (∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∀ t : ℝ, deriv (fun x ↦ φ (t, x)) 0 = 0 ∧ deriv (fun x ↦ φ (t, x)) L = 0) →
        (∫ t in Ioi (0 : ℝ), ∫ x in (0 : ℝ)..L,
          (u t x * iteratedDeriv 2 (fun s ↦ φ (s, x)) t +
            κ₁ ^ 2 * TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (uH2 t)) x *
              iteratedDeriv 2 (fun y ↦ φ (t, y)) x +
            h_u t x * φ (t, x))) -
          (∫ x in (0 : ℝ)..L, v₁ x * φ (0, x)) +
          (∫ x in (0 : ℝ)..L, TauCeti.Wkp.value 2 v₀ x * deriv (fun s ↦ φ (s, x)) 0) = 0) ∧
      (∀ᵐ t ∂(volume.restrict (Ioi 0)),
        beamEnergy L κ₁ κ₂ (u_t t)
            (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (uH2 t))) (u t) ≤
          beamInitialEnergy L κ₁ κ₂ v₀ v₁)) := (rfl)

/-- Equivalence characterization for `Papers.arxiv_2011_05246.IsDissipativeSolution`. -/
theorem isDissipativeSolution_iff (L κ₁ κ₂ : ℝ) (hL : 0 < L)
    (v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2)
    (v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L)))
    (u : ℝ → ℝ → ℝ)
    (uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2)
    (u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L)))
    (h_u : ℝ → ℝ → ℝ) :
    IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u ↔
      ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ Icc 0 L) ∧
      (∀ᵐ t ∂(volume.restrict (Ioi 0)),
        (TauCeti.Wkp.value 2 (uH2 t) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)] u t) ∧
      TauCeti.HasWeakLineDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩
        (fun t ↦ TauCeti.Wkp.value 2 (uH2 t)) u_t 1 ∧
      MemLp u_t ⊤ (volume.restrict (Ioi 0)) ∧
      MemLp (fun t ↦ TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (uH2 t))) ⊤
        (volume.restrict (Ioi 0)) ∧
      (∀ T > 0, MemLp uH2 ⊤ (volume.restrict (Ioo 0 T))) ∧
      (∀ᵐ t ∂(volume.restrict (Ioi 0)),
        TauCeti.Wkp.derivIntervalRepresentativeL hL (uH2 t) ⟨0, left_mem_Icc.2 hL.le⟩ = 0 ∧
        TauCeti.Wkp.derivIntervalRepresentativeL hL (uH2 t) ⟨L, right_mem_Icc.2 hL.le⟩ = 0) ∧
      AEStronglyMeasurable (Function.uncurry h_u) (volume.restrict (Ioi 0 ×ˢ Ioo 0 L)) ∧
      (∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) L)),
        InFilippovSubdiffPhiPrime κ₂ (u p.1 p.2) (h_u p.1 p.2)) ∧
      (∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∀ t : ℝ, deriv (fun x ↦ φ (t, x)) 0 = 0 ∧ deriv (fun x ↦ φ (t, x)) L = 0) →
        (∫ t in Ioi (0 : ℝ), ∫ x in (0 : ℝ)..L,
          (u t x * iteratedDeriv 2 (fun s ↦ φ (s, x)) t +
            κ₁ ^ 2 * TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (uH2 t)) x *
              iteratedDeriv 2 (fun y ↦ φ (t, y)) x +
            h_u t x * φ (t, x))) -
          (∫ x in (0 : ℝ)..L, v₁ x * φ (0, x)) +
          (∫ x in (0 : ℝ)..L, TauCeti.Wkp.value 2 v₀ x * deriv (fun s ↦ φ (s, x)) 0) = 0) ∧
      (∀ᵐ t ∂(volume.restrict (Ioi 0)),
        beamEnergy L κ₁ κ₂ (u_t t)
            (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (uH2 t))) (u t) ≤
          beamInitialEnergy L κ₁ κ₂ v₀ v₁) := Iff.rfl

section DissipativeProjections

variable {L κ₁ κ₂ : ℝ} {hL : 0 < L}
  {v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
  {v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
  {u : ℝ → ℝ → ℝ}
  {uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2}
  {u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))}
  {h_u : ℝ → ℝ → ℝ}

/-- Joint space-time continuity of a dissipative solution on `[0, ∞) × [0, L]`. -/
theorem IsDissipativeSolution.continuousOn
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u) :
    ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ Icc 0 L) := h.1

/-- Spatial slice continuity on `[0, L]` at any `t ≥ 0`. -/
theorem IsDissipativeSolution.continuousOn_space
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (u t) (Icc 0 L) :=
  h.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
    (fun _ hx ↦ ⟨ht, hx⟩)

/-- Almost-everywhere identification of `uH2 t` with `u t` on `(0, L)`. -/
theorem IsDissipativeSolution.ae_value_eq
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u) :
    ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      (TauCeti.Wkp.value 2 (uH2 t) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)] u t := h.2.1

/-- Weak time derivative `∂_t (uH2) = u_t` on `(0, ∞)`. -/
theorem IsDissipativeSolution.hasWeakLineDerivOn
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩
      (fun t ↦ TauCeti.Wkp.value 2 (uH2 t)) u_t 1 := h.2.2.1

/-- `L^∞(0, ∞; L²)` regularity of the velocity `u_t`. -/
theorem IsDissipativeSolution.memLp_ut
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u) :
    MemLp u_t ⊤ (volume.restrict (Ioi 0)) := h.2.2.2.1

/-- `L^∞(0, ∞; L²)` regularity of the second spatial derivative `u_{xx}`. -/
theorem IsDissipativeSolution.memLp_uxx
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u) :
    MemLp (fun t ↦ TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (uH2 t))) ⊤
      (volume.restrict (Ioi 0)) := h.2.2.2.2.1

/-- `L^∞(0, T; H²)` regularity of `uH2` for every `T > 0`. -/
theorem IsDissipativeSolution.memLp_uH2
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u) {T : ℝ} (hT : 0 < T) :
    MemLp uH2 ⊤ (volume.restrict (Ioo 0 T)) := h.2.2.2.2.2.1 T hT

/-- Homogeneous Neumann boundary conditions `u_x(t, 0) = u_x(t, L) = 0` for a.e. `t > 0`. -/
theorem IsDissipativeSolution.ae_neumann
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u) :
    ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      TauCeti.Wkp.derivIntervalRepresentativeL hL (uH2 t) ⟨0, left_mem_Icc.2 hL.le⟩ = 0 ∧
      TauCeti.Wkp.derivIntervalRepresentativeL hL (uH2 t) ⟨L, right_mem_Icc.2 hL.le⟩ = 0 :=
  h.2.2.2.2.2.2.1

/-- Measurability of the Filippov selection `h_u` on `(0, ∞) × (0, L)`. -/
theorem IsDissipativeSolution.aestronglyMeasurable_hu
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u) :
    AEStronglyMeasurable (Function.uncurry h_u) (volume.restrict (Ioi 0 ×ˢ Ioo 0 L)) :=
  h.2.2.2.2.2.2.2.1

/-- Almost-everywhere Filippov inclusion `h_u(t, x) ∈ ∂Φ'(u(t, x))` on `(0, ∞) × (0, L)`. -/
theorem IsDissipativeSolution.inFilippov
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u) :
    ∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) L)),
      InFilippovSubdiffPhiPrime κ₂ (u p.1 p.2) (h_u p.1 p.2) :=
  h.2.2.2.2.2.2.2.2.1

/-- Weak PDE formulation tested against `φ ∈ C_c^\infty(ℝ²)` with Neumann boundary
derivatives vanishing at `x = 0, L`. -/
theorem IsDissipativeSolution.weak_eq
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hbc : ∀ t : ℝ, deriv (fun x ↦ φ (t, x)) 0 = 0 ∧ deriv (fun x ↦ φ (t, x)) L = 0) :
    (∫ t in Ioi (0 : ℝ), ∫ x in (0 : ℝ)..L,
      (u t x * iteratedDeriv 2 (fun s ↦ φ (s, x)) t +
        κ₁ ^ 2 * TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (uH2 t)) x *
          iteratedDeriv 2 (fun y ↦ φ (t, y)) x +
        h_u t x * φ (t, x))) -
      (∫ x in (0 : ℝ)..L, v₁ x * φ (0, x)) +
      (∫ x in (0 : ℝ)..L, TauCeti.Wkp.value 2 v₀ x * deriv (fun s ↦ φ (s, x)) 0) = 0 :=
  h.2.2.2.2.2.2.2.2.2.1 φ hφ hφc hbc

/-- Energy dissipation inequality `E[u](t) ≤ E[u](0)` for a.e. `t > 0`. -/
theorem IsDissipativeSolution.energy_dissip
    (h : IsDissipativeSolution L κ₁ κ₂ hL v₀ v₁ u uH2 u_t h_u) :
    ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      beamEnergy L κ₁ κ₂ (u_t t)
          (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (uH2 t))) (u t) ≤
        beamInitialEnergy L κ₁ κ₂ v₀ v₁ :=
  h.2.2.2.2.2.2.2.2.2.2

end DissipativeProjections

/-- Joint `C¹([0, ∞) × [0, L])` regularity of `u`. -/
def IsC1BeamReg (L : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 (Function.uncurry u) (Ici 0 ×ˢ Icc 0 L)

/-- Definitional formula for `Papers.arxiv_2011_05246.IsC1BeamReg`. -/
theorem isC1BeamReg_def (L : ℝ) (u : ℝ → ℝ → ℝ) :
    IsC1BeamReg L u = ContDiffOn ℝ 1 (Function.uncurry u) (Ici 0 ×ˢ Icc 0 L) := (rfl)

@[simp, grind =]
theorem isC1BeamReg_iff (L : ℝ) (u : ℝ → ℝ → ℝ) :
    IsC1BeamReg L u ↔ ContDiffOn ℝ 1 (Function.uncurry u) (Ici 0 ×ˢ Icc 0 L) := Iff.rfl

/-- Continuous time partial derivative `∂_t u` on `[0, ∞) × [0, L]` from `IsC1BeamReg`. -/
theorem IsC1BeamReg.exists_continuousOn_timeDeriv {L : ℝ} (hL : 0 < L) {u : ℝ → ℝ → ℝ}
    (h : IsC1BeamReg L u) :
    ∃ ut : ℝ → ℝ → ℝ,
      ContinuousOn (Function.uncurry ut) (Ici 0 ×ˢ Icc 0 L) ∧
      ∀ t ∈ Ici (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) L,
        HasDerivWithinAt (fun s ↦ u s x) (ut t x) (Ici 0) t := by
  rw [isC1BeamReg_iff] at h
  have hud : UniqueDiffOn ℝ (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) L) :=
    (uniqueDiffOn_Ici 0).prod (uniqueDiffOn_Icc hL)
  have hdf : ContinuousOn (fun p : ℝ × ℝ ↦
      fderivWithin ℝ (Function.uncurry u) (Ici 0 ×ˢ Icc 0 L) p) (Ici 0 ×ˢ Icc 0 L) :=
    h.continuousOn_fderivWithin hud le_rfl
  let ut : ℝ → ℝ → ℝ := fun t x ↦
    fderivWithin ℝ (Function.uncurry u) (Ici 0 ×ˢ Icc 0 L) (t, x) (1, 0)
  refine ⟨ut, ?_, fun t ht x hx ↦ ?_⟩
  · change ContinuousOn (fun p : ℝ × ℝ ↦
      (fderivWithin ℝ (Function.uncurry u) (Ici 0 ×ˢ Icc 0 L) p) (1, 0)) (Ici 0 ×ˢ Icc 0 L)
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn hdf
  · have hfd : HasFDerivWithinAt (Function.uncurry u)
        (fderivWithin ℝ (Function.uncurry u) (Ici 0 ×ˢ Icc 0 L) (t, x))
        (Ici 0 ×ˢ Icc 0 L) (t, x) :=
      ((h (t, x) ⟨ht, hx⟩).differentiableWithinAt one_ne_zero).hasFDerivWithinAt
    have hcurve : HasDerivWithinAt (fun s : ℝ ↦ (s, x)) (1, 0) (Ici 0) t :=
      (hasDerivWithinAt_id t (Ici 0)).prodMk (hasDerivWithinAt_const t (Ici 0) x)
    have hcomp :=
      (hfd.comp t hcurve.hasFDerivWithinAt fun _ hs ↦ Set.mk_mem_prod hs hx).hasDerivWithinAt
    simpa only [ut, Function.comp_def, Function.uncurry_apply_pair,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      one_smul] using hcomp

/-- Energy preservation along a beam trajectory for almost every `t > 0`. -/
def IsEnergyPreserving (L κ₁ κ₂ : ℝ)
    (v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2)
    (v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L)))
    (u : ℝ → ℝ → ℝ)
    (uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2)
    (u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))) : Prop :=
  ∀ᵐ t ∂(volume.restrict (Ioi 0)),
    beamEnergy L κ₁ κ₂ (u_t t)
        (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (uH2 t))) (u t) =
      beamInitialEnergy L κ₁ κ₂ v₀ v₁

/-- Definitional formula for `Papers.arxiv_2011_05246.IsEnergyPreserving`. -/
theorem isEnergyPreserving_def (L κ₁ κ₂ : ℝ)
    (v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2)
    (v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L)))
    (u : ℝ → ℝ → ℝ)
    (uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2)
    (u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))) :
    IsEnergyPreserving L κ₁ κ₂ v₀ v₁ u uH2 u_t =
      (∀ᵐ t ∂(volume.restrict (Ioi 0)),
        beamEnergy L κ₁ κ₂ (u_t t)
            (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (uH2 t))) (u t) =
          beamInitialEnergy L κ₁ κ₂ v₀ v₁) := (rfl)

@[simp, grind =]
theorem isEnergyPreserving_iff (L κ₁ κ₂ : ℝ)
    (v₀ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2)
    (v₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L)))
    (u : ℝ → ℝ → ℝ)
    (uH2 : ℝ → TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2)
    (u_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))) :
    IsEnergyPreserving L κ₁ κ₂ v₀ v₁ u uH2 u_t ↔
      ∀ᵐ t ∂(volume.restrict (Ioi 0)),
        beamEnergy L κ₁ κ₂ (u_t t)
            (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (uH2 t))) (u t) =
          beamInitialEnergy L κ₁ κ₂ v₀ v₁ := Iff.rfl

end SolutionDefinitions

end Papers.arxiv_2011_05246

end
