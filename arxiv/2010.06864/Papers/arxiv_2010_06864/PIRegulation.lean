module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Zhao, Lei Guo, "Towards a Theoretical
   Foundation of PID Control for Uncertain Nonlinear Systems", arXiv:2010.06864v2,
   https://arxiv.org/abs/2010.06864v2, DOI: https://doi.org/10.1016/j.automatica.2022.110360.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MarkusYamabe.Basic
public import Papers.arxiv_2010_06864.HadamardDiffeo
public import Papers.arxiv_2010_06864.LyapunovMatrices

import PaperLib.Analysis.MarkusYamabe.FesslerGutierrez
import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.ODE.PlanarStability
import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global PI Regulation of Uncertain Non-Affine MIMO and Scalar Nonlinear Systems

Global existence, uniqueness, exponential regulation, and scalar necessary-and-sufficient parameter
characterizations for classical proportional-integral (PI) feedback control of uncertain non-affine
nonlinear systems in Cheng Zhao and Lei Guo, *Towards a Theoretical Foundation of PID Control for
Uncertain Nonlinear Systems* (`arXiv:2010.06864v2`, *Automatica* 2022).

## Main declarations

All public declarations live in `namespace Papers.arxiv_2010_06864`:

- **Planar Markus–Yamabe global stability on `EuclideanSpace ℝ (Fin 2)`**:
  `markus_yamabe_planar_zero_of_trace_neg_det_pos`, `markus_yamabe_planar_zero_of_isHurwitzStable`,
  `markus_yamabe_planar_zero`.
- **Two-block autonomous PI error system and closed-loop equivalence**:
  `piErrorVectorField`, `contDiff_piErrorVectorField`, `piErrorCurve`,
  `isGlobalForwardODESol_piErrorCurve_of_isClosedLoopPISol`,
  `isClosedLoopPISol_of_isGlobalForwardODESol_piErrorVectorField`,
  `isClosedLoopPISol_iff_isGlobalForwardODESol_piErrorCurve`, `eqOn_Ici_of_isClosedLoopPISol`.
- **General MIMO global PI regulation on `omegaPI` (under standard Lean axioms)**:
  `existsUnique_isClosedLoopPISol_of_mem_omegaPI`, `pi_exponential_regulation_of_mem_omegaPI`,
  `pi_global_regulation_of_mem_omegaPI`, `coupledPIPlant2D_pi_global_regulation`,
  `not_norm_piErrorCurve_zero_le_sqrt_cond_of_small_ki`.
- **Scalar (`n = 1`) PI sufficiency on `omegaPIPrime` via planar Markus–Yamabe**:
  `scalarPIPlanarField`, `contDiff_scalarPIPlanarField`, `scalarPIPlanarField_zero`,
  `trace_jacobianMat_scalarPIPlanarField_neg`, `det_jacobianMat_scalarPIPlanarField_pos`,
  `isHurwitzStable_jacobianMat_scalarPIPlanarField`,
  `pi_scalar_existsUnique_and_tendsto_of_mem_omegaPIPrime`,
  `pi_scalar_tendsto_of_mem_omegaPIPrime`.
- **Scalar (`n = 1`) PI necessity of `omegaPIPrime` (under standard Lean axioms) and `iff` laws**:
  `linearPIPlant1D`, `linearPIPlant1D_mem_funcSpacePI`,
  `exists_not_tendsto_isClosedLoopPISol_of_ki_eq_zero`,
  `exists_not_tendsto_isClosedLoopPISol_of_ki_ne_zero`,
  `exists_not_tendsto_isClosedLoopPISol_of_not_mem_omegaPIPrime`,
  `mem_omegaPIPrime_of_forall_isClosedLoopPISol_tendsto`,
  `mem_omegaPIPrime_of_forall_exists_isClosedLoopPISol_tendsto`,
  `pi_scalar_global_regulation_iff_mem_omegaPIPrime`,
  `pi_scalar_exists_closedLoop_tendsto_iff_mem_omegaPIPrime`, `nonAffineScalarPIWitness`,
  `nonAffineScalarPIWitness_mem_funcSpacePI`, `two_two_mem_omegaPIPrime_sdiff_omegaPI`,
  `nonAffineScalarPIWitness_pi_global_regulation`.

## Source correspondence

Corresponds to Section 3.3 (lines 261–302) and Section 4 (line 311 and lines 539–625) of
`arXiv:2010.06864v2` (`PID_4.tex`):
- Section 4, Theorem A2 (planar Markus–Yamabe theorem, line 311):
  `markus_yamabe_planar_zero_of_trace_neg_det_pos`, `markus_yamabe_planar_zero_of_isHurwitzStable`,
  `markus_yamabe_planar_zero`.
- Section 3.3 & Section 4 (Theorem 3.3 MIMO part, Eqs. (6)–(7) and (23)–(26), lines 293–297 and
  539–577): `piErrorVectorField`, `piErrorCurve`,
  `isClosedLoopPISol_iff_isGlobalForwardODESol_piErrorCurve`,
  `existsUnique_isClosedLoopPISol_of_mem_omegaPI`, `pi_exponential_regulation_of_mem_omegaPI`,
  `pi_global_regulation_of_mem_omegaPI`, `coupledPIPlant2D_pi_global_regulation`,
  `not_norm_piErrorCurve_zero_le_sqrt_cond_of_small_ki`.
- Section 3.3 & Section 4 (Theorem 3.3 scalar PI characterization on `Ω'_pi`, lines 297–301 and
  578–625): `scalarPIPlanarField`, `pi_scalar_existsUnique_and_tendsto_of_mem_omegaPIPrime`,
  `pi_scalar_tendsto_of_mem_omegaPIPrime`, `linearPIPlant1D`,
  `mem_omegaPIPrime_of_forall_isClosedLoopPISol_tendsto`,
  `mem_omegaPIPrime_of_forall_exists_isClosedLoopPISol_tendsto`,
  `pi_scalar_global_regulation_iff_mem_omegaPIPrime`,
  `pi_scalar_exists_closedLoop_tendsto_iff_mem_omegaPIPrime`,
  `nonAffineScalarPIWitness_pi_global_regulation`.

## Formalization notes

- **Initial value `z_0(0)` in the intermediate exponential estimate of the Theorem 3.3 proof
  (`PID_4.tex`, lines 572–576, `arXiv:2010.06864v2`)**: Eq. (23) (lines 543–545) defines
  `z_0(t) = ∫_0^t e(s) ds - u^* / k_i`, so `z_0(0) = -u^* / k_i`, whereas line 572 writes
  `z_0(0) = u^*` and states the intermediate bound `‖z(t)‖ ≤ M e^{-λ t} (‖x(0) - y^*‖ + ‖u^*‖)` at
  line 574 with `M = √(λ_max(P) / λ_min(P))`. For `0 < k_i < 1` and `u^* ≠ 0`,
  `not_norm_piErrorCurve_zero_le_sqrt_cond_of_small_ki` exhibits an explicit plant in
  `funcSpacePI 1 1 1` and gain pair `(3, 1 / 100) ∈ omegaPI 1 1` for which that displayed bound
  fails at `t = 0`; absorbing `‖z_0(0)‖ = ‖u^*‖ / k_i` into `‖x(0) - y^*‖ + ‖u^*‖` uses
  `M = max(M_1, M_1 / k_i)` with `M_1 = √(λ_max(P) / λ_min(P))` in
  `pi_exponential_regulation_of_mem_omegaPI` (matching lines 486–487 of the PID proof) and leaves
  the asymptotic regulation conclusion `lim_{t → ∞} x(t) = y^*` unchanged.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix MatrixOrder Topology

namespace Papers.arxiv_2010_06864

/-! ### 1. Planar Markus–Yamabe Global Stability on `EuclideanSpace ℝ (Fin 2)` -/

section PlanarMarkusYamabe

/-- **Planar Markus–Yamabe theorem at `0` in Jacobian trace-determinant form**: if
`f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)` is of class `C¹` with `f 0 = 0` and
`(jacobianMat f x).trace < 0` and `0 < (jacobianMat f x).det` for every `x`, then every initial
state admits a global forward ODE solution on `[0, ∞)` and `0` is globally asymptotically stable in
`Set.univ`. -/
theorem markus_yamabe_planar_zero_of_trace_neg_det_pos
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiff ℝ 1 f) (hf0 : f 0 = 0)
    (htr : ∀ x : EuclideanSpace ℝ (Fin 2), (jacobianMat f x).trace < 0)
    (hdet : ∀ x : EuclideanSpace ℝ (Fin 2), 0 < (jacobianMat f x).det) :
    (∀ x₀ : EuclideanSpace ℝ (Fin 2), ∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
      ODE.IsGlobalForwardODESol f Set.univ x₀ x) ∧
      ODE.IsGloballyAsymptoticallyStableIn f Set.univ 0 :=
  ODE.markus_yamabe_euclidean_fin_two_zero hf hf0
    (fun x ↦ by rw [← jacobianMat_def]; exact htr x)
    (fun x ↦ by rw [← jacobianMat_def]; exact hdet x)

/-- **Planar Markus–Yamabe theorem at `0` in `Matrix.IsHurwitzStable` form**: if
`f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)` is of class `C¹` with `f 0 = 0` and
`(jacobianMat f x).IsHurwitzStable` at every `x`, then every initial state admits a global forward
ODE solution on `[0, ∞)` and `0` is globally asymptotically stable in `Set.univ`. -/
theorem markus_yamabe_planar_zero_of_isHurwitzStable
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiff ℝ 1 f) (hf0 : f 0 = 0)
    (hhurw : ∀ x : EuclideanSpace ℝ (Fin 2), (jacobianMat f x).IsHurwitzStable) :
    (∀ x₀ : EuclideanSpace ℝ (Fin 2), ∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
      ODE.IsGlobalForwardODESol f Set.univ x₀ x) ∧
      ODE.IsGloballyAsymptoticallyStableIn f Set.univ 0 :=
  markus_yamabe_planar_zero_of_trace_neg_det_pos hf hf0
    (fun x ↦ ((Matrix.isHurwitzStable_fin_two_iff (jacobianMat f x)).mp (hhurw x)).1)
    (fun x ↦ ((Matrix.isHurwitzStable_fin_two_iff (jacobianMat f x)).mp (hhurw x)).2)

/-- **Planar Markus–Yamabe theorem at `0` in complex eigenvalue form**: if
`f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)` is of class `C¹` with `f 0 = 0` and at
every `x` all complex roots of the characteristic polynomial of `jacobianMat f x` have strictly
negative real parts, then every initial state admits a global forward ODE solution on `[0, ∞)` and
`0` is globally asymptotically stable in `Set.univ`. -/
theorem markus_yamabe_planar_zero
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiff ℝ 1 f) (hf0 : f 0 = 0)
    (hhurw : ∀ x : EuclideanSpace ℝ (Fin 2), ∀ μ : ℂ,
      ((jacobianMat f x).map Complex.ofReal).charpoly.eval μ = 0 → μ.re < 0) :
    (∀ x₀ : EuclideanSpace ℝ (Fin 2), ∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
      ODE.IsGlobalForwardODESol f Set.univ x₀ x) ∧
      ODE.IsGloballyAsymptoticallyStableIn f Set.univ 0 :=
  markus_yamabe_planar_zero_of_trace_neg_det_pos hf hf0
    (fun x ↦ ((ODE.forall_re_neg_of_charpoly_finTwo_iff (jacobianMat f x)).mp (hhurw x)).1)
    (fun x ↦ ((ODE.forall_re_neg_of_charpoly_finTwo_iff (jacobianMat f x)).mp (hhurw x)).2)

end PlanarMarkusYamabe

/-! ### 2. Two-Block Autonomous PI Error System and Closed-Loop Equivalence -/

section BlockHelpers

private def fstVec2CLM (n : ℕ) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fstVec2, map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun c x ↦ by ext i; simp }

private def sndVec2CLM (n : ℕ) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := sndVec2, map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun c x ↦ by ext i; simp }

private def inlVec2CLM (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z₀ ↦ vec2 z₀ 0, map_add' := fun x y ↦ by rw [← vec2_add, add_zero]
      map_smul' := fun c x ↦ by rw [← vec2_smul, smul_zero]; rfl }

private def inrVec2CLM (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z₁ ↦ vec2 0 z₁, map_add' := fun x y ↦ by rw [← vec2_add, add_zero]
      map_smul' := fun c x ↦ by rw [← vec2_smul, smul_zero]; rfl }

private lemma vec2_eq_add_clm {n : ℕ} (z₀ z₁ : EuclideanSpace ℝ (Fin n)) :
    vec2 z₀ z₁ = inlVec2CLM n z₀ + inrVec2CLM n z₁ := by
  change vec2 z₀ z₁ = vec2 z₀ 0 + vec2 0 z₁; rw [← vec2_add, add_zero, zero_add]

private lemma contDiff_vec2_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {g₀ g₁ : E → EuclideanSpace ℝ (Fin n)} (h₀ : ContDiff ℝ 1 g₀) (h₁ : ContDiff ℝ 1 g₁) :
    ContDiff ℝ 1 (fun x ↦ vec2 (g₀ x) (g₁ x)) := by
  have hfun : (fun x ↦ vec2 (g₀ x) (g₁ x)) = fun x ↦ inlVec2CLM n (g₀ x) + inrVec2CLM n (g₁ x) :=
    funext fun x ↦ vec2_eq_add_clm (g₀ x) (g₁ x)
  exact hfun ▸ ((inlVec2CLM n).contDiff.comp h₀).add ((inrVec2CLM n).contDiff.comp h₁)

private lemma hasDerivWithinAt_vec2 {n : ℕ} {γ₀ γ₁ : ℝ → EuclideanSpace ℝ (Fin n)}
    {d₀ d₁ : EuclideanSpace ℝ (Fin n)} {s : Set ℝ} {t : ℝ}
    (h₀ : HasDerivWithinAt γ₀ d₀ s t) (h₁ : HasDerivWithinAt γ₁ d₁ s t) :
    HasDerivWithinAt (fun u ↦ vec2 (γ₀ u) (γ₁ u)) (vec2 d₀ d₁) s t := by
  have hfun : (fun u ↦ vec2 (γ₀ u) (γ₁ u)) = fun u ↦ inlVec2CLM n (γ₀ u) + inrVec2CLM n (γ₁ u) :=
    funext fun u ↦ vec2_eq_add_clm (γ₀ u) (γ₁ u)
  rw [hfun, vec2_eq_add_clm d₀ d₁]
  exact ((inlVec2CLM n).hasFDerivAt.comp_hasDerivWithinAt t h₀).add
    ((inrVec2CLM n).hasFDerivAt.comp_hasDerivWithinAt t h₁)

private lemma hasDerivWithinAt_fstVec2 {n : ℕ} {z : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {d : EuclideanSpace ℝ (Fin n ⊕ Fin n)} {s : Set ℝ} {t : ℝ} (hz : HasDerivWithinAt z d s t) :
    HasDerivWithinAt (fun u ↦ fstVec2 (z u)) (fstVec2 d) s t :=
  (fstVec2CLM n).hasFDerivAt.comp_hasDerivWithinAt t hz

private lemma hasDerivWithinAt_sndVec2 {n : ℕ} {z : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {d : EuclideanSpace ℝ (Fin n ⊕ Fin n)} {s : Set ℝ} {t : ℝ} (hz : HasDerivWithinAt z d s t) :
    HasDerivWithinAt (fun u ↦ sndVec2 (z u)) (sndVec2 d) s t :=
  (sndVec2CLM n).hasFDerivAt.comp_hasDerivWithinAt t hz

private lemma hasDerivWithinAt_integral_Ici_zero {n : ℕ}
    {g : ℝ → EuclideanSpace ℝ (Fin n)} (hg : ContinuousOn g (Set.Ici 0))
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, g s) (g t) (Set.Ici 0) t := by
  let g_ext : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ g (max s 0)
  have hg_ext : Continuous g_ext :=
    hg.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s 0
  have hd : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, g_ext s) (g_ext t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg_ext.intervalIntegrable 0 t)
      (hg_ext.stronglyMeasurableAtFilter _ _) hg_ext.continuousAt
  have hcongr : Set.EqOn (fun u ↦ ∫ s in (0 : ℝ)..u, g s)
      (fun u ↦ ∫ s in (0 : ℝ)..u, g_ext s) (Set.Ici 0) := fun u (hu : 0 ≤ u) ↦
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le hu] at hs; simp only [g_ext, max_eq_left hs.1]
  have hgt : g_ext t = g t := by simp only [g_ext, max_eq_left ht]
  exact (hd.hasDerivWithinAt.congr hcongr (hcongr ht)).congr_deriv hgt

private lemma locallyLipschitzOn_univ_of_contDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → E}
    (hF : ContDiff ℝ 1 F) : LocallyLipschitzOn Set.univ F := fun _ _ ↦
  let ⟨K, U, hU, hK⟩ := hF.contDiffAt.exists_lipschitzOnWith
  ⟨K, U, nhdsWithin_le_nhds hU, hK⟩

end BlockHelpers

section PIErrorODE

/-- The `2n`-dimensional autonomous closed-loop PI error vector field
`z = (z₀, z₁) ↦ (z₁, g(z₁, k_i z₀ + k_p z₁))` on `EuclideanSpace ℝ (Fin n ⊕ Fin n)`, where
`g = shiftedPlant1st f y_star u_star`. -/
def piErrorVectorField {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (kp ki : ℝ) (y_star u_star : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  vec2 (sndVec2 z)
    (shiftedPlant1st f y_star u_star (sndVec2 z, ki • fstVec2 z + kp • sndVec2 z))

theorem piErrorVectorField_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (kp ki : ℝ) (y_star u_star : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    piErrorVectorField f kp ki y_star u_star z =
      vec2 (sndVec2 z)
        (shiftedPlant1st f y_star u_star (sndVec2 z, ki • fstVec2 z + kp • sndVec2 z)) := by
  rw [piErrorVectorField]

@[simp, grind =] theorem piErrorVectorField_vec2 {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (kp ki : ℝ) (y_star u_star z₀ z₁ : EuclideanSpace ℝ (Fin n)) :
    piErrorVectorField f kp ki y_star u_star (vec2 z₀ z₁) =
      vec2 z₁ (shiftedPlant1st f y_star u_star (z₁, ki • z₀ + kp • z₁)) := by
  simp [piErrorVectorField_def]

/-- When `f (y_star, u_star) = 0`, the origin `0` is an equilibrium of `piErrorVectorField`. -/
theorem piErrorVectorField_zero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (kp ki : ℝ) {y_star u_star : EuclideanSpace ℝ (Fin n)} (h0 : f (y_star, u_star) = 0) :
    piErrorVectorField f kp ki y_star u_star 0 = 0 := by
  rw [← vec2_zero, piErrorVectorField_vec2]; simp [shiftedPlant1st_zero h0]

/-- If `f` is of class `C¹`, then `piErrorVectorField f kp ki y_star u_star` is of class `C¹`. -/
theorem contDiff_piErrorVectorField {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 1 f) (kp ki : ℝ) (y_star u_star : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 1 (piErrorVectorField f kp ki y_star u_star) :=
  contDiff_vec2_comp (sndVec2CLM n).contDiff ((contDiff_shiftedPlant1st hf y_star u_star).comp
    ((sndVec2CLM n).contDiff.prodMk
      (((fstVec2CLM n).contDiff.const_smul ki).add ((sndVec2CLM n).contDiff.const_smul kp))))

/-- The two-block PI error curve
`z(t) = (∫_0^t (y_star - x(s)) ds - k_i⁻¹ • u_star, y_star - x(t))` associated with a state
trajectory `x`. -/
def piErrorCurve {n : ℕ} (ki : ℝ) (y_star u_star : EuclideanSpace ℝ (Fin n))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  vec2 ((∫ s in (0 : ℝ)..t, (y_star - x s)) - ki⁻¹ • u_star) (y_star - x t)

theorem piErrorCurve_def {n : ℕ} (ki : ℝ) (y_star u_star : EuclideanSpace ℝ (Fin n))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    piErrorCurve ki y_star u_star x t =
      vec2 ((∫ s in (0 : ℝ)..t, (y_star - x s)) - ki⁻¹ • u_star) (y_star - x t) := by
  rw [piErrorCurve]

@[simp, grind =] theorem piErrorCurve_zero {n : ℕ} (ki : ℝ)
    (y_star u_star : EuclideanSpace ℝ (Fin n)) (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    piErrorCurve ki y_star u_star x 0 = vec2 (-(ki⁻¹ • u_star)) (y_star - x 0) := by
  rw [piErrorCurve_def, intervalIntegral.integral_same, zero_sub]

@[simp, grind =] theorem sndVec2_piErrorCurve {n : ℕ} (ki : ℝ)
    (y_star u_star : EuclideanSpace ℝ (Fin n)) (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    sndVec2 (piErrorCurve ki y_star u_star x t) = y_star - x t := by
  rw [piErrorCurve_def, sndVec2_vec2]

private lemma isGlobalForwardODESol_piErrorCurve_aux {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {kp ki : ℝ} {y_star u_star : EuclideanSpace ℝ (Fin n)}
    (hu_star : ki • (ki⁻¹ • u_star) = u_star)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : IsClosedLoopPISol f kp ki y_star x) :
    ODE.IsGlobalForwardODESol (piErrorVectorField f kp ki y_star u_star) Set.univ
      (vec2 (-(ki⁻¹ • u_star)) (y_star - x 0)) (piErrorCurve ki y_star u_star x) := by
  obtain ⟨hx_cont, hx_deriv⟩ := isClosedLoopPISol_iff.mp hx
  rw [ODE.isGlobalForwardODESol_iff]
  refine ⟨piErrorCurve_zero ki y_star u_star x, fun _ _ ↦ Set.mem_univ _, fun t ht ↦ ?_⟩
  have he_cont : ContinuousOn (fun s ↦ y_star - x s) (Set.Ici 0) := continuousOn_const.sub hx_cont
  have hz0 := (hasDerivWithinAt_integral_Ici_zero he_cont ht).sub_const (ki⁻¹ • u_star)
  have hz1 : HasDerivWithinAt (fun u ↦ y_star - x u)
      (shiftedPlant1st f y_star u_star
        (y_star - x t,
          ki • ((∫ s in (0 : ℝ)..t, (y_star - x s)) - ki⁻¹ • u_star) + kp • (y_star - x t)))
      (Set.Ici 0) t := by
    refine ((hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) y_star).sub (hx_deriv t ht)).congr_deriv ?_
    have hu : (ki • ((∫ s in (0 : ℝ)..t, (y_star - x s)) - ki⁻¹ • u_star) +
        kp • (y_star - x t)) + u_star = piControlLaw kp ki y_star x t := by
      rw [piControlLaw_def, smul_sub, hu_star]; abel
    rw [zero_sub, shiftedPlant1st_apply, sub_sub_cancel, hu]
  rw [piErrorVectorField_def, piErrorCurve_def, fstVec2_vec2, sndVec2_vec2]
  exact hasDerivWithinAt_vec2 hz0 hz1

/-- **Uniqueness of closed-loop PI trajectories on `[0, ∞)`**: for any `C¹` first-order plant `f`
and arbitrary gains `(kp, ki)` (including `ki = 0`), two closed-loop PI solutions with the same
initial state coincide on `[0, ∞)`. -/
theorem eqOn_Ici_of_isClosedLoopPISol {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 1 f) {kp ki : ℝ} {y_star : EuclideanSpace ℝ (Fin n)}
    {x y : ℝ → EuclideanSpace ℝ (Fin n)} (hx : IsClosedLoopPISol f kp ki y_star x)
    (hy : IsClosedLoopPISol f kp ki y_star y) (h0 : x 0 = y 0) : Set.EqOn x y (Set.Ici 0) := by
  have hz_x := isGlobalForwardODESol_piErrorCurve_aux (u_star := 0) (by simp) hx
  have hz_y := isGlobalForwardODESol_piErrorCurve_aux (u_star := 0) (by simp) hy
  rw [← h0] at hz_y
  have hlip := locallyLipschitzOn_univ_of_contDiff (contDiff_piErrorVectorField hf kp ki y_star 0)
  have heq_z := ODE.eqOn_Ici_of_locallyLipschitzOn hlip hz_x hz_y
  intro t ht; simpa only [sndVec2_piErrorCurve, sub_sub_cancel] using
    congr_arg (fun z ↦ y_star - sndVec2 z) (heq_z ht)

/-- When `ki ≠ 0`, every closed-loop PI solution `x` induces a global forward ODE solution
`piErrorCurve ki y_star u_star x` of `piErrorVectorField f kp ki y_star u_star`. -/
theorem isGlobalForwardODESol_piErrorCurve_of_isClosedLoopPISol {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {kp ki : ℝ} (hki : ki ≠ 0) {y_star u_star : EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : IsClosedLoopPISol f kp ki y_star x) :
    ODE.IsGlobalForwardODESol (piErrorVectorField f kp ki y_star u_star) Set.univ
      (vec2 (-(ki⁻¹ • u_star)) (y_star - x 0)) (piErrorCurve ki y_star u_star x) :=
  isGlobalForwardODESol_piErrorCurve_aux (by rw [smul_smul, mul_inv_cancel₀ hki, one_smul]) hx

/-- **Reconstruction of a closed-loop PI solution from the 2-block autonomous ODE**: when `ki ≠ 0`,
any global forward ODE solution `z` of `piErrorVectorField f kp ki y_star u_star` starting at
`vec2 (-(ki⁻¹ • u_star)) (y_star - x₀)` yields a closed-loop PI solution
`x t = y_star - sndVec2 (z t)` with `x 0 = x₀` and `piErrorCurve ki y_star u_star x = z` on
`[0, ∞)`. -/
theorem isClosedLoopPISol_of_isGlobalForwardODESol_piErrorVectorField {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {kp ki : ℝ} (hki : ki ≠ 0) {y_star u_star x₀ : EuclideanSpace ℝ (Fin n)}
    {z : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hz : ODE.IsGlobalForwardODESol (piErrorVectorField f kp ki y_star u_star) Set.univ
      (vec2 (-(ki⁻¹ • u_star)) (y_star - x₀)) z) :
    let x : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ y_star - sndVec2 (z t)
    IsClosedLoopPISol f kp ki y_star x ∧ x 0 = x₀ ∧
      Set.EqOn (piErrorCurve ki y_star u_star x) z (Set.Ici 0) := by
  intro x
  have hz0_init : fstVec2 (z 0) = -(ki⁻¹ • u_star) := by rw [hz.apply_zero, fstVec2_vec2]
  have hz1_init : sndVec2 (z 0) = y_star - x₀ := by rw [hz.apply_zero, sndVec2_vec2]
  have hx0 : x 0 = x₀ := by dsimp [x]; rw [hz1_init, sub_sub_cancel]
  have hz0_cont : ContinuousOn (fun s ↦ fstVec2 (z s)) (Set.Ici 0) :=
    (fstVec2CLM n).continuous.comp_continuousOn hz.continuousOn
  have hz1_cont : ContinuousOn (fun s ↦ sndVec2 (z s)) (Set.Ici 0) :=
    (sndVec2CLM n).continuous.comp_continuousOn hz.continuousOn
  have hz0_deriv : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun u ↦ fstVec2 (z u)) (sndVec2 (z s)) (Set.Ici 0) s := fun s hs ↦ by
    simpa [piErrorVectorField_def] using hasDerivWithinAt_fstVec2 (hz.hasDerivWithinAt hs)
  have hint_eq : ∀ t : ℝ, 0 ≤ t →
      (∫ s in (0 : ℝ)..t, (y_star - x s)) - ki⁻¹ • u_star = fstVec2 (z t) := fun t ht ↦ by
    rw [show (fun s ↦ y_star - x s) = fun s ↦ sndVec2 (z s) from
      funext fun s ↦ sub_sub_cancel y_star (sndVec2 (z s))]
    have hint : IntervalIntegrable (fun s ↦ sndVec2 (z s)) MeasureTheory.volume 0 t :=
      (hz1_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      (hz0_cont.mono Set.Icc_subset_Ici_self)
      (fun s hs ↦ (hz0_deriv s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)) hint
    rw [hftc, hz0_init, sub_neg_eq_add, add_sub_cancel_right]
  have heq_z : Set.EqOn (piErrorCurve ki y_star u_star x) z (Set.Ici 0) := fun t ht ↦ by
    rw [piErrorCurve_def, hint_eq t ht, show y_star - x t = sndVec2 (z t) from
      sub_sub_cancel y_star (sndVec2 (z t)), vec2_fstVec2_sndVec2]
  refine ⟨isClosedLoopPISol_iff.mpr ⟨continuousOn_const.sub hz1_cont, fun t ht ↦ ?_⟩, hx0, heq_z⟩
  have hz1_d : HasDerivWithinAt (fun u ↦ sndVec2 (z u))
      (shiftedPlant1st f y_star u_star
        (sndVec2 (z t), ki • fstVec2 (z t) + kp • sndVec2 (z t))) (Set.Ici 0) t := by
    simpa [piErrorVectorField_def] using hasDerivWithinAt_sndVec2 (hz.hasDerivWithinAt ht)
  refine ((hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) y_star).sub hz1_d).congr_deriv ?_
  have hu : (ki • fstVec2 (z t) + kp • sndVec2 (z t)) + u_star = piControlLaw kp ki y_star x t := by
    rw [← hint_eq t ht, piControlLaw_def, smul_sub, smul_smul, mul_inv_cancel₀ hki, one_smul,
      show y_star - x t = sndVec2 (z t) from sub_sub_cancel y_star (sndVec2 (z t))]; abel
  rw [zero_sub, shiftedPlant1st_apply, neg_neg, hu]

/-- **Equivalence between closed-loop PI trajectories and 2-block autonomous ODE solutions**: for
`ki ≠ 0` and any `u_star`, `x` is a closed-loop PI solution if and only if
`piErrorCurve ki y_star u_star x` is a global forward ODE solution of
`piErrorVectorField f kp ki y_star u_star`. -/
theorem isClosedLoopPISol_iff_isGlobalForwardODESol_piErrorCurve {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {kp ki : ℝ} (hki : ki ≠ 0) (y_star u_star : EuclideanSpace ℝ (Fin n))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsClosedLoopPISol f kp ki y_star x ↔
      ODE.IsGlobalForwardODESol (piErrorVectorField f kp ki y_star u_star) Set.univ
        (vec2 (-(ki⁻¹ • u_star)) (y_star - x 0)) (piErrorCurve ki y_star u_star x) := by
  refine ⟨isGlobalForwardODESol_piErrorCurve_of_isClosedLoopPISol hki, fun hz ↦ ?_⟩
  have hrec := (isClosedLoopPISol_of_isGlobalForwardODESol_piErrorVectorField hki hz).1
  have hfun : (fun t ↦ y_star - sndVec2 (piErrorCurve ki y_star u_star x t)) = x :=
    funext fun t ↦ by rw [sndVec2_piErrorCurve, sub_sub_cancel]
  rwa [hfun] at hrec

end PIErrorODE

/-! ### 3. General MIMO Global PI Regulation on `omegaPI` -/

section MIMOPIRegulation

private lemma hasFDerivAt_quadForm_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P.IsHermitian) (z : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun w : EuclideanSpace ℝ ι ↦ ⟪w, P.toEuclideanLin w⟫_ℝ)
      ((2 : ℝ) • innerSL ℝ (P.toEuclideanLin z)) z := by
  let L_P : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := P.toEuclideanLin.toContinuousLinearMap
  have hP_sym (w v : EuclideanSpace ℝ ι) :
      ⟪w, P.toEuclideanLin v⟫_ℝ = ⟪P.toEuclideanLin w, v⟫_ℝ := by
    conv_lhs => rw [hP.eq.symm]
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  refine ((hasFDerivAt_id z).inner ℝ L_P.hasFDerivAt).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_id', id_eq, fderivInnerCLM_apply, smul_apply, innerSL_apply_apply,
    smul_eq_mul, L_P]
  change ⟪z, P.toEuclideanLin v⟫_ℝ + ⟪v, P.toEuclideanLin z⟫_ℝ = 2 * ⟪P.toEuclideanLin z, v⟫_ℝ
  rw [hP_sym z v, real_inner_comm v (P.toEuclideanLin z)]; ring

private lemma piLyapunovP_rayleigh_bounds {L b_min kp ki : ℝ}
    (hL : 0 < L) (hb : 0 < b_min) (hp : (kp, ki) ∈ omegaPI L b_min) :
    let hH₁ := isHermitian_piLyapunovP 1 b_min kp ki
    0 < minEig hH₁ ∧ 0 < maxEig hH₁ ∧
      ∀ (n : ℕ) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)),
        minEig hH₁ * ‖z‖ ^ 2 ≤ ⟪z, (piLyapunovP n b_min kp ki).toEuclideanLin z⟫_ℝ ∧
        ⟪z, (piLyapunovP n b_min kp ki).toEuclideanLin z⟫_ℝ ≤ maxEig hH₁ * ‖z‖ ^ 2 := by
  have hP₁ : (piLyapunovP 1 b_min kp ki).PosDef := posDef_piLyapunovP hL hb hp 1
  refine ⟨minEig_pos_of_posDef hP₁, maxEig_pos_of_posDef hP₁, fun n z ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Subsingleton.elim z 0]
  · let _ : NeZero n := ⟨hn.ne'⟩
    have hlow := minEig_mul_norm_sq_le_inner (isHermitian_piLyapunovP n b_min kp ki) z
    have hup := inner_le_maxEig_mul_norm_sq (isHermitian_piLyapunovP n b_min kp ki) z
    rw [minEig_piLyapunovP_eq_one n b_min kp ki] at hlow
    rw [maxEig_piLyapunovP_eq_one n b_min kp ki] at hup; exact ⟨hlow, hup⟩

private lemma piLyapunov_directional_decay {L b_min kp ki : ℝ}
    (hL : 0 < L) (hb : 0 < b_min) (hp : (kp, ki) ∈ omegaPI L b_min) :
    ∃ γ > 0, ∀ (n : ℕ)
      {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
      (hf : f ∈ funcSpacePI n L b_min)
      (y_star : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)),
      let u_star := equilibriumInputPI hb hf y_star; let P := piLyapunovP n b_min kp ki
      2 * ⟪P.toEuclideanLin z, piErrorVectorField f kp ki y_star u_star z⟫_ℝ ≤ -γ * ‖z‖ ^ 2 := by
  obtain ⟨γ, hγ, hdec⟩ := exists_pi_common_lyapunov_decay hL hb hp
  refine ⟨γ, hγ, fun n {f} hf y_star z ↦ ?_⟩
  dsimp only
  set u_star := equilibriumInputPI hb hf y_star
  set z₀ := fstVec2 z; set z₁ := sndVec2 z; set w := ki • z₀ + kp • z₁
  obtain ⟨hdecomp, ha, hθ⟩ :=
    shiftedPlant1st_decomposition_and_bounds hf (equilibriumInputPI_spec hb hf y_star) z₁ w
  set a := plant1stMatA f y_star u_star z₁; set θ := plant1stMatTheta f y_star u_star z₁ w
  have hFz : piErrorVectorField f kp ki y_star u_star z =
      (piSystemMatA n kp ki a θ).toEuclideanLin z := by
    conv_lhs => rw [← vec2_fstVec2_sndVec2 z, piErrorVectorField_vec2]
    conv_rhs => rw [← vec2_fstVec2_sndVec2 z, toEuclideanLin_piSystemMatA_vec2]
    change vec2 z₁ (shiftedPlant1st f y_star u_star (z₁, w)) =
      vec2 z₁ (a.toEuclideanLin z₁ - θ.toEuclideanLin w)
    rw [hdecomp]
  rw [hFz]; exact (hdec n a θ ha hθ).2 z

/-- **Global forward existence and `[0, ∞)`-uniqueness for MIMO PI control on `omegaPI`**: for
`0 < L`, `0 < b_min`, `(kp, ki) ∈ omegaPI L b_min`, `f ∈ funcSpacePI n L b_min`, setpoint `y_star`,
and initial state `x₀`, there exists a closed-loop PI solution `x` with `x 0 = x₀`, unique on
`[0, ∞)`. -/
theorem existsUnique_isClosedLoopPISol_of_mem_omegaPI {L b_min kp ki : ℝ}
    (hL : 0 < L) (hb : 0 < b_min) (hp : (kp, ki) ∈ omegaPI L b_min) {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : f ∈ funcSpacePI n L b_min) (y_star x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
      IsClosedLoopPISol f kp ki y_star x ∧ x 0 = x₀ ∧
        ∀ y : ℝ → EuclideanSpace ℝ (Fin n),
          IsClosedLoopPISol f kp ki y_star y → y 0 = x₀ → Set.EqOn y x (Set.Ici 0) := by
  have hki : 0 < ki := (mem_omegaPI_iff.mp hp).2.1
  have hf_cont : ContDiff ℝ 1 f := (mem_funcSpacePI_iff.mp hf).1
  set u_star := equilibriumInputPI hb hf y_star; set P := piLyapunovP n b_min kp ki
  set F := piErrorVectorField f kp ki y_star u_star
  obtain ⟨hmin_pos, _, hray⟩ := piLyapunovP_rayleigh_bounds hL hb hp
  obtain ⟨γ, hγ_pos, hdec⟩ := piLyapunov_directional_decay hL hb hp
  let V : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ := fun z ↦ ⟪z, P.toEuclideanLin z⟫_ℝ
  let V' : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n) →L[ℝ] ℝ :=
    fun z ↦ (2 : ℝ) • innerSL ℝ (P.toEuclideanLin z)
  let z_init : EuclideanSpace ℝ (Fin n ⊕ Fin n) := vec2 (-(ki⁻¹ • u_star)) (y_star - x₀)
  let R : ℝ := Real.sqrt (V z_init / minEig (isHermitian_piLyapunovP 1 b_min kp ki))
  have hlip := locallyLipschitzOn_univ_of_contDiff
    (contDiff_piErrorVectorField hf_cont kp ki y_star u_star)
  have hsub : {z ∈ Set.univ | V z ≤ V z_init} ⊆ Metric.closedBall 0 R := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖z‖ ^ 2 ≤ V z_init / minEig (isHermitian_piLyapunovP 1 b_min kp ki) :=
      (le_div_iff₀ hmin_pos).mpr (by linarith [(hray n z).1, hz.2])
    simpa only [R, Real.sqrt_sq (norm_nonneg z)] using Real.sqrt_le_sqrt hsq
  have hdiss : ∀ z ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))), V' z (F z) ≤ 0 :=
    fun z _ ↦ by
      have hd : V' z (F z) ≤ -γ * ‖z‖ ^ 2 := by
        simpa [V', F, P, u_star, smul_apply] using hdec n hf y_star z
      linarith [mul_nonneg hγ_pos.le (sq_nonneg ‖z‖)]
  obtain ⟨z, hz, _, _, _⟩ := ODE.exists_globalForwardODESol_of_lyapunov_hasFDerivAt
    isOpen_univ hlip (isCompact_closedBall 0 R) (Set.subset_univ _) (Set.mem_univ z_init) hsub
    (fun z _ ↦ hasFDerivAt_quadForm_of_isHermitian (isHermitian_piLyapunovP n b_min kp ki) z) hdiss
  obtain ⟨hx, hx0, _⟩ := isClosedLoopPISol_of_isGlobalForwardODESol_piErrorVectorField hki.ne' hz
  exact ⟨_, hx, hx0, fun y hy hy0 ↦
    eqOn_Ici_of_isClosedLoopPISol hf_cont hy hx (hy0.trans hx0.symm)⟩

/-- **Global exponential PI regulation on `omegaPI`**: for `0 < L`, `0 < b_min`, and
`(kp, ki) ∈ omegaPI L b_min`, there exist constants `M > 0` and `lam > 0` (depending only on
`(kp, ki, L, b_min)` and independent of `n`, `f`, `y_star`, and `x`) such that every closed-loop
PI trajectory `x` satisfies
`‖x t - y_star‖ ≤ M * Real.exp (-lam * t) * (‖x 0 - y_star‖ + ‖equilibriumInputPI hb hf y_star‖)`
for all `t ≥ 0`. -/
theorem pi_exponential_regulation_of_mem_omegaPI {L b_min kp ki : ℝ}
    (hL : 0 < L) (hb : 0 < b_min) (hp : (kp, ki) ∈ omegaPI L b_min) :
    ∃ M > 0, ∃ lam > 0, ∀ (n : ℕ)
      {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
      (hf : f ∈ funcSpacePI n L b_min)
      (y_star : EuclideanSpace ℝ (Fin n)) (x : ℝ → EuclideanSpace ℝ (Fin n)),
      IsClosedLoopPISol f kp ki y_star x → ∀ t ≥ 0,
        ‖x t - y_star‖ ≤
          M * Real.exp (-lam * t) * (‖x 0 - y_star‖ + ‖equilibriumInputPI hb hf y_star‖) := by
  have hki : 0 < ki := (mem_omegaPI_iff.mp hp).2.1
  obtain ⟨hmin_pos, hmax_pos, hray⟩ := piLyapunovP_rayleigh_bounds hL hb hp
  obtain ⟨γ, hγ_pos, hdec⟩ := piLyapunov_directional_decay hL hb hp
  set lam_min := minEig (isHermitian_piLyapunovP 1 b_min kp ki)
  set lam_max := maxEig (isHermitian_piLyapunovP 1 b_min kp ki)
  set M₁ : ℝ := Real.sqrt (lam_max / lam_min)
  have hM₁_pos : 0 < M₁ := Real.sqrt_pos.mpr (div_pos hmax_pos hmin_pos)
  set M : ℝ := max M₁ (M₁ / ki); set lam : ℝ := γ / (2 * lam_max)
  refine ⟨M, lt_max_of_lt_left hM₁_pos, lam, div_pos hγ_pos (by positivity),
    fun n {f} hf y_star x hx t ht ↦ ?_⟩
  set u_star := equilibriumInputPI hb hf y_star; set P := piLyapunovP n b_min kp ki
  set F := piErrorVectorField f kp ki y_star u_star; set z := piErrorCurve ki y_star u_star x
  have hz := isGlobalForwardODESol_piErrorCurve_of_isClosedLoopPISol hki.ne' (u_star := u_star) hx
  let Q : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ := fun w ↦ ⟪w, P.toEuclideanLin w⟫_ℝ; let V := Q ∘ z
  let V' : ℝ → ℝ := fun s ↦ 2 * ⟪P.toEuclideanLin (z s), F (z s)⟫_ℝ
  have hV_cont : ContinuousOn V (Set.Ici 0) :=
    (continuous_id.inner P.toEuclideanLin.toContinuousLinearMap.continuous).comp_continuousOn
      hz.continuousOn
  have hV_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt V (V' s) (Set.Ici s) s := fun s hs ↦
    ((hasFDerivAt_quadForm_of_isHermitian (isHermitian_piLyapunovP n b_min kp ki) (z s)
      ).comp_hasDerivWithinAt s (hz.hasDerivWithinAt_Ici hs)).congr_deriv
      (by simp [V', P, F, z, smul_apply])
  have hdecay := (ODE.quadraticLyapunov_exp_decay hmin_pos hmax_pos hγ_pos.le hV_cont hV_deriv
    (fun s _ ↦ (hray n (z s)).1) (fun s _ ↦ (hray n (z s)).2)
    (fun s _ ↦ hdec n hf y_star (z s)) ht).2
  rw [sub_zero] at hdecay
  have hx_le_z : ‖x t - y_star‖ ≤ ‖z t‖ := by
    rw [norm_sub_rev, ← sndVec2_piErrorCurve ki y_star u_star x t]
    simpa only [vec2_fstVec2_sndVec2] using norm_le_norm_vec2_right (fstVec2 (z t)) (sndVec2 (z t))
  have hz0_le : M₁ * ‖z 0‖ ≤ M * (‖x 0 - y_star‖ + ‖u_star‖) := by
    have hz0_norm : ‖z 0‖ ≤ ki⁻¹ * ‖u_star‖ + ‖x 0 - y_star‖ := by
      dsimp only [z]; rw [piErrorCurve_zero]
      refine (norm_vec2_le_add_norm _ _).trans ?_
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hki),
        norm_sub_rev y_star (x 0)]
    have hm := mul_le_mul_of_nonneg_left hz0_norm hM₁_pos.le
    have h2 := mul_le_mul_of_nonneg_right (le_max_left M₁ (M₁ / ki)) (norm_nonneg (x 0 - y_star))
    have h3 := mul_le_mul_of_nonneg_right (le_max_right M₁ (M₁ / ki)) (norm_nonneg u_star)
    linarith [show M₁ * (ki⁻¹ * ‖u_star‖ + ‖x 0 - y_star‖) =
      M₁ * ‖x 0 - y_star‖ + (M₁ / ki) * ‖u_star‖ by ring]
  calc ‖x t - y_star‖ ≤ ‖z t‖ := hx_le_z
    _ ≤ M₁ * ‖z 0‖ * Real.exp (-lam * t) := hdecay
    _ ≤ M * (‖x 0 - y_star‖ + ‖u_star‖) * Real.exp (-lam * t) :=
        mul_le_mul_of_nonneg_right hz0_le (Real.exp_pos _).le
    _ = M * Real.exp (-lam * t) * (‖x 0 - y_star‖ + ‖u_star‖) := by ring

/-- **Global asymptotic PI regulation on `omegaPI`**: for `0 < L`, `0 < b_min`,
`(kp, ki) ∈ omegaPI L b_min`, `f ∈ funcSpacePI n L b_min`, setpoint `y_star`, and any closed-loop
PI solution `x`, one has `x(t) → y_star` as `t → +∞`. -/
theorem pi_global_regulation_of_mem_omegaPI {L b_min kp ki : ℝ}
    (hL : 0 < L) (hb : 0 < b_min) (hp : (kp, ki) ∈ omegaPI L b_min) {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : f ∈ funcSpacePI n L b_min) {y_star : EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : IsClosedLoopPISol f kp ki y_star x) :
    Filter.Tendsto x Filter.atTop (nhds y_star) := by
  obtain ⟨M, _, lam, hlam, hexp⟩ := pi_exponential_regulation_of_mem_omegaPI hL hb hp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set C : ℝ := M * (‖x 0 - y_star‖ + ‖equilibriumInputPI hb hf y_star‖)
  have hlim : Filter.Tendsto (fun t : ℝ ↦ C * Real.exp (-lam * t)) Filter.atTop (nhds 0) := by
    have hexp0 := Real.tendsto_exp_neg_atTop_nhds_zero.comp (Filter.tendsto_id.const_mul_atTop hlam)
    simpa only [Function.comp_def, id_eq, mul_zero, neg_mul] using tendsto_const_nhds.mul hexp0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  simpa only [C, mul_right_comm] using hexp n hf y_star x hx t ht

/-- **Concrete two-dimensional MIMO PI regulation instantiation**: the coupled non-affine plant
`coupledPIPlant2D ∈ funcSpacePI 2 1 1` with nonsymmetric input Jacobian is globally regulated to
every setpoint `y_star : EuclideanSpace ℝ (Fin 2)` from every initial state `x₀` by gains
`(kp, ki) = (3, 1) ∈ omegaPI 1 1`. -/
theorem coupledPIPlant2D_pi_global_regulation (y_star x₀ : EuclideanSpace ℝ (Fin 2)) :
    (3, 1) ∈ omegaPI 1 1 ∧
      ∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
        IsClosedLoopPISol coupledPIPlant2D 3 1 y_star x ∧ x 0 = x₀ ∧
          (∀ y : ℝ → EuclideanSpace ℝ (Fin 2),
            IsClosedLoopPISol coupledPIPlant2D 3 1 y_star y → y 0 = x₀ →
              Set.EqOn y x (Set.Ici 0)) ∧
          Filter.Tendsto x Filter.atTop (nhds y_star) := by
  have hp : ((3 : ℝ), (1 : ℝ)) ∈ omegaPI 1 1 := by rw [mem_omegaPI_iff]; norm_num
  obtain ⟨x, hx, hx0, huniq⟩ := existsUnique_isClosedLoopPISol_of_mem_omegaPI
    one_pos one_pos hp coupledPIPlant2D_mem_funcSpacePI y_star x₀
  exact ⟨hp, x, hx, hx0, huniq,
    pi_global_regulation_of_mem_omegaPI one_pos one_pos hp coupledPIPlant2D_mem_funcSpacePI hx⟩

/-- **Counterexample at `t = 0` to the unscaled prefactor `√(λ_max(P) / λ_min(P))` when
`0 < ki < 1`**: for `n = 1`, `L = 1`, `b_min = 1`, `kp = 3`, and `ki = 1 / 100`, one has
`(kp, ki) ∈ omegaPI L b_min`, the affine plant `f(x, u) = x + u - single 0 1` lies in
`funcSpacePI 1 L b_min` with unique equilibrium input `u_star = single 0 1` at `y_star = 0`, and
the global closed-loop PI trajectory `x` starting at `x 0 = 0` violates the intermediate bound
`‖z(0)‖ ≤ √(λ_max(P) / λ_min(P)) (‖x(0) - y_star‖ + ‖u_star‖)`. -/
theorem not_norm_piErrorCurve_zero_le_sqrt_cond_of_small_ki :
    let L : ℝ := 1; let b_min : ℝ := 1; let kp : ℝ := 3; let ki : ℝ := 1 / 100
    let y_star : EuclideanSpace ℝ (Fin 1) := 0
    let u_star : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun p ↦ p.1 + p.2 - u_star
    let hH := isHermitian_piLyapunovP 1 b_min kp ki
    let M_paper : ℝ := Real.sqrt (maxEig hH / minEig hH)
    0 < L ∧ 0 < b_min ∧ (kp, ki) ∈ omegaPI L b_min ∧ (piLyapunovP 1 b_min kp ki).PosDef ∧
      f ∈ funcSpacePI 1 L b_min ∧ f (y_star, u_star) = 0 ∧
      (∀ u : EuclideanSpace ℝ (Fin 1), f (y_star, u) = 0 ↔ u = u_star) ∧
      ∃ x : ℝ → EuclideanSpace ℝ (Fin 1),
        IsClosedLoopPISol f kp ki y_star x ∧ x 0 = 0 ∧
          Filter.Tendsto x Filter.atTop (nhds y_star) ∧
          ¬ (‖piErrorCurve ki y_star u_star x 0‖ ≤ M_paper * (‖x 0 - y_star‖ + ‖u_star‖)) := by
  dsimp only
  set u_star : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  set f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun p ↦ p.1 + p.2 - u_star
  have hp : ((3 : ℝ), (1 / 100 : ℝ)) ∈ omegaPI 1 1 := by rw [mem_omegaPI_iff]; norm_num
  have hP : (piLyapunovP 1 1 3 (1 / 100)).PosDef := posDef_piLyapunovP one_pos one_pos hp 1
  have hf : f ∈ funcSpacePI 1 1 1 := by
    rw [mem_funcSpacePI_iff]
    refine ⟨by dsimp [f]; fun_prop, fun x u ↦ ?_, fun x u ↦ ?_⟩
    · have hfd : HasFDerivAt (fun z ↦ f (z, u))
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) x := by
        simpa [f, add_sub_assoc] using (hasFDerivAt_id (𝕜 := ℝ) x).add_const (u - u_star)
      rw [partialJacState_def, matOpNorm_jacobianMat, hfd.fderiv, ContinuousLinearMap.norm_id]
    · have hfd : HasFDerivAt (fun z ↦ f (x, z))
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) u := by
        simpa [f, add_sub_assoc] using ((hasFDerivAt_id (𝕜 := ℝ) u).sub_const u_star).const_add x
      have hmat : partialJacInput f x u = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0, partialJacInput_def,
          jacobianMat_apply_eq_fderiv, hfd.fderiv]; simp
      rw [hmat, symmPart_one, one_smul]
  obtain ⟨x, hx, hx0, _⟩ := existsUnique_isClosedLoopPISol_of_mem_omegaPI one_pos one_pos hp hf 0 0
  refine ⟨one_pos, one_pos, hp, hP, hf, by simp, fun u ↦ by simp [sub_eq_zero],
    x, hx, hx0, pi_global_regulation_of_mem_omegaPI one_pos one_pos hp hf hx, fun hle ↦ ?_⟩
  set hH := isHermitian_piLyapunovP 1 1 3 (1 / 100)
  have hmin : (1 / 20 : ℝ) ≤ minEig hH := by
    rw [smul_one_le_of_le_minEig, Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hH.sub (by simp [Matrix.IsHermitian]), fun v ↦ ?_⟩
    simp only [piLyapunovP_def, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.mulVec, Matrix.sub_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply, Sum.inl.injEq,
      Sum.inr.injEq, reduceCtorEq, ↓reduceIte, Pi.star_apply, star_trivial, smul_eq_mul]
    nlinarith [sq_nonneg (v (Sum.inl 0) + v (Sum.inr 0)), sq_nonneg (v (Sum.inr 0))]
  have hmax : maxEig hH ≤ 4 := by
    have h1_act (w : EuclideanSpace ℝ (Fin 1)) :
        (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin w = w := by
      ext i; simp [Matrix.toEuclideanLin]
    rw [← matOpNorm_eq_maxEig_of_posSemidef hP.posSemidef, matOpNorm_le_iff _ (by norm_num)]
    intro z; rw [← vec2_fstVec2_sndVec2 z, piLyapunovP_def, toEuclideanLin_fromBlocks_vec2]
    simp only [map_smul, LinearMap.smul_apply, h1_act]
    rw [show (2 : ℝ) * 3 * (1 / 100) * 1 = 3 / 50 by norm_num]
    refine (norm_vec2_le_add_norm _ _).trans ?_
    have h2 := norm_add_le ((3 / 50 : ℝ) • fstVec2 z) ((1 / 100 : ℝ) • sndVec2 z)
    have h3 := norm_add_le ((1 / 100 : ℝ) • fstVec2 z) ((3 : ℝ) • sndVec2 z)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by norm_num), abs_of_pos (by norm_num)] at h2 h3
    linarith [h2, h3, norm_le_norm_vec2_left (fstVec2 z) (sndVec2 z),
      norm_le_norm_vec2_right (fstVec2 z) (sndVec2 z),
      norm_nonneg (vec2 (fstVec2 z) (sndVec2 z))]
  have hu_norm : ‖u_star‖ = 1 := by simp [u_star]
  have hz0 : 100 ≤ ‖piErrorCurve (1 / 100) 0 u_star x 0‖ := by
    rw [piErrorCurve_zero]; refine le_trans ?_ (norm_le_norm_vec2_left _ _)
    rw [norm_neg, norm_smul, Real.norm_eq_abs, hu_norm]; norm_num
  have h100 : 100 ≤ Real.sqrt (maxEig hH / minEig hH) := by simpa [hx0, hu_norm] using hz0.trans hle
  have hsq : (100 : ℝ) ^ 2 ≤ maxEig hH / minEig hH :=
    (pow_le_pow_left₀ (by norm_num) h100 2).trans_eq
      (Real.sq_sqrt (div_nonneg (maxEig_pos_of_posDef hP).le (minEig_pos_of_posDef hP).le))
  have hdiv := (le_div_iff₀ (minEig_pos_of_posDef hP)).mp hsq
  nlinarith

end MIMOPIRegulation

/-! ### 4. Scalar (`n = 1`) PI Sufficiency on `omegaPIPrime` via Planar Markus–Yamabe -/

section ScalarPISufficiency

private def fin1BlockEquivFin2 :
    EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun w ↦ WithLp.toLp 2 ![fstVec2 w 0, sndVec2 w 0]
      invFun := fun z ↦ vec2 (EuclideanSpace.single 0 (z 0)) (EuclideanSpace.single 0 (z 1))
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp
      left_inv := fun w ↦ by
        ext (i | j)
        · rw [Subsingleton.elim i 0]; simp
        · rw [Subsingleton.elim j 0]; simp
      right_inv := fun z ↦ by ext i; fin_cases i <;> simp }

private lemma abs_entry_le_matOpNorm_fin1 (M : Matrix (Fin 1) (Fin 1) ℝ) :
    |M 0 0| ≤ matOpNorm M := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hact : (M.toEuclideanLin e₀) 0 = M 0 0 := by
    simp [e₀, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
  calc |M 0 0| ≤ ‖M.toEuclideanLin e₀‖ := by
        rw [← hact, ← Real.norm_eq_abs]; exact PiLp.norm_apply_le (M.toEuclideanLin e₀) 0
    _ ≤ matOpNorm M * ‖e₀‖ := norm_toEuclideanLin_le_matOpNorm M e₀
    _ = matOpNorm M := by rw [he₀, mul_one]

private lemma entry_le_of_symmPart_le_smul_one_fin1 {M : Matrix (Fin 1) (Fin 1) ℝ} {c : ℝ}
    (h : symmPart M ≤ c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) : M 0 0 ≤ c := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec] at h
  have hv := h.2 (fun _ : Fin 1 ↦ (1 : ℝ))
  simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Pi.star_apply, star_trivial, one_mul, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one, symmPart_apply] at hv
  linarith

/-- The planar (`2`-dimensional) closed-loop autonomous PI vector field
`(z₀, z₁) ↦ (z₁, g(z₁, k_i z₀ + k_p z₁))` on `EuclideanSpace ℝ (Fin 2)` for a scalar (`n = 1`)
first-order plant `f` shifted around `(y_star, u_star)`. -/
def scalarPIPlanarField
    (f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (kp ki : ℝ) (y_star u_star : EuclideanSpace ℝ (Fin 1))
    (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![z 1, shiftedPlant1st f y_star u_star
    (EuclideanSpace.single 0 (z 1), EuclideanSpace.single 0 (ki * z 0 + kp * z 1)) 0]

theorem scalarPIPlanarField_def
    (f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (kp ki : ℝ) (y_star u_star : EuclideanSpace ℝ (Fin 1)) (z : EuclideanSpace ℝ (Fin 2)) :
    scalarPIPlanarField f kp ki y_star u_star z =
      WithLp.toLp 2 ![z 1, shiftedPlant1st f y_star u_star
        (EuclideanSpace.single 0 (z 1), EuclideanSpace.single 0 (ki * z 0 + kp * z 1)) 0] := by
  rw [scalarPIPlanarField]

@[simp, grind =] theorem scalarPIPlanarField_apply_zero
    (f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (kp ki : ℝ) (y_star u_star : EuclideanSpace ℝ (Fin 1)) (z : EuclideanSpace ℝ (Fin 2)) :
    scalarPIPlanarField f kp ki y_star u_star z 0 = z 1 := by rw [scalarPIPlanarField]; rfl

@[simp, grind =] theorem scalarPIPlanarField_apply_one
    (f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (kp ki : ℝ) (y_star u_star : EuclideanSpace ℝ (Fin 1)) (z : EuclideanSpace ℝ (Fin 2)) :
    scalarPIPlanarField f kp ki y_star u_star z 1 =
      shiftedPlant1st f y_star u_star
        (EuclideanSpace.single 0 (z 1), EuclideanSpace.single 0 (ki * z 0 + kp * z 1)) 0 := by
  rw [scalarPIPlanarField]; rfl

private lemma scalarPIPlanarField_eq_conj
    (f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (kp ki : ℝ) (y_star u_star : EuclideanSpace ℝ (Fin 1)) :
    scalarPIPlanarField f kp ki y_star u_star =
      fun z ↦ fin1BlockEquivFin2
        (piErrorVectorField f kp ki y_star u_star (fin1BlockEquivFin2.symm z)) := by
  ext z i
  have hlin : ki • EuclideanSpace.single (0 : Fin 1) (z 0) +
      kp • EuclideanSpace.single (0 : Fin 1) (z 1) =
      EuclideanSpace.single (0 : Fin 1) (ki * z 0 + kp * z 1) := by
    ext j; rw [Subsingleton.elim j 0]; simp
  fin_cases i <;> simp [fin1BlockEquivFin2, piErrorVectorField_def, hlin]

/-- If `f` is of class `C¹`, then `scalarPIPlanarField f kp ki y_star u_star` is of class `C¹`. -/
theorem contDiff_scalarPIPlanarField
    {f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hf : ContDiff ℝ 1 f) (kp ki : ℝ) (y_star u_star : EuclideanSpace ℝ (Fin 1)) :
    ContDiff ℝ 1 (scalarPIPlanarField f kp ki y_star u_star) := by
  rw [scalarPIPlanarField_eq_conj]
  exact fin1BlockEquivFin2.contDiff.comp
    ((contDiff_piErrorVectorField hf kp ki y_star u_star).comp fin1BlockEquivFin2.symm.contDiff)

/-- If `f (y_star, u_star) = 0`, then `0` is an equilibrium of
`scalarPIPlanarField f kp ki y_star u_star`. -/
theorem scalarPIPlanarField_zero
    {f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (kp ki : ℝ) {y_star u_star : EuclideanSpace ℝ (Fin 1)} (h0 : f (y_star, u_star) = 0) :
    scalarPIPlanarField f kp ki y_star u_star 0 = 0 := by
  rw [scalarPIPlanarField_eq_conj]; dsimp only
  rw [map_zero, piErrorVectorField_zero kp ki h0, map_zero]

private lemma jacobianMat_scalarPIPlanarField_entries
    {f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hf : ContDiff ℝ 1 f) (kp ki : ℝ) (y_star u_star : EuclideanSpace ℝ (Fin 1))
    (z : EuclideanSpace ℝ (Fin 2)) :
    let g := shiftedPlant1st f y_star u_star
    let x₁ := EuclideanSpace.single (0 : Fin 1) (z 1)
    let w := EuclideanSpace.single (0 : Fin 1) (ki * z 0 + kp * z 1)
    let G := scalarPIPlanarField f kp ki y_star u_star
    jacobianMat G z 0 0 = 0 ∧
      jacobianMat G z 0 1 = 1 ∧
      jacobianMat G z 1 0 = ki * partialJacInput g x₁ w 0 0 ∧
      jacobianMat G z 1 1 = partialJacState g x₁ w 0 0 + kp * partialJacInput g x₁ w 0 0 := by
  dsimp only
  set g := shiftedPlant1st f y_star u_star; set G := scalarPIPlanarField f kp ki y_star u_star
  set x₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (z 1)
  set w : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (ki * z 0 + kp * z 1)
  have hG_diff : DifferentiableAt ℝ G z :=
    ((contDiff_scalarPIPlanarField hf kp ki y_star u_star).differentiable one_ne_zero) z
  have hg_diff : DifferentiableAt ℝ g (x₁, w) :=
    ((contDiff_shiftedPlant1st hf y_star u_star).differentiable one_ne_zero) (x₁, w)
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hgx : partialJacState g x₁ w 0 0 = fderiv ℝ g (x₁, w) (e₀, 0) 0 := by
    have hc : HasFDerivAt (fun v ↦ g (v, w))
        ((fderiv ℝ g (x₁, w)).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))) x₁ :=
      hg_diff.hasFDerivAt.comp x₁ (hasFDerivAt_prodMk_left x₁ w)
    rw [partialJacState_def, jacobianMat_apply_eq_fderiv, hc.fderiv]; rfl
  have hgu : partialJacInput g x₁ w 0 0 = fderiv ℝ g (x₁, w) (0, e₀) 0 := by
    have hc : HasFDerivAt (fun u ↦ g (x₁, u))
        ((fderiv ℝ g (x₁, w)).comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))) w :=
      hg_diff.hasFDerivAt.comp w (hasFDerivAt_prodMk_right x₁ w)
    rw [partialJacInput_def, jacobianMat_apply_eq_fderiv, hc.fderiv]; rfl
  have hrow1 (u : EuclideanSpace ℝ (Fin 2)) :
      deriv (fun s : ℝ ↦ G (z + s • u) 1) 0 =
        u 1 * partialJacState g x₁ w 0 0 +
          (ki * u 0 + kp * u 1) * partialJacInput g x₁ w 0 0 := by
    set c₁ : ℝ := u 1; set c₂ : ℝ := ki * u 0 + kp * u 1
    have hx_d : HasDerivAt (fun s : ℝ ↦ x₁ + (s * c₁) • e₀) (c₁ • e₀) 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const c₁).smul_const e₀).const_add x₁
    have hw_d : HasDerivAt (fun s : ℝ ↦ w + (s * c₂) • e₀) (c₂ • e₀) 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const c₂).smul_const e₀).const_add w
    have hcurve : HasDerivAt (fun s : ℝ ↦ (x₁ + (s * c₁) • e₀, w + (s * c₂) • e₀))
        (c₁ • e₀, c₂ • e₀) 0 := hx_d.prodMk hw_d
    have h0 : (x₁ + ((0 : ℝ) * c₁) • e₀, w + ((0 : ℝ) * c₂) • e₀) = (x₁, w) := by simp
    have hcoord : HasFDerivAt (fun p ↦ g p 0)
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp (fderiv ℝ g (x₁, w))) (x₁, w) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.comp _ hg_diff.hasFDerivAt
    rw [← h0] at hcoord
    have hd : HasDerivAt (fun s : ℝ ↦ g (x₁ + (s * c₁) • e₀, w + (s * c₂) • e₀) 0)
        (c₁ * partialJacState g x₁ w 0 0 + c₂ * partialJacInput g x₁ w 0 0) 0 := by
      refine (hcoord.comp_hasDerivAt 0 hcurve).congr_deriv ?_
      have hsp : (c₁ • e₀, c₂ • e₀) = c₁ • (e₀, (0 : EuclideanSpace ℝ (Fin 1))) + c₂ • (0, e₀) := by
        simp
      rw [ContinuousLinearMap.comp_apply, hsp, map_add, map_smul, map_smul, map_add, map_smul,
        map_smul, smul_eq_mul, smul_eq_mul, h0, hgx, hgu]; rfl
    have hfun : (fun s : ℝ ↦ G (z + s • u) 1) =
        fun s ↦ g (x₁ + (s * c₁) • e₀, w + (s * c₂) • e₀) 0 := funext fun s ↦ by
      have hp_eq : (EuclideanSpace.single (0 : Fin 1) ((z + s • u) 1),
          EuclideanSpace.single (0 : Fin 1) (ki * (z + s • u) 0 + kp * (z + s • u) 1)) =
          (x₁ + (s * c₁) • e₀, w + (s * c₂) • e₀) := by
        refine Prod.ext ?_ ?_
        · ext j; rw [Subsingleton.elim j 0]; simp [x₁, e₀, c₁]
        · ext j; rw [Subsingleton.elim j 0]; simp [w, e₀, c₂]; ring
      dsimp only [G, scalarPIPlanarField_apply_one]; change g _ 0 = g _ 0; rw [hp_eq]
    rw [hfun, hd.deriv]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [jacobianMat_apply_deriv hG_diff 0 0]
    have hconst : (fun s : ℝ ↦ G (z + s • EuclideanSpace.single 0 1) 0) = fun _ ↦ z 1 :=
      funext fun s ↦ by simp [G]
    rw [hconst, deriv_const]
  · rw [jacobianMat_apply_deriv hG_diff 0 1]
    have hlin : (fun s : ℝ ↦ G (z + s • EuclideanSpace.single 1 1) 0) = fun s ↦ z 1 + s :=
      funext fun s ↦ by simp [G]
    rw [hlin, ((hasDerivAt_id' (0 : ℝ)).const_add (z 1)).deriv]
  · rw [jacobianMat_apply_deriv hG_diff 1 0, hrow1 (EuclideanSpace.single 0 1)]; simp
  · rw [jacobianMat_apply_deriv hG_diff 1 1, hrow1 (EuclideanSpace.single 1 1)]; simp

/-- For `0 < L`, `0 < b_min`, `(kp, ki) ∈ omegaPIPrime L b_min`, and `f ∈ funcSpacePI 1 L b_min`,
the Jacobian trace of `scalarPIPlanarField f kp ki y_star u_star` is strictly negative at every
point in `ℝ²`. -/
theorem trace_jacobianMat_scalarPIPlanarField_neg {L b_min kp ki : ℝ}
    (hL : 0 < L) (hb : 0 < b_min) (hp : (kp, ki) ∈ omegaPIPrime L b_min)
    {f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hf : f ∈ funcSpacePI 1 L b_min) (y_star u_star : EuclideanSpace ℝ (Fin 1))
    (z : EuclideanSpace ℝ (Fin 2)) :
    (jacobianMat (scalarPIPlanarField f kp ki y_star u_star) z).trace < 0 := by
  have hkp : 0 < kp := pos_fst_of_mem_omegaPIPrime hL hb hp
  have hL_lt : L < kp * b_min := (mem_omegaPIPrime_iff.mp hp).1
  obtain ⟨h00, _, _, h11⟩ :=
    jacobianMat_scalarPIPlanarField_entries (mem_funcSpacePI_iff.mp hf).1 kp ki y_star u_star z
  have hgx := (le_abs_self _).trans ((abs_entry_le_matOpNorm_fin1 _).trans
    (matOpNorm_partialJacState_shiftedPlant1st_le hf y_star u_star
      (EuclideanSpace.single 0 (z 1)) (EuclideanSpace.single 0 (ki * z 0 + kp * z 1))))
  have hgu := entry_le_of_symmPart_le_smul_one_fin1
    (symmPart_partialJacInput_shiftedPlant1st_le hf y_star u_star
      (EuclideanSpace.single 0 (z 1)) (EuclideanSpace.single 0 (ki * z 0 + kp * z 1)))
  rw [Matrix.trace_fin_two, h00, h11]; nlinarith

/-- For `0 < b_min`, `(kp, ki) ∈ omegaPIPrime L b_min`, and `f ∈ funcSpacePI 1 L b_min`, the
Jacobian determinant of `scalarPIPlanarField f kp ki y_star u_star` is strictly positive at every
point in `ℝ²`. -/
theorem det_jacobianMat_scalarPIPlanarField_pos {L b_min kp ki : ℝ}
    (hb : 0 < b_min) (hp : (kp, ki) ∈ omegaPIPrime L b_min)
    {f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hf : f ∈ funcSpacePI 1 L b_min) (y_star u_star : EuclideanSpace ℝ (Fin 1))
    (z : EuclideanSpace ℝ (Fin 2)) :
    0 < (jacobianMat (scalarPIPlanarField f kp ki y_star u_star) z).det := by
  have hki : 0 < ki := (mem_omegaPIPrime_iff.mp hp).2
  obtain ⟨h00, h01, h10, _⟩ :=
    jacobianMat_scalarPIPlanarField_entries (mem_funcSpacePI_iff.mp hf).1 kp ki y_star u_star z
  have hgu := entry_le_of_symmPart_le_smul_one_fin1
    (symmPart_partialJacInput_shiftedPlant1st_le hf y_star u_star
      (EuclideanSpace.single 0 (z 1)) (EuclideanSpace.single 0 (ki * z 0 + kp * z 1)))
  rw [Matrix.det_fin_two, h00, h01, h10]; nlinarith [mul_pos hki hb]

/-- For `0 < L`, `0 < b_min`, `(kp, ki) ∈ omegaPIPrime L b_min`, and `f ∈ funcSpacePI 1 L b_min`,
the Jacobian matrix of `scalarPIPlanarField f kp ki y_star u_star` is Hurwitz stable at every point
in `ℝ²`. -/
theorem isHurwitzStable_jacobianMat_scalarPIPlanarField {L b_min kp ki : ℝ}
    (hL : 0 < L) (hb : 0 < b_min) (hp : (kp, ki) ∈ omegaPIPrime L b_min)
    {f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hf : f ∈ funcSpacePI 1 L b_min) (y_star u_star : EuclideanSpace ℝ (Fin 1))
    (z : EuclideanSpace ℝ (Fin 2)) :
    (jacobianMat (scalarPIPlanarField f kp ki y_star u_star) z).IsHurwitzStable :=
  (Matrix.isHurwitzStable_fin_two_iff _).mpr
    ⟨trace_jacobianMat_scalarPIPlanarField_neg hL hb hp hf y_star u_star z,
      det_jacobianMat_scalarPIPlanarField_pos hb hp hf y_star u_star z⟩

private lemma markus_yamabe_scalarPIPlanarField {L b_min kp ki : ℝ}
    (hL : 0 < L) (hb : 0 < b_min) (hp : (kp, ki) ∈ omegaPIPrime L b_min)
    {f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hf : f ∈ funcSpacePI 1 L b_min) (y_star : EuclideanSpace ℝ (Fin 1)) :
    let u_star := equilibriumInputPI hb hf y_star
    let G := scalarPIPlanarField f kp ki y_star u_star
    (∀ z₀ : EuclideanSpace ℝ (Fin 2), ∃ z : ℝ → EuclideanSpace ℝ (Fin 2),
      ODE.IsGlobalForwardODESol G Set.univ z₀ z) ∧
      ODE.IsGloballyAsymptoticallyStableIn G Set.univ 0 := by
  set u_star := equilibriumInputPI hb hf y_star; set G := scalarPIPlanarField f kp ki y_star u_star
  refine markus_yamabe_planar_zero
    (contDiff_scalarPIPlanarField (mem_funcSpacePI_iff.mp hf).1 kp ki y_star u_star)
    (scalarPIPlanarField_zero kp ki (equilibriumInputPI_spec hb hf y_star)) fun z ↦ ?_
  exact (ODE.forall_re_neg_of_charpoly_finTwo_iff (jacobianMat G z)).mpr
    ⟨trace_jacobianMat_scalarPIPlanarField_neg hL hb hp hf y_star u_star z,
      det_jacobianMat_scalarPIPlanarField_pos hb hp hf y_star u_star z⟩

/-- **Scalar (`n = 1`) PI sufficiency on `omegaPIPrime` (trajectory convergence)**: for `0 < L`,
`0 < b_min`, `(kp, ki) ∈ omegaPIPrime L b_min`, `f ∈ funcSpacePI 1 L b_min`, setpoint `y_star`, and
every closed-loop PI solution `x`, one has `x(t) → y_star` as `t → +∞`. -/
theorem pi_scalar_tendsto_of_mem_omegaPIPrime {L b_min kp ki : ℝ}
    (hL : 0 < L) (hb : 0 < b_min) (hp : (kp, ki) ∈ omegaPIPrime L b_min)
    {f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hf : f ∈ funcSpacePI 1 L b_min) {y_star : EuclideanSpace ℝ (Fin 1)}
    {x : ℝ → EuclideanSpace ℝ (Fin 1)} (hx : IsClosedLoopPISol f kp ki y_star x) :
    Filter.Tendsto x Filter.atTop (nhds y_star) := by
  have hki : 0 < ki := (mem_omegaPIPrime_iff.mp hp).2
  set u_star := equilibriumInputPI hb hf y_star; set G := scalarPIPlanarField f kp ki y_star u_star
  have hgas := (markus_yamabe_scalarPIPlanarField hL hb hp hf y_star).2
  have hw_sol := isGlobalForwardODESol_piErrorCurve_of_isClosedLoopPISol hki.ne'
    (u_star := u_star) hx
  let z_2d : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    fin1BlockEquivFin2 (piErrorCurve ki y_star u_star x t)
  have hz_sol : ODE.IsGlobalForwardODESol G Set.univ (z_2d 0) z_2d := by
    have h := hw_sol.comp_continuousLinearEquiv fin1BlockEquivFin2
    rw [← scalarPIPlanarField_eq_conj] at h; exact ⟨rfl, h.2.1, h.2.2⟩
  have hz_lim : Filter.Tendsto z_2d Filter.atTop (nhds 0) :=
    (ODE.isGloballyAsymptoticallyStableIn_iff.mp hgas).2.2 z_2d hz_sol (Set.mem_univ _)
  have hw_lim : Filter.Tendsto (piErrorCurve ki y_star u_star x) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, z_2d, ContinuousLinearEquiv.symm_apply_apply, map_zero] using
      (fin1BlockEquivFin2.symm.continuous.tendsto 0).comp hz_lim
  have he_lim : Filter.Tendsto (fun t ↦ y_star - x t) Filter.atTop (nhds 0) := by
    have hc := ((sndVec2CLM 1).continuous.tendsto 0).comp hw_lim
    have hfun : ((sndVec2CLM 1) ∘ piErrorCurve ki y_star u_star x) = fun t ↦ y_star - x t :=
      funext fun t ↦ sndVec2_piErrorCurve ki y_star u_star x t
    rwa [hfun, map_zero] at hc
  simpa only [Function.comp_def, sub_sub_cancel, sub_zero] using
    (tendsto_const_nhds.sub he_lim : Filter.Tendsto (fun t ↦ y_star - (y_star - x t)) _ _)

/-- **Scalar (`n = 1`) PI sufficiency on `omegaPIPrime` (global existence, uniqueness, and
regulation)**: for `0 < L`, `0 < b_min`, `(kp, ki) ∈ omegaPIPrime L b_min`,
`f ∈ funcSpacePI 1 L b_min`, setpoint `y_star`, and initial state `x₀`, there exists a closed-loop
PI solution `x` with `x 0 = x₀`, unique on `[0, ∞)`, satisfying `x(t) → y_star` as `t → +∞`. -/
theorem pi_scalar_existsUnique_and_tendsto_of_mem_omegaPIPrime {L b_min kp ki : ℝ}
    (hL : 0 < L) (hb : 0 < b_min) (hp : (kp, ki) ∈ omegaPIPrime L b_min)
    {f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hf : f ∈ funcSpacePI 1 L b_min) (y_star x₀ : EuclideanSpace ℝ (Fin 1)) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 1),
      IsClosedLoopPISol f kp ki y_star x ∧ x 0 = x₀ ∧
        (∀ y : ℝ → EuclideanSpace ℝ (Fin 1),
          IsClosedLoopPISol f kp ki y_star y → y 0 = x₀ → Set.EqOn y x (Set.Ici 0)) ∧
        Filter.Tendsto x Filter.atTop (nhds y_star) := by
  have hki : 0 < ki := (mem_omegaPIPrime_iff.mp hp).2
  have hf_cont : ContDiff ℝ 1 f := (mem_funcSpacePI_iff.mp hf).1
  set u_star := equilibriumInputPI hb hf y_star; set G := scalarPIPlanarField f kp ki y_star u_star
  let w₀ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := vec2 (-(ki⁻¹ • u_star)) (y_star - x₀)
  obtain ⟨z_2d, hz_2d⟩ :=
    (markus_yamabe_scalarPIPlanarField hL hb hp hf y_star).1 (fin1BlockEquivFin2 w₀)
  have hz_block : ODE.IsGlobalForwardODESol (piErrorVectorField f kp ki y_star u_star) Set.univ w₀
      (fun t ↦ fin1BlockEquivFin2.symm (z_2d t)) := by
    have h := hz_2d.comp_continuousLinearEquiv fin1BlockEquivFin2.symm
    simp only [ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.symm_apply_apply] at h
    have hconj : (fun y ↦ fin1BlockEquivFin2.symm (G (fin1BlockEquivFin2 y))) =
        piErrorVectorField f kp ki y_star u_star :=
      funext fun y ↦ by ext i; simp [G, scalarPIPlanarField_eq_conj]
    rwa [hconj] at h
  obtain ⟨hx, hx0, _⟩ :=
    isClosedLoopPISol_of_isGlobalForwardODESol_piErrorVectorField hki.ne' hz_block
  exact ⟨_, hx, hx0,
    fun y hy hy0 ↦ eqOn_Ici_of_isClosedLoopPISol hf_cont hy hx (hy0.trans hx0.symm),
    pi_scalar_tendsto_of_mem_omegaPIPrime hL hb hp hf hx⟩

end ScalarPISufficiency

/-! ### 5. Scalar (`n = 1`) PI Necessity of `omegaPIPrime` and Necessary-and-Sufficient Laws -/

section ScalarPINecessity

/-- Linear one-dimensional test plant `(x, u) ↦ L • x + b_min • u` in `funcSpacePI 1 L b_min` used
to establish necessity of `omegaPIPrime L b_min`. -/
def linearPIPlant1D (L b_min : ℝ)
    (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  L • p.1 + b_min • p.2

theorem linearPIPlant1D_def (L b_min : ℝ)
    (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    linearPIPlant1D L b_min p = L • p.1 + b_min • p.2 := by rw [linearPIPlant1D]

@[simp, grind =] theorem linearPIPlant1D_apply (L b_min : ℝ) (x u : EuclideanSpace ℝ (Fin 1)) :
    linearPIPlant1D L b_min (x, u) = L • x + b_min • u := by rw [linearPIPlant1D]

/-- For `0 ≤ L` and any `b_min : ℝ`, the linear scalar plant `linearPIPlant1D L b_min` belongs to
`funcSpacePI 1 L b_min`. -/
theorem linearPIPlant1D_mem_funcSpacePI {L b_min : ℝ} (hL : 0 ≤ L) :
    linearPIPlant1D L b_min ∈ funcSpacePI 1 L b_min := by
  rw [mem_funcSpacePI_iff]
  have hfun : linearPIPlant1D L b_min = fun p ↦ L • p.1 + b_min • p.2 :=
    funext fun p ↦ linearPIPlant1D_def L b_min p
  refine ⟨by rw [hfun]; fun_prop, fun x u ↦ ?_, fun x u ↦ ?_⟩
  · have hfd : HasFDerivAt (fun z ↦ linearPIPlant1D L b_min (z, u))
        (L • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) x := by
      simpa [linearPIPlant1D_apply] using
        ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul L).add_const (b_min • u)
    rw [partialJacState_def, matOpNorm_jacobianMat, hfd.fderiv, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hL, ContinuousLinearMap.norm_id, mul_one]
  · have hfd : HasFDerivAt (fun z ↦ linearPIPlant1D L b_min (x, z))
        (b_min • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) u := by
      simpa [linearPIPlant1D_apply] using
        ((hasFDerivAt_id (𝕜 := ℝ) u).const_smul b_min).const_add (L • x)
    have hmat : partialJacInput (linearPIPlant1D L b_min) x u =
        b_min • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0, partialJacInput_def,
        jacobianMat_apply_eq_fderiv, hfd.fderiv]; simp
    rw [hmat, symmPart_smul, symmPart_one]

private lemma hasDerivAt_exp_const_mul (c t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (c * u)) (c * Real.exp (c * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id' t).const_mul c).exp

private lemma not_tendsto_zero_of_exists_ge_pos {e : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hge : ∀ N : ℝ, ∃ t ≥ N, c ≤ e t) : ¬ Filter.Tendsto e Filter.atTop (nhds 0) := fun hlim ↦ by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds (half_pos hc)))
  obtain ⟨t, htN, hct⟩ := hge N
  linarith [hN t htN]

private lemma isClosedLoopPISol_linearPIPlant1D_of_scalar {L b_min kp ki y_s : ℝ}
    {e₀ e : ℝ → ℝ} (he₀_zero : e₀ 0 = 0) (he₀_deriv : ∀ t : ℝ, HasDerivAt e₀ (e t) t)
    (he_deriv : ∀ t : ℝ, HasDerivAt e ((L - b_min * kp) * e t - b_min * ki * e₀ t - L * y_s) t)
    (hne_lim : ¬ Filter.Tendsto e Filter.atTop (nhds 0)) :
    let y_star : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 y_s
    let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ EuclideanSpace.single 0 (y_s - e t)
    IsClosedLoopPISol (linearPIPlant1D L b_min) kp ki y_star x ∧
      ¬ Filter.Tendsto x Filter.atTop (nhds y_star) := by
  intro y_star x
  let e_vec : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hsingle (r : ℝ) : EuclideanSpace.single (0 : Fin 1) r = r • e_vec := by
    ext i; rw [Subsingleton.elim i 0]; simp [e_vec]
  have he_cont : Continuous e := continuous_iff_continuousAt.mpr fun t ↦ (he_deriv t).continuousAt
  have hx_eq : x = fun t ↦ (y_s - e t) • e_vec := funext fun t ↦ hsingle (y_s - e t)
  have hx_cont : Continuous x := hx_eq ▸ (continuous_const.sub he_cont).smul continuous_const
  have hint (t : ℝ) : ∫ s in (0 : ℝ)..t, (y_star - x s) = (e₀ t) • e_vec := by
    have herr : (fun s ↦ y_star - x s) = fun s ↦ (e s) • e_vec := funext fun s ↦ by
      dsimp [y_star, x]; rw [hsingle y_s, hsingle (y_s - e s), ← sub_smul, sub_sub_cancel]
    rw [herr, intervalIntegral.integral_smul_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ he₀_deriv s)
        (he_cont.intervalIntegrable 0 t), he₀_zero, sub_zero]
  refine ⟨isClosedLoopPISol_iff.mpr ⟨hx_cont.continuousOn, fun t _ ↦ ?_⟩, fun hlim ↦ hne_lim ?_⟩
  · have hx_d : HasDerivAt x
        ((-((L - b_min * kp) * e t - b_min * ki * e₀ t - L * y_s)) • e_vec) t := by
      rw [hx_eq]
      simpa only [zero_sub] using ((hasDerivAt_const t y_s).fun_sub (he_deriv t)).smul_const e_vec
    refine hx_d.hasDerivWithinAt.congr_deriv ?_
    rw [piControlLaw_def, hint t]; dsimp [y_star, x]
    rw [hsingle y_s, hsingle (y_s - e t), linearPIPlant1D_apply]
    ext i; rw [Subsingleton.elim i 0]; simp [e_vec]; ring
  · have hcoord : Filter.Tendsto (fun t ↦ y_s - e t) Filter.atTop (nhds y_s) := by
      simpa [Function.comp_def, y_star, x] using
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.tendsto y_star).comp hlim
    simpa only [Function.comp_def, sub_sub_cancel, sub_self] using
      (tendsto_const_nhds.sub hcoord : Filter.Tendsto (fun t ↦ y_s - (y_s - e t)) _ _)

/-- **Necessity Case (i) (`ki = 0`)**: when `0 < L` and `ki = 0`, for `y_star = single 0 1` and
`x₀ = y_star`, there exists an explicit closed-loop PI solution `x` of `linearPIPlant1D L b_min`
with `x 0 = x₀` that fails to converge to `y_star` as `t → +∞`. -/
theorem exists_not_tendsto_isClosedLoopPISol_of_ki_eq_zero {L b_min kp : ℝ} (hL : 0 < L) :
    let y_star : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 1),
      IsClosedLoopPISol (linearPIPlant1D L b_min) kp 0 y_star x ∧
        x 0 = y_star ∧ ¬ Filter.Tendsto x Filter.atTop (nhds y_star) := by
  intro y_star
  set τ : ℝ := L - b_min * kp
  by_cases hτ : τ = 0
  · let e₀ : ℝ → ℝ := fun t ↦ -(L / 2) * t ^ 2; let e : ℝ → ℝ := fun t ↦ -L * t
    have he₀_d : ∀ t : ℝ, HasDerivAt e₀ (e t) t := fun t ↦
      (((hasDerivAt_id' t).pow 2).const_mul (-(L / 2))).congr_deriv (by dsimp [e]; ring)
    have he_d : ∀ t : ℝ, HasDerivAt e ((L - b_min * kp) * e t - b_min * 0 * e₀ t - L * 1) t :=
      fun t ↦ ((hasDerivAt_id' t).const_mul (-L)).congr_deriv
        (by simp only [show L - b_min * kp = τ from rfl, hτ]; ring)
    have hne : ¬ Filter.Tendsto e Filter.atTop (nhds 0) := fun hlim ↦
      not_tendsto_zero_of_exists_ge_pos (e := fun t ↦ -e t) hL
        (fun N ↦ ⟨max 1 N, le_max_right 1 N, by dsimp [e]; nlinarith [le_max_left 1 N]⟩)
        (by simpa using hlim.neg)
    obtain ⟨hx, hnt⟩ := isClosedLoopPISol_linearPIPlant1D_of_scalar (L := L) (b_min := b_min)
      (kp := kp) (ki := 0) (y_s := 1) (by simp [e₀]) he₀_d he_d hne
    exact ⟨_, hx, by simp [e, y_star], hnt⟩
  · let e₀ : ℝ → ℝ := fun t ↦ (L / τ) * (t - (Real.exp (τ * t) - 1) / τ)
    let e : ℝ → ℝ := fun t ↦ (L / τ) * (1 - Real.exp (τ * t))
    have he₀_d : ∀ t : ℝ, HasDerivAt e₀ (e t) t := fun t ↦
      (((hasDerivAt_id' t).sub (((hasDerivAt_exp_const_mul τ t).sub_const 1).div_const τ)).const_mul
        (L / τ)).congr_deriv (by dsimp [e]; field_simp [hτ])
    have he_d : ∀ t : ℝ, HasDerivAt e ((L - b_min * kp) * e t - b_min * 0 * e₀ t - L * 1) t :=
      fun t ↦ (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_exp_const_mul τ t)).const_mul
        (L / τ)).congr_deriv
        (by simp only [show L - b_min * kp = τ from rfl, e]; field_simp [hτ]; ring)
    have hne : ¬ Filter.Tendsto e Filter.atTop (nhds 0) := fun hlim ↦ by
      rcases lt_or_gt_of_ne hτ with hτ_neg | hτ_pos
      · have hexp0 : Filter.Tendsto (fun t : ℝ ↦ Real.exp (τ * t)) Filter.atTop (nhds 0) :=
          Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg hτ_neg)
        have hlim2 : Filter.Tendsto e Filter.atTop (nhds (L / τ)) := by
          simpa [e] using (tendsto_const_nhds (x := L / τ)).mul
            ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp0)
        exact div_ne_zero hL.ne' hτ (tendsto_nhds_unique hlim2 hlim)
      · refine not_tendsto_zero_of_exists_ge_pos (div_pos hL hτ_pos) (fun N ↦ ?_)
          (by simpa using hlim.neg)
        let T : ℝ := max N (1 / τ)
        have hτT : 1 ≤ τ * T := by
          have hm := mul_le_mul_of_nonneg_left (le_max_right N (1 / τ)) hτ_pos.le
          rwa [mul_one_div_cancel hτ_pos.ne'] at hm
        have hexpT : 2 ≤ Real.exp (τ * T) := by linarith [Real.add_one_le_exp (τ * T)]
        refine ⟨T, le_max_left N (1 / τ), ?_⟩
        dsimp [e]; nlinarith [mul_le_mul_of_nonneg_left
          (show 1 ≤ Real.exp (τ * T) - 1 by linarith) (div_pos hL hτ_pos).le]
    obtain ⟨hx, hnt⟩ := isClosedLoopPISol_linearPIPlant1D_of_scalar (L := L) (b_min := b_min)
      (kp := kp) (ki := 0) (y_s := 1) (by simp [e₀]) he₀_d he_d hne
    exact ⟨_, hx, by simp [e, y_star], hnt⟩

private lemma exists_scalar_not_tendsto_second_order {τ δ : ℝ}
    (hcase : δ < 0 ∨ (0 < δ ∧ 0 ≤ τ)) :
    ∃ e₀ e : ℝ → ℝ, e₀ 0 = 0 ∧ e 0 = 1 ∧
      (∀ t : ℝ, HasDerivAt e₀ (e t) t) ∧
      (∀ t : ℝ, HasDerivAt e (τ * e t - δ * e₀ t) t) ∧
      ¬ Filter.Tendsto e Filter.atTop (nhds 0) := by
  set Δ : ℝ := τ ^ 2 - 4 * δ
  rcases lt_trichotomy Δ 0 with hΔ_neg | hΔ_zero | hΔ_pos
  · have hτ_nn : 0 ≤ τ := by
      rcases hcase with hδ_neg | ⟨_, hτ0⟩
      · exfalso; dsimp [Δ] at hΔ_neg; nlinarith [sq_nonneg τ]
      · exact hτ0
    set σ : ℝ := τ / 2; set ω : ℝ := Real.sqrt (-Δ) / 2
    have hσ_nn : 0 ≤ σ := by dsimp [σ]; positivity
    have hω_pos : 0 < ω := half_pos (Real.sqrt_pos.mpr (neg_pos.mpr hΔ_neg))
    have hω_sq : σ ^ 2 + ω ^ 2 = δ := by
      have hnn : 0 ≤ -(τ ^ 2 - 4 * δ) := by dsimp [Δ] at hΔ_neg; linarith
      simp only [σ, ω, Δ, div_pow, Real.sq_sqrt hnn]; ring
    let e₀ : ℝ → ℝ := fun t ↦ Real.exp (σ * t) * Real.sin (ω * t) / ω
    let e : ℝ → ℝ := fun t ↦ Real.exp (σ * t) * (Real.cos (ω * t) + (σ / ω) * Real.sin (ω * t))
    have hsin_d (t : ℝ) : HasDerivAt (fun u ↦ Real.sin (ω * u)) (ω * Real.cos (ω * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id' t).const_mul ω).sin
    have hcos_d (t : ℝ) : HasDerivAt (fun u ↦ Real.cos (ω * u)) (-(ω * Real.sin (ω * t))) t := by
      simpa [mul_comm] using ((hasDerivAt_id' t).const_mul ω).cos
    refine ⟨e₀, e, by simp [e₀], by simp [e],
      fun t ↦ (((hasDerivAt_exp_const_mul σ t).mul (hsin_d t)).div_const ω).congr_deriv
        (by dsimp [e]; field_simp [hω_pos.ne']; ring),
      fun t ↦ ((hasDerivAt_exp_const_mul σ t).mul
        ((hcos_d t).add ((hsin_d t).const_mul (σ / ω)))).congr_deriv
        (by rw [show τ = 2 * σ by dsimp [σ]; ring, ← hω_sq]
            dsimp [e₀, e]; field_simp [hω_pos.ne']; ring),
      not_tendsto_zero_of_exists_ge_pos one_pos fun N ↦ ?_⟩
    have h2pi : 0 < 2 * Real.pi := by positivity
    let k : ℕ := ⌈N * ω / (2 * Real.pi)⌉₊; let t_k : ℝ := (k : ℝ) * (2 * Real.pi) / ω
    have hceil : N * ω ≤ (k : ℝ) * (2 * Real.pi) :=
      (div_le_iff₀ h2pi).mp (Nat.le_ceil (N * ω / (2 * Real.pi)))
    have ht_k_nn : 0 ≤ t_k := by dsimp [t_k]; positivity
    have hmul_ω : ω * t_k = (k : ℝ) * (2 * Real.pi) := by dsimp [t_k]; field_simp [hω_pos.ne']
    have hsin_k : Real.sin (ω * t_k) = 0 := by
      rw [hmul_ω, ← zero_add ((k : ℝ) * (2 * Real.pi)),
        (Real.sin_periodic.nat_mul k) 0, Real.sin_zero]
    have hcos_k : Real.cos (ω * t_k) = 1 := by
      rw [hmul_ω, ← zero_add ((k : ℝ) * (2 * Real.pi)),
        (Real.cos_periodic.nat_mul k) 0, Real.cos_zero]
    refine ⟨t_k, (le_div_iff₀ hω_pos).mpr (by linarith), ?_⟩
    dsimp [e]; rw [hsin_k, hcos_k, mul_zero, add_zero, mul_one]
    exact Real.one_le_exp (mul_nonneg hσ_nn ht_k_nn)
  · have hτ_pos : 0 < τ := by
      rcases hcase with hδ_neg | ⟨hδ_pos, hτ0⟩
      · exfalso; dsimp [Δ] at hΔ_zero; nlinarith [sq_nonneg τ]
      · refine lt_of_le_of_ne hτ0 fun h0 ↦ ?_
        dsimp [Δ] at hΔ_zero; rw [← h0] at hΔ_zero; linarith
    set r : ℝ := τ / 2; have hr_pos : 0 < r := half_pos hτ_pos
    have hr_sq : r ^ 2 = δ := by dsimp [r]; dsimp [Δ] at hΔ_zero; linarith
    let e₀ : ℝ → ℝ := fun t ↦ t * Real.exp (r * t)
    let e : ℝ → ℝ := fun t ↦ (1 + r * t) * Real.exp (r * t)
    refine ⟨e₀, e, by simp [e₀], by simp [e],
      fun t ↦ ((hasDerivAt_id' t).mul (hasDerivAt_exp_const_mul r t)).congr_deriv
        (by dsimp [e]; ring),
      fun t ↦ ((((hasDerivAt_id' t).const_mul r).const_add 1).mul
        (hasDerivAt_exp_const_mul r t)).congr_deriv
        (by rw [show τ = 2 * r by dsimp [r]; ring, ← hr_sq]; dsimp [e₀, e]; ring),
      not_tendsto_zero_of_exists_ge_pos one_pos fun N ↦ ⟨max 0 N, le_max_right 0 N, ?_⟩⟩
    have hT0 : 0 ≤ max 0 N := le_max_left 0 N
    have h1 : 1 ≤ 1 + r * max 0 N := le_add_of_nonneg_right (mul_nonneg hr_pos.le hT0)
    have h2 : 1 ≤ Real.exp (r * max 0 N) := Real.one_le_exp (mul_nonneg hr_pos.le hT0)
    dsimp [e]; nlinarith
  · set s : ℝ := Real.sqrt Δ; have hs_pos : 0 < s := Real.sqrt_pos.mpr hΔ_pos
    have hs_sq : s ^ 2 = τ ^ 2 - 4 * δ := Real.sq_sqrt hΔ_pos.le
    set r₁ : ℝ := (τ + s) / 2; set r₂ : ℝ := (τ - s) / 2
    have hr₁_pos : 0 < r₁ := by
      rcases hcase with hδ_neg | ⟨_, hτ0⟩
      · have hs_gt : |τ| < s := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg τ) (by dsimp [Δ]; linarith)
        dsimp [r₁]; linarith [neg_le_abs τ]
      · dsimp [r₁]; positivity
    let e₀ : ℝ → ℝ := fun t ↦ (Real.exp (r₁ * t) - Real.exp (r₂ * t)) / s
    let e : ℝ → ℝ := fun t ↦ (r₁ * Real.exp (r₁ * t) - r₂ * Real.exp (r₂ * t)) / s
    have he0 : e 0 = 1 := by
      dsimp [e, r₁, r₂]; simp only [mul_zero, Real.exp_zero, mul_one]
      rw [show (τ + s) / 2 - (τ - s) / 2 = s by ring, div_self hs_pos.ne']
    refine ⟨e₀, e, by simp [e₀], he0,
      fun t ↦ ((hasDerivAt_exp_const_mul r₁ t).sub (hasDerivAt_exp_const_mul r₂ t)).div_const s,
      fun t ↦ ((((hasDerivAt_exp_const_mul r₁ t).const_mul r₁).sub
        ((hasDerivAt_exp_const_mul r₂ t).const_mul r₂)).div_const s).congr_deriv
        (by have hprod : δ = r₁ * r₂ := by
              dsimp [r₁, r₂]; linear_combination (1 / 4 : ℝ) * hs_sq
            have hsum : τ = r₁ + r₂ := by dsimp [r₁, r₂]; ring
            rw [hsum, hprod]; dsimp [e₀, e]; field_simp [hs_pos.ne']; ring), ?_⟩
    have hexp_s : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-s * t)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hs_pos))
    have hq_lim : Filter.Tendsto (fun t : ℝ ↦ (r₁ - r₂ * Real.exp (-s * t)) / s)
        Filter.atTop (nhds (r₁ / s)) := by
      simpa using ((tendsto_const_nhds (x := r₁)).sub
        ((tendsto_const_nhds (x := r₂)).mul hexp_s)).div_const s
    have hr_div : 0 < r₁ / s := div_pos hr₁_pos hs_pos
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
      (hq_lim.eventually (lt_mem_nhds (half_lt_self hr_div)))
    refine not_tendsto_zero_of_exists_ge_pos (half_pos hr_div) fun N ↦ ?_
    let T : ℝ := max 0 (max N₁ N); have hT0 : 0 ≤ T := le_max_left 0 _
    have hfact : e T = Real.exp (r₁ * T) * ((r₁ - r₂ * Real.exp (-s * T)) / s) := by
      have hdiff : Real.exp (r₁ * T) * Real.exp (-s * T) = Real.exp (r₂ * T) := by
        rw [← Real.exp_add]; congr 1; dsimp [r₁, r₂]; ring
      dsimp [e]; rw [mul_div_assoc', mul_sub, mul_left_comm (Real.exp (r₁ * T)) r₂, hdiff,
        mul_comm (Real.exp (r₁ * T)) r₁]
    have hexp_ge : 1 ≤ Real.exp (r₁ * T) := Real.one_le_exp (mul_nonneg hr₁_pos.le hT0)
    have hq_gt := hN₁ T ((le_max_left N₁ N).trans (le_max_right 0 _))
    refine ⟨T, (le_max_right N₁ N).trans (le_max_right 0 _), ?_⟩
    rw [hfact]; nlinarith [mul_le_mul hexp_ge hq_gt.le (by positivity) (Real.exp_pos _).le]

/-- **Necessity Case (ii) (`ki ≠ 0`, `(kp, ki) ∉ omegaPIPrime L b_min`)**: for `0 < b_min`,
`ki ≠ 0`, and `(kp, ki) ∉ omegaPIPrime L b_min`, starting at `x₀ = -EuclideanSpace.single 0 1`
with setpoint `y_star = 0`, there exists an explicit closed-loop PI solution `x` of
`linearPIPlant1D L b_min` with `x 0 = x₀` that fails to converge to `0`. -/
theorem exists_not_tendsto_isClosedLoopPISol_of_ki_ne_zero {L b_min kp ki : ℝ}
    (hb : 0 < b_min) (hki : ki ≠ 0) (hnot : (kp, ki) ∉ omegaPIPrime L b_min) :
    let x₀ : EuclideanSpace ℝ (Fin 1) := -EuclideanSpace.single 0 1
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 1),
      IsClosedLoopPISol (linearPIPlant1D L b_min) kp ki 0 x ∧
        x 0 = x₀ ∧ ¬ Filter.Tendsto x Filter.atTop (nhds 0) := by
  intro x₀
  have hcase : b_min * ki < 0 ∨ (0 < b_min * ki ∧ 0 ≤ L - b_min * kp) := by
    rcases lt_or_gt_of_ne hki with hki_neg | hki_pos
    · exact Or.inl (mul_neg_of_pos_of_neg hb hki_neg)
    · have hle : kp * b_min ≤ L :=
        not_lt.mp fun hlt ↦ hnot (mem_omegaPIPrime_iff.mpr ⟨hlt, hki_pos⟩)
      exact Or.inr ⟨mul_pos hb hki_pos, by linarith⟩
  obtain ⟨e₀, e, he₀0, he0, he₀_d, he_d, hne⟩ := exists_scalar_not_tendsto_second_order hcase
  obtain ⟨hx, hnt⟩ := isClosedLoopPISol_linearPIPlant1D_of_scalar (L := L) (b_min := b_min)
    (kp := kp) (ki := ki) (y_s := 0) he₀0 he₀_d
    (fun t ↦ (he_d t).congr_deriv (by ring)) hne
  rw [show EuclideanSpace.single (0 : Fin 1) (0 : ℝ) = 0 by simp] at hx hnt
  exact ⟨_, hx, by ext i; rw [Subsingleton.elim i 0]; simp [he0, x₀], hnt⟩

/-- **Combined closed-loop counterexample outside `omegaPIPrime`**: whenever `0 < L`, `0 < b_min`,
and `(kp, ki) ∉ omegaPIPrime L b_min`, there exist `y_star`, `x₀`, and an explicit closed-loop PI
solution `x` of `linearPIPlant1D L b_min` with `x 0 = x₀` that fails to converge to `y_star`. -/
theorem exists_not_tendsto_isClosedLoopPISol_of_not_mem_omegaPIPrime {L b_min kp ki : ℝ}
    (hL : 0 < L) (hb : 0 < b_min) (hnot : (kp, ki) ∉ omegaPIPrime L b_min) :
    ∃ (y_star x₀ : EuclideanSpace ℝ (Fin 1)) (x : ℝ → EuclideanSpace ℝ (Fin 1)),
      IsClosedLoopPISol (linearPIPlant1D L b_min) kp ki y_star x ∧
        x 0 = x₀ ∧ ¬ Filter.Tendsto x Filter.atTop (nhds y_star) := by
  by_cases hki : ki = 0
  · subst hki; obtain ⟨x, hx, hx0, hnt⟩ :=
      exists_not_tendsto_isClosedLoopPISol_of_ki_eq_zero (b_min := b_min) (kp := kp) hL
    exact ⟨EuclideanSpace.single 0 1, EuclideanSpace.single 0 1, x, hx, hx0, hnt⟩
  · obtain ⟨x, hx, hx0, hnt⟩ := exists_not_tendsto_isClosedLoopPISol_of_ki_ne_zero hb hki hnot
    exact ⟨0, -EuclideanSpace.single 0 1, x, hx, hx0, hnt⟩

/-- **Necessity of `omegaPIPrime` (universal trajectory form, standard Lean axioms)**: if
`0 < L`, `0 < b_min`, and every closed-loop PI solution `x` for every `f ∈ funcSpacePI 1 L b_min`
and setpoint `y_star` converges to `y_star`, then `(kp, ki) ∈ omegaPIPrime L b_min`. -/
theorem mem_omegaPIPrime_of_forall_isClosedLoopPISol_tendsto {L b_min kp ki : ℝ}
    (hL : 0 < L) (hb : 0 < b_min)
    (hreg : ∀ f ∈ funcSpacePI 1 L b_min, ∀ y_star : EuclideanSpace ℝ (Fin 1),
      ∀ x : ℝ → EuclideanSpace ℝ (Fin 1),
        IsClosedLoopPISol f kp ki y_star x → Filter.Tendsto x Filter.atTop (nhds y_star)) :
    (kp, ki) ∈ omegaPIPrime L b_min := by
  by_contra hnot
  obtain ⟨y_star, _, x, hx, _, hnt⟩ :=
    exists_not_tendsto_isClosedLoopPISol_of_not_mem_omegaPIPrime hL hb hnot
  exact hnt (hreg (linearPIPlant1D L b_min) (linearPIPlant1D_mem_funcSpacePI hL.le) y_star x hx)

/-- **Necessity of `omegaPIPrime` (existence-per-initial-state form, standard Lean axioms)**:
if `0 < L`, `0 < b_min`, and for every `f ∈ funcSpacePI 1 L b_min`, `y_star`, and `x₀` there exists
a closed-loop PI solution `x` starting at `x₀` that converges to `y_star`, then
`(kp, ki) ∈ omegaPIPrime L b_min`. -/
theorem mem_omegaPIPrime_of_forall_exists_isClosedLoopPISol_tendsto {L b_min kp ki : ℝ}
    (hL : 0 < L) (hb : 0 < b_min)
    (hreg : ∀ f ∈ funcSpacePI 1 L b_min, ∀ y_star x₀ : EuclideanSpace ℝ (Fin 1),
      ∃ x : ℝ → EuclideanSpace ℝ (Fin 1),
        IsClosedLoopPISol f kp ki y_star x ∧ x 0 = x₀ ∧
          Filter.Tendsto x Filter.atTop (nhds y_star)) :
    (kp, ki) ∈ omegaPIPrime L b_min := by
  by_contra hnot
  obtain ⟨y_star, x₀, x, hx, hx0, hnt⟩ :=
    exists_not_tendsto_isClosedLoopPISol_of_not_mem_omegaPIPrime hL hb hnot
  have hf_mem := linearPIPlant1D_mem_funcSpacePI (b_min := b_min) hL.le
  obtain ⟨y, hy, hy0, hyt⟩ := hreg (linearPIPlant1D L b_min) hf_mem y_star x₀
  have heq := eqOn_Ici_of_isClosedLoopPISol (mem_funcSpacePI_iff.mp hf_mem).1 hy hx
    (hy0.trans hx0.symm)
  have hev : y =ᶠ[Filter.atTop] x := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht; exact heq ht
  exact hnt (hyt.congr' hev)

/-- **Necessary and sufficient PI gain characterization for `n = 1` (universal trajectory form)**:
for `0 < L` and `0 < b_min`, every closed-loop PI trajectory of every `f ∈ funcSpacePI 1 L b_min`
converges to `y_star` if and only if `(kp, ki) ∈ omegaPIPrime L b_min`. -/
theorem pi_scalar_global_regulation_iff_mem_omegaPIPrime {L b_min kp ki : ℝ}
    (hL : 0 < L) (hb : 0 < b_min) :
    (∀ f ∈ funcSpacePI 1 L b_min, ∀ (y_star : EuclideanSpace ℝ (Fin 1))
      (x : ℝ → EuclideanSpace ℝ (Fin 1)),
        IsClosedLoopPISol f kp ki y_star x → Filter.Tendsto x Filter.atTop (nhds y_star)) ↔
      (kp, ki) ∈ omegaPIPrime L b_min :=
  ⟨mem_omegaPIPrime_of_forall_isClosedLoopPISol_tendsto hL hb,
    fun hp _ hf _ _ hx ↦ pi_scalar_tendsto_of_mem_omegaPIPrime hL hb hp hf hx⟩

/-- **Necessary and sufficient PI gain characterization for `n = 1` (existence-and-regulation
form)**: for `0 < L` and `0 < b_min`, every `f ∈ funcSpacePI 1 L b_min`, `y_star`, and `x₀` admits
a closed-loop PI solution `x` with `x 0 = x₀` converging to `y_star` if and only if
`(kp, ki) ∈ omegaPIPrime L b_min`. -/
theorem pi_scalar_exists_closedLoop_tendsto_iff_mem_omegaPIPrime {L b_min kp ki : ℝ}
    (hL : 0 < L) (hb : 0 < b_min) :
    (∀ f ∈ funcSpacePI 1 L b_min, ∀ y_star x₀ : EuclideanSpace ℝ (Fin 1),
      ∃ x : ℝ → EuclideanSpace ℝ (Fin 1),
        IsClosedLoopPISol f kp ki y_star x ∧ x 0 = x₀ ∧
          Filter.Tendsto x Filter.atTop (nhds y_star)) ↔
      (kp, ki) ∈ omegaPIPrime L b_min :=
  ⟨mem_omegaPIPrime_of_forall_exists_isClosedLoopPISol_tendsto hL hb,
    fun hp _ hf y_star x₀ ↦ let ⟨x, hx, hx0, _, ht⟩ :=
      pi_scalar_existsUnique_and_tendsto_of_mem_omegaPIPrime hL hb hp hf y_star x₀
      ⟨x, hx, hx0, ht⟩⟩

end ScalarPINecessity

/-! ### 6. Concrete Non-Affine Scalar Witness Regulated Outside `omegaPI` -/

section NonAffineScalarWitness

/-- Concrete smooth, non-affine scalar first-order plant
`(x, u) ↦ single 0 (1 + sin(x₀) + 2 u₀ + (1 / 2) sin(u₀))` with nonzero drift at `(0, 0)` and
non-constant input gain. -/
def nonAffineScalarPIWitness
    (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (1 + Real.sin (p.1 0) + 2 * p.2 0 + (1 / 2 : ℝ) * Real.sin (p.2 0))

theorem nonAffineScalarPIWitness_def
    (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    nonAffineScalarPIWitness p = EuclideanSpace.single 0
      (1 + Real.sin (p.1 0) + 2 * p.2 0 + (1 / 2 : ℝ) * Real.sin (p.2 0)) := by
  rw [nonAffineScalarPIWitness]

@[simp, grind =] theorem nonAffineScalarPIWitness_apply (x u : EuclideanSpace ℝ (Fin 1)) :
    nonAffineScalarPIWitness (x, u) 0 =
      1 + Real.sin (x 0) + 2 * u 0 + (1 / 2 : ℝ) * Real.sin (u 0) := by
  simp [nonAffineScalarPIWitness_def]

/-- The non-affine scalar plant `nonAffineScalarPIWitness` belongs to `funcSpacePI 1 1 1`. -/
theorem nonAffineScalarPIWitness_mem_funcSpacePI :
    nonAffineScalarPIWitness ∈ funcSpacePI 1 1 1 := by
  let P := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hfun_eq : nonAffineScalarPIWitness = fun p : P ↦
      (1 + Real.sin (p.1 0) + 2 * p.2 0 + (1 / 2 : ℝ) * Real.sin (p.2 0)) • e₀ := by
    ext p i; rw [Subsingleton.elim i 0]; simp [nonAffineScalarPIWitness_def, e₀]
  have hp1 : ContDiff ℝ 1 (fun p : P ↦ p.1 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_fst
  have hp2 : ContDiff ℝ 1 (fun p : P ↦ p.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_snd
  have hsin : ContDiff ℝ 1 Real.sin := Real.contDiff_sin.of_le le_top
  have hcont : ContDiff ℝ 1 nonAffineScalarPIWitness := hfun_eq ▸
    ((((contDiff_const.add (hsin.comp hp1)).add (contDiff_const.mul hp2)).add
      (contDiff_const.mul (hsin.comp hp2)))).smul contDiff_const
  rw [mem_funcSpacePI_iff]
  refine ⟨hcont, fun x u ↦ ?_, fun x u ↦ ?_⟩
  · have hfd : HasFDerivAt (fun z ↦ nonAffineScalarPIWitness (z, u))
        (Real.cos (x 0) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) x := by
      have hproj := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt (x := x)
      have hsin_d := (Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt x hproj
      have hsc := ((hsin_d.const_add (1 : ℝ)).add_const
        (2 * u 0 + (1 / 2 : ℝ) * Real.sin (u 0))).smul_const e₀
      refine hsc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_) |>.congr_fderiv ?_
      · ext i; rw [Subsingleton.elim i 0]; simp [nonAffineScalarPIWitness_def, e₀]; ring
      · ext v i; rw [Subsingleton.elim i 0]; simp [e₀]
    rw [partialJacState_def, matOpNorm_jacobianMat, hfd.fderiv, norm_smul, Real.norm_eq_abs,
      ContinuousLinearMap.norm_id, mul_one]; exact Real.abs_cos_le_one (x 0)
  · have hfd : HasFDerivAt (fun z ↦ nonAffineScalarPIWitness (x, z))
        ((2 + (1 / 2 : ℝ) * Real.cos (u 0)) • ContinuousLinearMap.id ℝ _) u := by
      have hproj := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt (x := u)
      have hsin_d := (Real.hasDerivAt_sin (u 0)).comp_hasFDerivAt u hproj
      have hsc := (((hproj.const_mul (2 : ℝ)).const_add (1 + Real.sin (x 0))).add
        (hsin_d.const_mul (1 / 2 : ℝ))).smul_const e₀
      refine hsc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_) |>.congr_fderiv ?_
      · ext i; rw [Subsingleton.elim i 0]; simp [nonAffineScalarPIWitness_def, e₀]
      · ext v i; rw [Subsingleton.elim i 0]; simp [e₀]; ring
    have hmat : partialJacInput nonAffineScalarPIWitness x u =
        (2 + (1 / 2 : ℝ) * Real.cos (u 0)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0, partialJacInput_def,
        jacobianMat_apply_eq_fderiv, hfd.fderiv]; simp
    rw [hmat, symmPart_smul, symmPart_one, Matrix.le_iff, ← sub_smul]
    exact Matrix.PosSemidef.one.smul (by linarith [Real.neg_one_le_cos (u 0)])

/-- The gain pair `(2, 2)` belongs to the scalar necessary-and-sufficient region
`omegaPIPrime 1 1` while lying strictly outside `omegaPI 1 1`. -/
theorem two_two_mem_omegaPIPrime_sdiff_omegaPI :
    ((2 : ℝ), (2 : ℝ)) ∈ omegaPIPrime 1 1 \ omegaPI 1 1 := by
  rw [Set.mem_sdiff, mem_omegaPIPrime_iff, mem_omegaPI_iff]; norm_num

/-- **Global PI regulation of `nonAffineScalarPIWitness` outside `omegaPI`**: at gains
`(kp, ki) = (2, 2) ∈ omegaPIPrime 1 1 \ omegaPI 1 1`, every setpoint `y_star` and initial state
`x₀` admit a unique (on `[0, ∞)`) closed-loop PI trajectory converging to `y_star`. -/
theorem nonAffineScalarPIWitness_pi_global_regulation (y_star x₀ : EuclideanSpace ℝ (Fin 1)) :
    ((2 : ℝ), (2 : ℝ)) ∈ omegaPIPrime 1 1 \ omegaPI 1 1 ∧
      ∃ x : ℝ → EuclideanSpace ℝ (Fin 1),
        IsClosedLoopPISol nonAffineScalarPIWitness 2 2 y_star x ∧ x 0 = x₀ ∧
          (∀ y : ℝ → EuclideanSpace ℝ (Fin 1),
            IsClosedLoopPISol nonAffineScalarPIWitness 2 2 y_star y → y 0 = x₀ →
              Set.EqOn y x (Set.Ici 0)) ∧
          Filter.Tendsto x Filter.atTop (nhds y_star) :=
  ⟨two_two_mem_omegaPIPrime_sdiff_omegaPI,
    pi_scalar_existsUnique_and_tendsto_of_mem_omegaPIPrime one_pos one_pos
      two_two_mem_omegaPIPrime_sdiff_omegaPI.1 nonAffineScalarPIWitness_mem_funcSpacePI y_star x₀⟩

end NonAffineScalarWitness

end Papers.arxiv_2010_06864

end

end
