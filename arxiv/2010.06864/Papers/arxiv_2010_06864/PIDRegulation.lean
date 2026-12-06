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

public import PaperLib.Analysis.ODE.CompactExit
public import Papers.arxiv_2010_06864.HadamardDiffeo
public import Papers.arxiv_2010_06864.LyapunovMatrices

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global Well-Posedness and Exponential Regulation for Nonlinear PID and PD Control

Closed-loop to autonomous ordinary differential equation equivalences, quadratic Lyapunov trajectory
dissipation, global forward existence and uniqueness on $[0, \infty)$, dimension-independent
exponential regulation bounds, and concrete two-dimensional coupled non-affine MIMO verifications
for Cheng Zhao and Lei Guo, *Towards a Theoretical Foundation of PID Control for Uncertain
Nonlinear Systems* (`arXiv:2010.06864v2`, *Automatica* 2022).

## Main declarations

All public declarations live in `namespace Papers.arxiv_2010_06864`:

- **PID augmented autonomous ODE, matrix decomposition, and Lyapunov calculus**:
  `pidAugmentedField`, `contDiff_pidAugmentedField`, `pidAugmentedField_vec3_eq_pidSystemMatA`,
  `pidAugmentedTraj`, `isClosedLoopPIDSol_iff_isGlobalForwardODESol`, `pidLyapunovV`,
  `hasFDerivAt_pidLyapunovV`, `exists_pid_lyapunov_traj_decay`, `eqOn_Ici_of_isClosedLoopPIDSol`,
  `existsUnique_isClosedLoopPIDSol`.
- **Uniform global exponential regulation under MIMO PID feedback**:
  `pid_exponential_regulation`, `pid_exponential_regulation_equilibriumInput`,
  `pid_closedLoop_existsUnique_and_exponential_regulation`.
- **PD autonomous error ODE, Lyapunov calculus, and global exponential regulation**:
  `pdAugmentedField`, `contDiff_pdAugmentedField`, `pdAugmentedField_vec2_eq_pdSystemMatA`,
  `pdAugmentedTraj`, `isClosedLoopPDSol_iff_isGlobalForwardODESol`, `pdLyapunovV`,
  `hasFDerivAt_pdLyapunovV`, `exists_pd_lyapunov_traj_decay`, `eqOn_Ici_of_isClosedLoopPDSol`,
  `existsUnique_isClosedLoopPDSol`, `pd_exponential_regulation`,
  `pd_closedLoop_existsUnique_and_exponential_regulation`.
- **Concrete coupled non-affine two-dimensional MIMO regulation witnesses**:
  `coupledNonlinearPlant2D_pid_global_regulation`, `coupledPDPlant2D_pd_global_regulation`.

## Source correspondence

Corresponds to Sections 3.1, 3.2, and 4 of `arXiv:2010.06864v2` (`PID_4.tex`):
- Section 3.1 & Section 4 (Theorem 3.1, Eqs. (3) and (13)–(19)):
  `pidAugmentedField`, `contDiff_pidAugmentedField`, `pidAugmentedField_vec3_eq_pidSystemMatA`,
  `pidAugmentedTraj`, `isClosedLoopPIDSol_iff_isGlobalForwardODESol`, `pidLyapunovV`,
  `hasFDerivAt_pidLyapunovV`, `exists_pid_lyapunov_traj_decay`, `existsUnique_isClosedLoopPIDSol`,
  `pid_exponential_regulation`, `pid_exponential_regulation_equilibriumInput`,
  `pid_closedLoop_existsUnique_and_exponential_regulation`.
- Section 3.2 & Section 4 (Theorem 3.2, Eqs. (4) and (20)–(22)):
  `pdAugmentedField`, `contDiff_pdAugmentedField`, `pdAugmentedField_vec2_eq_pdSystemMatA`,
  `pdAugmentedTraj`, `isClosedLoopPDSol_iff_isGlobalForwardODESol`, `pdLyapunovV`,
  `hasFDerivAt_pdLyapunovV`, `exists_pd_lyapunov_traj_decay`, `existsUnique_isClosedLoopPDSol`,
  `pd_exponential_regulation`, `pd_closedLoop_existsUnique_and_exponential_regulation`.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix MatrixOrder Topology

namespace Papers.arxiv_2010_06864

/-! ### 1. Block-Vector Calculus and Quadratic-Lyapunov Autonomous ODE Infrastructure -/

section ThreeBlockProjections

@[simp, grind =]
theorem fstVec2_vec3 {ι : Type*} (z₀ z₁ z₂ : EuclideanSpace ℝ ι) :
    fstVec2 (vec3 z₀ z₁ z₂) = z₀ := by
  rw [vec3_def, fstVec2_vec2]

@[simp, grind =]
theorem fstVec2_sndVec2_vec3 {ι : Type*} (z₀ z₁ z₂ : EuclideanSpace ℝ ι) :
    fstVec2 (sndVec2 (vec3 z₀ z₁ z₂)) = z₁ := by
  rw [vec3_def, sndVec2_vec2, fstVec2_vec2]

@[simp, grind =]
theorem sndVec2_sndVec2_vec3 {ι : Type*} (z₀ z₁ z₂ : EuclideanSpace ℝ ι) :
    sndVec2 (sndVec2 (vec3 z₀ z₁ z₂)) = z₂ := by
  rw [vec3_def, sndVec2_vec2, sndVec2_vec2]

@[simp, grind =]
theorem vec3_fst_snd_thd {ι : Type*} (z : EuclideanSpace ℝ (ι ⊕ (ι ⊕ ι))) :
    vec3 (fstVec2 z) (fstVec2 (sndVec2 z)) (sndVec2 (sndVec2 z)) = z := by
  rw [vec3_def, vec2_fstVec2_sndVec2, vec2_fstVec2_sndVec2]

end ThreeBlockProjections

section BlockAndLyapunovHelpers

private def vec2CLE (μ ν : Type*) [Fintype μ] [Fintype ν] :
    (EuclideanSpace ℝ μ × EuclideanSpace ℝ ν) ≃L[ℝ] EuclideanSpace ℝ (μ ⊕ ν) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ μ) (EuclideanSpace ℝ ν)).symm.trans
    packVec2.toContinuousLinearEquiv

private lemma vec2CLE_apply {μ ν : Type*} [Fintype μ] [Fintype ν]
    (x : EuclideanSpace ℝ μ) (y : EuclideanSpace ℝ ν) : vec2CLE μ ν (x, y) = vec2 x y :=
  packVec2_apply x y

private lemma vec2CLE_symm_apply {μ ν : Type*} [Fintype μ] [Fintype ν]
    (z : EuclideanSpace ℝ (μ ⊕ ν)) : (vec2CLE μ ν).symm z = (fstVec2 z, sndVec2 z) := by
  change WithLp.ofLp (packVec2.symm z) = (fstVec2 z, sndVec2 z)
  rw [packVec2_symm_apply]

private def fstVec2CLM (μ ν : Type*) [Fintype μ] [Fintype ν] :
    EuclideanSpace ℝ (μ ⊕ ν) →L[ℝ] EuclideanSpace ℝ μ :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ μ) (EuclideanSpace ℝ ν)).comp
    (vec2CLE μ ν).symm.toContinuousLinearMap

private def sndVec2CLM (μ ν : Type*) [Fintype μ] [Fintype ν] :
    EuclideanSpace ℝ (μ ⊕ ν) →L[ℝ] EuclideanSpace ℝ ν :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ μ) (EuclideanSpace ℝ ν)).comp
    (vec2CLE μ ν).symm.toContinuousLinearMap

private lemma fstVec2CLM_apply {μ ν : Type*} [Fintype μ] [Fintype ν]
    (z : EuclideanSpace ℝ (μ ⊕ ν)) : fstVec2CLM μ ν z = fstVec2 z := by
  change ((vec2CLE μ ν).symm z).1 = fstVec2 z
  rw [vec2CLE_symm_apply]

private lemma sndVec2CLM_apply {μ ν : Type*} [Fintype μ] [Fintype ν]
    (z : EuclideanSpace ℝ (μ ⊕ ν)) : sndVec2CLM μ ν z = sndVec2 z := by
  change ((vec2CLE μ ν).symm z).2 = sndVec2 z
  rw [vec2CLE_symm_apply]

private lemma contDiff_fstVec2 {μ ν : Type*} [Fintype μ] [Fintype ν] :
    ContDiff ℝ 1 (fstVec2 : EuclideanSpace ℝ (μ ⊕ ν) → EuclideanSpace ℝ μ) :=
  (funext (fstVec2CLM_apply (μ := μ) (ν := ν))) ▸ (fstVec2CLM μ ν).contDiff

private lemma contDiff_sndVec2 {μ ν : Type*} [Fintype μ] [Fintype ν] :
    ContDiff ℝ 1 (sndVec2 : EuclideanSpace ℝ (μ ⊕ ν) → EuclideanSpace ℝ ν) :=
  (funext (sndVec2CLM_apply (μ := μ) (ν := ν))) ▸ (sndVec2CLM μ ν).contDiff

private lemma contDiff_vec2_comp {E μ ν : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype μ] [Fintype ν] {g₁ : E → EuclideanSpace ℝ μ} {g₂ : E → EuclideanSpace ℝ ν}
    (hg₁ : ContDiff ℝ 1 g₁) (hg₂ : ContDiff ℝ 1 g₂) :
    ContDiff ℝ 1 (fun x ↦ vec2 (g₁ x) (g₂ x)) := by
  have heq : (fun x ↦ vec2 (g₁ x) (g₂ x)) = fun x ↦ vec2CLE μ ν (g₁ x, g₂ x) :=
    funext fun x ↦ (vec2CLE_apply _ _).symm
  rw [heq]
  exact (vec2CLE μ ν).contDiff.comp (hg₁.prodMk hg₂)

private lemma hasDerivWithinAt_vec2_fin_iff {n : ℕ}
    {a b : ℝ → EuclideanSpace ℝ (Fin n)} {a' b' : EuclideanSpace ℝ (Fin n)} {S : Set ℝ} {t : ℝ} :
    HasDerivWithinAt (fun s ↦ vec2 (a s) (b s)) (vec2 a' b') S t ↔
      HasDerivWithinAt a a' S t ∧ HasDerivWithinAt b b' S t := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ ?_⟩
  · have h1 := (fstVec2CLM (Fin n) (Fin n)).hasFDerivAt.comp_hasDerivWithinAt t h
    have h2 := (sndVec2CLM (Fin n) (Fin n)).hasFDerivAt.comp_hasDerivWithinAt t h
    simp only [Function.comp_def, fstVec2CLM_apply, sndVec2CLM_apply,
      fstVec2_vec2, sndVec2_vec2] at h1 h2
    exact ⟨h1, h2⟩
  · have hp : HasDerivWithinAt (fun s ↦ (a s, b s)) (a', b') S t := ha.prodMk hb
    have hL : HasFDerivAt (vec2CLE (Fin n) (Fin n))
        (vec2CLE (Fin n) (Fin n)).toContinuousLinearMap (a t, b t) :=
      (vec2CLE (Fin n) (Fin n)).toContinuousLinearMap.hasFDerivAt
    simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, vec2CLE_apply] using
      hL.comp_hasDerivWithinAt t hp

private lemma hasDerivWithinAt_vec3_fin_iff {n : ℕ}
    {a b c : ℝ → EuclideanSpace ℝ (Fin n)} {a' b' c' : EuclideanSpace ℝ (Fin n)}
    {S : Set ℝ} {t : ℝ} :
    HasDerivWithinAt (fun s ↦ vec3 (a s) (b s) (c s)) (vec3 a' b' c') S t ↔
      HasDerivWithinAt a a' S t ∧ HasDerivWithinAt b b' S t ∧ HasDerivWithinAt c c' S t := by
  simp_rw [vec3_def]
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb, hc⟩ ↦ ?_⟩
  · have h1 := (fstVec2CLM (Fin n) (Fin n ⊕ Fin n)).hasFDerivAt.comp_hasDerivWithinAt t h
    have h2 := (sndVec2CLM (Fin n) (Fin n ⊕ Fin n)).hasFDerivAt.comp_hasDerivWithinAt t h
    simp only [Function.comp_def, fstVec2CLM_apply, sndVec2CLM_apply,
      fstVec2_vec2, sndVec2_vec2] at h1 h2
    exact ⟨h1, hasDerivWithinAt_vec2_fin_iff.mp h2⟩
  · have hbc := hasDerivWithinAt_vec2_fin_iff.mpr ⟨hb, hc⟩
    have hp : HasDerivWithinAt (fun s ↦ (a s, vec2 (b s) (c s))) (a', vec2 b' c') S t :=
      ha.prodMk hbc
    have hL : HasFDerivAt (vec2CLE (Fin n) (Fin n ⊕ Fin n))
        (vec2CLE (Fin n) (Fin n ⊕ Fin n)).toContinuousLinearMap (a t, vec2 (b t) (c t)) :=
      (vec2CLE (Fin n) (Fin n ⊕ Fin n)).toContinuousLinearMap.hasFDerivAt
    simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, vec2CLE_apply] using
      hL.comp_hasDerivWithinAt t hp

private lemma hasDerivWithinAt_state_of_regError {n : ℕ}
    {y_star w : EuclideanSpace ℝ (Fin n)} {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (he₁ : HasDerivWithinAt (fun s ↦ y_star - x₁ s) (-x₂ t) (Set.Ici 0) t)
    (he₂ : HasDerivWithinAt (fun s ↦ -x₂ s) (-w) (Set.Ici 0) t) :
    HasDerivWithinAt x₁ (x₂ t) (Set.Ici 0) t ∧ HasDerivWithinAt x₂ w (Set.Ici 0) t := by
  have h1 := ((hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) y_star).sub he₁).congr
    (fun s _ ↦ (sub_sub_cancel y_star (x₁ s)).symm) (sub_sub_cancel y_star (x₁ t)).symm
  have h2 := he₂.neg.congr (fun s _ ↦ (neg_neg (x₂ s)).symm) (neg_neg (x₂ t)).symm
  rw [zero_sub, neg_neg] at h1
  rw [neg_neg] at h2
  exact ⟨h1, h2⟩

private lemma hasDerivWithinAt_integral_Ici_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g : ℝ → E} (hg : ContinuousOn g (Set.Ici 0))
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ ∫ r in (0 : ℝ)..s, g r) (g t) (Set.Ici 0) t := by
  let G : ℝ → E := fun s ↦ g (max s 0)
  have hG : Continuous G :=
    hg.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s 0
  have hd : HasDerivAt (fun s ↦ ∫ r in (0 : ℝ)..s, G r) (G t) t :=
    intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable 0 t)
      hG.aestronglyMeasurable.stronglyMeasurableAtFilter hG.continuousAt
  have heq : Set.EqOn (fun s ↦ ∫ r in (0 : ℝ)..s, g r) (fun s ↦ ∫ r in (0 : ℝ)..s, G r)
      (Set.Ici 0) := fun s (hs : 0 ≤ s) ↦ by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le hs] at hr
    simp only [G, max_eq_left hr.1]
  have hGt : G t = g t := by simp only [G, max_eq_left (show 0 ≤ t from ht)]
  rw [← hGt]
  exact (hd.hasDerivWithinAt (s := Set.Ici 0)).congr heq (heq ht)

private lemma integral_eq_sub_of_hasDerivWithinAt_Ici_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g g' : ℝ → E} (hg' : ContinuousOn g' (Set.Ici 0))
    (hd : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g (g' s) (Set.Ici 0) s)
    {t : ℝ} (ht : 0 ≤ t) : ∫ s in (0 : ℝ)..t, g' s = g t - g 0 := by
  have hg_Ici : ContinuousOn g (Set.Ici 0) := fun s hs ↦ (hd s hs).continuousWithinAt
  have hd_right : ∀ s ∈ Set.Ioo 0 t, HasDerivWithinAt g (g' s) (Set.Ioi s) s :=
    fun s hs ↦ (hd s hs.1.le).mono fun _ (hr : s < _) ↦ hs.1.le.trans hr.le
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
    (hg_Ici.mono Set.Icc_subset_Ici_self) hd_right
    ((hg'.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht)

private lemma hasFDerivAt_quadForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P.IsHermitian) (z : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun w : EuclideanSpace ℝ ι ↦ ⟪w, P.toEuclideanLin w⟫_ℝ)
      ((2 : ℝ) • innerSL ℝ (P.toEuclideanLin z)) z := by
  have hL : HasFDerivAt (fun w : EuclideanSpace ℝ ι ↦ P.toEuclideanLin w)
      P.toEuclideanLin.toContinuousLinearMap z :=
    P.toEuclideanLin.toContinuousLinearMap.hasFDerivAt
  refine ((hasFDerivAt_id z).inner ℝ hL).congr_fderiv ?_
  ext v
  change ⟪z, P.toEuclideanLin v⟫_ℝ + ⟪v, P.toEuclideanLin z⟫_ℝ = 2 * ⟪P.toEuclideanLin z, v⟫_ℝ
  have hadj : ⟪z, P.toEuclideanLin v⟫_ℝ = ⟪P.toEuclideanLin z, v⟫_ℝ := by
    have hPT : P = Pᴴ := hP.eq.symm
    conv_lhs => rw [hPT]
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  rw [hadj, real_inner_comm v (P.toEuclideanLin z)]
  ring

private lemma hasDerivWithinAt_quadForm_comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P.IsHermitian) {z : ℝ → EuclideanSpace ℝ ι}
    {z' : EuclideanSpace ℝ ι} {S : Set ℝ} {t : ℝ} (hz : HasDerivWithinAt z z' S t) :
    HasDerivWithinAt (fun s ↦ ⟪z s, P.toEuclideanLin (z s)⟫_ℝ)
      (2 * ⟪P.toEuclideanLin (z t), z'⟫_ℝ) S t := by
  simpa only [Function.comp_def, smul_apply, innerSL_apply_apply, smul_eq_mul] using
    (hasFDerivAt_quadForm hP (z t)).comp_hasDerivWithinAt t hz

private lemma existsUnique_globalForwardODESol_of_quadLyapunov
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hF : ContDiff ℝ 1 F)
    {P : Matrix ι ι ℝ} (hP : P.PosDef) {α : ℝ} (hα : 0 < α)
    (hdec : ∀ w : EuclideanSpace ℝ ι, 2 * ⟪P.toEuclideanLin w, F w⟫_ℝ ≤ -α * ‖w‖ ^ 2)
    (z₀ : EuclideanSpace ℝ ι) :
    ∃ z : ℝ → EuclideanSpace ℝ ι, ODE.IsGlobalForwardODESol F Set.univ z₀ z ∧
      ∀ y : ℝ → EuclideanSpace ℝ ι,
        ODE.IsGlobalForwardODESol F Set.univ z₀ y → Set.EqOn y z (Set.Ici 0) := by
  by_cases hne : Nonempty ι
  · let V : EuclideanSpace ℝ ι → ℝ := fun w ↦ ⟪w, P.toEuclideanLin w⟫_ℝ
    let V' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] ℝ :=
      fun w ↦ (2 : ℝ) • innerSL ℝ (P.toEuclideanLin w)
    have hδ : 0 < minEig hP.isHermitian := minEig_pos_of_posDef hP
    let R : ℝ := Real.sqrt (V z₀ / minEig hP.isHermitian)
    have hsub : {w ∈ Set.univ | V w ≤ V z₀} ⊆ Metric.closedBall 0 R := fun w ⟨_, hw⟩ ↦ by
      have hlow := (minEig_mul_norm_sq_le_inner hP.isHermitian w).trans hw
      rw [Metric.mem_closedBall, dist_zero_right]
      exact Real.le_sqrt_of_sq_le ((le_div_iff₀ hδ).mpr (by linarith))
    have hdiss : ∀ w ∈ Set.univ, V' w (F w) ≤ 0 := fun w _ ↦ by
      change 2 * ⟪P.toEuclideanLin w, F w⟫_ℝ ≤ 0
      linarith [hdec w, mul_nonneg hα.le (sq_nonneg ‖w‖)]
    obtain ⟨z, hz, _, _, huniq⟩ := ODE.exists_globalForwardODESol_of_lyapunov_hasFDerivAt
      isOpen_univ hF.locallyLipschitz.locallyLipschitzOn (isCompact_closedBall 0 R)
      (Set.subset_univ _) (Set.mem_univ z₀) hsub
      (fun w _ ↦ hasFDerivAt_quadForm hP.isHermitian w) hdiss
    exact ⟨z, hz, huniq⟩
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    refine ⟨fun _ ↦ z₀, ⟨rfl, fun _ _ ↦ trivial, fun t _ ↦ ?_⟩,
      fun y _ t _ ↦ Subsingleton.elim (y t) z₀⟩
    rw [Subsingleton.elim (F z₀) 0]
    exact hasDerivWithinAt_const t (Set.Ici 0) z₀

private lemma norm_le_of_quadLyapunov_globalForwardODESol
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {P : Matrix ι ι ℝ} (hP : P.PosDef)
    {c₁ c₂ α : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hα : 0 < α)
    (hc₁_eq : minEig hP.isHermitian = c₁) (hc₂_eq : maxEig hP.isHermitian = c₂)
    (hdec : ∀ w : EuclideanSpace ℝ ι, 2 * ⟪P.toEuclideanLin w, F w⟫_ℝ ≤ -α * ‖w‖ ^ 2)
    {z₀ : EuclideanSpace ℝ ι} {z : ℝ → EuclideanSpace ℝ ι}
    (hz : ODE.IsGlobalForwardODESol F Set.univ z₀ z) {t : ℝ} (ht : 0 ≤ t) :
    ‖z t‖ ≤ Real.sqrt (c₂ / c₁) * ‖z 0‖ * Real.exp (-(α / (2 * c₂)) * t) := by
  let V : ℝ → ℝ := fun s ↦ ⟪z s, P.toEuclideanLin (z s)⟫_ℝ
  let V' : ℝ → ℝ := fun s ↦ 2 * ⟪P.toEuclideanLin (z s), F (z s)⟫_ℝ
  have hV_cont : ContinuousOn V (Set.Ici 0) :=
    hz.continuousOn.inner
      (P.toEuclideanLin.toContinuousLinearMap.continuous.comp_continuousOn hz.continuousOn)
  have hVd : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt V (V' s) (Set.Ici s) s :=
    fun s hs ↦ hasDerivWithinAt_quadForm_comp hP.isHermitian (hz.hasDerivWithinAt_Ici hs)
  have hlow : ∀ s ∈ Set.Ici (0 : ℝ), c₁ * ‖z s‖ ^ 2 ≤ V s := fun s _ ↦ by
    rw [← hc₁_eq]; exact minEig_mul_norm_sq_le_inner hP.isHermitian (z s)
  have hup : ∀ s ∈ Set.Ici (0 : ℝ), V s ≤ c₂ * ‖z s‖ ^ 2 := fun s _ ↦ by
    rw [← hc₂_eq]; exact inner_le_maxEig_mul_norm_sq hP.isHermitian (z s)
  simpa only [sub_zero] using (ODE.quadraticLyapunov_exp_decay hc₁ hc₂ hα.le hV_cont hVd hlow hup
    (fun s _ ↦ hdec (z s)) ht).2

end BlockAndLyapunovHelpers

/-! ### 2. Closed-Loop PID to Augmented Autonomous ODE Equivalence and Lyapunov Decay -/

section PIDAugmentedODE

/-- The autonomous three-block vector field `F_pid` on `ℝ^{3n}` governing the augmented PID error
state `z = (z₀, z₁, z₂)`, defined by `ż₀ = z₁`, `ż₁ = z₂`, and
`ż₂ = g(z₁, z₂, k_i z₀ + k_p z₁ + k_d z₂)` with `g = shiftedPlant2nd f y_star u_star`. -/
def pidAugmentedField {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n))
    (kp ki kd : ℝ) (y_star u_star : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n ⊕ (Fin n ⊕ Fin n))) :
    EuclideanSpace ℝ (Fin n ⊕ (Fin n ⊕ Fin n)) :=
  let z₀ := fstVec2 z; let z₁ := fstVec2 (sndVec2 z); let z₂ := sndVec2 (sndVec2 z)
  vec3 z₁ z₂ (shiftedPlant2nd f y_star u_star (z₁, z₂, ki • z₀ + kp • z₁ + kd • z₂))

theorem pidAugmentedField_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n))
    (kp ki kd : ℝ) (y_star u_star : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n ⊕ (Fin n ⊕ Fin n))) :
    pidAugmentedField f kp ki kd y_star u_star z =
      vec3 (fstVec2 (sndVec2 z)) (sndVec2 (sndVec2 z))
        (shiftedPlant2nd f y_star u_star
          (fstVec2 (sndVec2 z), sndVec2 (sndVec2 z),
            ki • fstVec2 z + kp • fstVec2 (sndVec2 z) + kd • sndVec2 (sndVec2 z))) := by
  rw [pidAugmentedField]

@[simp, grind =]
theorem pidAugmentedField_vec3 {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n))
    (kp ki kd : ℝ) (y_star u_star z₀ z₁ z₂ : EuclideanSpace ℝ (Fin n)) :
    pidAugmentedField f kp ki kd y_star u_star (vec3 z₀ z₁ z₂) =
      vec3 z₁ z₂ (shiftedPlant2nd f y_star u_star (z₁, z₂, ki • z₀ + kp • z₁ + kd • z₂)) := by
  simp [pidAugmentedField_def]

/-- When `f (y_star, 0, u_star) = 0`, the origin is an equilibrium of `pidAugmentedField`. -/
@[simp]
theorem pidAugmentedField_zero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n)}
    (kp ki kd : ℝ) {y_star u_star : EuclideanSpace ℝ (Fin n)}
    (hu_star : f (y_star, 0, u_star) = 0) :
    pidAugmentedField f kp ki kd y_star u_star 0 = 0 := by
  rw [← vec3_zero, pidAugmentedField_vec3]; simp [shiftedPlant2nd_zero hu_star]

/-- If the plant `f` is of class `C¹`, then the augmented autonomous PID vector field
`pidAugmentedField f kp ki kd y_star u_star` is of class `C¹`. -/
theorem contDiff_pidAugmentedField {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 1 f) (kp ki kd : ℝ) (y_star u_star : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 1 (pidAugmentedField f kp ki kd y_star u_star) := by
  have hz₀ := contDiff_fstVec2 (μ := Fin n) (ν := Fin n ⊕ Fin n)
  have hsnd := contDiff_sndVec2 (μ := Fin n) (ν := Fin n ⊕ Fin n)
  have hz₁ := (contDiff_fstVec2 (μ := Fin n) (ν := Fin n)).comp hsnd
  have hz₂ := (contDiff_sndVec2 (μ := Fin n) (ν := Fin n)).comp hsnd
  have hw := ((hz₀.const_smul ki).add (hz₁.const_smul kp)).add (hz₂.const_smul kd)
  have hg := (contDiff_shiftedPlant2nd hf y_star u_star).comp (hz₁.prodMk (hz₂.prodMk hw))
  have heq : pidAugmentedField f kp ki kd y_star u_star = fun z ↦
      vec2 (fstVec2 (sndVec2 z)) (vec2 (sndVec2 (sndVec2 z))
        (shiftedPlant2nd f y_star u_star (fstVec2 (sndVec2 z), sndVec2 (sndVec2 z),
          ki • fstVec2 z + kp • fstVec2 (sndVec2 z) + kd • sndVec2 (sndVec2 z)))) := by
    ext z i; rw [pidAugmentedField_def, vec3_def]
  rw [heq]
  exact contDiff_vec2_comp hz₁ (contDiff_vec2_comp hz₂ hg)

/-- State-dependent linear-like matrix representation `F_pid(z) = A(z) z` of `pidAugmentedField`
on `vec3 z₀ z₁ z₂` via the segment-averaged sensitivity matrices `plant2ndMatA`, `plant2ndMatB`,
and `plant2ndMatTheta` when `f ∈ funcSpacePID n L₁ L₂ b_min` and `f (y_star, 0, u_star) = 0`. -/
theorem pidAugmentedField_vec3_eq_pidSystemMatA {n : ℕ} {L₁ L₂ b_min : ℝ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n)}
    (hf : f ∈ funcSpacePID n L₁ L₂ b_min) {y_star u_star : EuclideanSpace ℝ (Fin n)}
    (hu_star : f (y_star, 0, u_star) = 0) (kp ki kd : ℝ)
    (z₀ z₁ z₂ : EuclideanSpace ℝ (Fin n)) :
    pidAugmentedField f kp ki kd y_star u_star (vec3 z₀ z₁ z₂) =
      (pidSystemMatA n kp ki kd (plant2ndMatA f y_star u_star z₁)
        (plant2ndMatB f y_star u_star z₁ z₂)
        (plant2ndMatTheta f y_star u_star z₁ z₂
          (ki • z₀ + kp • z₁ + kd • z₂))).toEuclideanLin (vec3 z₀ z₁ z₂) := by
  obtain ⟨hdec, _, _, _⟩ :=
    shiftedPlant2nd_decomposition_and_bounds hf hu_star z₁ z₂ (ki • z₀ + kp • z₁ + kd • z₂)
  rw [pidAugmentedField_vec3, hdec, toEuclideanLin_pidSystemMatA_vec3]

/-- The augmented three-block PID trajectory
`z(t) = (∫_0^t (y* - x₁(s)) ds - k_i⁻¹ u*, y* - x₁(t), -x₂(t))` associated with a closed-loop
state trajectory `(x₁, x₂)` and steady-state input `u_star`. -/
def pidAugmentedTraj {n : ℕ} (ki : ℝ) (y_star u_star : EuclideanSpace ℝ (Fin n))
    (x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n ⊕ (Fin n ⊕ Fin n)) :=
  vec3 ((∫ s in (0 : ℝ)..t, (y_star - x₁ s)) - ki⁻¹ • u_star) (y_star - x₁ t) (-x₂ t)

theorem pidAugmentedTraj_def {n : ℕ} (ki : ℝ) (y_star u_star : EuclideanSpace ℝ (Fin n))
    (x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    pidAugmentedTraj ki y_star u_star x₁ x₂ t =
      vec3 ((∫ s in (0 : ℝ)..t, (y_star - x₁ s)) - ki⁻¹ • u_star) (y_star - x₁ t) (-x₂ t) := by
  rw [pidAugmentedTraj]

@[simp, grind =]
theorem pidAugmentedTraj_zero {n : ℕ} (ki : ℝ) (y_star u_star : EuclideanSpace ℝ (Fin n))
    (x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)) :
    pidAugmentedTraj ki y_star u_star x₁ x₂ 0 =
      vec3 (-(ki⁻¹ • u_star)) (y_star - x₁ 0) (-x₂ 0) := by
  simp [pidAugmentedTraj_def]

private lemma pidControlLaw_eq_combo_of_ne_zero {n : ℕ} {kp ki kd : ℝ} (hki : ki ≠ 0)
    (y_star u_star : EuclideanSpace ℝ (Fin n)) (x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    (ki • ((∫ s in (0 : ℝ)..t, (y_star - x₁ s)) - ki⁻¹ • u_star) +
        kp • (y_star - x₁ t) + kd • (-x₂ t)) + u_star =
      pidControlLaw kp ki kd y_star x₁ x₂ t := by
  rw [pidControlLaw_def, smul_sub, smul_smul, mul_inv_cancel₀ hki, one_smul]; abel

/-- **Closed-loop PID to augmented autonomous ODE equivalence**: for any `ki ≠ 0` and any reference
input `u_star`, `(x₁, x₂)` is a closed-loop PID solution on `[0, ∞)` if and only if the augmented
three-block trajectory `pidAugmentedTraj ki y_star u_star x₁ x₂` is a global forward ODE solution
of `ż = pidAugmentedField f kp ki kd y_star u_star z` on `[0, ∞)` starting at
`vec3 (-(ki⁻¹ • u_star)) (y_star - x₁ 0) (-x₂ 0)`. -/
theorem isClosedLoopPIDSol_iff_isGlobalForwardODESol {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n)}
    {kp ki kd : ℝ} (hki : ki ≠ 0) (y_star u_star : EuclideanSpace ℝ (Fin n))
    {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsClosedLoopPIDSol f kp ki kd y_star x₁ x₂ ↔
      ODE.IsGlobalForwardODESol (pidAugmentedField f kp ki kd y_star u_star) Set.univ
        (vec3 (-(ki⁻¹ • u_star)) (y_star - x₁ 0) (-x₂ 0))
        (pidAugmentedTraj ki y_star u_star x₁ x₂) := by
  have htraj_fun : pidAugmentedTraj ki y_star u_star x₁ x₂ =
      fun s ↦ vec3 ((∫ r in (0 : ℝ)..s, (y_star - x₁ r)) - ki⁻¹ • u_star)
        (y_star - x₁ s) (-x₂ s) := funext (pidAugmentedTraj_def ki y_star u_star x₁ x₂)
  rw [isClosedLoopPIDSol_iff, ODE.isGlobalForwardODESol_iff]
  refine ⟨fun ⟨hx₁_cont, hx₁_d, hx₂_d⟩ ↦ ⟨pidAugmentedTraj_zero ki y_star u_star x₁ x₂,
      fun _ _ ↦ trivial, fun t ht ↦ ?_⟩, fun ⟨_, _, hz_d⟩ ↦ ?_⟩
  · rw [pidAugmentedTraj_def, pidAugmentedField_vec3, htraj_fun, hasDerivWithinAt_vec3_fin_iff]
    refine ⟨(hasDerivWithinAt_integral_Ici_zero (continuousOn_const.sub hx₁_cont) ht).sub_const
      (ki⁻¹ • u_star), hasDerivWithinAt_regError (hx₁_d t ht), ?_⟩
    rw [shiftedPlant2nd_apply, sub_sub_cancel, neg_neg,
      pidControlLaw_eq_combo_of_ne_zero hki y_star u_star x₁ x₂ t]
    exact (hx₂_d t ht).neg
  · have hpair : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x₁ (x₂ t) (Set.Ici 0) t ∧
        HasDerivWithinAt x₂ (f (x₁ t, x₂ t, pidControlLaw kp ki kd y_star x₁ x₂ t))
          (Set.Ici 0) t := fun t ht ↦ by
      have hd := hz_d t ht
      rw [pidAugmentedTraj_def, pidAugmentedField_vec3, htraj_fun, hasDerivWithinAt_vec3_fin_iff,
        shiftedPlant2nd_apply, sub_sub_cancel, neg_neg,
        pidControlLaw_eq_combo_of_ne_zero hki y_star u_star x₁ x₂ t] at hd
      exact hasDerivWithinAt_state_of_regError hd.2.1 hd.2.2
    exact ⟨fun t ht ↦ (hpair t ht).1.continuousWithinAt,
      fun t ht ↦ (hpair t ht).1, fun t ht ↦ (hpair t ht).2⟩

/-- The quadratic Lyapunov function `V(z) = ⟪z, P z⟫` on `ℝ^{3n}` associated with
`P = pidLyapunovP n b_min kp ki kd`. -/
def pidLyapunovV (n : ℕ) (b_min kp ki kd : ℝ)
    (z : EuclideanSpace ℝ (Fin n ⊕ (Fin n ⊕ Fin n))) : ℝ :=
  ⟪z, (pidLyapunovP n b_min kp ki kd).toEuclideanLin z⟫_ℝ

theorem pidLyapunovV_def (n : ℕ) (b_min kp ki kd : ℝ)
    (z : EuclideanSpace ℝ (Fin n ⊕ (Fin n ⊕ Fin n))) :
    pidLyapunovV n b_min kp ki kd z =
      ⟪z, (pidLyapunovP n b_min kp ki kd).toEuclideanLin z⟫_ℝ := by
  rw [pidLyapunovV]

/-- Fréchet derivative of `pidLyapunovV`: `DV(z) = 2 ⟪P z, ·⟫`. -/
theorem hasFDerivAt_pidLyapunovV (n : ℕ) (b_min kp ki kd : ℝ)
    (z : EuclideanSpace ℝ (Fin n ⊕ (Fin n ⊕ Fin n))) :
    HasFDerivAt (pidLyapunovV n b_min kp ki kd)
      ((2 : ℝ) • innerSL ℝ ((pidLyapunovP n b_min kp ki kd).toEuclideanLin z)) z :=
  hasFDerivAt_quadForm (isHermitian_pidLyapunovP n b_min kp ki kd) z

private lemma pid_directional_lyapunov_bound {L₁ L₂ b_min kp ki kd : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hb : 0 < b_min)
    (hp : (kp, ki, kd) ∈ omegaPID L₁ L₂ b_min) :
    ∃ α > 0, ∀ (n : ℕ)
      {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n)}, f ∈ funcSpacePID n L₁ L₂ b_min →
      ∀ {y_star u_star : EuclideanSpace ℝ (Fin n)}, f (y_star, 0, u_star) = 0 →
        ∀ z : EuclideanSpace ℝ (Fin n ⊕ (Fin n ⊕ Fin n)),
          2 * ⟪(pidLyapunovP n b_min kp ki kd).toEuclideanLin z,
              pidAugmentedField f kp ki kd y_star u_star z⟫_ℝ ≤ -α * ‖z‖ ^ 2 := by
  obtain ⟨α, hα, hdecay⟩ := exists_pid_common_lyapunov_decay hL₁ hL₂ hb hp
  refine ⟨α, hα, fun n {f} hf {y_star u_star} hu_star z ↦ ?_⟩
  set z₀ := fstVec2 z; set z₁ := fstVec2 (sndVec2 z); set z₂ := sndVec2 (sndVec2 z)
  obtain ⟨_, ha, hb_mat, hθ⟩ :=
    shiftedPlant2nd_decomposition_and_bounds hf hu_star z₁ z₂ (ki • z₀ + kp • z₁ + kd • z₂)
  rw [← vec3_fst_snd_thd z, pidAugmentedField_vec3_eq_pidSystemMatA hf hu_star kp ki kd z₀ z₁ z₂]
  exact (hdecay n _ _ _ ha hb_mat hθ).2 (vec3 z₀ z₁ z₂)

/-- **Uniform Lyapunov dissipation along augmented PID trajectories**: for positive
`(L₁, L₂, b_min)` and `(kp, ki, kd) ∈ omegaPID L₁ L₂ b_min`, there exists `α > 0` (depending only on
`(kp, ki, kd, L₁, L₂, b_min)`) such that along any global forward trajectory `z` of
`pidAugmentedField` for any `n : ℕ` and `f ∈ funcSpacePID n L₁ L₂ b_min` with
`f (y_star, 0, u_star) = 0`, `t ↦ pidLyapunovV n b_min kp ki kd (z t)` has derivative within
`[0, ∞)` bounded above by `-α * ‖z t‖ ^ 2` for every `t ≥ 0`. -/
theorem exists_pid_lyapunov_traj_decay {L₁ L₂ b_min kp ki kd : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hb : 0 < b_min)
    (hp : (kp, ki, kd) ∈ omegaPID L₁ L₂ b_min) :
    ∃ α > 0, ∀ (n : ℕ)
      {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n)}, f ∈ funcSpacePID n L₁ L₂ b_min →
      ∀ {y_star u_star : EuclideanSpace ℝ (Fin n)}, f (y_star, 0, u_star) = 0 →
        ∀ {z_init : EuclideanSpace ℝ (Fin n ⊕ (Fin n ⊕ Fin n))}
          {z : ℝ → EuclideanSpace ℝ (Fin n ⊕ (Fin n ⊕ Fin n))},
          ODE.IsGlobalForwardODESol (pidAugmentedField f kp ki kd y_star u_star)
            Set.univ z_init z →
          ∀ t ∈ Set.Ici (0 : ℝ),
            HasDerivWithinAt (fun s ↦ pidLyapunovV n b_min kp ki kd (z s))
              (2 * ⟪(pidLyapunovP n b_min kp ki kd).toEuclideanLin (z t),
                pidAugmentedField f kp ki kd y_star u_star (z t)⟫_ℝ) (Set.Ici 0) t ∧
            2 * ⟪(pidLyapunovP n b_min kp ki kd).toEuclideanLin (z t),
                pidAugmentedField f kp ki kd y_star u_star (z t)⟫_ℝ ≤ -α * ‖z t‖ ^ 2 := by
  obtain ⟨α, hα, hdir⟩ := pid_directional_lyapunov_bound hL₁ hL₂ hb hp
  exact ⟨α, hα, fun n {f} hf {y_star u_star} hu_star {z_init z} hz t ht ↦
    ⟨hasDerivWithinAt_quadForm_comp (isHermitian_pidLyapunovP n b_min kp ki kd)
      (hz.hasDerivWithinAt ht), hdir n hf hu_star (z t)⟩⟩

/-- **Forward uniqueness on `[0, ∞)` for closed-loop PID trajectories**: for any `C¹` plant `f` and
`ki ≠ 0`, two closed-loop PID solutions with the same initial state at `t = 0` coincide on
`[0, ∞)`. -/
theorem eqOn_Ici_of_isClosedLoopPIDSol {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 1 f) {kp ki kd : ℝ} (hki : ki ≠ 0) {y_star : EuclideanSpace ℝ (Fin n)}
    {x₁ x₂ y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsClosedLoopPIDSol f kp ki kd y_star x₁ x₂)
    (hy : IsClosedLoopPIDSol f kp ki kd y_star y₁ y₂)
    (h1 : x₁ 0 = y₁ 0) (h2 : x₂ 0 = y₂ 0) :
    Set.EqOn x₁ y₁ (Set.Ici 0) ∧ Set.EqOn x₂ y₂ (Set.Ici 0) := by
  have hzx := (isClosedLoopPIDSol_iff_isGlobalForwardODESol hki y_star 0).mp hx
  have hzy := (isClosedLoopPIDSol_iff_isGlobalForwardODESol hki y_star 0).mp hy
  rw [h1, h2] at hzx
  have heq := ODE.eqOn_Ici_of_locallyLipschitzOn
    (contDiff_pidAugmentedField hf kp ki kd y_star 0).locallyLipschitz.locallyLipschitzOn hzx hzy
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hsub : y_star - x₁ t = y_star - y₁ t := by
      simpa [pidAugmentedTraj_def] using congr_arg (fun w ↦ fstVec2 (sndVec2 w)) (heq ht)
    exact sub_right_injective hsub
  · have hneg : -x₂ t = -y₂ t := by
      simpa [pidAugmentedTraj_def] using congr_arg (fun w ↦ sndVec2 (sndVec2 w)) (heq ht)
    exact neg_injective hneg

/-- **Global forward existence and `[0, ∞)`-uniqueness of closed-loop PID trajectories**: for
positive `(L₁, L₂, b_min)`, gains `(kp, ki, kd) ∈ omegaPID L₁ L₂ b_min`, any dimension `n : ℕ`,
any uncertain plant `f ∈ funcSpacePID n L₁ L₂ b_min`, any setpoint `y_star`, and any initial state
`(x₁₀, x₂₀)`, there exists a closed-loop PID solution `(x₁, x₂)` on `[0, ∞)` with `x₁ 0 = x₁₀` and
`x₂ 0 = x₂₀`, unique on `[0, ∞)`. -/
theorem existsUnique_isClosedLoopPIDSol {n : ℕ} {L₁ L₂ b_min kp ki kd : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hb : 0 < b_min) (hp : (kp, ki, kd) ∈ omegaPID L₁ L₂ b_min)
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n)}
    (hf : f ∈ funcSpacePID n L₁ L₂ b_min) (y_star x₁₀ x₂₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n), x₁ 0 = x₁₀ ∧ x₂ 0 = x₂₀ ∧
      IsClosedLoopPIDSol f kp ki kd y_star x₁ x₂ ∧
      ∀ y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin n), y₁ 0 = x₁₀ → y₂ 0 = x₂₀ →
        IsClosedLoopPIDSol f kp ki kd y_star y₁ y₂ →
        Set.EqOn y₁ x₁ (Set.Ici 0) ∧ Set.EqOn y₂ x₂ (Set.Ici 0) := by
  have hki : 0 < ki := (mem_omegaPID_iff.mp hp).2.1
  have hC : ContDiff ℝ 1 f := (mem_funcSpacePID_iff.mp hf).1
  let u_star := equilibriumInputPID hb hf y_star
  have hu_star : f (y_star, 0, u_star) = 0 := equilibriumInputPID_spec hb hf y_star
  obtain ⟨α, hα, hdir⟩ := pid_directional_lyapunov_bound hL₁ hL₂ hb hp
  let z_init := vec3 (-(ki⁻¹ • u_star)) (y_star - x₁₀) (-x₂₀)
  obtain ⟨z, hz, _⟩ := existsUnique_globalForwardODESol_of_quadLyapunov
    (contDiff_pidAugmentedField hC kp ki kd y_star u_star)
    (posDef_pidLyapunovP hL₁ hL₂ hb hp n) hα (hdir n hf hu_star) z_init
  let x₁ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ y_star - fstVec2 (sndVec2 (z t))
  let x₂ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ -sndVec2 (sndVec2 (z t))
  have hx₁₀ : x₁ 0 = x₁₀ := by simp [x₁, hz.apply_zero, z_init]
  have hx₂₀ : x₂ 0 = x₂₀ := by simp [x₂, hz.apply_zero, z_init]
  have hz₀_d : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ fstVec2 (z s)) (fstVec2 (sndVec2 (z t))) (Set.Ici 0) t :=
    fun t ht ↦ by
      have hd := (fstVec2CLM (Fin n) (Fin n ⊕ Fin n)).hasFDerivAt.comp_hasDerivWithinAt t
        (hz.hasDerivWithinAt ht)
      simpa only [Function.comp_def, fstVec2CLM_apply, pidAugmentedField_def, fstVec2_vec3] using hd
  have hz₁_cont : ContinuousOn (fun s ↦ fstVec2 (sndVec2 (z s))) (Set.Ici 0) :=
    ((fstVec2CLM (Fin n) (Fin n)).continuous.comp
      (sndVec2CLM (Fin n) (Fin n ⊕ Fin n)).continuous).comp_continuousOn hz.continuousOn
      |>.congr fun s _ ↦ by simp [fstVec2CLM_apply, sndVec2CLM_apply]
  have htraj_eq : Set.EqOn (pidAugmentedTraj ki y_star u_star x₁ x₂) z (Set.Ici 0) :=
    fun t (ht : 0 ≤ t) ↦ by
      have herr : (fun s ↦ y_star - x₁ s) = fun s ↦ fstVec2 (sndVec2 (z s)) :=
        funext fun s ↦ sub_sub_cancel y_star _
      have hint_eq : (∫ s in (0 : ℝ)..t, (y_star - x₁ s)) = fstVec2 (z t) - fstVec2 (z 0) := by
        rw [herr]; exact integral_eq_sub_of_hasDerivWithinAt_Ici_zero hz₁_cont hz₀_d ht
      have hz₀_zero : fstVec2 (z 0) = -(ki⁻¹ • u_star) := by simp [hz.apply_zero, z_init]
      have h0_blk : (∫ s in (0 : ℝ)..t, (y_star - x₁ s)) - ki⁻¹ • u_star = fstVec2 (z t) := by
        rw [hint_eq, hz₀_zero]; abel
      rw [pidAugmentedTraj_def, h0_blk]
      simp only [x₁, x₂, sub_sub_cancel, neg_neg, vec3_fst_snd_thd]
  have hsol : IsClosedLoopPIDSol f kp ki kd y_star x₁ x₂ := by
    rw [isClosedLoopPIDSol_iff_isGlobalForwardODESol hki.ne' y_star u_star, hx₁₀, hx₂₀]
    exact hz.congr htraj_eq
  exact ⟨x₁, x₂, hx₁₀, hx₂₀, hsol, fun y₁ y₂ hy₁₀ hy₂₀ hysol ↦
    eqOn_Ici_of_isClosedLoopPIDSol hC hki.ne' hysol hsol
      (hy₁₀.trans hx₁₀.symm) (hy₂₀.trans hx₂₀.symm)⟩

end PIDAugmentedODE

/-! ### 3. Global Exponential Regulation under MIMO PID Control -/

section PIDExponentialRegulation

/-- **Uniform global exponential regulation under MIMO PID feedback**: for positive
`(L₁, L₂, b_min)` and gains `(kp, ki, kd) ∈ omegaPID L₁ L₂ b_min`, there exist constants `M > 0`
and `lam > 0` (depending only on `(kp, ki, kd, L₁, L₂, b_min)` and independent of the dimension `n`,
the plant `f`, the setpoint `y_star`, and the initial state) such that for every `n : ℕ`, every
`f ∈ funcSpacePID n L₁ L₂ b_min`, every `y_star`, every steady-state input `u_star` solving
`f (y_star, 0, u_star) = 0`, and every closed-loop PID trajectory `(x₁, x₂)`, the regulation error
`e(t) = y_star - x₁(t)` decays exponentially on `[0, ∞)` in both the `derivWithin` formulation and
the state-velocity `‖x₂(t)‖` formulation. -/
theorem pid_exponential_regulation {L₁ L₂ b_min kp ki kd : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hb : 0 < b_min) (hp : (kp, ki, kd) ∈ omegaPID L₁ L₂ b_min) :
    ∃ M > 0, ∃ lam > 0, ∀ (n : ℕ)
      {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n)}, f ∈ funcSpacePID n L₁ L₂ b_min →
      ∀ (y_star : EuclideanSpace ℝ (Fin n)) {u_star : EuclideanSpace ℝ (Fin n)},
        f (y_star, 0, u_star) = 0 →
        ∀ {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)}, IsClosedLoopPIDSol f kp ki kd y_star x₁ x₂ →
          ∀ {t : ℝ}, 0 ≤ t →
            ‖y_star - x₁ t‖ + ‖derivWithin (fun s ↦ y_star - x₁ s) (Set.Ici 0) t‖ ≤
                M * Real.exp (-lam * t) *
                  (‖y_star - x₁ 0‖ + ‖derivWithin (fun s ↦ y_star - x₁ s) (Set.Ici 0) 0‖ +
                    ‖u_star‖) ∧
              ‖y_star - x₁ t‖ + ‖x₂ t‖ ≤
                M * Real.exp (-lam * t) * (‖y_star - x₁ 0‖ + ‖x₂ 0‖ + ‖u_star‖) := by
  have hki : 0 < ki := (mem_omegaPID_iff.mp hp).2.1
  let hP₁ := posDef_pidLyapunovP hL₁ hL₂ hb hp 1
  let c₁ : ℝ := minEig hP₁.isHermitian; let c₂ : ℝ := maxEig hP₁.isHermitian
  have hc₁ : 0 < c₁ := minEig_pos_of_posDef hP₁; have hc₂ : 0 < c₂ := maxEig_pos_of_posDef hP₁
  obtain ⟨α, hα, hdir⟩ := pid_directional_lyapunov_bound hL₁ hL₂ hb hp
  let M₁ : ℝ := Real.sqrt (2 * c₂ / c₁)
  have hM₁ : 0 < M₁ := Real.sqrt_pos.mpr (by positivity)
  let M : ℝ := max M₁ (M₁ / ki); let lam : ℝ := α / (2 * c₂)
  refine ⟨M, lt_of_lt_of_le hM₁ (le_max_left _ _), lam, by positivity,
    fun n {f} hf y_star {u_star} hu_star {x₁ x₂} hsol {t} ht ↦ ?_⟩
  have hvel_eq : ‖y_star - x₁ t‖ + ‖x₂ t‖ ≤
      M * Real.exp (-lam * t) * (‖y_star - x₁ 0‖ + ‖x₂ 0‖ + ‖u_star‖) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Subsingleton.elim (y_star - x₁ t) 0, Subsingleton.elim (x₂ t) 0,
        Subsingleton.elim (y_star - x₁ 0) 0, Subsingleton.elim (x₂ 0) 0,
        Subsingleton.elim u_star 0, norm_zero, add_zero, mul_zero, le_rfl]
    · let _ : NeZero n := ⟨hn.ne'⟩
      have hz := (isClosedLoopPIDSol_iff_isGlobalForwardODESol hki.ne' y_star u_star).mp hsol
      have hzt := norm_le_of_quadLyapunov_globalForwardODESol
        (posDef_pidLyapunovP hL₁ hL₂ hb hp n) hc₁ hc₂ hα
        (minEig_pidLyapunovP_eq_one n b_min kp ki kd)
        (maxEig_pidLyapunovP_eq_one n b_min kp ki kd) (hdir n hf hu_star) hz ht
      have herr_le : ‖y_star - x₁ t‖ + ‖x₂ t‖ ≤
          Real.sqrt 2 * ‖pidAugmentedTraj ki y_star u_star x₁ x₂ t‖ := by
        simpa only [pidAugmentedTraj_def, norm_neg] using
          add_norm_snd_thd_le_sqrt_two_mul_norm_vec3
            ((∫ s in (0 : ℝ)..t, (y_star - x₁ s)) - ki⁻¹ • u_star) (y_star - x₁ t) (-x₂ t)
      have hz₀_le : ‖pidAugmentedTraj ki y_star u_star x₁ x₂ 0‖ ≤
          ‖y_star - x₁ 0‖ + ‖x₂ 0‖ + ki⁻¹ * ‖u_star‖ := by
        have h3 := norm_vec3_le_add_norm (-(ki⁻¹ • u_star)) (y_star - x₁ 0) (-x₂ 0)
        rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hki.le), norm_neg] at h3
        rw [pidAugmentedTraj_zero]; linarith
      have hsqrt_mul : Real.sqrt 2 * Real.sqrt (c₂ / c₁) = M₁ := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← mul_div_assoc]
      have hM₁_comb : M₁ * (‖y_star - x₁ 0‖ + ‖x₂ 0‖ + ki⁻¹ * ‖u_star‖) ≤
          M * (‖y_star - x₁ 0‖ + ‖x₂ 0‖ + ‖u_star‖) := by
        have hle1 : M₁ ≤ M := le_max_left _ _
        have hle2 : M₁ * ki⁻¹ ≤ M := by rw [← div_eq_mul_inv]; exact le_max_right _ _
        nlinarith [norm_nonneg (y_star - x₁ 0), norm_nonneg (x₂ 0), norm_nonneg u_star]
      calc ‖y_star - x₁ t‖ + ‖x₂ t‖
          ≤ Real.sqrt 2 * (Real.sqrt (c₂ / c₁) * ‖pidAugmentedTraj ki y_star u_star x₁ x₂ 0‖ *
              Real.exp (-lam * t)) :=
            herr_le.trans (mul_le_mul_of_nonneg_left
              (by simpa only [lam, neg_div] using hzt) (Real.sqrt_nonneg 2))
        _ = M₁ * Real.exp (-lam * t) * ‖pidAugmentedTraj ki y_star u_star x₁ x₂ 0‖ := by
            rw [← mul_assoc, ← mul_assoc, hsqrt_mul]; ring
        _ ≤ M₁ * Real.exp (-lam * t) * (‖y_star - x₁ 0‖ + ‖x₂ 0‖ + ki⁻¹ * ‖u_star‖) :=
            mul_le_mul_of_nonneg_left hz₀_le (by positivity)
        _ ≤ M * Real.exp (-lam * t) * (‖y_star - x₁ 0‖ + ‖x₂ 0‖ + ‖u_star‖) := by
            nlinarith [Real.exp_nonneg (-lam * t)]
  have hx₁_d := (isClosedLoopPIDSol_iff.mp hsol).2.1
  have hdt : ‖derivWithin (fun s ↦ y_star - x₁ s) (Set.Ici 0) t‖ = ‖x₂ t‖ := by
    rw [derivWithin_regError ht (hx₁_d t ht), norm_neg]
  have hd0 : ‖derivWithin (fun s ↦ y_star - x₁ s) (Set.Ici 0) 0‖ = ‖x₂ 0‖ := by
    rw [derivWithin_regError (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
      (hx₁_d 0 (le_rfl : (0 : ℝ) ∈ Set.Ici 0)), norm_neg]
  rw [hdt, hd0]; exact ⟨hvel_eq, hvel_eq⟩

/-- Specialized form of `pid_exponential_regulation` expressed directly in terms of the canonical
unique steady-state input `equilibriumInputPID hb hf y_star`. -/
theorem pid_exponential_regulation_equilibriumInput {L₁ L₂ b_min kp ki kd : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hb : 0 < b_min) (hp : (kp, ki, kd) ∈ omegaPID L₁ L₂ b_min) :
    ∃ M > 0, ∃ lam > 0, ∀ (n : ℕ)
      {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n)} (hf : f ∈ funcSpacePID n L₁ L₂ b_min)
      (y_star : EuclideanSpace ℝ (Fin n)) {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)},
      IsClosedLoopPIDSol f kp ki kd y_star x₁ x₂ → ∀ {t : ℝ}, 0 ≤ t →
        ‖y_star - x₁ t‖ + ‖derivWithin (fun s ↦ y_star - x₁ s) (Set.Ici 0) t‖ ≤
            M * Real.exp (-lam * t) *
              (‖y_star - x₁ 0‖ + ‖derivWithin (fun s ↦ y_star - x₁ s) (Set.Ici 0) 0‖ +
                ‖equilibriumInputPID hb hf y_star‖) ∧
          ‖y_star - x₁ t‖ + ‖x₂ t‖ ≤
            M * Real.exp (-lam * t) *
              (‖y_star - x₁ 0‖ + ‖x₂ 0‖ + ‖equilibriumInputPID hb hf y_star‖) := by
  obtain ⟨M, hM, lam, hlam, hreg⟩ := pid_exponential_regulation hL₁ hL₂ hb hp
  exact ⟨M, hM, lam, hlam, fun n {f} hf y_star {x₁ x₂} hsol {t} ht ↦
    hreg n hf y_star (equilibriumInputPID_spec hb hf y_star) hsol ht⟩

private lemma isBounded_pidClosedLoop_state_and_input {n : ℕ} {L₁ L₂ b_min kp ki kd : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hb : 0 < b_min) (hp : (kp, ki, kd) ∈ omegaPID L₁ L₂ b_min)
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n)} (hf : f ∈ funcSpacePID n L₁ L₂ b_min)
    (y_star : EuclideanSpace ℝ (Fin n)) {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hsol : IsClosedLoopPIDSol f kp ki kd y_star x₁ x₂) :
    Bornology.IsBounded (x₁ '' Set.Ici 0) ∧ Bornology.IsBounded (x₂ '' Set.Ici 0) ∧
      Bornology.IsBounded (pidControlLaw kp ki kd y_star x₁ x₂ '' Set.Ici 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨?_, ?_, ?_⟩ <;>
      exact isBounded_iff_forall_norm_le.mpr ⟨0, fun v _ ↦ by rw [Subsingleton.elim v 0, norm_zero]⟩
  · let _ : NeZero n := ⟨hn.ne'⟩
    rcases mem_omegaPID_iff.mp hp with ⟨hkp, hki, hkd, _, _⟩
    let u_star := equilibriumInputPID hb hf y_star
    let hPn := posDef_pidLyapunovP hL₁ hL₂ hb hp n
    obtain ⟨α, hα, hdir⟩ := pid_directional_lyapunov_bound hL₁ hL₂ hb hp
    have hz := (isClosedLoopPIDSol_iff_isGlobalForwardODESol hki.ne' y_star u_star).mp hsol
    let z := pidAugmentedTraj ki y_star u_star x₁ x₂
    let B : ℝ := Real.sqrt (maxEig hPn.isHermitian / minEig hPn.isHermitian) * ‖z 0‖
    have hz_le : ∀ t ∈ Set.Ici (0 : ℝ), ‖z t‖ ≤ B := fun t ht ↦ by
      have hzt := norm_le_of_quadLyapunov_globalForwardODESol hPn (minEig_pos_of_posDef hPn)
        (maxEig_pos_of_posDef hPn) hα rfl rfl
        (hdir n hf (equilibriumInputPID_spec hb hf y_star)) hz ht
      have hexp : Real.exp (-(α / (2 * maxEig hPn.isHermitian)) * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (div_pos hα (mul_pos two_pos (maxEig_pos_of_posDef hPn))).le) ht)
      exact hzt.trans (mul_le_of_le_one_right
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hexp)
    refine ⟨isBounded_iff_forall_norm_le.mpr ⟨‖y_star‖ + B, ?_⟩,
      isBounded_iff_forall_norm_le.mpr ⟨B, ?_⟩,
      isBounded_iff_forall_norm_le.mpr ⟨(ki + kp + kd) * B + ‖u_star‖, ?_⟩⟩
    · rintro _ ⟨t, ht, rfl⟩
      have h1 : ‖y_star - x₁ t‖ ≤ B := (norm_le_norm_vec3_snd _ _ _).trans (hz_le t ht)
      have hsub := norm_sub_le y_star (y_star - x₁ t)
      rw [sub_sub_cancel] at hsub; linarith
    · rintro _ ⟨t, ht, rfl⟩
      simpa only [norm_neg] using (norm_le_norm_vec3_thd _ _ _).trans (hz_le t ht)
    · rintro _ ⟨t, ht, rfl⟩
      have h0 : ‖(∫ s in (0 : ℝ)..t, (y_star - x₁ s)) - ki⁻¹ • u_star‖ ≤ B :=
        (norm_le_norm_vec3_fst _ _ _).trans (hz_le t ht)
      have h1 : ‖y_star - x₁ t‖ ≤ B := (norm_le_norm_vec3_snd _ _ _).trans (hz_le t ht)
      have h2 : ‖-x₂ t‖ ≤ B := (norm_le_norm_vec3_thd _ _ _).trans (hz_le t ht)
      rw [← pidControlLaw_eq_combo_of_ne_zero hki.ne' y_star u_star x₁ x₂ t]
      set a₀ := ki • ((∫ s in (0 : ℝ)..t, (y_star - x₁ s)) - ki⁻¹ • u_star)
      set a₁ := kp • (y_star - x₁ t); set a₂ := kd • (-x₂ t)
      have hn0 : ‖a₀‖ ≤ ki * B := by
        rw [norm_smul, Real.norm_of_nonneg hki.le]; exact mul_le_mul_of_nonneg_left h0 hki.le
      have hn1 : ‖a₁‖ ≤ kp * B := by
        rw [norm_smul, Real.norm_of_nonneg hkp.le]; exact mul_le_mul_of_nonneg_left h1 hkp.le
      have hn2 : ‖a₂‖ ≤ kd * B := by
        rw [norm_smul, Real.norm_of_nonneg hkd.le]; exact mul_le_mul_of_nonneg_left h2 hkd.le
      linarith [norm_add_le (a₀ + a₁ + a₂) u_star, norm_add_le (a₀ + a₁) a₂, norm_add_le a₀ a₁]

/-- **Complete closed-loop well-posedness, boundedness, and uniform exponential regulation for MIMO
PID control**: for positive `(L₁, L₂, b_min)` and `(kp, ki, kd) ∈ omegaPID L₁ L₂ b_min`, there exist
uniform constants `M > 0` and `lam > 0` (depending only on `(kp, ki, kd, L₁, L₂, b_min)`) such that
for every `n : ℕ`, every `f ∈ funcSpacePID n L₁ L₂ b_min`, and every setpoint `y_star`, the
steady-state equation `f (y_star, 0, u_star) = 0` has a unique solution, and for every initial state
`(x₁₀, x₂₀)` there exists a `[0, ∞)`-unique closed-loop PID trajectory `(x₁, x₂)` whose states and
control input `pidControlLaw` are bounded on `[0, ∞)` and whose regulation error satisfies the
uniform exponential decay estimate. -/
theorem pid_closedLoop_existsUnique_and_exponential_regulation {L₁ L₂ b_min kp ki kd : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hb : 0 < b_min) (hp : (kp, ki, kd) ∈ omegaPID L₁ L₂ b_min) :
    ∃ M > 0, ∃ lam > 0, ∀ (n : ℕ)
      {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n)}, f ∈ funcSpacePID n L₁ L₂ b_min →
      ∀ (y_star : EuclideanSpace ℝ (Fin n)),
        (∃! u_star : EuclideanSpace ℝ (Fin n), f (y_star, 0, u_star) = 0) ∧
        ∀ (x₁₀ x₂₀ : EuclideanSpace ℝ (Fin n)),
          ∃ x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n), x₁ 0 = x₁₀ ∧ x₂ 0 = x₂₀ ∧
            IsClosedLoopPIDSol f kp ki kd y_star x₁ x₂ ∧
            (∀ y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin n), y₁ 0 = x₁₀ → y₂ 0 = x₂₀ →
              IsClosedLoopPIDSol f kp ki kd y_star y₁ y₂ →
              Set.EqOn y₁ x₁ (Set.Ici 0) ∧ Set.EqOn y₂ x₂ (Set.Ici 0)) ∧
            Bornology.IsBounded (x₁ '' Set.Ici 0) ∧ Bornology.IsBounded (x₂ '' Set.Ici 0) ∧
            Bornology.IsBounded (pidControlLaw kp ki kd y_star x₁ x₂ '' Set.Ici 0) ∧
            ∀ {u_star : EuclideanSpace ℝ (Fin n)}, f (y_star, 0, u_star) = 0 → ∀ {t : ℝ}, 0 ≤ t →
              ‖y_star - x₁ t‖ + ‖derivWithin (fun s ↦ y_star - x₁ s) (Set.Ici 0) t‖ ≤
                  M * Real.exp (-lam * t) *
                    (‖y_star - x₁ 0‖ +
                      ‖derivWithin (fun s ↦ y_star - x₁ s) (Set.Ici 0) 0‖ + ‖u_star‖) ∧
                ‖y_star - x₁ t‖ + ‖x₂ t‖ ≤
                  M * Real.exp (-lam * t) * (‖y_star - x₁ 0‖ + ‖x₂ 0‖ + ‖u_star‖) := by
  obtain ⟨M, hM, lam, hlam, hreg⟩ := pid_exponential_regulation hL₁ hL₂ hb hp
  refine ⟨M, hM, lam, hlam, fun n {f} hf y_star ↦
    ⟨existsUnique_eq_zero_of_mem_funcSpacePID hb hf y_star, fun x₁₀ x₂₀ ↦ ?_⟩⟩
  obtain ⟨x₁, x₂, hx₁₀, hx₂₀, hsol, huniq⟩ :=
    existsUnique_isClosedLoopPIDSol hL₁ hL₂ hb hp hf y_star x₁₀ x₂₀
  obtain ⟨hb₁, hb₂, hbu⟩ :=
    isBounded_pidClosedLoop_state_and_input hL₁ hL₂ hb hp hf y_star hsol
  exact ⟨x₁, x₂, hx₁₀, hx₂₀, hsol, huniq, hb₁, hb₂, hbu,
    fun {u_star} hu_star {t} ht ↦ hreg n hf y_star hu_star hsol ht⟩

end PIDExponentialRegulation

/-! ### 4. Closed-Loop PD to Autonomous ODE Equivalence and Global Exponential Regulation -/

section PDRegulation

/-- The autonomous two-block vector field `F_pd` on `ℝ^{2n}` governing the PD regulation-error
state `z = (z₁, z₂) = (y* - x₁, -x₂)`, defined by `ż₁ = z₂` and
`ż₂ = shiftedPlant2nd f y_star 0 (z₁, z₂, k_p z₁ + k_d z₂)`. -/
def pdAugmentedField {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n))
    (kp kd : ℝ) (y_star : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  vec2 (sndVec2 z)
    (shiftedPlant2nd f y_star 0 (fstVec2 z, sndVec2 z, kp • fstVec2 z + kd • sndVec2 z))

theorem pdAugmentedField_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n))
    (kp kd : ℝ) (y_star : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    pdAugmentedField f kp kd y_star z =
      vec2 (sndVec2 z)
        (shiftedPlant2nd f y_star 0 (fstVec2 z, sndVec2 z, kp • fstVec2 z + kd • sndVec2 z)) := by
  rw [pdAugmentedField]

@[simp, grind =]
theorem pdAugmentedField_vec2 {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n))
    (kp kd : ℝ) (y_star z₁ z₂ : EuclideanSpace ℝ (Fin n)) :
    pdAugmentedField f kp kd y_star (vec2 z₁ z₂) =
      vec2 z₂ (shiftedPlant2nd f y_star 0 (z₁, z₂, kp • z₁ + kd • z₂)) := by
  simp [pdAugmentedField_def]

/-- When `f (y_star, 0, 0) = 0`, the origin is an equilibrium of `pdAugmentedField`. -/
@[simp]
theorem pdAugmentedField_zero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n)}
    (kp kd : ℝ) {y_star : EuclideanSpace ℝ (Fin n)} (h0 : f (y_star, 0, 0) = 0) :
    pdAugmentedField f kp kd y_star 0 = 0 := by
  rw [← vec2_zero, pdAugmentedField_vec2]; simp [shiftedPlant2nd_zero h0]

/-- If the plant `f` is of class `C¹`, then `pdAugmentedField f kp kd y_star` is of class `C¹`. -/
theorem contDiff_pdAugmentedField {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 1 f) (kp kd : ℝ) (y_star : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 1 (pdAugmentedField f kp kd y_star) := by
  have hz₁ := contDiff_fstVec2 (μ := Fin n) (ν := Fin n)
  have hz₂ := contDiff_sndVec2 (μ := Fin n) (ν := Fin n)
  have hw := (hz₁.const_smul kp).add (hz₂.const_smul kd)
  have hg := (contDiff_shiftedPlant2nd hf y_star 0).comp (hz₁.prodMk (hz₂.prodMk hw))
  have heq : pdAugmentedField f kp kd y_star = fun z ↦
      vec2 (sndVec2 z)
        (shiftedPlant2nd f y_star 0 (fstVec2 z, sndVec2 z, kp • fstVec2 z + kd • sndVec2 z)) :=
    funext (pdAugmentedField_def f kp kd y_star)
  rw [heq]
  exact contDiff_vec2_comp hz₂ hg

/-- State-dependent linear-like matrix representation `F_pd(z) = A(z) z` of `pdAugmentedField`
on `vec2 z₁ z₂` when `f ∈ funcSpacePD n L₁ L₂ b_min y_star`. -/
theorem pdAugmentedField_vec2_eq_pdSystemMatA {n : ℕ} {L₁ L₂ b_min : ℝ}
    {y_star : EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n)}
    (hf : f ∈ funcSpacePD n L₁ L₂ b_min y_star) (kp kd : ℝ) (z₁ z₂ : EuclideanSpace ℝ (Fin n)) :
    pdAugmentedField f kp kd y_star (vec2 z₁ z₂) =
      (pdSystemMatA n kp kd (plant2ndMatA f y_star 0 z₁) (plant2ndMatB f y_star 0 z₁ z₂)
        (plant2ndMatTheta f y_star 0 z₁ z₂ (kp • z₁ + kd • z₂))).toEuclideanLin (vec2 z₁ z₂) := by
  obtain ⟨hf_pid, h0⟩ := mem_funcSpacePD_iff.mp hf
  obtain ⟨hdec, _, _, _⟩ :=
    shiftedPlant2nd_decomposition_and_bounds hf_pid h0 z₁ z₂ (kp • z₁ + kd • z₂)
  rw [pdAugmentedField_vec2, hdec, toEuclideanLin_pdSystemMatA_vec2]

/-- The two-block PD regulation-error trajectory `z(t) = (y* - x₁(t), -x₂(t))`. -/
def pdAugmentedTraj {n : ℕ} (y_star : EuclideanSpace ℝ (Fin n))
    (x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  vec2 (y_star - x₁ t) (-x₂ t)

theorem pdAugmentedTraj_def {n : ℕ} (y_star : EuclideanSpace ℝ (Fin n))
    (x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    pdAugmentedTraj y_star x₁ x₂ t = vec2 (y_star - x₁ t) (-x₂ t) := by
  rw [pdAugmentedTraj]

@[simp, grind =]
theorem pdAugmentedTraj_zero {n : ℕ} (y_star : EuclideanSpace ℝ (Fin n))
    (x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)) :
    pdAugmentedTraj y_star x₁ x₂ 0 = vec2 (y_star - x₁ 0) (-x₂ 0) := by
  rw [pdAugmentedTraj_def]

/-- **Closed-loop PD to autonomous error ODE equivalence**: `(x₁, x₂)` is a closed-loop PD solution
on `[0, ∞)` if and only if `pdAugmentedTraj y_star x₁ x₂` is a global forward ODE solution of
`ż = pdAugmentedField f kp kd y_star z` on `[0, ∞)` starting at `vec2 (y_star - x₁ 0) (-x₂ 0)`. -/
theorem isClosedLoopPDSol_iff_isGlobalForwardODESol {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n)}
    (kp kd : ℝ) (y_star : EuclideanSpace ℝ (Fin n)) {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsClosedLoopPDSol f kp kd y_star x₁ x₂ ↔
      ODE.IsGlobalForwardODESol (pdAugmentedField f kp kd y_star) Set.univ
        (vec2 (y_star - x₁ 0) (-x₂ 0)) (pdAugmentedTraj y_star x₁ x₂) := by
  have htraj_fun : pdAugmentedTraj y_star x₁ x₂ = fun s ↦ vec2 (y_star - x₁ s) (-x₂ s) :=
    funext (pdAugmentedTraj_def y_star x₁ x₂)
  rw [isClosedLoopPDSol_iff, ODE.isGlobalForwardODESol_iff]
  refine ⟨fun ⟨_, hx₁_d, hx₂_d⟩ ↦ ⟨pdAugmentedTraj_zero y_star x₁ x₂,
      fun _ _ ↦ trivial, fun t ht ↦ ?_⟩, fun ⟨_, _, hz_d⟩ ↦ ?_⟩
  · rw [pdAugmentedTraj_def, pdAugmentedField_vec2, htraj_fun, hasDerivWithinAt_vec2_fin_iff,
      shiftedPlant2nd_apply, sub_sub_cancel, neg_neg, add_zero, ← pdControlLaw_def]
    exact ⟨hasDerivWithinAt_regError (hx₁_d t ht), (hx₂_d t ht).neg⟩
  · have hpair : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x₁ (x₂ t) (Set.Ici 0) t ∧
        HasDerivWithinAt x₂ (f (x₁ t, x₂ t, pdControlLaw kp kd y_star x₁ x₂ t))
          (Set.Ici 0) t := fun t ht ↦ by
      have hd := hz_d t ht
      rw [pdAugmentedTraj_def, pdAugmentedField_vec2, htraj_fun, hasDerivWithinAt_vec2_fin_iff,
        shiftedPlant2nd_apply, sub_sub_cancel, neg_neg, add_zero, ← pdControlLaw_def] at hd
      exact hasDerivWithinAt_state_of_regError hd.1 hd.2
    exact ⟨fun t ht ↦ (hpair t ht).1.continuousWithinAt,
      fun t ht ↦ (hpair t ht).1, fun t ht ↦ (hpair t ht).2⟩

/-- The quadratic Lyapunov function `V(z) = ⟪z, P z⟫` on `ℝ^{2n}` associated with
`P = pdLyapunovP n b_min kp kd`. -/
def pdLyapunovV (n : ℕ) (b_min kp kd : ℝ) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : ℝ :=
  ⟪z, (pdLyapunovP n b_min kp kd).toEuclideanLin z⟫_ℝ

theorem pdLyapunovV_def (n : ℕ) (b_min kp kd : ℝ) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    pdLyapunovV n b_min kp kd z = ⟪z, (pdLyapunovP n b_min kp kd).toEuclideanLin z⟫_ℝ := by
  rw [pdLyapunovV]

/-- Fréchet derivative of `pdLyapunovV`: `DV(z) = 2 ⟪P z, ·⟫`. -/
theorem hasFDerivAt_pdLyapunovV (n : ℕ) (b_min kp kd : ℝ)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    HasFDerivAt (pdLyapunovV n b_min kp kd)
      ((2 : ℝ) • innerSL ℝ ((pdLyapunovP n b_min kp kd).toEuclideanLin z)) z :=
  hasFDerivAt_quadForm (isHermitian_pdLyapunovP n b_min kp kd) z

private lemma pd_directional_lyapunov_bound {L₁ L₂ b_min kp kd : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hb : 0 < b_min) (hp : (kp, kd) ∈ omegaPD L₁ L₂ b_min) :
    ∃ β > 0, ∀ (n : ℕ) {y_star : EuclideanSpace ℝ (Fin n)}
      {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n)}, f ∈ funcSpacePD n L₁ L₂ b_min y_star →
      ∀ z : EuclideanSpace ℝ (Fin n ⊕ Fin n),
        2 * ⟪(pdLyapunovP n b_min kp kd).toEuclideanLin z,
            pdAugmentedField f kp kd y_star z⟫_ℝ ≤ -β * ‖z‖ ^ 2 := by
  obtain ⟨β, hβ, hdecay⟩ := exists_pd_common_lyapunov_decay hL₁ hL₂ hb hp
  refine ⟨β, hβ, fun n {y_star f} hf z ↦ ?_⟩
  obtain ⟨hf_pid, h0⟩ := mem_funcSpacePD_iff.mp hf
  set z₁ := fstVec2 z; set z₂ := sndVec2 z
  obtain ⟨_, ha, hb_mat, hθ⟩ :=
    shiftedPlant2nd_decomposition_and_bounds hf_pid h0 z₁ z₂ (kp • z₁ + kd • z₂)
  rw [← vec2_fstVec2_sndVec2 z, pdAugmentedField_vec2_eq_pdSystemMatA hf kp kd z₁ z₂]
  exact (hdecay n _ _ _ ha hb_mat hθ).2 (vec2 z₁ z₂)

/-- **Uniform Lyapunov dissipation along autonomous PD trajectories**: for positive
`(L₁, L₂, b_min)` and `(kp, kd) ∈ omegaPD L₁ L₂ b_min`, there exists `β > 0` (depending only on
`(kp, kd, L₁, L₂, b_min)`) such that along any global forward trajectory `z` of `pdAugmentedField`
for any `n : ℕ` and `f ∈ funcSpacePD n L₁ L₂ b_min y_star`, `t ↦ pdLyapunovV n b_min kp kd (z t)`
has derivative within `[0, ∞)` bounded above by `-β * ‖z t‖ ^ 2` for all `t ≥ 0`. -/
theorem exists_pd_lyapunov_traj_decay {L₁ L₂ b_min kp kd : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hb : 0 < b_min) (hp : (kp, kd) ∈ omegaPD L₁ L₂ b_min) :
    ∃ β > 0, ∀ (n : ℕ) {y_star : EuclideanSpace ℝ (Fin n)}
      {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n)}, f ∈ funcSpacePD n L₁ L₂ b_min y_star →
      ∀ {z_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
        {z : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n)},
        ODE.IsGlobalForwardODESol (pdAugmentedField f kp kd y_star) Set.univ z_init z →
        ∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt (fun s ↦ pdLyapunovV n b_min kp kd (z s))
            (2 * ⟪(pdLyapunovP n b_min kp kd).toEuclideanLin (z t),
              pdAugmentedField f kp kd y_star (z t)⟫_ℝ) (Set.Ici 0) t ∧
          2 * ⟪(pdLyapunovP n b_min kp kd).toEuclideanLin (z t),
              pdAugmentedField f kp kd y_star (z t)⟫_ℝ ≤ -β * ‖z t‖ ^ 2 := by
  obtain ⟨β, hβ, hdir⟩ := pd_directional_lyapunov_bound hL₁ hL₂ hb hp
  exact ⟨β, hβ, fun n {y_star f} hf {z_init z} hz t ht ↦
    ⟨hasDerivWithinAt_quadForm_comp (isHermitian_pdLyapunovP n b_min kp kd)
      (hz.hasDerivWithinAt ht), hdir n hf (z t)⟩⟩

/-- **Forward uniqueness on `[0, ∞)` for closed-loop PD trajectories**: for any `C¹` plant `f`, two
closed-loop PD solutions with the same initial state at `t = 0` coincide on `[0, ∞)`. -/
theorem eqOn_Ici_of_isClosedLoopPDSol {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 1 f) (kp kd : ℝ) {y_star : EuclideanSpace ℝ (Fin n)}
    {x₁ x₂ y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsClosedLoopPDSol f kp kd y_star x₁ x₂) (hy : IsClosedLoopPDSol f kp kd y_star y₁ y₂)
    (h1 : x₁ 0 = y₁ 0) (h2 : x₂ 0 = y₂ 0) :
    Set.EqOn x₁ y₁ (Set.Ici 0) ∧ Set.EqOn x₂ y₂ (Set.Ici 0) := by
  have hzx := (isClosedLoopPDSol_iff_isGlobalForwardODESol kp kd y_star).mp hx
  have hzy := (isClosedLoopPDSol_iff_isGlobalForwardODESol kp kd y_star).mp hy
  rw [h1, h2] at hzx
  have heq := ODE.eqOn_Ici_of_locallyLipschitzOn
    (contDiff_pdAugmentedField hf kp kd y_star).locallyLipschitz.locallyLipschitzOn hzx hzy
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hsub : y_star - x₁ t = y_star - y₁ t := by
      simpa [pdAugmentedTraj_def] using congr_arg fstVec2 (heq ht)
    exact sub_right_injective hsub
  · have hneg : -x₂ t = -y₂ t := by
      simpa [pdAugmentedTraj_def] using congr_arg sndVec2 (heq ht)
    exact neg_injective hneg

/-- **Global forward existence and `[0, ∞)`-uniqueness of closed-loop PD trajectories**: for
positive `(L₁, L₂, b_min)`, gains `(kp, kd) ∈ omegaPD L₁ L₂ b_min`, any dimension `n : ℕ`, any
setpoint `y_star`, any `f ∈ funcSpacePD n L₁ L₂ b_min y_star`, and any initial state `(x₁₀, x₂₀)`,
there exists a closed-loop PD solution `(x₁, x₂)` on `[0, ∞)` with `x₁ 0 = x₁₀` and `x₂ 0 = x₂₀`,
unique on `[0, ∞)`. -/
theorem existsUnique_isClosedLoopPDSol {n : ℕ} {L₁ L₂ b_min kp kd : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hb : 0 < b_min) (hp : (kp, kd) ∈ omegaPD L₁ L₂ b_min)
    {y_star : EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n)}
    (hf : f ∈ funcSpacePD n L₁ L₂ b_min y_star) (x₁₀ x₂₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n), x₁ 0 = x₁₀ ∧ x₂ 0 = x₂₀ ∧
      IsClosedLoopPDSol f kp kd y_star x₁ x₂ ∧
      ∀ y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin n), y₁ 0 = x₁₀ → y₂ 0 = x₂₀ →
        IsClosedLoopPDSol f kp kd y_star y₁ y₂ →
        Set.EqOn y₁ x₁ (Set.Ici 0) ∧ Set.EqOn y₂ x₂ (Set.Ici 0) := by
  have hC : ContDiff ℝ 1 f := (mem_funcSpacePID_iff.mp (mem_funcSpacePD_iff.mp hf).1).1
  obtain ⟨β, hβ, hdir⟩ := pd_directional_lyapunov_bound hL₁ hL₂ hb hp
  let z_init := vec2 (y_star - x₁₀) (-x₂₀)
  obtain ⟨z, hz, _⟩ := existsUnique_globalForwardODESol_of_quadLyapunov
    (contDiff_pdAugmentedField hC kp kd y_star)
    (posDef_pdLyapunovP hL₁ hL₂ hb hp n) hβ (hdir n hf) z_init
  let x₁ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ y_star - fstVec2 (z t)
  let x₂ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ -sndVec2 (z t)
  have hx₁₀ : x₁ 0 = x₁₀ := by simp [x₁, hz.apply_zero, z_init]
  have hx₂₀ : x₂ 0 = x₂₀ := by simp [x₂, hz.apply_zero, z_init]
  have htraj_eq : pdAugmentedTraj y_star x₁ x₂ = z := by ext t i; simp [pdAugmentedTraj_def, x₁, x₂]
  have hsol : IsClosedLoopPDSol f kp kd y_star x₁ x₂ := by
    rw [isClosedLoopPDSol_iff_isGlobalForwardODESol kp kd y_star, hx₁₀, hx₂₀, htraj_eq]; exact hz
  exact ⟨x₁, x₂, hx₁₀, hx₂₀, hsol, fun y₁ y₂ hy₁₀ hy₂₀ hysol ↦
    eqOn_Ici_of_isClosedLoopPDSol hC kp kd hysol hsol
      (hy₁₀.trans hx₁₀.symm) (hy₂₀.trans hx₂₀.symm)⟩

/-- **Uniform global exponential regulation under MIMO PD feedback**: for positive `(L₁, L₂, b_min)`
and gains `(kp, kd) ∈ omegaPD L₁ L₂ b_min`, there exist constants `M > 0` and `lam > 0` (depending
only on `(kp, kd, L₁, L₂, b_min)` and independent of `n`, `y_star`, `f`, and the initial state)
such that for every `n : ℕ`, every setpoint `y_star`, every `f ∈ funcSpacePD n L₁ L₂ b_min y_star`,
and every closed-loop PD trajectory `(x₁, x₂)`, the regulation error decays exponentially on
`[0, ∞)` in both the `derivWithin` formulation and the state-velocity `‖x₂(t)‖` formulation. -/
theorem pd_exponential_regulation {L₁ L₂ b_min kp kd : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hb : 0 < b_min) (hp : (kp, kd) ∈ omegaPD L₁ L₂ b_min) :
    ∃ M > 0, ∃ lam > 0, ∀ (n : ℕ) (y_star : EuclideanSpace ℝ (Fin n))
      {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n)}, f ∈ funcSpacePD n L₁ L₂ b_min y_star →
      ∀ {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)}, IsClosedLoopPDSol f kp kd y_star x₁ x₂ →
        ∀ {t : ℝ}, 0 ≤ t →
          ‖y_star - x₁ t‖ + ‖derivWithin (fun s ↦ y_star - x₁ s) (Set.Ici 0) t‖ ≤
              M * Real.exp (-lam * t) *
                (‖y_star - x₁ 0‖ + ‖derivWithin (fun s ↦ y_star - x₁ s) (Set.Ici 0) 0‖) ∧
            ‖y_star - x₁ t‖ + ‖x₂ t‖ ≤
              M * Real.exp (-lam * t) * (‖y_star - x₁ 0‖ + ‖x₂ 0‖) := by
  let hP₁ := posDef_pdLyapunovP hL₁ hL₂ hb hp 1
  let c₁ : ℝ := minEig hP₁.isHermitian; let c₂ : ℝ := maxEig hP₁.isHermitian
  have hc₁ : 0 < c₁ := minEig_pos_of_posDef hP₁; have hc₂ : 0 < c₂ := maxEig_pos_of_posDef hP₁
  obtain ⟨β, hβ, hdir⟩ := pd_directional_lyapunov_bound hL₁ hL₂ hb hp
  let M : ℝ := Real.sqrt (2 * c₂ / c₁); let lam : ℝ := β / (2 * c₂)
  refine ⟨M, Real.sqrt_pos.mpr (by positivity), lam, by positivity,
    fun n y_star {f} hf {x₁ x₂} hsol {t} ht ↦ ?_⟩
  have hvel_eq : ‖y_star - x₁ t‖ + ‖x₂ t‖ ≤
      M * Real.exp (-lam * t) * (‖y_star - x₁ 0‖ + ‖x₂ 0‖) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Subsingleton.elim (y_star - x₁ t) 0, Subsingleton.elim (x₂ t) 0,
        Subsingleton.elim (y_star - x₁ 0) 0, Subsingleton.elim (x₂ 0) 0,
        norm_zero, add_zero, mul_zero, le_rfl]
    · let _ : NeZero n := ⟨hn.ne'⟩
      have hz := (isClosedLoopPDSol_iff_isGlobalForwardODESol kp kd y_star).mp hsol
      have hzt := norm_le_of_quadLyapunov_globalForwardODESol
        (posDef_pdLyapunovP hL₁ hL₂ hb hp n) hc₁ hc₂ hβ
        (minEig_pdLyapunovP_eq_one n b_min kp kd)
        (maxEig_pdLyapunovP_eq_one n b_min kp kd) (hdir n hf) hz ht
      have herr_le : ‖y_star - x₁ t‖ + ‖x₂ t‖ ≤ Real.sqrt 2 * ‖pdAugmentedTraj y_star x₁ x₂ t‖ := by
        simpa only [pdAugmentedTraj_def, norm_neg] using
          add_norm_le_sqrt_two_mul_norm_vec2 (y_star - x₁ t) (-x₂ t)
      have hz₀_le : ‖pdAugmentedTraj y_star x₁ x₂ 0‖ ≤ ‖y_star - x₁ 0‖ + ‖x₂ 0‖ := by
        simpa only [pdAugmentedTraj_zero, norm_neg] using
          norm_vec2_le_add_norm (y_star - x₁ 0) (-x₂ 0)
      have hsqrt_mul : Real.sqrt 2 * Real.sqrt (c₂ / c₁) = M := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← mul_div_assoc]
      calc ‖y_star - x₁ t‖ + ‖x₂ t‖
          ≤ Real.sqrt 2 * (Real.sqrt (c₂ / c₁) * ‖pdAugmentedTraj y_star x₁ x₂ 0‖ *
              Real.exp (-lam * t)) :=
            herr_le.trans (mul_le_mul_of_nonneg_left
              (by simpa only [lam, neg_div] using hzt) (Real.sqrt_nonneg 2))
        _ = M * Real.exp (-lam * t) * ‖pdAugmentedTraj y_star x₁ x₂ 0‖ := by
            rw [← mul_assoc, ← mul_assoc, hsqrt_mul]; ring
        _ ≤ M * Real.exp (-lam * t) * (‖y_star - x₁ 0‖ + ‖x₂ 0‖) :=
            mul_le_mul_of_nonneg_left hz₀_le (by positivity)
  have hx₁_d := (isClosedLoopPDSol_iff.mp hsol).2.1
  have hdt : ‖derivWithin (fun s ↦ y_star - x₁ s) (Set.Ici 0) t‖ = ‖x₂ t‖ := by
    rw [derivWithin_regError ht (hx₁_d t ht), norm_neg]
  have hd0 : ‖derivWithin (fun s ↦ y_star - x₁ s) (Set.Ici 0) 0‖ = ‖x₂ 0‖ := by
    rw [derivWithin_regError (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
      (hx₁_d 0 (le_rfl : (0 : ℝ) ∈ Set.Ici 0)), norm_neg]
  rw [hdt, hd0]; exact ⟨hvel_eq, hvel_eq⟩

private lemma isBounded_pdClosedLoop_state_and_input {n : ℕ} {kp kd M lam : ℝ}
    (hkp : 0 < kp) (hkd : 0 < kd) (hM : 0 < M) (hlam : 0 < lam)
    (y_star : EuclideanSpace ℝ (Fin n)) {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hreg : ∀ {t : ℝ}, 0 ≤ t →
      ‖y_star - x₁ t‖ + ‖x₂ t‖ ≤ M * Real.exp (-lam * t) * (‖y_star - x₁ 0‖ + ‖x₂ 0‖)) :
    Bornology.IsBounded (x₁ '' Set.Ici 0) ∧ Bornology.IsBounded (x₂ '' Set.Ici 0) ∧
      Bornology.IsBounded (pdControlLaw kp kd y_star x₁ x₂ '' Set.Ici 0) := by
  let B : ℝ := M * (‖y_star - x₁ 0‖ + ‖x₂ 0‖)
  have hsum_le : ∀ t ∈ Set.Ici (0 : ℝ), ‖y_star - x₁ t‖ + ‖x₂ t‖ ≤ B := fun t ht ↦ by
    have hexp : Real.exp (-lam * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) ht)
    exact (hreg ht).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hM.le hexp) (by positivity))
  refine ⟨isBounded_iff_forall_norm_le.mpr ⟨‖y_star‖ + B, ?_⟩,
    isBounded_iff_forall_norm_le.mpr ⟨B, ?_⟩,
    isBounded_iff_forall_norm_le.mpr ⟨(kp + kd) * B, ?_⟩⟩
  · rintro _ ⟨t, ht, rfl⟩
    have hsub := norm_sub_le y_star (y_star - x₁ t)
    rw [sub_sub_cancel] at hsub
    linarith [hsum_le t ht, norm_nonneg (x₂ t)]
  · rintro _ ⟨t, ht, rfl⟩
    linarith [hsum_le t ht, norm_nonneg (y_star - x₁ t)]
  · rintro _ ⟨t, ht, rfl⟩
    rw [pdControlLaw_def]
    have h1 : ‖y_star - x₁ t‖ ≤ B := by linarith [hsum_le t ht, norm_nonneg (x₂ t)]
    have h2 : ‖x₂ t‖ ≤ B := by linarith [hsum_le t ht, norm_nonneg (y_star - x₁ t)]
    calc ‖kp • (y_star - x₁ t) + kd • (-x₂ t)‖
        ≤ ‖kp • (y_star - x₁ t)‖ + ‖kd • (-x₂ t)‖ := norm_add_le _ _
      _ = kp * ‖y_star - x₁ t‖ + kd * ‖x₂ t‖ := by
          simp [norm_smul, Real.norm_of_nonneg hkp.le, Real.norm_of_nonneg hkd.le]
      _ ≤ kp * B + kd * B := add_le_add (mul_le_mul_of_nonneg_left h1 hkp.le)
          (mul_le_mul_of_nonneg_left h2 hkd.le)
      _ = (kp + kd) * B := by ring

/-- **Complete closed-loop well-posedness, boundedness, and uniform exponential regulation for MIMO
PD control**: for positive `(L₁, L₂, b_min)` and `(kp, kd) ∈ omegaPD L₁ L₂ b_min`, there exist
uniform constants `M > 0` and `lam > 0` (depending only on `(kp, kd, L₁, L₂, b_min)`) such that for
every `n : ℕ`, every setpoint `y_star`, every `f ∈ funcSpacePD n L₁ L₂ b_min y_star`, and every
initial state `(x₁₀, x₂₀)`, there exists a `[0, ∞)`-unique closed-loop PD trajectory `(x₁, x₂)`
whose states and control input `pdControlLaw` are bounded on `[0, ∞)` and whose regulation error
satisfies the uniform exponential decay estimate. -/
theorem pd_closedLoop_existsUnique_and_exponential_regulation {L₁ L₂ b_min kp kd : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hb : 0 < b_min) (hp : (kp, kd) ∈ omegaPD L₁ L₂ b_min) :
    ∃ M > 0, ∃ lam > 0, ∀ (n : ℕ) (y_star : EuclideanSpace ℝ (Fin n))
      {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n)}, f ∈ funcSpacePD n L₁ L₂ b_min y_star →
      ∀ (x₁₀ x₂₀ : EuclideanSpace ℝ (Fin n)),
        ∃ x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n), x₁ 0 = x₁₀ ∧ x₂ 0 = x₂₀ ∧
          IsClosedLoopPDSol f kp kd y_star x₁ x₂ ∧
          (∀ y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin n), y₁ 0 = x₁₀ → y₂ 0 = x₂₀ →
            IsClosedLoopPDSol f kp kd y_star y₁ y₂ →
            Set.EqOn y₁ x₁ (Set.Ici 0) ∧ Set.EqOn y₂ x₂ (Set.Ici 0)) ∧
          Bornology.IsBounded (x₁ '' Set.Ici 0) ∧ Bornology.IsBounded (x₂ '' Set.Ici 0) ∧
          Bornology.IsBounded (pdControlLaw kp kd y_star x₁ x₂ '' Set.Ici 0) ∧
          ∀ {t : ℝ}, 0 ≤ t →
            ‖y_star - x₁ t‖ + ‖derivWithin (fun s ↦ y_star - x₁ s) (Set.Ici 0) t‖ ≤
                M * Real.exp (-lam * t) *
                  (‖y_star - x₁ 0‖ + ‖derivWithin (fun s ↦ y_star - x₁ s) (Set.Ici 0) 0‖) ∧
              ‖y_star - x₁ t‖ + ‖x₂ t‖ ≤
                M * Real.exp (-lam * t) * (‖y_star - x₁ 0‖ + ‖x₂ 0‖) := by
  rcases mem_omegaPD_iff.mp hp with ⟨hkp, hkd, _, _⟩
  obtain ⟨M, hM, lam, hlam, hreg⟩ := pd_exponential_regulation hL₁ hL₂ hb hp
  refine ⟨M, hM, lam, hlam, fun n y_star {f} hf x₁₀ x₂₀ ↦ ?_⟩
  obtain ⟨x₁, x₂, hx₁₀, hx₂₀, hsol, huniq⟩ :=
    existsUnique_isClosedLoopPDSol hL₁ hL₂ hb hp hf x₁₀ x₂₀
  obtain ⟨hb₁, hb₂, hbu⟩ := isBounded_pdClosedLoop_state_and_input hkp hkd hM hlam y_star
    (fun {t} ht ↦ (hreg n y_star hf hsol ht).2)
  exact ⟨x₁, x₂, hx₁₀, hx₂₀, hsol, huniq, hb₁, hb₂, hbu, fun {t} ht ↦ hreg n y_star hf hsol ht⟩

end PDRegulation

/-! ### 5. Concrete Non-Degenerate 2D MIMO Intended-Domain Verifications -/

section ConcreteVerifications

/-- **Concrete two-dimensional coupled non-affine MIMO PID regulation witness**: for
`coupledNonlinearPlant2D` (which belongs to `funcSpacePID 2 1 1 1`, has nonzero drift at the origin,
and has a nonsymmetric input Jacobian `∂f/∂u`), the explicit PID gains `(7, 1, 7)` belong to
`omegaPID 1 1 1` and globally exponentially regulate every setpoint `y_star ∈ ℝ²` from every initial
state `(x₁₀, x₂₀) ∈ ℝ² × ℝ²`. -/
theorem coupledNonlinearPlant2D_pid_global_regulation :
    coupledNonlinearPlant2D ∈ funcSpacePID 2 1 1 1 ∧
      ¬ (partialJacU coupledNonlinearPlant2D 0 0 0).IsHermitian ∧
      coupledNonlinearPlant2D (0, 0, 0) ≠ 0 ∧
      ((7 : ℝ), (1 : ℝ), (7 : ℝ)) ∈ omegaPID 1 1 1 ∧
      ∃ M > 0, ∃ lam > 0, ∀ (y_star : EuclideanSpace ℝ (Fin 2)),
        (∃! u_star : EuclideanSpace ℝ (Fin 2), coupledNonlinearPlant2D (y_star, 0, u_star) = 0) ∧
        ∀ (x₁₀ x₂₀ : EuclideanSpace ℝ (Fin 2)),
          ∃ x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin 2), x₁ 0 = x₁₀ ∧ x₂ 0 = x₂₀ ∧
            IsClosedLoopPIDSol coupledNonlinearPlant2D 7 1 7 y_star x₁ x₂ ∧
            (∀ y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin 2), y₁ 0 = x₁₀ → y₂ 0 = x₂₀ →
              IsClosedLoopPIDSol coupledNonlinearPlant2D 7 1 7 y_star y₁ y₂ →
              Set.EqOn y₁ x₁ (Set.Ici 0) ∧ Set.EqOn y₂ x₂ (Set.Ici 0)) ∧
            Bornology.IsBounded (x₁ '' Set.Ici 0) ∧ Bornology.IsBounded (x₂ '' Set.Ici 0) ∧
            Bornology.IsBounded (pidControlLaw 7 1 7 y_star x₁ x₂ '' Set.Ici 0) ∧
            ∀ {u_star : EuclideanSpace ℝ (Fin 2)},
              coupledNonlinearPlant2D (y_star, 0, u_star) = 0 → ∀ {t : ℝ}, 0 ≤ t →
                ‖y_star - x₁ t‖ + ‖derivWithin (fun s ↦ y_star - x₁ s) (Set.Ici 0) t‖ ≤
                    M * Real.exp (-lam * t) *
                      (‖y_star - x₁ 0‖ +
                        ‖derivWithin (fun s ↦ y_star - x₁ s) (Set.Ici 0) 0‖ + ‖u_star‖) ∧
                  ‖y_star - x₁ t‖ + ‖x₂ t‖ ≤
                    M * Real.exp (-lam * t) * (‖y_star - x₁ 0‖ + ‖x₂ 0‖ + ‖u_star‖) := by
  have hp : ((7 : ℝ), (1 : ℝ), (7 : ℝ)) ∈ omegaPID 1 1 1 :=
    mem_omegaPID_of_diag_ge one_pos one_pos one_pos one_pos (by norm_num)
  obtain ⟨M, hM, lam, hlam, hall⟩ :=
    pid_closedLoop_existsUnique_and_exponential_regulation one_pos one_pos one_pos hp
  exact ⟨coupledNonlinearPlant2D_mem_funcSpacePID,
    not_isHermitian_partialJacU_coupledNonlinearPlant2D,
    coupledNonlinearPlant2D_zero_ne_zero, hp, M, hM, lam, hlam,
    fun y_star ↦ hall 2 coupledNonlinearPlant2D_mem_funcSpacePID y_star⟩

/-- **Concrete two-dimensional coupled non-affine MIMO PD regulation witness**: for
`coupledPDPlant2D` (which belongs to `funcSpacePD 2 1 1 1 0` and has a nonsymmetric input Jacobian
`∂f/∂u`), the explicit PD gains `(6, 6)` belong to `omegaPD 1 1 1` and globally exponentially
stabilize the origin from every initial state `(x₁₀, x₂₀) ∈ ℝ² × ℝ²`. -/
theorem coupledPDPlant2D_pd_global_regulation :
    coupledPDPlant2D ∈ funcSpacePD 2 1 1 1 0 ∧
      ¬ (partialJacU coupledPDPlant2D 0 0 0).IsHermitian ∧
      ((6 : ℝ), (6 : ℝ)) ∈ omegaPD 1 1 1 ∧
      ∃ M > 0, ∃ lam > 0, ∀ (x₁₀ x₂₀ : EuclideanSpace ℝ (Fin 2)),
        ∃ x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin 2), x₁ 0 = x₁₀ ∧ x₂ 0 = x₂₀ ∧
          IsClosedLoopPDSol coupledPDPlant2D 6 6 0 x₁ x₂ ∧
          (∀ y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin 2), y₁ 0 = x₁₀ → y₂ 0 = x₂₀ →
            IsClosedLoopPDSol coupledPDPlant2D 6 6 0 y₁ y₂ →
            Set.EqOn y₁ x₁ (Set.Ici 0) ∧ Set.EqOn y₂ x₂ (Set.Ici 0)) ∧
          Bornology.IsBounded (x₁ '' Set.Ici 0) ∧ Bornology.IsBounded (x₂ '' Set.Ici 0) ∧
          Bornology.IsBounded (pdControlLaw 6 6 0 x₁ x₂ '' Set.Ici 0) ∧
          ∀ {t : ℝ}, 0 ≤ t →
            ‖(0 : EuclideanSpace ℝ (Fin 2)) - x₁ t‖ +
                ‖derivWithin (fun s ↦ (0 : EuclideanSpace ℝ (Fin 2)) - x₁ s) (Set.Ici 0) t‖ ≤
                M * Real.exp (-lam * t) *
                  (‖(0 : EuclideanSpace ℝ (Fin 2)) - x₁ 0‖ +
                    ‖derivWithin (fun s ↦ (0 : EuclideanSpace ℝ (Fin 2)) - x₁ s)
                      (Set.Ici 0) 0‖) ∧
              ‖(0 : EuclideanSpace ℝ (Fin 2)) - x₁ t‖ + ‖x₂ t‖ ≤
                M * Real.exp (-lam * t) *
                  (‖(0 : EuclideanSpace ℝ (Fin 2)) - x₁ 0‖ + ‖x₂ 0‖) := by
  have hp : ((6 : ℝ), (6 : ℝ)) ∈ omegaPD 1 1 1 :=
    mem_omegaPD_of_diag_gt one_pos one_pos one_pos (by norm_num)
  obtain ⟨M, hM, lam, hlam, hall⟩ :=
    pd_closedLoop_existsUnique_and_exponential_regulation one_pos one_pos one_pos hp
  exact ⟨coupledPDPlant2D_mem_funcSpacePD,
    not_isHermitian_partialJacU_coupledPDPlant2D, hp, M, hM, lam, hlam,
    fun x₁₀ x₂₀ ↦ hall 2 0 coupledPDPlant2D_mem_funcSpacePD x₁₀ x₂₀⟩

end ConcreteVerifications

end Papers.arxiv_2010_06864

end

end
