module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Kolar, Markus Schöberl, "Linearized
   Controllability Analysis of Semilinear Partial Differential Equations", arXiv:2005.12625
   (v1), https://arxiv.org/abs/2005.12625, DOI: https://doi.org/10.1016/j.ifacol.2021.06.093.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2005_12625.Defs
public import TauCeti.Analysis.Semigroups.Identity

import PaperLib.Probability.SPDE.StochasticWave.Gronwall
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.MetricSpace.Contracting
import Papers.arxiv_2005_12625.ExactControllability
import Papers.arxiv_2005_12625.FrechetControllability

/-!
# Concrete Non-Degenerate Semilinear Controllability Instantiations

Concrete finite-dimensional (`ℝ`) and infinite-dimensional Hilbert-space (`ℓ²(ℕ; ℝ)`) witness
systems verifying that all standing hypotheses of Theorem 10 in
`Papers.arxiv_2005_12625.FrechetControllability` hold jointly on genuine semilinear evolution
systems.

## Main declarations

* `Papers.arxiv_2005_12625.exists_locallyExactlyControllableOn_semilinear_real`: joint witness
  for `X = U = ℝ`, `τ = 1`, `S = StronglyContinuousSemigroup.id ℝ`,
  `B = ContinuousLinearMap.id ℝ ℝ`, and `f x = Real.sin x - x`.
* `Papers.arxiv_2005_12625.exists_locallyExactlyControllableOn_semilinear_lp`: joint witness
  for `X = U = lp (fun _ : ℕ ↦ ℝ) 2`, `τ = 1`, `S = StronglyContinuousSemigroup.id X`,
  `B = ContinuousLinearMap.id ℝ X`, and
  `f x = Real.sin (⟪x, e₀⟫_ℝ) • e₀ - ⟪x, e₀⟫_ℝ • e₀`.
* `Papers.arxiv_2005_12625.exists_not_global_lipschitz_controllabilityMap`: formal
  counterexample to the literal global Lipschitz inequality of Lemma 7 on an arbitrary open
  neighborhood `U_set` (with `X = U = ℝ`, `τ = 1`, `S = id`, `B = id`, `f x = x ^ 2`).

## Source correspondence

* `MTNS2020_sub.tex` (`arXiv:2005.12625v1`; compiled under `ifacconf.cls` shared `thm` counter):
  - Section 4 Lemma 7 (`lem:SolutionMapContinuous`, `MTNS2020_sub.tex:668-760`) —
    `exists_not_global_lipschitz_controllabilityMap`.
  - Section 4 Theorem 10 (`MTNS2020_sub.tex:1149-1160`) — joint hypothesis realization on
    finite- and infinite-dimensional Hilbert state spaces.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti.Semigroups
open PaperLib
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2005_12625

section Instantiations

private lemma integrableOn_Ioc_of_cont {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {τ : ℝ} (hg : ContinuousOn g (Icc 0 τ)) : IntegrableOn g (Ioc 0 τ) volume :=
  hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self

private lemma gronwall_bound_at_tau {φ : ℝ → ℝ} {τ C K : ℝ}
    (hφ : ContinuousOn φ (Icc 0 τ)) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hgron : ∀ r ∈ Icc 0 τ, φ r ≤ C + K * ∫ s in (0 : ℝ)..r, φ s)
    {t : ℝ} (ht : t ∈ Icc 0 τ) : φ t ≤ C * Real.exp (K * τ) :=
  (ProbabilityTheory.le_mul_exp_of_continuousOn_integral_gronwall hφ hK hgron t ht).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK)) hC)

private noncomputable def scalarSinSub (t : ℝ) : ℝ := Real.sin t - t

private lemma hasDerivAt_scalarSinSub (t : ℝ) : HasDerivAt scalarSinSub (Real.cos t - 1) t :=
  (Real.hasDerivAt_sin t).sub (hasDerivAt_id t)

private lemma lipschitzWith_scalarSinSub : LipschitzWith 2 scalarSinSub :=
  LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    refine convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun s _ ↦ (hasDerivAt_scalarSinSub s).differentiableAt) (fun s _ ↦ ?_)
      (trivial : t₂ ∈ univ) (trivial : t₁ ∈ univ)
    rw [(hasDerivAt_scalarSinSub s).deriv]
    have hcos : ‖Real.cos s‖ ≤ 1 := by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one s
    have h1 : ‖Real.cos s - 1‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by simp only [norm_one]; linarith)
    simpa using h1

private lemma remainder_scalarSinSub (t₁ t₂ : ℝ) :
    ‖scalarSinSub t₁ - scalarSinSub t₂ - (Real.cos t₂ - 1) * (t₁ - t₂)‖ ≤
      1 * ‖t₁ - t₂‖ ^ (1 + 1 : ℝ) := by
  let ψ : ℝ → ℝ := fun t ↦ scalarSinSub t - (Real.cos t₂ - 1) * (t - t₂)
  have hψ_deriv : ∀ t, HasDerivAt ψ ((Real.cos t - 1) - (Real.cos t₂ - 1)) t := fun t ↦
    (hasDerivAt_scalarSinSub t).sub
      (by simpa using ((hasDerivAt_id t).sub_const t₂).const_mul (Real.cos t₂ - 1))
  have hbound : ∀ t ∈ uIcc t₂ t₁, ‖deriv ψ t‖ ≤ ‖t₁ - t₂‖ := by
    intro t ht
    rw [(hψ_deriv t).deriv, show (Real.cos t - 1) - (Real.cos t₂ - 1) =
      Real.cos t - Real.cos t₂ by ring]
    have hcos_lip : ‖Real.cos t - Real.cos t₂‖ ≤ ‖t - t₂‖ := by
      simpa [dist_eq_norm] using Real.lipschitzWith_cos.norm_sub_le t t₂
    have ht_le : ‖t - t₂‖ ≤ ‖t₁ - t₂‖ := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      rcases le_total t₂ t₁ with h12 | h21
      · rw [uIcc_of_le h12] at ht
        rw [abs_of_nonneg (sub_nonneg.mpr ht.1), abs_of_nonneg (sub_nonneg.mpr h12)]
        linarith [ht.2]
      · rw [uIcc_of_ge h21] at ht
        rw [abs_of_nonpos (sub_nonpos.mpr ht.2), abs_of_nonpos (sub_nonpos.mpr h21)]
        linarith [ht.1]
    exact hcos_lip.trans ht_le
  have hmv := (convex_uIcc t₂ t₁).norm_image_sub_le_of_norm_deriv_le
    (fun s _ ↦ (hψ_deriv s).differentiableAt) hbound left_mem_uIcc right_mem_uIcc
  rw [sub_right_comm] at hmv
  simp only [ψ, sub_self, mul_zero, sub_zero] at hmv
  exact hmv.trans_eq (by rw [one_mul, Real.rpow_add_one' (norm_nonneg _) (by norm_num),
    Real.rpow_one])

private lemma idSemigroup_realOperator_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (r : ℝ) (y : X) : (StronglyContinuousSemigroup.id X).realOperator r y = y := by
  simp [StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.id_apply]

private def clampUnit (s : ℝ) : Icc (0 : ℝ) 1 :=
  ⟨max 0 (min s 1), le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

private lemma continuous_clampUnit : Continuous clampUnit :=
  Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _

private lemma clampUnit_of_mem {s : ℝ} (hs : s ∈ Icc 0 1) : clampUnit s = ⟨s, hs⟩ := by
  ext; simp [clampUnit, min_eq_left hs.2, max_eq_right hs.1]

private noncomputable def bieleckiOpUnit {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {f : X → X} (hf_lip : LipschitzWith 2 f)
    (u : Lp X 2 (volume.restrict (Ioc (0 : ℝ) 1))) (y : C(Icc (0 : ℝ) 1, X)) :
    C(Icc (0 : ℝ) 1, X) :=
  ⟨fun t ↦ Real.exp (-5 * t.1) • ∫ s in (0 : ℝ)..t.1,
      (f (Real.exp (5 * s) • y (clampUnit s)) + u s),
    by
      have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
      have hforcing : IntegrableOn
          (fun s ↦ f (Real.exp (5 * s) • y (clampUnit s)) + u s) (Ioc (0 : ℝ) 1) volume :=
        (integrableOn_Ioc_of_cont (hf_lip.continuous.comp
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
            (y.continuous.comp continuous_clampUnit))).continuousOn).add
          ((Lp.memLp u).integrable one_le_two)
      have hduhamel : ContinuousOn
          (fun t ↦ ∫ s in (0 : ℝ)..t, (f (Real.exp (5 * s) • y (clampUnit s)) + u s))
          (Icc (0 : ℝ) 1) :=
        (SemilinearControl.continuousOn_duhamelIntegral
          (StronglyContinuousSemigroup.id X) hforcing).congr fun t _ ↦ by
          simp [idSemigroup_realOperator_apply]
      exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
        hduhamel).comp_continuous continuous_subtype_val fun t ↦ t.2⟩

private lemma exists_unique_ctrl_unit_of_lipschitz {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {f : X → X} (hf_lip : LipschitzWith 2 f) :
    HasUniqueCtrlMildSolutionsOn
      (StronglyContinuousSemigroup.id X) (ContinuousLinearMap.id ℝ X) f 1 univ := by
  refine ⟨isOpen_univ, trivial, fun u _ ↦ ?_⟩
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  have hcontr : ContractingWith (2 / 5 : ℝ≥0) (bieleckiOpUnit hf_lip u) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun ⟨t, ht⟩ ↦ ?_
    have hf_int : ∀ y : C(Icc (0 : ℝ) 1, X), IntegrableOn
        (fun s ↦ f (Real.exp (5 * s) • y (clampUnit s)) + u s) (Ioc (0 : ℝ) t) volume :=
      fun y ↦ ((integrableOn_Ioc_of_cont (hf_lip.continuous.comp
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
          (y.continuous.comp continuous_clampUnit))).continuousOn).add
        ((Lp.memLp u).integrable one_le_two)).mono_set (Ioc_subset_Ioc_right ht.2)
    have hsub : bieleckiOpUnit hf_lip u y₁ ⟨t, ht⟩ - bieleckiOpUnit hf_lip u y₂ ⟨t, ht⟩ =
        Real.exp (-5 * t) • ∫ s in Ioc (0 : ℝ) t,
          (f (Real.exp (5 * s) • y₁ (clampUnit s)) -
            f (Real.exp (5 * s) • y₂ (clampUnit s))) := by
      dsimp only [bieleckiOpUnit, ContinuousMap.coe_mk]
      rw [← smul_sub, intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
        ← integral_sub (hf_int y₁) (hf_int y₂)]
      congr 1; exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by abel
    rw [ContinuousMap.sub_apply, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hexp_int : IntegrableOn (fun s ↦ Real.exp (5 * s)) (Ioc (0 : ℝ) t) volume :=
      (integrableOn_Ioc_of_cont
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mono_set
        (Ioc_subset_Ioc_right ht.2)
    have hnorm_int : ‖∫ s in Ioc (0 : ℝ) t, (f (Real.exp (5 * s) • y₁ (clampUnit s)) -
        f (Real.exp (5 * s) • y₂ (clampUnit s)))‖ ≤
        2 * ‖y₁ - y₂‖ * ∫ s in Ioc (0 : ℝ) t, Real.exp (5 * s) :=
      (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
        (((hf_int y₁).sub (hf_int y₂) |>.congr_fun
          (fun s _ ↦ add_sub_add_right_eq_sub _ _ _) measurableSet_Ioc).norm)
        (hexp_int.const_mul (2 * ‖y₁ - y₂‖)) measurableSet_Ioc
        fun s _ ↦ by
          have hlip' := hf_lip.norm_sub_le
            (Real.exp (5 * s) • y₁ (clampUnit s)) (Real.exp (5 * s) • y₂ (clampUnit s))
          rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hlip'
          push_cast at hlip'
          have hy_le : ‖y₁ (clampUnit s) - y₂ (clampUnit s)‖ ≤ ‖y₁ - y₂‖ :=
            ContinuousMap.norm_coe_le_norm (y₁ - y₂) (clampUnit s)
          nlinarith [Real.exp_nonneg (5 * s)]).trans_eq (integral_const_mul _ _))
    have hint_exp : ∫ s in Ioc (0 : ℝ) t, Real.exp (5 * s) ≤ Real.exp (5 * t) / 5 := by
      rw [← intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ by
          convert ((hasDerivAt_id s).const_mul 5).exp.div_const 5 using 1
          dsimp only [id_eq]; field_simp)
        ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (5 * s)).intervalIntegrable 0 t)]
      dsimp only [id_eq]
      have h0 : 0 ≤ Real.exp (5 * 0) / 5 := by positivity
      linarith
    have hexp1 : Real.exp (-(5 * t)) * Real.exp (5 * t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc Real.exp (-5 * t) * ‖∫ s in Ioc (0 : ℝ) t, _‖
        ≤ Real.exp (-5 * t) * (2 * ‖y₁ - y₂‖ * (Real.exp (5 * t) / 5)) :=
          mul_le_mul_of_nonneg_left
            (hnorm_int.trans (mul_le_mul_of_nonneg_left hint_exp (by positivity)))
            (Real.exp_nonneg _)
      _ = ((2 / 5 : ℝ≥0) : ℝ) * ‖y₁ - y₂‖ := by
          norm_num; linear_combination (2 / 5 : ℝ) * ‖y₁ - y₂‖ * hexp1
  obtain ⟨yStar, hyStar_fp, _, _⟩ := hcontr.exists_fixedPoint 0 (edist_ne_top 0 _)
  let xStar : ℝ → X := fun s ↦ Real.exp (5 * s) • yStar (clampUnit s)
  have hxStar : IsSemilinearCtrlMildSolution
      (StronglyContinuousSemigroup.id X) (ContinuousLinearMap.id ℝ X) f 1 u xStar :=
    isSemilinearCtrlMildSolution_iff.mpr
      ⟨((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
        (yStar.continuous.comp continuous_clampUnit)).continuousOn, fun t ht ↦ by
        have hfp_t := congrArg (fun z : C(Icc (0 : ℝ) 1, X) ↦ z ⟨t, ht⟩) hyStar_fp.symm
        dsimp only [xStar]; rw [clampUnit_of_mem ht, hfp_t]
        dsimp only [bieleckiOpUnit, ContinuousMap.coe_mk]
        rw [smul_smul, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_smul]
        exact intervalIntegral.integral_congr fun s _ ↦
          by simp [idSemigroup_realOperator_apply]⟩
  refine ⟨xStar, hxStar, fun w hw t ht ↦ ?_⟩
  have hdiff : ∀ q ∈ Icc (0 : ℝ) 1,
      ‖w q - xStar q‖ ≤ 0 + 2 * ∫ s in (0 : ℝ)..q, ‖w s - xStar s‖ := by
    intro q hq
    have hw_int : IntegrableOn
        (fun s ↦ (StronglyContinuousSemigroup.id X).realOperator (q - s)
          (f (w s) + (ContinuousLinearMap.id ℝ X) (u s))) (Ioc (0 : ℝ) q) volume :=
      SemilinearControl.integrableOn_semigroup_apply (StronglyContinuousSemigroup.id X)
        ((integrableOn_Ioc_of_cont (hf_lip.continuous.comp_continuousOn hw.continuousOn)).add
          ((Lp.memLp u).integrable one_le_two)) hq
    have hx_int : IntegrableOn
        (fun s ↦ (StronglyContinuousSemigroup.id X).realOperator (q - s)
          (f (xStar s) + (ContinuousLinearMap.id ℝ X) (u s))) (Ioc (0 : ℝ) q) volume :=
      SemilinearControl.integrableOn_semigroup_apply (StronglyContinuousSemigroup.id X)
        ((integrableOn_Ioc_of_cont (hf_lip.continuous.comp_continuousOn hxStar.continuousOn)).add
          ((Lp.memLp u).integrable one_le_two)) hq
    rw [zero_add, hw.eq_integral hq, hxStar.eq_integral hq,
      intervalIntegral.integral_of_le hq.1, intervalIntegral.integral_of_le hq.1,
      intervalIntegral.integral_of_le hq.1, ← integral_sub hw_int hx_int]
    refine ((norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
      (hw_int.sub hx_int).norm
      (((integrableOn_Ioc_of_cont (hw.continuousOn.sub hxStar.continuousOn).norm).mono_set
        (Ioc_subset_Ioc_right hq.2)).const_mul 2) measurableSet_Ioc fun s _ ↦ by
        simp only [idSemigroup_realOperator_apply, ContinuousLinearMap.id_apply,
          add_sub_add_right_eq_sub, Pi.sub_apply]
        exact (hf_lip.norm_sub_le _ _).trans_eq (by norm_num)).trans_eq
      (integral_const_mul _ _))).trans_eq (by simp only [Pi.sub_apply])
  have h0 := gronwall_bound_at_tau (hw.continuousOn.sub hxStar.continuousOn).norm
    le_rfl zero_le_two hdiff ht
  rw [zero_mul] at h0
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

private lemma isLinearlyExactlyControllableOn_id_unit {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] :
    IsLinearlyExactlyControllableOn
      (StronglyContinuousSemigroup.id X) (ContinuousLinearMap.id ℝ X) 1 := by
  intro x₁
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  have hu : MemLp (fun _ : ℝ ↦ x₁) 2 (volume.restrict (Ioc (0 : ℝ) 1)) := memLp_const x₁
  refine ⟨hu.toLp (fun _ ↦ x₁), ?_⟩
  rw [SemilinearControl.linearReachMap_toLp _ _ _ zero_le_one hu]
  simp [idSemigroup_realOperator_apply]

private lemma rankOne_sinSub_hypotheses {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ℓ : X →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1) (e₀ : X) (he₀ : ‖e₀‖ ≤ 1) :
    let f : X → X := fun x ↦ scalarSinSub (ℓ x) • e₀
    IsContFrechetDifferentiable f ∧ f 0 = 0 ∧ fderiv ℝ f 0 = 0 ∧
      HasPowerRemainderBound f ∧ HasLocallyLipschitzFDeriv f ∧ LipschitzWith 2 f := by
  intro f
  let g : ℝ →L[ℝ] X := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e₀
  have hg_norm : ‖g‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ by
    change ‖t • e₀‖ ≤ 1 * ‖t‖; rw [norm_smul, one_mul]
    exact mul_le_of_le_one_right (norm_nonneg t) he₀
  have hf_cd : ContDiff ℝ ⊤ f := by
    have : f = g ∘ scalarSinSub ∘ ℓ := by ext x; simp [f, g]
    rw [this]; exact g.contDiff.comp ((Real.contDiff_sin.sub contDiff_id).comp ℓ.contDiff)
  have hfderiv : ∀ x : X,
      HasFDerivAt f (g.comp (((Real.cos (ℓ x) - 1) • ContinuousLinearMap.id ℝ ℝ).comp ℓ)) x := by
    intro x
    have h1 : HasFDerivAt scalarSinSub
        ((Real.cos (ℓ x) - 1) • ContinuousLinearMap.id ℝ ℝ) (ℓ x) := by
      convert (hasDerivAt_scalarSinSub (ℓ x)).hasFDerivAt using 1
      exact ContinuousLinearMap.ext fun y ↦ by simp [mul_comm]
    exact g.hasFDerivAt.comp x (h1.comp x ℓ.hasFDerivAt)
  have hℓ_lip : ∀ x₁ x₂ : X, ‖ℓ x₁ - ℓ x₂‖ ≤ ‖x₁ - x₂‖ := fun x₁ x₂ ↦ by
    rw [← map_sub]
    exact (ℓ.le_opNorm (x₁ - x₂)).trans (mul_le_of_le_one_left (norm_nonneg (x₁ - x₂)) hℓ)
  refine ⟨isContFrechetDifferentiable_iff_contDiff.mpr (hf_cd.of_le le_top),
    by simp [f, scalarSinSub], by rw [(hfderiv 0).fderiv]; simp, ?_, ?_, ?_⟩
  · refine fun _ _ ↦ ⟨1, 1, zero_lt_one, zero_lt_one, fun x₁ _ x₂ _ ↦ ?_⟩
    rw [(hfderiv x₂).fderiv]
    have hvec : f x₁ - f x₂ -
        g.comp (((Real.cos (ℓ x₂) - 1) • ContinuousLinearMap.id ℝ ℝ).comp ℓ) (x₁ - x₂) =
        (scalarSinSub (ℓ x₁) - scalarSinSub (ℓ x₂) - (Real.cos (ℓ x₂) - 1) * (ℓ x₁ - ℓ x₂)) •
          e₀ := by
      simp only [f, g, ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
        map_sub, smul_eq_mul]
      module
    rw [hvec, norm_smul]
    exact (mul_le_mul (remainder_scalarSinSub (ℓ x₁) (ℓ x₂)) he₀ (norm_nonneg _)
      (by positivity)).trans ((mul_one _).trans_le (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) (hℓ_lip x₁ x₂) (by norm_num)) zero_le_one))
  · refine LipschitzWith.locallyLipschitz (K := 1) (LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_)
    rw [dist_eq_norm, dist_eq_norm, (hfderiv x₁).fderiv, (hfderiv x₂).fderiv,
      show g.comp (((Real.cos (ℓ x₁) - 1) • ContinuousLinearMap.id ℝ ℝ).comp ℓ) -
        g.comp (((Real.cos (ℓ x₂) - 1) • ContinuousLinearMap.id ℝ ℝ).comp ℓ) =
        g.comp (((Real.cos (ℓ x₁) - Real.cos (ℓ x₂)) • ContinuousLinearMap.id ℝ ℝ).comp ℓ) by
        ext; simp [g, sub_smul]]
    have hcos_lip : ‖Real.cos (ℓ x₁) - Real.cos (ℓ x₂)‖ ≤ ‖ℓ x₁ - ℓ x₂‖ := by
      simpa [dist_eq_norm] using Real.lipschitzWith_cos.norm_sub_le (ℓ x₁) (ℓ x₂)
    have hcos : ‖Real.cos (ℓ x₁) - Real.cos (ℓ x₂)‖ ≤ ‖x₁ - x₂‖ := hcos_lip.trans (hℓ_lip x₁ x₂)
    calc ‖g.comp (((Real.cos (ℓ x₁) - Real.cos (ℓ x₂)) • ContinuousLinearMap.id ℝ ℝ).comp ℓ)‖
        ≤ ‖g‖ * (‖(Real.cos (ℓ x₁) - Real.cos (ℓ x₂)) • ContinuousLinearMap.id ℝ ℝ‖ * ‖ℓ‖) :=
          (g.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
            (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 1 * ((‖Real.cos (ℓ x₁) - Real.cos (ℓ x₂)‖ * 1) * 1) := by
          gcongr
          exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left
            ContinuousLinearMap.norm_id_le (norm_nonneg _))
      _ ≤ (1 : ℝ≥0) * ‖x₁ - x₂‖ := by simp only [Real.norm_eq_abs] at hcos; norm_num; linarith
  · refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, show f x₁ - f x₂ =
      (scalarSinSub (ℓ x₁) - scalarSinSub (ℓ x₂)) • e₀ by simp [f, sub_smul], norm_smul]
    have h1 : ‖scalarSinSub (ℓ x₁) - scalarSinSub (ℓ x₂)‖ ≤ 2 * ‖ℓ x₁ - ℓ x₂‖ := by
      simpa [dist_eq_norm] using lipschitzWith_scalarSinSub.norm_sub_le (ℓ x₁) (ℓ x₂)
    exact (mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left (hℓ_lip x₁ x₂) zero_le_two))
      he₀ (norm_nonneg _) (by positivity)).trans_eq (by norm_num)

/-- **Concrete finite-dimensional instantiation (anti-vacuity witness)**: on `X = U = ℝ`, `τ = 1`,
`S = StronglyContinuousSemigroup.id ℝ`, `B = ContinuousLinearMap.id ℝ ℝ`, and
`f x = Real.sin x - x`, all hypotheses of Theorem 10 hold jointly and yield local exact
controllability on `[0, 1]`. -/
theorem exists_locallyExactlyControllableOn_semilinear_real :
    (let f : ℝ → ℝ := fun x ↦ Real.sin x - x
     IsContFrechetDifferentiable f ∧ f 0 = 0 ∧ fderiv ℝ f 0 = 0 ∧
       HasPowerRemainderBound f ∧ HasLocallyLipschitzFDeriv f ∧
       HasUniqueCtrlMildSolutionsOn
         (StronglyContinuousSemigroup.id ℝ) (ContinuousLinearMap.id ℝ ℝ) f 1 univ ∧
       IsLinearlyExactlyControllableOn
         (StronglyContinuousSemigroup.id ℝ) (ContinuousLinearMap.id ℝ ℝ) 1 ∧
       IsLocallyExactlyControllableOn
         (StronglyContinuousSemigroup.id ℝ) (ContinuousLinearMap.id ℝ ℝ) f 1 univ) := by
  rw [show (fun x : ℝ ↦ Real.sin x - x) = (fun x : ℝ ↦ scalarSinSub x • (1 : ℝ)) by
    ext x; simp [scalarSinSub]]
  obtain ⟨hf_diff, hf0, hdf0, hB1, hB2, hf_lip⟩ := rankOne_sinSub_hypotheses
    (ContinuousLinearMap.id ℝ ℝ) ContinuousLinearMap.norm_id_le (1 : ℝ) (by simp)
  have hU := exists_unique_ctrl_unit_of_lipschitz hf_lip
  have hlin := isLinearlyExactlyControllableOn_id_unit (X := ℝ)
  exact ⟨hf_diff, hf0, hdf0, hB1, hB2, hU, hlin,
    locallyExactlyControllableOn_of_linearlyExactlyControllableOn
      zero_le_one hU hf_diff hf0 hdf0 hB1 hB2 hlin⟩

/-- **Concrete infinite-dimensional Hilbert-space instantiation (anti-vacuity witness)**: on
`X = U = lp (fun _ : ℕ ↦ ℝ) 2`, `τ = 1`, `S = StronglyContinuousSemigroup.id X`,
`B = ContinuousLinearMap.id ℝ X`, and `f x = Real.sin (⟪x, e₀⟫_ℝ) • e₀ - ⟪x, e₀⟫_ℝ • e₀` with
`e₀ = lp.single 2 0 (1 : ℝ)`, all hypotheses of Theorem 10 hold jointly on a genuine
infinite-dimensional Hilbert space and yield local exact controllability on `[0, 1]`. -/
theorem exists_locallyExactlyControllableOn_semilinear_lp :
    (let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
     let f : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2 :=
       fun x ↦ Real.sin (⟪x, e₀⟫_ℝ) • e₀ - ⟪x, e₀⟫_ℝ • e₀
     IsContFrechetDifferentiable f ∧ f 0 = 0 ∧ fderiv ℝ f 0 = 0 ∧
       HasPowerRemainderBound f ∧ HasLocallyLipschitzFDeriv f ∧
       HasUniqueCtrlMildSolutionsOn
         (StronglyContinuousSemigroup.id (lp (fun _ : ℕ ↦ ℝ) 2))
         (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) f 1 univ ∧
       IsLinearlyExactlyControllableOn
         (StronglyContinuousSemigroup.id (lp (fun _ : ℕ ↦ ℝ) 2))
         (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) 1 ∧
       IsLocallyExactlyControllableOn
         (StronglyContinuousSemigroup.id (lp (fun _ : ℕ ↦ ℝ) 2))
         (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) f 1 univ) := by
  intro e₀ f
  have he₀ : ‖e₀‖ ≤ 1 := by dsimp [e₀]; rw [lp.norm_single (by norm_num)]; simp
  have hℓ : ‖(innerSL ℝ e₀ : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [innerSL_apply_apply, one_mul, real_inner_comm, Real.norm_eq_abs]
      exact (abs_real_inner_le_norm x _).trans (mul_le_of_le_one_right (norm_nonneg x) he₀)
  have hf_eq : f = (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ scalarSinSub ((innerSL ℝ e₀) x) • e₀) := by
    funext x; dsimp [f]; rw [real_inner_comm]; simp [scalarSinSub, sub_smul]
  rw [hf_eq]
  obtain ⟨hf_diff, hf0, hdf0, hB1, hB2, hf_lip⟩ := rankOne_sinSub_hypotheses
    (innerSL ℝ e₀) hℓ e₀ he₀
  have hU := exists_unique_ctrl_unit_of_lipschitz hf_lip
  have hlin := isLinearlyExactlyControllableOn_id_unit (X := lp (fun _ : ℕ ↦ ℝ) 2)
  exact ⟨hf_diff, hf0, hdf0, hB1, hB2, hU, hlin,
    locallyExactlyControllableOn_of_linearlyExactlyControllableOn
      zero_le_one hU hf_diff hf0 hdf0 hB1 hB2 hlin⟩

private lemma setIntegral_norm_le_lp_unit (u : Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) 1)))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ∫ s in Ioc 0 t, ‖u s‖ ≤ ‖u‖ := by
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  have hu1 : Integrable (u : ℝ → ℝ) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (Lp.memLp u).integrable one_le_two
  have h1 : ENNReal.ofReal (∫ s in Ioc (0 : ℝ) 1, ‖u s‖) ≤ ENNReal.ofReal ‖u‖ := by
    rw [ofReal_integral_norm_eq_lintegral_eNorm hu1,
      ← eLpNorm_one_eq_lintegral_eNorm hu1.aestronglyMeasurable]
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos one_le_two zero_lt_one).trans ?_
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u), Measure.restrict_apply_univ,
      Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, ENNReal.one_rpow, mul_one]
  exact (setIntegral_mono_set hu1.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
    (Ioc_subset_Ioc_right ht.2).eventuallySubset).trans
    ((ENNReal.ofReal_le_ofReal_iff (norm_nonneg u)).mp h1)

private noncomputable def bieleckiSqOp (u : Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) 1))) (β : ℝ)
    (y : C(Icc (0 : ℝ) 1, ℝ)) : C(Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun t ↦ Real.exp (-β * t.1) * ∫ s in (0 : ℝ)..t.1,
      ((Real.exp (β * s) * y (clampUnit s)) ^ 2 + u s),
    by
      have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
      have hforcing : IntegrableOn
          (fun s ↦ (Real.exp (β * s) * y (clampUnit s)) ^ 2 + u s) (Ioc (0 : ℝ) 1) volume :=
        (integrableOn_Ioc_of_cont (((Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).mul
          (y.continuous.comp continuous_clampUnit)).pow 2).continuousOn).add
          ((Lp.memLp u).integrable one_le_two)
      have hduhamel : ContinuousOn
          (fun t ↦ ∫ s in (0 : ℝ)..t, ((Real.exp (β * s) * y (clampUnit s)) ^ 2 + u s))
          (Icc (0 : ℝ) 1) :=
        (SemilinearControl.continuousOn_duhamelIntegral
          (StronglyContinuousSemigroup.id ℝ) hforcing).congr fun t _ ↦ by
          simp [idSemigroup_realOperator_apply]
      exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        hduhamel).comp_continuous continuous_subtype_val fun t ↦ t.2⟩

private lemma bieleckiSqOp_sub_le {β : ℝ} (hβ : 0 ≤ β)
    (u : Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) 1))) (y₀ : C(Icc (0 : ℝ) 1, ℝ)) {R₀ : ℝ}
    (hR₀_nn : 0 ≤ R₀) (hR₀ : ∀ t : Icc (0 : ℝ) 1, |Real.exp (β * t.1) * y₀ t| ≤ R₀)
    {y₁ y₂ : C(Icc (0 : ℝ) 1, ℝ)} (hy₁ : y₁ ∈ Metric.closedBall y₀ (Real.exp (-β)))
    (hy₂ : y₂ ∈ Metric.closedBall y₀ (Real.exp (-β))) (hβL : 2 * (2 * (R₀ + 1)) + 1 ≤ β) :
    dist (bieleckiSqOp u β y₁) (bieleckiSqOp u β y₂) ≤ (1 / 2 : ℝ) * dist y₁ y₂ := by
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  rw [dist_eq_norm, dist_eq_norm]
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun ⟨t, ht⟩ ↦ ?_
  have hf_int : ∀ y : C(Icc (0 : ℝ) 1, ℝ), IntegrableOn
      (fun s ↦ (Real.exp (β * s) * y (clampUnit s)) ^ 2 + u s) (Ioc (0 : ℝ) t) volume :=
    fun y ↦ ((integrableOn_Ioc_of_cont (((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).mul
      (y.continuous.comp continuous_clampUnit)).pow 2).continuousOn).add
      ((Lp.memLp u).integrable one_le_two)).mono_set (Ioc_subset_Ioc_right ht.2)
  have hsub : bieleckiSqOp u β y₁ ⟨t, ht⟩ - bieleckiSqOp u β y₂ ⟨t, ht⟩ =
      Real.exp (-β * t) * ∫ s in Ioc (0 : ℝ) t,
        ((Real.exp (β * s) * y₁ (clampUnit s)) ^ 2 -
          (Real.exp (β * s) * y₂ (clampUnit s)) ^ 2) := by
    dsimp only [bieleckiSqOp, ContinuousMap.coe_mk]
    rw [← mul_sub, intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
      ← integral_sub (hf_int y₁) (hf_int y₂)]
    congr 1; exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by ring
  rw [ContinuousMap.sub_apply, hsub, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  have hy_bound : ∀ {y : C(Icc (0 : ℝ) 1, ℝ)}, y ∈ Metric.closedBall y₀ (Real.exp (-β)) →
      ∀ s : Icc (0 : ℝ) 1, |Real.exp (β * s.1) * y s| ≤ R₀ + 1 := by
    intro y hy s
    have hdiff_y : |y s - y₀ s| ≤ Real.exp (-β) :=
      (ContinuousMap.norm_coe_le_norm (y - y₀) s).trans (by simpa [dist_eq_norm] using hy)
    have h1 : |Real.exp (β * s.1) * y s - Real.exp (β * s.1) * y₀ s| ≤ 1 := by
      rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp_le : Real.exp (β * s.1) ≤ Real.exp β :=
        Real.exp_le_exp.mpr (by nlinarith [s.2.2])
      calc Real.exp (β * s.1) * |y s - y₀ s|
          ≤ Real.exp β * Real.exp (-β) :=
            mul_le_mul hexp_le hdiff_y (abs_nonneg _) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have htri : |Real.exp (β * s.1) * y s| ≤
        |Real.exp (β * s.1) * y s - Real.exp (β * s.1) * y₀ s| +
          |Real.exp (β * s.1) * y₀ s| := by
      simpa only [sub_add_cancel] using abs_add_le
        (Real.exp (β * s.1) * y s - Real.exp (β * s.1) * y₀ s) (Real.exp (β * s.1) * y₀ s)
    linarith [hR₀ s]
  let L : ℝ := 2 * (R₀ + 1)
  have hL0 : 0 ≤ L := by positivity
  have hexp_int : IntegrableOn (fun s ↦ Real.exp (β * s)) (Ioc (0 : ℝ) t) volume :=
    (integrableOn_Ioc_of_cont
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mono_set
      (Ioc_subset_Ioc_right ht.2)
  have hnorm_int : |∫ s in Ioc (0 : ℝ) t, ((Real.exp (β * s) * y₁ (clampUnit s)) ^ 2 -
      (Real.exp (β * s) * y₂ (clampUnit s)) ^ 2)| ≤
      L * ‖y₁ - y₂‖ * ∫ s in Ioc (0 : ℝ) t, Real.exp (β * s) := by
    refine (abs_integral_le_integral_abs).trans ((setIntegral_mono_on
      (((hf_int y₁).sub (hf_int y₂) |>.congr_fun
        (fun s _ ↦ add_sub_add_right_eq_sub _ _ _) measurableSet_Ioc).norm)
      (hexp_int.const_mul (L * ‖y₁ - y₂‖)) measurableSet_Ioc fun s hs ↦ ?_).trans_eq
      (integral_const_mul _ _))
    have hs_icc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans ht.2⟩
    have hs_eq : (clampUnit s).1 = s := congrArg Subtype.val (clampUnit_of_mem hs_icc)
    have hsq : (Real.exp (β * s) * y₁ (clampUnit s)) ^ 2 -
        (Real.exp (β * s) * y₂ (clampUnit s)) ^ 2 =
        (Real.exp (β * s) * y₁ (clampUnit s) + Real.exp (β * s) * y₂ (clampUnit s)) *
          (Real.exp (β * s) * (y₁ (clampUnit s) - y₂ (clampUnit s))) := by ring
    rw [Real.norm_eq_abs, hsq, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hsum : |Real.exp (β * s) * y₁ (clampUnit s) + Real.exp (β * s) * y₂ (clampUnit s)| ≤
        L := by
      refine (abs_add_le _ _).trans ?_
      have h1 := hy_bound hy₁ (clampUnit s)
      have h2 := hy_bound hy₂ (clampUnit s)
      rw [hs_eq] at h1 h2
      change |Real.exp (β * s) * y₁ (clampUnit s)| + |Real.exp (β * s) * y₂ (clampUnit s)| ≤
        2 * (R₀ + 1)
      linarith
    have hy_le : |y₁ (clampUnit s) - y₂ (clampUnit s)| ≤ ‖y₁ - y₂‖ :=
      ContinuousMap.norm_coe_le_norm (y₁ - y₂) (clampUnit s)
    calc |Real.exp (β * s) * y₁ (clampUnit s) + Real.exp (β * s) * y₂ (clampUnit s)| *
          (Real.exp (β * s) * |y₁ (clampUnit s) - y₂ (clampUnit s)|)
        ≤ L * (Real.exp (β * s) * ‖y₁ - y₂‖) := by gcongr
      _ = L * ‖y₁ - y₂‖ * Real.exp (β * s) := by ring
  have hβ_pos : 0 < β := by linarith
  have hint_exp : ∫ s in Ioc (0 : ℝ) t, Real.exp (β * s) ≤ Real.exp (β * t) / β := by
    rw [← intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ by
        convert ((hasDerivAt_id s).const_mul β).exp.div_const β using 1
        dsimp only [id_eq]; field_simp)
      ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (β * s)).intervalIntegrable 0 t)]
    dsimp only [id_eq]
    have h0 : 0 ≤ Real.exp (β * 0) / β := by positivity
    linarith
  have hL_div : L / β ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hβ_pos (by norm_num)]; linarith
  have hexp1 : Real.exp (-(β * t)) * Real.exp (β * t) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc Real.exp (-β * t) * |∫ s in Ioc (0 : ℝ) t, _|
      ≤ Real.exp (-β * t) * (L * ‖y₁ - y₂‖ * (Real.exp (β * t) / β)) :=
        mul_le_mul_of_nonneg_left
          (hnorm_int.trans (mul_le_mul_of_nonneg_left hint_exp (by positivity)))
          (Real.exp_nonneg _)
    _ = (L / β) * ‖y₁ - y₂‖ := by
        rw [show -β * t = -(β * t) by ring,
          show Real.exp (-(β * t)) * (L * ‖y₁ - y₂‖ * (Real.exp (β * t) / β)) =
            (L / β) * ‖y₁ - y₂‖ * (Real.exp (-(β * t)) * Real.exp (β * t)) by ring, hexp1,
          mul_one]
    _ ≤ (1 / 2 : ℝ) * ‖y₁ - y₂‖ := mul_le_mul_of_nonneg_right hL_div (norm_nonneg _)

private lemma exists_unique_ctrl_sq_open :
    let S := StronglyContinuousSemigroup.id ℝ
    let B := ContinuousLinearMap.id ℝ ℝ
    let f : ℝ → ℝ := fun x ↦ x ^ 2
    IsOpen { u : Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) 1)) |
      ∃ x, IsSemilinearCtrlMildSolution S B f 1 u x } := by
  intro S B f
  rw [Metric.isOpen_iff]
  rintro u₀ ⟨x₀, hx₀⟩
  obtain ⟨R₀, hR₀_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn hx₀.continuousOn.norm
  have hR₀ : ∀ s ∈ Icc (0 : ℝ) 1, |x₀ s| ≤ R₀ := fun s hs ↦ by
    simpa [Real.norm_eq_abs] using hR₀_raw s hs
  have hR₀_nonneg : 0 ≤ R₀ := (abs_nonneg _).trans (hR₀ 0 (left_mem_Icc.mpr zero_le_one))
  let β : ℝ := 2 * (2 * (R₀ + 1)) + 1
  have hβ_pos : 0 < β := by positivity
  let ε : ℝ := Real.exp (-β)
  have hε_pos : 0 < ε := Real.exp_pos _
  refine ⟨ε / 2, by positivity, fun u hu ↦ ?_⟩
  have hu_dist : ‖u - u₀‖ < ε / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hu
  let y₀ : C(Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun t ↦ Real.exp (-β * t.1) * x₀ t.1,
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        hx₀.continuousOn).comp_continuous continuous_subtype_val fun t ↦ t.2⟩
  have hy₀_bound : ∀ t : Icc (0 : ℝ) 1, |Real.exp (β * t.1) * y₀ t| ≤ R₀ := fun ⟨t, ht⟩ ↦ by
    dsimp only [y₀, ContinuousMap.coe_mk]
    rw [← mul_assoc, ← Real.exp_add, show β * t + -β * t = 0 by ring, Real.exp_zero, one_mul]
    exact hR₀ t ht
  have hy₀_fp : bieleckiSqOp u₀ β y₀ = y₀ := by
    ext ⟨t, ht⟩
    dsimp only [bieleckiSqOp, y₀, ContinuousMap.coe_mk]
    congr 1
    rw [hx₀.eq_integral ht]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs_icc : s ∈ Icc (0 : ℝ) 1 := by
      rw [uIcc_of_le ht.1] at hs; exact ⟨hs.1, hs.2.trans ht.2⟩
    rw [clampUnit_of_mem hs_icc]
    dsimp only
    rw [idSemigroup_realOperator_apply, ← mul_assoc, ← Real.exp_add,
      show β * s + -β * s = 0 by ring, Real.exp_zero, one_mul]
    simp [f, B]
  have hball_diff : dist (bieleckiSqOp u β y₀) y₀ ≤ ε / 2 := by
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
    nth_rw 2 [← hy₀_fp]
    rw [dist_eq_norm]
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun ⟨t, ht⟩ ↦ ?_
    have hu_int : IntegrableOn (fun s ↦ u s) (Ioc (0 : ℝ) t) volume :=
      ((Lp.memLp u).integrable one_le_two).mono_measure
        (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl)
    have hu₀_int : IntegrableOn (fun s ↦ u₀ s) (Ioc (0 : ℝ) t) volume :=
      ((Lp.memLp u₀).integrable one_le_two).mono_measure
        (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl)
    have hfx_int : IntegrableOn (fun s ↦ (Real.exp (β * s) * y₀ (clampUnit s)) ^ 2)
        (Ioc (0 : ℝ) t) volume :=
      (integrableOn_Ioc_of_cont (((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).mul
        (y₀.continuous.comp continuous_clampUnit)).pow 2).continuousOn).mono_set
        (Ioc_subset_Ioc_right ht.2)
    have h1_int : IntegrableOn (fun s ↦ (Real.exp (β * s) * y₀ (clampUnit s)) ^ 2 + u s)
        (Ioc (0 : ℝ) t) volume := hfx_int.add hu_int
    have h2_int : IntegrableOn (fun s ↦ (Real.exp (β * s) * y₀ (clampUnit s)) ^ 2 + u₀ s)
        (Ioc (0 : ℝ) t) volume := hfx_int.add hu₀_int
    have hsub : bieleckiSqOp u β y₀ ⟨t, ht⟩ - bieleckiSqOp u₀ β y₀ ⟨t, ht⟩ =
        Real.exp (-β * t) * ∫ s in Ioc (0 : ℝ) t, (u s - u₀ s) := by
      dsimp only [bieleckiSqOp, ContinuousMap.coe_mk]
      rw [← mul_sub, intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      congr 1
      rw [← integral_sub h1_int h2_int]
      exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by ring
    rw [ContinuousMap.sub_apply, hsub, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp_le : Real.exp (-β * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    have hint_le : |∫ s in Ioc (0 : ℝ) t, (u s - u₀ s)| ≤ ‖u - u₀‖ := by
      refine (abs_integral_le_integral_abs).trans ?_
      have hcongr : ∫ s in Ioc (0 : ℝ) t, |u s - u₀ s| =
          ∫ s in Ioc (0 : ℝ) t, ‖(u - u₀ : Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) 1))) s‖ :=
        integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2)
          (Lp.coeFn_sub u u₀)).mono fun s hs ↦ by
          dsimp only; rw [hs, Pi.sub_apply, Real.norm_eq_abs])
      rw [hcongr]
      exact setIntegral_norm_le_lp_unit (u - u₀) ht
    calc Real.exp (-β * t) * |∫ s in Ioc (0 : ℝ) t, (u s - u₀ s)|
        ≤ 1 * ‖u - u₀‖ := mul_le_mul hexp_le hint_le (abs_nonneg _) zero_le_one
      _ ≤ ε / 2 := by linarith
  let Ball := Metric.closedBall y₀ ε
  have hmaps : ∀ y : Ball, bieleckiSqOp u β y.1 ∈ Ball := fun ⟨y, hy⟩ ↦ by
    have h1 := bieleckiSqOp_sub_le hβ_pos.le u y₀ hR₀_nonneg hy₀_bound hy
      (Metric.mem_closedBall_self hε_pos.le) le_rfl
    have h2 : dist (bieleckiSqOp u β y) y₀ ≤
        dist (bieleckiSqOp u β y) (bieleckiSqOp u β y₀) + dist (bieleckiSqOp u β y₀) y₀ :=
      dist_triangle _ _ _
    have hy_le : dist y y₀ ≤ ε := hy
    change dist (bieleckiSqOp u β y) y₀ ≤ ε
    linarith
  let T : Ball → Ball := fun y ↦ ⟨bieleckiSqOp u β y.1, hmaps y⟩
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) T :=
    ⟨by norm_num, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦
      bieleckiSqOp_sub_le hβ_pos.le u y₀ hR₀_nonneg hy₀_bound y₁.2 y₂.2 le_rfl⟩
  have : CompleteSpace Ball := Metric.isClosed_closedBall.completeSpace_coe
  obtain ⟨yStar, hyStar_fp, _, _⟩ :=
    hcontr.exists_fixedPoint ⟨y₀, Metric.mem_closedBall_self hε_pos.le⟩ (edist_ne_top _ _)
  let xStar : ℝ → ℝ := fun s ↦ Real.exp (β * s) * yStar.1 (clampUnit s)
  refine ⟨xStar, isSemilinearCtrlMildSolution_iff.mpr
    ⟨((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (yStar.1.continuous.comp continuous_clampUnit)).continuousOn, fun t ht ↦ ?_⟩⟩
  have hfp_t := congrArg (fun z : Ball ↦ z.1 ⟨t, ht⟩) hyStar_fp.symm
  dsimp only [xStar]; rw [clampUnit_of_mem ht, hfp_t]
  dsimp only [T, bieleckiSqOp, ContinuousMap.coe_mk]
  rw [← mul_assoc, ← Real.exp_add, show β * t + -β * t = 0 by ring, Real.exp_zero, one_mul]
  exact intervalIntegral.integral_congr fun s _ ↦ by
    simp [S, B, f, idSemigroup_realOperator_apply]

/-- **Counterexample to the literal global Lipschitz display of Lemma 7**
(`lem:SolutionMapContinuous`, `MTNS2020_sub.tex:668-675`): on `X = U = ℝ`, `τ = 1`,
`S = StronglyContinuousSemigroup.id ℝ`, `B = ContinuousLinearMap.id ℝ ℝ`, and `f x = x ^ 2`,
there exists a bounded open neighborhood `U_set` of `0` in `L²(0, 1; ℝ)` satisfying all standing
and Section 4 hypotheses (`HasUniqueCtrlMildSolutionsOn`, `IsContFrechetDifferentiable f`,
`f 0 = 0`, `fderiv ℝ f 0 = 0`, `(B1)`, `(B2)`, and `IsLinearlyExactlyControllableOn`), yet no
single Lipschitz constant `c` satisfies `‖S_t(u₁) - S_t(u₂)‖ ≤ c * ‖u₁ - u₂‖` for all
`t ∈ [0, 1]` and all `u₁, u₂ ∈ U_set`. -/
theorem exists_not_global_lipschitz_controllabilityMap :
    (let S := StronglyContinuousSemigroup.id ℝ
     let B := ContinuousLinearMap.id ℝ ℝ
     let f : ℝ → ℝ := fun x ↦ x ^ 2
     ∃ U_set : Set (Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) 1))),
       Bornology.IsBounded U_set ∧
       IsContFrechetDifferentiable f ∧ f 0 = 0 ∧ fderiv ℝ f 0 = 0 ∧
       HasPowerRemainderBound f ∧ HasLocallyLipschitzFDeriv f ∧
       HasUniqueCtrlMildSolutionsOn S B f 1 U_set ∧
       IsLinearlyExactlyControllableOn S B 1 ∧
       ¬ ∃ c : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ u₁ ∈ U_set, ∀ u₂ ∈ U_set,
         ‖controllabilityMap S B f 1 t u₁ - controllabilityMap S B f 1 t u₂‖ ≤
           c * ‖u₁ - u₂‖) := by
  intro S B f
  let U_set : Set (Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) 1))) :=
    { u | ∃ x, IsSemilinearCtrlMildSolution S B f 1 u x } ∩ Metric.ball 0 5
  have hf_diff : IsContFrechetDifferentiable f :=
    isContFrechetDifferentiable_iff_contDiff.mpr ((contDiff_id.pow 2).of_le le_top)
  have hfderiv : ∀ x : ℝ, HasFDerivAt f ((2 * x) • ContinuousLinearMap.id ℝ ℝ) x := fun x ↦ by
    convert (hasDerivAt_pow 2 x).hasFDerivAt using 1
    exact ContinuousLinearMap.ext fun y ↦ by simp [mul_comm]
  have hf0 : f 0 = 0 := by norm_num [f]
  have hdf0 : fderiv ℝ f 0 = 0 := by rw [(hfderiv 0).fderiv]; simp
  have hB1 : HasPowerRemainderBound f := fun _ _ ↦ ⟨1, 1, zero_lt_one, zero_lt_one,
    fun x₁ _ x₂ _ ↦ by
      rw [(hfderiv x₂).fderiv]
      have hrem : f x₁ - f x₂ - ((2 * x₂) • ContinuousLinearMap.id ℝ ℝ) (x₁ - x₂) =
          (x₁ - x₂) ^ 2 := by
        simp only [f, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]; ring
      rw [hrem, Real.norm_eq_abs, abs_sq, Real.norm_eq_abs, one_mul]
      norm_num⟩
  have hB2 : HasLocallyLipschitzFDeriv f :=
    LipschitzWith.locallyLipschitz (K := 2) (LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm, (hfderiv x₁).fderiv, (hfderiv x₂).fderiv, ← sub_smul]
      calc ‖(2 * x₁ - 2 * x₂) • ContinuousLinearMap.id ℝ ℝ‖
          ≤ ‖2 * x₁ - 2 * x₂‖ * ‖ContinuousLinearMap.id ℝ ℝ‖ := norm_smul_le _ _
        _ ≤ (2 * ‖x₁ - x₂‖) * 1 := by
            gcongr
            · rw [show 2 * x₁ - 2 * x₂ = 2 * (x₁ - x₂) by ring, norm_mul,
                Real.norm_of_nonneg zero_le_two]
            · exact ContinuousLinearMap.norm_id_le
        _ = ((2 : ℝ≥0) : ℝ) * ‖x₁ - x₂‖ := by norm_num)
  have hU_open : IsOpen U_set := exists_unique_ctrl_sq_open.inter Metric.isOpen_ball
  have hU_zero : (0 : Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) 1))) ∈ U_set :=
    ⟨⟨0, isSemilinearCtrlMildSolution_iff.mpr ⟨continuousOn_const, fun t ht ↦ by
      have h0 : ∫ s in (0 : ℝ)..t, S.realOperator (t - s)
          (f 0 + B ((0 : Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) 1))) s)) = 0 := by
        rw [intervalIntegral.integral_of_le ht.1]
        have h_ae : (fun s ↦ S.realOperator (t - s) (f 0 +
            B ((0 : Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) 1))) s))) =ᵐ[volume.restrict (Ioc 0 t)]
            (0 : ℝ → ℝ) :=
          (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2)
            (Lp.coeFn_zero ℝ 2 (volume.restrict (Ioc (0 : ℝ) 1)))).mono fun s hs ↦ by
            change S.realOperator (t - s) (f 0 +
              B (((0 : Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) 1))) : ℝ → ℝ) s)) = 0
            rw [hs, Pi.zero_apply]
            simp [S, B, f, idSemigroup_realOperator_apply]
        rw [integral_congr_ae h_ae]
        exact integral_zero _ _
      simpa using h0.symm⟩⟩, Metric.mem_ball_self (by norm_num)⟩
  have hU : HasUniqueCtrlMildSolutionsOn S B f 1 U_set := by
    refine ⟨hU_open, hU_zero, fun u hu ↦ ?_⟩
    obtain ⟨x, hx⟩ := hu.1
    refine ⟨x, hx, fun y hy t ht ↦ ?_⟩
    obtain ⟨Mx, hMx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx.continuousOn.norm
    obtain ⟨My, hMy⟩ := isCompact_Icc.exists_bound_of_continuousOn hy.continuousOn.norm
    let K : ℝ := max (2 * (Mx + My)) 1
    have hK_pos : 0 < K := by positivity
    have hdiff : ∀ q ∈ Icc (0 : ℝ) 1, ‖y q - x q‖ ≤ 0 + K * ∫ s in (0 : ℝ)..q, ‖y s - x s‖ := by
      intro q hq
      have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
      have hy_int : IntegrableOn (fun s ↦ S.realOperator (q - s) (f (y s) + B (u s)))
          (Ioc (0 : ℝ) q) volume :=
        SemilinearControl.integrableOn_semigroup_apply S ((integrableOn_Ioc_of_cont
          (hy.continuousOn.pow 2)).add ((Lp.memLp u).integrable one_le_two)) hq
      have hx_int : IntegrableOn (fun s ↦ S.realOperator (q - s) (f (x s) + B (u s)))
          (Ioc (0 : ℝ) q) volume :=
        SemilinearControl.integrableOn_semigroup_apply S ((integrableOn_Ioc_of_cont
          (hx.continuousOn.pow 2)).add ((Lp.memLp u).integrable one_le_two)) hq
      rw [zero_add, hy.eq_integral hq, hx.eq_integral hq, intervalIntegral.integral_of_le hq.1,
        intervalIntegral.integral_of_le hq.1, intervalIntegral.integral_of_le hq.1,
        ← integral_sub hy_int hx_int]
      refine ((norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
        (hy_int.sub hx_int).norm
        (((integrableOn_Ioc_of_cont (hy.continuousOn.sub hx.continuousOn).norm).mono_set
          (Ioc_subset_Ioc_right hq.2)).const_mul K) measurableSet_Ioc fun s hs ↦ ?_).trans_eq
        (integral_const_mul _ _))).trans_eq (by simp only [Pi.sub_apply])
      have hs_icc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans hq.2⟩
      simp only [S, B, f, idSemigroup_realOperator_apply, ContinuousLinearMap.id_apply,
        add_sub_add_right_eq_sub, Pi.sub_apply, Real.norm_eq_abs]
      rw [show y s ^ 2 - x s ^ 2 = (y s + x s) * (y s - x s) by ring, abs_mul]
      have hxy : |y s + x s| ≤ K := by
        have h1 : |y s| ≤ My := by simpa [Real.norm_eq_abs] using hMy s hs_icc
        have h2 : |x s| ≤ Mx := by simpa [Real.norm_eq_abs] using hMx s hs_icc
        calc |y s + x s| ≤ |y s| + |x s| := abs_add_le _ _
          _ ≤ My + Mx := add_le_add h1 h2
          _ ≤ 2 * (Mx + My) := by
              have : 0 ≤ Mx + My := add_nonneg ((abs_nonneg _).trans h2) ((abs_nonneg _).trans h1)
              linarith
          _ ≤ K := le_max_left _ _
      exact mul_le_mul_of_nonneg_right hxy (abs_nonneg _)
    have h0 := gronwall_bound_at_tau (hy.continuousOn.sub hx.continuousOn).norm
      le_rfl hK_pos.le hdiff ht
    rw [zero_mul] at h0
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  have hU_bdd : Bornology.IsBounded U_set := Metric.isBounded_ball.subset inter_subset_right
  have hlin : IsLinearlyExactlyControllableOn S B 1 := isLinearlyExactlyControllableOn_id_unit
  refine ⟨U_set, hU_bdd, hf_diff, hf0, hdf0, hB1, hB2, hU, hlin, ?_⟩
  rintro ⟨c, hc⟩
  let M : ℝ := max c 1 * (Real.pi / 2) + 1
  have hM_gt : 1 < M := by
    have hpi : 1 ≤ Real.pi / 2 := Real.one_le_pi_div_two
    have h1 : 1 ≤ max c 1 := le_max_right c 1
    dsimp only [M]; nlinarith
  let δ : ℝ := 1 / (4 * M)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < 1 / 4 := by
    dsimp only [δ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  let a : ℝ := Real.pi / 2 - δ
  have ha_pos : 0 < a := by dsimp only [a]; linarith [Real.one_le_pi_div_two]
  have ha_lt : a < Real.pi / 2 := by dsimp only [a]; linarith
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  have hua_mem : MemLp (fun _ : ℝ ↦ a ^ 2) 2 (volume.restrict (Ioc (0 : ℝ) 1)) :=
    memLp_const (a ^ 2)
  let ua : Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) 1)) := hua_mem.toLp (fun _ ↦ a ^ 2)
  have hua_norm : ‖ua‖ = a ^ 2 := by
    rw [Lp.norm_def, eLpNorm_congr_ae hua_mem.coeFn_toLp,
      eLpNorm_const (c := a ^ 2) (by norm_num) (by norm_num), Measure.restrict_apply_univ,
      Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, ENNReal.one_rpow, mul_one,
      Real.eNorm_eq_ofReal_abs, abs_sq, ENNReal.toReal_ofReal (sq_nonneg a)]
  have hua_ball : ua ∈ Metric.ball (0 : Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) 1))) 5 := by
    rw [Metric.mem_ball, dist_zero_right, hua_norm]
    have hpi : Real.pi / 2 ≤ 2 := Real.pi_div_two_le_two
    nlinarith
  let xa : ℝ → ℝ := fun t ↦ a * Real.tan (a * t)
  have hcos_pos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < Real.cos (a * s) := fun s hs ↦ by
    have hs_pos : a * s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by nlinarith [hs.1, Real.pi_pos], by nlinarith [hs.2]⟩
    exact Real.cos_pos_of_mem_Ioo hs_pos
  have hxa_cont : ContinuousOn xa (Icc (0 : ℝ) 1) :=
    continuousOn_const.mul (Real.continuousOn_tan.comp (continuousOn_const.mul continuousOn_id)
      fun s hs hcos0 ↦ (hcos_pos s hs).ne' hcos0)
  have hxa_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt xa (xa s ^ 2 + a ^ 2) s := fun s hs ↦ by
    have h1 : HasDerivAt (fun t ↦ a * t) a s := by simpa using (hasDerivAt_id s).const_mul a
    have htan : HasDerivAt (fun t ↦ Real.tan (a * t)) (1 / Real.cos (a * s) ^ 2 * a) s :=
      (Real.hasDerivAt_tan (hcos_pos s hs).ne').comp s h1
    have hid : a * (1 / Real.cos (a * s) ^ 2 * a) = xa s ^ 2 + a ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq (a * s)
      have hcos_ne : Real.cos (a * s) ≠ 0 := (hcos_pos s hs).ne'
      dsimp only [xa]; rw [Real.tan_eq_sin_div_cos]
      field_simp; linarith [hsc]
    exact (htan.const_mul a).congr_deriv hid
  have hxa_sol : IsSemilinearCtrlMildSolution S B f 1 ua xa := by
    refine isSemilinearCtrlMildSolution_iff.mpr ⟨hxa_cont, fun t ht ↦ ?_⟩
    have hint_eq : ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (f (xa s) + B (ua s)) =
        ∫ s in (0 : ℝ)..t, (xa s ^ 2 + a ^ 2) := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      refine integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2)
        hua_mem.coeFn_toLp).mono fun s hs ↦ ?_)
      change S.realOperator (t - s) (f (xa s) + B ((ua : ℝ → ℝ) s)) = xa s ^ 2 + a ^ 2
      rw [hs]; simp [S, B, f, idSemigroup_realOperator_apply]
    rw [hint_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hxa_deriv s (by
        rw [uIcc_of_le ht.1] at hs; exact ⟨hs.1, hs.2.trans ht.2⟩))
      ((hxa_cont.pow 2 |>.add continuousOn_const).mono
        (uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one) ht)).intervalIntegrable]
    simp [xa]
  have hua_mem_U : ua ∈ U_set := ⟨⟨xa, hxa_sol⟩, hua_ball⟩
  have hctrl_ua : controllabilityMap S B f 1 1 ua = a * Real.tan a := by
    have heq := controllabilityMap_eq_of_isSemilinearCtrlMildSolution hU hua_mem_U hxa_sol
      (right_mem_Icc.mpr zero_le_one)
    simpa [xa, mul_one] using heq
  have hctrl_0 : controllabilityMap S B f 1 1 0 = 0 :=
    controllabilityMap_zero_input hU hf0 (right_mem_Icc.mpr zero_le_one)
  have hbound := hc 1 (right_mem_Icc.mpr zero_le_one) ua hua_mem_U 0 hU_zero
  rw [hctrl_ua, hctrl_0, sub_zero, sub_zero, Real.norm_eq_abs, hua_norm] at hbound
  have hcos_a_pos : 0 < Real.cos a := by simpa using hcos_pos 1 (right_mem_Icc.mpr zero_le_one)
  have hcos_a_le : Real.cos a ≤ δ := by
    rw [show a = Real.pi / 2 - δ from rfl, Real.cos_pi_div_two_sub]
    exact Real.sin_le hδ_pos.le
  have hsin_a_pos : 0 ≤ Real.sin a :=
    Real.sin_nonneg_of_mem_Icc ⟨ha_pos.le, ha_lt.le.trans (by linarith [Real.pi_pos])⟩
  have hsin_a_gt : 1 / 2 < Real.sin a := by
    have hcos_sq : Real.cos a ^ 2 < 1 / 16 := by nlinarith
    have hsin_sq : 1 / 4 < Real.sin a ^ 2 := by linarith [Real.sin_sq_add_cos_sq a]
    nlinarith
  have htan_gt : 2 * M < Real.tan a := by
    rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcos_a_pos]
    have h2Mδ : 2 * M * δ = 1 / 2 := by dsimp [δ]; field_simp; norm_num
    calc 2 * M * Real.cos a ≤ 2 * M * δ := mul_le_mul_of_nonneg_left hcos_a_le (by positivity)
      _ = 1 / 2 := h2Mδ
      _ < Real.sin a := hsin_a_gt
  have htan_le : Real.tan a ≤ c * a := by
    have h1 : a * Real.tan a ≤ c * (a * a) := by
      have hnonneg : 0 ≤ a * Real.tan a :=
        mul_nonneg ha_pos.le (Real.tan_nonneg_of_nonneg_of_le_pi_div_two ha_pos.le ha_lt.le)
      have habs : |a * Real.tan a| = a * Real.tan a := abs_of_nonneg hnonneg
      nlinarith [hbound, habs]
    have h2 : a * Real.tan a ≤ a * (c * a) := by linarith
    exact le_of_mul_le_mul_left h2 ha_pos
  have hca_lt : c * a < 2 * M := by
    have hca : c * a ≤ max c 1 * (Real.pi / 2) :=
      mul_le_mul (le_max_left c 1) ha_lt.le ha_pos.le (by positivity)
    have hM_def : M = max c 1 * (Real.pi / 2) + 1 := rfl
    linarith
  linarith

end Instantiations

end Papers.arxiv_2005_12625
