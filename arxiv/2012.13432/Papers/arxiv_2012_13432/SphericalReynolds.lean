module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dimitra C. Antonopoulou, Marina Bitsaki, and Georgia Karali, "The multi-dimensional Stochastic
Stefan Financial Model for a portfolio of assets", arXiv:2012.13432 (v1),
https://arxiv.org/abs/2012.13432v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2012_13432.QuasiStaticSpheres

import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Geometry.Euclidean.Volume.Polar

/-!
# Spherical Derivative Calculus, Moving-Boundary Reynolds Transport, and Exterior Laplacian Flux

This module formalizes the three-dimensional spherical integral calculus, deterministic
moving-ball and moving-exterior Reynolds transport formulas, and the multi-sphere exterior
Laplacian divergence identity of Dimitra C. Antonopoulou, Marina Bitsaki, and Georgia Karali,
*The multi-dimensional Stochastic Stefan Financial Model for a portfolio of assets*
(`arXiv:2012.13432v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_13432.ballSpaceTimeIntegral`,
  `Papers.arxiv_2012_13432.exteriorSpaceTimeIntegral`: space-time ball and exterior integrals
  `g(y, t) = ∫_{B(c, y)} u(x, t) dx` and `g_ext(y, t) = ∫_{ℝ³ \ B(c, y)} u(x, t) dx`.
* `Papers.arxiv_2012_13432.hasDerivAt_setIntegral_ball`,
  `Papers.arxiv_2012_13432.hasDerivAt_setIntegral_sphere`,
  `Papers.arxiv_2012_13432.hasDerivAt_time_setIntegral_ball`,
  `Papers.arxiv_2012_13432.hasDerivAt_time_setIntegral_sphere`: radial and time derivatives of
  three-dimensional ball and two-dimensional spherical Hausdorff integrals.
* `Papers.arxiv_2012_13432.contDiffOn_ballSpaceTimeIntegral`,
  `Papers.arxiv_2012_13432.contDiffOn_exteriorSpaceTimeIntegral`, and partial derivative API
  lemmas `deriv_fst_*`, `deriv_snd_*`, `iterated_deriv_fst_*`, `iterated_deriv_snd_*`, and
  `mixed_deriv_*` on `Set.Ioi 0 ×ˢ Set.univ`.
* `Papers.arxiv_2012_13432.hasDerivAt_moving_ball_integral`,
  `Papers.arxiv_2012_13432.hasDerivAt_moving_exterior_integral`: deterministic Reynolds
  transport formulas for `t ↦ ∫_{B(c, R(t))} u(x, t) dx` and `t ↦ ∫_{ℝ³ \ B(c, R(t))} u(x, t) dx`
  under general integrability and local dominated-convergence assumptions.
* `Papers.arxiv_2012_13432.integral_laplacian_compl_solidPhase`,
  `Papers.arxiv_2012_13432.integral_const_mul_laplacian_compl_solidPhase_of_stefan`,
  `Papers.arxiv_2012_13432.exists_cutoff_quasiStaticExterior_laplacian_flux`: multi-sphere
  exterior Green/divergence identity on `(solidPhase xc R)ᶜ` under integrable Laplacian and
  vanishing far-field spherical flux, Stefan-law reduction to `-4π α ∑_i R_i² Ṙ_i`, and
  singular-center non-vacuity benchmark on `quasiStaticExterior`.

## Source correspondence

* Appendix Lemma 5.1 (`stefan_abk_forarxiv.tex`, lines 2147–2201): radial derivatives `g_y` and
  `g_{yy}`, time and mixed derivatives `g_t` and `g_{yt}`, and joint `C²` regularity on
  `(0, ∞) × ℝ`.
* Section 4.3 (Remark 4.2, Eqs. (4.10)–(4.11), `stefan_abk_forarxiv.tex`, lines 1725–1746):
  deterministic moving-ball and moving-exterior Reynolds transport formulas.
* Section 4.3 (Eq. (4.17), `stefan_abk_forarxiv.tex`, lines 1840–1846): multi-sphere exterior
  Laplacian divergence theorem and Stefan normal-flux identity `-α 4π ∑_i R_i² Ṙ_i`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_13432

open Filter Function InnerProductSpace Laplacian MeasureTheory Measure Metric Module Set
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

/-! ### Space–Time Ball and Exterior Integral Functionals -/

/-- Space-time ball integral functional `g(y, t) = ∫_{B(c, y)} u(x, t) dx`. -/
def ballSpaceTimeIntegral (c : EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ x in Metric.ball c p.1, u x p.2

theorem ballSpaceTimeIntegral_def (c : EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) :
    ballSpaceTimeIntegral c u = fun p ↦ ∫ x in Metric.ball c p.1, u x p.2 := (rfl)

@[simp, grind =] theorem ballSpaceTimeIntegral_apply (c : EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (y t : ℝ) :
    ballSpaceTimeIntegral c u (y, t) = ∫ x in Metric.ball c y, u x t := (rfl)

theorem ballSpaceTimeIntegral_zero_field (c : EuclideanSpace ℝ (Fin 3)) (p : ℝ × ℝ) :
    ballSpaceTimeIntegral c 0 p = 0 := by simp [ballSpaceTimeIntegral_def]

theorem ballSpaceTimeIntegral_of_nonpos (c : EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) {y : ℝ} (hy : y ≤ 0) (t : ℝ) :
    ballSpaceTimeIntegral c u (y, t) = 0 := by
  rw [ballSpaceTimeIntegral_apply, Metric.ball_eq_empty.mpr hy, setIntegral_empty]

/-- Space-time exterior integral functional `g_ext(y, t) = ∫_{ℝ³ \ B(c, y)} u(x, t) dx`. -/
def exteriorSpaceTimeIntegral (c : EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ x in (Metric.ball c p.1)ᶜ, u x p.2

theorem exteriorSpaceTimeIntegral_def (c : EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) :
    exteriorSpaceTimeIntegral c u = fun p ↦ ∫ x in (Metric.ball c p.1)ᶜ, u x p.2 := (rfl)

@[simp, grind =] theorem exteriorSpaceTimeIntegral_apply (c : EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (y t : ℝ) :
    exteriorSpaceTimeIntegral c u (y, t) = ∫ x in (Metric.ball c y)ᶜ, u x t := (rfl)

theorem exteriorSpaceTimeIntegral_zero_field (c : EuclideanSpace ℝ (Fin 3)) (p : ℝ × ℝ) :
    exteriorSpaceTimeIntegral c 0 p = 0 := by simp [exteriorSpaceTimeIntegral_def]

theorem exteriorSpaceTimeIntegral_of_nonpos (c : EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) {y : ℝ} (hy : y ≤ 0) (t : ℝ) :
    exteriorSpaceTimeIntegral c u (y, t) = ∫ x, u x t := by
  rw [exteriorSpaceTimeIntegral_apply, Metric.ball_eq_empty.mpr hy, compl_empty, setIntegral_univ]

/-- When `x ↦ u x t` is integrable on `ℝ³`, `exteriorSpaceTimeIntegral` equals the full-space
integral minus `ballSpaceTimeIntegral`. -/
theorem exteriorSpaceTimeIntegral_eq_sub_ballSpaceTimeIntegral
    (c : EuclideanSpace ℝ (Fin 3)) {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} (y t : ℝ)
    (hint : Integrable (fun x ↦ u x t) volume) :
    exteriorSpaceTimeIntegral c u (y, t) = (∫ x, u x t) - ballSpaceTimeIntegral c u (y, t) := by
  rw [exteriorSpaceTimeIntegral_apply, ballSpaceTimeIntegral_apply, eq_sub_iff_add_eq',
    integral_add_compl measurableSet_ball hint]

/-! ### Internal Spherical Measure and Parametric Integral Helpers -/

private lemma measure_sphere_lt_top (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) :
    (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))) (Metric.sphere c r) < ⊤ := by
  rw [euclideanHausdorffMeasure_sphere_fin_three c hr]; exact ENNReal.ofReal_lt_top

private lemma continuous_space_slice {n : WithTop ℕ∞} {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hu : ContDiff ℝ n (Function.uncurry u)) (t : ℝ) : Continuous (fun x ↦ u x t) :=
  hu.continuous.comp (continuous_id.prodMk continuous_const)

private lemma contDiff_swap_uncurry {n : ℕ∞} {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hu : ContDiff ℝ n (Function.uncurry u)) :
    ContDiff ℝ n (Function.uncurry fun (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) ↦ u x t) :=
  hu.comp (show ContDiff ℝ n (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ (p.2, p.1)) from
    contDiff_snd.prodMk contDiff_fst)

private lemma hasDerivAt_parametric_setIntegral
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} {k s : Set (EuclideanSpace ℝ (Fin 3))}
    (hk : IsCompact k) (hs : MeasurableSet s) (hsk : s ⊆ k) (hμk : μ k < ⊤)
    (g : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (hg : ContDiff ℝ 1 (Function.uncurry g)) (t : ℝ) :
    HasDerivAt (fun τ ↦ ∫ x in s, g τ x ∂μ) (∫ x in s, deriv (fun τ ↦ g τ x) t ∂μ) t := by
  have hμs : μ s < ⊤ := (measure_mono hsk).trans_lt hμk
  have : Fact (μ s < ⊤) := ⟨hμs⟩
  have hfd := hasFDerivAt_integral_of_contDiffOn (μ := μ) (f := g) (x₀ := t)
    (u := Set.univ) univ_mem hk hμs.ne hsk hg.contDiffOn
  have hL_cont : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ fderiv ℝ (fun τ ↦ g τ x) t := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 3) ↦ fderiv ℝ (fun τ ↦ g τ x) t) =
        fun x ↦ (fderiv ℝ (Function.uncurry g) (t, x)).comp
          (ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ (Fin 3))) := by
      funext x; apply ContinuousLinearMap.ext; intro r
      exact DFunLike.congr_fun ((hg.differentiable one_ne_zero (t, x)).hasFDerivAt.comp t
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x)).fderiv r
    rw [heq]
    exact (((ContinuousLinearMap.compL ℝ ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) ℝ).continuous.comp
      ((hg.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id))).clm_apply
      continuous_const)
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn hL_cont.continuousOn
  have hL_int : IntegrableOn (fun x ↦ fderiv ℝ (fun τ ↦ g τ x) t) s μ :=
    Integrable.of_bound (hL_cont.continuousOn.aestronglyMeasurable hs) C
      ((ae_restrict_mem hs).mono fun x hx ↦ hC x (hsk hx))
  have happ : (∫ x in s, fderiv ℝ (fun τ ↦ g τ x) t ∂μ) 1 =
      ∫ x in s, deriv (fun τ ↦ g τ x) t ∂μ := by
    change (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) (∫ x in s, fderiv ℝ (fun τ ↦ g τ x) t ∂μ) = _
    rw [← (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).integral_comp_comm hL_int]
    exact setIntegral_congr_fun hs fun _ _ ↦ rfl
  rw [← happ]; exact hfd.hasDerivAt

private lemma continuous_unitSphere_integral (c : EuclideanSpace ℝ (Fin 3))
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : Continuous f) :
    Continuous (fun ρ : ℝ ↦
      ∫ w in Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, f (c + ρ • w) ∂μHE[2]) := by
  rw [continuous_iff_continuousAt]; intro ρ₀
  have : Fact ((μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))) (Metric.sphere 0 1) < ⊤) :=
    ⟨measure_sphere_lt_top 0 zero_lt_one⟩
  have hK : IsCompact (Icc (ρ₀ - 1) (ρ₀ + 1) ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_Icc.prod (isCompact_sphere 0 1)
  have hcont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ f (c + p.1 • p.2)) :=
    hf.comp (continuous_const.add (continuous_fst.smul continuous_snd))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  have hslice : ∀ ρ : ℝ, Continuous (fun w : EuclideanSpace ℝ (Fin 3) ↦ f (c + ρ • w)) := fun ρ ↦
    hf.comp ((continuous_const : Continuous fun _ ↦ c).add (continuous_id.const_smul ρ))
  refine continuousAt_of_dominated
    (Filter.Eventually.of_forall fun ρ ↦ (hslice ρ).aestronglyMeasurable)
    (eventually_of_mem (Icc_mem_nhds (by linarith) (by linarith)) fun ρ hρ ↦
      (ae_restrict_mem isClosed_sphere.measurableSet).mono fun w hw ↦ hC (ρ, w) ⟨hρ, hw⟩)
    (integrable_const C) ((ae_restrict_mem isClosed_sphere.measurableSet).mono fun w _ ↦
      (hf.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousAt)

private lemma setIntegral_ball_eq_intervalIntegral_unitSphere (c : EuclideanSpace ℝ (Fin 3))
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : Continuous f) {y : ℝ} (hy : 0 < y) :
    ∫ x in Metric.ball c y, f x = ∫ r in (0 : ℝ)..y, r ^ 2 *
      ∫ w in Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, f (c + r • w) ∂μHE[2] := by
  have hint : IntegrableOn f (Metric.ball c y) volume :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall c y)).mono_set
      ball_subset_closedBall
  have hpol := TauCeti.setIntegral_ball_eq_integral_Ioo_setIntegral_sphere c y hint
  rw [finrank_euclideanSpace_fin, show 3 - 1 = 2 from rfl] at hpol
  rw [hpol, intervalIntegral.integral_of_le hy.le, ← restrict_Ioo_eq_restrict_Ioc]
  exact setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
    simpa [smul_eq_mul] using
      TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one 2 c hr.1 f

private lemma deriv_time_slice_eq_fderiv {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    deriv (u x) t = fderiv ℝ (Function.uncurry u) (x, t) (0, 1) := by
  have hd := (hu.differentiable one_ne_zero (x, t)).hasFDerivAt.comp_hasDerivAt t
    (HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_id' t))
  exact (show HasDerivAt (u x) (fderiv ℝ (Function.uncurry u) (x, t) (0, 1)) t by
    simpa [Function.comp_def, Function.uncurry] using hd).deriv

private lemma continuous_deriv_time {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ deriv (u p.1) p.2) := by
  have heq : (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ deriv (u p.1) p.2) =
      fun p ↦ fderiv ℝ (Function.uncurry u) p (0, 1) := by
    ext ⟨x, t⟩; exact deriv_time_slice_eq_fderiv hu x t
  rw [heq]; exact (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma contDiff_uncurry_deriv_time {n : ℕ∞} {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hu : ContDiff ℝ (n + 1) (Function.uncurry u)) :
    ContDiff ℝ n (Function.uncurry fun x t ↦ deriv (u x) t) := by
  have heq : (Function.uncurry fun x t ↦ deriv (u x) t) =
      fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ fderiv ℝ (Function.uncurry u) p (0, 1) := by
    ext ⟨x, t⟩; exact deriv_time_slice_eq_fderiv (hu.of_le (by norm_num)) x t
  rw [heq]; exact (hu.fderiv_right (m := n) le_rfl).clm_apply contDiff_const

private lemma integrable_of_bounded_support (c : EuclideanSpace ℝ (Fin 3))
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : Continuous f) {M : ℝ}
    (hM : ∀ x, M ≤ ‖x - c‖ → f x = 0) : Integrable f volume := by
  refine hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c (max M 0 + 1)) ?_)
  intro x hx; rw [mem_closedBall, dist_eq_norm]; by_contra hnot
  exact hx (hM x (by linarith [le_max_left M 0]))

private lemma differentiable_time_slice {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (x : EuclideanSpace ℝ (Fin 3)) :
    Differentiable ℝ (u x) := fun t ↦
  ((hu.differentiable one_ne_zero (x, t)).hasFDerivAt.comp_hasDerivAt t
    (HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_id' t))).differentiableAt

/-- Local dominated-convergence integrability and time-derivative identity for the full-space
integral `t ↦ ∫ x, u x t`. -/
theorem hasDerivAt_fullSpaceIntegral_of_dominated
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u)) {t : ℝ}
    (hint : Integrable (fun x ↦ u x t) volume)
    (hbound : ∃ F : EuclideanSpace ℝ (Fin 3) → ℝ, Integrable F volume ∧
      ∃ ε > 0, ∀ τ ∈ Metric.ball t ε, ∀ x, ‖deriv (u x) τ‖ ≤ F x) :
    Integrable (fun x ↦ deriv (u x) t) volume ∧
      HasDerivAt (fun τ ↦ ∫ x, u x τ) (∫ x, deriv (u x) t) t ∧
      ∃ ε > 0, ∀ τ ∈ Metric.ball t ε, Integrable (fun x ↦ u x τ) volume := by
  obtain ⟨F, hF_int, ε, hε, hF⟩ := hbound
  have hdu_meas : AEStronglyMeasurable (fun x ↦ deriv (u x) t) volume :=
    ((continuous_deriv_time hu).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun τ x ↦ u x τ) (F' := fun τ x ↦ deriv (u x) τ) (bound := F)
    (ball_mem_nhds t hε)
    (Eventually.of_forall fun τ ↦ (continuous_space_slice hu τ).aestronglyMeasurable)
    hint hdu_meas (Eventually.of_forall fun x τ hτ ↦ hF τ hτ x) hF_int
    (Eventually.of_forall fun x τ _ ↦ (differentiable_time_slice hu x τ).hasDerivAt)
  refine ⟨hd.1, hd.2, ε, hε, fun τ hτ ↦ ?_⟩
  refine ((hF_int.mul_const ε).add hint.norm).mono'
    (continuous_space_slice hu τ).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  have hdiff : ‖u x τ - u x t‖ ≤ F x * ‖τ - t‖ :=
    (convex_ball t ε).norm_image_sub_le_of_norm_deriv_le
      (fun s _ ↦ differentiable_time_slice hu x s) (fun s hs ↦ hF s hs x)
      (mem_ball_self hε) hτ
  have hF0 : 0 ≤ F x := (norm_nonneg _).trans (hF t (mem_ball_self hε) x)
  have hmul : F x * ‖τ - t‖ ≤ F x * ε := mul_le_mul_of_nonneg_left (mem_ball.mp hτ).le hF0
  calc ‖u x τ‖ = ‖(u x τ - u x t) + u x t‖ := by rw [sub_add_cancel]
    _ ≤ ‖u x τ - u x t‖ + ‖u x t‖ := norm_add_le _ _
    _ ≤ F x * ε + ‖u x t‖ := by linarith

/-- Continuity of `t ↦ ∫ x, deriv (u x) t` under local integrable domination. -/
theorem continuousAt_fullSpaceIntegral_deriv_of_dominated
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u)) {t : ℝ}
    (hbound : ∃ F : EuclideanSpace ℝ (Fin 3) → ℝ, Integrable F volume ∧
      ∃ ε > 0, ∀ τ ∈ Metric.ball t ε, ∀ x, ‖deriv (u x) τ‖ ≤ F x) :
    ContinuousAt (fun τ ↦ ∫ x, deriv (u x) τ) t := by
  obtain ⟨F, hF_int, ε, hε, hF⟩ := hbound
  refine continuousAt_of_dominated (μ := volume)
    (Eventually.of_forall fun τ ↦
      ((continuous_deriv_time hu).comp
        (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    (eventually_of_mem (ball_mem_nhds t hε) fun τ hτ ↦ Eventually.of_forall fun x ↦ hF τ hτ x)
    hF_int (Eventually.of_forall fun x ↦
      ((continuous_deriv_time hu).comp (continuous_const.prodMk continuous_id)).continuousAt)

/-- `C¹` regularity of `t ↦ ∫ x, u x t` under integrability and local integrable domination of
`∂_t u`. -/
theorem contDiff_one_fullSpaceIntegral_of_dominated
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u))
    (hint : ∀ t, Integrable (fun x ↦ u x t) volume)
    (hbound : ∀ t₀, ∃ F : EuclideanSpace ℝ (Fin 3) → ℝ, Integrable F volume ∧
      ∃ ε > 0, ∀ t ∈ Metric.ball t₀ ε, ∀ x, ‖deriv (u x) t‖ ≤ F x) :
    ContDiff ℝ 1 (fun t : ℝ ↦ ∫ x, u x t) := by
  have hd : ∀ t, HasDerivAt (fun τ ↦ ∫ x, u x τ) (∫ x, deriv (u x) t) t := fun t ↦
    (hasDerivAt_fullSpaceIntegral_of_dominated hu (hint t) (hbound t)).2.1
  refine (contDiff_succ_iff_deriv (𝕜 := ℝ) (n := (0 : ℕ∞ω))
    (f := fun t : ℝ ↦ ∫ x, u x t)).mpr ⟨fun t ↦ (hd t).differentiableAt, fun h ↦ by simp at h, ?_⟩
  rw [contDiff_zero, show deriv (fun τ ↦ ∫ x, u x τ) = fun t ↦ ∫ x, deriv (u x) t from
    funext fun t ↦ (hd t).deriv]
  exact continuous_iff_continuousAt.mpr fun t ↦
    continuousAt_fullSpaceIntegral_deriv_of_dominated hu (hbound t)

/-- `C²` regularity of `t ↦ ∫ x, u x t` under integrability and local integrable domination of
`∂_t u` and `∂_{tt} u`. -/
theorem contDiff_two_fullSpaceIntegral_of_dominated
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hint : ∀ t, Integrable (fun x ↦ u x t) volume)
    (hbound₁ : ∀ t₀, ∃ F : EuclideanSpace ℝ (Fin 3) → ℝ, Integrable F volume ∧
      ∃ ε > 0, ∀ t ∈ Metric.ball t₀ ε, ∀ x, ‖deriv (u x) t‖ ≤ F x)
    (hbound₂ : ∀ t₀, ∃ F : EuclideanSpace ℝ (Fin 3) → ℝ, Integrable F volume ∧
      ∃ ε > 0, ∀ t ∈ Metric.ball t₀ ε, ∀ x, ‖deriv (deriv (u x)) t‖ ≤ F x) :
    ContDiff ℝ 2 (fun t : ℝ ↦ ∫ x, u x t) := by
  have hd : ∀ t, HasDerivAt (fun τ ↦ ∫ x, u x τ) (∫ x, deriv (u x) t) t := fun t ↦
    (hasDerivAt_fullSpaceIntegral_of_dominated (hu.of_le one_le_two) (hint t) (hbound₁ t)).2.1
  refine (contDiff_succ_iff_deriv (𝕜 := ℝ) (n := (1 : ℕ∞ω))
    (f := fun t : ℝ ↦ ∫ x, u x t)).mpr ⟨fun t ↦ (hd t).differentiableAt, fun h ↦ by simp at h, ?_⟩
  rw [show deriv (fun τ ↦ ∫ x, u x τ) = fun t ↦ ∫ x, deriv (u x) t from
    funext fun t ↦ (hd t).deriv]
  exact contDiff_one_fullSpaceIntegral_of_dominated (contDiff_uncurry_deriv_time hu)
    (fun t ↦ (hasDerivAt_fullSpaceIntegral_of_dominated (hu.of_le one_le_two)
      (hint t) (hbound₁ t)).1) hbound₂

/-! ### Radial and Time Derivatives of Spherical and Ball Integrals -/

/-- **Radial first derivative of a ball integral in `ℝ³`**: for continuous `f : ℝ³ → ℝ` and
`y > 0`, differentiating `ρ ↦ ∫_{B(c, ρ)} f(x) dx` at `y` yields `∫_{∂B(c, y)} f(s) dμHE[2](s)`. -/
theorem hasDerivAt_setIntegral_ball (c : EuclideanSpace ℝ (Fin 3))
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : Continuous f) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun ρ ↦ ∫ x in Metric.ball c ρ, f x) (∫ s in Metric.sphere c y, f s ∂μHE[2]) y := by
  let φ : ℝ → ℝ := fun r ↦
    r ^ 2 * ∫ w in Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, f (c + r • w) ∂μHE[2]
  have hφ_cont : Continuous φ := (continuous_pow 2).mul (continuous_unitSphere_integral c hf)
  have hftc : HasDerivAt (fun ρ ↦ ∫ r in (0 : ℝ)..ρ, φ r) (φ y) y :=
    intervalIntegral.integral_hasDerivAt_right (hφ_cont.intervalIntegrable 0 y)
      (hφ_cont.stronglyMeasurableAtFilter volume (𝓝 y)) hφ_cont.continuousAt
  have hev : (fun ρ ↦ ∫ r in (0 : ℝ)..ρ, φ r) =ᶠ[𝓝 y] fun ρ ↦ ∫ x in Metric.ball c ρ, f x :=
    eventually_of_mem (isOpen_Ioi.mem_nhds hy) fun ρ hρ ↦
      (setIntegral_ball_eq_intervalIntegral_unitSphere c hf hρ).symm
  have hφy : φ y = ∫ s in Metric.sphere c y, f s ∂μHE[2] := by
    symm; simpa [φ, smul_eq_mul] using
      TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one 2 c hy f
  rw [← hφy]; exact hftc.congr_of_eventuallyEq hev.symm

/-- **Radial derivative of a spherical surface integral in `ℝ³`**: for `f ∈ C¹(ℝ³)` and `y > 0`,
differentiating `ρ ↦ ∫_{∂B(c, ρ)} f(s) dμHE[2](s)` at `y` yields `(2 / y) ∫_{∂B(c, y)} f ds`
plus `∫_{∂B(c, y)} ⟪∇ f(s), η(s)⟫ dμHE[2](s)`. -/
theorem hasDerivAt_setIntegral_sphere (c : EuclideanSpace ℝ (Fin 3))
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiff ℝ 1 f) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun ρ ↦ ∫ s in Metric.sphere c ρ, f s ∂μHE[2])
      ((2 / y) * (∫ s in Metric.sphere c y, f s ∂μHE[2]) +
        ∫ s in Metric.sphere c y, ⟪∇ f s, sphereOutwardNormal c s⟫_ℝ ∂μHE[2]) y := by
  let S₁ : Set (EuclideanSpace ℝ (Fin 3)) := Metric.sphere 0 1
  let g : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun ρ w ↦ f (c + ρ • w)
  have hψ : ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ c + p.1 • p.2) :=
    contDiff_const.add (contDiff_fst.smul contDiff_snd)
  have hI₀ := hasDerivAt_parametric_setIntegral (μ := μHE[2]) (isCompact_sphere 0 1)
    isClosed_sphere.measurableSet subset_rfl (measure_sphere_lt_top 0 zero_lt_one) g
    (hf.comp hψ) y
  have hI_eq : ∫ w in S₁, deriv (fun ρ ↦ g ρ w) y ∂μHE[2] =
      ∫ w in S₁, ⟪∇ f (c + y • w), w⟫_ℝ ∂μHE[2] := by
    refine setIntegral_congr_fun isClosed_sphere.measurableSet fun w _ ↦ ?_
    have hray : HasDerivAt (fun ρ : ℝ ↦ c + ρ • w) w y := by
      simpa using ((hasDerivAt_id y).smul_const w).const_add c
    have hdf : HasFDerivAt f (toDual ℝ (EuclideanSpace ℝ (Fin 3)) (∇ f (c + y • w)))
        (c + y • w) :=
      hasGradientAt_iff_hasFDerivAt.mp (hf.differentiable one_ne_zero (c + y • w)).hasGradientAt
    simpa [g, Function.comp_def, toDual_apply_apply] using (hdf.comp_hasDerivAt y hray).deriv
  rw [hI_eq] at hI₀
  have hpow : HasDerivAt (fun ρ : ℝ ↦ ρ ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
  have hprod : HasDerivAt (fun ρ : ℝ ↦ ρ ^ 2 * ∫ w in S₁, g ρ w ∂μHE[2])
      ((2 * y) * (∫ w in S₁, g y w ∂μHE[2]) +
        y ^ 2 * ∫ w in S₁, ⟪∇ f (c + y • w), w⟫_ℝ ∂μHE[2]) y := hpow.mul hI₀
  have hev : (fun ρ : ℝ ↦ ρ ^ 2 * ∫ w in S₁, g ρ w ∂μHE[2]) =ᶠ[𝓝 y]
      fun ρ ↦ ∫ s in Metric.sphere c ρ, f s ∂μHE[2] :=
    eventually_of_mem (isOpen_Ioi.mem_nhds hy) fun ρ hρ ↦ by
      symm; simpa [g, S₁, smul_eq_mul] using
        TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one 2 c hρ f
  have hterm1 : (2 * y) * (∫ w in S₁, g y w ∂μHE[2]) =
      (2 / y) * ∫ s in Metric.sphere c y, f s ∂μHE[2] := by
    have h1 := TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one 2 c hy f
    simp only [smul_eq_mul] at h1; rw [h1]; have hy' : y ≠ 0 := hy.ne'; field_simp; rfl
  have hterm2 : y ^ 2 * (∫ w in S₁, ⟪∇ f (c + y • w), w⟫_ℝ ∂μHE[2]) =
      ∫ s in Metric.sphere c y, ⟪∇ f s, sphereOutwardNormal c s⟫_ℝ ∂μHE[2] := by
    have h2 := TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one 2 c hy
      (fun s ↦ ⟪∇ f s, sphereOutwardNormal c s⟫_ℝ)
    simp only [smul_eq_mul] at h2; rw [h2]; congr 1
    exact setIntegral_congr_fun isClosed_sphere.measurableSet fun w hw ↦ by
      rw [sphereOutwardNormal_add_smul c hy hw]
  rw [← hterm1, ← hterm2]; exact hprod.congr_of_eventuallyEq hev.symm

/-- **Time derivative under a ball integral in `ℝ³`**: for `u ∈ C¹(ℝ³ × ℝ)` and `y, t ∈ ℝ`,
differentiating `τ ↦ ∫_{B(c, y)} u(x, τ) dx` at `t` yields `∫_{B(c, y)} ∂_t u(x, t) dx`. -/
theorem hasDerivAt_time_setIntegral_ball (c : EuclideanSpace ℝ (Fin 3))
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u)) (y t : ℝ) :
    HasDerivAt (fun τ ↦ ∫ x in Metric.ball c y, u x τ)
      (∫ x in Metric.ball c y, deriv (u x) t) t := by
  rcases le_or_gt y 0 with hy | hy
  · simp_rw [Metric.ball_eq_empty.mpr hy, setIntegral_empty]; exact hasDerivAt_const t 0
  · exact hasDerivAt_parametric_setIntegral (isCompact_closedBall c y) measurableSet_ball
      ball_subset_closedBall measure_closedBall_lt_top (fun τ x ↦ u x τ)
      (contDiff_swap_uncurry hu) t

/-- **Time derivative under a spherical surface integral in `ℝ³`**: for `u ∈ C¹(ℝ³ × ℝ)`, `y > 0`,
and `t ∈ ℝ`, differentiating `τ ↦ ∫_{∂B(c, y)} u(s, τ) dμHE[2](s)` at `t` yields
`∫_{∂B(c, y)} ∂_t u(s, t) dμHE[2](s)`. -/
theorem hasDerivAt_time_setIntegral_sphere (c : EuclideanSpace ℝ (Fin 3))
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u))
    {y : ℝ} (hy : 0 < y) (t : ℝ) :
    HasDerivAt (fun τ ↦ ∫ s in Metric.sphere c y, u s τ ∂μHE[2])
      (∫ s in Metric.sphere c y, deriv (u s) t ∂μHE[2]) t :=
  hasDerivAt_parametric_setIntegral (isCompact_sphere c y) isClosed_sphere.measurableSet
    subset_rfl (measure_sphere_lt_top c hy) (fun τ s ↦ u s τ) (contDiff_swap_uncurry hu) t

/-! ### Joint `C²` Regularity and Partial Derivative API on `(0, ∞) × ℝ` -/

/-- **Joint `C^n` regularity of `ballSpaceTimeIntegral` on `(0, ∞) × ℝ`**: whenever
`Function.uncurry u` is `C^n` on `ℝ³ × ℝ`, `ballSpaceTimeIntegral c u` is `C^n` on
`Set.Ioi 0 ×ˢ Set.univ`. -/
theorem contDiffOn_ballSpaceTimeIntegral {n : ℕ∞} (c : EuclideanSpace ℝ (Fin 3))
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} (hu : ContDiff ℝ n (Function.uncurry u)) :
    ContDiffOn ℝ n (ballSpaceTimeIntegral c u) (Set.Ioi 0 ×ˢ Set.univ) := by
  let S₁ : Set (EuclideanSpace ℝ (Fin 3)) := Metric.sphere 0 1
  let f₁ : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 3) → ℝ := fun p w ↦ u (c + p.1 • w) p.2
  have hψ₁ : ContDiff ℝ n (fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) ↦ (c + q.1.1 • q.2, q.1.2)) :=
    (contDiff_const.add ((contDiff_fst.comp contDiff_fst).smul contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_fst)
  have hf₁ : ContDiff ℝ n (Function.uncurry f₁) := hu.comp hψ₁
  have hI₁ : ContDiff ℝ n (fun p : ℝ × ℝ ↦ ∫ w in S₁, f₁ p w ∂μHE[2]) :=
    hf₁.parametric_integral (isCompact_sphere 0 1) subset_rfl
      (measure_sphere_lt_top 0 zero_lt_one).ne
  let φ : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 * ∫ w in S₁, f₁ p w ∂μHE[2]
  have hφ : ContDiff ℝ n φ := (contDiff_fst.pow 2).mul hI₁
  let f₂ : (ℝ × ℝ) → ℝ → ℝ := fun p z ↦ φ (p.1 * z, p.2)
  have hψ₂ : ContDiff ℝ n (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1 * q.2, q.1.2)) :=
    ((contDiff_fst.comp contDiff_fst).mul contDiff_snd).prodMk (contDiff_snd.comp contDiff_fst)
  have hf₂ : ContDiff ℝ n (Function.uncurry f₂) := hφ.comp hψ₂
  have hI₂ : ContDiff ℝ n (fun p : ℝ × ℝ ↦ ∫ z in Set.Ioc (0 : ℝ) 1, f₂ p z) :=
    hf₂.parametric_integral isCompact_Icc Ioc_subset_Icc_self measure_Ioc_lt_top.ne
  refine (contDiff_fst.mul hI₂).contDiffOn.congr fun ⟨y, t⟩ hp ↦ ?_
  rw [ballSpaceTimeIntegral_apply,
    setIntegral_ball_eq_intervalIntegral_unitSphere c (continuous_space_slice hu t) hp.1]
  have hscale := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
    (f := fun r ↦ φ (r, t)) y
  simp only [mul_zero, mul_one, smul_eq_mul, intervalIntegral.integral_of_le zero_le_one] at hscale
  exact hscale.symm

/-- First partial derivative `∂_y g(y, t)` of `ballSpaceTimeIntegral` for `y > 0`. -/
theorem deriv_fst_ballSpaceTimeIntegral (c : EuclideanSpace ℝ (Fin 3))
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} (t : ℝ) (hu : Continuous (fun x ↦ u x t))
    {y : ℝ} (hy : 0 < y) :
    deriv (fun ρ ↦ ballSpaceTimeIntegral c u (ρ, t)) y = ∫ s in Metric.sphere c y, u s t ∂μHE[2] :=
  (hasDerivAt_setIntegral_ball c hu hy).deriv

/-- Second partial derivative `∂_t g(y, t)` of `ballSpaceTimeIntegral`. -/
theorem deriv_snd_ballSpaceTimeIntegral (c : EuclideanSpace ℝ (Fin 3))
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u)) (y t : ℝ) :
    deriv (fun τ ↦ ballSpaceTimeIntegral c u (y, τ)) t = ∫ x in Metric.ball c y, deriv (u x) t :=
  (hasDerivAt_time_setIntegral_ball c hu y t).deriv

/-- Iterated radial partial derivative `∂_{yy} g(y, t)` of `ballSpaceTimeIntegral` for `y > 0`. -/
theorem iterated_deriv_fst_ballSpaceTimeIntegral (c : EuclideanSpace ℝ (Fin 3))
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} (t : ℝ) (hu : ContDiff ℝ 1 (fun x ↦ u x t))
    {y : ℝ} (hy : 0 < y) :
    deriv (fun ρ ↦ deriv (fun ρ' ↦ ballSpaceTimeIntegral c u (ρ', t)) ρ) y =
      (2 / y) * (∫ s in Metric.sphere c y, u s t ∂μHE[2]) +
        ∫ s in Metric.sphere c y, ⟪∇ (fun x ↦ u x t) s, sphereOutwardNormal c s⟫_ℝ ∂μHE[2] := by
  have hev : (fun ρ ↦ deriv (fun ρ' ↦ ballSpaceTimeIntegral c u (ρ', t)) ρ) =ᶠ[𝓝 y]
      fun ρ ↦ ∫ s in Metric.sphere c ρ, u s t ∂μHE[2] :=
    eventually_of_mem (isOpen_Ioi.mem_nhds hy) fun ρ hρ ↦
      deriv_fst_ballSpaceTimeIntegral c t hu.continuous hρ
  exact ((hasDerivAt_setIntegral_sphere c hu hy).congr_of_eventuallyEq hev).deriv

/-- Iterated time partial derivative `∂_{tt} g(y, t)` of `ballSpaceTimeIntegral`. -/
theorem iterated_deriv_snd_ballSpaceTimeIntegral (c : EuclideanSpace ℝ (Fin 3))
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u)) (y t : ℝ) :
    deriv (fun τ ↦ deriv (fun τ' ↦ ballSpaceTimeIntegral c u (y, τ')) τ) t =
      ∫ x in Metric.ball c y, deriv (deriv (u x)) t := by
  have heq : (fun τ ↦ deriv (fun τ' ↦ ballSpaceTimeIntegral c u (y, τ')) τ) =
      fun τ ↦ ∫ x in Metric.ball c y, deriv (u x) τ := by
    ext τ; exact deriv_snd_ballSpaceTimeIntegral c (hu.of_le one_le_two) y τ
  rw [heq]
  exact (hasDerivAt_time_setIntegral_ball c (contDiff_uncurry_deriv_time (n := 1) hu) y t).deriv

/-- Mixed partial derivative `∂_t ∂_y g(y, t)` of `ballSpaceTimeIntegral` for `y > 0`. -/
theorem mixed_deriv_ballSpaceTimeIntegral (c : EuclideanSpace ℝ (Fin 3))
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u))
    {y : ℝ} (hy : 0 < y) (t : ℝ) :
    deriv (fun τ ↦ deriv (fun ρ ↦ ballSpaceTimeIntegral c u (ρ, τ)) y) t =
      ∫ s in Metric.sphere c y, deriv (u s) t ∂μHE[2] := by
  have heq : (fun τ ↦ deriv (fun ρ ↦ ballSpaceTimeIntegral c u (ρ, τ)) y) =
      fun τ ↦ ∫ s in Metric.sphere c y, u s τ ∂μHE[2] := by
    ext τ; exact deriv_fst_ballSpaceTimeIntegral c τ (continuous_space_slice hu τ) hy
  rw [heq]; exact (hasDerivAt_time_setIntegral_sphere c hu hy t).deriv

/-- Under uniform spatial support bounds around `c`, `exteriorSpaceTimeIntegral` decomposes as
`(∫ x, u x t) - ballSpaceTimeIntegral c u (y, t)`. -/
theorem exteriorSpaceTimeIntegral_eq_sub_of_bounded_support
    (c : EuclideanSpace ℝ (Fin 3)) {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} (y t : ℝ)
    (hu : Continuous (fun x ↦ u x t)) (hsupp : ∃ M, ∀ x t, M ≤ ‖x - c‖ → u x t = 0) :
    exteriorSpaceTimeIntegral c u (y, t) = (∫ x, u x t) - ballSpaceTimeIntegral c u (y, t) := by
  obtain ⟨M, hM⟩ := hsupp
  exact exteriorSpaceTimeIntegral_eq_sub_ballSpaceTimeIntegral c y t
    (integrable_of_bounded_support c hu fun x hx ↦ hM x t hx)

/-- **Joint `C^n` regularity of `exteriorSpaceTimeIntegral` on `(0, ∞) × ℝ`**: whenever
`Function.uncurry u` is `C^n`, each spatial slice `u(·, t)` is integrable, and
`t ↦ ∫ x, u x t dx` is `C^n`, `exteriorSpaceTimeIntegral c u` is `C^n` on
`Set.Ioi 0 ×ˢ Set.univ`. -/
theorem contDiffOn_exteriorSpaceTimeIntegral {n : ℕ∞} (c : EuclideanSpace ℝ (Fin 3))
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} (hu : ContDiff ℝ n (Function.uncurry u))
    (hint : ∀ t, Integrable (fun x ↦ u x t) volume)
    (htot : ContDiff ℝ n (fun t : ℝ ↦ ∫ x, u x t)) :
    ContDiffOn ℝ n (exteriorSpaceTimeIntegral c u) (Set.Ioi 0 ×ˢ Set.univ) := by
  have htot' : ContDiff ℝ n (fun p : ℝ × ℝ ↦ ∫ x, u x p.2) := htot.comp contDiff_snd
  refine (htot'.contDiffOn.sub (contDiffOn_ballSpaceTimeIntegral c hu)).congr fun ⟨y, t⟩ _ ↦ ?_
  exact exteriorSpaceTimeIntegral_eq_sub_ballSpaceTimeIntegral c y t (hint t)

/-- First partial derivative `∂_y g_ext(y, t)` of `exteriorSpaceTimeIntegral` for `y > 0`. -/
theorem deriv_fst_exteriorSpaceTimeIntegral (c : EuclideanSpace ℝ (Fin 3))
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} (t : ℝ) (hu : Continuous (fun x ↦ u x t))
    (hint : Integrable (fun x ↦ u x t) volume) {y : ℝ} (hy : 0 < y) :
    deriv (fun ρ ↦ exteriorSpaceTimeIntegral c u (ρ, t)) y =
      -∫ s in Metric.sphere c y, u s t ∂μHE[2] := by
  have heq : (fun ρ ↦ exteriorSpaceTimeIntegral c u (ρ, t)) =
      (fun _ ↦ ∫ x, u x t) - fun ρ ↦ ∫ x in Metric.ball c ρ, u x t := by
    ext ρ; exact exteriorSpaceTimeIntegral_eq_sub_ballSpaceTimeIntegral c ρ t hint
  rw [heq, ((hasDerivAt_const y (∫ x, u x t)).sub (hasDerivAt_setIntegral_ball c hu hy)).deriv,
    zero_sub]

/-- Second partial derivative `∂_t g_ext(y, t)` of `exteriorSpaceTimeIntegral` under integrability
and local integrable domination of `∂_t u`. -/
theorem deriv_snd_exteriorSpaceTimeIntegral (c : EuclideanSpace ℝ (Fin 3))
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u)) (y t : ℝ)
    (hint : Integrable (fun x ↦ u x t) volume)
    (hbound : ∃ F : EuclideanSpace ℝ (Fin 3) → ℝ, Integrable F volume ∧
      ∃ ε > 0, ∀ τ ∈ Metric.ball t ε, ∀ x, ‖deriv (u x) τ‖ ≤ F x) :
    deriv (fun τ ↦ exteriorSpaceTimeIntegral c u (y, τ)) t =
      ∫ x in (Metric.ball c y)ᶜ, deriv (u x) t := by
  obtain ⟨hint_du, htot_deriv, ε, hε, hint_nhds⟩ :=
    hasDerivAt_fullSpaceIntegral_of_dominated hu hint hbound
  have hev : (fun τ ↦ exteriorSpaceTimeIntegral c u (y, τ)) =ᶠ[𝓝 t]
      (fun τ ↦ (∫ x, u x τ) - ∫ x in Metric.ball c y, u x τ) :=
    eventually_of_mem (ball_mem_nhds t hε) fun τ hτ ↦
      exteriorSpaceTimeIntegral_eq_sub_ballSpaceTimeIntegral c y τ (hint_nhds τ hτ)
  rw [((htot_deriv.sub (hasDerivAt_time_setIntegral_ball c hu y t)).congr_of_eventuallyEq
    hev).deriv, ← integral_add_compl measurableSet_ball hint_du, add_sub_cancel_left]

/-- Iterated radial partial derivative `∂_{yy} g_ext(y, t)` for `y > 0`. -/
theorem iterated_deriv_fst_exteriorSpaceTimeIntegral (c : EuclideanSpace ℝ (Fin 3))
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} (t : ℝ) (hu : ContDiff ℝ 1 (fun x ↦ u x t))
    (hint : Integrable (fun x ↦ u x t) volume) {y : ℝ} (hy : 0 < y) :
    deriv (fun ρ ↦ deriv (fun ρ' ↦ exteriorSpaceTimeIntegral c u (ρ', t)) ρ) y =
      -((2 / y) * (∫ s in Metric.sphere c y, u s t ∂μHE[2]) +
        ∫ s in Metric.sphere c y, ⟪∇ (fun x ↦ u x t) s, sphereOutwardNormal c s⟫_ℝ ∂μHE[2]) := by
  have hev : (fun ρ ↦ deriv (fun ρ' ↦ exteriorSpaceTimeIntegral c u (ρ', t)) ρ) =ᶠ[𝓝 y]
      fun ρ ↦ -∫ s in Metric.sphere c ρ, u s t ∂μHE[2] :=
    eventually_of_mem (isOpen_Ioi.mem_nhds hy) fun ρ hρ ↦
      deriv_fst_exteriorSpaceTimeIntegral c t hu.continuous hint hρ
  exact ((hasDerivAt_setIntegral_sphere c hu hy).neg.congr_of_eventuallyEq hev).deriv

/-- Iterated time partial derivative `∂_{tt} g_ext(y, t)` of `exteriorSpaceTimeIntegral` under
integrability and local integrable domination of `∂_t u` and `∂_{tt} u`. -/
theorem iterated_deriv_snd_exteriorSpaceTimeIntegral (c : EuclideanSpace ℝ (Fin 3))
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u)) (y t : ℝ)
    (hint : Integrable (fun x ↦ u x t) volume)
    (hbound₁ : ∃ F : EuclideanSpace ℝ (Fin 3) → ℝ, Integrable F volume ∧
      ∃ ε > 0, ∀ τ ∈ Metric.ball t ε, ∀ x, ‖deriv (u x) τ‖ ≤ F x)
    (hbound₂ : ∃ F : EuclideanSpace ℝ (Fin 3) → ℝ, Integrable F volume ∧
      ∃ ε > 0, ∀ τ ∈ Metric.ball t ε, ∀ x, ‖deriv (deriv (u x)) τ‖ ≤ F x) :
    deriv (fun τ ↦ deriv (fun τ' ↦ exteriorSpaceTimeIntegral c u (y, τ')) τ) t =
      ∫ x in (Metric.ball c y)ᶜ, deriv (deriv (u x)) t := by
  obtain ⟨F₁, hF₁_int, ε₁, hε₁, hF₁⟩ := hbound₁
  obtain ⟨hint_du, _, ε₀, hε₀, hint_nhds⟩ :=
    hasDerivAt_fullSpaceIntegral_of_dominated (hu.of_le one_le_two) hint ⟨F₁, hF₁_int, ε₁, hε₁, hF₁⟩
  have hev : (fun τ ↦ deriv (fun τ' ↦ exteriorSpaceTimeIntegral c u (y, τ')) τ) =ᶠ[𝓝 t]
      fun τ ↦ exteriorSpaceTimeIntegral c (fun x s ↦ deriv (u x) s) (y, τ) := by
    refine eventually_of_mem (inter_mem (ball_mem_nhds t hε₀) (ball_mem_nhds t hε₁)) ?_
    intro τ ⟨hτ₀, hτ₁⟩
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hτ₁)
    exact deriv_snd_exteriorSpaceTimeIntegral c (hu.of_le one_le_two) y τ (hint_nhds τ hτ₀)
      ⟨F₁, hF₁_int, δ, hδ, fun s hs x ↦ hF₁ s (hδ_sub hs) x⟩
  rw [hev.deriv_eq]
  exact deriv_snd_exteriorSpaceTimeIntegral c (contDiff_uncurry_deriv_time (n := 1) hu) y t
    hint_du hbound₂

/-- Mixed partial derivative `∂_t ∂_y g_ext(y, t)` of `exteriorSpaceTimeIntegral` for `y > 0`. -/
theorem mixed_deriv_exteriorSpaceTimeIntegral (c : EuclideanSpace ℝ (Fin 3))
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u))
    {y : ℝ} (hy : 0 < y) (t : ℝ) (hint : ∀ᶠ τ in 𝓝 t, Integrable (fun x ↦ u x τ) volume) :
    deriv (fun τ ↦ deriv (fun ρ ↦ exteriorSpaceTimeIntegral c u (ρ, τ)) y) t =
      -∫ s in Metric.sphere c y, deriv (u s) t ∂μHE[2] := by
  have hev : (fun τ ↦ deriv (fun ρ ↦ exteriorSpaceTimeIntegral c u (ρ, τ)) y) =ᶠ[𝓝 t]
      fun τ ↦ -∫ s in Metric.sphere c y, u s τ ∂μHE[2] :=
    hint.mono fun τ hτ ↦
      deriv_fst_exteriorSpaceTimeIntegral c τ (continuous_space_slice hu τ) hτ hy
  exact ((hasDerivAt_time_setIntegral_sphere c hu hy t).neg.congr_of_eventuallyEq hev).deriv

/-! ### Deterministic Moving-Ball and Moving-Exterior Reynolds Transport -/

private lemma hasDerivAt_bivariate_comp {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F (Set.Ioi 0 ×ˢ Set.univ)) {R : ℝ → ℝ} {Rdot t : ℝ}
    (hRt : 0 < R t) (hR : HasDerivAt R Rdot t) :
    HasDerivAt (fun τ ↦ F (R τ, τ))
      (deriv (fun τ ↦ F (R t, τ)) t + Rdot * deriv (fun ρ ↦ F (ρ, t)) (R t)) t := by
  have hopen : IsOpen (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have hmem : (R t, t) ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ) := ⟨Set.mem_Ioi.mpr hRt, trivial⟩
  have hFd : DifferentiableAt ℝ F (R t, t) :=
    (hF.contDiffAt (hopen.mem_nhds hmem)).differentiableAt one_ne_zero
  have hd1 : HasDerivAt (fun ρ ↦ F (ρ, t)) (fderiv ℝ F (R t, t) (1, 0)) (R t) := by
    simpa [Function.comp_def] using hFd.hasFDerivAt.comp_hasDerivAt (R t)
      (HasDerivAt.prodMk (hasDerivAt_id' (R t)) (hasDerivAt_const (R t) t))
  have hd2 : HasDerivAt (fun τ ↦ F (R t, τ)) (fderiv ℝ F (R t, t) (0, 1)) t := by
    simpa [Function.comp_def] using hFd.hasFDerivAt.comp_hasDerivAt t
      (HasDerivAt.prodMk (hasDerivAt_const t (R t)) (hasDerivAt_id' t))
  have hcomp : HasDerivAt (fun τ ↦ F (R τ, τ)) (fderiv ℝ F (R t, t) (Rdot, 1)) t := by
    simpa [Function.comp_def] using HasFDerivAt.comp_hasDerivAt (f := fun τ ↦ (R τ, τ)) t
      hFd.hasFDerivAt (HasDerivAt.prodMk hR (hasDerivAt_id' t))
  have hsplit : (Rdot, (1 : ℝ)) = (0, 1) + Rdot • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
  rwa [hsplit, map_add, map_smul, smul_eq_mul, ← hd1.deriv, ← hd2.deriv] at hcomp

/-- **Deterministic moving-ball Reynolds transport theorem**: for `R(t) > 0`, `R'(t) = Rdot`,
and `u ∈ C¹(ℝ³ × ℝ)`, differentiating `τ ↦ ∫_{B(c, R(τ))} u(x, τ) dx` at `t` yields
`(∫_{B(c, R(t))} ∂_t u(x, t) dx) + Rdot * ∫_{∂B(c, R(t))} u(s, t) dμHE[2](s)`. -/
theorem hasDerivAt_moving_ball_integral (c : EuclideanSpace ℝ (Fin 3))
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u))
    {R : ℝ → ℝ} {Rdot t : ℝ} (hRt : 0 < R t) (hR : HasDerivAt R Rdot t) :
    HasDerivAt (fun τ ↦ ∫ x in Metric.ball c (R τ), u x τ)
      ((∫ x in Metric.ball c (R t), deriv (u x) t) +
        Rdot * ∫ s in Metric.sphere c (R t), u s t ∂μHE[2]) t := by
  have hcomp := hasDerivAt_bivariate_comp (contDiffOn_ballSpaceTimeIntegral c hu) hRt hR
  rw [deriv_snd_ballSpaceTimeIntegral c hu (R t) t,
    deriv_fst_ballSpaceTimeIntegral c t (continuous_space_slice hu t) hRt] at hcomp
  simpa only [ballSpaceTimeIntegral_apply] using hcomp

/-- **Deterministic moving-exterior Reynolds transport theorem**: for `R(t) > 0`, `R'(t) = Rdot`,
`u ∈ C¹(ℝ³ × ℝ)`, `u(·, t) ∈ L¹(ℝ³)`, and locally integrable domination of `∂_t u` near `t`,
differentiating `τ ↦ ∫_{ℝ³ \ B(c, R(τ))} u(x, τ) dx` at `t` yields
`(∫_{ℝ³ \ B(c, R(t))} ∂_t u(x, t) dx) - Rdot * ∫_{∂B(c, R(t))} u(s, t) dμHE[2](s)`. -/
theorem hasDerivAt_moving_exterior_integral (c : EuclideanSpace ℝ (Fin 3))
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u))
    {R : ℝ → ℝ} {Rdot t : ℝ} (hRt : 0 < R t) (hR : HasDerivAt R Rdot t)
    (hint : Integrable (fun x ↦ u x t) volume)
    (hbound : ∃ F : EuclideanSpace ℝ (Fin 3) → ℝ, Integrable F volume ∧
      ∃ ε > 0, ∀ τ ∈ Metric.ball t ε, ∀ x, ‖deriv (u x) τ‖ ≤ F x) :
    HasDerivAt (fun τ ↦ ∫ x in (Metric.ball c (R τ))ᶜ, u x τ)
      ((∫ x in (Metric.ball c (R t))ᶜ, deriv (u x) t) -
        Rdot * ∫ s in Metric.sphere c (R t), u s t ∂μHE[2]) t := by
  obtain ⟨hint_du, htot_deriv, ε, hε, hint_nhds⟩ :=
    hasDerivAt_fullSpaceIntegral_of_dominated hu hint hbound
  have hball := hasDerivAt_moving_ball_integral c hu hRt hR
  have hsub := htot_deriv.sub hball
  have hev : (fun τ ↦ (∫ x, u x τ) - ∫ x in Metric.ball c (R τ), u x τ) =ᶠ[𝓝 t]
      fun τ ↦ ∫ x in (Metric.ball c (R τ))ᶜ, u x τ :=
    eventually_of_mem (ball_mem_nhds t hε) fun τ hτ ↦
      (exteriorSpaceTimeIntegral_eq_sub_ballSpaceTimeIntegral c (R τ) τ (hint_nhds τ hτ)).symm
  have hrhs : (∫ x, deriv (u x) t) -
      ((∫ x in Metric.ball c (R t), deriv (u x) t) +
        Rdot * ∫ s in Metric.sphere c (R t), u s t ∂μHE[2]) =
      (∫ x in (Metric.ball c (R t))ᶜ, deriv (u x) t) -
        Rdot * ∫ s in Metric.sphere c (R t), u s t ∂μHE[2] := by
    rw [← integral_add_compl (s := Metric.ball c (R t)) measurableSet_ball hint_du]; ring
  exact hrhs ▸ hsub.congr_of_eventuallyEq hev.symm

/-! ### Multi-Sphere Exterior Laplacian Divergence Flux and Singular-Center Benchmark -/

private lemma fderivDivergence_gradient_eq_laplacian
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg : ContDiff ℝ 2 g) (x : EuclideanSpace ℝ (Fin 3)) :
    fderivDivergence (∇ g) x = Δ g x := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hg1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (hg1.differentiable one_ne_zero x),
    fderivDivergence_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hb : b j = EuclideanSpace.single j 1 := EuclideanSpace.basisFun_apply (Fin 3) ℝ j
  have hcoord : (fun y : EuclideanSpace ℝ (Fin 3) ↦ ∇ g y j) = fun y ↦ fderiv ℝ g y (b j) := by
    ext y; rw [hb, ← inner_gradient_left, EuclideanSpace.inner_single_right]; simp
  rw [hcoord, hb]

private lemma integral_laplacian_ball_eq_sphere {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : ContDiff ℝ 2 g) (c : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 < R) :
    ∫ x in Metric.ball c R, Δ g x =
      ∫ s in Metric.sphere c R, ⟪∇ g s, sphereOutwardNormal c s⟫_ℝ ∂μHE[2] := by
  have hg_grad : ContDiff ℝ 1 (∇ g) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.contDiff.comp
      (hg.fderiv_right (by norm_num))
  have hgg := ((isGaussGreenBoundaryDomain_iff.mp
    (isGaussGreenBoundaryDomain_ball3 c hR)).2.2.2.2.2.2.2 (∇ g) hg_grad).2.2
  rw [ballGaussGreenBundle3_boundaryMeasure, Measure.restrict_restrict_of_subset subset_rfl,
    frontier_ball c hR.ne', ballGaussGreenBundle3_outwardNormal] at hgg
  rw [← setIntegral_congr_fun measurableSet_ball fun x _ ↦
    fderivDivergence_gradient_eq_laplacian hg x, hgg]
  exact setIntegral_congr_fun isClosed_sphere.measurableSet fun _ _ ↦ by
    rw [sphereOutwardNormal_def]

/-- **Multi-sphere exterior Laplacian Green/divergence identity**: for pairwise disjoint closed
balls `B̄(xc_i, R_i)` (`R_i > 0`) in `ℝ³` and a field `v` that is `C²` on an open neighborhood `W`
of `(solidPhase xc R)ᶜ` with `Δ v` integrable on `(solidPhase xc R)ᶜ` and vanishing far-field
spherical flux `∫_{∂B(0, L)} ⟪∇ v, η⟫ ds → 0` as `L → ∞`, the exterior integral of `Δ v` equals
minus the sum of outward normal gradient fluxes across `∂B(xc_i, R_i)`. -/
theorem integral_laplacian_compl_solidPhase {I : ℕ}
    (xc : Fin I → EuclideanSpace ℝ (Fin 3)) (R : Fin I → ℝ) (hR : ∀ i, 0 < R i)
    (hdisj : Pairwise fun i j ↦
      Disjoint (Metric.closedBall (xc i) (R i)) (Metric.closedBall (xc j) (R j)))
    {W : Set (EuclideanSpace ℝ (Fin 3))} (hW : IsOpen W) (hsub : (solidPhase xc R)ᶜ ⊆ W)
    {v : EuclideanSpace ℝ (Fin 3) → ℝ} (hv : ContDiffOn ℝ 2 v W)
    (hΔ : IntegrableOn (Δ v) (solidPhase xc R)ᶜ volume)
    (hfar : Tendsto (fun L : ℝ ↦
      ∫ s in Metric.sphere 0 L, ⟪∇ v s, sphereOutwardNormal 0 s⟫_ℝ ∂μHE[2]) atTop (𝓝 0)) :
    ∫ x in (solidPhase xc R)ᶜ, Δ v x = -∑ i : Fin I,
      ∫ s in Metric.sphere (xc i) (R i), ⟪∇ v s, sphereOutwardNormal (xc i) s⟫_ℝ ∂μHE[2] := by
  let M₀ : ℝ := 1 + ∑ i : Fin I, (‖xc i‖ + R i)
  have hM₀_pos : 0 < M₀ := by
    have : 0 ≤ ∑ i : Fin I, (‖xc i‖ + R i) :=
      Finset.sum_nonneg fun i _ ↦ by linarith [norm_nonneg (xc i), hR i]
    linarith
  have hclosed_sub : ∀ i : Fin I, Metric.closedBall (xc i) (R i) ⊆ Metric.ball 0 M₀ :=
    fun i x hx ↦ by
      rw [mem_ball, dist_zero_right]
      have hxi : ‖x - xc i‖ ≤ R i := by simpa [mem_closedBall, dist_eq_norm] using hx
      have hle : ‖xc i‖ + R i ≤ ∑ j : Fin I, (‖xc j‖ + R j) :=
        Finset.single_le_sum (fun j _ ↦ add_nonneg (norm_nonneg _) (hR j).le)
          (Finset.mem_univ i)
      calc ‖x‖ = ‖(x - xc i) + xc i‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - xc i‖ + ‖xc i‖ := norm_add_le _ _
        _ < M₀ := by linarith
  have hsolid_sub : solidPhase xc R ⊆ Metric.ball 0 M₀ := by
    intro x hx; obtain ⟨i, hi⟩ := mem_solidPhase_iff.mp hx
    exact hclosed_sub i (ball_subset_closedBall hi)
  have hWc_sub : Wᶜ ⊆ solidPhase xc R := fun x hx ↦ by_contra fun hmem ↦ hx (hsub hmem)
  have hWc_compact : IsCompact Wᶜ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) M₀).of_isClosed_subset
      hW.isClosed_compl (hWc_sub.trans (hsolid_sub.trans ball_subset_closedBall))
  obtain ⟨η, hη_cd, -, hη_one, -, hη_ts⟩ :=
    hWc_compact.exists_contDiff_cutoff_eventuallyEq_one (isOpen_solidPhase xc R) hWc_sub
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ (1 - η y) * v y
  have hg_cd : ContDiff ℝ 2 g := contDiff_iff_contDiffAt.mpr fun y ↦ by
    by_cases hy : y ∈ W
    · exact ((contDiff_const.sub hη_cd).of_le (by simp)).contDiffAt.mul
        (hv.contDiffAt (hW.mem_nhds hy))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hη_one y hy] with z hz; simp [g, hz]
  have hev_compl : ∀ x ∈ (solidPhase xc R)ᶜ, g =ᶠ[𝓝 x] v := fun x hx ↦ by
    have hx_ts : x ∈ (tsupport η)ᶜ := fun hmem ↦ hx (hη_ts hmem)
    filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hx_ts] with y hy
    simp [g, image_eq_zero_of_notMem_tsupport hy]
  have hΔ_eq : EqOn (Δ g) (Δ v) (solidPhase xc R)ᶜ := fun x hx ↦ by
    have hf1 : fderiv ℝ g =ᶠ[𝓝 x] fderiv ℝ v :=
      (hev_compl x hx).eventually_nhds.mono fun _ hy ↦ Filter.EventuallyEq.fderiv_eq hy
    rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, hf1.fderiv_eq]
  have hsphere_compl : ∀ (i : Fin I), Metric.sphere (xc i) (R i) ⊆ (solidPhase xc R)ᶜ := by
    intro i s hs hmem; obtain ⟨j, hj⟩ := mem_solidPhase_iff.mp hmem
    rcases eq_or_ne i j with rfl | hij
    · linarith [mem_sphere.mp hs, mem_ball.mp hj]
    · exact Set.disjoint_left.mp (hdisj hij) (sphere_subset_closedBall hs)
        (ball_subset_closedBall hj)
  have hball_eq (L : ℝ) (hL : M₀ ≤ L) :
      ∫ x in Metric.ball 0 L ∩ (solidPhase xc R)ᶜ, Δ v x =
        (∫ s in Metric.sphere 0 L, ⟪∇ v s, sphereOutwardNormal 0 s⟫_ℝ ∂μHE[2]) -
          ∑ i : Fin I,
            ∫ s in Metric.sphere (xc i) (R i), ⟪∇ v s, sphereOutwardNormal (xc i) s⟫_ℝ ∂μHE[2] := by
    have hL_pos : 0 < L := lt_of_lt_of_le hM₀_pos hL
    have hsub_L : solidPhase xc R ⊆ Metric.ball 0 L :=
      hsolid_sub.trans (Metric.ball_subset_ball hL)
    have hint_L : IntegrableOn (Δ g) (Metric.ball 0 L) volume :=
      (hg_cd.continuous_laplacian.continuousOn.integrableOn_compact
        (isCompact_closedBall 0 L)).mono_set ball_subset_closedBall
    have hsplit : ∫ x in Metric.ball 0 L, Δ g x =
        (∫ x in Metric.ball 0 L ∩ (solidPhase xc R)ᶜ, Δ g x) +
          ∫ x in solidPhase xc R, Δ g x := by
      have hmeas : MeasurableSet (solidPhase xc R) := (isOpen_solidPhase xc R).measurableSet
      have hadd := integral_add_compl (μ := volume.restrict (Metric.ball 0 L)) hmeas hint_L
      rw [Measure.restrict_restrict hmeas, inter_comm, inter_eq_right.mpr hsub_L,
        Measure.restrict_restrict hmeas.compl, inter_comm] at hadd
      linarith [hadd]
    have hunion : ∫ x in solidPhase xc R, Δ g x =
        ∑ i : Fin I, ∫ x in Metric.ball (xc i) (R i), Δ g x := by
      rw [solidPhase_def]
      exact integral_iUnion_fintype (fun _ ↦ measurableSet_ball)
        (fun _ _ hij ↦ (hdisj hij).mono ball_subset_closedBall ball_subset_closedBall)
        fun i ↦ hint_L.mono_set ((hclosed_sub i).trans (Metric.ball_subset_ball hL)
          |>.trans' ball_subset_closedBall)
    have hLHS : ∫ x in Metric.ball 0 L ∩ (solidPhase xc R)ᶜ, Δ g x =
        ∫ x in Metric.ball 0 L ∩ (solidPhase xc R)ᶜ, Δ v x :=
      setIntegral_congr_fun
        (measurableSet_ball.inter (isOpen_solidPhase xc R).isClosed_compl.measurableSet)
        fun x hx ↦ hΔ_eq hx.2
    have hfar_eq : ∫ s in Metric.sphere 0 L, ⟪∇ g s, sphereOutwardNormal 0 s⟫_ℝ ∂μHE[2] =
        ∫ s in Metric.sphere 0 L, ⟪∇ v s, sphereOutwardNormal 0 s⟫_ℝ ∂μHE[2] := by
      refine setIntegral_congr_fun isClosed_sphere.measurableSet fun s hs ↦ ?_
      have hs_compl : s ∈ (solidPhase xc R)ᶜ := fun hmem ↦ by
        have hlt : ‖s‖ < M₀ := by simpa [mem_ball, dist_zero_right] using hsolid_sub hmem
        have heq : ‖s‖ = L := by simpa [mem_sphere, dist_zero_right] using hs
        linarith
      simp only [gradient, (hev_compl s hs_compl).fderiv_eq]
    have hinner_eq : ∫ x in solidPhase xc R, Δ g x = ∑ i : Fin I,
        ∫ s in Metric.sphere (xc i) (R i), ⟪∇ v s, sphereOutwardNormal (xc i) s⟫_ℝ ∂μHE[2] := by
      rw [hunion]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_laplacian_ball_eq_sphere hg_cd (xc i) (hR i)]
      exact setIntegral_congr_fun isClosed_sphere.measurableSet fun s hs ↦ by
        simp only [gradient, (hev_compl s (hsphere_compl i hs)).fderiv_eq]
    have hgauss := integral_laplacian_ball_eq_sphere hg_cd 0 hL_pos
    linarith [hsplit, hLHS, hfar_eq, hinner_eq, hgauss]
  have hlim_LHS : Tendsto (fun L : ℝ ↦ ∫ x in Metric.ball 0 L ∩ (solidPhase xc R)ᶜ, Δ v x)
      atTop (𝓝 (∫ x in (solidPhase xc R)ᶜ, Δ v x)) := by
    have hconv : Tendsto (fun L : ℝ ↦
        ∫ x in (solidPhase xc R)ᶜ, (Metric.ball 0 L).indicator (Δ v) x)
        atTop (𝓝 (∫ x in (solidPhase xc R)ᶜ, Δ v x)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖Δ v x‖)
        (Eventually.of_forall fun L ↦ hΔ.aestronglyMeasurable.indicator measurableSet_ball)
        (Eventually.of_forall fun L ↦ Eventually.of_forall fun x ↦ norm_indicator_le_norm_self _ _)
        hΔ.norm (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_gt_atTop ‖x‖] with L hL
      rw [indicator_of_mem (by simpa [mem_ball, dist_zero_right] using hL)]
    refine hconv.congr fun L ↦ ?_
    rw [setIntegral_indicator measurableSet_ball, inter_comm]
  have hlim_RHS : Tendsto (fun L : ℝ ↦
      ∫ x in Metric.ball 0 L ∩ (solidPhase xc R)ᶜ, Δ v x) atTop
      (𝓝 (-∑ i : Fin I,
        ∫ s in Metric.sphere (xc i) (R i), ⟪∇ v s, sphereOutwardNormal (xc i) s⟫_ℝ ∂μHE[2])) := by
    have hsub_lim : Tendsto (fun L : ℝ ↦
        (∫ s in Metric.sphere 0 L, ⟪∇ v s, sphereOutwardNormal 0 s⟫_ℝ ∂μHE[2]) - ∑ i : Fin I,
          ∫ s in Metric.sphere (xc i) (R i), ⟪∇ v s, sphereOutwardNormal (xc i) s⟫_ℝ ∂μHE[2])
        atTop (𝓝 (0 - ∑ i : Fin I,
          ∫ s in Metric.sphere (xc i) (R i), ⟪∇ v s, sphereOutwardNormal (xc i) s⟫_ℝ ∂μHE[2])) :=
      hfar.sub tendsto_const_nhds
    rw [zero_sub] at hsub_lim
    exact hsub_lim.congr' (eventually_ge_atTop M₀ |>.mono fun L hL ↦ (hball_eq L hL).symm)
  exact tendsto_nhds_unique hlim_LHS hlim_RHS

/-- Compactly supported specialization of `integral_laplacian_compl_solidPhase`. -/
theorem integral_laplacian_compl_solidPhase_of_hasCompactSupport {I : ℕ}
    (xc : Fin I → EuclideanSpace ℝ (Fin 3)) (R : Fin I → ℝ) (hR : ∀ i, 0 < R i)
    (hdisj : Pairwise fun i j ↦
      Disjoint (Metric.closedBall (xc i) (R i)) (Metric.closedBall (xc j) (R j)))
    {W : Set (EuclideanSpace ℝ (Fin 3))} (hW : IsOpen W) (hsub : (solidPhase xc R)ᶜ ⊆ W)
    {v : EuclideanSpace ℝ (Fin 3) → ℝ} (hv : ContDiffOn ℝ 2 v W) (hsupp : HasCompactSupport v) :
    ∫ x in (solidPhase xc R)ᶜ, Δ v x = -∑ i : Fin I,
      ∫ s in Metric.sphere (xc i) (R i), ⟪∇ v s, sphereOutwardNormal (xc i) s⟫_ℝ ∂μHE[2] := by
  obtain ⟨M, hM⟩ := hsupp.isBounded.subset_closedBall 0
  have hfar : Tendsto (fun L : ℝ ↦
      ∫ s in Metric.sphere 0 L, ⟪∇ v s, sphereOutwardNormal 0 s⟫_ℝ ∂μHE[2]) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (max M 0)] with L hL
    symm; refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
    have hs_out : s ∉ tsupport v := fun hmem ↦ by
      have h1 : dist s 0 ≤ M := hM hmem
      have h2 : dist s 0 = L := mem_sphere.mp hs
      linarith [le_max_left M 0]
    have hev : v =ᶠ[𝓝 s] 0 := by
      filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds hs_out] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    simp [gradient, hev.fderiv_eq]
  have hK : IsCompact (tsupport v ∩ (solidPhase xc R)ᶜ) :=
    hsupp.inter_right (isOpen_solidPhase xc R).isClosed_compl
  obtain ⟨ψ, hψ_cd, -, hψ_one, -, hψ_ts⟩ :=
    hK.exists_contDiff_cutoff_eventuallyEq_one hW (inter_subset_right.trans hsub)
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ ψ y * v y
  have hg_cd : ContDiff ℝ 2 g := contDiff_iff_contDiffAt.mpr fun y ↦ by
    by_cases hy : y ∈ tsupport ψ
    · exact (hψ_cd.of_le (by simp)).contDiffAt.mul (hv.contDiffAt (hW.mem_nhds (hψ_ts hy)))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hy] with z hz
      simp [g, image_eq_zero_of_notMem_tsupport hz]
  have hev_compl : ∀ x ∈ (solidPhase xc R)ᶜ, g =ᶠ[𝓝 x] v := fun x hx ↦ by
    by_cases hxv : x ∈ tsupport v
    · filter_upwards [hψ_one x ⟨hxv, hx⟩] with y hy; simp [g, hy]
    · filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds hxv] with y hy
      simp [g, image_eq_zero_of_notMem_tsupport hy]
  have hΔ_eq : EqOn (Δ g) (Δ v) (solidPhase xc R)ᶜ := fun x hx ↦ by
    have hf1 : fderiv ℝ g =ᶠ[𝓝 x] fderiv ℝ v :=
      (hev_compl x hx).eventually_nhds.mono fun _ hy ↦ Filter.EventuallyEq.fderiv_eq hy
    rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, hf1.fderiv_eq]
  have hint_Δg : IntegrableOn (Δ g) (solidPhase xc R)ᶜ volume :=
    (hg_cd.continuous_laplacian.integrable_of_hasCompactSupport
      hsupp.mul_left.laplacian).integrableOn
  have hΔ : IntegrableOn (Δ v) (solidPhase xc R)ᶜ volume :=
    hint_Δg.congr_fun hΔ_eq (isOpen_solidPhase xc R).isClosed_compl.measurableSet
  exact integral_laplacian_compl_solidPhase xc R hR hdisj hW hsub hv hΔ hfar

/-- **Multi-sphere Stefan Laplacian flux identity**: combining `integral_laplacian_compl_solidPhase`
with `Ṙ_i = (1 / (4π R_i²)) ∫_{∂B(xc_i, R_i)} ⟪∇ v, η_i⟫ ds` yields
`∫_{ℝ³ \ 𝓓} α Δ v dx = -α 4π ∑_i R_i² Ṙ_i`. -/
theorem integral_const_mul_laplacian_compl_solidPhase_of_stefan {I : ℕ}
    (xc : Fin I → EuclideanSpace ℝ (Fin 3)) (R Rdot : Fin I → ℝ) (α : ℝ) (hR : ∀ i, 0 < R i)
    (hdisj : Pairwise fun i j ↦
      Disjoint (Metric.closedBall (xc i) (R i)) (Metric.closedBall (xc j) (R j)))
    {W : Set (EuclideanSpace ℝ (Fin 3))} (hW : IsOpen W) (hsub : (solidPhase xc R)ᶜ ⊆ W)
    {v : EuclideanSpace ℝ (Fin 3) → ℝ} (hv : ContDiffOn ℝ 2 v W)
    (hΔ : IntegrableOn (Δ v) (solidPhase xc R)ᶜ volume)
    (hfar : Tendsto (fun L : ℝ ↦
      ∫ s in Metric.sphere 0 L, ⟪∇ v s, sphereOutwardNormal 0 s⟫_ℝ ∂μHE[2]) atTop (𝓝 0))
    (hStefan : ∀ i, Rdot i = (1 / (4 * Real.pi * (R i) ^ 2)) *
      ∫ s in Metric.sphere (xc i) (R i), ⟪∇ v s, sphereOutwardNormal (xc i) s⟫_ℝ ∂μHE[2]) :
    ∫ x in (solidPhase xc R)ᶜ, α * Δ v x =
      -α * 4 * Real.pi * ∑ i : Fin I, (R i) ^ 2 * Rdot i := by
  rw [integral_const_mul, integral_laplacian_compl_solidPhase xc R hR hdisj hW hsub hv hΔ hfar]
  have hflux : ∀ i : Fin I,
      ∫ s in Metric.sphere (xc i) (R i), ⟪∇ v s, sphereOutwardNormal (xc i) s⟫_ℝ ∂μHE[2] =
        4 * Real.pi * ((R i) ^ 2 * Rdot i) := fun i ↦ by
    have hRi : R i ≠ 0 := (hR i).ne'; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    rw [hStefan i]; field_simp
  simp_rw [hflux, ← Finset.mul_sum]; ring

/-- **Singular-center non-vacuity benchmark for `integral_laplacian_compl_solidPhase`**:
multiplying `quasiStaticExterior c R vInf` (`R > 0`) by a smooth radial bump equal to `1` on
`Metric.closedBall c (R + 1)` produces a compactly supported field `v` that is `C²` on `{c}ᶜ`
(yet fails to be `C²` at `c` whenever `R * vInf ≠ 1`) and satisfies
`∫_{ℝ³ \ B(c, R)} Δ v(x) dx = 4π (1 - R vInf)`. -/
theorem exists_cutoff_quasiStaticExterior_laplacian_flux
    (c : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 < R) (vInf : ℝ) :
    ∃ χ : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ EqOn χ 1 (Metric.closedBall c R) ∧
      ContDiffOn ℝ 2 (fun x ↦ χ x * quasiStaticExterior c R vInf x) ({c}ᶜ) ∧
      HasCompactSupport (fun x ↦ χ x * quasiStaticExterior c R vInf x) ∧
      (R * vInf ≠ 1 → ¬ ContDiffAt ℝ 2 (fun x ↦ χ x * quasiStaticExterior c R vInf x) c) ∧
      ∫ x in (Metric.ball c R)ᶜ, Δ (fun y ↦ χ y * quasiStaticExterior c R vInf y) x =
        4 * Real.pi * (1 - R * vInf) := by
  let b : ContDiffBump c := ⟨R + 1, R + 2, by linarith, by linarith⟩
  let χ : EuclideanSpace ℝ (Fin 3) → ℝ := b
  let v : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ χ x * quasiStaticExterior c R vInf x
  have hχ1 : ∀ x ∈ Metric.closedBall c (R + 1), χ x = 1 := fun x hx ↦ b.one_of_mem_closedBall hx
  have hχ_one : EqOn χ 1 (Metric.closedBall c R) :=
    fun x hx ↦ hχ1 x (closedBall_subset_closedBall (by linarith) hx)
  have hv_cd : ContDiffOn ℝ 2 v ({c}ᶜ) := fun x hx ↦
    (((b.contDiff : ContDiff ℝ ∞ χ).of_le (by simp)).contDiffAt.mul
      (contDiffAt_quasiStaticExterior c R vInf hx)).contDiffWithinAt
  have hv_cs : HasCompactSupport v := b.hasCompactSupport.mul_right
  have hv_sing : R * vInf ≠ 1 → ¬ ContDiffAt ℝ 2 v c := fun hne hcd ↦ by
    have hvc : v c = vInf := by
      simp [v, hχ1 c (mem_closedBall_self (by linarith)), quasiStaticExterior_self]
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let seq : ℕ → EuclideanSpace ℝ (Fin 3) := fun n ↦ c + ((n : ℝ) + 1)⁻¹ • e₀
    have hnorm : ∀ n : ℕ, ‖seq n - c‖ = ((n : ℝ) + 1)⁻¹ := fun n ↦ by
      rw [show seq n - c = ((n : ℝ) + 1)⁻¹ • e₀ from add_sub_cancel_left _ _, norm_smul,
        show ‖e₀‖ = 1 by simp [e₀, PiLp.norm_single], mul_one, Real.norm_of_nonneg (by positivity)]
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have hv_seq : Tendsto (v ∘ seq) atTop (𝓝 vInf) := hvc ▸ hcd.continuousAt.tendsto.comp
      (by simpa [seq] using (tendsto_const_nhds (x := c)).add (hinv.smul_const e₀))
    have hev_eq : (v ∘ seq) =ᶠ[atTop] fun n : ℕ ↦ vInf + (1 - R * vInf) * ((n : ℝ) + 1) :=
      Filter.Eventually.of_forall fun n ↦ by
        have hmem : seq n ∈ Metric.closedBall c (R + 1) := by
          rw [mem_closedBall, dist_eq_norm, hnorm]
          exact (inv_le_one_of_one_le₀ (by linarith)).trans (by linarith)
        simp [v, hχ1 (seq n) hmem, quasiStaticExterior_def, hnorm, div_inv_eq_mul]
    have hsub0 : Tendsto (fun n : ℕ ↦ (1 - R * vInf) * ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa using (hv_seq.congr' hev_eq).sub_const vInf
    have hnat0 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop (𝓝 0) := by
      simpa [inv_mul_cancel_left₀ (sub_ne_zero.mpr hne.symm)] using hsub0.const_mul (1 - R * vInf)⁻¹
    exact not_tendsto_nhds_of_tendsto_atTop
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop) 0 hnat0
  have hsolid1 : solidPhase (fun _ : Fin 1 ↦ c) (fun _ : Fin 1 ↦ R) = Metric.ball c R := by
    ext x; simp [solidPhase_def]
  have hdiv := integral_laplacian_compl_solidPhase_of_hasCompactSupport
    (fun _ : Fin 1 ↦ c) (fun _ : Fin 1 ↦ R)
    (fun _ ↦ hR) (fun i j hij ↦ absurd (Subsingleton.elim i j) hij) isOpen_compl_singleton
    (by rw [hsolid1]; exact fun _ hx hxc ↦ hx (hxc ▸ mem_ball_self hR)) hv_cd hv_cs
  rw [hsolid1, Fin.sum_univ_one] at hdiv
  have hgrad_sphere : ∀ s ∈ Metric.sphere c R, ∇ v s = ∇ (quasiStaticExterior c R vInf) s := by
    intro s hs
    have hs_ball : s ∈ Metric.ball c (R + 1) := by rw [mem_ball, mem_sphere.mp hs]; linarith
    have hev : v =ᶠ[𝓝 s] quasiStaticExterior c R vInf := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hs_ball] with y hy
      simp [v, hχ1 y (ball_subset_closedBall hy)]
    simp only [gradient, hev.fderiv_eq]
  have hstefan := stefan_condition_quasiStaticExterior c vInf hR
  have hsphere_int : ∫ s in Metric.sphere c R,
        ⟪∇ (quasiStaticExterior c R vInf) s, sphereOutwardNormal c s⟫_ℝ ∂μHE[2] =
      4 * Real.pi * (R * vInf - 1) := by
    have hR' : R ≠ 0 := hR.ne'; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp at hstefan; linarith
  refine ⟨χ, b.contDiff, b.hasCompactSupport, hχ_one, hv_cd, hv_cs, hv_sing, ?_⟩
  change ∫ x in (Metric.ball c R)ᶜ, Δ v x = _
  rw [hdiv, setIntegral_congr_fun isClosed_sphere.measurableSet
    (fun s hs ↦ by rw [hgrad_sphere s hs]), hsphere_int]; ring

end Papers.arxiv_2012_13432

end
