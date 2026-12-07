module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baruch Meerson, Pavel Sasorov, "Persistent
   fluctuations of the swarm size of Brownian bees", arXiv:2012.12096 (v3),
   https://arxiv.org/abs/2012.12096v3, DOI: https://doi.org/10.1103/PhysRevE.103.032140. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_12096.Defs
import PaperLib.Analysis.HarmonicAnalysis.CliffordAnalysis.BallGaussGreen
import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSpaces

/-!
# Governing OFM Equations, Cole--Hopf Equivalence, and Green's Identity Reduction

Formalization of Section II (Eqs. (12)--(37))
of Baruch Meerson and Pavel Sasorov, *Persistent fluctuations of the swarm size of Brownian bees*
(`arXiv:2012.12096v3`, Phys. Rev. E 103, 032140, 2021).

## Main results

* `timeDepAction_integrand_eq`, `integral_timeDepAction_spatial_eq`,
  `integral_timeDepAction_spatial_eq_of_solution`: Elimination of the spatial divergence term in
  $p \partial_t q - \mathcal{H}_0(q, p)$ on $|\mathbf{x}| < L(t)$ under absorbing boundary
  conditions $p(|\mathbf{x}| = L(t)) = 0$ (Eqs. (21) $\to$
  (22)).
* `coleHopfP_invColeHopfP`, `invColeHopfP_coleHopfP`, `coleHopfQ_invColeHopfQ`,
  `invColeHopfQ_coleHopfQ`, `invColeHopfQ_eq_q`: Exact algebraic inversion formulas for the
  Cole--Hopf canonical transformation $P = e^p - 1$, $Q = q e^{-p}$.
* `coleHopfP_eqP2_iff_eqp1`, `coleHopfQ_eqQ2_eq_eqq1`,
  `isStationaryOFMSolution_iff_isStationaryColeHopfSolution`: Exact equivalence between the
  stationary physical OFM PDE system (Eqs. (23)--(24)) and the Cole--Hopf system
  (Eqs. (27)--(28)).
* `rateActionOriginal_eq_rateActionColeHopf`, `rateActionColeHopf_eq_lam_mul_integral`,
  `rateActionColeHopf_eq_lam`, `lam_nonneg_of_isStationaryColeHopfSolution`: Equivalence of the
  rate functionals (Eqs. (26), (31)), Green's first identity reduction
  $R_d(\ell) = \lambda \int_{|\mathbf{x}|<\ell} Q(P+1)\,d\mathbf{x} = \lambda$ (Eqs.
  (32), (33)), and nonnegativity $\lambda \ge 0$.
* `radial_conservation_law`: Radial energy--momentum conservation law
  $[Q'P' + Q(P+1)(P+\lambda)]' + \frac{2(d-1)}{r} Q'P' = 0$ (Eq. (37)).
* `exists_stationaryColeHopfSolution_unperturbed`: Joint non-vacuity witness in $d = 1$ at
  $\lambda = 0$, $\ell = \pi / 2$.

## Source correspondence

* `BrownianBees_revision_3.tex`, Sec. II,
  Eqs. (12)--(37).

## Formalization Notes

None in Section II.
-/

public section

namespace Papers.arxiv_2012_12096

open Real Filter MeasureTheory Metric InnerProductSpace
open scoped ContDiff Laplacian Topology

/-! ### Differential Calculus and Ball Divergence Helpers -/

section Helpers

private lemma gradient_comp_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {g : ℝ → ℝ} {f : E → ℝ} {g' : ℝ} {x : E}
    (hg : HasDerivAt g g' (f x)) (hf : DifferentiableAt ℝ f x) :
    gradient (fun y ↦ g (f y)) x = g' • gradient f x := by
  have hfd : HasFDerivAt (fun y ↦ g (f y)) (g' • fderiv ℝ f x) x :=
    hg.comp_hasFDerivAt x hf.hasFDerivAt
  change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun y ↦ g (f y)) x) =
    g' • (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x)
  rw [hfd.fderiv, map_smul]

private lemma gradient_exp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {p : E → ℝ} {x : E} (hp : DifferentiableAt ℝ p x) :
    gradient (fun y ↦ Real.exp (p y)) x = Real.exp (p x) • gradient p x :=
  gradient_comp_real (Real.hasDerivAt_exp (p x)) hp

private lemma gradient_exp_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {p : E → ℝ} {x : E} (hp : DifferentiableAt ℝ p x) :
    gradient (fun y ↦ Real.exp (-p y)) x = (-Real.exp (-p x)) • gradient p x := by
  have hg : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-p x)) (p x) := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-p x)).comp (p x) (hasDerivAt_neg (p x))
  exact gradient_comp_real hg hp

private lemma gradient_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {u v : E → ℝ} {x : E}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    gradient (fun y ↦ u y * v y) x = u x • gradient v x + v x • gradient u x := by
  have hfd : HasFDerivAt (fun y ↦ u y * v y)
      (u x • fderiv ℝ v x + v x • fderiv ℝ u x) x :=
    hu.hasFDerivAt.fun_mul hv.hasFDerivAt
  change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun y ↦ u y * v y) x) =
    u x • (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ v x) +
      v x • (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ u x)
  rw [hfd.fderiv, map_add, map_smul, map_smul]

private lemma gradient_sub_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {u : E → ℝ} {x : E} (c : ℝ) (hu : DifferentiableAt ℝ u x) :
    gradient (fun y ↦ u y - c) x = gradient u x := by
  have hfd : HasFDerivAt (fun y ↦ u y - c) (fderiv ℝ u x) x := hu.hasFDerivAt.sub_const c
  change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun y ↦ u y - c) x) =
    (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ u x)
  rw [hfd.fderiv]

private lemma gradient_coleHopfP {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {p : E → ℝ} {x : E} (hp : DifferentiableAt ℝ p x) :
    gradient (fun y ↦ coleHopfP (p y)) x = Real.exp (p x) • gradient p x := by
  have hexp : DifferentiableAt ℝ (fun y ↦ Real.exp (p y)) x :=
    Real.differentiable_exp.differentiableAt.comp x hp
  simp only [coleHopfP_def]
  rw [gradient_sub_const 1 hexp, gradient_exp hp]

private lemma gradient_coleHopfQ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {q p : E → ℝ} {x : E}
    (hq : DifferentiableAt ℝ q x) (hp : DifferentiableAt ℝ p x) :
    gradient (fun y ↦ coleHopfQ (q y) (p y)) x =
      Real.exp (-p x) • (gradient q x - q x • gradient p x) := by
  have hexp : DifferentiableAt ℝ (fun y ↦ Real.exp (-p y)) x :=
    Real.differentiable_exp.differentiableAt.comp x hp.neg
  simp only [coleHopfQ_def]
  rw [gradient_mul hq hexp, gradient_exp_neg hp, smul_sub, smul_smul, mul_comm (q x)]
  module

private lemma fderivDivergence_sub {d : ℕ}
    {F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) (x : EuclideanSpace ℝ (Fin d)) :
    fderivDivergence (fun y ↦ F y - G y) x = fderivDivergence F x - fderivDivergence G x := by
  simp only [fderivDivergence_apply, PiLp.sub_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let qj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hFj : DifferentiableAt ℝ (fun y ↦ F y j) x :=
    (qj.contDiff.comp hF).differentiable one_ne_zero x
  have hGj : DifferentiableAt ℝ (fun y ↦ G y j) x :=
    (qj.contDiff.comp hG).differentiable one_ne_zero x
  change fderiv ℝ ((fun y ↦ F y j) - (fun y ↦ G y j)) x (EuclideanSpace.single j 1) = _
  rw [(hFj.hasFDerivAt.sub hGj.hasFDerivAt).fderiv, sub_apply]

private lemma continuous_fderivDivergence {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F) :
    Continuous (fderivDivergence F) := by
  rw [fderivDivergence_def]
  refine continuous_finsetSum _ fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
  exact ((pj.contDiff.comp hF).continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma integrableOn_fderivDivergence_ball {d : ℕ} {R : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F) :
    IntegrableOn (fderivDivergence F) (ball (0 : EuclideanSpace ℝ (Fin d)) R) volume :=
  ((continuous_fderivDivergence hF).continuousOn.integrableOn_compact
    (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall

private lemma integral_fderivDivergence_smul_ball_eq_zero {d : ℕ} (hd : 1 ≤ d)
    {R : ℝ} (hR : 0 < R) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hφ : ContDiff ℝ 1 φ) (hG : ContDiff ℝ 1 G)
    (hbd : ∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) R, φ y = 0) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) R,
      fderivDivergence (fun y ↦ φ y • G y) x = 0 := by
  have hF : ContDiff ℝ 1 (fun y ↦ φ y • G y) := hφ.smul hG
  rw [PaperLib.MeasureTheory.integral_fderivDivergence_ball_eq_sphere hd 0 hR
    hF.continuous.continuousOn hF.contDiffOn (integrableOn_fderivDivergence_ball hF)]
  refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
  simp [hbd y hy]

private lemma gradient_eq_of_eventuallyEq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f g : E → ℝ} {x : E}
    (h : f =ᶠ[𝓝 x] g) : gradient f x = gradient g x := by
  change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x) =
    (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ g x)
  rw [h.fderiv_eq]

private lemma gradient_eventuallyEq_of_eventuallyEq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f g : E → ℝ} {x : E}
    (h : f =ᶠ[𝓝 x] g) : gradient f =ᶠ[𝓝 x] gradient g := by
  rcases _root_.eventually_nhds_iff.mp h with ⟨U, hU_eq, hU_open, hxU⟩
  refine eventually_of_mem (hU_open.mem_nhds hxU) fun y hy ↦ ?_
  exact gradient_eq_of_eventuallyEq (eventually_of_mem (hU_open.mem_nhds hy) hU_eq)

private lemma fderivDivergence_eq_of_eventuallyEq {d : ℕ}
    {F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (h : F =ᶠ[𝓝 x] G) :
    fderivDivergence F x = fderivDivergence G x := by
  simp only [fderivDivergence_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : (fun y ↦ F y j) =ᶠ[𝓝 x] (fun y ↦ G y j) := h.mono fun y hy ↦ by dsimp only; rw [hy]
  rw [hj.fderiv_eq]

private lemma laplacianWithin_univ_eq_of_eventuallyEq {d : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (h : f =ᶠ[𝓝 x] g) :
    laplacianWithin f Set.univ x = laplacianWithin g Set.univ x := by
  rw [laplacianWithin_univ, laplacianWithin_univ]
  exact (laplacian_congr_nhds h).self_of_nhds

private lemma exists_global_contDiff_of_contDiffAt {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ 2 f x) :
    ∃ g : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 2 g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨U, hxU, hU⟩ := hf.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨V, hVx, hV_open, hxV⟩ := _root_.mem_nhds_iff.mp hxU
  obtain ⟨g, hg_cd, -, -, W, hW_open, hxW, -, hgf⟩ :=
    PaperLib.MeasureTheory.exists_contDiff_eqOn_nhds_of_isCompact (k := 2)
      isCompact_singleton hV_open (Set.singleton_subset_iff.mpr hxV) (hU.mono hVx)
  exact ⟨g, hg_cd, eventually_of_mem (hW_open.mem_nhds (hxW rfl)) hgf⟩

end Helpers

/-! ### Time-Dependent Action Reduction (Eqs. (21) $\to$ (22))
-/

section TimeDependentAction

private lemma timeDepAction_integrand_eq_global {d : ℕ}
    {q p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hqt : ContDiff ℝ 2 (q t)) (hpt : ContDiff ℝ 2 (p t))
    (heq : deriv (fun s ↦ q s x) t =
      q t x * Real.exp (p t x) +
        fderivDivergence (fun y ↦ gradient (q t) y - (2 * q t y) • gradient (p t) y) x) :
    p t x * deriv (fun s ↦ q s x) t - unconstrainedHamiltonianDensity (q t) (p t) x =
      (q t x * (p t x * Real.exp (p t x) - Real.exp (p t x) + 1) +
        q t x * ‖gradient (p t) x‖ ^ 2) +
        fderivDivergence
          (fun y ↦ p t y • (gradient (q t) y - (2 * q t y) • gradient (p t) y)) x := by
  have hp1 : ContDiff ℝ 1 (p t) := hpt.of_le (by norm_num)
  have hF1 : ContDiff ℝ 1 (fun y ↦ gradient (q t) y - (2 * q t y) • gradient (p t) y) :=
    (TauCeti.PDE.contDiff_gradient (k := 1) hqt).sub
      ((contDiff_const.mul (hqt.of_le (by norm_num))).smul
        (TauCeti.PDE.contDiff_gradient (k := 1) hpt))
  rw [heq, unconstrainedHamiltonianDensity_def, TauCeti.PDE.fderivDivergence_smul_eq hp1 hF1 x,
    inner_sub_right, inner_smul_right, real_inner_comm (gradient (p t) x) (gradient (q t) x),
    real_inner_self_eq_norm_sq]
  ring

/-- Pointwise divergence identity rewriting the time-dependent action integrand
$p \partial_t q - \mathcal{H}_0(q, p)$ along solutions of Eq. (14). -/
theorem timeDepAction_integrand_eq {d : ℕ}
    {q p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hqt : ContDiffAt ℝ 2 (q t) x) (hpt : ContDiffAt ℝ 2 (p t) x)
    (heq : deriv (fun s ↦ q s x) t =
      q t x * Real.exp (p t x) +
        fderivDivergence (fun y ↦ gradient (q t) y - (2 * q t y) • gradient (p t) y) x) :
    p t x * deriv (fun s ↦ q s x) t - unconstrainedHamiltonianDensity (q t) (p t) x =
      (q t x * (p t x * Real.exp (p t x) - Real.exp (p t x) + 1) +
        q t x * ‖gradient (p t) x‖ ^ 2) +
        fderivDivergence
          (fun y ↦ p t y • (gradient (q t) y - (2 * q t y) • gradient (p t) y)) x := by
  obtain ⟨qt', hqt'_cd, hqt'_eq⟩ := exists_global_contDiff_of_contDiffAt hqt
  obtain ⟨pt', hpt'_cd, hpt'_eq⟩ := exists_global_contDiff_of_contDiffAt hpt
  have hgq : gradient qt' =ᶠ[𝓝 x] gradient (q t) := gradient_eventuallyEq_of_eventuallyEq hqt'_eq
  have hgp : gradient pt' =ᶠ[𝓝 x] gradient (p t) := gradient_eventuallyEq_of_eventuallyEq hpt'_eq
  have hflux : (fun y ↦ gradient qt' y - (2 * qt' y) • gradient pt' y) =ᶠ[𝓝 x]
      fun y ↦ gradient (q t) y - (2 * q t y) • gradient (p t) y :=
    (hgq.and (hqt'_eq.and hgp)).mono fun y ⟨hqy, hqvy, hpy⟩ ↦ by
      dsimp only; rw [hqy, hqvy, hpy]
  have hsflux : (fun y ↦ pt' y • (gradient qt' y - (2 * qt' y) • gradient pt' y)) =ᶠ[𝓝 x]
      fun y ↦ p t y • (gradient (q t) y - (2 * q t y) • gradient (p t) y) :=
    (hpt'_eq.and hflux).mono fun y ⟨hpy, hfy⟩ ↦ by
      dsimp only at hfy ⊢; rw [hpy, hfy]
  have heq' : deriv (fun s ↦ (Function.update q t qt') s x) t =
      qt' x * Real.exp (pt' x) +
        fderivDivergence (fun y ↦ gradient qt' y - (2 * qt' y) • gradient pt' y) x := by
    have hfun : (fun s ↦ Function.update q t qt' s x) = fun s ↦ q s x := by
      funext s
      by_cases hs : s = t
      · subst hs; simp [hqt'_eq.self_of_nhds]
      · simp [Function.update_of_ne hs]
    rw [hfun, heq, hqt'_eq.self_of_nhds, hpt'_eq.self_of_nhds,
      fderivDivergence_eq_of_eventuallyEq hflux]
  have hid := timeDepAction_integrand_eq_global (q := Function.update q t qt')
    (p := Function.update p t pt') (t := t) (x := x)
    (by simpa using hqt'_cd) (by simpa using hpt'_cd) (by simpa using heq')
  simp only [Function.update_self] at hid
  have hdrv : deriv (fun s ↦ Function.update q t qt' s x) t = deriv (fun s ↦ q s x) t := by
    congr 1; funext s
    by_cases hs : s = t
    · subst hs; simp [hqt'_eq.self_of_nhds]
    · simp [Function.update_of_ne hs]
  rw [hdrv, unconstrainedHamiltonianDensity_def] at hid
  rw [unconstrainedHamiltonianDensity_def]
  rw [hqt'_eq.self_of_nhds, hpt'_eq.self_of_nhds, hgq.self_of_nhds, hgp.self_of_nhds,
    fderivDivergence_eq_of_eventuallyEq hsflux] at hid
  exact hid

private lemma integral_timeDepAction_spatial_eq_global {d : ℕ} (hd : 1 ≤ d)
    {q p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ → ℝ} {t : ℝ}
    (hL : 0 < L t) (hqt : ContDiff ℝ 2 (q t)) (hpt : ContDiff ℝ 2 (p t))
    (heq : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (L t),
      deriv (fun s ↦ q s x) t =
        q t x * Real.exp (p t x) +
          fderivDivergence (fun y ↦ gradient (q t) y - (2 * q t y) • gradient (p t) y) x)
    (hbd : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) (L t), p t x = 0) :
    (∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) (L t),
        (p t x * deriv (fun s ↦ q s x) t - unconstrainedHamiltonianDensity (q t) (p t) x)) =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) (L t),
        (q t x * (p t x * Real.exp (p t x) - Real.exp (p t x) + 1) +
          q t x * ‖gradient (p t) x‖ ^ 2) := by
  let B := ball (0 : EuclideanSpace ℝ (Fin d)) (L t)
  let mainTerm : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    q t x * (p t x * Real.exp (p t x) - Real.exp (p t x) + 1) + q t x * ‖gradient (p t) x‖ ^ 2
  let flux : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦
    gradient (q t) y - (2 * q t y) • gradient (p t) y
  have hp1 : ContDiff ℝ 1 (p t) := hpt.of_le (by norm_num)
  have hflux1 : ContDiff ℝ 1 flux :=
    (TauCeti.PDE.contDiff_gradient (k := 1) hqt).sub
      ((contDiff_const.mul (hqt.of_le (by norm_num))).smul
        (TauCeti.PDE.contDiff_gradient (k := 1) hpt))
  have hmain_cont : Continuous mainTerm :=
    (hqt.continuous.mul (((hpt.continuous.mul (Real.continuous_exp.comp hpt.continuous)).sub
      (Real.continuous_exp.comp hpt.continuous)).add continuous_const)).add
      (hqt.continuous.mul ((TauCeti.PDE.contDiff_gradient (k := 1) hpt).continuous.norm.pow 2))
  have hint_main : IntegrableOn mainTerm B volume :=
    (hmain_cont.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (L t))).mono_set ball_subset_closedBall
  have hint_div : IntegrableOn (fderivDivergence (fun y ↦ p t y • flux y)) B volume :=
    integrableOn_fderivDivergence_ball (hp1.smul hflux1)
  have hcongr : (∫ x in B,
        (p t x * deriv (fun s ↦ q s x) t - unconstrainedHamiltonianDensity (q t) (p t) x)) =
      ∫ x in B, (mainTerm x + fderivDivergence (fun y ↦ p t y • flux y) x) :=
    setIntegral_congr_fun measurableSet_ball fun x hx ↦
      timeDepAction_integrand_eq hqt.contDiffAt hpt.contDiffAt (heq x hx)
  rw [hcongr, integral_add hint_main hint_div,
    integral_fderivDivergence_smul_ball_eq_zero hd hL hp1 hflux1 hbd, add_zero]

/-- Spatial reduction of the time-dependent action integrand (Eqs. (21)
$\to$ (22)): on $B(0, L(t))$ with $p(|\mathbf{x}| = L(t)) = 0$ and $C^2$ fields
on an open neighborhood $W \supseteq \overline{B}(0, L(t))$, the divergence term integrates to zero
by the ball Gauss--Green theorem. -/
theorem integral_timeDepAction_spatial_eq {d : ℕ} (hd : 1 ≤ d)
    {q p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ → ℝ}
    {W : Set (EuclideanSpace ℝ (Fin d))} {t : ℝ}
    (hL : 0 < L t) (hW : IsOpen W)
    (hball : closedBall (0 : EuclideanSpace ℝ (Fin d)) (L t) ⊆ W)
    (hqt : ContDiffOn ℝ 2 (q t) W) (hpt : ContDiffOn ℝ 2 (p t) W)
    (heq : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (L t),
      deriv (fun s ↦ q s x) t =
        q t x * Real.exp (p t x) +
          fderivDivergence (fun y ↦ gradient (q t) y - (2 * q t y) • gradient (p t) y) x)
    (hbd : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) (L t), p t x = 0) :
    (∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) (L t),
        (p t x * deriv (fun s ↦ q s x) t - unconstrainedHamiltonianDensity (q t) (p t) x)) =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) (L t),
        (q t x * (p t x * Real.exp (p t x) - Real.exp (p t x) + 1) +
          q t x * ‖gradient (p t) x‖ ^ 2) := by
  obtain ⟨qt', hqt'_cd, -, -, Vq, hVq_open, hKVq, -, hqVq⟩ :=
    PaperLib.MeasureTheory.exists_contDiff_eqOn_nhds_of_isCompact (k := 2)
      (isCompact_closedBall 0 (L t)) hW hball hqt
  obtain ⟨pt', hpt'_cd, -, -, Vp, hVp_open, hKVp, -, hpVp⟩ :=
    PaperLib.MeasureTheory.exists_contDiff_eqOn_nhds_of_isCompact (k := 2)
      (isCompact_closedBall 0 (L t)) hW hball hpt
  have hq_nhds : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (L t), qt' =ᶠ[𝓝 x] q t :=
    fun x hx ↦ eventually_of_mem (hVq_open.mem_nhds (hKVq hx)) hqVq
  have hp_nhds : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (L t), pt' =ᶠ[𝓝 x] p t :=
    fun x hx ↦ eventually_of_mem (hVp_open.mem_nhds (hKVp hx)) hpVp
  have hL_eq : (∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) (L t),
        (pt' x * deriv (fun s ↦ Function.update q t qt' s x) t -
          unconstrainedHamiltonianDensity qt' pt' x)) =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) (L t),
        (p t x * deriv (fun s ↦ q s x) t - unconstrainedHamiltonianDensity (q t) (p t) x) := by
    refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
    have hxc := ball_subset_closedBall hx
    have hdrv : deriv (fun s ↦ Function.update q t qt' s x) t = deriv (fun s ↦ q s x) t := by
      congr 1; funext s
      by_cases hs : s = t
      · subst hs; simp [(hq_nhds x hxc).self_of_nhds]
      · simp [Function.update_of_ne hs]
    rw [hdrv, unconstrainedHamiltonianDensity_def, unconstrainedHamiltonianDensity_def,
      (hq_nhds x hxc).self_of_nhds, (hp_nhds x hxc).self_of_nhds,
      gradient_eq_of_eventuallyEq (hq_nhds x hxc),
      gradient_eq_of_eventuallyEq (hp_nhds x hxc)]
  have hR_eq : (∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) (L t),
        (qt' x * (pt' x * Real.exp (pt' x) - Real.exp (pt' x) + 1) +
          qt' x * ‖gradient pt' x‖ ^ 2)) =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) (L t),
        (q t x * (p t x * Real.exp (p t x) - Real.exp (p t x) + 1) +
          q t x * ‖gradient (p t) x‖ ^ 2) := by
    refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
    have hxc := ball_subset_closedBall hx
    rw [(hq_nhds x hxc).self_of_nhds, (hp_nhds x hxc).self_of_nhds,
      gradient_eq_of_eventuallyEq (hp_nhds x hxc)]
  rw [← hL_eq, ← hR_eq]
  have hglob := integral_timeDepAction_spatial_eq_global hd (q := Function.update q t qt')
    (p := Function.update p t pt') hL (by simpa using hqt'_cd) (by simpa using hpt'_cd)
    (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · simpa only [Function.update_self] using hglob
  · have hxc := ball_subset_closedBall hx
    have hgq : gradient qt' =ᶠ[𝓝 x] gradient (q t) :=
      gradient_eventuallyEq_of_eventuallyEq (hq_nhds x hxc)
    have hgp : gradient pt' =ᶠ[𝓝 x] gradient (p t) :=
      gradient_eventuallyEq_of_eventuallyEq (hp_nhds x hxc)
    have hflux : (fun y ↦ gradient qt' y - (2 * qt' y) • gradient pt' y) =ᶠ[𝓝 x]
        fun y ↦ gradient (q t) y - (2 * q t y) • gradient (p t) y :=
      (hgq.and ((hq_nhds x hxc).and hgp)).mono fun y ⟨hqy, hqvy, hpy⟩ ↦ by
        dsimp only; rw [hqy, hqvy, hpy]
    have hdrv : deriv (fun s ↦ Function.update q t qt' s x) t = deriv (fun s ↦ q s x) t := by
      congr 1; funext s
      by_cases hs : s = t
      · subst hs; simp [(hq_nhds x hxc).self_of_nhds]
      · simp [Function.update_of_ne hs]
    simp only [Function.update_self]
    rw [hdrv, heq x hx, (hq_nhds x hxc).self_of_nhds, (hp_nhds x hxc).self_of_nhds,
      fderivDivergence_eq_of_eventuallyEq hflux]
  · simp only [Function.update_self]
    rw [(hp_nhds x (sphere_subset_closedBall hx)).self_of_nhds]
    exact hbd x hx

/-- Spatial action reduction evaluated directly on an `IsTimeDepOFMSolution` at time
$t \in [0, T]$ with $C^2$ fields on an open neighborhood $W \supseteq \overline{B}(0, L(t))$. -/
theorem integral_timeDepAction_spatial_eq_of_solution {d : ℕ} (hd : 1 ≤ d)
    {q p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {lam L : ℝ → ℝ}
    {W : Set (EuclideanSpace ℝ (Fin d))} {T t : ℝ}
    (hsol : IsTimeDepOFMSolution d q p lam L T) (ht : t ∈ Set.Icc (0 : ℝ) T)
    (hW : IsOpen W) (hball : closedBall (0 : EuclideanSpace ℝ (Fin d)) (L t) ⊆ W)
    (hqt : ContDiffOn ℝ 2 (q t) W) (hpt : ContDiffOn ℝ 2 (p t) W) :
    (∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) (L t),
        (p t x * deriv (fun s ↦ q s x) t - unconstrainedHamiltonianDensity (q t) (p t) x)) =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) (L t),
        (q t x * (p t x * Real.exp (p t x) - Real.exp (p t x) + 1) +
          q t x * ‖gradient (p t) x‖ ^ 2) := by
  rw [isTimeDepOFMSolution_def] at hsol
  obtain ⟨_, hL, _, _, _, _, _, heq, _, hbd, _⟩ := hsol
  exact integral_timeDepAction_spatial_eq hd (hL t ht) hW hball hqt hpt (heq t ht)
    fun x hx ↦ (hbd t ht x hx).2

end TimeDependentAction

/-! ### Cole--Hopf Canonical Transformation and Stationary Equivalence -/

section ColeHopfTransformation

/-- Lower bound $P = e^p - 1 > -1$ for every physical momentum value $p \in \mathbb{R}$. -/
lemma coleHopfP_gt_neg_one (p : ℝ) : -1 < coleHopfP p := by
  simp only [coleHopfP_def]; linarith [Real.exp_pos p]

/-- Right inverse `coleHopfP (invColeHopfP P) = P` for $P > -1$. -/
lemma coleHopfP_invColeHopfP {P : ℝ} (hP : -1 < P) : coleHopfP (invColeHopfP P) = P := by
  simp only [coleHopfP_def, invColeHopfP_def]; rw [Real.exp_log (by linarith), add_sub_cancel_right]

/-- Left inverse `invColeHopfP (coleHopfP p) = p`. -/
lemma invColeHopfP_coleHopfP (p : ℝ) : invColeHopfP (coleHopfP p) = p := by
  simp only [invColeHopfP_def, coleHopfP_def, sub_add_cancel, Real.log_exp]

/-- Right inverse `coleHopfQ (invColeHopfQ Q P) (invColeHopfP P) = Q` for $P > -1$. -/
lemma coleHopfQ_invColeHopfQ {Q P : ℝ} (hP : -1 < P) :
    coleHopfQ (invColeHopfQ Q P) (invColeHopfP P) = Q := by
  have hP1 : P + 1 ≠ 0 := by linarith
  simp only [coleHopfQ_def, invColeHopfQ_def, invColeHopfP_def, Real.exp_neg,
    Real.exp_log (by linarith : 0 < P + 1)]
  exact mul_inv_cancel_right₀ hP1 Q

/-- Left inverse `invColeHopfQ (coleHopfQ q p) (coleHopfP p) = q`. -/
lemma invColeHopfQ_coleHopfQ (q p : ℝ) : invColeHopfQ (coleHopfQ q p) (coleHopfP p) = q := by
  simp only [invColeHopfQ_def, coleHopfQ_def, coleHopfP_def, sub_add_cancel]
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- Recovery of physical density $q = Q(P + 1)$ from Cole--Hopf variables $(Q, P)$. -/
lemma invColeHopfQ_eq_q {q p Q P : ℝ} (hQ : Q = coleHopfQ q p) (hP : P = coleHopfP p) :
    invColeHopfQ Q P = q := by
  rw [hQ, hP]; exact invColeHopfQ_coleHopfQ q p

private lemma laplacianWithin_coleHopfP_add_global {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : ContDiff ℝ 2 p) (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    laplacianWithin (fun y ↦ coleHopfP (p y)) Set.univ x +
        (coleHopfP (p x) + 1) * (coleHopfP (p x) + lam) =
      -Real.exp (p x) *
        (-(Real.exp (p x) - 1) - laplacianWithin p Set.univ x - ‖gradient p x‖ ^ 2 - lam) := by
  have hp1 : ContDiff ℝ 1 p := hp.of_le (by norm_num)
  have hexp1 : ContDiff ℝ 1 (fun y ↦ Real.exp (p y)) := Real.contDiff_exp.comp hp1
  have hP_cd : ContDiff ℝ 2 (fun y ↦ coleHopfP (p y)) := by
    simp only [coleHopfP_def]
    exact (Real.contDiff_exp.comp hp).sub contDiff_const
  have hgradP : gradient (fun y ↦ coleHopfP (p y)) = fun y ↦ Real.exp (p y) • gradient p y :=
    funext fun y ↦ gradient_coleHopfP (hp1.differentiable one_ne_zero y)
  rw [laplacianWithin_univ, ← TauCeti.PDE.fderivDivergence_gradient_eq_laplacian hP_cd x,
    hgradP, TauCeti.PDE.fderivDivergence_smul_eq hexp1
      (TauCeti.PDE.contDiff_gradient (k := 1) hp) x,
    gradient_exp (hp1.differentiable one_ne_zero x), inner_smul_left,
    real_inner_self_eq_norm_sq, TauCeti.PDE.fderivDivergence_gradient_eq_laplacian hp x,
    ← laplacianWithin_univ]
  simp only [coleHopfP_def, conj_trivial]
  ring

/-- Algebraic identity relating the $P$-equation (Eq. (28)) to the $p$-equation
(Eq. (24)) for locally $C^2$ fields with $P = e^p - 1$. -/
theorem laplacianWithin_coleHopfP_add {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hp : ContDiffAt ℝ 2 p x) (lam : ℝ) :
    laplacianWithin (fun y ↦ coleHopfP (p y)) Set.univ x +
        (coleHopfP (p x) + 1) * (coleHopfP (p x) + lam) =
      -Real.exp (p x) *
        (-(Real.exp (p x) - 1) - laplacianWithin p Set.univ x - ‖gradient p x‖ ^ 2 - lam) := by
  obtain ⟨p', hp'_cd, hp'_eq⟩ := exists_global_contDiff_of_contDiffAt hp
  have hP_eq : (fun y ↦ coleHopfP (p' y)) =ᶠ[𝓝 x] fun y ↦ coleHopfP (p y) :=
    hp'_eq.mono fun y hy ↦ by dsimp only; rw [hy]
  rw [← laplacianWithin_univ_eq_of_eventuallyEq hP_eq,
    ← laplacianWithin_univ_eq_of_eventuallyEq hp'_eq,
    ← gradient_eq_of_eventuallyEq hp'_eq, ← hp'_eq.self_of_nhds]
  exact laplacianWithin_coleHopfP_add_global hp'_cd lam x

/-- Equivalence between Eq. (28) for $P = e^p - 1$ and Eq. (24) for $p$. -/
theorem coleHopfP_eqP2_iff_eqp1 {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hp : ContDiffAt ℝ 2 p x) (lam : ℝ) :
    laplacianWithin (fun y ↦ coleHopfP (p y)) Set.univ x +
        (coleHopfP (p x) + 1) * (coleHopfP (p x) + lam) = 0 ↔
      -(Real.exp (p x) - 1) - laplacianWithin p Set.univ x - ‖gradient p x‖ ^ 2 = lam := by
  rw [laplacianWithin_coleHopfP_add hp lam, mul_eq_zero, neg_eq_zero,
    or_iff_right (Real.exp_ne_zero _), sub_eq_zero]

private lemma coleHopfQ_eqQ2_identity_global {d : ℕ} {q p Q P : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : ContDiff ℝ 2 q) (hp : ContDiff ℝ 2 p)
    (hQ : ContDiff ℝ 2 Q) (hP : ContDiff ℝ 2 P)
    (hP_eq : ∀ y, P y = coleHopfP (p y))
    (hQ_eq : ∀ y, Q y = coleHopfQ (q y) (p y))
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    q x * Real.exp (p x) +
        fderivDivergence (fun y ↦ gradient q y - (2 * q y) • gradient p y) x =
      (P x + 1) * (laplacianWithin Q Set.univ x + (2 * P x + 1 + lam) * Q x) -
        Q x * (laplacianWithin P Set.univ x + (P x + 1) * (P x + lam)) := by
  have hq1 : ContDiff ℝ 1 q := hq.of_le (by norm_num)
  have hp1 : ContDiff ℝ 1 p := hp.of_le (by norm_num)
  have hQ1 : ContDiff ℝ 1 Q := hQ.of_le (by norm_num)
  have hP1 : ContDiff ℝ 1 P := hP.of_le (by norm_num)
  let P1 : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ P y + 1
  have hP1_cd : ContDiff ℝ 1 P1 := hP1.add contDiff_const
  have hvec : (fun y ↦ gradient q y - (2 * q y) • gradient p y) =
      fun y ↦ P1 y • gradient Q y - Q y • gradient P y := by
    funext y
    have hQy : gradient Q y = Real.exp (-p y) • (gradient q y - q y • gradient p y) := by
      have hfun : Q = fun z ↦ coleHopfQ (q z) (p z) := funext hQ_eq
      rw [hfun]; exact gradient_coleHopfQ (hq1.differentiable one_ne_zero y)
        (hp1.differentiable one_ne_zero y)
    have hPy : gradient P y = Real.exp (p y) • gradient p y := by
      have hfun : P = fun z ↦ coleHopfP (p z) := funext hP_eq
      rw [hfun]; exact gradient_coleHopfP (hp1.differentiable one_ne_zero y)
    dsimp only [P1]
    rw [hQy, hPy, hP_eq y, hQ_eq y]
    simp only [coleHopfP_def, coleHopfQ_def, sub_add_cancel, smul_smul, mul_assoc,
      ← Real.exp_add, add_neg_cancel, neg_add_cancel, Real.exp_zero, mul_one, one_smul]
    module
  rw [hvec, fderivDivergence_sub (F := fun y ↦ P1 y • gradient Q y)
      (G := fun y ↦ Q y • gradient P y)
      (hP1_cd.smul (TauCeti.PDE.contDiff_gradient (k := 1) hQ))
      (hQ1.smul (TauCeti.PDE.contDiff_gradient (k := 1) hP)) x,
    TauCeti.PDE.fderivDivergence_smul_eq (φ := P1) (F := gradient Q)
      hP1_cd (TauCeti.PDE.contDiff_gradient (k := 1) hQ) x,
    TauCeti.PDE.fderivDivergence_smul_eq (φ := Q) (F := gradient P)
      hQ1 (TauCeti.PDE.contDiff_gradient (k := 1) hP) x]
  have hgradP1 : gradient P1 x = gradient P x := by
    have hfun : P1 = fun y ↦ P y - (-1) := by funext y; dsimp [P1]; ring
    rw [hfun]; exact gradient_sub_const (-1) (hP1.differentiable one_ne_zero x)
  rw [hgradP1, TauCeti.PDE.fderivDivergence_gradient_eq_laplacian hQ x,
    TauCeti.PDE.fderivDivergence_gradient_eq_laplacian hP x, ← laplacianWithin_univ,
    ← laplacianWithin_univ, real_inner_comm (gradient P x) (gradient Q x)]
  have hq_rec : q x = Q x * (P x + 1) := by
    have h := invColeHopfQ_eq_q (hQ_eq x) (hP_eq x)
    rw [invColeHopfQ_def] at h
    exact h.symm
  have hexp_p : Real.exp (p x) = P x + 1 := by rw [hP_eq x, coleHopfP_def, sub_add_cancel]
  dsimp only [P1]
  rw [hq_rec, hexp_p]
  ring

/-- Unconditional differential identity relating the physical $q$-operator (Eq. (23))
and the Cole--Hopf $(Q, P)$-operators (Eqs. (27), (28)) on a neighborhood of $x$. -/
theorem coleHopfQ_eqQ2_identity {d : ℕ} {q p Q P : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hq : ContDiffAt ℝ 2 q x) (hp : ContDiffAt ℝ 2 p x)
    (hP_eq : P =ᶠ[𝓝 x] fun y ↦ coleHopfP (p y))
    (hQ_eq : Q =ᶠ[𝓝 x] fun y ↦ coleHopfQ (q y) (p y))
    (lam : ℝ) :
    q x * Real.exp (p x) +
        fderivDivergence (fun y ↦ gradient q y - (2 * q y) • gradient p y) x =
      (P x + 1) * (laplacianWithin Q Set.univ x + (2 * P x + 1 + lam) * Q x) -
        Q x * (laplacianWithin P Set.univ x + (P x + 1) * (P x + lam)) := by
  obtain ⟨q', hq'_cd, hq'_eq⟩ := exists_global_contDiff_of_contDiffAt hq
  obtain ⟨p', hp'_cd, hp'_eq⟩ := exists_global_contDiff_of_contDiffAt hp
  let Q' : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ coleHopfQ (q' y) (p' y)
  let P' : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ coleHopfP (p' y)
  have hQ'_cd : ContDiff ℝ 2 Q' := by
    simp only [Q', coleHopfQ_def]
    exact hq'_cd.mul (Real.contDiff_exp.comp hp'_cd.neg)
  have hP'_cd : ContDiff ℝ 2 P' := by
    simp only [P', coleHopfP_def]
    exact (Real.contDiff_exp.comp hp'_cd).sub contDiff_const
  have hP'_eq : P' =ᶠ[𝓝 x] P :=
    (hp'_eq.and hP_eq).mono fun y ⟨hpy, hPy⟩ ↦ by dsimp [P']; rw [hpy, hPy]
  have hQ'_eq : Q' =ᶠ[𝓝 x] Q :=
    (hq'_eq.and (hp'_eq.and hQ_eq)).mono fun y ⟨hqy, hpy, hQy⟩ ↦ by dsimp [Q']; rw [hqy, hpy, hQy]
  have hflux : (fun y ↦ gradient q' y - (2 * q' y) • gradient p' y) =ᶠ[𝓝 x]
      fun y ↦ gradient q y - (2 * q y) • gradient p y :=
    ((gradient_eventuallyEq_of_eventuallyEq hq'_eq).and
      (hq'_eq.and (gradient_eventuallyEq_of_eventuallyEq hp'_eq))).mono
        fun y ⟨hgqy, hqy, hgpy⟩ ↦ by dsimp only; rw [hgqy, hqy, hgpy]
  have hid := coleHopfQ_eqQ2_identity_global hq'_cd hp'_cd hQ'_cd hP'_cd
    (fun _ ↦ rfl) (fun _ ↦ rfl) lam x
  rw [hq'_eq.self_of_nhds, hp'_eq.self_of_nhds, hP'_eq.self_of_nhds, hQ'_eq.self_of_nhds,
    fderivDivergence_eq_of_eventuallyEq hflux,
    laplacianWithin_univ_eq_of_eventuallyEq hQ'_eq,
    laplacianWithin_univ_eq_of_eventuallyEq hP'_eq] at hid
  exact hid

/-- Differential transformation of Eq. (27) into Eq. (23) assuming $P$
solves Eq. (28) on a neighborhood of $x$. -/
theorem coleHopfQ_eqQ2_eq_eqq1 {d : ℕ} {q p Q P : EuclideanSpace ℝ (Fin d) → ℝ}
    {lam : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hq : ContDiffAt ℝ 2 q x) (hp : ContDiffAt ℝ 2 p x)
    (hP_eq : P =ᶠ[𝓝 x] fun y ↦ coleHopfP (p y))
    (hQ_eq : Q =ᶠ[𝓝 x] fun y ↦ coleHopfQ (q y) (p y))
    (heqP : laplacianWithin P Set.univ x + (P x + 1) * (P x + lam) = 0) :
    (P x + 1) * (laplacianWithin Q Set.univ x + (2 * P x + 1 + lam) * Q x) =
      q x * Real.exp (p x) +
        fderivDivergence (fun y ↦ gradient q y - (2 * q y) • gradient p y) x := by
  rw [coleHopfQ_eqQ2_identity hq hp hP_eq hQ_eq lam, heqP, mul_zero, sub_zero]

/-- Full bidirectional equivalence between stationary OFM solutions in physical variables $(q, p)$
and in Cole--Hopf variables $(Q, P)$ on an open neighborhood $W \supseteq \overline{B}(0, \ell)$
(Eqs. (23)--(24) $\leftrightarrow$ (27)--(28)). -/
theorem isStationaryOFMSolution_iff_isStationaryColeHopfSolution {d : ℕ}
    {q p Q P : EuclideanSpace ℝ (Fin d) → ℝ} {W : Set (EuclideanSpace ℝ (Fin d))} {lam ell : ℝ}
    (hW : IsOpen W) (hball : closedBall (0 : EuclideanSpace ℝ (Fin d)) ell ⊆ W)
    (hq : ContDiffOn ℝ 2 q W) (hp : ContDiffOn ℝ 2 p W)
    (hQ : ContDiffOn ℝ 2 Q W) (hP : ContDiffOn ℝ 2 P W)
    (hP_eq : ∀ x ∈ W, P x = coleHopfP (p x))
    (hQ_eq : ∀ x ∈ W, Q x = coleHopfQ (q x) (p x)) :
    IsStationaryOFMSolution d q p lam ell ↔ IsStationaryColeHopfSolution d Q P lam ell := by
  let _ := hQ
  let _ := hP
  have hP_pos : ∀ x ∈ W, 0 < P x + 1 := fun x hxW ↦ by
    rw [hP_eq x hxW, coleHopfP_def, sub_add_cancel]; exact Real.exp_pos (p x)
  have hq_rec : ∀ x ∈ W, q x = Q x * (P x + 1) := fun x hxW ↦ by
    have h := invColeHopfQ_eq_q (hQ_eq x hxW) (hP_eq x hxW)
    rw [invColeHopfQ_def] at h
    exact h.symm
  have hq_cd_ball : ContDiffOn ℝ 2 q (ball (0 : EuclideanSpace ℝ (Fin d)) ell) :=
    hq.mono (ball_subset_closedBall.trans hball)
  have hp_cd_ball : ContDiffOn ℝ 2 p (ball (0 : EuclideanSpace ℝ (Fin d)) ell) :=
    hp.mono (ball_subset_closedBall.trans hball)
  have hQ_cd_ball : ContDiffOn ℝ 2 Q (ball (0 : EuclideanSpace ℝ (Fin d)) ell) :=
    hQ.mono (ball_subset_closedBall.trans hball)
  have hP_cd_ball : ContDiffOn ℝ 2 P (ball (0 : EuclideanSpace ℝ (Fin d)) ell) :=
    hP.mono (ball_subset_closedBall.trans hball)
  have hq_c_cb : ContinuousOn q (closedBall (0 : EuclideanSpace ℝ (Fin d)) ell) :=
    hq.continuousOn.mono hball
  have hp_c_cb : ContinuousOn p (closedBall (0 : EuclideanSpace ℝ (Fin d)) ell) :=
    hp.continuousOn.mono hball
  have hQ_c_cb : ContinuousOn Q (closedBall (0 : EuclideanSpace ℝ (Fin d)) ell) :=
    hQ.continuousOn.mono hball
  have hP_c_cb : ContinuousOn P (closedBall (0 : EuclideanSpace ℝ (Fin d)) ell) :=
    hP.continuousOn.mono hball
  rw [isStationaryOFMSolution_def, isStationaryColeHopfSolution_def]
  refine and_congr_right fun _ ↦ ?_
  refine ⟨fun ⟨_, _, _, _, heqq, heqp, hbd, hmass⟩ ↦ ?_,
    fun ⟨_, _, _, _, heqQ, heqP, hbd, hmass⟩ ↦ ?_⟩
  · have hP_nhds : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) ell,
        P =ᶠ[𝓝 x] fun y ↦ coleHopfP (p y) := fun x hx ↦
      eventually_of_mem (hW.mem_nhds (hball (ball_subset_closedBall hx))) hP_eq
    have hQ_nhds : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) ell,
        Q =ᶠ[𝓝 x] fun y ↦ coleHopfQ (q y) (p y) := fun x hx ↦
      eventually_of_mem (hW.mem_nhds (hball (ball_subset_closedBall hx))) hQ_eq
    have heqP' : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) ell,
        laplacianWithin P Set.univ x + (P x + 1) * (P x + lam) = 0 := fun x hx ↦ by
      have hxW : x ∈ W := hball (ball_subset_closedBall hx)
      have hp_at : ContDiffAt ℝ 2 p x := hp.contDiffAt (hW.mem_nhds hxW)
      rw [laplacianWithin_univ_eq_of_eventuallyEq (hP_nhds x hx), hP_eq x hxW]
      exact (coleHopfP_eqP2_iff_eqp1 hp_at lam).mpr (heqp x hx)
    refine ⟨hQ_cd_ball, hP_cd_ball, hQ_c_cb, hP_c_cb, fun x hx ↦ ?_, heqP', fun x hx ↦ ?_, ?_⟩
    · have hxW : x ∈ W := hball (ball_subset_closedBall hx)
      have hmul := coleHopfQ_eqQ2_eq_eqq1 (hq.contDiffAt (hW.mem_nhds hxW))
        (hp.contDiffAt (hW.mem_nhds hxW)) (hP_nhds x hx) (hQ_nhds x hx) (heqP' x hx)
      rw [heqq x hx, mul_eq_zero] at hmul
      exact hmul.resolve_left (hP_pos x hxW).ne'
    · have hxW : x ∈ W := hball (sphere_subset_closedBall hx)
      obtain ⟨hqx, hpx⟩ := hbd x hx
      rw [hQ_eq x hxW, hP_eq x hxW, hqx, hpx]; simp [coleHopfQ_def, coleHopfP_def]
    · have hcongr : (∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) ell, Q x * (P x + 1)) =
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) ell, q x :=
        setIntegral_congr_fun measurableSet_ball fun x hx ↦
          (hq_rec x (hball (ball_subset_closedBall hx))).symm
      rw [hcongr]; exact hmass
  · have hP_nhds : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) ell,
        P =ᶠ[𝓝 x] fun y ↦ coleHopfP (p y) := fun x hx ↦
      eventually_of_mem (hW.mem_nhds (hball (ball_subset_closedBall hx))) hP_eq
    have hQ_nhds : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) ell,
        Q =ᶠ[𝓝 x] fun y ↦ coleHopfQ (q y) (p y) := fun x hx ↦
      eventually_of_mem (hW.mem_nhds (hball (ball_subset_closedBall hx))) hQ_eq
    refine ⟨hq_cd_ball, hp_cd_ball, hq_c_cb, hp_c_cb,
        fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
    · have hxW : x ∈ W := hball (ball_subset_closedBall hx)
      rw [← coleHopfQ_eqQ2_eq_eqq1 (hq.contDiffAt (hW.mem_nhds hxW))
        (hp.contDiffAt (hW.mem_nhds hxW)) (hP_nhds x hx) (hQ_nhds x hx) (heqP x hx),
        heqQ x hx, mul_zero]
    · have hxW : x ∈ W := hball (ball_subset_closedBall hx)
      have hp_at : ContDiffAt ℝ 2 p x := hp.contDiffAt (hW.mem_nhds hxW)
      have hPx := heqP x hx
      rw [laplacianWithin_univ_eq_of_eventuallyEq (hP_nhds x hx), hP_eq x hxW] at hPx
      exact (coleHopfP_eqP2_iff_eqp1 hp_at lam).mp hPx
    · have hxW : x ∈ W := hball (sphere_subset_closedBall hx)
      obtain ⟨hQx, hPx⟩ := hbd x hx
      have hpx : p x = 0 := by
        rw [← invColeHopfP_coleHopfP (p x), ← hP_eq x hxW, hPx]; simp [invColeHopfP_def]
      rw [hq_rec x hxW, hQx, hPx]; exact ⟨by ring, hpx⟩
    · have hcongr : (∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) ell, q x) =
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) ell, Q x * (P x + 1) :=
        setIntegral_congr_fun measurableSet_ball fun x hx ↦
          hq_rec x (hball (ball_subset_closedBall hx))
      rw [hcongr]; exact hmass

/-- Forward Cole--Hopf transformation mapping a stationary OFM solution $(q, p)$ that is $C^2$ on
an open neighborhood $W \supseteq \overline{B}(0, \ell)$ to a stationary Cole--Hopf solution
$(Q, P)$. -/
theorem isStationaryOFMSolution_to_coleHopf {d : ℕ}
    {q p : EuclideanSpace ℝ (Fin d) → ℝ} {W : Set (EuclideanSpace ℝ (Fin d))} {lam ell : ℝ}
    (hW : IsOpen W) (hball : closedBall (0 : EuclideanSpace ℝ (Fin d)) ell ⊆ W)
    (hq : ContDiffOn ℝ 2 q W) (hp : ContDiffOn ℝ 2 p W)
    (hsol : IsStationaryOFMSolution d q p lam ell) :
    IsStationaryColeHopfSolution d
      (fun x ↦ coleHopfQ (q x) (p x)) (fun x ↦ coleHopfP (p x)) lam ell := by
  have hQ : ContDiffOn ℝ 2 (fun x ↦ coleHopfQ (q x) (p x)) W := by
    simp only [coleHopfQ_def]
    exact hq.mul (Real.contDiff_exp.comp_contDiffOn hp.neg)
  have hP : ContDiffOn ℝ 2 (fun x ↦ coleHopfP (p x)) W := by
    simp only [coleHopfP_def]
    exact (Real.contDiff_exp.comp_contDiffOn hp).sub contDiffOn_const
  exact (isStationaryOFMSolution_iff_isStationaryColeHopfSolution hW hball hq hp hQ hP
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).mp hsol

private lemma closedBall_neg_one_lt_of_ball_and_sphere {d : ℕ} {Q P : EuclideanSpace ℝ (Fin d) → ℝ}
    {lam ell : ℝ} (hP_gt : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) ell, -1 < P x)
    (hsol : IsStationaryColeHopfSolution d Q P lam ell) :
    ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) ell, -1 < P x := by
  rw [isStationaryColeHopfSolution_def] at hsol
  obtain ⟨_, _, _, _, _, _, _, hbd, _⟩ := hsol
  intro x hx
  rcases lt_or_eq_of_le (mem_closedBall.mp hx) with hlt | heq
  · exact hP_gt x (mem_ball.mpr hlt)
  · have hPx : P x = 0 := (hbd x (mem_sphere.mpr heq)).2
    linarith

/-- Inverse Cole--Hopf transformation mapping a stationary Cole--Hopf solution $(Q, P)$ that is
$C^2$ on an open neighborhood $W \supseteq \overline{B}(0, \ell)$ with $P > -1$ on $B(0, \ell)$ to
a stationary physical OFM solution $(q, p)$. -/
theorem isStationaryColeHopfSolution_to_ofm {d : ℕ}
    {Q P : EuclideanSpace ℝ (Fin d) → ℝ} {W : Set (EuclideanSpace ℝ (Fin d))} {lam ell : ℝ}
    (hW : IsOpen W) (hball : closedBall (0 : EuclideanSpace ℝ (Fin d)) ell ⊆ W)
    (hQ : ContDiffOn ℝ 2 Q W) (hP : ContDiffOn ℝ 2 P W)
    (hP_gt : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) ell, -1 < P x)
    (hsol : IsStationaryColeHopfSolution d Q P lam ell) :
    IsStationaryOFMSolution d
      (fun x ↦ invColeHopfQ (Q x) (P x)) (fun x ↦ invColeHopfP (P x)) lam ell := by
  have hP_cb := closedBall_neg_one_lt_of_ball_and_sphere hP_gt hsol
  let W' : Set (EuclideanSpace ℝ (Fin d)) := W ∩ P ⁻¹' Set.Ioi (-1)
  have hW' : IsOpen W' := hP.continuousOn.isOpen_inter_preimage hW isOpen_Ioi
  have hball' : closedBall (0 : EuclideanSpace ℝ (Fin d)) ell ⊆ W' := fun x hx ↦
    ⟨hball hx, hP_cb x hx⟩
  have hQ' : ContDiffOn ℝ 2 Q W' := hQ.mono Set.inter_subset_left
  have hP' : ContDiffOn ℝ 2 P W' := hP.mono Set.inter_subset_left
  have hq' : ContDiffOn ℝ 2 (fun x ↦ invColeHopfQ (Q x) (P x)) W' := by
    simp only [invColeHopfQ_def]
    exact hQ'.mul (hP'.add contDiffOn_const)
  have hp' : ContDiffOn ℝ 2 (fun x ↦ invColeHopfP (P x)) W' := by
    simp only [invColeHopfP_def]
    exact (hP'.add contDiffOn_const).log fun x hx ↦ by
      have : -1 < P x := hx.2
      linarith
  exact (isStationaryOFMSolution_iff_isStationaryColeHopfSolution hW' hball' hq' hp' hQ' hP'
    (fun x hx ↦ (coleHopfP_invColeHopfP hx.2).symm)
    (fun x hx ↦ (coleHopfQ_invColeHopfQ hx.2).symm)).mpr hsol

end ColeHopfTransformation

/-! ### Rate Function in Cole--Hopf Variables and Green's Identity Reduction -/

section RateFunctionReduction

private lemma rateActionOriginal_eq_rateActionColeHopf_global {d : ℕ} (hd : 1 ≤ d)
    {q p Q P : EuclideanSpace ℝ (Fin d) → ℝ} {lam ell : ℝ}
    (hq : ContDiff ℝ 2 q) (hp : ContDiff ℝ 2 p)
    (hP_eq : ∀ x, P x = coleHopfP (p x))
    (hQ_eq : ∀ x, Q x = coleHopfQ (q x) (p x))
    (hsol : IsStationaryOFMSolution d q p lam ell) :
    rateActionOriginal d q p ell = rateActionColeHopf d Q P ell := by
  rw [isStationaryOFMSolution_def] at hsol
  obtain ⟨hell, _, _, _, _, heqq, _, hbd, _⟩ := hsol
  let B := ball (0 : EuclideanSpace ℝ (Fin d)) ell
  let orig : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    q x * (p x * Real.exp (p x) - Real.exp (p x) + 1) + q x * ‖gradient p x‖ ^ 2
  let chNeg : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    -(Q x * (P x + P x ^ 2) - inner ℝ (gradient P x) (gradient Q x))
  let flux : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦
    gradient q y - (2 * q y) • gradient p y
  have hq1 : ContDiff ℝ 1 q := hq.of_le (by norm_num)
  have hp1 : ContDiff ℝ 1 p := hp.of_le (by norm_num)
  have hQ : ContDiff ℝ 2 Q := by
    have hfun : Q = fun x ↦ coleHopfQ (q x) (p x) := funext hQ_eq
    rw [hfun]; simp only [coleHopfQ_def]; exact hq.mul (Real.contDiff_exp.comp hp.neg)
  have hP : ContDiff ℝ 2 P := by
    have hfun : P = fun x ↦ coleHopfP (p x) := funext hP_eq
    rw [hfun]; simp only [coleHopfP_def]; exact (Real.contDiff_exp.comp hp).sub contDiff_const
  have hflux1 : ContDiff ℝ 1 flux :=
    (TauCeti.PDE.contDiff_gradient (k := 1) hq).sub
      ((contDiff_const.mul hq1).smul (TauCeti.PDE.contDiff_gradient (k := 1) hp))
  have hpt : ∀ x ∈ B, orig x = chNeg x - fderivDivergence (fun y ↦ p y • flux y) x := by
    intro x hx
    have hQy : gradient Q x = Real.exp (-p x) • (gradient q x - q x • gradient p x) := by
      have hfun : Q = fun z ↦ coleHopfQ (q z) (p z) := funext hQ_eq
      rw [hfun]; exact gradient_coleHopfQ (hq1.differentiable one_ne_zero x)
        (hp1.differentiable one_ne_zero x)
    have hPy : gradient P x = Real.exp (p x) • gradient p x := by
      have hfun : P = fun z ↦ coleHopfP (p z) := funext hP_eq
      rw [hfun]; exact gradient_coleHopfP (hp1.differentiable one_ne_zero x)
    have hdiv_smul : fderivDivergence (fun y ↦ p y • flux y) x =
        inner ℝ (gradient p x) (gradient q x) - 2 * q x * ‖gradient p x‖ ^ 2 +
          p x * fderivDivergence flux x := by
      rw [TauCeti.PDE.fderivDivergence_smul_eq hp1 hflux1 x, inner_sub_right, inner_smul_right,
        real_inner_self_eq_norm_sq]
    have heqx : p x * fderivDivergence flux x = -(p x * (q x * Real.exp (p x))) := by
      linear_combination p x * heqq x hx
    have hinner : inner ℝ (gradient P x) (gradient Q x) =
        inner ℝ (gradient p x) (gradient q x) - q x * ‖gradient p x‖ ^ 2 := by
      rw [hPy, hQy, inner_smul_left, inner_smul_right, inner_sub_right, inner_smul_right,
        real_inner_self_eq_norm_sq]
      simp only [conj_trivial]
      calc Real.exp (p x) * (Real.exp (-p x) *
              (inner ℝ (gradient p x) (gradient q x) - q x * ‖gradient p x‖ ^ 2))
          = (Real.exp (p x) * Real.exp (-p x)) *
              (inner ℝ (gradient p x) (gradient q x) - q x * ‖gradient p x‖ ^ 2) := by ring
        _ = inner ℝ (gradient p x) (gradient q x) - q x * ‖gradient p x‖ ^ 2 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    have hquad : Q x * (P x + P x ^ 2) = q x * (Real.exp (p x) - 1) := by
      rw [hQ_eq x, hP_eq x]
      simp only [coleHopfQ_def, coleHopfP_def]
      calc q x * Real.exp (-p x) * (Real.exp (p x) - 1 + (Real.exp (p x) - 1) ^ 2)
          = q x * (Real.exp (-p x) * Real.exp (p x)) * (Real.exp (p x) - 1) := by ring
        _ = q x * (Real.exp (p x) - 1) := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    dsimp only [orig, chNeg]
    rw [hdiv_smul, hinner, hquad, heqx]
    ring
  have hch_cont : Continuous chNeg :=
    ((hQ.continuous.mul (hP.continuous.add (hP.continuous.pow 2))).sub
      ((TauCeti.PDE.contDiff_gradient (k := 1) hP).continuous.inner
        (TauCeti.PDE.contDiff_gradient (k := 1) hQ).continuous)).neg
  have hint_ch : IntegrableOn chNeg B volume :=
    (hch_cont.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 ell)).mono_set ball_subset_closedBall
  have hint_div : IntegrableOn (fderivDivergence (fun y ↦ p y • flux y)) B volume :=
    integrableOn_fderivDivergence_ball (hp1.smul hflux1)
  rw [rateActionOriginal_def, rateActionColeHopf_def, ← integral_neg]
  change ∫ x in B, orig x = ∫ x in B, chNeg x
  rw [setIntegral_congr_fun measurableSet_ball hpt, integral_sub hint_ch hint_div,
    integral_fderivDivergence_smul_ball_eq_zero hd hell hp1 hflux1 fun x hx ↦ (hbd x hx).2,
    sub_zero]

/-- Equality of the stationary large-deviation rate functionals `rateActionOriginal d q p ell`
and `rateActionColeHopf d Q P ell` on stationary OFM solutions that are $C^2$ on an open
neighborhood $W \supseteq \overline{B}(0, \ell)$ (Eqs. (26), (31)). -/
theorem rateActionOriginal_eq_rateActionColeHopf {d : ℕ} (hd : 1 ≤ d)
    {q p Q P : EuclideanSpace ℝ (Fin d) → ℝ} {W : Set (EuclideanSpace ℝ (Fin d))}
    {lam ell : ℝ} (hW : IsOpen W)
    (hball : closedBall (0 : EuclideanSpace ℝ (Fin d)) ell ⊆ W)
    (hq : ContDiffOn ℝ 2 q W) (hp : ContDiffOn ℝ 2 p W)
    (hP_eq : ∀ x ∈ W, P x = coleHopfP (p x))
    (hQ_eq : ∀ x ∈ W, Q x = coleHopfQ (q x) (p x))
    (hsol : IsStationaryOFMSolution d q p lam ell) :
    rateActionOriginal d q p ell = rateActionColeHopf d Q P ell := by
  obtain ⟨q', hq'_cd, -, -, Vq, hVq_open, hKVq, -, hqVq⟩ :=
    PaperLib.MeasureTheory.exists_contDiff_eqOn_nhds_of_isCompact (k := 2)
      (isCompact_closedBall 0 ell) hW hball hq
  obtain ⟨p', hp'_cd, -, -, Vp, hVp_open, hKVp, -, hpVp⟩ :=
    PaperLib.MeasureTheory.exists_contDiff_eqOn_nhds_of_isCompact (k := 2)
      (isCompact_closedBall 0 ell) hW hball hp
  let Q' : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ coleHopfQ (q' x) (p' x)
  let P' : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ coleHopfP (p' x)
  have hq_nhds : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) ell, q' =ᶠ[𝓝 x] q := fun x hx ↦
    eventually_of_mem (hVq_open.mem_nhds (hKVq hx)) hqVq
  have hp_nhds : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) ell, p' =ᶠ[𝓝 x] p := fun x hx ↦
    eventually_of_mem (hVp_open.mem_nhds (hKVp hx)) hpVp
  have hQ_nhds : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) ell, Q' =ᶠ[𝓝 x] Q := fun x hx ↦
    ((hq_nhds x hx).and ((hp_nhds x hx).and
      (eventually_of_mem (hW.mem_nhds (hball hx)) hQ_eq))).mono fun y ⟨hqy, hpy, hQy⟩ ↦ by
      dsimp [Q']; rw [hqy, hpy, hQy]
  have hP_nhds : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) ell, P' =ᶠ[𝓝 x] P := fun x hx ↦
    ((hp_nhds x hx).and (eventually_of_mem (hW.mem_nhds (hball hx)) hP_eq)).mono
      fun y ⟨hpy, hPy⟩ ↦ by dsimp [P']; rw [hpy, hPy]
  have hsol' : IsStationaryOFMSolution d q' p' lam ell := by
    rw [isStationaryOFMSolution_def] at hsol ⊢
    obtain ⟨hell, _, _, _, _, heqq, heqp, hbd, hmass⟩ := hsol
    refine ⟨hell, hq'_cd.contDiffOn, hp'_cd.contDiffOn, hq'_cd.continuous.continuousOn,
      hp'_cd.continuous.continuousOn, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
    · have hxc := ball_subset_closedBall hx
      have hflux : (fun y ↦ gradient q' y - (2 * q' y) • gradient p' y) =ᶠ[𝓝 x]
          fun y ↦ gradient q y - (2 * q y) • gradient p y :=
        ((gradient_eventuallyEq_of_eventuallyEq (hq_nhds x hxc)).and
          ((hq_nhds x hxc).and (gradient_eventuallyEq_of_eventuallyEq (hp_nhds x hxc)))).mono
            fun y ⟨hgqy, hqy, hgpy⟩ ↦ by dsimp only; rw [hgqy, hqy, hgpy]
      rw [(hq_nhds x hxc).self_of_nhds, (hp_nhds x hxc).self_of_nhds,
        fderivDivergence_eq_of_eventuallyEq hflux]
      exact heqq x hx
    · have hxc := ball_subset_closedBall hx
      rw [(hp_nhds x hxc).self_of_nhds,
        laplacianWithin_univ_eq_of_eventuallyEq (hp_nhds x hxc),
        gradient_eq_of_eventuallyEq (hp_nhds x hxc)]
      exact heqp x hx
    · have hxc := sphere_subset_closedBall hx
      rw [(hq_nhds x hxc).self_of_nhds, (hp_nhds x hxc).self_of_nhds]
      exact hbd x hx
    · rw [setIntegral_congr_fun measurableSet_ball fun x hx ↦
        (hq_nhds x (ball_subset_closedBall hx)).self_of_nhds]
      exact hmass
  have horig_eq : rateActionOriginal d q' p' ell = rateActionOriginal d q p ell := by
    rw [rateActionOriginal_def, rateActionOriginal_def]
    refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
    have hxc := ball_subset_closedBall hx
    rw [(hq_nhds x hxc).self_of_nhds, (hp_nhds x hxc).self_of_nhds,
      gradient_eq_of_eventuallyEq (hp_nhds x hxc)]
  have hch_eq : rateActionColeHopf d Q' P' ell = rateActionColeHopf d Q P ell := by
    rw [rateActionColeHopf_def, rateActionColeHopf_def]
    congr 1
    refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
    have hxc := ball_subset_closedBall hx
    rw [(hQ_nhds x hxc).self_of_nhds, (hP_nhds x hxc).self_of_nhds,
      gradient_eq_of_eventuallyEq (hP_nhds x hxc),
      gradient_eq_of_eventuallyEq (hQ_nhds x hxc)]
  rw [← horig_eq, ← hch_eq]
  exact rateActionOriginal_eq_rateActionColeHopf_global hd hq'_cd hp'_cd
    (fun _ ↦ rfl) (fun _ ↦ rfl) hsol'

private lemma rateActionColeHopf_eq_lam_mul_integral_global {d : ℕ} (hd : 1 ≤ d)
    {Q P : EuclideanSpace ℝ (Fin d) → ℝ} {lam ell : ℝ}
    (hell : 0 < ell) (hQ : ContDiff ℝ 2 Q) (hP : ContDiff ℝ 2 P)
    (hbdQ : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) ell, Q x = 0)
    (heqP : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) ell,
      laplacianWithin P Set.univ x + (P x + 1) * (P x + lam) = 0) :
    rateActionColeHopf d Q P ell =
      lam * ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) ell, Q x * (P x + 1) := by
  let B := ball (0 : EuclideanSpace ℝ (Fin d)) ell
  let integrand : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    Q x * (P x + P x ^ 2) - inner ℝ (gradient P x) (gradient Q x)
  let massTerm : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ -(lam * (Q x * (P x + 1)))
  have hQ1 : ContDiff ℝ 1 Q := hQ.of_le (by norm_num)
  have hpt : ∀ x ∈ B,
      integrand x = massTerm x - fderivDivergence (fun y ↦ Q y • gradient P y) x := by
    intro x hx
    have hdiv : fderivDivergence (fun y ↦ Q y • gradient P y) x =
        inner ℝ (gradient P x) (gradient Q x) + Q x * laplacianWithin P Set.univ x := by
      rw [TauCeti.PDE.fderivDivergence_smul_eq hQ1 (TauCeti.PDE.contDiff_gradient (k := 1) hP) x,
        TauCeti.PDE.fderivDivergence_gradient_eq_laplacian hP x, ← laplacianWithin_univ,
        real_inner_comm (gradient Q x) (gradient P x)]
    have hPx : laplacianWithin P Set.univ x = -(P x + 1) * (P x + lam) := by
      linarith [heqP x hx]
    dsimp only [integrand, massTerm]
    rw [hdiv, hPx]
    ring
  have hint_mass : IntegrableOn massTerm B volume :=
    (((continuous_const.mul (hQ.continuous.mul (hP.continuous.add continuous_const))).neg
      ).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 ell)).mono_set ball_subset_closedBall
  have hint_div : IntegrableOn (fderivDivergence (fun y ↦ Q y • gradient P y)) B volume :=
    integrableOn_fderivDivergence_ball (hQ1.smul (TauCeti.PDE.contDiff_gradient (k := 1) hP))
  rw [rateActionColeHopf_def]
  change -(∫ x in B, integrand x) = lam * ∫ x in B, Q x * (P x + 1)
  rw [setIntegral_congr_fun measurableSet_ball hpt, integral_sub hint_mass hint_div,
    integral_fderivDivergence_smul_ball_eq_zero hd hell hQ1
      (TauCeti.PDE.contDiff_gradient (k := 1) hP) hbdQ,
    sub_zero]
  dsimp only [massTerm]
  rw [integral_neg, integral_const_mul, neg_neg]

/-- Green's first identity reduction of the Cole--Hopf rate functional (Eq. (32)):
for $C^2$ fields $(Q, P)$ on an open neighborhood $W \supseteq \overline{B}(0, \ell)$ with
$Q(|\mathbf{x}| = \ell) = 0$ and $\Delta P + (P + 1)(P + \lambda) = 0$ on $B(0, \ell)$,
$R_d(\ell) = \lambda \int_{|\mathbf{x}| < \ell} Q(\mathbf{x})(P(\mathbf{x}) + 1)\,d\mathbf{x}$. -/
theorem rateActionColeHopf_eq_lam_mul_integral {d : ℕ} (hd : 1 ≤ d)
    {Q P : EuclideanSpace ℝ (Fin d) → ℝ} {W : Set (EuclideanSpace ℝ (Fin d))}
    {lam ell : ℝ} (hell : 0 < ell) (hW : IsOpen W)
    (hball : closedBall (0 : EuclideanSpace ℝ (Fin d)) ell ⊆ W)
    (hQ : ContDiffOn ℝ 2 Q W) (hP : ContDiffOn ℝ 2 P W)
    (hbdQ : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) ell, Q x = 0)
    (heqP : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) ell,
      laplacianWithin P Set.univ x + (P x + 1) * (P x + lam) = 0) :
    rateActionColeHopf d Q P ell =
      lam * ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) ell, Q x * (P x + 1) := by
  obtain ⟨Q', hQ'_cd, -, -, VQ, hVQ_open, hKVQ, -, hQVQ⟩ :=
    PaperLib.MeasureTheory.exists_contDiff_eqOn_nhds_of_isCompact (k := 2)
      (isCompact_closedBall 0 ell) hW hball hQ
  obtain ⟨P', hP'_cd, -, -, VP, hVP_open, hKVP, -, hPVP⟩ :=
    PaperLib.MeasureTheory.exists_contDiff_eqOn_nhds_of_isCompact (k := 2)
      (isCompact_closedBall 0 ell) hW hball hP
  have hQ_nhds : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) ell, Q' =ᶠ[𝓝 x] Q := fun x hx ↦
    eventually_of_mem (hVQ_open.mem_nhds (hKVQ hx)) hQVQ
  have hP_nhds : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) ell, P' =ᶠ[𝓝 x] P := fun x hx ↦
    eventually_of_mem (hVP_open.mem_nhds (hKVP hx)) hPVP
  have hrate_eq : rateActionColeHopf d Q' P' ell = rateActionColeHopf d Q P ell := by
    rw [rateActionColeHopf_def, rateActionColeHopf_def]
    congr 1
    refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
    have hxc : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) ell := ball_subset_closedBall hx
    have hgQ : gradient Q' x = gradient Q x := by
      change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ Q' x) =
        (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ Q x)
      rw [(hQ_nhds x hxc).fderiv_eq]
    have hgP : gradient P' x = gradient P x := by
      change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ P' x) =
        (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ P x)
      rw [(hP_nhds x hxc).fderiv_eq]
    rw [(hQ_nhds x hxc).self_of_nhds, (hP_nhds x hxc).self_of_nhds, hgQ, hgP]
  have hmass_eq :
      (∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) ell, Q' x * (P' x + 1)) =
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) ell, Q x * (P x + 1) := by
    refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
    have hxc : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) ell := ball_subset_closedBall hx
    rw [(hQ_nhds x hxc).self_of_nhds, (hP_nhds x hxc).self_of_nhds]
  rw [← hrate_eq, ← hmass_eq]
  refine rateActionColeHopf_eq_lam_mul_integral_global hd hell hQ'_cd hP'_cd
    (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [(hQ_nhds x (sphere_subset_closedBall hx)).self_of_nhds]; exact hbdQ x hx
  · have hxc : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) ell := ball_subset_closedBall hx
    have hlap : laplacianWithin P' Set.univ x = laplacianWithin P Set.univ x := by
      rw [laplacianWithin_univ, laplacianWithin_univ]
      exact (laplacian_congr_nhds (hP_nhds x hxc)).self_of_nhds
    rw [hlap, (hP_nhds x hxc).self_of_nhds]; exact heqP x hx

/-- Rate function identity $R_d(\ell) = \lambda$ for any stationary Cole--Hopf solution
normalized to unit total mass (Eq. (33)). -/
theorem rateActionColeHopf_eq_lam {d : ℕ} (hd : 1 ≤ d)
    {Q P : EuclideanSpace ℝ (Fin d) → ℝ} {W : Set (EuclideanSpace ℝ (Fin d))}
    {lam ell : ℝ} (hW : IsOpen W)
    (hball : closedBall (0 : EuclideanSpace ℝ (Fin d)) ell ⊆ W)
    (hQ : ContDiffOn ℝ 2 Q W) (hP : ContDiffOn ℝ 2 P W)
    (hsol : IsStationaryColeHopfSolution d Q P lam ell) :
    rateActionColeHopf d Q P ell = lam := by
  rw [isStationaryColeHopfSolution_def] at hsol
  obtain ⟨hell, _, _, _, _, _, heqP, hbd, hmass⟩ := hsol
  rw [rateActionColeHopf_eq_lam_mul_integral hd hell hW hball hQ hP
    (fun x hx ↦ (hbd x hx).1) heqP, hmass, mul_one]

/-- Elementary convex inequality $p e^p - e^p + 1 \ge 0$ for all $p \in \mathbb{R}$. -/
lemma exp_mul_sub_exp_add_one_nonneg (p : ℝ) : 0 ≤ p * Real.exp p - Real.exp p + 1 := by
  have h1 : -p + 1 ≤ Real.exp (-p) := Real.add_one_le_exp (-p)
  have h2 : (-p + 1) * Real.exp p ≤ Real.exp (-p) * Real.exp p :=
    mul_le_mul_of_nonneg_right h1 (Real.exp_pos p).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  linarith

/-- Nonnegativity of the physical rate functional `rateActionOriginal d q p ell` whenever
$q(\mathbf{x}) \ge 0$ on $B(0, \ell)$. -/
theorem rateActionOriginal_nonneg {d : ℕ} {q p : EuclideanSpace ℝ (Fin d) → ℝ} {ell : ℝ}
    (hq_nonneg : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) ell, 0 ≤ q x) :
    0 ≤ rateActionOriginal d q p ell := by
  rw [rateActionOriginal_def]
  refine setIntegral_nonneg measurableSet_ball fun x hx ↦ ?_
  have h1 := mul_nonneg (hq_nonneg x hx) (exp_mul_sub_exp_add_one_nonneg (p x))
  have h2 := mul_nonneg (hq_nonneg x hx) (sq_nonneg ‖gradient p x‖)
  linarith

/-- Nonnegativity of the Lagrange multiplier $\lambda \ge 0$ for physical stationary Cole--Hopf
solutions that are $C^2$ on an open neighborhood $W \supseteq \overline{B}(0, \ell)$ with
$Q \ge 0$ and $P > -1$ on $B(0, \ell)$ (Sec. II). -/
theorem lam_nonneg_of_isStationaryColeHopfSolution {d : ℕ} (hd : 1 ≤ d)
    {Q P : EuclideanSpace ℝ (Fin d) → ℝ} {W : Set (EuclideanSpace ℝ (Fin d))} {lam ell : ℝ}
    (hW : IsOpen W) (hball : closedBall (0 : EuclideanSpace ℝ (Fin d)) ell ⊆ W)
    (hQ : ContDiffOn ℝ 2 Q W) (hP : ContDiffOn ℝ 2 P W)
    (hP_gt : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) ell, -1 < P x)
    (hQ_nonneg : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) ell, 0 ≤ Q x)
    (hsol : IsStationaryColeHopfSolution d Q P lam ell) :
    0 ≤ lam := by
  have hP_cb := closedBall_neg_one_lt_of_ball_and_sphere hP_gt hsol
  let W' : Set (EuclideanSpace ℝ (Fin d)) := W ∩ P ⁻¹' Set.Ioi (-1)
  have hW' : IsOpen W' := hP.continuousOn.isOpen_inter_preimage hW isOpen_Ioi
  have hball' : closedBall (0 : EuclideanSpace ℝ (Fin d)) ell ⊆ W' := fun x hx ↦
    ⟨hball hx, hP_cb x hx⟩
  have hQ' : ContDiffOn ℝ 2 Q W' := hQ.mono Set.inter_subset_left
  have hP' : ContDiffOn ℝ 2 P W' := hP.mono Set.inter_subset_left
  have hq' : ContDiffOn ℝ 2 (fun x ↦ invColeHopfQ (Q x) (P x)) W' := by
    simp only [invColeHopfQ_def]
    exact hQ'.mul (hP'.add contDiffOn_const)
  have hp' : ContDiffOn ℝ 2 (fun x ↦ invColeHopfP (P x)) W' := by
    simp only [invColeHopfP_def]
    exact (hP'.add contDiffOn_const).log fun x hx ↦ by
      have : -1 < P x := hx.2
      linarith
  have hofm := isStationaryColeHopfSolution_to_ofm hW hball hQ hP hP_gt hsol
  have hrate1 := rateActionOriginal_eq_rateActionColeHopf hd hW' hball' hq' hp'
    (fun x hx ↦ (coleHopfP_invColeHopfP hx.2).symm)
    (fun x hx ↦ (coleHopfQ_invColeHopfQ hx.2).symm) hofm
  have hrate2 := rateActionColeHopf_eq_lam hd hW hball hQ hP hsol
  have hnonneg : 0 ≤ rateActionOriginal d
      (fun x ↦ invColeHopfQ (Q x) (P x)) (fun x ↦ invColeHopfP (P x)) ell :=
    rateActionOriginal_nonneg fun x hx ↦ by
      rw [invColeHopfQ_def]
      exact mul_nonneg (hQ_nonneg x hx) (by linarith [hP_gt x hx])
  simp only [invColeHopfQ_def, invColeHopfP_def] at hrate1 hnonneg
  linarith

end RateFunctionReduction

/-! ### Radial Energy--Momentum Conservation Law (Eq. (37)) -/

section RadialConservationLaw

/-- Radial energy--momentum conservation law for the spherically symmetric Cole--Hopf system
(Eq. (37)):
$[Q'P' + Q(P+1)(P+\lambda)]' + \frac{2(d-1)}{r} Q'P' = 0$. -/
theorem radial_conservation_law {d : ℕ} {Q P : ℝ → ℝ} {lam r : ℝ} (hr : r ≠ 0)
    (hQ : ContDiffAt ℝ 2 Q r) (hP : ContDiffAt ℝ 2 P r)
    (heqQ : radialLaplacian d Q r + (2 * P r + 1 + lam) * Q r = 0)
    (heqP : radialLaplacian d P r + (P r + 1) * (P r + lam) = 0) :
    deriv (fun s ↦ deriv Q s * deriv P s + Q s * (P s + 1) * (P s + lam)) r +
      2 * ((d : ℝ) - 1) / r * (deriv Q r * deriv P r) = 0 := by
  have _ := hr
  have hQ1 : DifferentiableAt ℝ Q r := hQ.differentiableAt (by norm_num)
  have hP1 : DifferentiableAt ℝ P r := hP.differentiableAt (by norm_num)
  have hdQ : ContDiffAt ℝ 1 (deriv Q) r :=
    (hQ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hdP : ContDiffAt ℝ 1 (deriv P) r :=
    (hP.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hd_prod : HasDerivAt (fun s ↦ deriv Q s * deriv P s)
      (deriv (deriv Q) r * deriv P r + deriv Q r * deriv (deriv P) r) r :=
    (hdQ.differentiableAt (by norm_num)).hasDerivAt.mul
      (hdP.differentiableAt (by norm_num)).hasDerivAt
  have hd_pot : HasDerivAt (fun s ↦ Q s * (P s + 1) * (P s + lam))
      ((deriv Q r * (P r + 1) + Q r * deriv P r) * (P r + lam) +
        Q r * (P r + 1) * deriv P r) r :=
    (hQ1.hasDerivAt.mul (hP1.hasDerivAt.add_const 1)).mul (hP1.hasDerivAt.add_const lam)
  change deriv ((fun s ↦ deriv Q s * deriv P s) + (fun s ↦ Q s * (P s + 1) * (P s + lam))) r +
    2 * ((d : ℝ) - 1) / r * (deriv Q r * deriv P r) = 0
  rw [(hd_prod.add hd_pot).deriv]
  simp only [radialLaplacian_def] at heqQ heqP
  have hQ'' : deriv (deriv Q) r = -(((d : ℝ) - 1) / r * deriv Q r) - (2 * P r + 1 + lam) * Q r := by
    linarith
  have hP'' : deriv (deriv P) r = -(((d : ℝ) - 1) / r * deriv P r) - (P r + 1) * (P r + lam) := by
    linarith
  rw [hQ'', hP'']
  ring

/-- One-dimensional ($d = 1$) specialization of the radial conservation law
(Eq. (38)): $\frac{d}{dr}[Q'P' + Q(P+1)(P+\lambda)] = 0$. -/
theorem radial_conservation_law_one_dim {Q P : ℝ → ℝ} {lam r : ℝ} (hr : r ≠ 0)
    (hQ : ContDiffAt ℝ 2 Q r) (hP : ContDiffAt ℝ 2 P r)
    (heqQ : radialLaplacian 1 Q r + (2 * P r + 1 + lam) * Q r = 0)
    (heqP : radialLaplacian 1 P r + (P r + 1) * (P r + lam) = 0) :
    deriv (fun s ↦ deriv Q s * deriv P s + Q s * (P s + 1) * (P s + lam)) r = 0 := by
  have h := radial_conservation_law (d := 1) hr hQ hP heqQ heqP
  norm_num at h
  exact h

end RadialConservationLaw

/-! ### Intended-Domain Non-Vacuity Witness -/

section NonVacuity

/-- Unperturbed ($d = 1$, $\lambda = 0$, $\ell = \pi / 2$) stationary Cole--Hopf solution
$P(x) = 0$, $Q(x) = \frac{1}{2}\cos x$ witnessing joint satisfiability of the stationary
Cole--Hopf PDE system, boundary conditions, and unit-mass normalization. -/
theorem stationaryColeHopfSolution_unperturbed :
    IsStationaryColeHopfSolution 1
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * Real.cos (x 0))
      (fun _ : EuclideanSpace ℝ (Fin 1) ↦ 0)
      0 (Real.pi / 2) := by
  let E1 := EuclideanSpace ℝ (Fin 1)
  let Q : E1 → ℝ := fun x ↦ (1 / 2 : ℝ) * Real.cos (x 0)
  let P : E1 → ℝ := fun _ ↦ 0
  let p0 : E1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hQ_cd : ContDiff ℝ 2 Q := contDiff_const.mul (Real.contDiff_cos.comp p0.contDiff)
  have hgradQ : ∀ y : E1,
      gradient Q y = (-(1 / 2 : ℝ) * Real.sin (y 0)) • EuclideanSpace.single 0 1 := by
    intro y
    have hg : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.cos t)
        ((1 / 2 : ℝ) * (-Real.sin (y 0))) (p0 y) :=
      (Real.hasDerivAt_cos (y 0)).const_mul (1 / 2 : ℝ)
    have hfd : HasFDerivAt Q (((1 / 2 : ℝ) * (-Real.sin (y 0))) • p0) y :=
      hg.comp_hasFDerivAt y p0.hasFDerivAt
    have hdual : (InnerProductSpace.toDual ℝ E1).symm p0 = EuclideanSpace.single 0 1 := by
      apply (InnerProductSpace.toDual ℝ E1).injective
      ext v
      simp only [LinearIsometryEquiv.apply_symm_apply, InnerProductSpace.toDual_apply_apply]
      rw [EuclideanSpace.inner_single_left]
      simp only [map_one, one_mul]
      dsimp only [p0]
      rfl
    change (InnerProductSpace.toDual ℝ E1).symm (fderiv ℝ Q y) = _
    rw [hfd.fderiv, map_smul, hdual]
    ring_nf
  change IsStationaryColeHopfSolution 1 Q P 0 (Real.pi / 2)
  rw [isStationaryColeHopfSolution_def]
  have hP_cd : ContDiff ℝ 2 P := contDiff_const
  refine ⟨by positivity, hQ_cd.contDiffOn, hP_cd.contDiffOn, hQ_cd.continuous.continuousOn,
    hP_cd.continuous.continuousOn, fun x _ ↦ ?_, fun x _ ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · have hlapQ : laplacianWithin Q Set.univ x = -(1 / 2 : ℝ) * Real.cos (x 0) := by
      rw [laplacianWithin_univ, ← TauCeti.PDE.fderivDivergence_gradient_eq_laplacian hQ_cd x,
        fderivDivergence_apply, Fin.sum_univ_one]
      have hcoord : (fun y : E1 ↦ gradient Q y 0) = fun y : E1 ↦ -(1 / 2 : ℝ) * Real.sin (y 0) := by
        funext y; rw [hgradQ y]; simp
      rw [hcoord]
      have hg2 : HasDerivAt (fun t : ℝ ↦ -(1 / 2 : ℝ) * Real.sin t)
          ((-(1 / 2 : ℝ) * Real.cos (x 0))) (p0 x) :=
        (Real.hasDerivAt_sin (x 0)).const_mul (-(1 / 2 : ℝ))
      have hfd2 : HasFDerivAt (fun y : E1 ↦ -(1 / 2 : ℝ) * Real.sin (y 0))
          ((-(1 / 2 : ℝ) * Real.cos (x 0)) • p0) x :=
        hg2.comp_hasFDerivAt x p0.hasFDerivAt
      rw [hfd2.fderiv]; simp [p0]
    dsimp only [Q, P]; rw [hlapQ]; ring
  · dsimp only [P]; rw [laplacianWithin_univ, laplacian_const]; simp
  · rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one,
      Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs, abs_eq (by positivity)] at hx
    refine ⟨?_, rfl⟩
    dsimp only [Q]
    rcases hx with hpos | hneg
    · rw [hpos, Real.cos_pi_div_two, mul_zero]
    · rw [hneg, Real.cos_neg, Real.cos_pi_div_two, mul_zero]
  · let me : (Fin 1 → ℝ) ≃ᵐ E1 := MeasurableEquiv.toLp 2 (Fin 1 → ℝ)
    let fu : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
    let e : ℝ ≃ᵐ E1 := fu.symm.trans me
    have he0 : ∀ t : ℝ, (e t) 0 = t := fun _ ↦ rfl
    have hmp_e : MeasurePreserving e volume volume :=
      (volume_preserving_funUnique (Fin 1) ℝ).symm.trans
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).symm
    have hpre : e ⁻¹' ball (0 : E1) (Real.pi / 2) = Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      ext t
      rw [Set.mem_preimage, mem_ball_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_one,
        Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs, abs_lt, Set.mem_Ioo, he0]
    rw [← hmp_e.setIntegral_preimage_emb e.measurableEmbedding, hpre,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hfun : (fun t : ℝ ↦ Q (e t) * (P (e t) + 1)) = fun t : ℝ ↦ (1 / 2 : ℝ) * Real.cos t := by
      funext t; dsimp only [Q, P]; rw [he0]; ring
    rw [hfun, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (Real.hasDerivAt_sin t).const_mul (1 / 2 : ℝ))
      ((continuous_const.mul Real.continuous_cos).intervalIntegrable _ _),
      Real.sin_neg, Real.sin_pi_div_two]
    norm_num

/-- Existential non-vacuity witness confirming joint satisfiability of the stationary Cole--Hopf
system with smooth nondegenerate profiles ($P > -1$ everywhere, $Q > 0$ on $B(0, \ell)$). -/
theorem exists_stationaryColeHopfSolution_unperturbed :
    ∃ (Q P : EuclideanSpace ℝ (Fin 1) → ℝ),
      ContDiff ℝ 2 Q ∧ ContDiff ℝ 2 P ∧
      (∀ x, -1 < P x) ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) (Real.pi / 2), 0 < Q x) ∧
      IsStationaryColeHopfSolution 1 Q P 0 (Real.pi / 2) := by
  let E1 := EuclideanSpace ℝ (Fin 1)
  let Q : E1 → ℝ := fun x ↦ (1 / 2 : ℝ) * Real.cos (x 0)
  let P : E1 → ℝ := fun _ ↦ 0
  let p0 : E1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  refine ⟨Q, P, contDiff_const.mul (Real.contDiff_cos.comp p0.contDiff), contDiff_const,
    fun _ ↦ by norm_num, fun x hx ↦ ?_, stationaryColeHopfSolution_unperturbed⟩
  rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_one,
    Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs, abs_lt] at hx
  exact mul_pos (by norm_num) (Real.cos_pos_of_mem_Ioo hx)

example :
    IsTimeDepOFMSolution 1
      (fun _ (x : EuclideanSpace ℝ (Fin 1)) ↦ (1 / 2 : ℝ) * Real.cos (x 0))
      (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ Real.pi / 2) 1 := by
  have hunp := stationaryColeHopfSolution_unperturbed
  rw [isStationaryColeHopfSolution_def] at hunp
  obtain ⟨_, hQ_cd, hP_cd, hQ_c, hP_c, heqQ, _, hbd, hmass⟩ := hunp
  let E1 := EuclideanSpace ℝ (Fin 1)
  let Q : E1 → ℝ := fun x ↦ (1 / 2 : ℝ) * Real.cos (x 0)
  let P0 : E1 → ℝ := fun _ ↦ 0
  let p0 : E1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hQ_glob : ContDiff ℝ 2 Q :=
    contDiff_const.mul (Real.contDiff_cos.comp p0.contDiff)
  have hgrad_P0 : ∀ y : E1, gradient P0 y = 0 := fun y ↦ by simp [gradient, P0]
  have hlap_P0 : ∀ x : E1, laplacianWithin P0 Set.univ x = 0 := fun x ↦ by
    simp [laplacianWithin_univ, P0]
  have hflux : (fun y : E1 ↦ gradient Q y - (2 * Q y) • gradient P0 y) = gradient Q := by
    funext y; simp [hgrad_P0 y]
  have hmass' : ∫ x in ball (0 : E1) (Real.pi / 2), Q x = 1 := by
    simpa [Q] using hmass
  change IsTimeDepOFMSolution 1 (fun _ ↦ Q) (fun _ ↦ P0) (fun _ ↦ 0) (fun _ ↦ Real.pi / 2) 1
  rw [isTimeDepOFMSolution_def]
  refine ⟨one_pos, fun _ _ ↦ by positivity, fun _ _ ↦ hQ_cd, fun _ _ ↦ hP_cd,
    fun _ _ ↦ hQ_c, fun _ _ ↦ hP_c,
    fun _ _ _ _ ↦ ⟨differentiableAt_const _, differentiableAt_const _⟩,
    fun _ _ x hx ↦ ?_, fun _ _ x _ ↦ ?_, fun _ _ x hx ↦ hbd x hx, fun _ _ ↦ hmass'⟩
  · have hdiv : fderivDivergence (fun y ↦ gradient Q y - (2 * Q y) • gradient P0 y) x =
        laplacianWithin Q Set.univ x := by
      rw [hflux, laplacianWithin_univ]
      exact TauCeti.PDE.fderivDivergence_gradient_eq_laplacian hQ_glob x
    have hq0 : laplacianWithin Q Set.univ x + Q x = 0 := by simpa [Q] using heqQ x hx
    rw [deriv_const, hdiv, show P0 x = 0 from rfl, Real.exp_zero, mul_one]
    linarith [hq0]
  · rw [deriv_const, show P0 x = 0 from rfl, Real.exp_zero, sub_self, neg_zero, hlap_P0 x,
      hgrad_P0 x, norm_zero]
    norm_num

example :
    IsRadialColeHopfSolution 1
      (fun r ↦ (1 / 2 : ℝ) * Real.cos r) (fun _ ↦ 0) 0 (Real.pi / 2) := by
  let Q : ℝ → ℝ := fun r ↦ (1 / 2 : ℝ) * Real.cos r
  have hQ_cd : ContDiff ℝ 2 Q := contDiff_const.mul Real.contDiff_cos
  have hP_cd : ContDiff ℝ 2 (fun _ : ℝ ↦ (0 : ℝ)) := contDiff_const
  have hQ_d0 : HasDerivWithinAt Q 0 (Set.Ici (0 : ℝ)) 0 := by
    simpa [Q] using ((Real.hasDerivAt_cos 0).const_mul (1 / 2 : ℝ)).hasDerivWithinAt
  have hP_d0 : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Set.Ici (0 : ℝ)) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt
  rw [isRadialColeHopfSolution_def]
  refine ⟨by positivity, hQ_cd.contDiffOn, hP_cd.contDiffOn,
    hQ_cd.continuous.continuousOn, hP_cd.continuous.continuousOn, hQ_d0, hP_d0,
    fun r _ ↦ ?_, fun r _ ↦ ?_, ?_, rfl, ?_⟩
  · rw [radialLaplacian_def]
    have hd1 : deriv Q = fun y : ℝ ↦ -(1 / 2 : ℝ) * Real.sin y := by
      funext y; rw [((Real.hasDerivAt_cos y).const_mul (1 / 2 : ℝ)).deriv]; ring
    rw [hd1, ((Real.hasDerivAt_sin r).const_mul (-(1 / 2 : ℝ))).deriv]
    dsimp only [Q]
    norm_num
  · rw [radialLaplacian_def]; simp
  · simp [Real.cos_pi_div_two]
  · have hOmega : sphereSurfaceArea 1 = 2 := by
      rw [sphereSurfaceArea_def]
      norm_num only [Nat.cast_one]
      rw [← Real.sqrt_eq_rpow, Real.Gamma_one_half_eq]
      field_simp
    have hftc : ∫ r in (0 : ℝ)..(Real.pi / 2), r ^ (1 - 1) * Q r * (0 + 1) = 1 / 2 := by
      have hcongr : (fun r : ℝ ↦ r ^ (1 - 1) * Q r * (0 + 1)) = Q := by
        funext r; simp [Q]
      rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ ↦ (Real.hasDerivAt_sin r).const_mul (1 / 2 : ℝ))
        ((continuous_const.mul Real.continuous_cos).intervalIntegrable _ _),
        Real.sin_pi_div_two, Real.sin_zero]
      ring
    rw [hOmega, hftc]; norm_num

end NonVacuity

end Papers.arxiv_2012_12096

end
