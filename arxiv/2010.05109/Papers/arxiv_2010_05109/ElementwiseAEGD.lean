/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hailiang Liu, Xuping Tian, "AEGD: Adaptive
   Gradient Descent with Energy", arXiv:2010.05109, https://arxiv.org/abs/2010.05109. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2010_05109.ElementwiseAEGDScheme

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Element-Wise Adaptive Gradient Descent with Energy (AEGD)

Formalization of the element-wise Adaptive Gradient Descent with Energy (AEGD) scheme on
`EuclideanSpace ℝ (Fin n)` from `arXiv:2010.05109` (`AEGD_article_revised.tex`), re-exporting
the core update scheme, coordinate energy stability, and unconditional stationary gradient bounds
from `Papers.arxiv_2010_05109.ElementwiseAEGDScheme`, and proving posterior convergence rates
for non-convex PL, convex, and strongly convex smooth objectives, a 2D strongly convex
counterexample and sharp repairs for the Euclidean norm contraction claim, and the coordinate
energy positivity threshold. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2010_05109.elemAEGDObjectiveRoot`,
  `Papers.arxiv_2010_05109.elemAEGDState`, `Papers.arxiv_2010_05109.elemAEGDIter`,
  `Papers.arxiv_2010_05109.elemAEGDEnergy`, `Papers.arxiv_2010_05109.elemAEGDStepSize`
  (re-exported from `ElementwiseAEGDScheme`).
* `Papers.arxiv_2010_05109.elemAEGDEnergy_sq_succ`,
  `Papers.arxiv_2010_05109.elemAEGDEnergy_antitone`,
  `Papers.arxiv_2010_05109.elemAEGDEnergyLim`,
  `Papers.arxiv_2010_05109.elemAEGD_tsum_norm_diff_sq_le`,
  `Papers.arxiv_2010_05109.elemAEGD_avg_grad_sq_le` (re-exported from `ElementwiseAEGDScheme`).
* `Papers.arxiv_2010_05109.elemAEGD_pl_convergence`,
  `Papers.arxiv_2010_05109.elemAEGD_convex_convergence`: posterior convergence rates for PL
  and convex `L`-smooth objectives.
* `Papers.arxiv_2010_05109.elemAEGDStrongConvexCounterexampleObj`,
  `Papers.arxiv_2010_05109.not_elemAEGD_stronglyConvex_norm_contraction`,
  `Papers.arxiv_2010_05109.elemAEGD_separable_stronglyConvex_convergence`,
  `Papers.arxiv_2010_05109.elemAEGD_stronglyConvex_convergence`: 2D strongly convex
  counterexample to Euclidean norm contraction under diagonal step sizes, together with sharp
  separable and general coupled repairs.
* `Papers.arxiv_2010_05109.elemAEGDSmoothConst`,
  `Papers.arxiv_2010_05109.elemAEGDTauTilde`,
  `Papers.arxiv_2010_05109.elemAEGD_hasLipschitzGrad_objectiveRoot`,
  `Papers.arxiv_2010_05109.elemAEGD_energyLim_gt_threshold`: smoothness constant `L_g` of `g`
  and the coordinate energy positivity threshold `\tilde τ`.

## Source correspondence

From `AEGD_article_revised.tex`:

* , ,  (Section 2, Section 3.4):
  `elemAEGDObjectiveRoot`, `elemAEGDState`, `elemAEGDIter`, `elemAEGDEnergy`,
  `elemAEGDEnergy_sub_eq`, `elemAEGDStepSize`,
  `elemAEGDIter_succ_apply_eq_sub_stepSize_mul_grad`.
* (ii), ,  (Section 3.1):
  `elemAEGDEnergy_sq_succ`, `elemAEGDEnergy_antitone`, `elemAEGDEnergy_succ_lt_iff`,
  `elemAEGDEnergyLim`, `elemAEGDEnergy_tendsto_lim`, `elemAEGDEnergyLim_lt_iff`,
  `elemAEGD_summable_norm_diff_sq`, `elemAEGD_tsum_norm_diff_sq_le`,
  `elemAEGD_tendsto_norm_diff_zero`.
*  and strongly convex norm contraction remark (Section 3.4, Appendix A.3):
  `elemAEGD_inf_grad_root_sq_le`, `elemAEGD_avg_grad_root_sq_le`, `elemAEGD_inf_grad_sq_le`,
  `elemAEGD_avg_grad_sq_le`, `elemAEGD_pl_convergence`, `elemAEGD_convex_convergence`,
  `not_elemAEGD_stronglyConvex_norm_contraction`, `elemAEGD_separable_stronglyConvex_convergence`,
  `elemAEGD_stronglyConvex_convergence`.
*  (Section 3.4, Appendix A.2):
  `elemAEGDSmoothConst`, `elemAEGDTauTilde`, `elemAEGD_hasLipschitzGrad_objectiveRoot`,
  `elemAEGD_energyLim_gt_threshold`.

## Formalization Notes

* Non-strict coordinate energy decrease ((ii), ): the source claims
  that `r_{k,i}` is strictly decreasing for all `k` and `r_{k,i} > r_i^*`. In fact, `r_{k,i}` is
  non-increasing (`Antitone`) and `r_{k+1,i} < r_{k,i}` holds if and only if
  `∂_i g(θ_k) ≠ 0` (and similarly `r_i^* < r_{k,i}` iff `∃ m ≥ k, ∂_i g(θ_m) ≠ 0`). Once a
  coordinate reaches zero partial derivative (for instance at a stationary point), `r_{k,i}`
  stays constant (`r_{k+1,i} = r_{k,i} = r_i^*`), though the strict threshold bound
  `g(θ^*)(1 - η / \tilde τ) < r_i^* ≤ r_{k,i}` still holds for all `k` and `i`.
* Euclidean norm contraction in (iii): the source writes
  `θ_{k+1} - θ^* = (I - \mathrm{diag}(η_k) A_k)(θ_k - θ^*)` and claims
  `‖I - \mathrm{diag}(η_k) A_k‖ ≤ \max_i \max_{λ ∈ [α, L]} |1 - η_{ik} λ|` in the Euclidean
  `ℓ_2` norm. Because the diagonal matrix `\mathrm{diag}(η_k)` and the symmetric integrated
  Hessian `A_k` need not commute, `\mathrm{diag}(η_k) A_k` is generally non-symmetric and its
  `ℓ_2` operator norm can exceed `1` even when `η_{ik} ≤ 2 / (α + L)` for all `i`. We give a
  2D `1/10`-strongly convex, `7`-smooth quadratic counterexample where `‖θ_1‖ > ‖θ_0‖` in a
  single step, and prove two sharp repairs: verbatim Euclidean norm contraction when `f` is
  coordinatewise separable, and general coupled convergence via PL objective decay plus the
  conditioned distance bound `‖θ_k - θ^*‖ ≤ \sqrt{L/α} \exp(-...) ‖θ_{k_0} - θ^*‖`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2010_05109

/-! ### Posterior convergence rates under PL and convexity -/

section ConvergenceRates

variable {n : ℕ}

private lemma elemAEGD_one_step_descent {f : EuclideanSpace ℝ (Fin n) → ℝ} {L c η : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f)) (hL : 0 < L)
    (hpos : ∀ θ, 0 < f θ + c) (hη : 0 < η) (θ₀ : EuclideanSpace ℝ (Fin n)) {j : ℕ}
    (hstep : ∀ i : Fin n, elemAEGDStepSize f c η θ₀ j i ≤ 1 / L) :
    f (elemAEGDIter f c η θ₀ (j + 1)) - f (elemAEGDIter f c η θ₀ j) ≤
      ∑ i : Fin n, -(elemAEGDStepSize f c η θ₀ j i / 2) *
        gradient f (elemAEGDIter f c η θ₀ j) i ^ 2 := by
  set θj := elemAEGDIter f c η θ₀ j
  set θn := elemAEGDIter f c η θ₀ (j + 1)
  have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq θj θn
  have hdiff : ∀ i : Fin n, θn i - θj i = -elemAEGDStepSize f c η θ₀ j i * gradient f θj i := by
    intro i
    have hupd := elemAEGDIter_succ_apply_eq_sub_stepSize_mul_grad η θ₀
      (hsmooth.hasFDerivAt θj).differentiableAt (hpos θj) i
    change θn i = θj i - elemAEGDStepSize f c η θ₀ j i * gradient f θj i at hupd
    linarith
  have hin : ⟪gradient f θj, θn - θj⟫ =
      ∑ i : Fin n, -elemAEGDStepSize f c η θ₀ j i * gradient f θj i ^ 2 := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_eq_re_inner, RCLike.re_to_real]
    change (θn i - θj i) * gradient f θj i = _
    rw [hdiff i]; ring
  have hnorm : ‖θn - θj‖ ^ 2 =
      ∑ i : Fin n, elemAEGDStepSize f c η θ₀ j i ^ 2 * gradient f θj i ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (θn i - θj i) ^ 2 = _
    rw [hdiff i]; ring
  have hsum : f θn - f θj ≤
      ∑ i : Fin n, -(elemAEGDStepSize f c η θ₀ j i / 2) *
        (2 - L * elemAEGDStepSize f c η θ₀ j i) * gradient f θj i ^ 2 := by
    have hle : f θn - f θj ≤ ⟪gradient f θj, θn - θj⟫ + L / 2 * ‖θn - θj‖ ^ 2 := by linarith
    rw [hin, hnorm, Finset.mul_sum, ← Finset.sum_add_distrib] at hle
    exact hle.trans_eq (Finset.sum_congr rfl fun i _ ↦ by ring)
  refine hsum.trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hηnn := elemAEGDStepSize_nonneg f c hη.le θ₀ j i
  have hLη : L * elemAEGDStepSize f c η θ₀ j i ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left (hstep i) hL.le
    rwa [mul_one_div_cancel hL.ne'] at hmul
  have hsq : 0 ≤ (elemAEGDStepSize f c η θ₀ j i / 2) * gradient f θj i ^ 2 := by positivity
  nlinarith

private lemma elemAEGD_iter_objective_antitone {f : EuclideanSpace ℝ (Fin n) → ℝ} {L c η : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f)) (hL : 0 < L)
    (hpos : ∀ θ, 0 < f θ + c) (hη : 0 < η) (θ₀ : EuclideanSpace ℝ (Fin n))
    {k₀ k : ℕ} (hstep : ∀ j, k₀ ≤ j → j < k → ∀ i : Fin n, elemAEGDStepSize f c η θ₀ j i ≤ 1 / L) :
    ∀ {a b : ℕ}, k₀ ≤ a → a ≤ b → b ≤ k →
      f (elemAEGDIter f c η θ₀ b) ≤ f (elemAEGDIter f c η θ₀ a) := by
  intro a b ha hab hbk
  induction hab with
  | refl => exact le_rfl
  | @step m ham ih =>
    have hdec := elemAEGD_one_step_descent hsmooth hL hpos hη θ₀
      (hstep m (ha.trans ham) (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hbk))
    have hnonpos : ∑ i : Fin n, -(elemAEGDStepSize f c η θ₀ m i / 2) *
        gradient f (elemAEGDIter f c η θ₀ m) i ^ 2 ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ by
        have h1 := elemAEGDStepSize_nonneg f c hη.le θ₀ m i
        have h2 : 0 ≤ gradient f (elemAEGDIter f c η θ₀ m) i ^ 2 := sq_nonneg _
        nlinarith
    exact (by linarith : f (elemAEGDIter f c η θ₀ (m + 1)) ≤ f (elemAEGDIter f c η θ₀ m)).trans
      (ih (Nat.le_of_succ_le hbk))

private lemma elemAEGD_stepSize_ge_minEnergy [NeZero n] {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {L c η : ℝ} (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f)) (hL : 0 < L)
    (hpos : ∀ θ, 0 < f θ + c) (hη : 0 < η) (θ₀ : EuclideanSpace ℝ (Fin n)) {k₀ k : ℕ}
    (hstep : ∀ j, k₀ ≤ j → j < k → ∀ i : Fin n, elemAEGDStepSize f c η θ₀ j i ≤ 1 / L)
    {j : ℕ} (hj₀ : k₀ ≤ j) (hjk : j < k) (i : Fin n) :
    η * elemAEGDMinEnergy f c η θ₀ k /
        elemAEGDObjectiveRoot f c (elemAEGDIter f c η θ₀ k₀) ≤
      elemAEGDStepSize f c η θ₀ j i := by
  rw [elemAEGDStepSize_def]
  have hfj := elemAEGD_iter_objective_antitone hsmooth hL hpos hη θ₀ hstep le_rfl hj₀ hjk.le
  have hgj := Real.sqrt_le_sqrt (by linarith : f (elemAEGDIter f c η θ₀ j) + c ≤
    f (elemAEGDIter f c η θ₀ k₀) + c)
  have hgj_pos := elemAEGDObjectiveRoot_pos (hpos (elemAEGDIter f c η θ₀ j))
  have hr_le : elemAEGDMinEnergy f c η θ₀ k ≤ elemAEGDEnergy f c η θ₀ (j + 1) i :=
    (elemAEGDMinEnergy_le f c η θ₀ k i).trans (elemAEGDEnergy_antitone f c hη.le θ₀ i hjk)
  exact div_le_div₀ (mul_nonneg hη.le (elemAEGDEnergy_pos (hpos θ₀) hη.le (j + 1) i).le)
    (mul_le_mul_of_nonneg_left hr_le hη.le) hgj_pos hgj

/-- **Posterior linear convergence under Polyak–Łojasiewicz (`L`-smooth)**: if `f` is `μ`-PL
with minimizer value `f θStar` and `L`-Lipschitz gradient, and coordinate step sizes satisfy
`η_{ij} ≤ 1 / L` on `[k_0, k)`, then
`f(θ_k) - f(θ^*) ≤ \exp(-c_0 (k - k_0) \min_i r_{k,i}) (f(θ_{k_0}) - f(θ^*))`. -/
theorem elemAEGD_pl_convergence [NeZero n] {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ L c η : ℝ} {θStar θ₀ : EuclideanSpace ℝ (Fin n)}
    (hpl : TauCeti.IsPolyakLojasiewicz μ (f θStar) f (gradient f))
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f)) (hL : 0 < L)
    (hpos : ∀ θ, 0 < f θ + c) (hη : 0 < η) {k₀ k : ℕ} (hk : k₀ ≤ k)
    (hstep : ∀ j, k₀ ≤ j → j < k → ∀ i : Fin n, elemAEGDStepSize f c η θ₀ j i ≤ 1 / L) :
    f (elemAEGDIter f c η θ₀ k) - f θStar ≤
      Real.exp (-elemAEGDC0 μ η f c (elemAEGDIter f c η θ₀ k₀) * (k - k₀ : ℕ) *
          elemAEGDMinEnergy f c η θ₀ k) *
        (f (elemAEGDIter f c η θ₀ k₀) - f θStar) := by
  have hsub_nn := hpl.sub_nonneg (elemAEGDIter f c η θ₀ k₀)
  rcases hsub_nn.eq_or_lt with hzero | hstrict
  · have hfk := elemAEGD_iter_objective_antitone hsmooth hL hpos hη θ₀ hstep le_rfl hk le_rfl
    have hfk0 : f (elemAEGDIter f c η θ₀ k) - f θStar = 0 :=
      le_antisymm (by linarith) (hpl.sub_nonneg _)
    rw [hfk0, ← hzero, mul_zero]
  · set mBar : ℝ := η * elemAEGDMinEnergy f c η θ₀ k /
      elemAEGDObjectiveRoot f c (elemAEGDIter f c η θ₀ k₀)
    have hmBar_le : ∀ j, k₀ ≤ j → j < k →
        f (elemAEGDIter f c η θ₀ (j + 1)) - f θStar ≤
          Real.exp (-μ * mBar) * (f (elemAEGDIter f c η θ₀ j) - f θStar) := by
      intro j hj₀ hjk
      have hdesc := elemAEGD_one_step_descent hsmooth hL hpos hη θ₀ (hstep j hj₀ hjk)
      have hsum_step : ∑ i : Fin n, -(elemAEGDStepSize f c η θ₀ j i / 2) *
          gradient f (elemAEGDIter f c η θ₀ j) i ^ 2 ≤
          -(mBar / 2) * ‖gradient f (elemAEGDIter f c η θ₀ j)‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi := elemAEGD_stepSize_ge_minEnergy hsmooth hL hpos hη θ₀ hstep hj₀ hjk i
        have hsq : 0 ≤ gradient f (elemAEGDIter f c η θ₀ j) i ^ 2 := sq_nonneg _
        nlinarith
      have hplj := hpl.two_mul_sub_le_norm_sq (elemAEGDIter f c η θ₀ j)
      have hmBar_nn : 0 ≤ mBar := div_nonneg (mul_nonneg hη.le
        (elemAEGDMinEnergy_pos (hpos θ₀) hη.le k).le) (elemAEGDObjectiveRoot_nonneg f c _)
      have hone : f (elemAEGDIter f c η θ₀ (j + 1)) - f θStar ≤
          (1 - μ * mBar) * (f (elemAEGDIter f c η θ₀ j) - f θStar) := by nlinarith
      exact hone.trans (mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (-μ * mBar)]) (hpl.sub_nonneg _))
    have hind : ∀ t : ℕ, k₀ + t ≤ k →
        f (elemAEGDIter f c η θ₀ (k₀ + t)) - f θStar ≤
          Real.exp (-μ * mBar * (t : ℝ)) * (f (elemAEGDIter f c η θ₀ k₀) - f θStar) := by
      intro t ht
      induction t with
      | zero => simp
      | succ t ih =>
        have hstep_t := hmBar_le (k₀ + t) (Nat.le_add_right k₀ t)
          (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) ht)
        calc
          f (elemAEGDIter f c η θ₀ (k₀ + (t + 1))) - f θStar
              ≤ Real.exp (-μ * mBar) *
                  (Real.exp (-μ * mBar * (t : ℝ)) *
                    (f (elemAEGDIter f c η θ₀ k₀) - f θStar)) :=
                hstep_t.trans (mul_le_mul_of_nonneg_left
                  (ih (Nat.le_of_succ_le ht)) (Real.exp_pos _).le)
          _ = Real.exp (-μ * mBar * ((t + 1 : ℕ) : ℝ)) *
                (f (elemAEGDIter f c η θ₀ k₀) - f θStar) := by
              rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
    have hfinal := hind (k - k₀) (by omega)
    rw [Nat.add_sub_cancel' hk] at hfinal
    refine hfinal.trans_eq ?_
    congr 2
    rw [elemAEGDC0_def]; simp only [mBar]; ring

/-- **Posterior sublinear `O(1 / k)` convergence for convex `L`-smooth objectives**: if `f` is
convex on `Set.univ`, `L`-smooth with global minimizer `θStar`, and `η_{ij} ≤ 1 / L` on
`[k_0, k)` (`k_0 < k`), then
`f(θ_k) - f(θ^*) ≤ c_1 * max_{k_0 ≤ j < k} ‖θ_j - θ^*‖^2 / ((k - k_0) * min_i r_{k,i})`. -/
theorem elemAEGD_convex_convergence [NeZero n] {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {L c η : ℝ} {θStar θ₀ : EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hL : 0 < L) (hmin : IsMinOn f Set.univ θStar) (hpos : ∀ θ, 0 < f θ + c) (hη : 0 < η)
    {k₀ k : ℕ} (hk : k₀ < k)
    (hstep : ∀ j, k₀ ≤ j → j < k → ∀ i : Fin n, elemAEGDStepSize f c η θ₀ j i ≤ 1 / L) :
    f (elemAEGDIter f c η θ₀ k) - f θStar ≤
      elemAEGDC1 η f c (elemAEGDIter f c η θ₀ k₀) *
          ((Finset.Ico k₀ k).sup' (Finset.nonempty_Ico.2 hk)
            (fun j ↦ ‖elemAEGDIter f c η θ₀ j - θStar‖ ^ 2)) /
        (((k - k₀ : ℕ) : ℝ) * elemAEGDMinEnergy f c η θ₀ k) := by
  set θ := elemAEGDIter f c η θ₀
  set w : ℕ → ℝ := fun j ↦ f (θ j) - f θStar
  set D : ℝ := (Finset.Ico k₀ k).sup' (Finset.nonempty_Ico.2 hk) (fun j ↦ ‖θ j - θStar‖ ^ 2)
  set mBar : ℝ := elemAEGDMinEnergy f c η θ₀ k / elemAEGDC1 η f c (θ k₀)
  have hrmin_pos := elemAEGDMinEnergy_pos (hpos θ₀) hη.le k
  have hc1_pos : 0 < elemAEGDC1 η f c (θ k₀) :=
    div_pos (elemAEGDObjectiveRoot_pos (hpos (θ k₀))) hη
  have hmBar_pos : 0 < mBar := div_pos hrmin_pos hc1_pos
  have hmBar_eq : mBar = η * elemAEGDMinEnergy f c η θ₀ k / elemAEGDObjectiveRoot f c (θ k₀) := by
    simp only [mBar, elemAEGDC1_def]
    have h1 : elemAEGDObjectiveRoot f c (θ k₀) ≠ 0 := (elemAEGDObjectiveRoot_pos (hpos (θ k₀))).ne'
    have h2 : η ≠ 0 := hη.ne'
    field_simp
  have hw_nn : ∀ j, 0 ≤ w j := fun j ↦ sub_nonneg.2 (hmin (Set.mem_univ _))
  have hD_nn : 0 ≤ D :=
    (sq_nonneg _).trans (Finset.le_sup' (fun j ↦ ‖θ j - θStar‖ ^ 2) (Finset.left_mem_Ico.2 hk))
  have hk_sub_pos : (0 : ℝ) < (k - k₀ : ℕ) := Nat.cast_pos.2 (Nat.sub_pos_of_lt hk)
  rcases (hw_nn k).eq_or_lt with hwk0 | hwk_pos
  · rw [show f (θ k) - f θStar = w k from rfl, ← hwk0]
    exact div_nonneg (mul_nonneg hc1_pos.le hD_nn) (mul_nonneg hk_sub_pos.le hrmin_pos.le)
  · have hw_anti : ∀ {a b : ℕ}, k₀ ≤ a → a ≤ b → b ≤ k → w b ≤ w a := fun ha hab hbk ↦
      sub_le_sub_right (elemAEGD_iter_objective_antitone hsmooth hL hpos hη θ₀ hstep ha hab hbk) _
    have hw_pos : ∀ j, k₀ ≤ j → j ≤ k → 0 < w j := fun j hj₀ hjk ↦
      hwk_pos.trans_le (hw_anti hj₀ hjk le_rfl)
    have hD_pos : 0 < D := by
      rcases hD_nn.eq_or_lt with hD0 | hDpos
      · exfalso
        have h0_le : ‖θ k₀ - θStar‖ ^ 2 ≤ D :=
          Finset.le_sup' (fun j ↦ ‖θ j - θStar‖ ^ 2) (Finset.left_mem_Ico.2 hk)
        rw [← hD0] at h0_le
        have hθeq : θ k₀ = θStar :=
          sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm h0_le (sq_nonneg _))))
        exact (hw_pos k₀ le_rfl hk.le).ne' (by simp [w, hθeq])
      · exact hDpos
    have hm_ge : ∀ j, k₀ ≤ j → j < k → ∀ i : Fin n, mBar ≤ elemAEGDStepSize f c η θ₀ j i :=
      fun j hj₀ hjk i ↦ hmBar_eq ▸
        elemAEGD_stepSize_ge_minEnergy hsmooth hL hpos hη θ₀ hstep hj₀ hjk i
    have hbase : 2 * mBar / D ≤ 1 / w (k₀ + 1) := by
      have hdesc0 := hsmooth.apply_le_add_inner_add_div_norm_sq (θ k₀) (θ (k₀ + 1))
      have hdiff0 : ∀ i : Fin n, θ (k₀ + 1) i - θ k₀ i =
          -elemAEGDStepSize f c η θ₀ k₀ i * gradient f (θ k₀) i := fun i ↦ by
        have hupd := elemAEGDIter_succ_apply_eq_sub_stepSize_mul_grad η θ₀
          (hsmooth.hasFDerivAt (θ k₀)).differentiableAt (hpos (θ k₀)) i
        change θ (k₀ + 1) i = θ k₀ i - elemAEGDStepSize f c η θ₀ k₀ i * gradient f (θ k₀) i
          at hupd
        linarith
      have hsum_quad : ⟪gradient f (θ k₀), θ (k₀ + 1) - θ k₀⟫ +
            (L / 2) * ‖θ (k₀ + 1) - θ k₀‖ ^ 2 ≤
          ⟪gradient f (θ k₀), θStar - θ k₀⟫ + (1 / (2 * mBar)) * ‖θ k₀ - θStar‖ ^ 2 := by
        rw [PiLp.inner_apply, PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq,
          EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        set s := elemAEGDStepSize f c η θ₀ k₀ i
        set g := gradient f (θ k₀) i
        set d := θStar i - θ k₀ i
        have hs_pos := elemAEGDStepSize_pos hη (hpos θ₀) (hpos (θ k₀)) i
        have hm_le := hm_ge k₀ le_rfl hk i
        have hs0 : s ≠ 0 := hs_pos.ne'
        have hLhalf : L / 2 ≤ 1 / (2 * s) := by
          rw [div_le_div_iff₀ two_pos (by positivity)]
          have hmul := mul_le_mul_of_nonneg_left (hstep k₀ le_rfl hk i) hL.le
          rw [mul_one_div_cancel hL.ne'] at hmul; linarith
        have h1 : g * (-s * g) + L / 2 * (-s * g) ^ 2 ≤ -(s / 2) * g ^ 2 := by
          have hle : g * (-s * g) + L / 2 * (-s * g) ^ 2 ≤
              g * (-s * g) + 1 / (2 * s) * (-s * g) ^ 2 := by nlinarith [sq_nonneg (-s * g)]
          have heq : g * (-s * g) + 1 / (2 * s) * (-s * g) ^ 2 = -(s / 2) * g ^ 2 := by
            field_simp; ring
          linarith
        have h2 : -(s / 2) * g ^ 2 ≤ g * d + (1 / (2 * s)) * d ^ 2 := by
          have hsq : 0 ≤ (1 / (2 * s)) * (d + s * g) ^ 2 := by positivity
          have hid : (1 / (2 * s)) * (d + s * g) ^ 2 =
              g * d + (1 / (2 * s)) * d ^ 2 - (-(s / 2) * g ^ 2) := by field_simp; ring
          linarith
        have h3 : (1 / (2 * s)) * d ^ 2 ≤ (1 / (2 * mBar)) * d ^ 2 :=
          mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) (by linarith))
            (sq_nonneg d)
        rw [real_inner_eq_re_inner, real_inner_eq_re_inner, RCLike.re_to_real, RCLike.re_to_real]
        change (θ (k₀ + 1) i - θ k₀ i) * g + L / 2 * (θ (k₀ + 1) i - θ k₀ i) ^ 2 ≤
          d * g + 1 / (2 * mBar) * (θ k₀ i - θStar i) ^ 2
        rw [hdiff0 i, show (θ k₀ i - θStar i) ^ 2 = d ^ 2 by ring]
        linarith
      have hconv0 := hconv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt (θ k₀)) θStar
      have hD0 : ‖θ k₀ - θStar‖ ^ 2 ≤ D :=
        Finset.le_sup' (fun j ↦ ‖θ j - θStar‖ ^ 2) (Finset.left_mem_Ico.2 hk)
      have hwk1_le : w (k₀ + 1) ≤ (1 / (2 * mBar)) * D :=
        (by dsimp only [w]; linarith : w (k₀ + 1) ≤ (1 / (2 * mBar)) * ‖θ k₀ - θStar‖ ^ 2).trans
          (mul_le_mul_of_nonneg_left hD0 (by positivity))
      have hwk1_pos := hw_pos (k₀ + 1) (Nat.le_succ k₀) hk
      rw [div_le_div_iff₀ hD_pos hwk1_pos]
      have hmul := mul_le_mul_of_nonneg_left hwk1_le (by positivity : 0 ≤ 2 * mBar)
      have hm0 : 2 * mBar ≠ 0 := by positivity
      field_simp at hmul ⊢; linarith
    have htrans : ∀ j, k₀ + 1 ≤ j → j + 1 < k → mBar / D ≤ 1 / w (j + 1) - 1 / w j := by
      intro j hj₀ hjpk
      have hjk : j < k := Nat.lt_of_succ_lt hjpk
      have hj_ge : k₀ ≤ j := (Nat.le_succ k₀).trans hj₀
      have hbreg := TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman hL hconv
        hsmooth.hasFDerivAt hsmooth.apply_le_add_inner_add_div_norm_sq (θ (j + 1)) (θ j)
      have hdiff_j : ∀ i : Fin n, θ j i - θ (j + 1) i =
          elemAEGDStepSize f c η θ₀ j i * gradient f (θ j) i := fun i ↦ by
        have hupd := elemAEGDIter_succ_apply_eq_sub_stepSize_mul_grad η θ₀
          (hsmooth.hasFDerivAt (θ j)).differentiableAt (hpos (θ j)) i
        change θ (j + 1) i = θ j i - elemAEGDStepSize f c η θ₀ j i * gradient f (θ j) i at hupd
        linarith
      have hgrad_sum : (mBar / 2) * (‖gradient f (θ j)‖ ^ 2 + ‖gradient f (θ (j + 1))‖ ^ 2) ≤
          ⟪gradient f (θ (j + 1)), θ j - θ (j + 1)⟫ +
            1 / (2 * L) * ‖gradient f (θ j) - gradient f (θ (j + 1))‖ ^ 2 := by
        rw [PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
          EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        set s := elemAEGDStepSize f c η θ₀ j i
        set gj := gradient f (θ j) i
        set gn := gradient f (θ (j + 1)) i
        have hms := hm_ge j hj_ge hjk i
        have hs_le : s / 2 ≤ 1 / (2 * L) := by
          rw [div_le_div_iff₀ two_pos (by positivity)]
          have hmul := mul_le_mul_of_nonneg_left (hstep j hj_ge hjk i) hL.le
          rw [mul_one_div_cancel hL.ne'] at hmul; linarith
        have hid : s * gn * gj + (s / 2) * (gj - gn) ^ 2 = (s / 2) * (gj ^ 2 + gn ^ 2) := by ring
        have h1 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hms zero_le_two)
          (by positivity : 0 ≤ gj ^ 2 + gn ^ 2)
        have h2 := mul_le_mul_of_nonneg_right hs_le (sq_nonneg (gj - gn))
        rw [real_inner_eq_re_inner, RCLike.re_to_real]
        change mBar / 2 * (gj ^ 2 + gn ^ 2) ≤
          (θ j i - θ (j + 1) i) * gn + 1 / (2 * L) * (gj - gn) ^ 2
        rw [hdiff_j i]; linarith
      have hgap : (mBar / 2) * (‖gradient f (θ j)‖ ^ 2 + ‖gradient f (θ (j + 1))‖ ^ 2) ≤
          w j - w (j + 1) := by dsimp only [w]; linarith
      have hgrad_lb : ∀ r, k₀ ≤ r → r < k → w r ^ 2 / D ≤ ‖gradient f (θ r)‖ ^ 2 := by
        intro r hr₀ hrk
        have hcvr := hconv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt (θ r)) θStar
        have hwr_le : w r ≤ ‖gradient f (θ r)‖ * ‖θ r - θStar‖ :=
          (by rw [show θ r - θStar = -(θStar - θ r) by abel, inner_neg_right]
              dsimp only [w]; linarith :
            w r ≤ ⟪gradient f (θ r), θ r - θStar⟫).trans (real_inner_le_norm _ _)
        have hDr := Finset.le_sup' (fun m ↦ ‖θ m - θStar‖ ^ 2) (Finset.mem_Ico.2 ⟨hr₀, hrk⟩)
        have hsq := pow_le_pow_left₀ (hw_nn r) hwr_le 2
        rw [mul_pow] at hsq
        exact (div_le_iff₀ hD_pos).2 (hsq.trans (mul_le_mul_of_nonneg_left hDr (sq_nonneg _)))
      have hprod : (mBar / D) * (w j * w (j + 1)) ≤ w j - w (j + 1) := by
        have hsq_sum : 2 * (w j * w (j + 1)) ≤ w j ^ 2 + w (j + 1) ^ 2 := by
          nlinarith [sq_nonneg (w j - w (j + 1))]
        have hdiv : 2 * (w j * w (j + 1)) / D ≤
            ‖gradient f (θ j)‖ ^ 2 + ‖gradient f (θ (j + 1))‖ ^ 2 :=
          ((div_le_div_of_nonneg_right hsq_sum hD_pos.le).trans_eq (add_div _ _ _)).trans
            (add_le_add (hgrad_lb j hj_ge hjk) (hgrad_lb (j + 1) (Nat.le_succ_of_le hj_ge) hjpk))
        have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ mBar / 2)
        have hleft : (mBar / 2) * (2 * (w j * w (j + 1)) / D) = (mBar / D) * (w j * w (j + 1)) := by
          ring
        linarith
      have hwj_pos := hw_pos j hj_ge hjk.le
      have hwn_pos := hw_pos (j + 1) (Nat.le_succ_of_le hj_ge) hjpk.le
      have hdiv_w := div_le_div_of_nonneg_right hprod (mul_pos hwj_pos hwn_pos).le
      have hwj0 : w j ≠ 0 := hwj_pos.ne'
      have hwn0 : w (j + 1) ≠ 0 := hwn_pos.ne'
      have hlhs : (mBar / D) * (w j * w (j + 1)) / (w j * w (j + 1)) = mBar / D := by field_simp
      have hrhs : (w j - w (j + 1)) / (w j * w (j + 1)) = 1 / w (j + 1) - 1 / w j := by field_simp
      linarith
    have hind : ∀ t : ℕ, k₀ + 1 + t < k → ((t + 2 : ℕ) : ℝ) * mBar / D ≤ 1 / w (k₀ + 1 + t) := by
      intro t ht
      induction t with
      | zero => simpa [mul_div_assoc] using hbase
      | succ t ih =>
        have htr := htrans (k₀ + 1 + t) (Nat.le_add_right _ t) (by omega)
        have hih := ih (Nat.lt_of_succ_lt ht)
        have hadd : ((t + 1 + 2 : ℕ) : ℝ) * mBar / D =
            ((t + 2 : ℕ) : ℝ) * mBar / D + mBar / D := by push_cast; ring
        rw [add_assoc (k₀ + 1) t 1] at htr
        linarith
    have hinv_k : ((k - k₀ : ℕ) : ℝ) * mBar / D ≤ 1 / w k := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with hk1 | hk2
      · rw [← hk1, show k₀.succ - k₀ = 1 by omega, show k₀.succ = k₀ + 1 from rfl]
        exact (div_le_div_of_nonneg_right (by simp; linarith : ((1 : ℕ) : ℝ) * mBar ≤ 2 * mBar)
          hD_pos.le).trans hbase
      · set t : ℕ := k - k₀ - 2
        have hstep_inv := hind t (by omega)
        rw [show k₀ + 1 + t = k - 1 by omega,
          show ((t + 2 : ℕ) : ℝ) = ((k - k₀ : ℕ) : ℝ) by congr 1; omega] at hstep_inv
        exact hstep_inv.trans
          (one_div_le_one_div_of_le hwk_pos (hw_anti (by omega) (by omega) le_rfl))
    rw [div_le_div_iff₀ hD_pos hwk_pos] at hinv_k
    rw [le_div_iff₀ (mul_pos hk_sub_pos hrmin_pos)]
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith : w k * (((k - k₀ : ℕ) : ℝ) * mBar) ≤ D) hc1_pos.le
    have hc10 : elemAEGDC1 η f c (θ k₀) ≠ 0 := hc1_pos.ne'
    have hswap : elemAEGDC1 η f c (θ k₀) * (w k * (((k - k₀ : ℕ) : ℝ) * mBar)) =
        w k * (((k - k₀ : ℕ) : ℝ) * elemAEGDMinEnergy f c η θ₀ k) := by
      simp only [mBar]; field_simp
    linarith

end ConvergenceRates

/-! ### Strong convexity: 2D counterexample to norm contraction and sharp repairs -/

section StrongConvexity

variable {n : ℕ}

/-- Coupled 2D strongly convex quadratic witness `f(x_0, x_1) = x_0^2 - 3 x_0 x_1 + (5 / 2) x_1^2`,
which is `1/10`-strongly convex, `7`-smooth, and nonnegative with unique minimizer `0`, yet
exhibits one-step Euclidean norm expansion under element-wise AEGD with `η_{ik} ≤ 2 / (α + L)`. -/
def elemAEGDStrongConvexCounterexampleObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0 ^ 2 - 3 * x 0 * x 1 + (5 / 2 : ℝ) * x 1 ^ 2

/-- Definitional formula for `elemAEGDStrongConvexCounterexampleObj`. -/
theorem elemAEGDStrongConvexCounterexampleObj_def (x : EuclideanSpace ℝ (Fin 2)) :
    elemAEGDStrongConvexCounterexampleObj x =
      x 0 ^ 2 - 3 * x 0 * x 1 + (5 / 2 : ℝ) * x 1 ^ 2 := rfl

private lemma elemAEGDStrongConvexCounterexampleObj_hasGradientAt
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt elemAEGDStrongConvexCounterexampleObj
      (!₂[2 * x 0 - 3 * x 1, -3 * x 0 + 5 * x 1]) x := by
  let L0 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let L1 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  have hL0 : HasFDerivAt L0 L0 x := L0.hasFDerivAt
  have hL1 : HasFDerivAt L1 L1 x := L1.hasFDerivAt
  have hf := ((hL0.pow 2).sub ((hL0.const_mul 3).mul hL1)).add ((hL1.pow 2).const_mul (5 / 2 : ℝ))
  change HasFDerivAt elemAEGDStrongConvexCounterexampleObj _ x at hf
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hf.congr_fderiv ?_
  ext v
  rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, EuclideanSpace.coe_proj, L0, L1,
    nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
  change (2 * x.ofLp 0 * v.ofLp 0 - (3 * x.ofLp 0 * v.ofLp 1 + x.ofLp 1 * (3 * v.ofLp 0))) +
      5 / 2 * (2 * x.ofLp 1 * v.ofLp 1) =
    v.ofLp 0 * (2 * x.ofLp 0 - 3 * x.ofLp 1) + v.ofLp 1 * (-3 * x.ofLp 0 + 5 * x.ofLp 1)
  ring

private lemma elemAEGDStrongConvexCounterexampleObj_gradient (x : EuclideanSpace ℝ (Fin 2)) :
    gradient elemAEGDStrongConvexCounterexampleObj x =
      !₂[2 * x 0 - 3 * x 1, -3 * x 0 + 5 * x 1] :=
  (elemAEGDStrongConvexCounterexampleObj_hasGradientAt x).gradient

/-- `elemAEGDStrongConvexCounterexampleObj` is `1/10`-strongly convex on `Set.univ`. -/
theorem elemAEGDStrongConvexCounterexampleObj_strongConvex :
    StrongConvexOn Set.univ (1 / 10 : ℝ) elemAEGDStrongConvexCounterexampleObj := by
  rw [strongConvexOn_iff_convex]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hnorm : ∀ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := fun z ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [smul_eq_mul, hnorm, elemAEGDStrongConvexCounterexampleObj_def, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  obtain rfl : b = 1 - a := eq_sub_of_add_eq (add_comm a b ▸ hab)
  have hpos_q : 0 ≤ a * (1 - a) * ((19 / 20 : ℝ) * ((x 0 - y 0) - (30 / 19 : ℝ) * (x 1 - y 1)) ^ 2
      + (31 / 380 : ℝ) * (x 1 - y 1) ^ 2) := by positivity
  linarith

/-- `elemAEGDStrongConvexCounterexampleObj` has `7`-Lipschitz gradient. -/
theorem elemAEGDStrongConvexCounterexampleObj_hasLipschitzGrad :
    TauCeti.HasLipschitzGrad 7 elemAEGDStrongConvexCounterexampleObj
      (gradient elemAEGDStrongConvexCounterexampleObj) := by
  refine ⟨by norm_num, fun x ↦ (elemAEGDStrongConvexCounterexampleObj_hasGradientAt x).gradient ▸
      (elemAEGDStrongConvexCounterexampleObj_hasGradientAt x).hasFDerivAt, fun x y ↦ ?_⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
    elemAEGDStrongConvexCounterexampleObj_gradient, elemAEGDStrongConvexCounterexampleObj_gradient,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 : 0 ≤ (6 * (x 0 - y 0) + (7 / 2 : ℝ) * (x 1 - y 1)) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (x 1 - y 1) ^ 2 := sq_nonneg _
  linarith

/-- `0` is a global minimizer of `elemAEGDStrongConvexCounterexampleObj`. -/
theorem elemAEGDStrongConvexCounterexampleObj_isMinOn :
    IsMinOn elemAEGDStrongConvexCounterexampleObj Set.univ 0 := fun x _ ↦ by
  change elemAEGDStrongConvexCounterexampleObj 0 ≤ elemAEGDStrongConvexCounterexampleObj x
  rw [elemAEGDStrongConvexCounterexampleObj_def, elemAEGDStrongConvexCounterexampleObj_def]
  simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    sub_zero, add_zero]
  nlinarith [sq_nonneg (x 0 - (3 / 2 : ℝ) * x 1), sq_nonneg (x 1)]

/-- Positivity `0 < elemAEGDStrongConvexCounterexampleObj θ + 2` for all `θ`. -/
theorem elemAEGDStrongConvexCounterexampleObj_add_two_pos (θ : EuclideanSpace ℝ (Fin 2)) :
    0 < elemAEGDStrongConvexCounterexampleObj θ + 2 := by
  have h0 : elemAEGDStrongConvexCounterexampleObj 0 ≤ elemAEGDStrongConvexCounterexampleObj θ :=
    elemAEGDStrongConvexCounterexampleObj_isMinOn (Set.mem_univ θ)
  have hval : elemAEGDStrongConvexCounterexampleObj 0 = 0 := by
    simp [elemAEGDStrongConvexCounterexampleObj_def]
  linarith

private lemma elemAEGDStrongConvexCounterexample_witness
    (θ₀ : EuclideanSpace ℝ (Fin 2)) (hθ0_0 : θ₀ 0 = 14) (hθ0_1 : θ₀ 1 = 14) :
    (∀ j, 0 ≤ j → j < 1 → ∀ i : Fin 2,
      elemAEGDStepSize elemAEGDStrongConvexCounterexampleObj 2 (1 / 4) θ₀ j i ≤
        2 / (1 / 10 + 7)) ∧
      Real.exp (-elemAEGDC2 (1 / 10) (1 / 4) elemAEGDStrongConvexCounterexampleObj 2
          (elemAEGDIter elemAEGDStrongConvexCounterexampleObj 2 (1 / 4) θ₀ 0) * ((1 - 0 : ℕ) : ℝ) *
          elemAEGDMinEnergy elemAEGDStrongConvexCounterexampleObj 2 (1 / 4) θ₀ 1) *
        ‖elemAEGDIter elemAEGDStrongConvexCounterexampleObj 2 (1 / 4) θ₀ 0 - 0‖ <
        ‖elemAEGDIter elemAEGDStrongConvexCounterexampleObj 2 (1 / 4) θ₀ 1 - 0‖ := by
  have hg0 : elemAEGDObjectiveRoot elemAEGDStrongConvexCounterexampleObj 2 θ₀ = 10 := by
    rw [elemAEGDObjectiveRoot_def, elemAEGDStrongConvexCounterexampleObj_def, hθ0_0, hθ0_1]
    have h100 : ((14 : ℝ) ^ 2 - 3 * 14 * 14 + 5 / 2 * 14 ^ 2 + 2) = 10 ^ 2 := by norm_num
    rw [h100, Real.sqrt_sq (by norm_num)]
  have hgrad_g0 :
      gradient (elemAEGDObjectiveRoot elemAEGDStrongConvexCounterexampleObj 2) θ₀ 0 = -7 / 10 ∧
      gradient (elemAEGDObjectiveRoot elemAEGDStrongConvexCounterexampleObj 2) θ₀ 1 = 7 / 5 := by
    have hd : DifferentiableAt ℝ elemAEGDStrongConvexCounterexampleObj θ₀ :=
      (elemAEGDStrongConvexCounterexampleObj_hasGradientAt θ₀).differentiableAt
    have hp := elemAEGDStrongConvexCounterexampleObj_add_two_pos θ₀
    constructor
    · rw [gradient_elemAEGDObjectiveRoot_apply hd hp 0,
        elemAEGDStrongConvexCounterexampleObj_gradient, hg0]
      change (2 * θ₀ 0 - 3 * θ₀ 1) / (2 * 10) = -7 / 10
      rw [hθ0_0, hθ0_1]; norm_num
    · rw [gradient_elemAEGDObjectiveRoot_apply hd hp 1,
        elemAEGDStrongConvexCounterexampleObj_gradient, hg0]
      change (-3 * θ₀ 0 + 5 * θ₀ 1) / (2 * 10) = 7 / 5
      rw [hθ0_0, hθ0_1]; norm_num
  constructor
  · intro j hj₀ hjk
    obtain rfl : j = 0 := by omega
    rw [Fin.forall_fin_two]
    constructor
    · rw [elemAEGDStepSize_def, elemAEGDEnergy_succ, elemAEGDEnergy_zero, elemAEGDIter_zero,
        hg0, hgrad_g0.1]
      norm_num
    · rw [elemAEGDStepSize_def, elemAEGDEnergy_succ, elemAEGDEnergy_zero, elemAEGDIter_zero,
        hg0, hgrad_g0.2]
      norm_num
  · have hexp_le : Real.exp (-elemAEGDC2 (1 / 10) (1 / 4) elemAEGDStrongConvexCounterexampleObj 2
        (elemAEGDIter elemAEGDStrongConvexCounterexampleObj 2 (1 / 4) θ₀ 0) * ((1 - 0 : ℕ) : ℝ) *
        elemAEGDMinEnergy elemAEGDStrongConvexCounterexampleObj 2 (1 / 4) θ₀ 1) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hc2_nn : 0 ≤ elemAEGDC2 (1 / 10) (1 / 4) elemAEGDStrongConvexCounterexampleObj 2
          (elemAEGDIter elemAEGDStrongConvexCounterexampleObj 2 (1 / 4) θ₀ 0) := by
        rw [elemAEGDC2_def]
        exact div_nonneg (by norm_num) (elemAEGDObjectiveRoot_nonneg _ _ _)
      have hrmin_nn : 0 ≤ elemAEGDMinEnergy elemAEGDStrongConvexCounterexampleObj 2 (1 / 4) θ₀ 1 :=
        (elemAEGDMinEnergy_pos (elemAEGDStrongConvexCounterexampleObj_add_two_pos θ₀)
          (by norm_num) 1).le
      nlinarith
    have hnorm_lt : ‖elemAEGDIter elemAEGDStrongConvexCounterexampleObj 2 (1 / 4) θ₀ 0 - 0‖ <
        ‖elemAEGDIter elemAEGDStrongConvexCounterexampleObj 2 (1 / 4) θ₀ 1 - 0‖ := by
      rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), sub_zero, sub_zero,
        EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp only [elemAEGDIter_succ_apply, elemAEGDEnergy_succ, elemAEGDEnergy_zero,
        elemAEGDIter_zero, hg0, hgrad_g0.1, hgrad_g0.2, hθ0_0, hθ0_1]
      norm_num
    have hmul_le : Real.exp (-elemAEGDC2 (1 / 10) (1 / 4) elemAEGDStrongConvexCounterexampleObj 2
        (elemAEGDIter elemAEGDStrongConvexCounterexampleObj 2 (1 / 4) θ₀ 0) * ((1 - 0 : ℕ) : ℝ) *
        elemAEGDMinEnergy elemAEGDStrongConvexCounterexampleObj 2 (1 / 4) θ₀ 1) *
        ‖elemAEGDIter elemAEGDStrongConvexCounterexampleObj 2 (1 / 4) θ₀ 0 - 0‖ ≤
        ‖elemAEGDIter elemAEGDStrongConvexCounterexampleObj 2 (1 / 4) θ₀ 0 - 0‖ :=
      mul_le_of_le_one_left (norm_nonneg _) hexp_le
    exact hmul_le.trans_lt hnorm_lt

/-- **Counterexample refuting verbatim Euclidean norm contraction**: on the `1/10`-strongly convex,
`7`-smooth 2D quadratic `elemAEGDStrongConvexCounterexampleObj` with `c = 2`, `η = 1 / 4`,
`θ_0 = !₂[14, 14]`, and `θ^* = 0`, all effective coordinate step sizes satisfy
`η_{i0} ≤ 2 / (α + L)`, yet `‖θ_1 - θ^*‖ > \exp(-c_2 * 1 * \min_i r_{1,i}) ‖θ_0 - θ^*‖`
(in fact `‖θ_1 - 0‖ > ‖θ_0 - 0‖`). -/
theorem not_elemAEGD_stronglyConvex_norm_contraction :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (α L c η : ℝ) (θStar θ₀ : EuclideanSpace ℝ (Fin 2))
      (k₀ k : ℕ), 0 < α ∧ 0 < L ∧ StrongConvexOn Set.univ α f ∧
      TauCeti.HasLipschitzGrad L f (gradient f) ∧ IsMinOn f Set.univ θStar ∧
      (∀ θ, 0 < f θ + c) ∧ 0 < η ∧ k₀ ≤ k ∧
      (∀ j, k₀ ≤ j → j < k → ∀ i : Fin 2,
        elemAEGDStepSize f c η θ₀ j i ≤ 2 / (α + L)) ∧
      Real.exp (-elemAEGDC2 α η f c (elemAEGDIter f c η θ₀ k₀) * (k - k₀ : ℕ) *
          elemAEGDMinEnergy f c η θ₀ k) *
        ‖elemAEGDIter f c η θ₀ k₀ - θStar‖ <
        ‖elemAEGDIter f c η θ₀ k - θStar‖ := by
  have hw := elemAEGDStrongConvexCounterexample_witness (!₂[14, 14]) rfl rfl
  exact ⟨elemAEGDStrongConvexCounterexampleObj, 1 / 10, 7, 2, 1 / 4, 0, !₂[14, 14], 0, 1,
    by norm_num, by norm_num, elemAEGDStrongConvexCounterexampleObj_strongConvex,
    elemAEGDStrongConvexCounterexampleObj_hasLipschitzGrad,
    elemAEGDStrongConvexCounterexampleObj_isMinOn,
    elemAEGDStrongConvexCounterexampleObj_add_two_pos, by norm_num, by norm_num, hw.1, hw.2⟩

private lemma hasGradientAt_separableSum {φ : Fin n → ℝ → ℝ}
    (hd : ∀ i : Fin n, ∀ t : ℝ, HasDerivAt (φ i) (deriv (φ i) t) t)
    (θ : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, φ i (x i))
      (WithLp.toLp 2 (fun i : Fin n ↦ deriv (φ i) (θ i))) θ := by
  have hf : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, φ i (x i))
      (∑ i : Fin n, (deriv (φ i) (θ i)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i) θ := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hcomp := (hd i (θ i)).hasFDerivAt.comp θ
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).hasFDerivAt
    refine hcomp.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    ring
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hf.congr_fderiv ?_
  ext v
  rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    EuclideanSpace.coe_proj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.toLp_apply]
  change deriv (φ i) (θ i) * v i = ⟪deriv (φ i) (θ i), v i⟫
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- **Sharp Repair A — Separable strongly convex objectives**: if `f(θ) = ∑ i, φ_i(θ_i)` where
each `φ_i : ℝ → ℝ` is `α`-strongly convex and `L`-smooth, then under `η_{ij} ≤ 2 / (α + L)` on
`[k_0, k)` the verbatim Euclidean norm contraction holds:
`‖θ_k - θ^*‖ ≤ \exp(-c_2 (k - k_0) \min_i r_{k,i}) ‖θ_{k_0} - θ^*‖`. -/
theorem elemAEGD_separable_stronglyConvex_convergence [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {φ : Fin n → ℝ → ℝ} {α L c η : ℝ}
    {θStar θ₀ : EuclideanSpace ℝ (Fin n)} (hsep : ∀ θ, f θ = ∑ i : Fin n, φ i (θ i))
    (hα : 0 < α) (hL : 0 < L)
    (hconv : ∀ i : Fin n, StrongConvexOn Set.univ α (φ i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (φ i) (deriv (φ i)))
    (hmin : IsMinOn f Set.univ θStar) (hpos : ∀ θ, 0 < f θ + c) (hη : 0 < η)
    {k₀ k : ℕ} (hk : k₀ ≤ k)
    (hstep : ∀ j, k₀ ≤ j → j < k → ∀ i : Fin n, elemAEGDStepSize f c η θ₀ j i ≤ 2 / (α + L)) :
    ‖elemAEGDIter f c η θ₀ k - θStar‖ ≤
      Real.exp (-elemAEGDC2 α η f c (elemAEGDIter f c η θ₀ k₀) * (k - k₀ : ℕ) *
          elemAEGDMinEnergy f c η θ₀ k) *
        ‖elemAEGDIter f c η θ₀ k₀ - θStar‖ := by
  have hd_φ : ∀ i : Fin n, ∀ t : ℝ, HasDerivAt (φ i) (deriv (φ i) t) t := fun i t ↦ by
    simpa [InnerProductSpace.toDual_apply_apply] using ((hsmooth i).hasFDerivAt t).hasDerivAt
  have hgrad_f : ∀ θ, gradient f θ = WithLp.toLp 2 (fun i : Fin n ↦ deriv (φ i) (θ i)) := by
    intro θ
    have hfn : f = fun x ↦ ∑ i : Fin n, φ i (x i) := funext hsep
    rw [hfn]
    exact (hasGradientAt_separableSum hd_φ θ).gradient
  have hgrad_star : ∀ i : Fin n, deriv (φ i) (θStar i) = 0 := by
    intro i
    have hzero : gradient f θStar = 0 := by
      have hfz : fderiv ℝ f θStar = 0 := (hmin.isLocalMin Filter.univ_mem).fderiv_eq_zero
      rw [gradient, hfz, map_zero]
    have hi := congrFun (congrArg WithLp.ofLp hzero) i
    simpa [hgrad_f θStar] using hi
  have hαL : α ≤ L := by
    have h1 := (hconv 0).add_inner_add_half_le_of_hasFDerivAt ((hsmooth 0).hasFDerivAt 0) (1 : ℝ)
    have h2 := (hsmooth 0).apply_le_add_inner_add_div_norm_sq 0 (1 : ℝ)
    simp only [sub_zero, norm_one, one_pow, mul_one, real_inner_eq_re_inner, RCLike.re_to_real]
      at h1 h2
    linarith
  have h2αL : 2 / (α + L) ≤ 2 / L :=
    div_le_div_of_nonneg_left zero_le_two hL (by linarith)
  have hdec_f : ∀ {a b : ℕ}, k₀ ≤ a → a ≤ b → b ≤ k →
      f (elemAEGDIter f c η θ₀ b) ≤ f (elemAEGDIter f c η θ₀ a) := by
    intro a b ha hab hbk
    induction hab with
    | refl => exact le_rfl
    | @step m ham ih =>
      have hm_lt : m < k := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hbk
      have hm_ge : k₀ ≤ m := ha.trans ham
      have hfstep : f (elemAEGDIter f c η θ₀ (m + 1)) ≤ f (elemAEGDIter f c η θ₀ m) := by
        rw [hsep, hsep]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        set s := elemAEGDStepSize f c η θ₀ m i
        have hupd := elemAEGDIter_succ_apply_eq_sub_stepSize_mul_grad η θ₀ (k := m)
          ((hasGradientAt_separableSum hd_φ (elemAEGDIter f c η θ₀ m)).congr_of_eventuallyEq
            (Eventually.of_forall hsep)).differentiableAt (hpos _) i
        rw [hgrad_f] at hupd
        dsimp only at hupd
        have hsm := (hsmooth i).apply_le_add_inner_add_div_norm_sq
          (elemAEGDIter f c η θ₀ m i) (elemAEGDIter f c η θ₀ (m + 1) i)
        have hs_nn := elemAEGDStepSize_nonneg f c hη.le θ₀ m i
        have hs_le : s ≤ 2 / L := (hstep m hm_ge hm_lt i).trans h2αL
        have hLs : L * s ≤ 2 := by
          have h := mul_le_mul_of_nonneg_left hs_le hL.le
          rwa [mul_div_cancel₀ _ hL.ne'] at h
        rw [hupd, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs] at hsm
        have hdiff_sub : elemAEGDIter f c η θ₀ m i - s * deriv (φ i) (elemAEGDIter f c η θ₀ m i) -
            elemAEGDIter f c η θ₀ m i = -s * deriv (φ i) (elemAEGDIter f c η θ₀ m i) := by ring
        rw [hdiff_sub] at hsm
        have hquad : -(s / 2) * (2 - L * s) * deriv (φ i) (elemAEGDIter f c η θ₀ m i) ^ 2 ≤ 0 := by
          have h12 : 0 ≤ (s / 2) * (2 - L * s) := mul_nonneg (by positivity) (by linarith)
          nlinarith [sq_nonneg (deriv (φ i) (elemAEGDIter f c η θ₀ m i))]
        have halg : -s * deriv (φ i) (elemAEGDIter f c η θ₀ m i) *
              deriv (φ i) (elemAEGDIter f c η θ₀ m i) +
            L / 2 * (-s * deriv (φ i) (elemAEGDIter f c η θ₀ m i)) ^ 2 =
            -(s / 2) * (2 - L * s) * deriv (φ i) (elemAEGDIter f c η θ₀ m i) ^ 2 := by ring
        rw [← hupd] at hsm
        linarith
      exact hfstep.trans (ih (Nat.le_of_succ_le hbk))
  set mBar : ℝ := η * elemAEGDMinEnergy f c η θ₀ k /
    elemAEGDObjectiveRoot f c (elemAEGDIter f c η θ₀ k₀)
  have hstep_norm : ∀ j, k₀ ≤ j → j < k →
      ‖elemAEGDIter f c η θ₀ (j + 1) - θStar‖ ≤
        Real.exp (-α * mBar) * ‖elemAEGDIter f c η θ₀ j - θStar‖ := by
    intro j hj₀ hjk
    have hfj := hdec_f le_rfl hj₀ hjk.le
    have hgj := Real.sqrt_le_sqrt (by linarith : f (elemAEGDIter f c η θ₀ j) + c ≤
      f (elemAEGDIter f c η θ₀ k₀) + c)
    have hm_le : ∀ i : Fin n, mBar ≤ elemAEGDStepSize f c η θ₀ j i := fun i ↦ by
      rw [elemAEGDStepSize_def]
      exact div_le_div₀ (mul_nonneg hη.le (elemAEGDEnergy_pos (hpos θ₀) hη.le (j + 1) i).le)
        (mul_le_mul_of_nonneg_left ((elemAEGDMinEnergy_le f c η θ₀ k i).trans
          (elemAEGDEnergy_antitone f c hη.le θ₀ i hjk)) hη.le)
        (elemAEGDObjectiveRoot_pos (hpos _)) hgj
    have hcoord_contr : ∀ i : Fin n,
        (elemAEGDIter f c η θ₀ (j + 1) i - θStar i) ^ 2 ≤
          Real.exp (-α * mBar) ^ 2 * (elemAEGDIter f c η θ₀ j i - θStar i) ^ 2 := by
      intro i
      set s := elemAEGDStepSize f c η θ₀ j i
      have hupd := elemAEGDIter_succ_apply_eq_sub_stepSize_mul_grad η θ₀ (k := j)
        ((hasGradientAt_separableSum hd_φ (elemAEGDIter f c η θ₀ j)).congr_of_eventuallyEq
          (Eventually.of_forall hsep)).differentiableAt (hpos _) i
      rw [hgrad_f] at hupd
      dsimp only at hupd
      have hcontr :=
        TauCeti.norm_gradStep_sub_le_of_strongConvexOn_of_hasLipschitzGrad_of_nontrivial
          hα hL (hconv i) (hsmooth i) (elemAEGDStepSize_nonneg f c hη.le θ₀ j i)
          (hstep j hj₀ hjk i) (elemAEGDIter f c η θ₀ j i) (θStar i)
      rw [hgrad_star i, smul_zero, sub_zero, smul_eq_mul, ← hupd] at hcontr
      have h1s_le : 1 - α * s ≤ Real.exp (-α * mBar) :=
        (by nlinarith [hm_le i] : 1 - α * s ≤ 1 - α * mBar).trans
          (by linarith [Real.add_one_le_exp (-α * mBar)])
      have habs : |elemAEGDIter f c η θ₀ (j + 1) i - θStar i| ≤
          Real.exp (-α * mBar) * |elemAEGDIter f c η θ₀ j i - θStar i| := by
        simpa [Real.norm_eq_abs] using hcontr.trans
          (mul_le_mul_of_nonneg_right h1s_le (abs_nonneg _))
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      simpa [mul_pow, sq_abs] using hsq
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)), mul_pow,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hcoord_contr i
  have hind : ∀ t : ℕ, k₀ + t ≤ k →
      ‖elemAEGDIter f c η θ₀ (k₀ + t) - θStar‖ ≤
        Real.exp (-α * mBar * (t : ℝ)) * ‖elemAEGDIter f c η θ₀ k₀ - θStar‖ := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have hst := hstep_norm (k₀ + t) (Nat.le_add_right k₀ t) (Nat.lt_of_lt_of_le
        (Nat.lt_succ_self _) ht)
      calc
        ‖elemAEGDIter f c η θ₀ (k₀ + (t + 1)) - θStar‖
            ≤ Real.exp (-α * mBar) *
                (Real.exp (-α * mBar * (t : ℝ)) * ‖elemAEGDIter f c η θ₀ k₀ - θStar‖) :=
              hst.trans (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le ht)) (Real.exp_pos _).le)
        _ = Real.exp (-α * mBar * ((t + 1 : ℕ) : ℝ)) *
              ‖elemAEGDIter f c η θ₀ k₀ - θStar‖ := by
            rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
  have hfinal := hind (k - k₀) (by omega)
  rw [Nat.add_sub_cancel' hk] at hfinal
  refine hfinal.trans_eq ?_
  congr 2
  rw [elemAEGDC2_def]; simp only [mBar]; ring

private lemma isPolyakLojasiewicz_of_strongConvexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {α : ℝ} {f : E → ℝ} {g : E → E} {θStar : E}
    (hα : 0 < α) (hconv : StrongConvexOn Set.univ α f)
    (hd : ∀ x, HasFDerivAt f (InnerProductSpace.toDual ℝ E (g x)) x)
    (hmin : IsMinOn f Set.univ θStar) :
    TauCeti.IsPolyakLojasiewicz α (f θStar) f g := by
  refine ⟨hα, fun x ↦ ⟨hmin (Set.mem_univ x), ?_⟩⟩
  have hsc := hconv.add_inner_add_half_le_of_hasFDerivAt (hd x) θStar
  have hcomp : 0 ≤ (α / 2) * ‖(x - θStar) - (1 / α) • g x‖ ^ 2 := by positivity
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by positivity),
    mul_pow] at hcomp
  have hexp : (α / 2) * (‖x - θStar‖ ^ 2 - 2 * ((1 / α) * ⟪x - θStar, g x⟫) +
      (1 / α) ^ 2 * ‖g x‖ ^ 2) =
      α / 2 * ‖x - θStar‖ ^ 2 - ⟪g x, x - θStar⟫ + (1 / (2 * α)) * ‖g x‖ ^ 2 := by
    have hα0 : α ≠ 0 := hα.ne'
    rw [real_inner_comm]
    field_simp
  rw [hexp] at hcomp
  rw [show θStar - x = -(x - θStar) by abel, inner_neg_right, norm_neg] at hsc
  have hsub : f x - f θStar ≤ (1 / (2 * α)) * ‖g x‖ ^ 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ 2 * α)
  have hα0 : α ≠ 0 := hα.ne'
  field_simp at hmul
  linarith

/-- **Sharp Repair B — General coupled strongly convex objectives**: if `f` is `α`-strongly convex
on `Set.univ` and `L`-smooth with minimizer `θStar`, and `η_{ij} ≤ 1 / L` on `[k_0, k)`, then
`‖θ_k - θ^*‖ ≤ \sqrt{L / α} \exp(-(c_2 / 2)(k - k_0) \min_i r_{k,i}) ‖θ_{k_0} - θ^*‖`. -/
theorem elemAEGD_stronglyConvex_convergence [NeZero n] {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {α L c η : ℝ} {θStar θ₀ : EuclideanSpace ℝ (Fin n)}
    (hα : 0 < α) (hL : 0 < L) (hconv : StrongConvexOn Set.univ α f)
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hmin : IsMinOn f Set.univ θStar) (hpos : ∀ θ, 0 < f θ + c) (hη : 0 < η)
    {k₀ k : ℕ} (hk : k₀ ≤ k)
    (hstep : ∀ j, k₀ ≤ j → j < k → ∀ i : Fin n, elemAEGDStepSize f c η θ₀ j i ≤ 1 / L) :
    ‖elemAEGDIter f c η θ₀ k - θStar‖ ≤
      Real.sqrt (L / α) *
          Real.exp (-(elemAEGDC2 α η f c (elemAEGDIter f c η θ₀ k₀) / 2) * (k - k₀ : ℕ) *
            elemAEGDMinEnergy f c η θ₀ k) *
        ‖elemAEGDIter f c η θ₀ k₀ - θStar‖ := by
  have hpl := isPolyakLojasiewicz_of_strongConvexOn hα hconv hsmooth.hasFDerivAt hmin
  have hobj := elemAEGD_pl_convergence hpl hsmooth hL hpos hη hk hstep
  have hlb : (α / 2) * ‖elemAEGDIter f c η θ₀ k - θStar‖ ^ 2 ≤
      f (elemAEGDIter f c η θ₀ k) - f θStar := by
    have hzero : gradient f θStar = 0 := by
      rw [gradient, (hmin.isLocalMin Filter.univ_mem).fderiv_eq_zero, map_zero]
    have hsc := hconv.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt θStar)
      (elemAEGDIter f c η θ₀ k)
    rw [hzero, inner_zero_left, add_zero] at hsc
    linarith
  have hub := hsmooth.sub_le_half_mul_norm_sub_sq_of_isMin hmin (elemAEGDIter f c η θ₀ k₀)
  set E : ℝ := elemAEGDC2 α η f c (elemAEGDIter f c η θ₀ k₀) * (k - k₀ : ℕ) *
    elemAEGDMinEnergy f c η θ₀ k
  have hc0_eq : -elemAEGDC0 α η f c (elemAEGDIter f c η θ₀ k₀) * (k - k₀ : ℕ) *
      elemAEGDMinEnergy f c η θ₀ k = -E := by
    simp only [E, elemAEGDC0_def, elemAEGDC2_def]; ring
  rw [hc0_eq] at hobj
  have hsq : ‖elemAEGDIter f c η θ₀ k - θStar‖ ^ 2 ≤
      (Real.sqrt (L / α) * Real.exp (-(E / 2)) * ‖elemAEGDIter f c η θ₀ k₀ - θStar‖) ^ 2 := by
    have hmul : (α / 2) * ‖elemAEGDIter f c η θ₀ k - θStar‖ ^ 2 ≤
        Real.exp (-E) * ((L / 2) * ‖elemAEGDIter f c η θ₀ k₀ - θStar‖ ^ 2) :=
      hlb.trans (hobj.trans (mul_le_mul_of_nonneg_left hub (Real.exp_pos _).le))
    have hdiv := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 2 / α)
    have hα0 : α ≠ 0 := hα.ne'
    have hsq_r : (Real.sqrt (L / α)) ^ 2 = L / α := Real.sq_sqrt (div_nonneg hL.le hα.le)
    have hexp_sq : Real.exp (-(E / 2)) ^ 2 = Real.exp (-E) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have heq1 : (2 / α) * ((α / 2) * ‖elemAEGDIter f c η θ₀ k - θStar‖ ^ 2) =
        ‖elemAEGDIter f c η θ₀ k - θStar‖ ^ 2 := by field_simp
    have heq2 : (2 / α) * (Real.exp (-E) * ((L / 2) * ‖elemAEGDIter f c η θ₀ k₀ - θStar‖ ^ 2)) =
        (Real.sqrt (L / α) * Real.exp (-(E / 2)) * ‖elemAEGDIter f c η θ₀ k₀ - θStar‖) ^ 2 := by
      rw [mul_pow, mul_pow, hsq_r, hexp_sq]; field_simp
    linarith
  have hfinal := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (Real.exp_pos _).le) (norm_nonneg _))).1 hsq
  refine hfinal.trans_eq ?_
  congr 3; simp only [E]; ring

end StrongConvexity

/-! ### Smoothness of the root objective and coordinate energy positivity threshold -/

section EnergyPositivity

variable {n : ℕ}

private lemma tendsto_sum_univ {α : Type*} [Fintype α] {u : ℕ → α → ℝ} {v : α → ℝ}
    (hu : ∀ l, Tendsto (fun k ↦ u k l) atTop (𝓝 (v l))) :
    Tendsto (fun k ↦ ∑ l : α, u k l) atTop (𝓝 (∑ l : α, v l)) := by
  classical
  induction (Finset.univ : Finset α) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hu a).add ih

/-- Smoothness constant `L_g = (1 / (2 g^*)) (L + G_∞^2 / (2 (g^*)^2))` of `g = \sqrt{f + c}`. -/
def elemAEGDSmoothConst (L G_inf gStar : ℝ) : ℝ :=
  (1 / (2 * gStar)) * (L + G_inf ^ 2 / (2 * gStar ^ 2))

/-- Definitional formula for `elemAEGDSmoothConst`. -/
theorem elemAEGDSmoothConst_def (L G_inf gStar : ℝ) :
    elemAEGDSmoothConst L G_inf gStar =
      (1 / (2 * gStar)) * (L + G_inf ^ 2 / (2 * gStar ^ 2)) := rfl

/-- Coordinate energy positivity step-size threshold
`\tilde τ = 2 g^* / (n L_g g(\theta_0)^2)`. -/
def elemAEGDTauTilde (n : ℕ) (L G_inf gStar g₀ : ℝ) : ℝ :=
  2 * gStar / (n * elemAEGDSmoothConst L G_inf gStar * g₀ ^ 2)

/-- Definitional formula for `elemAEGDTauTilde`. -/
theorem elemAEGDTauTilde_def (n : ℕ) (L G_inf gStar g₀ : ℝ) :
    elemAEGDTauTilde n L G_inf gStar g₀ =
      2 * gStar / (n * elemAEGDSmoothConst L G_inf gStar * g₀ ^ 2) := rfl

/-- **Lipschitz gradient of `g = \sqrt{f + c}`**: when `f` is `L`-smooth, bounded below by
`f θStar` with `0 < f θStar + c`, and `‖∇f(θ)‖ ≤ G_inf`, `elemAEGDObjectiveRoot f c` has
`elemAEGDSmoothConst L G_inf (elemAEGDObjectiveRoot f c θStar)`-Lipschitz gradient. -/
theorem elemAEGD_hasLipschitzGrad_objectiveRoot {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {L G_inf c : ℝ} {θStar : EuclideanSpace ℝ (Fin n)}
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f)) (hmin : ∀ θ, f θStar ≤ f θ)
    (hpos : 0 < f θStar + c) (hgrad : ∀ θ, ‖gradient f θ‖ ≤ G_inf) :
    TauCeti.HasLipschitzGrad
      (elemAEGDSmoothConst L G_inf (elemAEGDObjectiveRoot f c θStar))
      (elemAEGDObjectiveRoot f c) (gradient (elemAEGDObjectiveRoot f c)) := by
  have hGnn : 0 ≤ G_inf := (norm_nonneg _).trans (hgrad θStar)
  set g := elemAEGDObjectiveRoot f c
  set gStar := g θStar
  have hgStar_pos : 0 < gStar := elemAEGDObjectiveRoot_pos hpos
  have hg_pos : ∀ θ, 0 < g θ := fun θ ↦ elemAEGDObjectiveRoot_pos (by linarith [hmin θ])
  have hg_ge : ∀ θ, gStar ≤ g θ := fun θ ↦ Real.sqrt_le_sqrt (by linarith [hmin θ])
  have hLg_nn : 0 ≤ elemAEGDSmoothConst L G_inf gStar := by
    rw [elemAEGDSmoothConst_def]
    have hLnn : 0 ≤ L := hsmooth.nonneg
    positivity
  have hd : ∀ θ, HasFDerivAt g (InnerProductSpace.toDual ℝ _ (gradient g θ)) θ := fun θ ↦ by
    have hp : 0 < f θ + c := by linarith [hmin θ]
    have hg1 := hasGradientAt_elemAEGDObjectiveRoot (hsmooth.hasFDerivAt θ).hasGradientAt hp
    rw [← hg1.gradient] at hg1
    exact hg1.hasFDerivAt
  have hf_lip : ∀ x y : EuclideanSpace ℝ (Fin n), |f y - f x| ≤ G_inf * ‖y - x‖ := by
    intro x y
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x + t • (y - x)
    have hγ : ∀ t : ℝ, HasDerivAt γ (y - x) t := fun t ↦ by
      convert ((hasDerivAt_id' t).smul_const (y - x)).const_add x using 1
      exact (one_smul ℝ (y - x)).symm
    have hφ : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun s ↦ f (γ s)) ⟪gradient f (γ t), y - x⟫ (Icc (0 : ℝ) 1) t :=
      fun t _ ↦ ((hsmooth.hasFDerivAt (γ t)).comp_hasDerivAt t (hγ t)).hasDerivWithinAt
    have hbd : ∀ t ∈ Ico (0 : ℝ) 1, ‖⟪gradient f (γ t), y - x⟫‖ ≤ G_inf * ‖y - x‖ :=
      fun t _ ↦ (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hgrad (γ t)) (norm_nonneg _))
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01' hφ hbd
    simpa [γ, Real.norm_eq_abs] using hmvt
  refine ⟨hLg_nn, hd, fun x y ↦ ?_⟩
  have hgx_pos : 0 < g x := hg_pos x
  have hgy_pos : 0 < g y := hg_pos y
  have hfx_pos : 0 < f x + c := by linarith [hmin x]
  have hfy_pos : 0 < f y + c := by linarith [hmin y]
  have hgx_grad : gradient g x = (1 / (2 * g x)) • gradient f x :=
    gradient_elemAEGDObjectiveRoot (hsmooth.hasFDerivAt x).differentiableAt hfx_pos
  have hgy_grad : gradient g y = (1 / (2 * g y)) • gradient f y :=
    gradient_elemAEGDObjectiveRoot (hsmooth.hasFDerivAt y).differentiableAt hfy_pos
  have hsplit : gradient g x - gradient g y =
      ((g y - g x) / (2 * g x * g y)) • gradient f x +
        (1 / (2 * g y)) • (gradient f x - gradient f y) := by
    rw [hgx_grad, hgy_grad]
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hgx0 : g x ≠ 0 := hgx_pos.ne'
    have hgy0 : g y ≠ 0 := hgy_pos.ne'
    field_simp; ring
  have hg_lip : |g y - g x| ≤ G_inf / (2 * gStar) * ‖x - y‖ := by
    have hsq_diff : (g y - g x) * (g y + g x) = f y - f x := by
      have h1 : g x ^ 2 = f x + c := sq_elemAEGDObjectiveRoot hfx_pos.le
      have h2 : g y ^ 2 = f y + c := sq_elemAEGDObjectiveRoot hfy_pos.le
      nlinarith
    have hsum_pos : 0 < g y + g x := add_pos hgy_pos hgx_pos
    have hsum_ge : 2 * gStar ≤ g y + g x := by linarith [hg_ge x, hg_ge y]
    have habs_eq : |g y - g x| = |f y - f x| / (g y + g x) := by
      rw [← hsq_diff, abs_mul, abs_of_pos hsum_pos, mul_div_cancel_right₀ _ hsum_pos.ne']
    rw [habs_eq, norm_sub_rev x y]
    calc
      |f y - f x| / (g y + g x)
          ≤ (G_inf * ‖y - x‖) / (2 * gStar) :=
            div_le_div₀ (by positivity) (hf_lip x y) (by positivity) hsum_ge
      _ = G_inf / (2 * gStar) * ‖y - x‖ := by ring
  have hnorm_split : ‖gradient g x - gradient g y‖ ≤
      (|g y - g x| / (2 * g x * g y)) * ‖gradient f x‖ +
        (1 / (2 * g y)) * ‖gradient f x - gradient f y‖ := by
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * g x * g y)]
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hprod_ge : gStar ^ 2 ≤ g x * g y := by
    nlinarith [hg_ge x, hg_ge y, hgStar_pos]
  have ht1 : (|g y - g x| / (2 * g x * g y)) * ‖gradient f x‖ ≤
      (G_inf ^ 2 / (4 * gStar ^ 3)) * ‖x - y‖ := by
    have h1 : |g y - g x| / (2 * g x * g y) ≤
        (G_inf / (2 * gStar) * ‖x - y‖) / (2 * gStar ^ 2) :=
      div_le_div₀ (by positivity) hg_lip (by positivity) (by linarith)
    have h2 := mul_le_mul h1 (hgrad x) (norm_nonneg _) (by positivity)
    refine h2.trans_eq ?_
    have hg0 : gStar ≠ 0 := hgStar_pos.ne'
    field_simp; ring
  have ht2 : (1 / (2 * g y)) * ‖gradient f x - gradient f y‖ ≤
      (L / (2 * gStar)) * ‖x - y‖ := by
    have h1 : 1 / (2 * g y) ≤ 1 / (2 * gStar) :=
      one_div_le_one_div_of_le (by positivity) (by linarith [hg_ge y])
    have h2 := mul_le_mul h1 (hsmooth.2.2 x y) (norm_nonneg _) (by positivity)
    refine h2.trans_eq ?_; ring
  refine hnorm_split.trans ((add_le_add ht1 ht2).trans_eq ?_)
  rw [elemAEGDSmoothConst_def]
  have hg0 : gStar ≠ 0 := hgStar_pos.ne'
  field_simp; ring

/-- Positivity of `elemAEGDSmoothConst L G_inf gStar` when `0 ≤ L`, `0 < gStar`, and
`0 < L ∨ 0 < G_inf`. -/
theorem elemAEGDSmoothConst_pos {L G_inf gStar : ℝ} (hL : 0 ≤ L) (hg : 0 < gStar)
    (hpos : 0 < L ∨ 0 < G_inf) : 0 < elemAEGDSmoothConst L G_inf gStar := by
  rw [elemAEGDSmoothConst_def]
  rcases hpos with hL0 | hG0
  · exact mul_pos (by positivity) (add_pos_of_pos_of_nonneg hL0 (by positivity))
  · exact mul_pos (by positivity) (add_pos_of_nonneg_of_pos hL (by positivity))

/-- Positivity of `elemAEGDTauTilde n L G_inf gStar g₀` when `[NeZero n]`, `0 ≤ L`, `0 < gStar`,
`0 < g₀`, and `0 < L ∨ 0 < G_inf`. -/
theorem elemAEGDTauTilde_pos [NeZero n] {L G_inf gStar g₀ : ℝ} (hL : 0 ≤ L) (hg : 0 < gStar)
    (hg₀ : 0 < g₀) (hLg : 0 < L ∨ 0 < G_inf) :
    0 < elemAEGDTauTilde n L G_inf gStar g₀ := by
  rw [elemAEGDTauTilde_def]
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hLg_pos := elemAEGDSmoothConst_pos hL hg hLg
  positivity

/-- **Coordinate energy positivity threshold**: under `L`-smoothness, lower bound `f θStar ≤ f θ`
with `0 < f θStar + c`, bounded gradients `‖∇f(θ)‖ ≤ G_inf`, and `0 < L ∨ 0 < G_inf`, every
limiting coordinate energy strictly exceeds `g(θ^*)(1 - η / \tilde τ)` (and bounds `r_{k,i}` from
below): `g(θ^*)(1 - η / \tilde τ) < r_i^* ≤ r_{k,i}`. -/
theorem elemAEGD_energyLim_gt_threshold [NeZero n] {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {L G_inf c η : ℝ} {θStar θ₀ : EuclideanSpace ℝ (Fin n)}
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f)) (hmin : ∀ θ, f θStar ≤ f θ)
    (hpos : 0 < f θStar + c) (hgrad : ∀ θ, ‖gradient f θ‖ ≤ G_inf)
    (hLg : 0 < L ∨ 0 < G_inf) (hη : 0 < η)
    (k : ℕ) (i : Fin n) :
    elemAEGDObjectiveRoot f c θStar *
        (1 - η / elemAEGDTauTilde n L G_inf (elemAEGDObjectiveRoot f c θStar)
          (elemAEGDObjectiveRoot f c θ₀)) <
        elemAEGDEnergyLim f c η θ₀ i ∧
      elemAEGDEnergyLim f c η θ₀ i ≤ elemAEGDEnergy f c η θ₀ k i := by
  refine ⟨?_, elemAEGDEnergyLim_le f c hη.le θ₀ k i⟩
  set g := elemAEGDObjectiveRoot f c
  set gStar := g θStar
  set g₀ := g θ₀
  set Lg := elemAEGDSmoothConst L G_inf gStar
  set r := elemAEGDEnergy f c η θ₀
  set rLim := elemAEGDEnergyLim f c η θ₀
  have hgStar_pos : 0 < gStar := elemAEGDObjectiveRoot_pos hpos
  have hg₀_pos : 0 < g₀ := elemAEGDObjectiveRoot_pos (by linarith [hmin θ₀])
  have hLg_pos : 0 < Lg := elemAEGDSmoothConst_pos hsmooth.nonneg hgStar_pos hLg
  have hr0_eq : ∀ l : Fin n, r 0 l = g₀ := fun _ ↦ rfl
  have hg_smooth := elemAEGD_hasLipschitzGrad_objectiveRoot hsmooth hmin hpos hgrad
  have hstep_g : ∀ j : ℕ, g (elemAEGDIter f c η θ₀ (j + 1)) - g (elemAEGDIter f c η θ₀ j) ≤
      ∑ l : Fin n, (r (j + 1) l - r j l) +
        (η * Lg / 2) * ∑ l : Fin n, (r j l ^ 2 - r (j + 1) l ^ 2 - (r (j + 1) l - r j l) ^ 2) := by
    intro j
    have hdesc := hg_smooth.apply_le_add_inner_add_div_norm_sq
      (elemAEGDIter f c η θ₀ j) (elemAEGDIter f c η θ₀ (j + 1))
    have hin : ⟪gradient g (elemAEGDIter f c η θ₀ j),
        elemAEGDIter f c η θ₀ (j + 1) - elemAEGDIter f c η θ₀ j⟫ =
        ∑ l : Fin n, (r (j + 1) l - r j l) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      change (elemAEGDIter f c η θ₀ (j + 1) l - elemAEGDIter f c η θ₀ j l) *
          gradient g (elemAEGDIter f c η θ₀ j) l = r (j + 1) l - r j l
      rw [mul_comm]
      exact (elemAEGDEnergy_sub_eq f c hη.le θ₀ j l).symm
    have hnorm : (Lg / 2) * ‖elemAEGDIter f c η θ₀ (j + 1) - elemAEGDIter f c η θ₀ j‖ ^ 2 =
        (η * Lg / 2) * ∑ l : Fin n, (r j l ^ 2 - r (j + 1) l ^ 2 - (r (j + 1) l - r j l) ^ 2) := by
      rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hsq := elemAEGDEnergy_sq_succ f c hη θ₀ j l
      have hmul : η⁻¹ * (elemAEGDIter f c η θ₀ (j + 1) l - elemAEGDIter f c η θ₀ j l) ^ 2 =
          r j l ^ 2 - r (j + 1) l ^ 2 - (r (j + 1) l - r j l) ^ 2 := by
        dsimp only [r]; linarith
      have hη0 : η ≠ 0 := hη.ne'
      change Lg / 2 * (elemAEGDIter f c η θ₀ (j + 1) l - elemAEGDIter f c η θ₀ j l) ^ 2 =
        η * Lg / 2 * (r j l ^ 2 - r (j + 1) l ^ 2 - (r (j + 1) l - r j l) ^ 2)
      rw [← hmul]; field_simp
    linarith
  have hsumb : ∀ l : Fin n, Summable fun j : ℕ ↦ (r (j + 1) l - r j l) ^ 2 := by
    intro l
    refine summable_of_sum_range_le (c := g₀ ^ 2) (fun _ ↦ sq_nonneg _) fun K ↦ ?_
    have hprev : ∀ M : ℕ, ∑ j ∈ Finset.range M, (r (j + 1) l - r j l) ^ 2 ≤ g₀ ^ 2 - r M l ^ 2 := by
      intro M
      induction M with
      | zero => simp [hr0_eq l]
      | succ M ih =>
        rw [Finset.sum_range_succ]
        have hsqm := elemAEGDEnergy_sq_succ f c hη θ₀ M l
        have hnnm : 0 ≤ η⁻¹ * (elemAEGDIter f c η θ₀ (M + 1) l -
            elemAEGDIter f c η θ₀ M l) ^ 2 := by positivity
        have hstepm : (r (M + 1) l - r M l) ^ 2 ≤ r M l ^ 2 - r (M + 1) l ^ 2 := by
          dsimp only [r] at *; linarith
        linarith
    exact (hprev K).trans (by linarith [sq_nonneg (r K l)])
  have htel_k : ∀ K : ℕ,
      gStar - g₀ ≤ (∑ l : Fin n, r K l - n * g₀) +
        (η * Lg / 2) * (n * g₀ ^ 2 - ∑ l : Fin n, (r K l ^ 2 +
          ∑ j ∈ Finset.range K, (r (j + 1) l - r j l) ^ 2)) := by
    intro K
    have htel_g : ∀ M : ℕ, g (elemAEGDIter f c η θ₀ M) - g₀ =
        ∑ j ∈ Finset.range M,
          (g (elemAEGDIter f c η θ₀ (j + 1)) - g (elemAEGDIter f c η θ₀ j)) := fun M ↦ by
      induction M with
      | zero => simp [g₀]
      | succ M ih => rw [Finset.sum_range_succ, ← ih]; ring
    have htel_r : ∀ M : ℕ, ∀ l : Fin n, r M l - r 0 l =
        ∑ j ∈ Finset.range M, (r (j + 1) l - r j l) := fun M l ↦ by
      induction M with
      | zero => simp
      | succ M ih => rw [Finset.sum_range_succ, ← ih]; ring
    have htel_r2 : ∀ M : ℕ, ∀ l : Fin n, r 0 l ^ 2 - r M l ^ 2 =
        ∑ j ∈ Finset.range M, (r j l ^ 2 - r (j + 1) l ^ 2) := fun M l ↦ by
      induction M with
      | zero => simp
      | succ M ih => rw [Finset.sum_range_succ, ← ih]; ring
    have hsum_step : g (elemAEGDIter f c η θ₀ K) - g₀ ≤
        ∑ l : Fin n, (r K l - r 0 l) + (η * Lg / 2) *
          ∑ l : Fin n,
            (r 0 l ^ 2 - r K l ^ 2 - ∑ j ∈ Finset.range K, (r (j + 1) l - r j l) ^ 2) := by
      rw [htel_g K]
      have hle_sum : ∑ j ∈ Finset.range K,
            (g (elemAEGDIter f c η θ₀ (j + 1)) - g (elemAEGDIter f c η θ₀ j)) ≤
          ∑ j ∈ Finset.range K, (∑ l : Fin n, (r (j + 1) l - r j l) +
            (η * Lg / 2) * ∑ l : Fin n,
              (r j l ^ 2 - r (j + 1) l ^ 2 - (r (j + 1) l - r j l) ^ 2)) :=
        Finset.sum_le_sum fun j _ ↦ hstep_g j
      have htel_diff : ∀ l : Fin n,
          ∑ j ∈ Finset.range K, (r j l ^ 2 - r (j + 1) l ^ 2 - (r (j + 1) l - r j l) ^ 2) =
            r 0 l ^ 2 - r K l ^ 2 - ∑ j ∈ Finset.range K, (r (j + 1) l - r j l) ^ 2 := fun l ↦ by
        rw [Finset.sum_sub_distrib, ← htel_r2 K l]
      refine hle_sum.trans_eq ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ ↦ (htel_r K l).symm
      · congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ ↦ htel_diff l
    have hgStar_le : gStar ≤ g (elemAEGDIter f c η θ₀ K) :=
      Real.sqrt_le_sqrt (by linarith [hmin (elemAEGDIter f c η θ₀ K)])
    have hr0_sum : ∑ l : Fin n, r 0 l = (n : ℝ) * g₀ := by
      simp_rw [hr0_eq]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hr0_sq_sum : ∑ l : Fin n, r 0 l ^ 2 = (n : ℝ) * g₀ ^ 2 := by
      simp_rw [hr0_eq]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_sub_distrib, hr0_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      hr0_sq_sum] at hsum_step
    rw [Finset.sum_add_distrib]
    linarith
  have hlim_ineq : gStar - g₀ +
      (η * Lg / 2) * ∑ l : Fin n, (rLim l ^ 2 + ∑' j, (r (j + 1) l - r j l) ^ 2) ≤
      ∑ l : Fin n, rLim l - n * g₀ + (η * Lg / 2) * (n * g₀ ^ 2) := by
    have hL_tend : Tendsto (fun K : ℕ ↦
        (∑ l : Fin n, r K l - n * g₀) + (η * Lg / 2) * (n * g₀ ^ 2 -
          ∑ l : Fin n, (r K l ^ 2 + ∑ j ∈ Finset.range K, (r (j + 1) l - r j l) ^ 2)))
        atTop (𝓝 ((∑ l : Fin n, rLim l - n * g₀) + (η * Lg / 2) * (n * g₀ ^ 2 -
          ∑ l : Fin n, (rLim l ^ 2 + ∑' j, (r (j + 1) l - r j l) ^ 2)))) := by
      refine Tendsto.add ?_ (tendsto_const_nhds.mul ?_)
      · refine Tendsto.sub (tendsto_sum_univ fun l ↦ elemAEGDEnergy_tendsto_lim f c hη.le θ₀ l)
          tendsto_const_nhds
      · refine tendsto_const_nhds.sub (tendsto_sum_univ fun l ↦ Tendsto.add ?_ ?_)
        · exact (elemAEGDEnergy_tendsto_lim f c hη.le θ₀ l).pow 2
        · exact (hsumb l).hasSum.tendsto_sum_nat
    have hge := ge_of_tendsto hL_tend (Eventually.of_forall htel_k)
    linarith
  have hpos_sum : 0 < ∑ l : Fin n, (rLim l ^ 2 + ∑' j, (r (j + 1) l - r j l) ^ 2) := by
    obtain ⟨l₀⟩ := (inferInstance : Nonempty (Fin n))
    have hterm_nn : ∀ l ∈ Finset.univ, 0 ≤ rLim l ^ 2 + ∑' j, (r (j + 1) l - r j l) ^ 2 :=
      fun l _ ↦ add_nonneg (sq_nonneg _) (tsum_nonneg fun _ ↦ sq_nonneg _)
    have hterm_pos : 0 < rLim l₀ ^ 2 + ∑' j, (r (j + 1) l₀ - r j l₀) ^ 2 := by
      rcases (hterm_nn l₀ (Finset.mem_univ _)).eq_or_lt with hzero | hpos_l₀
      · exfalso
        have h1 : rLim l₀ ^ 2 = 0 := by
          have htn : 0 ≤ ∑' j, (r (j + 1) l₀ - r j l₀) ^ 2 :=
            tsum_nonneg fun _ ↦ sq_nonneg _
          nlinarith [sq_nonneg (rLim l₀)]
        have h2 : ∑' j, (r (j + 1) l₀ - r j l₀) ^ 2 = 0 := by nlinarith
        have hrl0 : rLim l₀ = 0 := sq_eq_zero_iff.1 h1
        have hdiff0 : ∀ j, r (j + 1) l₀ = r j l₀ := by
          intro j
          have hle := (hsumb l₀).le_tsum j (fun _ _ ↦ sq_nonneg _)
          exact sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (by linarith) (sq_nonneg _)))
        have hr_const : ∀ j, r j l₀ = g₀ := fun j ↦ by
          induction j with
          | zero => exact hr0_eq l₀
          | succ j ih => rw [hdiff0 j, ih]
        have htend : Tendsto (fun j ↦ r j l₀) atTop (𝓝 g₀) := by
          simp_rw [hr_const]; exact tendsto_const_nhds
        have htend2 := elemAEGDEnergy_tendsto_lim f c hη.le θ₀ l₀
        have heq := tendsto_nhds_unique htend htend2
        linarith
      · exact hpos_l₀
    exact Finset.sum_pos' hterm_nn ⟨l₀, Finset.mem_univ _, hterm_pos⟩
  have hdrop : ∑ l : Fin n, rLim l - (n : ℝ) * g₀ ≤ rLim i - g₀ := by
    have h1 : ∑ l : Fin n, rLim l = rLim i + ∑ l ∈ Finset.univ.erase i, rLim l :=
      (Finset.add_sum_erase Finset.univ rLim (Finset.mem_univ i)).symm
    have h2 : ∑ l ∈ Finset.univ.erase i, rLim l ≤ ∑ _l ∈ Finset.univ.erase i, g₀ :=
      Finset.sum_le_sum fun l _ ↦ (elemAEGDEnergyLim_le f c hη.le θ₀ 0 l).trans_eq (hr0_eq l)
    have h3 : ∑ _l ∈ Finset.univ.erase i, g₀ = ((n - 1 : ℕ) : ℝ) * g₀ := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have hcard_pos : 1 ≤ n := NeZero.pos n
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hcard_pos, Nat.cast_one]
    have hring : ((n : ℝ) - 1) * g₀ = (n : ℝ) * g₀ - g₀ := by ring
    rw [hcast, hring] at h3
    linarith
  have hstrict : gStar - (n * η * Lg / 2) * g₀ ^ 2 < rLim i := by
    have hpos_term :
        0 < (η * Lg / 2) * ∑ l : Fin n, (rLim l ^ 2 + ∑' j, (r (j + 1) l - r j l) ^ 2) :=
      mul_pos (by positivity) hpos_sum
    have hmul_exp : (n * η * Lg / 2) * g₀ ^ 2 = (η * Lg / 2) * (n * g₀ ^ 2) := by ring
    linarith
  refine hstrict.trans_eq' ?_
  rw [elemAEGDTauTilde_def]
  have hne1 : gStar ≠ 0 := hgStar_pos.ne'
  have hne2 : Lg ≠ 0 := hLg_pos.ne'
  have hne3 : g₀ ≠ 0 := hg₀_pos.ne'
  have hne4 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  field_simp; ring

/-- Positivity of limiting coordinate energies `0 < elemAEGDEnergyLim f c η θ₀ i` whenever
`0 < η ≤ elemAEGDTauTilde n L G_inf (g θ^*) (g θ₀)`. -/
theorem elemAEGD_energyLim_pos_of_le_tauTilde [NeZero n] {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {L G_inf c η : ℝ} {θStar θ₀ : EuclideanSpace ℝ (Fin n)}
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f)) (hmin : ∀ θ, f θStar ≤ f θ)
    (hpos : 0 < f θStar + c) (hgrad : ∀ θ, ‖gradient f θ‖ ≤ G_inf)
    (hη : 0 < η)
    (hτ : η ≤ elemAEGDTauTilde n L G_inf (elemAEGDObjectiveRoot f c θStar)
      (elemAEGDObjectiveRoot f c θ₀))
    (i : Fin n) :
    0 < elemAEGDEnergyLim f c η θ₀ i := by
  by_cases hLg : 0 < L ∨ 0 < G_inf
  · have hgt :=
      (elemAEGD_energyLim_gt_threshold (θ₀ := θ₀) hsmooth hmin hpos hgrad hLg hη 0 i).1
    have hτ_pos : 0 < elemAEGDTauTilde n L G_inf (elemAEGDObjectiveRoot f c θStar)
        (elemAEGDObjectiveRoot f c θ₀) :=
      elemAEGDTauTilde_pos hsmooth.nonneg (elemAEGDObjectiveRoot_pos hpos)
        (elemAEGDObjectiveRoot_pos (by linarith [hmin θ₀])) hLg
    have hfac : 0 ≤ elemAEGDObjectiveRoot f c θStar *
        (1 - η / elemAEGDTauTilde n L G_inf (elemAEGDObjectiveRoot f c θStar)
          (elemAEGDObjectiveRoot f c θ₀)) :=
      mul_nonneg (elemAEGDObjectiveRoot_nonneg _ _ _) (sub_nonneg.2 ((div_le_one hτ_pos).2 hτ))
    exact hfac.trans_lt hgt
  · push Not at hLg
    have hGnn : 0 ≤ G_inf := (norm_nonneg _).trans (hgrad θStar)
    rw [elemAEGDTauTilde_def, elemAEGDSmoothConst_def, le_antisymm hLg.1 hsmooth.nonneg,
      le_antisymm hLg.2 hGnn] at hτ
    simp only [sq, zero_mul, zero_div, add_zero, mul_zero, div_zero] at hτ; linarith

end EnergyPositivity

end Papers.arxiv_2010_05109

end
