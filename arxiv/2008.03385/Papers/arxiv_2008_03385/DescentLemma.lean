/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henrik Eisenmann, Yuji Nakatsukasa,
   "Solving two-parameter eigenvalue problems using an alternating method", arXiv:2008.03385v2
   (2020, rev. 2021), https://arxiv.org/abs/2008.03385; published in Linear Algebra and its
   Applications (2022), DOI: https://doi.org/10.1016/j.laa.2022.02.024. Original paper
   copyright (c) 2020-2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Gradient descent-step convergence on compact subsets

This module formalizes the Hilbert-space descent lemma for sequences satisfying a line-search
majorization condition along the negative gradient direction: if `{x k}` stays inside a compact
subset `K` of an open domain `D` on which `f : E → ℝ` is differentiable with continuous gradient
(in particular, if `f` is `C¹` on `D`), and every step `f (x (k + 1))` is no larger than
`f (x k - σ • gradient f (x k))` whenever the line-search point remains in `D`, then
`gradient f (x k)` converges to `0` as `k → ∞`.

No finite-dimensionality or local compactness assumption is needed on `E`: compactness of `K` alone
yields both a uniform modulus-of-continuity ball radius inside `D` and upper and lower bounds on
`‖gradient f ·‖` and `f` over `K`.

## Main declarations

* `antitone_comp_of_gradient_step_le`: taking step size `σ = 0` shows that `f ∘ x` is antitone.
* `tendsto_gradient_eq_zero_of_continuousOn_gradient_step_le`: general real Hilbert-space descent
  lemma assuming differentiability on `D` and `ContinuousOn (gradient f) D`.
* `tendsto_gradient_eq_zero_of_isCompact_step_le`: general real Hilbert-space descent lemma
  assuming `ContDiffOn ℝ 1 f D`.
* `euclideanSpace_tendsto_gradient_eq_zero_of_isCompact_step_le`: specialization to
  `EuclideanSpace ℝ (Fin n)`.
* `matrix_tendsto_gradient_eq_zero_of_isCompact_step_le`: specialization to `Matrix n m ℝ`
  equipped with the Frobenius norm and inner product (`Matrix.Norms.Frobenius`).

## Source correspondence

* Lemma 13 in `arXiv:2008.03385v2` (`main.tex:523-550`): formalized by
  `tendsto_gradient_eq_zero_of_isCompact_step_le` in full real Hilbert-space generality (removing
  the finite-dimensional Euclidean restriction of the source statement), with Euclidean and
  Frobenius matrix specializations `euclideanSpace_tendsto_gradient_eq_zero_of_isCompact_step_le`
  and `matrix_tendsto_gradient_eq_zero_of_isCompact_step_le`, proved via
  `antitone_comp_of_gradient_step_le` and
  `tendsto_gradient_eq_zero_of_continuousOn_gradient_step_le`.
-/

@[expose] public section

namespace Papers.arxiv_2008_03385

open Filter InnerProductSpace
open scoped Topology

/-- Taking step size `σ = 0` in the gradient line-search condition shows that the objective
values `f (x k)` form a nonincreasing sequence. -/
theorem antitone_comp_of_gradient_step_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {D : Set E} {f : E → ℝ} {x : ℕ → E}
    (hxD : ∀ k, x k ∈ D)
    (hstep : ∀ k : ℕ, ∀ σ : ℝ,
      x k - σ • gradient f (x k) ∈ D → f (x (k + 1)) ≤ f (x k - σ • gradient f (x k))) :
    Antitone (f ∘ x) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hmem : x k - (0 : ℝ) • gradient f (x k) ∈ D := by
    simpa using hxD k
  simpa using hstep k 0 hmem

private lemma exists_uniform_ball_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {D K : Set E} {f : E → ℝ}
    (hD_open : IsOpen D) (hK_compact : IsCompact K) (hK_sub : K ⊆ D)
    (hK_ne : K.Nonempty) (hf_cont : ContinuousOn (gradient f) D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ z ∈ K, ∀ y ∈ Metric.ball z r,
      y ∈ D ∧ ‖gradient f y - gradient f z‖ < ε := by
  have h_local : ∀ z : K, ∃ ρ > 0, Metric.ball (z : E) (2 * ρ) ⊆ D ∧
      ∀ y ∈ Metric.ball (z : E) (2 * ρ), ‖gradient f y - gradient f z‖ < ε / 2 := by
    intro z
    have hzD : (z : E) ∈ D := hK_sub z.property
    obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp hD_open (z : E) hzD
    have hcont_at : ContinuousAt (gradient f) (z : E) :=
      hf_cont.continuousAt (hD_open.mem_nhds hzD)
    obtain ⟨r₂, hr₂, hr₂_dist⟩ := Metric.continuousAt_iff.mp hcont_at (ε / 2) (by positivity)
    refine ⟨min r₁ r₂ / 2, by positivity, ?_, ?_⟩
    · intro y hy
      refine hr₁_sub (Metric.mem_ball.mpr ?_)
      have hy' : dist y (z : E) < 2 * (min r₁ r₂ / 2) := Metric.mem_ball.mp hy
      linarith [min_le_left r₁ r₂]
    · intro y hy
      rw [← dist_eq_norm]
      refine hr₂_dist ?_
      have hy' : dist y (z : E) < 2 * (min r₁ r₂ / 2) := Metric.mem_ball.mp hy
      linarith [min_le_right r₁ r₂]
  choose ρ hρ_pos hρ_sub hρ_grad using h_local
  have h_cover : K ⊆ ⋃ z : K, Metric.ball (z : E) (ρ z) := fun z hz ↦
    Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hρ_pos ⟨z, hz⟩)⟩
  obtain ⟨s, hs_cover⟩ := hK_compact.elim_finite_subcover (fun z : K ↦ Metric.ball (z : E) (ρ z))
    (fun _ ↦ Metric.isOpen_ball) h_cover
  have hs_ne : s.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hK_ne
    obtain ⟨w, hw, _⟩ := Set.mem_iUnion₂.mp (hs_cover hx₀)
    exact ⟨w, hw⟩
  refine ⟨s.inf' hs_ne ρ, (Finset.lt_inf'_iff hs_ne).mpr fun z _ ↦ hρ_pos z, fun z hz y hy ↦ ?_⟩
  obtain ⟨w, hw, hzw⟩ := Set.mem_iUnion₂.mp (hs_cover hz)
  have hr_le : s.inf' hs_ne ρ ≤ ρ w := Finset.inf'_le ρ hw
  have hzw_dist : dist z (w : E) < ρ w := Metric.mem_ball.mp hzw
  have hyz_dist : dist y z < s.inf' hs_ne ρ := Metric.mem_ball.mp hy
  have hyw_ball : y ∈ Metric.ball (w : E) (2 * ρ w) := by
    rw [Metric.mem_ball]
    calc dist y (w : E) ≤ dist y z + dist z (w : E) := dist_triangle y z (w : E)
      _ < s.inf' hs_ne ρ + ρ w := add_lt_add hyz_dist hzw_dist
      _ ≤ ρ w + ρ w := add_le_add hr_le le_rfl
      _ = 2 * ρ w := (two_mul (ρ w)).symm
  have hzw_ball : z ∈ Metric.ball (w : E) (2 * ρ w) := by
    rw [Metric.mem_ball]
    linarith [hρ_pos w]
  refine ⟨hρ_sub w hyw_ball, ?_⟩
  calc ‖gradient f y - gradient f z‖
      = ‖(gradient f y - gradient f w) + (gradient f w - gradient f z)‖ := by
        rw [sub_add_sub_cancel]
    _ ≤ ‖gradient f y - gradient f w‖ + ‖gradient f w - gradient f z‖ := norm_add_le _ _
    _ = ‖gradient f y - gradient f w‖ + ‖gradient f z - gradient f w‖ := by
        rw [norm_sub_rev (gradient f w) (gradient f z)]
    _ < ε / 2 + ε / 2 := add_lt_add (hρ_grad w y hyw_ball) (hρ_grad w z hzw_ball)
    _ = ε := add_halves ε

private lemma gradient_step_decrease {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {D : Set E} {f : E → ℝ} {z : E}
    (hf_diff : ∀ y ∈ D, DifferentiableAt ℝ f y)
    {r M ε δ₂ : ℝ} (hε : 0 < ε) (hδ₂_pos : 0 < δ₂)
    (h_ball : ∀ y ∈ Metric.ball z r, y ∈ D ∧ ‖gradient f y - gradient f z‖ < ε)
    (hM : ‖gradient f z‖ ≤ M) (hδ₂M : δ₂ * M < r) (h_ge : 2 * ε ≤ ‖gradient f z‖) :
    z - δ₂ • gradient f z ∈ D ∧ 2 * δ₂ * ε ^ 2 ≤ f z - f (z - δ₂ • gradient f z) := by
  let g : E := gradient f z
  have h_seg : ∀ t ∈ Set.Icc 0 δ₂,
      z - t • g ∈ D ∧ ‖gradient f (z - t • g) - g‖ < ε := by
    intro t ht
    refine h_ball (z - t • g) (Metric.mem_ball.mpr ?_)
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.1]
    calc t * ‖g‖ ≤ δ₂ * M := mul_le_mul ht.2 hM (norm_nonneg g) hδ₂_pos.le
      _ < r := hδ₂M
  have hδ₂_mem : z - δ₂ • g ∈ D := (h_seg δ₂ ⟨hδ₂_pos.le, le_rfl⟩).1
  let ψ : ℝ → ℝ := fun t ↦ f (z - t • g)
  have hψ_deriv : ∀ t ∈ Set.Icc 0 δ₂, HasDerivAt ψ (-⟪gradient f (z - t • g), g⟫_ℝ) t := by
    intro t ht
    have hline : HasDerivAt (fun s : ℝ ↦ z - s • g) (-g) t :=
      (((hasDerivAt_id t).smul_const g).const_sub z).congr_deriv (by simp)
    have hcomp := HasFDerivAt.comp_hasDerivAt t
      (hf_diff _ (h_seg t ht).1).hasGradientAt.hasFDerivAt hline
    refine hcomp.congr_deriv ?_
    simp
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 δ₂) :=
    fun t ht ↦ (hψ_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope ψ _ hδ₂_pos hψ_cont
    fun t ht ↦ hψ_deriv t (Set.Ioo_subset_Icc_self ht)
  have hdiff_eq : f z - f (z - δ₂ • g) = δ₂ * ⟪gradient f (z - ξ • g), g⟫_ℝ := by
    have hmul : δ₂ * (-⟪gradient f (z - ξ • g), g⟫_ℝ) = f (z - δ₂ • g) - f z := by
      have hsub : δ₂ - 0 = δ₂ := sub_zero δ₂
      have hψ0 : ψ 0 = f z := by simp [ψ]
      have hψδ : ψ δ₂ = f (z - δ₂ • g) := rfl
      rw [hξ_eq, hψ0, hψδ, hsub, mul_div_cancel₀ _ hδ₂_pos.ne']
    linarith
  have hξ_grad : ‖gradient f (z - ξ • g) - g‖ < ε :=
    (h_seg ξ (Set.Ioo_subset_Icc_self hξ_mem)).2
  have hcs : ⟪g - gradient f (z - ξ • g), g⟫_ℝ ≤ ε * ‖g‖ := by
    calc ⟪g - gradient f (z - ξ • g), g⟫_ℝ
        ≤ ‖g - gradient f (z - ξ • g)‖ * ‖g‖ := real_inner_le_norm _ _
      _ = ‖gradient f (z - ξ • g) - g‖ * ‖g‖ := by rw [norm_sub_rev]
      _ ≤ ε * ‖g‖ := mul_le_mul_of_nonneg_right hξ_grad.le (norm_nonneg g)
  have h_inner_ge : 2 * ε ^ 2 ≤ ⟪gradient f (z - ξ • g), g⟫_ℝ := by
    have h_split : ⟪gradient f (z - ξ • g), g⟫_ℝ =
        ‖g‖ ^ 2 - ⟪g - gradient f (z - ξ • g), g⟫_ℝ := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq]
      ring
    have h_sq : 2 * ε ^ 2 ≤ ‖g‖ ^ 2 - ε * ‖g‖ := by
      nlinarith [h_ge, hε]
    linarith
  refine ⟨hδ₂_mem, ?_⟩
  rw [hdiff_eq]
  nlinarith [mul_le_mul_of_nonneg_left h_inner_ge hδ₂_pos.le]

/-- **Descent lemma in a real Hilbert space (`ContinuousOn` gradient version).** If `{x k}` lies
in a compact subset `K` of an open set `D`, `f : E → ℝ` is differentiable on `D` with continuous
gradient on `D`, and each iterate satisfies `f (x (k + 1)) ≤ f (x k - σ • gradient f (x k))`
for every `σ : ℝ` keeping `x k - σ • gradient f (x k) ∈ D`, then `gradient f (x k)` tends to `0`.
-/
theorem tendsto_gradient_eq_zero_of_continuousOn_gradient_step_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {D K : Set E} {f : E → ℝ} {x : ℕ → E}
    (hD_open : IsOpen D) (hK_compact : IsCompact K) (hK_sub : K ⊆ D) (hxK : ∀ k, x k ∈ K)
    (hf_diff : ∀ y ∈ D, DifferentiableAt ℝ f y) (hf_cont : ContinuousOn (gradient f) D)
    (hstep : ∀ k : ℕ, ∀ σ : ℝ,
      x k - σ • gradient f (x k) ∈ D → f (x (k + 1)) ≤ f (x k - σ • gradient f (x k))) :
    Tendsto (fun k ↦ gradient f (x k)) atTop (𝓝 0) := by
  by_contra h_neg
  have h_anti : Antitone (f ∘ x) :=
    antitone_comp_of_gradient_step_le (fun k ↦ hK_sub (hxK k)) hstep
  rw [Metric.tendsto_atTop] at h_neg
  push Not at h_neg
  obtain ⟨δ, hδ_pos, h_freq⟩ := h_neg
  let ε : ℝ := δ / 2
  have hε : 0 < ε := by positivity
  have h_freq' : ∃ᶠ k in atTop, 2 * ε ≤ ‖gradient f (x k)‖ := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨k, hkN, hk⟩ := h_freq N
    refine ⟨k, hkN, ?_⟩
    rw [dist_zero_right] at hk
    linarith [show 2 * ε = δ by dsimp [ε]; ring]
  obtain ⟨φ, hφ_mono, hφ_norm⟩ := Filter.extraction_of_frequently_atTop h_freq'
  have hK_ne : K.Nonempty := ⟨x 0, hxK 0⟩
  obtain ⟨r, hr_pos, h_ball⟩ :=
    exists_uniform_ball_gradient hD_open hK_compact hK_sub hK_ne hf_cont hε
  have h_norm_cont : ContinuousOn (fun z ↦ ‖gradient f z‖) K :=
    continuous_norm.comp_continuousOn (hf_cont.mono hK_sub)
  obtain ⟨zmax, hzmax_mem, hzmax⟩ := hK_compact.exists_isMaxOn hK_ne h_norm_cont
  let M : ℝ := ‖gradient f zmax‖ + 1
  have hM_pos : 0 < M := by positivity
  have hM_bound : ∀ z ∈ K, ‖gradient f z‖ ≤ M := fun z hz ↦
    (hzmax hz).trans (le_add_of_nonneg_right zero_le_one)
  let δ₂ : ℝ := r / (2 * M)
  have hδ₂_pos : 0 < δ₂ := by positivity
  have hδ₂M : δ₂ * M < r := by
    have h_eq : δ₂ * M = r / 2 := by
      dsimp [δ₂]
      field_simp [hM_pos.ne']
    linarith
  have hf_cont_D : ContinuousOn f D :=
    fun y hy ↦ (hf_diff y hy).continuousAt.continuousWithinAt
  have hf_cont_K : ContinuousOn f K := hf_cont_D.mono hK_sub
  obtain ⟨zmin, hzmin_mem, hzmin⟩ := hK_compact.exists_isMinOn hK_ne hf_cont_K
  let B : ℝ := f zmin
  have hB : ∀ z ∈ K, B ≤ f z := fun z hz ↦ hzmin hz
  have h_dec : ∀ k : ℕ, 2 * δ₂ * ε ^ 2 ≤ f (x (φ k)) - f (x (φ (k + 1))) := by
    intro k
    obtain ⟨h_mem, h_drop⟩ := gradient_step_decrease hf_diff hε hδ₂_pos
      (h_ball (x (φ k)) (hxK (φ k))) (hM_bound (x (φ k)) (hxK (φ k))) hδ₂M (hφ_norm k)
    have h1 : f (x (φ k + 1)) ≤ f (x (φ k) - δ₂ • gradient f (x (φ k))) :=
      hstep (φ k) δ₂ h_mem
    have h2 : f (x (φ (k + 1))) ≤ f (x (φ k + 1)) :=
      h_anti (Nat.succ_le_of_lt (hφ_mono (Nat.lt_succ_self k)))
    linarith
  let c : ℝ := 2 * δ₂ * ε ^ 2
  have hc_pos : 0 < c := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((f (x (φ 0)) - B) / c)
  have h_sum : (N : ℝ) * c ≤ f (x (φ 0)) - B := by
    calc (N : ℝ) * c = ∑ _k ∈ Finset.range N, c := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range N, (f (x (φ k)) - f (x (φ (k + 1)))) :=
          Finset.sum_le_sum fun k _ ↦ h_dec k
      _ = f (x (φ 0)) - f (x (φ N)) :=
          Finset.sum_range_sub' (fun k ↦ f (x (φ k))) N
      _ ≤ f (x (φ 0)) - B :=
          sub_le_sub_left (hB (x (φ N)) (hxK (φ N))) _
  have h_lt : f (x (φ 0)) - B < (N : ℝ) * c := (div_lt_iff₀ hc_pos).mp hN
  linarith

/-- **Descent lemma in a real Hilbert space (`C¹` version).** If `{x k}` lies in a compact
subset `K` of an open set `D`, `f : E → ℝ` is continuously differentiable on `D`, and each iterate
satisfies `f (x (k + 1)) ≤ f (x k - σ • gradient f (x k))` for every `σ : ℝ` keeping
`x k - σ • gradient f (x k) ∈ D`, then `gradient f (x k)` tends to `0`. -/
theorem tendsto_gradient_eq_zero_of_isCompact_step_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {D K : Set E} {f : E → ℝ} {x : ℕ → E}
    (hD_open : IsOpen D) (hK_compact : IsCompact K) (hK_sub : K ⊆ D) (hxK : ∀ k, x k ∈ K)
    (hf : ContDiffOn ℝ 1 f D)
    (hstep : ∀ k : ℕ, ∀ σ : ℝ,
      x k - σ • gradient f (x k) ∈ D → f (x (k + 1)) ≤ f (x k - σ • gradient f (x k))) :
    Tendsto (fun k ↦ gradient f (x k)) atTop (𝓝 0) := by
  have hf_diff : ∀ y ∈ D, DifferentiableAt ℝ f y := fun y hy ↦
    (hf.contDiffAt (hD_open.mem_nhds hy)).differentiableAt one_ne_zero
  have hf_cont : ContinuousOn (gradient f) D :=
    (toDual ℝ E).symm.continuous.comp_continuousOn (hf.continuousOn_fderiv_of_isOpen hD_open le_rfl)
  exact tendsto_gradient_eq_zero_of_continuousOn_gradient_step_le
    hD_open hK_compact hK_sub hxK hf_diff hf_cont hstep

/-- **Euclidean descent lemma.** Specialization of `tendsto_gradient_eq_zero_of_isCompact_step_le`
to `EuclideanSpace ℝ (Fin n)`. -/
theorem euclideanSpace_tendsto_gradient_eq_zero_of_isCompact_step_le {n : ℕ}
    {D K : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hD_open : IsOpen D) (hK_compact : IsCompact K) (hK_sub : K ⊆ D) (hxK : ∀ k, x k ∈ K)
    (hf : ContDiffOn ℝ 1 f D)
    (hstep : ∀ k : ℕ, ∀ σ : ℝ,
      x k - σ • gradient f (x k) ∈ D → f (x (k + 1)) ≤ f (x k - σ • gradient f (x k))) :
    Tendsto (fun k ↦ gradient f (x k)) atTop (𝓝 0) :=
  tendsto_gradient_eq_zero_of_isCompact_step_le hD_open hK_compact hK_sub hxK hf hstep

section FrobeniusMatrix

open scoped Matrix.Norms.Frobenius

/-- **Frobenius matrix descent lemma.** Specialization of
`tendsto_gradient_eq_zero_of_isCompact_step_le` to `Matrix n m ℝ` equipped with the Frobenius
norm and inner product. -/
theorem matrix_tendsto_gradient_eq_zero_of_isCompact_step_le {n m : Type*} [Fintype n] [Fintype m]
    {D K : Set (Matrix n m ℝ)} {f : Matrix n m ℝ → ℝ} {x : ℕ → Matrix n m ℝ}
    (hD_open : IsOpen D) (hK_compact : IsCompact K) (hK_sub : K ⊆ D) (hxK : ∀ k, x k ∈ K)
    (hf : ContDiffOn ℝ 1 f D)
    (hstep : ∀ k : ℕ, ∀ σ : ℝ,
      x k - σ • gradient f (x k) ∈ D → f (x (k + 1)) ≤ f (x k - σ • gradient f (x k))) :
    Tendsto (fun k ↦ gradient f (x k)) atTop (𝓝 0) := by
  have h_eq : ∀ (r : ℝ) (A : Matrix n m ℝ),
      @HSMul.hSMul _ _ _ (@instHSMul _ _
        (Matrix.frobeniusInnerProductSpace
          (𝕜 := ℝ) (E := ℝ) (m := n) (n := m)).toNormedSpace.toSMul) r A = r • A := by
    intro r A
    refine ext_inner_right ℝ fun B ↦ ?_
    have h1 : ⟪r • A, B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
      simpa using Matrix.frobenius_inner_smul_left r A B
    have h2 : ⟪@HSMul.hSMul _ _ _ (@instHSMul _ _
        (Matrix.frobeniusInnerProductSpace
          (𝕜 := ℝ) (E := ℝ) (m := n) (n := m)).toNormedSpace.toSMul) r A, B⟫_ℝ =
        r * ⟪A, B⟫_ℝ := by
      simpa using @inner_smul_left ℝ (Matrix n m ℝ) _ _
        Matrix.frobeniusInnerProductSpace A B r
    exact h2.trans h1.symm
  have h_ns :
      (Matrix.frobeniusNormedSpace : NormedSpace ℝ (Matrix n m ℝ)) =
      (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := n) (n := m)).toNormedSpace := by
    have hmod :
        (Matrix.frobeniusNormedSpace : NormedSpace ℝ (Matrix n m ℝ)).toModule =
        (Matrix.frobeniusInnerProductSpace
          (𝕜 := ℝ) (E := ℝ) (m := n) (n := m)).toNormedSpace.toModule :=
      Module.ext' _ _ fun r A ↦ (h_eq r A).symm
    cases h_ns1 : (Matrix.frobeniusNormedSpace : NormedSpace ℝ (Matrix n m ℝ))
    cases h_ns2 :
      (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := n) (n := m)).toNormedSpace
    rw [h_ns1, h_ns2] at hmod
    simp only at hmod
    congr
  have hf' :
      @ContDiffOn ℝ _ (Matrix n m ℝ) _
        (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := n) (n := m)).toNormedSpace
        ℝ _ _ 1 f D := by
    rwa [← h_ns]
  have hstep' : ∀ k : ℕ, ∀ σ : ℝ,
      x k - @HSMul.hSMul _ _ _ (@instHSMul _ _
        (Matrix.frobeniusInnerProductSpace
          (𝕜 := ℝ) (E := ℝ) (m := n) (n := m)).toNormedSpace.toSMul)
        σ (gradient f (x k)) ∈ D →
      f (x (k + 1)) ≤ f (x k - @HSMul.hSMul _ _ _ (@instHSMul _ _
        (Matrix.frobeniusInnerProductSpace
          (𝕜 := ℝ) (E := ℝ) (m := n) (n := m)).toNormedSpace.toSMul)
        σ (gradient f (x k))) := by
    intro k σ hk
    rw [h_eq] at hk ⊢
    exact hstep k σ hk
  exact tendsto_gradient_eq_zero_of_isCompact_step_le
    hD_open hK_compact hK_sub hxK hf' hstep'

end FrobeniusMatrix

end Papers.arxiv_2008_03385
