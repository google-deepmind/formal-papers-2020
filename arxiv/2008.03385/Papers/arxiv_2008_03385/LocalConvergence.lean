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

public import Papers.arxiv_2008_03385.Eigencurve

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Quasi-Newton Alternating Iteration and Local Quadratic Convergence

Formalization of the quasi-Newton alternating steps (Eq. (10)), repaired Proposition 11 with
compiling disproofs for all three statement discrepancies, local quadratic convergence near a
simple intersection, application to simple eigencurve intersections (`main.tex:513`), and a
concrete joint non-diagonal `Fin 2` witness for Section 2.3 (`main.tex:475-518`) of *Solving
two-parameter eigenvalue problems using an alternating method* (`arXiv:2008.03385v2`).

## Main declarations

* `QuasiNewtonStepFG`, `QuasiNewtonStepGF`, `IsQuasiNewtonAltSeq`, `isQuasiNewtonAltSeq_shift`:
  alternating tangent-line quasi-Newton iteration (Eq. (10)).
* `quasiNewton_step_gf_fg_bound`, `quasiNewton_step_fg_gf_bound`,
  `quasiNewton_step_fg_fg_bound`, `quasiNewton_step_gf_gf_bound`,
  `isQuasiNewtonAltSeq_step_bound`: repaired step-size bounds with the missing `1 / γ` factor on
  the left-hand side and the corrected Lipschitz constant assignment.
* `prop_local_convergence_verbatim_disproof`,
  `prop_local_convergence_naive_div_gamma_disproof`,
  `prop_local_convergence_nonconvex_disproof`: explicit compiling disproofs isolating the three
  discrepancies in Proposition 11.
* `tendsto_isQuasiNewtonAltSeq_quadratic`, `exists_isQuasiNewtonAltSeq_quadratic`: local
  quadratic convergence to a simple intersection inside a closed contraction ball.
* `exists_local_eigencurve_isQuasiNewtonAltSeq_quadratic`: application under standard Lean
  axioms to a simple eigencurve intersection under `IsRightDefinite`.
* `localConvergence_fin_two_witness`: joint non-diagonal `Fin 2` witness combining
  non-commuting matrices, smooth local eigencurves, slope separation, tangent-line step, and
  quadratic convergence.

## Source correspondence

Corresponds to `arXiv:2008.03385v2` (`main.tex`) Section 2.3 (`main.tex:475-518`):
* Quasi-Newton iteration (`main.tex:479-484`, Eq. (10)):
  `QuasiNewtonStepFG`, `QuasiNewtonStepGF`, `IsQuasiNewtonAltSeq`.
* Repaired local convergence bound (`main.tex:486-512`, Proposition 11):
  `isQuasiNewtonAltSeq_step_bound`, `tendsto_isQuasiNewtonAltSeq_quadratic`,
  `exists_isQuasiNewtonAltSeq_quadratic`.
* Eigencurve application (`main.tex:513`):
  `exists_local_eigencurve_isQuasiNewtonAltSeq_quadratic`.

## Formalization notes

* Proposition 11 (`main.tex:486-512`) fails as stated for three independent reasons, each
  formally disproved in this module:
  1. Missing `1 / γ` factor on the left-hand side (`1 - (β / 2) |Δx_k|` instead of
     `1 - (β / (2 γ)) |Δx_k|`), disproved in `prop_local_convergence_verbatim_disproof`.
  2. Swapped Lipschitz constants `α` and `β` on the right-hand side of the two alternating bounds,
     disproved in `prop_local_convergence_naive_div_gamma_disproof`.
  3. Missing convexity / segment-containment assumption on `U`, disproved in
     `prop_local_convergence_nonconvex_disproof`.
  See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2008_03385

open Matrix

open Filter
open scoped ContDiff Kronecker Topology

/-! ### 1. Quasi-Newton Alternating Steps and Repaired Step Bounds -/

section QuasiNewtonDefs

/-- Tangent-line quasi-Newton step from `f` to `g`:
`f x + deriv f x * (y - x) = g y`. -/
def QuasiNewtonStepFG (f g : ℝ → ℝ) (x y : ℝ) : Prop :=
  f x + deriv f x * (y - x) = g y

/-- Definitional expansion of `QuasiNewtonStepFG`. -/
theorem quasiNewtonStepFG_def (f g : ℝ → ℝ) (x y : ℝ) :
    QuasiNewtonStepFG f g x y = (f x + deriv f x * (y - x) = g y) := rfl

/-- Characterization of `QuasiNewtonStepFG`. -/
@[simp, grind =]
theorem quasiNewtonStepFG_iff {f g : ℝ → ℝ} {x y : ℝ} :
    QuasiNewtonStepFG f g x y ↔ f x + deriv f x * (y - x) = g y := Iff.rfl

/-- Tangent-line quasi-Newton step from `g` to `f`:
`g x + deriv g x * (y - x) = f y`. -/
def QuasiNewtonStepGF (f g : ℝ → ℝ) (x y : ℝ) : Prop :=
  g x + deriv g x * (y - x) = f y

/-- Definitional expansion of `QuasiNewtonStepGF`. -/
theorem quasiNewtonStepGF_def (f g : ℝ → ℝ) (x y : ℝ) :
    QuasiNewtonStepGF f g x y = (g x + deriv g x * (y - x) = f y) := rfl

/-- Characterization of `QuasiNewtonStepGF`. -/
@[simp, grind =]
theorem quasiNewtonStepGF_iff {f g : ℝ → ℝ} {x y : ℝ} :
    QuasiNewtonStepGF f g x y ↔ g x + deriv g x * (y - x) = f y := Iff.rfl

/-- Symmetry between `QuasiNewtonStepGF` and `QuasiNewtonStepFG`. -/
theorem quasiNewtonStepGF_iff_fg {f g : ℝ → ℝ} {x y : ℝ} :
    QuasiNewtonStepGF f g x y ↔ QuasiNewtonStepFG g f x y := Iff.rfl

/-- Alternating quasi-Newton sequence generated by `(f, g)`: even steps satisfy
`QuasiNewtonStepFG f g (x k) (x (k + 1))` and odd steps satisfy
`QuasiNewtonStepGF f g (x k) (x (k + 1))`. -/
def IsQuasiNewtonAltSeq (f g : ℝ → ℝ) (x : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, if Even k then QuasiNewtonStepFG f g (x k) (x (k + 1))
    else QuasiNewtonStepGF f g (x k) (x (k + 1))

/-- Definitional expansion of `IsQuasiNewtonAltSeq`. -/
theorem isQuasiNewtonAltSeq_def (f g : ℝ → ℝ) (x : ℕ → ℝ) :
    IsQuasiNewtonAltSeq f g x =
      (∀ k : ℕ, if Even k then QuasiNewtonStepFG f g (x k) (x (k + 1))
        else QuasiNewtonStepGF f g (x k) (x (k + 1))) := rfl

/-- Characterization of `IsQuasiNewtonAltSeq`. -/
@[simp, grind =]
theorem isQuasiNewtonAltSeq_iff {f g : ℝ → ℝ} {x : ℕ → ℝ} :
    IsQuasiNewtonAltSeq f g x ↔
      ∀ k : ℕ, if Even k then QuasiNewtonStepFG f g (x k) (x (k + 1))
        else QuasiNewtonStepGF f g (x k) (x (k + 1)) := Iff.rfl

/-- Shifting an alternating sequence `(f, g)` by one step yields an alternating sequence for
`(g, f)`. -/
theorem isQuasiNewtonAltSeq_shift {f g : ℝ → ℝ} {x : ℕ → ℝ}
    (hx : IsQuasiNewtonAltSeq f g x) :
    IsQuasiNewtonAltSeq g f (fun k ↦ x (k + 1)) := by
  intro k
  have hk := hx (k + 1)
  by_cases he : Even k
  · have ho : ¬Even (k + 1) := by simpa [Nat.even_add_one] using he
    simpa [he, ho, QuasiNewtonStepGF, QuasiNewtonStepFG] using hk
  · have he' : Even (k + 1) := by simpa [Nat.even_add_one] using he
    simpa [he, he', QuasiNewtonStepGF, QuasiNewtonStepFG] using hk

end QuasiNewtonDefs

section TaylorAndStepBounds

private lemma abs_sub_sub_deriv_mul_le_of_lipschitzOn_deriv
    {f : ℝ → ℝ} {x y L : ℝ}
    (hf : ∀ z ∈ Set.uIcc x y, DifferentiableAt ℝ f z)
    (hlip : ∀ a ∈ Set.uIcc x y, ∀ b ∈ Set.uIcc x y, |deriv f a - deriv f b| ≤ L * |a - b|) :
    |f y - f x - deriv f x * (y - x)| ≤ (L / 2) * (y - x) ^ 2 := by
  let h : ℝ → ℝ := fun s ↦ f (x + s * (y - x)) - f x - s * (deriv f x * (y - x))
  let h' : ℝ → ℝ := fun s ↦ (deriv f (x + s * (y - x)) - deriv f x) * (y - x)
  have hmem : ∀ s ∈ Set.Icc (0 : ℝ) 1, x + s * (y - x) ∈ Set.uIcc x y := fun s hs ↦ by
    have hcomb : (1 - s) * x + s * y ∈ Set.uIcc x y :=
      (convex_uIcc x y) Set.left_mem_uIcc Set.right_mem_uIcc (by linarith [hs.2]) hs.1 (by ring)
    simpa [show (1 - s) * x + s * y = x + s * (y - x) by ring] using hcomb
  have hh_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h (h' s) s := fun s hs ↦ by
    have haff : HasDerivAt (fun t ↦ x + t * (y - x)) (y - x) s := by
      convert (hasDerivAt_const s x).add ((hasDerivAt_id s).mul_const (y - x)) using 1
      · ext t; simp
      · simp
    have hcomp := (hf (x + s * (y - x)) (hmem s hs)).hasDerivAt.comp s haff
    have hlin := ((hasDerivAt_id s).mul_const (deriv f x * (y - x)))
    convert (hcomp.sub (hasDerivAt_const s (f x))).sub hlin using 1
    · ext t; simp only [h, Function.comp_apply, Pi.sub_apply, id_eq]
    · dsimp only [h']; ring
  have hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) 1) := fun s hs ↦
    (hh_deriv s hs).continuousAt.continuousWithinAt
  have hh_right : ∀ s ∈ Set.Ico (0 : ℝ) 1, HasDerivWithinAt h (h' s) (Set.Ici s) s := fun s hs ↦
    (hh_deriv s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt
  let B : ℝ → ℝ := fun s ↦ (L / 2) * (y - x) ^ 2 * s ^ 2
  let B' : ℝ → ℝ := fun s ↦ L * (y - x) ^ 2 * s
  have hB_deriv : ∀ s : ℝ, HasDerivAt B (B' s) s := fun s ↦ by
    have hp := (hasDerivAt_pow 2 s).const_mul ((L / 2) * (y - x) ^ 2)
    convert hp using 1
    simp only [B', Nat.cast_ofNat]
    ring
  have ha : ‖h 0‖ ≤ B 0 := by simp [h, B]
  have hbound : ∀ s ∈ Set.Ico (0 : ℝ) 1, ‖h' s‖ ≤ B' s := fun s hs ↦ by
    have hs_mem := hmem s (Set.Ico_subset_Icc_self hs)
    have hx_mem : x ∈ Set.uIcc x y := Set.left_mem_uIcc
    have hlip_s := hlip (x + s * (y - x)) hs_mem x hx_mem
    rw [show x + s * (y - x) - x = s * (y - x) by ring, abs_mul, _root_.abs_of_nonneg hs.1]
      at hlip_s
    rw [Real.norm_eq_abs, abs_mul]
    calc |deriv f (x + s * (y - x)) - deriv f x| * |y - x|
        ≤ (L * (s * |y - x|)) * |y - x| := mul_le_mul_of_nonneg_right hlip_s (abs_nonneg _)
      _ = L * (y - x) ^ 2 * s := by rw [← sq_abs (y - x)]; ring
  have hres := image_norm_le_of_norm_deriv_right_le_deriv_boundary hh_cont hh_right ha hB_deriv
    hbound (Set.right_mem_Icc.mpr zero_le_one)
  simpa only [h, B, one_mul, mul_one, one_pow, add_sub_cancel, Real.norm_eq_abs] using hres

private lemma step_gf_fg_core {f g : ℝ → ℝ} {U : Set ℝ} {x₀ x₁ x₂ β γ : ℝ}
    (h01 : Set.uIcc x₀ x₁ ⊆ U) (h12 : Set.uIcc x₁ x₂ ⊆ U)
    (hg_diff : ∀ z ∈ U, DifferentiableAt ℝ g z)
    (hg_lip : ∀ a ∈ U, ∀ b ∈ U, |deriv g a - deriv g b| ≤ β * |a - b|)
    (hγ_pos : 0 < γ) (hgap : γ ≤ |deriv f x₁ - deriv g x₁|)
    (hstep0 : QuasiNewtonStepGF f g x₀ x₁) (hstep1 : QuasiNewtonStepFG f g x₁ x₂) :
    |x₂ - x₁| * (1 - (β / (2 * γ)) * |x₂ - x₁|) ≤ (β / (2 * γ)) * |x₁ - x₀| ^ 2 := by
  have hg12 : |g x₂ - g x₁ - deriv g x₁ * (x₂ - x₁)| ≤ (β / 2) * (x₂ - x₁) ^ 2 :=
    abs_sub_sub_deriv_mul_le_of_lipschitzOn_deriv (fun z hz ↦ hg_diff z (h12 hz))
      (fun a ha b hb ↦ hg_lip a (h12 ha) b (h12 hb))
  have hg01 : |g x₁ - g x₀ - deriv g x₀ * (x₁ - x₀)| ≤ (β / 2) * (x₁ - x₀) ^ 2 :=
    abs_sub_sub_deriv_mul_le_of_lipschitzOn_deriv (fun z hz ↦ hg_diff z (h01 hz))
      (fun a ha b hb ↦ hg_lip a (h01 ha) b (h01 hb))
  have hid : (deriv f x₁ - deriv g x₁) * (x₂ - x₁) =
      (g x₂ - g x₁ - deriv g x₁ * (x₂ - x₁)) + (g x₁ - g x₀ - deriv g x₀ * (x₁ - x₀)) := by
    have h0 : g x₀ + deriv g x₀ * (x₁ - x₀) = f x₁ := hstep0
    have h1 : f x₁ + deriv f x₁ * (x₂ - x₁) = g x₂ := hstep1
    linarith
  have hgam : γ * |x₂ - x₁| ≤ (β / 2) * |x₂ - x₁| ^ 2 + (β / 2) * |x₁ - x₀| ^ 2 := by
    calc γ * |x₂ - x₁| ≤ |deriv f x₁ - deriv g x₁| * |x₂ - x₁| :=
          mul_le_mul_of_nonneg_right hgap (abs_nonneg _)
      _ = |(deriv f x₁ - deriv g x₁) * (x₂ - x₁)| := (abs_mul _ _).symm
      _ ≤ |g x₂ - g x₁ - deriv g x₁ * (x₂ - x₁)| + |g x₁ - g x₀ - deriv g x₀ * (x₁ - x₀)| := by
          rw [hid]; exact abs_add_le _ _
      _ ≤ (β / 2) * (x₂ - x₁) ^ 2 + (β / 2) * (x₁ - x₀) ^ 2 := add_le_add hg12 hg01
      _ = (β / 2) * |x₂ - x₁| ^ 2 + (β / 2) * |x₁ - x₀| ^ 2 := by simp only [sq_abs]
  have hdiv : |x₂ - x₁| - (β / (2 * γ)) * |x₂ - x₁| ^ 2 ≤ (β / (2 * γ)) * |x₁ - x₀| ^ 2 := by
    have h := div_le_div_of_nonneg_right hgam hγ_pos.le
    rw [add_div, mul_div_cancel_left₀ _ hγ_pos.ne'] at h
    have h' : |x₂ - x₁| ≤ (β / (2 * γ)) * |x₂ - x₁| ^ 2 + (β / (2 * γ)) * |x₁ - x₀| ^ 2 := by
      simpa only [div_eq_mul_inv, mul_inv, mul_assoc, mul_comm, mul_left_comm] using h
    linarith
  linarith [show |x₂ - x₁| * (1 - (β / (2 * γ)) * |x₂ - x₁|) =
      |x₂ - x₁| - (β / (2 * γ)) * |x₂ - x₁| ^ 2 by ring]

private lemma step_fg_fg_core {f g : ℝ → ℝ} {U : Set ℝ} {x₀ x₁ x₂ α β γ : ℝ}
    (h01 : Set.uIcc x₀ x₁ ⊆ U) (h12 : Set.uIcc x₁ x₂ ⊆ U)
    (hf_diff : ∀ z ∈ U, DifferentiableAt ℝ f z)
    (hg_diff : ∀ z ∈ U, DifferentiableAt ℝ g z)
    (hf_lip : ∀ a ∈ U, ∀ b ∈ U, |deriv f a - deriv f b| ≤ α * |a - b|)
    (hg_lip : ∀ a ∈ U, ∀ b ∈ U, |deriv g a - deriv g b| ≤ β * |a - b|)
    (hγ_pos : 0 < γ) (hgap : γ ≤ |deriv f x₁ - deriv g x₁|)
    (hstep0 : QuasiNewtonStepFG f g x₀ x₁) (hstep1 : QuasiNewtonStepFG f g x₁ x₂) :
    |x₂ - x₁| * (1 - (β / (2 * γ)) * |x₂ - x₁|) ≤ (α / (2 * γ)) * |x₁ - x₀| ^ 2 := by
  have hg12 : |g x₂ - g x₁ - deriv g x₁ * (x₂ - x₁)| ≤ (β / 2) * (x₂ - x₁) ^ 2 :=
    abs_sub_sub_deriv_mul_le_of_lipschitzOn_deriv (fun z hz ↦ hg_diff z (h12 hz))
      (fun a ha b hb ↦ hg_lip a (h12 ha) b (h12 hb))
  have hf01 : |f x₁ - f x₀ - deriv f x₀ * (x₁ - x₀)| ≤ (α / 2) * (x₁ - x₀) ^ 2 :=
    abs_sub_sub_deriv_mul_le_of_lipschitzOn_deriv (fun z hz ↦ hf_diff z (h01 hz))
      (fun a ha b hb ↦ hf_lip a (h01 ha) b (h01 hb))
  have hid : (deriv f x₁ - deriv g x₁) * (x₂ - x₁) =
      (g x₂ - g x₁ - deriv g x₁ * (x₂ - x₁)) - (f x₁ - f x₀ - deriv f x₀ * (x₁ - x₀)) := by
    have h0 : f x₀ + deriv f x₀ * (x₁ - x₀) = g x₁ := hstep0
    have h1 : f x₁ + deriv f x₁ * (x₂ - x₁) = g x₂ := hstep1
    linarith
  have hgam : γ * |x₂ - x₁| ≤ (β / 2) * |x₂ - x₁| ^ 2 + (α / 2) * |x₁ - x₀| ^ 2 := by
    calc γ * |x₂ - x₁| ≤ |deriv f x₁ - deriv g x₁| * |x₂ - x₁| :=
          mul_le_mul_of_nonneg_right hgap (abs_nonneg _)
      _ = |(deriv f x₁ - deriv g x₁) * (x₂ - x₁)| := (abs_mul _ _).symm
      _ ≤ |g x₂ - g x₁ - deriv g x₁ * (x₂ - x₁)| + |f x₁ - f x₀ - deriv f x₀ * (x₁ - x₀)| := by
          rw [hid]; exact abs_sub _ _
      _ ≤ (β / 2) * (x₂ - x₁) ^ 2 + (α / 2) * (x₁ - x₀) ^ 2 := add_le_add hg12 hf01
      _ = (β / 2) * |x₂ - x₁| ^ 2 + (α / 2) * |x₁ - x₀| ^ 2 := by simp only [sq_abs]
  have hdiv : |x₂ - x₁| - (β / (2 * γ)) * |x₂ - x₁| ^ 2 ≤ (α / (2 * γ)) * |x₁ - x₀| ^ 2 := by
    have h := div_le_div_of_nonneg_right hgam hγ_pos.le
    rw [add_div, mul_div_cancel_left₀ _ hγ_pos.ne'] at h
    have h' : |x₂ - x₁| ≤ (β / (2 * γ)) * |x₂ - x₁| ^ 2 + (α / (2 * γ)) * |x₁ - x₀| ^ 2 := by
      simpa only [div_eq_mul_inv, mul_inv, mul_assoc, mul_comm, mul_left_comm] using h
    linarith
  linarith [show |x₂ - x₁| * (1 - (β / (2 * γ)) * |x₂ - x₁|) =
      |x₂ - x₁| - (β / (2 * γ)) * |x₂ - x₁| ^ 2 by ring]

/-- Repaired two-step bound for `g → f` followed by `f → g`: both sides use the Lipschitz
constant `β` of `deriv g` and include the `1 / γ` factor on the left-hand side. -/
theorem quasiNewton_step_gf_fg_bound {f g : ℝ → ℝ} {U : Set ℝ} {x₀ x₁ x₂ β γ : ℝ}
    (h01 : Set.uIcc x₀ x₁ ⊆ U) (h12 : Set.uIcc x₁ x₂ ⊆ U)
    (hg_diff : ∀ z ∈ U, DifferentiableAt ℝ g z)
    (hg_lip : ∀ a ∈ U, ∀ b ∈ U, |deriv g a - deriv g b| ≤ β * |a - b|)
    (hγ_pos : 0 < γ) (hgap : γ ≤ |deriv f x₁ - deriv g x₁|)
    (hstep0 : QuasiNewtonStepGF f g x₀ x₁) (hstep1 : QuasiNewtonStepFG f g x₁ x₂) :
    |x₂ - x₁| * (1 - (β / (2 * γ)) * |x₂ - x₁|) ≤ (β / (2 * γ)) * |x₁ - x₀| ^ 2 :=
  step_gf_fg_core h01 h12 hg_diff hg_lip hγ_pos hgap hstep0 hstep1

/-- Repaired two-step bound for `f → g` followed by `g → f`: both sides use the Lipschitz
constant `α` of `deriv f` and include the `1 / γ` factor on the left-hand side. -/
theorem quasiNewton_step_fg_gf_bound {f g : ℝ → ℝ} {U : Set ℝ} {x₀ x₁ x₂ α γ : ℝ}
    (h01 : Set.uIcc x₀ x₁ ⊆ U) (h12 : Set.uIcc x₁ x₂ ⊆ U)
    (hf_diff : ∀ z ∈ U, DifferentiableAt ℝ f z)
    (hf_lip : ∀ a ∈ U, ∀ b ∈ U, |deriv f a - deriv f b| ≤ α * |a - b|)
    (hγ_pos : 0 < γ) (hgap : γ ≤ |deriv f x₁ - deriv g x₁|)
    (hstep0 : QuasiNewtonStepFG f g x₀ x₁) (hstep1 : QuasiNewtonStepGF f g x₁ x₂) :
    |x₂ - x₁| * (1 - (α / (2 * γ)) * |x₂ - x₁|) ≤ (α / (2 * γ)) * |x₁ - x₀| ^ 2 :=
  step_gf_fg_core h01 h12 hf_diff hf_lip hγ_pos
    (by simpa only [abs_sub_comm] using hgap) hstep0 hstep1

/-- Same-direction two-step bound for `f → g` followed by `f → g` (matching the proof line
`g(x_k) = f(x_{k-1}) + f'(x_{k-1}) Δx_{k-1}` with `1 / γ` repaired). -/
theorem quasiNewton_step_fg_fg_bound {f g : ℝ → ℝ} {U : Set ℝ} {x₀ x₁ x₂ α β γ : ℝ}
    (h01 : Set.uIcc x₀ x₁ ⊆ U) (h12 : Set.uIcc x₁ x₂ ⊆ U)
    (hf_diff : ∀ z ∈ U, DifferentiableAt ℝ f z)
    (hg_diff : ∀ z ∈ U, DifferentiableAt ℝ g z)
    (hf_lip : ∀ a ∈ U, ∀ b ∈ U, |deriv f a - deriv f b| ≤ α * |a - b|)
    (hg_lip : ∀ a ∈ U, ∀ b ∈ U, |deriv g a - deriv g b| ≤ β * |a - b|)
    (hγ_pos : 0 < γ) (hgap : γ ≤ |deriv f x₁ - deriv g x₁|)
    (hstep0 : QuasiNewtonStepFG f g x₀ x₁) (hstep1 : QuasiNewtonStepFG f g x₁ x₂) :
    |x₂ - x₁| * (1 - (β / (2 * γ)) * |x₂ - x₁|) ≤ (α / (2 * γ)) * |x₁ - x₀| ^ 2 :=
  step_fg_fg_core h01 h12 hf_diff hg_diff hf_lip hg_lip hγ_pos hgap hstep0 hstep1

/-- Same-direction two-step bound for `g → f` followed by `g → f` (with `1 / γ` repaired). -/
theorem quasiNewton_step_gf_gf_bound {f g : ℝ → ℝ} {U : Set ℝ} {x₀ x₁ x₂ α β γ : ℝ}
    (h01 : Set.uIcc x₀ x₁ ⊆ U) (h12 : Set.uIcc x₁ x₂ ⊆ U)
    (hf_diff : ∀ z ∈ U, DifferentiableAt ℝ f z)
    (hg_diff : ∀ z ∈ U, DifferentiableAt ℝ g z)
    (hf_lip : ∀ a ∈ U, ∀ b ∈ U, |deriv f a - deriv f b| ≤ α * |a - b|)
    (hg_lip : ∀ a ∈ U, ∀ b ∈ U, |deriv g a - deriv g b| ≤ β * |a - b|)
    (hγ_pos : 0 < γ) (hgap : γ ≤ |deriv f x₁ - deriv g x₁|)
    (hstep0 : QuasiNewtonStepGF f g x₀ x₁) (hstep1 : QuasiNewtonStepGF f g x₁ x₂) :
    |x₂ - x₁| * (1 - (α / (2 * γ)) * |x₂ - x₁|) ≤ (β / (2 * γ)) * |x₁ - x₀| ^ 2 :=
  step_fg_fg_core h01 h12 hg_diff hf_diff hg_lip hf_lip hγ_pos
    (by simpa only [abs_sub_comm] using hgap) hstep0 hstep1

/-- **Alternating quasi-Newton quadratic step bound**: for any convex domain `U` and any
alternating sequence `IsQuasiNewtonAltSeq f g x` staying in `U`:
- when `k` is even (`k → k + 1` is `f → g`, `k + 1 → k + 2` is `g → f`),
  `|Δx (k + 1)| * (1 - (α / (2 * γ)) * |Δx (k + 1)|) ≤ (α / (2 * γ)) * |Δx k| ^ 2`;
- when `k` is odd (`k → k + 1` is `g → f`, `k + 1 → k + 2` is `f → g`),
  `|Δx (k + 1)| * (1 - (β / (2 * γ)) * |Δx (k + 1)|) ≤ (β / (2 * γ)) * |Δx k| ^ 2`. -/
theorem isQuasiNewtonAltSeq_step_bound {f g : ℝ → ℝ} {U : Set ℝ} (hU_conv : Convex ℝ U)
    {α β γ : ℝ} (hf_diff : ∀ z ∈ U, DifferentiableAt ℝ f z)
    (hg_diff : ∀ z ∈ U, DifferentiableAt ℝ g z)
    (hf_lip : ∀ a ∈ U, ∀ b ∈ U, |deriv f a - deriv f b| ≤ α * |a - b|)
    (hg_lip : ∀ a ∈ U, ∀ b ∈ U, |deriv g a - deriv g b| ≤ β * |a - b|)
    (hγ_pos : 0 < γ) (hgap : ∀ z ∈ U, γ ≤ |deriv f z - deriv g z|)
    {x : ℕ → ℝ} (hxU : ∀ k, x k ∈ U) (hx : IsQuasiNewtonAltSeq f g x) (k : ℕ) :
    (Even k →
      |x (k + 2) - x (k + 1)| * (1 - (α / (2 * γ)) * |x (k + 2) - x (k + 1)|) ≤
        (α / (2 * γ)) * |x (k + 1) - x k| ^ 2) ∧
    (Odd k →
      |x (k + 2) - x (k + 1)| * (1 - (β / (2 * γ)) * |x (k + 2) - x (k + 1)|) ≤
        (β / (2 * γ)) * |x (k + 1) - x k| ^ 2) := by
  have hseg : ∀ m : ℕ, Set.uIcc (x m) (x (m + 1)) ⊆ U := fun m ↦
    hU_conv.ordConnected.uIcc_subset (hxU m) (hxU (m + 1))
  have hk0 := hx k
  have hk1 := hx (k + 1)
  refine ⟨fun he ↦ ?_, fun ho ↦ ?_⟩
  · have ho1 : ¬Even (k + 1) := by simpa [Nat.even_add_one] using he
    simp only [he, ↓reduceIte] at hk0
    simp only [ho1, ↓reduceIte] at hk1
    exact quasiNewton_step_fg_gf_bound (hseg k) (hseg (k + 1)) hf_diff hf_lip hγ_pos
      (hgap _ (hxU (k + 1))) hk0 hk1
  · have hne : ¬Even k := Nat.not_even_iff_odd.mpr ho
    have he1 : Even (k + 1) := by simpa [Nat.even_add_one] using hne
    simp only [hne, ↓reduceIte] at hk0
    simp only [he1, ↓reduceIte] at hk1
    exact quasiNewton_step_gf_fg_bound (hseg k) (hseg (k + 1)) hg_diff hg_lip hγ_pos
      (hgap _ (hxU (k + 1))) hk0 hk1

end TaylorAndStepBounds

/-! ### 2. Statement Discrepancy Disproofs for Proposition 11 -/

section LocalConvergenceDisproofs

private noncomputable def quadStepFGSeq : ℕ → ℝ :=
  Nat.rec 0 fun n prev ↦
    if n = 0 then 3 / 20
    else if n = 1 then 1 / 5
    else if Even n then (2 * prev - 1 / 2 + Real.sqrt (16 / 25 - 2 * prev)) / 2
    else (2 * prev + 1 / 2 - Real.sqrt (2 * prev - 7 / 50)) / 2

private lemma quad_step_fg_rec_seq_props :
    let f : ℝ → ℝ := fun t ↦ t ^ 2
    let g : ℝ → ℝ := fun t ↦ t ^ 2 + t / 2 - 39 / 400
    quadStepFGSeq 0 = 0 ∧ quadStepFGSeq 1 = 3 / 20 ∧ quadStepFGSeq 2 = 1 / 5 ∧
      (∀ k : ℕ, 1 ≤ k → quadStepFGSeq k ∈ Set.Icc (3 / 20 : ℝ) (1 / 5)) ∧
      IsQuasiNewtonAltSeq f g quadStepFGSeq := by
  intro f g
  let stepGF : ℝ → ℝ := fun t ↦ (2 * t + 1 / 2 - Real.sqrt (2 * t - 7 / 50)) / 2
  let stepFG : ℝ → ℝ := fun t ↦ (2 * t - 1 / 2 + Real.sqrt (16 / 25 - 2 * t)) / 2
  let x : ℕ → ℝ := quadStepFGSeq
  have hderiv_f : ∀ t : ℝ, deriv f t = 2 * t := fun t ↦ by
    have hd : HasDerivAt f (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    exact hd.deriv
  have hderiv_g : ∀ t : ℝ, deriv g t = 2 * t + 1 / 2 := fun t ↦ by
    have hd : HasDerivAt g (2 * t + 1 / 2) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 + s / 2) (2 * t + 1 / 2) t := by
        convert (hasDerivAt_pow 2 t).add ((hasDerivAt_id t).div_const 2) using 1
        · ext s; simp
        · norm_num
      simpa only [g] using h1.sub_const (39 / 400 : ℝ)
    exact hd.deriv
  have hx0 : quadStepFGSeq 0 = 0 := rfl
  have hx1 : quadStepFGSeq 1 = 3 / 20 := by dsimp [quadStepFGSeq]
  have hx2 : quadStepFGSeq 2 = 1 / 5 := by
    change (if (1 : ℕ) = 0 then 3 / 20 else if (1 : ℕ) = 1 then 1 / 5 else _) = 1 / 5
    norm_num
  have hstepGF_mem : ∀ {t : ℝ}, t ∈ Set.Icc (3 / 20 : ℝ) (1 / 5) →
      stepGF t ∈ Set.Icc (3 / 20 : ℝ) (1 / 5) ∧ QuasiNewtonStepGF f g t (stepGF t) := by
    intro t ht
    have hd_pos : 0 < 2 * t - 7 / 50 := by linarith [ht.1]
    have hsq : Real.sqrt (2 * t - 7 / 50) ^ 2 = 2 * t - 7 / 50 := Real.sq_sqrt hd_pos.le
    have hs_nonneg : 0 ≤ Real.sqrt (2 * t - 7 / 50) := Real.sqrt_nonneg _
    have hlo : 3 / 20 ≤ stepGF t := by
      dsimp only [stepGF]
      have hcmp : Real.sqrt (2 * t - 7 / 50) ^ 2 ≤ (2 * t + 1 / 5) ^ 2 := by
        rw [hsq]
        nlinarith [ht.1]
      have hsqrt_le : Real.sqrt (2 * t - 7 / 50) ≤ 2 * t + 1 / 5 :=
        le_of_sq_le_sq hcmp (by linarith [ht.1])
      linarith
    have hhi : stepGF t ≤ 1 / 5 := by
      dsimp only [stepGF]
      have hcmp : (2 * t + 1 / 10) ^ 2 ≤ Real.sqrt (2 * t - 7 / 50) ^ 2 := by
        rw [hsq]
        nlinarith [ht.1, ht.2]
      have hsqrt_ge : 2 * t + 1 / 10 ≤ Real.sqrt (2 * t - 7 / 50) :=
        le_of_sq_le_sq hcmp hs_nonneg
      linarith
    refine ⟨⟨hlo, hhi⟩, ?_⟩
    rw [quasiNewtonStepGF_iff, hderiv_g]
    dsimp only [f, g, stepGF]
    nlinarith [hsq]
  have hstepFG_mem : ∀ {t : ℝ}, t ∈ Set.Icc (3 / 20 : ℝ) (1 / 5) →
      stepFG t ∈ Set.Icc (3 / 20 : ℝ) (1 / 5) ∧ QuasiNewtonStepFG f g t (stepFG t) := by
    intro t ht
    have hd_pos : 0 < 16 / 25 - 2 * t := by linarith [ht.2]
    have hsq : Real.sqrt (16 / 25 - 2 * t) ^ 2 = 16 / 25 - 2 * t := Real.sq_sqrt hd_pos.le
    have hs_nonneg : 0 ≤ Real.sqrt (16 / 25 - 2 * t) := Real.sqrt_nonneg _
    have hlo : 3 / 20 ≤ stepFG t := by
      dsimp only [stepFG]
      have hcmp : (4 / 5 - 2 * t) ^ 2 ≤ Real.sqrt (16 / 25 - 2 * t) ^ 2 := by
        rw [hsq]
        nlinarith [ht.1, ht.2]
      have hsqrt_ge : 4 / 5 - 2 * t ≤ Real.sqrt (16 / 25 - 2 * t) :=
        le_of_sq_le_sq hcmp hs_nonneg
      linarith
    have hhi : stepFG t ≤ 1 / 5 := by
      dsimp only [stepFG]
      have hcmp : Real.sqrt (16 / 25 - 2 * t) ^ 2 ≤ (9 / 10 - 2 * t) ^ 2 := by
        rw [hsq]
        nlinarith [ht.2]
      have hsqrt_le : Real.sqrt (16 / 25 - 2 * t) ≤ 9 / 10 - 2 * t :=
        le_of_sq_le_sq hcmp (by linarith [ht.2])
      linarith
    refine ⟨⟨hlo, hhi⟩, ?_⟩
    rw [quasiNewtonStepFG_iff, hderiv_f]
    dsimp only [f, g, stepFG]
    nlinarith [hsq]
  have hmem : ∀ k : ℕ, 1 ≤ k → quadStepFGSeq k ∈ Set.Icc (3 / 20 : ℝ) (1 / 5) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases k with _ | _ | k
      · change quadStepFGSeq 1 ∈ _; rw [hx1]; norm_num
      · change quadStepFGSeq 2 ∈ _; rw [hx2]; norm_num
      · have ih' := ih (by omega)
        change (if k + 2 = 0 then (3 / 20 : ℝ)
          else if k + 2 = 1 then 1 / 5
          else if Even (k + 2) then stepFG (quadStepFGSeq (k + 2))
          else stepGF (quadStepFGSeq (k + 2))) ∈ Set.Icc (3 / 20 : ℝ) (1 / 5)
        simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
          show k + 2 ≠ 1 by omega]
        split_ifs
        · exact (hstepFG_mem ih').1
        · exact (hstepGF_mem ih').1
  refine ⟨hx0, hx1, hx2, hmem, fun k ↦ ?_⟩
  rcases k with _ | _ | k
  · simp only [show Even 0 by decide, ↓reduceIte, hx0, hx1, quasiNewtonStepFG_iff, hderiv_f, f, g]
    norm_num
  · simp only [show ¬Even 1 by decide, ↓reduceIte, hx1, hx2, quasiNewtonStepGF_iff, hderiv_g,
      f, g]
    norm_num
  · have hkm := hmem (k + 2) (by omega)
    have hsucc : quadStepFGSeq (k + 1 + 1 + 1) =
        if Even (k + 1 + 1) then stepFG (quadStepFGSeq (k + 1 + 1))
        else stepGF (quadStepFGSeq (k + 1 + 1)) := by
      change (if k + 2 = 0 then (3 / 20 : ℝ)
        else if k + 2 = 1 then 1 / 5
        else if Even (k + 2) then stepFG (quadStepFGSeq (k + 2))
        else stepGF (quadStepFGSeq (k + 2))) = _
      simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
        show k + 2 ≠ 1 by omega]
    rw [hsucc]
    by_cases he : Even (k + 1 + 1)
    · simp only [he, ↓reduceIte]
      exact (hstepFG_mem hkm).2
    · simp only [he, ↓reduceIte]
      exact (hstepGF_mem hkm).2

/-- **Counterexample to the unscaled LHS step bound (missing `1 / γ` factor)**:
For `f(t) = t ^ 2`, `g(t) = t ^ 2 + t / 2 - 39 / 400` on `U = Set.univ` (`α = 2`, `β = 2`,
`γ = 1 / 2`), the alternating sequence `x 0 = 0`, `x 1 = 3 / 20`, `x 2 = 1 / 5`, ... satisfies
smoothness, derivative Lipschitz bounds, and slope separation `|deriv f - deriv g| ≥ γ > 0` on the
open convex set `U`, yet at `k = 0` the inequality
`|Δx 1| * (1 - (α / 2) * |Δx 1|) ≤ (β / (2 * γ)) * |Δx 0| ^ 2` evaluates to `19 / 400 ≤ 18 / 400`,
which is false even though `α = β = 2`. -/
theorem prop_local_convergence_verbatim_disproof :
    ∃ (U : Set ℝ) (f g : ℝ → ℝ) (α β γ : ℝ) (x : ℕ → ℝ),
      IsOpen U ∧ Convex ℝ U ∧ 0 ≤ α ∧ 0 ≤ β ∧ 0 < γ ∧
      (∀ t ∈ U, DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ g t) ∧
      (∀ a ∈ U, ∀ b ∈ U, |deriv f a - deriv f b| ≤ α * |a - b|) ∧
      (∀ a ∈ U, ∀ b ∈ U, |deriv g a - deriv g b| ≤ β * |a - b|) ∧
      (∀ t ∈ U, γ ≤ |deriv f t - deriv g t|) ∧
      (∀ k : ℕ, x k ∈ U) ∧ IsQuasiNewtonAltSeq f g x ∧
      ¬ (|x 2 - x 1| * (1 - (α / 2) * |x 2 - x 1|) ≤ (β / (2 * γ)) * |x 1 - x 0| ^ 2) := by
  obtain ⟨hx0, hx1, hx2, -, hseq⟩ := quad_step_fg_rec_seq_props
  let f : ℝ → ℝ := fun t ↦ t ^ 2
  let g : ℝ → ℝ := fun t ↦ t ^ 2 + t / 2 - 39 / 400
  have hderiv_f : ∀ t : ℝ, deriv f t = 2 * t := fun t ↦
    (by simpa using (hasDerivAt_pow 2 t) : HasDerivAt f (2 * t) t).deriv
  have hderiv_g : ∀ t : ℝ, deriv g t = 2 * t + 1 / 2 := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 + s / 2) (2 * t + 1 / 2) t := by
      convert (hasDerivAt_pow 2 t).add ((hasDerivAt_id t).div_const 2) using 1
      · ext s; simp
      · norm_num
    have hd : HasDerivAt g (2 * t + 1 / 2) t := by
      simpa only [g] using h1.sub_const (39 / 400 : ℝ)
    exact hd.deriv
  refine ⟨Set.univ, f, g, 2, 2, 1 / 2, quadStepFGSeq, isOpen_univ, convex_univ,
    by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, fun _ ↦ Set.mem_univ _, hseq, ?_⟩
  · intro t _
    exact ⟨(hasDerivAt_pow 2 t).differentiableAt,
      (((hasDerivAt_pow 2 t).add ((hasDerivAt_id t).div_const 2)).sub_const
        (39 / 400 : ℝ)).differentiableAt⟩
  · intro a _ b _
    rw [hderiv_f a, hderiv_f b, ← mul_sub, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
  · intro a _ b _
    rw [hderiv_g a, hderiv_g b, show 2 * a + 1 / 2 - (2 * b + 1 / 2) = 2 * (a - b) by ring,
      abs_mul, show |(2 : ℝ)| = 2 by norm_num]
  · intro t _
    rw [hderiv_f t, hderiv_g t, show 2 * t - (2 * t + 1 / 2) = -(1 / 2) by ring]
    norm_num
  · rw [hx0, hx1, hx2]
    norm_num

/-- **Counterexample to swapped Lipschitz constants `(α, β)` at even parity**:
For `f(t) = t ^ 2`, `g(t) = 2 * t - 1 / 4` on `U = Set.Ioo (-1 / 2) (1 / 2)` (`α = 2`, `β = 0`,
`γ = 1`), the alternating sequence `x 0 = 0`, `x 1 = 1 / 8`, `x (k + 2) = 1 - Real.sqrt 3 / 2`
satisfies smoothness, derivative Lipschitz bounds, and slope separation on the open convex set `U`,
yet `|Δx 1| * (1 - (α / (2 * γ)) * |Δx 1|) ≤ (β / (2 * γ)) * |Δx 0| ^ 2` fails at `k = 0` since
the left-hand side is strictly positive while the right-hand side is `0`. -/
theorem prop_local_convergence_naive_div_gamma_disproof :
    ∃ (U : Set ℝ) (f g : ℝ → ℝ) (α β γ : ℝ) (x : ℕ → ℝ),
      IsOpen U ∧ Convex ℝ U ∧ 0 ≤ α ∧ 0 ≤ β ∧ 0 < γ ∧
      (∀ t ∈ U, DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ g t) ∧
      (∀ a ∈ U, ∀ b ∈ U, |deriv f a - deriv f b| ≤ α * |a - b|) ∧
      (∀ a ∈ U, ∀ b ∈ U, |deriv g a - deriv g b| ≤ β * |a - b|) ∧
      (∀ t ∈ U, γ ≤ |deriv f t - deriv g t|) ∧
      (∀ k : ℕ, x k ∈ U) ∧ IsQuasiNewtonAltSeq f g x ∧
      ¬ (|x 2 - x 1| * (1 - (α / (2 * γ)) * |x 2 - x 1|) ≤ (β / (2 * γ)) * |x 1 - x 0| ^ 2) := by
  let U : Set ℝ := Set.Ioo (-1 / 2) (1 / 2)
  let f : ℝ → ℝ := fun t ↦ t ^ 2
  let g : ℝ → ℝ := fun t ↦ 2 * t - 1 / 4
  let r : ℝ := 1 - Real.sqrt 3 / 2
  let x : ℕ → ℝ := fun k ↦ match k with
    | 0 => 0
    | 1 => 1 / 8
    | _ + 2 => r
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr_gt : 1 / 8 < r := by
    have hlt : Real.sqrt 3 < 7 / 4 := by
      have hcmp : Real.sqrt 3 ^ 2 < (7 / 4 : ℝ) ^ 2 := by rw [hsq3]; norm_num
      exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hcmp
    dsimp only [r]
    linarith
  have hr_lt : r < 1 / 4 := by
    have hgt : 3 / 2 < Real.sqrt 3 := by
      have hcmp : (3 / 2 : ℝ) ^ 2 < Real.sqrt 3 ^ 2 := by rw [hsq3]; norm_num
      exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 3) hcmp
    dsimp only [r]
    linarith
  have hderiv_f : ∀ t : ℝ, deriv f t = 2 * t := fun t ↦
    (by simpa using (hasDerivAt_pow 2 t) : HasDerivAt f (2 * t) t).deriv
  have hderiv_g : ∀ t : ℝ, deriv g t = 2 := fun t ↦ by
    have hg : HasDerivAt g 2 t := by
      convert ((hasDerivAt_id t).const_mul 2).sub_const (1 / 4 : ℝ) using 1
      · ext s; simp [g]
      · simp
    exact hg.deriv
  have hfr_eq : f r = g r := by
    dsimp only [f, g, r]
    nlinarith [hsq3]
  refine ⟨U, f, g, 2, 0, 1, x, isOpen_Ioo, convex_Ioo _ _,
    by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _
    exact ⟨(hasDerivAt_pow 2 t).differentiableAt,
      (((hasDerivAt_id t).const_mul 2).sub_const (1 / 4 : ℝ)).differentiableAt⟩
  · intro a _ b _
    rw [hderiv_f a, hderiv_f b, ← mul_sub, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
  · intro a _ b _
    rw [hderiv_g a, hderiv_g b, sub_self, abs_zero, zero_mul]
  · intro t ht
    rw [hderiv_f t, hderiv_g t, abs_sub_comm]
    have hpos : 0 ≤ 2 - 2 * t := by linarith [ht.2]
    rw [abs_of_nonneg hpos]
    linarith [ht.2]
  · intro k
    rcases k with _ | _ | k
    · simp only [x, U, Set.mem_Ioo]; norm_num
    · simp only [x, U, Set.mem_Ioo]; norm_num
    · simp only [x, U, Set.mem_Ioo]; exact ⟨by linarith, by linarith⟩
  · intro k
    rcases k with _ | _ | k
    · simp only [show Even 0 by decide, ↓reduceIte, quasiNewtonStepFG_iff, x, hderiv_f, f, g]
      norm_num
    · simp only [show ¬Even 1 by decide, ↓reduceIte, quasiNewtonStepGF_iff, x, hderiv_g, f, g]
      dsimp only [r]
      nlinarith [hsq3]
    · by_cases he : Even (k + 2)
      · simp only [he, ↓reduceIte, quasiNewtonStepFG_iff, x, sub_self, mul_zero, add_zero, hfr_eq]
      · simp only [he, ↓reduceIte, quasiNewtonStepGF_iff, x, sub_self, mul_zero, add_zero, hfr_eq]
  · simp only [x]
    have hdx_pos : 0 < |r - 1 / 8| := abs_pos.mpr (sub_ne_zero.mpr hr_gt.ne')
    have hfac_pos : 0 < 1 - (2 / (2 * 1)) * |r - 1 / 8| := by
      rw [abs_of_pos (sub_pos.mpr hr_gt)]
      linarith
    have hpos : 0 < |r - 1 / 8| * (1 - (2 / (2 * 1)) * |r - 1 / 8|) := mul_pos hdx_pos hfac_pos
    simpa only [zero_div, zero_mul, not_le] using hpos

/-- **Counterexample without convexity / segment containment of `U`**:
On the disconnected open set `U = Set.Iio 1 ∪ Set.Ioi 2`, locally affine functions `f` and `g`
(`α = 0`, `β = 0`, `γ = 1`) satisfy differentiability, `0`-Lipschitz derivative bounds, and slope
separation `|deriv f - deriv g| = 1 ≥ γ` on `U`, yet `x 0 = 0`, `x 1 = 3`, `x (k + 2) = 6` forms an
`IsQuasiNewtonAltSeq` in `U` violating the quadratic step bound (`3 ≤ 0` is false). -/
theorem prop_local_convergence_nonconvex_disproof :
    ∃ (U : Set ℝ) (f g : ℝ → ℝ) (α β γ : ℝ) (x : ℕ → ℝ),
      IsOpen U ∧ 0 ≤ α ∧ 0 ≤ β ∧ 0 < γ ∧
      (∀ t ∈ U, DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ g t) ∧
      (∀ a ∈ U, ∀ b ∈ U, |deriv f a - deriv f b| ≤ α * |a - b|) ∧
      (∀ a ∈ U, ∀ b ∈ U, |deriv g a - deriv g b| ≤ β * |a - b|) ∧
      (∀ t ∈ U, γ ≤ |deriv f t - deriv g t|) ∧
      (∀ k : ℕ, x k ∈ U) ∧ IsQuasiNewtonAltSeq f g x ∧
      ¬ (|x 2 - x 1| * (1 - (α / (2 * γ)) * |x 2 - x 1|) ≤ (α / (2 * γ)) * |x 1 - x 0| ^ 2) := by
  let U : Set ℝ := Set.Iio 1 ∪ Set.Ioi 2
  let f : ℝ → ℝ := fun t ↦ if t < 3 / 2 then t else t + 3
  let g : ℝ → ℝ := fun t ↦ if t < 3 / 2 then 2 * t + 3 else 2 * t - 3
  let x : ℕ → ℝ := fun k ↦ match k with
    | 0 => 0
    | 1 => 3
    | _ + 2 => 6
  have hf_deriv : ∀ t ∈ U, HasDerivAt f 1 t := fun t ht ↦ by
    rcases ht with hlt | hgt
    · have hev : f =ᶠ[𝓝 t] id :=
        Filter.Eventually.mono (Iio_mem_nhds (hlt.trans (by norm_num : (1 : ℝ) < 3 / 2)))
          fun s hs ↦ by simp only [f, hs, ↓reduceIte, id_eq]
      exact (hasDerivAt_id t).congr_of_eventuallyEq hev
    · have hev : f =ᶠ[𝓝 t] (fun s ↦ s + 3) :=
        Filter.Eventually.mono (Ioi_mem_nhds ((by norm_num : (3 / 2 : ℝ) < 2).trans hgt))
          fun s (hs : 3 / 2 < s) ↦ by simp only [f, not_lt.mpr hs.le, ↓reduceIte]
      exact ((hasDerivAt_id t).add_const 3).congr_of_eventuallyEq hev
  have hg_deriv : ∀ t ∈ U, HasDerivAt g 2 t := fun t ht ↦ by
    rcases ht with hlt | hgt
    · have hev : g =ᶠ[𝓝 t] (fun s ↦ 2 * s + 3) :=
        Filter.Eventually.mono (Iio_mem_nhds (hlt.trans (by norm_num : (1 : ℝ) < 3 / 2)))
          fun s hs ↦ by simp only [g, hs, ↓reduceIte]
      simpa only [mul_one] using (((hasDerivAt_id t).const_mul 2).add_const 3).congr_of_eventuallyEq
        hev
    · have hev : g =ᶠ[𝓝 t] (fun s ↦ 2 * s - 3) :=
        Filter.Eventually.mono (Ioi_mem_nhds ((by norm_num : (3 / 2 : ℝ) < 2).trans hgt))
          fun s (hs : 3 / 2 < s) ↦ by simp only [g, not_lt.mpr hs.le, ↓reduceIte]
      simpa only [mul_one] using (((hasDerivAt_id t).const_mul 2).sub_const 3).congr_of_eventuallyEq
        hev
  refine ⟨U, f, g, 0, 0, 1, x, isOpen_Iio.union isOpen_Ioi, le_rfl, le_rfl, one_pos,
    fun t ht ↦ ⟨(hf_deriv t ht).differentiableAt, (hg_deriv t ht).differentiableAt⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb
    rw [(hf_deriv a ha).deriv, (hf_deriv b hb).deriv, sub_self, abs_zero, zero_mul]
  · intro a ha b hb
    rw [(hg_deriv a ha).deriv, (hg_deriv b hb).deriv, sub_self, abs_zero, zero_mul]
  · intro t ht
    rw [(hf_deriv t ht).deriv, (hg_deriv t ht).deriv]
    norm_num
  · intro k
    rcases k with _ | _ | k
    · exact Or.inl (by dsimp [x]; norm_num)
    · exact Or.inr (by dsimp [x]; norm_num)
    · exact Or.inr (by dsimp [x]; norm_num)
  · intro k
    rcases k with _ | _ | k
    · simp only [show Even 0 by decide, ↓reduceIte, quasiNewtonStepFG_iff, x,
        (hf_deriv 0 (Or.inl (by norm_num))).deriv]
      simp only [f, g]
      norm_num
    · simp only [show ¬Even 1 by decide, ↓reduceIte, quasiNewtonStepGF_iff, x,
        (hg_deriv 3 (Or.inr (by norm_num))).deriv]
      simp only [f, g]
      norm_num
    · have hfg6 : f 6 = g 6 := by simp only [f, g]; norm_num
      by_cases he : Even (k + 2)
      · simp only [he, ↓reduceIte, quasiNewtonStepFG_iff, x, sub_self, mul_zero, add_zero, hfg6]
      · simp only [he, ↓reduceIte, quasiNewtonStepGF_iff, x, sub_self, mul_zero, add_zero, hfg6]
  · simp only [x]
    norm_num

end LocalConvergenceDisproofs

/-! ### 3. Local Quadratic Convergence and Eigencurve Application -/

section QuadraticConvergence

private lemma step_fg_root_error_bound {f g : ℝ → ℝ} {U : Set ℝ} {x_star u v α β γ : ℝ}
    (hxU : Set.uIcc x_star u ⊆ U) (hxv : Set.uIcc x_star v ⊆ U)
    (hf_diff : ∀ z ∈ U, DifferentiableAt ℝ f z)
    (hg_diff : ∀ z ∈ U, DifferentiableAt ℝ g z)
    (hf_lip : ∀ a ∈ U, ∀ b ∈ U, |deriv f a - deriv f b| ≤ α * |a - b|)
    (hg_lip : ∀ a ∈ U, ∀ b ∈ U, |deriv g a - deriv g b| ≤ β * |a - b|)
    (hγ_pos : 0 < γ) (hgap : γ ≤ |deriv f x_star - deriv g x_star|)
    (hinter : f x_star = g x_star) (hstep : QuasiNewtonStepFG f g u v)
    (hr_bound : α * |u - x_star| + (β / 2) * |v - x_star| ≤ γ / 2) :
    |v - x_star| ≤ (α / γ) * |u - x_star| ^ 2 := by
  have huf : Set.uIcc u x_star ⊆ U := by simpa only [Set.uIcc_comm] using hxU
  have hRf : |f x_star - f u - deriv f u * (x_star - u)| ≤ (α / 2) * (u - x_star) ^ 2 := by
    simpa only [sub_sq_comm] using abs_sub_sub_deriv_mul_le_of_lipschitzOn_deriv
      (fun z hz ↦ hf_diff z (huf hz)) (fun a ha b hb ↦ hf_lip a (huf ha) b (huf hb))
  have hRg : |g v - g x_star - deriv g x_star * (v - x_star)| ≤ (β / 2) * (v - x_star) ^ 2 :=
    abs_sub_sub_deriv_mul_le_of_lipschitzOn_deriv (fun z hz ↦ hg_diff z (hxv hz))
      (fun a ha b hb ↦ hg_lip a (hxv ha) b (hxv hb))
  have hid : (deriv f u - deriv g x_star) * (v - x_star) =
      (g v - g x_star - deriv g x_star * (v - x_star)) +
        (f x_star - f u - deriv f u * (x_star - u)) := by
    have hs : f u + deriv f u * (v - u) = g v := hstep
    linarith
  have hslope_lb : γ - α * |u - x_star| ≤ |deriv f u - deriv g x_star| := by
    have htri : |deriv f x_star - deriv g x_star| ≤
        |deriv f x_star - deriv f u| + |deriv f u - deriv g x_star| := by
      simpa only [sub_add_sub_cancel] using
        abs_add_le (deriv f x_star - deriv f u) (deriv f u - deriv g x_star)
    have hfl : |deriv f x_star - deriv f u| ≤ α * |u - x_star| := by
      simpa only [abs_sub_comm] using
        hf_lip x_star (hxU Set.left_mem_uIcc) u (hxU Set.right_mem_uIcc)
    linarith
  have hgam : (γ - α * |u - x_star|) * |v - x_star| ≤
      (β / 2) * |v - x_star| ^ 2 + (α / 2) * |u - x_star| ^ 2 := by
    calc (γ - α * |u - x_star|) * |v - x_star|
        ≤ |deriv f u - deriv g x_star| * |v - x_star| :=
          mul_le_mul_of_nonneg_right hslope_lb (abs_nonneg _)
      _ = |(deriv f u - deriv g x_star) * (v - x_star)| := (abs_mul _ _).symm
      _ ≤ |g v - g x_star - deriv g x_star * (v - x_star)| +
            |f x_star - f u - deriv f u * (x_star - u)| := by
          rw [hid]; exact abs_add_le _ _
      _ ≤ (β / 2) * (v - x_star) ^ 2 + (α / 2) * (u - x_star) ^ 2 := add_le_add hRg hRf
      _ = (β / 2) * |v - x_star| ^ 2 + (α / 2) * |u - x_star| ^ 2 := by simp only [sq_abs]
  have hhalf : (γ / 2) * |v - x_star| ≤ (α / 2) * |u - x_star| ^ 2 := by
    have h1 : (γ - α * |u - x_star| - (β / 2) * |v - x_star|) * |v - x_star| ≤
        (α / 2) * |u - x_star| ^ 2 := by
      nlinarith
    have h2 : (γ / 2) * |v - x_star| ≤
        (γ - α * |u - x_star| - (β / 2) * |v - x_star|) * |v - x_star| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    exact h2.trans h1
  rw [div_mul_eq_mul_div, le_div_iff₀ hγ_pos]
  linarith

private lemma exists_step_fg_in_closedBall {f g : ℝ → ℝ} {U : Set ℝ} {x_star r u α β γ : ℝ}
    (hr_pos : 0 < r) (hrU : Metric.closedBall x_star r ⊆ U)
    (hf_diff : ∀ z ∈ U, DifferentiableAt ℝ f z)
    (hg_diff : ∀ z ∈ U, DifferentiableAt ℝ g z)
    (hf_lip : ∀ a ∈ U, ∀ b ∈ U, |deriv f a - deriv f b| ≤ α * |a - b|)
    (hg_lip : ∀ a ∈ U, ∀ b ∈ U, |deriv g a - deriv g b| ≤ β * |a - b|)
    (hγ_pos : 0 < γ) (hgap : γ ≤ |deriv f x_star - deriv g x_star|)
    (hinter : f x_star = g x_star) (hu : u ∈ Metric.closedBall x_star r)
    (hcontract : 2 * (α + β) * r ≤ γ) :
    ∃ v ∈ Metric.closedBall x_star r, QuasiNewtonStepFG f g u v := by
  have huU : u ∈ U := hrU hu
  have hxU : x_star ∈ U := hrU (Metric.mem_closedBall_self hr_pos.le)
  have hu_dist : |u - x_star| ≤ r := by simpa [Real.dist_eq] using Metric.mem_closedBall.mp hu
  have hα_nonneg : 0 ≤ α := by
    have h1 := hf_lip x_star hxU (x_star + r)
      (hrU (by simp only [Metric.mem_closedBall, Real.dist_eq, add_sub_cancel_left,
        abs_of_pos hr_pos, le_rfl]))
    nlinarith [abs_nonneg (deriv f x_star - deriv f (x_star + r)),
      show 0 < |x_star - (x_star + r)| by simpa [abs_neg, abs_of_pos hr_pos] using hr_pos]
  have hβ_nonneg : 0 ≤ β := by
    have h1 := hg_lip x_star hxU (x_star + r)
      (hrU (by simp only [Metric.mem_closedBall, Real.dist_eq, add_sub_cancel_left,
        abs_of_pos hr_pos, le_rfl]))
    nlinarith [abs_nonneg (deriv g x_star - deriv g (x_star + r)),
      show 0 < |x_star - (x_star + r)| by simpa [abs_neg, abs_of_pos hr_pos] using hr_pos]
  let φ : ℝ → ℝ := fun y ↦ g y - f u - deriv f u * (y - u)
  have hIcc_sub : Set.Icc (x_star - r) (x_star + r) ⊆ Metric.closedBall x_star r := fun y hy ↦ by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_le_iff]
    exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hφ_cont : ContinuousOn φ (Set.Icc (x_star - r) (x_star + r)) := fun y hy ↦ by
    have hy_diff := hg_diff y (hrU (hIcc_sub hy))
    exact (hy_diff.continuousAt.sub continuousAt_const).sub
      (continuousAt_const.mul (continuousAt_id.sub continuousAt_const)) |>.continuousWithinAt
  have huf : Set.uIcc u x_star ⊆ U :=
    ((convex_closedBall x_star r).ordConnected.uIcc_subset
      hu (Metric.mem_closedBall_self hr_pos.le)).trans hrU
  have hRf : |f x_star - f u - deriv f u * (x_star - u)| ≤ (α / 2) * r ^ 2 := by
    have h0 := abs_sub_sub_deriv_mul_le_of_lipschitzOn_deriv (fun z hz ↦ hf_diff z (huf hz))
      (fun a ha b hb ↦ hf_lip a (huf ha) b (huf hb))
    have hsq : (u - x_star) ^ 2 ≤ r ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (u - x_star)]) hu_dist
    nlinarith
  have hRg_end : ∀ y ∈ Set.Icc (x_star - r) (x_star + r),
      |g y - g x_star - deriv g x_star * (y - x_star)| ≤ (β / 2) * r ^ 2 := fun y hy ↦ by
    have hxy : Set.uIcc x_star y ⊆ U :=
      ((convex_closedBall x_star r).ordConnected.uIcc_subset
        (Metric.mem_closedBall_self hr_pos.le) (hIcc_sub hy)).trans hrU
    have h0 := abs_sub_sub_deriv_mul_le_of_lipschitzOn_deriv (fun z hz ↦ hg_diff z (hxy hz))
      (fun a ha b hb ↦ hg_lip a (hxy ha) b (hxy hb))
    have hyr : |y - x_star| ≤ r := by
      simpa [Real.dist_eq] using Metric.mem_closedBall.mp (hIcc_sub hy)
    have hsq : (y - x_star) ^ 2 ≤ r ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (y - x_star)]) hyr
    nlinarith
  have hfu_lip : |deriv f u - deriv f x_star| ≤ α * r :=
    (hf_lip u huU x_star hxU).trans (mul_le_mul_of_nonneg_left hu_dist hα_nonneg)
  have hφ_id : ∀ y : ℝ, φ y = (deriv g x_star - deriv f u) * (y - x_star) +
      (g y - g x_star - deriv g x_star * (y - x_star)) +
      (f x_star - f u - deriv f u * (x_star - u)) := fun y ↦ by
    dsimp only [φ]; linarith
  have hlo_mem : x_star - r ∈ Set.Icc (x_star - r) (x_star + r) := ⟨by linarith, by linarith⟩
  have hhi_mem : x_star + r ∈ Set.Icc (x_star - r) (x_star + r) := ⟨by linarith, by linarith⟩
  have hlo_g := hRg_end (x_star - r) hlo_mem
  have hhi_g := hRg_end (x_star + r) hhi_mem
  have hsum_err : ((α + β) / 2) * r ^ 2 < γ * r := by nlinarith
  rcases le_or_gt 0 (deriv f x_star - deriv g x_star) with hsign | hsign
  · have hS : γ ≤ deriv f x_star - deriv g x_star := by rwa [abs_of_nonneg hsign] at hgap
    have hslope : deriv g x_star - deriv f u ≤ -γ + α * r := by
      linarith [abs_le.mp hfu_lip]
    have hpos_lo : 0 ≤ φ (x_star - r) := by
      rw [hφ_id (x_star - r), show x_star - r - x_star = -r by ring]
      nlinarith [abs_le.mp hlo_g, abs_le.mp hRf]
    have hneg_hi : φ (x_star + r) ≤ 0 := by
      rw [hφ_id (x_star + r), show x_star + r - x_star = r by ring]
      nlinarith [abs_le.mp hhi_g, abs_le.mp hRf]
    obtain ⟨v, hv_mem, hv0⟩ := intermediate_value_Icc' (by linarith : x_star - r ≤ x_star + r)
      hφ_cont ⟨hneg_hi, hpos_lo⟩
    exact ⟨v, hIcc_sub hv_mem, by dsimp only [φ] at hv0; rw [quasiNewtonStepFG_iff]; linarith⟩
  · have hS : deriv f x_star - deriv g x_star ≤ -γ := by
      rw [abs_of_neg hsign] at hgap; linarith
    have hslope : γ - α * r ≤ deriv g x_star - deriv f u := by
      linarith [abs_le.mp hfu_lip]
    have hneg_lo : φ (x_star - r) ≤ 0 := by
      rw [hφ_id (x_star - r), show x_star - r - x_star = -r by ring]
      nlinarith [abs_le.mp hlo_g, abs_le.mp hRf]
    have hpos_hi : 0 ≤ φ (x_star + r) := by
      rw [hφ_id (x_star + r), show x_star + r - x_star = r by ring]
      nlinarith [abs_le.mp hhi_g, abs_le.mp hRf]
    obtain ⟨v, hv_mem, hv0⟩ := intermediate_value_Icc (by linarith : x_star - r ≤ x_star + r)
      hφ_cont ⟨hneg_lo, hpos_hi⟩
    exact ⟨v, hIcc_sub hv_mem, by dsimp only [φ] at hv0; rw [quasiNewtonStepFG_iff]; linarith⟩

/-- **Local quadratic convergence of alternating quasi-Newton sequences**:
near a simple intersection `f x_star = g x_star` in a closed ball `Metric.closedBall x_star r ⊆ U`
satisfying the explicit contraction condition `2 * (α + β) * r ≤ γ`, any alternating sequence
`IsQuasiNewtonAltSeq f g x` remaining in `Metric.closedBall x_star r` satisfies quadratic error
decay `|x (k + 1) - x_star| ≤ (max α β / γ) * |x k - x_star| ^ 2` and converges to `x_star`. -/
theorem tendsto_isQuasiNewtonAltSeq_quadratic {f g : ℝ → ℝ} {U : Set ℝ} {x_star r α β γ : ℝ}
    (hr_pos : 0 < r) (hrU : Metric.closedBall x_star r ⊆ U)
    (hf_diff : ∀ z ∈ U, DifferentiableAt ℝ f z)
    (hg_diff : ∀ z ∈ U, DifferentiableAt ℝ g z)
    (hf_lip : ∀ a ∈ U, ∀ b ∈ U, |deriv f a - deriv f b| ≤ α * |a - b|)
    (hg_lip : ∀ a ∈ U, ∀ b ∈ U, |deriv g a - deriv g b| ≤ β * |a - b|)
    (hγ_pos : 0 < γ) (hgap : ∀ z ∈ U, γ ≤ |deriv f z - deriv g z|)
    (hinter : f x_star = g x_star) (hcontract : 2 * (α + β) * r ≤ γ)
    {x : ℕ → ℝ} (hx_ball : ∀ k, x k ∈ Metric.closedBall x_star r)
    (hx : IsQuasiNewtonAltSeq f g x) :
    Tendsto x atTop (𝓝 x_star) ∧
      ∀ k : ℕ, |x (k + 1) - x_star| ≤ (max α β / γ) * |x k - x_star| ^ 2 := by
  have hx_star_mem : x_star ∈ U := hrU (Metric.mem_closedBall_self hr_pos.le)
  have hα_nonneg : 0 ≤ α := by
    have h1 := hf_lip x_star hx_star_mem (x_star + r)
      (hrU (by simp only [Metric.mem_closedBall, Real.dist_eq, add_sub_cancel_left,
        abs_of_pos hr_pos, le_rfl]))
    nlinarith [abs_nonneg (deriv f x_star - deriv f (x_star + r)),
      show 0 < |x_star - (x_star + r)| by simpa [abs_neg, abs_of_pos hr_pos] using hr_pos]
  have hβ_nonneg : 0 ≤ β := by
    have h1 := hg_lip x_star hx_star_mem (x_star + r)
      (hrU (by simp only [Metric.mem_closedBall, Real.dist_eq, add_sub_cancel_left,
        abs_of_pos hr_pos, le_rfl]))
    nlinarith [abs_nonneg (deriv g x_star - deriv g (x_star + r)),
      show 0 < |x_star - (x_star + r)| by simpa [abs_neg, abs_of_pos hr_pos] using hr_pos]
  have hseg : ∀ k : ℕ, Set.uIcc x_star (x k) ⊆ U := fun k ↦
    ((convex_closedBall x_star r).ordConnected.uIcc_subset (Metric.mem_closedBall_self hr_pos.le)
      (hx_ball k)).trans hrU
  have hquad : ∀ k : ℕ, |x (k + 1) - x_star| ≤ (max α β / γ) * |x k - x_star| ^ 2 := by
    intro k
    have hk_dist : |x k - x_star| ≤ r := by
      simpa [Real.dist_eq] using Metric.mem_closedBall.mp (hx_ball k)
    have hk1_dist : |x (k + 1) - x_star| ≤ r := by
      simpa [Real.dist_eq] using Metric.mem_closedBall.mp (hx_ball (k + 1))
    have hstep := hx k
    by_cases he : Even k
    · simp only [he, ↓reduceIte] at hstep
      have hbd := step_fg_root_error_bound (hseg k) (hseg (k + 1)) hf_diff hg_diff hf_lip hg_lip
        hγ_pos (hgap x_star hx_star_mem) hinter hstep
        (by nlinarith [hk_dist, hk1_dist])
      exact hbd.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (le_max_left α β) hγ_pos.le) (sq_nonneg _))
    · simp only [he, ↓reduceIte] at hstep
      have hbd := step_fg_root_error_bound (hseg k) (hseg (k + 1)) hg_diff hf_diff hg_lip hf_lip
        hγ_pos (by simpa only [abs_sub_comm] using hgap x_star hx_star_mem) hinter.symm hstep
        (by nlinarith [hk_dist, hk1_dist])
      exact hbd.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (le_max_right α β) hγ_pos.le) (sq_nonneg _))
  have hhalf : ∀ k : ℕ, |x k - x_star| ≤ (1 / 2 : ℝ) ^ k * r := by
    intro k
    induction k with
    | zero => simpa [Real.dist_eq] using Metric.mem_closedBall.mp (hx_ball 0)
    | succ k ih =>
      have hk_dist : |x k - x_star| ≤ r := by
        simpa [Real.dist_eq] using Metric.mem_closedBall.mp (hx_ball k)
      have hM : max α β / γ * r ≤ 1 / 2 := by
        have hmax_le : max α β ≤ α + β := max_le (by linarith) (by linarith)
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hγ_pos (by norm_num)]
        nlinarith
      calc |x (k + 1) - x_star| ≤ (max α β / γ) * |x k - x_star| ^ 2 := hquad k
        _ = ((max α β / γ) * |x k - x_star|) * |x k - x_star| := by ring
        _ ≤ ((max α β / γ) * r) * ((1 / 2 : ℝ) ^ k * r) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hk_dist (by positivity)) ih (abs_nonneg _)
              (by positivity)
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * r) := mul_le_mul_of_nonneg_right hM (by positivity)
        _ = (1 / 2 : ℝ) ^ (k + 1) * r := by rw [pow_succ']; ring
  have htend : Tendsto x atTop (𝓝 x_star) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * r) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).mul_const r
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow) ε hε
    refine ⟨N, fun k hk ↦ ?_⟩
    have hNk := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hNk
    rw [Real.dist_eq]
    exact (hhalf k).trans_lt hNk
  exact ⟨htend, hquad⟩

/-- **Existence and local quadratic convergence from any initial point below the contraction
threshold**: given `Metric.closedBall x_star r ⊆ U` with `2 * (α + β) * r ≤ γ` and any starting
point `x₀ ∈ Metric.closedBall x_star r`, there exists an alternating sequence
`IsQuasiNewtonAltSeq f g x` starting at `x₀` that remains inside `Metric.closedBall x_star r`,
converges to `x_star`, and satisfies quadratic error decay
`|x (k + 1) - x_star| ≤ (max α β / γ) * |x k - x_star| ^ 2`. -/
theorem exists_isQuasiNewtonAltSeq_quadratic {f g : ℝ → ℝ} {U : Set ℝ} {x_star r α β γ : ℝ}
    (hr_pos : 0 < r) (hrU : Metric.closedBall x_star r ⊆ U)
    (hf_diff : ∀ z ∈ U, DifferentiableAt ℝ f z)
    (hg_diff : ∀ z ∈ U, DifferentiableAt ℝ g z)
    (hf_lip : ∀ a ∈ U, ∀ b ∈ U, |deriv f a - deriv f b| ≤ α * |a - b|)
    (hg_lip : ∀ a ∈ U, ∀ b ∈ U, |deriv g a - deriv g b| ≤ β * |a - b|)
    (hγ_pos : 0 < γ) (hgap : ∀ z ∈ U, γ ≤ |deriv f z - deriv g z|)
    (hinter : f x_star = g x_star) (hcontract : 2 * (α + β) * r ≤ γ)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Metric.closedBall x_star r) :
    ∃ x : ℕ → ℝ, x 0 = x₀ ∧ IsQuasiNewtonAltSeq f g x ∧
      (∀ k, x k ∈ Metric.closedBall x_star r) ∧ Tendsto x atTop (𝓝 x_star) ∧
      (∀ k : ℕ, |x (k + 1) - x_star| ≤ (max α β / γ) * |x k - x_star| ^ 2) := by
  have hx_star_mem : x_star ∈ U := hrU (Metric.mem_closedBall_self hr_pos.le)
  have hstep_fg : ∀ u : {z : ℝ // z ∈ Metric.closedBall x_star r},
      ∃ v : {z : ℝ // z ∈ Metric.closedBall x_star r}, QuasiNewtonStepFG f g u.1 v.1 := by
    intro u
    obtain ⟨v, hv_mem, hv_step⟩ := exists_step_fg_in_closedBall hr_pos hrU hf_diff hg_diff hf_lip
      hg_lip hγ_pos (hgap x_star hx_star_mem) hinter u.2 hcontract
    exact ⟨⟨v, hv_mem⟩, hv_step⟩
  have hstep_gf : ∀ u : {z : ℝ // z ∈ Metric.closedBall x_star r},
      ∃ v : {z : ℝ // z ∈ Metric.closedBall x_star r}, QuasiNewtonStepGF f g u.1 v.1 := by
    intro u
    obtain ⟨v, hv_mem, hv_step⟩ := exists_step_fg_in_closedBall hr_pos hrU hg_diff hf_diff hg_lip
      hf_lip hγ_pos (by simpa only [abs_sub_comm] using hgap x_star hx_star_mem) hinter.symm
      u.2 (by linarith)
    exact ⟨⟨v, hv_mem⟩, hv_step⟩
  choose nextFG hnextFG using hstep_fg
  choose nextGF hnextGF using hstep_gf
  let seq : ℕ → {z : ℝ // z ∈ Metric.closedBall x_star r} :=
    Nat.rec ⟨x₀, hx₀⟩ fun k prev ↦ if Even k then nextFG prev else nextGF prev
  let x : ℕ → ℝ := fun k ↦ (seq k).1
  have hx_ball : ∀ k, x k ∈ Metric.closedBall x_star r := fun k ↦ (seq k).2
  have hx_alt : IsQuasiNewtonAltSeq f g x := by
    intro k
    change (if Even k then QuasiNewtonStepFG f g (seq k).1 (seq (k + 1)).1
      else QuasiNewtonStepGF f g (seq k).1 (seq (k + 1)).1)
    have hsucc : seq (k + 1) = if Even k then nextFG (seq k) else nextGF (seq k) := rfl
    rw [hsucc]
    by_cases he : Even k
    · simp only [he, ↓reduceIte]; exact hnextFG (seq k)
    · simp only [he, ↓reduceIte]; exact hnextGF (seq k)
  obtain ⟨htend, hquad⟩ := tendsto_isQuasiNewtonAltSeq_quadratic hr_pos hrU hf_diff hg_diff hf_lip
    hg_lip hγ_pos hgap hinter hcontract hx_ball hx_alt
  exact ⟨x, rfl, hx_alt, hx_ball, htend, hquad⟩

end QuadraticConvergence

section EigencurveLocalConvergence

private lemma exists_lipschitz_deriv_on_closedBall {f : ℝ → ℝ} {U : Set ℝ} {x₀ : ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hx₀ : x₀ ∈ U) :
    ∃ r > 0, Metric.closedBall x₀ r ⊆ U ∧ ∃ L ≥ 0,
      ∀ a ∈ Metric.closedBall x₀ r, ∀ b ∈ Metric.closedBall x₀ r,
        |deriv f a - deriv f b| ≤ L * |a - b| := by
  obtain ⟨r, hr_pos, hrU⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  have hhalf_pos : 0 < r / 2 := half_pos hr_pos
  have hcb_sub : Metric.closedBall x₀ (r / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hrU
  have hf' : ContDiffOn ℝ 1 (deriv f) U := hf.deriv_of_isOpen hU (by simp)
  have hf''_cont : ContinuousOn (deriv (deriv f)) U :=
    hf'.continuousOn_deriv_of_isOpen hU (le_refl 1)
  have hcomp_cont : ContinuousOn (fun z ↦ ‖deriv (deriv f) z‖) (Metric.closedBall x₀ (r / 2)) :=
    (hf''_cont.mono hcb_sub).norm
  have hne : (Metric.closedBall x₀ (r / 2)).Nonempty :=
    ⟨x₀, Metric.mem_closedBall_self hhalf_pos.le⟩
  obtain ⟨z₀, -, hz₀_max⟩ := (isCompact_closedBall x₀ (r / 2)).exists_isMaxOn hne hcomp_cont
  let L : ℝ := ‖deriv (deriv f) z₀‖
  have hL_nonneg : 0 ≤ L := norm_nonneg _
  have hdiff' : ∀ z ∈ Metric.closedBall x₀ (r / 2), DifferentiableAt ℝ (deriv f) z := fun z hz ↦
    (hf'.differentiableOn (by simp) z (hcb_sub hz)).differentiableAt (hU.mem_nhds (hcb_sub hz))
  have hlip := (convex_closedBall x₀ (r / 2)).lipschitzOnWith_of_nnNorm_deriv_le
    (C := ⟨L, hL_nonneg⟩) hdiff'
    (fun z hz ↦ NNReal.coe_le_coe.mp (by rw [coe_nnNorm]; exact hz₀_max hz))
  refine ⟨r / 2, hhalf_pos, hcb_sub, L, hL_nonneg, fun a ha b hb ↦ ?_⟩
  have h := (lipschitzOnWith_iff_dist_le_mul.mp hlip) a ha b hb
  rw [Real.dist_eq, Real.dist_eq] at h
  exact h


/-- **Local quadratic convergence at a simple eigencurve intersection**:
under `IsRightDefinite`, if `(lam₀, mu₀)` has index `(i, j)` (`HasTwoParamIndex`)
and `0` is a simple eigenvalue of both `A₁ + lam₀ • B₁ + mu₀ • C₁` (with eigenvector `u₀`) and
`A₂ + lam₀ • B₂ + mu₀ • C₂` (with eigenvector `v₀`), then there exist smooth `C^∞` local
eigencurve functions `muL, muR : ℝ → ℝ` on an open neighborhood of `Metric.closedBall lam₀ r`
(`0 < r`) parametrized on `eigencurveLeft` and `eigencurveRight`, strictly
separated slopes `|deriv muL lam₀ - deriv muR lam₀| > 0`, and from any initial `x₀` in
`Metric.closedBall lam₀ r` an alternating quasi-Newton sequence staying in
`Metric.closedBall lam₀ r` and converging quadratically to `lam₀`. -/
theorem exists_local_eigencurve_isQuasiNewtonAltSeq_quadratic
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂)
    {i : Fin (Fintype.card n)} {j : Fin (Fintype.card m)} {lam₀ mu₀ : ℝ}
    (hidx : HasTwoParamIndex A₁ B₁ C₁ A₂ B₂ C₂ i j lam₀ mu₀)
    {u₀ : n → ℝ} {v₀ : m → ℝ} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0)
    (hker₁ : (A₁ + lam₀ • B₁ + mu₀ • C₁) *ᵥ u₀ = 0)
    (hker₂ : (A₂ + lam₀ • B₂ + mu₀ • C₂) *ᵥ v₀ = 0)
    (hsimple₁ : LinearMap.ker (A₁ + lam₀ • B₁ + mu₀ • C₁).toLin' = Submodule.span ℝ {u₀})
    (hsimple₂ : LinearMap.ker (A₂ + lam₀ • B₂ + mu₀ • C₂).toLin' = Submodule.span ℝ {v₀}) :
    ∃ (r : ℝ) (muL muR : ℝ → ℝ) (uL : ℝ → n → ℝ) (vR : ℝ → m → ℝ) (C : ℝ),
      0 < r ∧ 0 ≤ C ∧
      muL lam₀ = mu₀ ∧ muR lam₀ = mu₀ ∧ uL lam₀ = u₀ ∧ vR lam₀ = v₀ ∧
      deriv muL lam₀ = -quadForm B₁ u₀ / quadForm C₁ u₀ ∧
      deriv muR lam₀ = -quadForm B₂ v₀ / quadForm C₂ v₀ ∧
      0 < |deriv muL lam₀ - deriv muR lam₀| ∧
      (∀ lam ∈ Metric.closedBall lam₀ r,
        (lam, muL lam) ∈ eigencurveLeft A₁ B₁ C₁ i ∧
        (lam, muR lam) ∈ eigencurveRight A₂ B₂ C₂ j) ∧
      (∀ x₀ ∈ Metric.closedBall lam₀ r, ∃ x : ℕ → ℝ, x 0 = x₀ ∧
        IsQuasiNewtonAltSeq muL muR x ∧
        (∀ k, x k ∈ Metric.closedBall lam₀ r) ∧ Tendsto x atTop (𝓝 lam₀) ∧
        (∀ k : ℕ, |x (k + 1) - lam₀| ≤ C * |x k - lam₀| ^ 2)) := by
  have hmem := (mem_eigencurveLeft_inter_eigencurveRight_iff_hasTwoParamIndex
    (p := (lam₀, mu₀))).mpr hidx
  obtain ⟨UL, muL, uL, hUL, hlam₀L, hmuL_cd, huL_cd, hmuL0, huL0, hsolL, hderivL⟩ :=
    exists_contDiffOn_eigencurveLeft_mem hRD.isHermitian_A₁ hRD.isHermitian_B₁ hRD.posDef_neg_C₁
      hmem.1 hu₀ hker₁ hsimple₁
  obtain ⟨UR, muR, vR, hUR, hlam₀R, hmuR_cd, hvR_cd, hmuR0, hvR0, hsolR, hderivR⟩ :=
    exists_contDiffOn_eigencurveRight_mem hRD.isHermitian_A₂ hRD.isHermitian_B₂ hRD.posDef_C₂
      hmem.2 hv₀ hker₂ hsimple₂
  let U := UL ∩ UR
  have hU : IsOpen U := hUL.inter hUR
  have hlam₀U : lam₀ ∈ U := ⟨hlam₀L, hlam₀R⟩
  have hmuL_U : ContDiffOn ℝ ∞ muL U := hmuL_cd.mono Set.inter_subset_left
  have hmuR_U : ContDiffOn ℝ ∞ muR U := hmuR_cd.mono Set.inter_subset_right
  have heqL : ∀ᶠ lam in 𝓝 lam₀, (A₁ + lam • B₁ + muL lam • C₁) *ᵥ uL lam = 0 :=
    Filter.Eventually.mono (hUL.mem_nhds hlam₀L) fun lam hl ↦ (hsolL lam hl).1
  have heqR : ∀ᶠ lam in 𝓝 lam₀, (A₂ + lam • B₂ + muR lam • C₂) *ᵥ vR lam = 0 :=
    Filter.Eventually.mono (hUR.mem_nhds hlam₀R) fun lam hl ↦ (hsolR lam hl).1
  have hmuL_diff : DifferentiableAt ℝ muL lam₀ :=
    (hmuL_cd.contDiffAt (hUL.mem_nhds hlam₀L)).differentiableAt (by simp)
  have huL_diff : DifferentiableAt ℝ uL lam₀ :=
    (huL_cd.contDiffAt (hUL.mem_nhds hlam₀L)).differentiableAt (by simp)
  have hmuR_diff : DifferentiableAt ℝ muR lam₀ :=
    (hmuR_cd.contDiffAt (hUR.mem_nhds hlam₀R)).differentiableAt (by simp)
  have hvR_diff : DifferentiableAt ℝ vR lam₀ :=
    (hvR_cd.contDiffAt (hUR.mem_nhds hlam₀R)).differentiableAt (by simp)
  have hsep := (hRD.abs_deriv_eigencurve_sub_eq heqL heqR hmuL_diff huL_diff hmuR_diff hvR_diff
    (huL0 ▸ hu₀) (hvR0 ▸ hv₀)).2
  obtain ⟨r₁, hr₁_pos, hr₁U, α, hα_nonneg, hlipL⟩ :=
    exists_lipschitz_deriv_on_closedBall hU hmuL_U hlam₀U
  obtain ⟨r₂, hr₂_pos, hr₂U, β, hβ_nonneg, hlipR⟩ :=
    exists_lipschitz_deriv_on_closedBall hU hmuR_U hlam₀U
  let γ : ℝ := |deriv muL lam₀ - deriv muR lam₀| / 2
  have hγ_pos : 0 < γ := half_pos hsep
  have hcont_gap : ContinuousAt (fun t ↦ |deriv muL t - deriv muR t|) lam₀ :=
    ((hmuL_U.continuousOn_deriv_of_isOpen hU (by simp)).continuousAt (hU.mem_nhds hlam₀U) |>.sub
      ((hmuR_U.continuousOn_deriv_of_isOpen hU (by simp)).continuousAt (hU.mem_nhds hlam₀U))).abs
  obtain ⟨r₃, hr₃_pos, hr₃_gap⟩ := Metric.continuousAt_iff.mp hcont_gap γ hγ_pos
  let r₀ : ℝ := min (min r₁ r₂) (r₃ / 2)
  have hr₀_pos : 0 < r₀ := lt_min (lt_min hr₁_pos hr₂_pos) (half_pos hr₃_pos)
  let r : ℝ := min r₀ (γ / (2 * (α + β) + 1))
  have hr_pos : 0 < r := lt_min hr₀_pos (div_pos hγ_pos (by linarith))
  have hr_le₁ : r ≤ r₁ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr_le₂ : r ≤ r₂ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr_lt₃ : r < r₃ := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt
    (half_lt_self hr₃_pos)
  have hcb_sub₁ : Metric.closedBall lam₀ r ⊆ Metric.closedBall lam₀ r₁ :=
    Metric.closedBall_subset_closedBall hr_le₁
  have hcb_sub₂ : Metric.closedBall lam₀ r ⊆ Metric.closedBall lam₀ r₂ :=
    Metric.closedBall_subset_closedBall hr_le₂
  have hcb_U : Metric.closedBall lam₀ r ⊆ U := hcb_sub₁.trans hr₁U
  have hdiffL : ∀ z ∈ Metric.closedBall lam₀ r, DifferentiableAt ℝ muL z := fun z hz ↦
    (hmuL_U.differentiableOn (by simp) z (hcb_U hz)).differentiableAt (hU.mem_nhds (hcb_U hz))
  have hdiffR : ∀ z ∈ Metric.closedBall lam₀ r, DifferentiableAt ℝ muR z := fun z hz ↦
    (hmuR_U.differentiableOn (by simp) z (hcb_U hz)).differentiableAt (hU.mem_nhds (hcb_U hz))
  have hgap_ball : ∀ z ∈ Metric.closedBall lam₀ r, γ ≤ |deriv muL z - deriv muR z| := by
    intro z hz
    have hzd : dist z lam₀ < r₃ := (Metric.mem_closedBall.mp hz).trans_lt hr_lt₃
    have hnear := hr₃_gap hzd
    rw [Real.dist_eq] at hnear
    have hγ_def : |deriv muL lam₀ - deriv muR lam₀| = 2 * γ := by dsimp only [γ]; ring
    linarith [abs_lt.mp hnear, hγ_def]
  have hcontract : 2 * (α + β) * r ≤ γ := by
    have hr_le : r ≤ γ / (2 * (α + β) + 1) := min_le_right _ _
    have hpos_den : (0 : ℝ) < 2 * (α + β) + 1 := by linarith
    have hmul : (2 * (α + β) + 1) * r ≤ γ := (le_div_iff₀' hpos_den).mp hr_le
    linarith
  refine ⟨r, muL, muR, uL, vR, max α β / γ, hr_pos, by positivity, hmuL0, hmuR0, huL0, hvR0,
    hderivL, hderivR, hsep,
    fun lam hlam ↦ ⟨(hsolL lam (hcb_U hlam).1).2.2, (hsolR lam (hcb_U hlam).2).2.2⟩,
    fun x₀ hx₀ ↦ ?_⟩
  exact exists_isQuasiNewtonAltSeq_quadratic hr_pos Set.Subset.rfl hdiffL hdiffR
    (fun a ha b hb ↦ hlipL a (hcb_sub₁ ha) b (hcb_sub₁ hb))
    (fun a ha b hb ↦ hlipR a (hcb_sub₂ ha) b (hcb_sub₂ hb))
    hγ_pos hgap_ball (hmuL0.trans hmuR0.symm) hcontract hx₀


end EigencurveLocalConvergence

/-! ### 4. Concrete Joint Non-Diagonal `Fin 2` Witness -/


private def symmFinTwo (a c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then a else d) else c

private lemma symmFinTwo_isHermitian (a c d : ℝ) : (symmFinTwo a c d).IsHermitian := by
  rw [isHermitian_iff_isSymm]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symmFinTwo]

private lemma symmFinTwo_posDef {a c d : ℝ} (ha : 0 < a) (hdet : c ^ 2 < a * d) :
    (symmFinTwo a c d).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (symmFinTwo_isHermitian a c d) fun x hx ↦ ?_
  rw [star_trivial]
  have hquad : x ⬝ᵥ symmFinTwo a c d *ᵥ x =
      a * x 0 ^ 2 + 2 * c * x 0 * x 1 + d * x 1 ^ 2 := by
    simp [symmFinTwo, dotProduct, mulVec, Fin.sum_univ_two]; ring
  rw [hquad]
  by_cases hx1 : x 1 = 0
  · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> assumption)
    rw [hx1]
    nlinarith [sq_pos_of_ne_zero hx0]
  · have hid : a * (a * x 0 ^ 2 + 2 * c * x 0 * x 1 + d * x 1 ^ 2) =
        (a * x 0 + c * x 1) ^ 2 + (a * d - c ^ 2) * x 1 ^ 2 := by ring
    have hpos : 0 < a * (a * x 0 ^ 2 + 2 * c * x 0 * x 1 + d * x 1 ^ 2) := by
      rw [hid]
      have h1 : 0 ≤ (a * x 0 + c * x 1) ^ 2 := sq_nonneg _
      have h2 : 0 < (a * d - c ^ 2) * x 1 ^ 2 :=
        mul_pos (sub_pos.mpr hdet) (sq_pos_of_ne_zero hx1)
      linarith
    exact pos_of_mul_pos_right hpos ha.le

private lemma symmFinTwo_const_eigenvaluesInc_zero {c : ℝ} (hc : 0 ≤ c) :
    (symmFinTwo_isHermitian c c c).eigenvaluesInc 0 = 0 := by
  let M := symmFinTwo c c c
  let hM := symmFinTwo_isHermitian c c c
  have hpsd : M.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg hM fun x ↦ ?_
    rw [star_trivial]
    have hquad : x ⬝ᵥ M *ᵥ x = c * (x 0 + x 1) ^ 2 := by
      simp [M, symmFinTwo, dotProduct, mulVec, Fin.sum_univ_two]; ring
    rw [hquad]
    exact mul_nonneg hc (sq_nonneg _)
  have hnull : M *ᵥ ![1, -1] = 0 := by
    ext i; fin_cases i <;> simp [M, symmFinTwo, mulVec, dotProduct]
  have hne : (![(1 : ℝ), -1]) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  have hdet : M.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨![1, -1], hne, hnull⟩
  rw [hM.det_eq_prod_eigenvalues, Finset.prod_eq_zero_iff] at hdet
  obtain ⟨r, -, hr⟩ := hdet
  have hcard : 0 < (Finset.univ.filter fun k : Fin (Fintype.card (Fin 2)) ↦
      hM.eigenvaluesInc k = 0).card := by
    rw [← hM.card_eigenvalues_eq_card_eigenvaluesInc (fun x ↦ x = 0)]
    exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
  obtain ⟨k, hk_mem⟩ := Finset.card_pos.mp hcard
  have hk : hM.eigenvaluesInc k = 0 := (Finset.mem_filter.mp hk_mem).2
  exact le_antisymm
    ((hM.eigenvaluesInc_mono (Fin.le_def.mpr (Nat.zero_le _))).trans hk.le)
    (hpsd.eigenvaluesInc_nonneg 0)

/-- **Joint non-diagonal `Fin 2` witness for local eigencurve convergence**:
on non-commuting non-diagonal symmetric `2 × 2` matrices satisfying `IsRightDefinite` with
unique index `(1, 0)` at `(1, 1)` and simple `0` eigenvalues (`u₀ = v₀ = ![1, -1]`):
1. Smooth `C^∞` local eigencurves `muL, muR` exist on a neighborhood of `lam₀ = 1` with exact
   slopes `deriv muL 1 = -5 / 2` and `deriv muR 1 = 3` and slope separation `11 / 2 > 0`;
2. The tangent line of the left pencil at `u_start = ![1, 0]` intersects `eigencurveRight` of index
   `0` at `(8 / 9, 2 / 3)`, matching the right-subproblem eigenpair `(8 / 9, ![1, -1])`;
3. `exists_local_eigencurve_isQuasiNewtonAltSeq_quadratic` applies to `(muL, muR)` near
   `lam₀ = 1` to produce a quadratically convergent alternating sequence. -/
theorem localConvergence_fin_two_witness :
    ∃ (A₁ B₁ C₁ A₂ B₂ C₂ : Matrix (Fin 2) (Fin 2) ℝ),
      A₁ 0 1 ≠ 0 ∧ B₁ 0 1 ≠ 0 ∧ C₁ 0 1 ≠ 0 ∧
      A₂ 0 1 ≠ 0 ∧ B₂ 0 1 ≠ 0 ∧ C₂ 0 1 ≠ 0 ∧
      B₁ * C₁ ≠ C₁ * B₁ ∧
      IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂ ∧
      HasTwoParamIndex A₁ B₁ C₁ A₂ B₂ C₂ 1 0 1 1 ∧
      LinearMap.ker (A₁ + (1 : ℝ) • B₁ + (1 : ℝ) • C₁).toLin' =
        Submodule.span ℝ {![(1 : ℝ), -1]} ∧
      LinearMap.ker (A₂ + (1 : ℝ) • B₂ + (1 : ℝ) • C₂).toLin' =
        Submodule.span ℝ {![(1 : ℝ), -1]} ∧
      ((8 / 9 : ℝ), (2 / 3 : ℝ)) ∈
        tangentLineLeft A₁ B₁ C₁ ![1, 0] ∩ eigencurveRight A₂ B₂ C₂ 0 ∧
      IsPencilEigenpair (subprobRightMat A₁ C₁ A₂ C₂ ![1, 0])
        (subprobRightMetric B₁ C₁ B₂ C₂ ![1, 0]) (8 / 9) ![1, -1] ∧
      (∃ (r : ℝ) (muL muR : ℝ → ℝ) (C : ℝ),
        0 < r ∧ 0 ≤ C ∧ muL 1 = 1 ∧ muR 1 = 1 ∧
        deriv muL 1 = -5 / 2 ∧ deriv muR 1 = 3 ∧
        |deriv muL 1 - deriv muR 1| = 11 / 2 ∧
        (∀ x₀ ∈ Metric.closedBall (1 : ℝ) r, ∃ x : ℕ → ℝ, x 0 = x₀ ∧
          IsQuasiNewtonAltSeq muL muR x ∧
          (∀ k, x k ∈ Metric.closedBall (1 : ℝ) r) ∧ Tendsto x atTop (𝓝 1) ∧
          (∀ k : ℕ, |x (k + 1) - 1| ≤ C * |x k - 1| ^ 2))) := by
  let A₁ := symmFinTwo 4 1 5
  let B₁ := symmFinTwo (-3) (-1) (-4)
  let C₁ := symmFinTwo (-2) (-1) (-2)
  let A₂ := symmFinTwo 3 1 3
  let B₂ := symmFinTwo (-4) (-1) (-4)
  let C₂ := symmFinTwo 2 1 2
  have hnegC₁_eq : -C₁ = symmFinTwo 2 1 2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C₁, symmFinTwo]
  have hnegB₁_eq : -B₁ = symmFinTwo 3 1 4 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B₁, symmFinTwo]
  have hnegB₂_eq : -B₂ = symmFinTwo 4 1 4 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B₂, symmFinTwo]
  have hC₁_pd : (-C₁).PosDef := hnegC₁_eq ▸ symmFinTwo_posDef (by norm_num) (by norm_num)
  have hC₂_pd : C₂.PosDef := symmFinTwo_posDef (by norm_num) (by norm_num)
  have hB₁_pd : (-B₁).PosDef := hnegB₁_eq ▸ symmFinTwo_posDef (by norm_num) (by norm_num)
  have hB₂_pd : (-B₂).PosDef := hnegB₂_eq ▸ symmFinTwo_posDef (by norm_num) (by norm_num)
  have hK_eq : C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂ = (-C₁) ⊗ₖ (-B₂) + (-B₁) ⊗ₖ C₂ := by
    refine Matrix.ext fun ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ ↦ ?_
    change C₁ i₁ j₁ * B₂ i₂ j₂ - B₁ i₁ j₁ * C₂ i₂ j₂ =
      (-C₁ i₁ j₁) * (-B₂ i₂ j₂) + (-B₁ i₁ j₁) * C₂ i₂ j₂
    ring
  have hK_pd : (C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂).PosDef :=
    hK_eq ▸ (hC₁_pd.kronecker hB₂_pd).add (hB₁_pd.kronecker hC₂_pd)
  have hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂ :=
    ⟨symmFinTwo_isHermitian 4 1 5, symmFinTwo_isHermitian (-3) (-1) (-4),
     symmFinTwo_isHermitian 3 1 3, symmFinTwo_isHermitian (-4) (-1) (-4),
     hC₁_pd, hC₂_pd, hK_pd⟩
  have h1_eq : A₁ + (1 : ℝ) • B₁ + (1 : ℝ) • C₁ = symmFinTwo (-1) (-1) (-1) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₁, B₁, C₁, symmFinTwo] <;> norm_num
  have h2_eq : A₂ + (1 : ℝ) • B₂ + (1 : ℝ) • C₂ = symmFinTwo 1 1 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₂, B₂, C₂, symmFinTwo] <;> norm_num
  have hu₀ : (![(1 : ℝ), -1]) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  have hker₁ : (A₁ + (1 : ℝ) • B₁ + (1 : ℝ) • C₁) *ᵥ ![1, -1] = 0 := by
    rw [h1_eq]; ext i; fin_cases i <;> simp [symmFinTwo, mulVec, dotProduct]
  have hker₂ : (A₂ + (1 : ℝ) • B₂ + (1 : ℝ) • C₂) *ᵥ ![1, -1] = 0 := by
    rw [h2_eq]; ext i; fin_cases i <;> simp [symmFinTwo, mulVec, dotProduct]
  have hsimple₁ : LinearMap.ker (A₁ + (1 : ℝ) • B₁ + (1 : ℝ) • C₁).toLin' =
      Submodule.span ℝ {![(1 : ℝ), -1]} := by
    ext w
    rw [LinearMap.mem_ker, toLin'_apply', mulVecLin_apply, h1_eq, Submodule.mem_span_singleton]
    constructor
    · intro hw
      have h0 : -w 1 + -w 0 = 0 := by simpa [symmFinTwo, mulVec, dotProduct] using congrFun hw 0
      refine ⟨w 0, ?_⟩
      ext i; fin_cases i <;> simp
      linarith
    · rintro ⟨t, rfl⟩
      ext i; fin_cases i <;> simp [symmFinTwo, mulVec, dotProduct]
  have hsimple₂ : LinearMap.ker (A₂ + (1 : ℝ) • B₂ + (1 : ℝ) • C₂).toLin' =
      Submodule.span ℝ {![(1 : ℝ), -1]} := by
    ext w
    rw [LinearMap.mem_ker, toLin'_apply', mulVecLin_apply, h2_eq, Submodule.mem_span_singleton]
    constructor
    · intro hw
      have h0 : w 0 + w 1 = 0 := by simpa [symmFinTwo, mulVec, dotProduct] using congrFun hw 0
      refine ⟨w 0, ?_⟩
      ext i; fin_cases i <;> simp
      linarith
    · rintro ⟨t, rfl⟩
      ext i; fin_cases i <;> simp [symmFinTwo, mulVec, dotProduct]
  have h1_idx : (hRD.isHermitian_add_smul_left 1 1).eigenvaluesInc 1 = 0 := by
    have heig := symmFinTwo_const_eigenvaluesInc_zero (zero_le_one' ℝ)
    have hneg_eq : -(symmFinTwo (1 : ℝ) 1 1) = A₁ + (1 : ℝ) • B₁ + (1 : ℝ) • C₁ := by
      rw [h1_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [symmFinTwo]
    have hneg := (symmFinTwo_isHermitian (1 : ℝ) 1 1).eigenvaluesInc_neg 1
    rw [IsHermitian.eigenvaluesInc_congr hneg_eq (symmFinTwo_isHermitian 1 1 1).neg
      (hRD.isHermitian_add_smul_left 1 1)] at hneg
    have hrev : (1 : Fin (Fintype.card (Fin 2))).rev = 0 := by decide
    rw [hrev, heig, neg_zero] at hneg
    exact hneg
  have h2_idx : (hRD.isHermitian_add_smul_right 1 1).eigenvaluesInc 0 = 0 := by
    rw [IsHermitian.eigenvaluesInc_congr h2_eq _ (symmFinTwo_isHermitian 1 1 1)]
    exact symmFinTwo_const_eigenvaluesInc_zero zero_le_one
  have hIdx : HasTwoParamIndex A₁ B₁ C₁ A₂ B₂ C₂ 1 0 1 1 :=
    (hRD.hasTwoParamIndex_iff).mpr ⟨h1_idx, h2_idx⟩
  have hnoncomm : B₁ * C₁ ≠ C₁ * B₁ := fun h ↦ by
    have he := congr_fun₂ h 0 1
    simp [B₁, C₁, symmFinTwo, Matrix.mul_apply, Fin.sum_univ_two] at he
    norm_num at he
  have hstep_mem : ((8 / 9 : ℝ), (2 / 3 : ℝ)) ∈
      tangentLineLeft A₁ B₁ C₁ ![1, 0] ∩ eigencurveRight A₂ B₂ C₂ 0 := by
    refine ⟨?_, ?_⟩
    · rw [mem_tangentLineLeft_iff]
      simp only [quadForm_apply, A₁, B₁, C₁, symmFinTwo, mulVec, dotProduct]
      norm_num
    · have hH : (A₂ + (8 / 9 : ℝ) • B₂ + (2 / 3 : ℝ) • C₂).IsHermitian :=
        hRD.isHermitian_add_smul_right (8 / 9) (2 / 3)
      have heqM : A₂ + (8 / 9 : ℝ) • B₂ + (2 / 3 : ℝ) • C₂ =
          symmFinTwo (7 / 9) (7 / 9) (7 / 9) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A₂, B₂, C₂, symmFinTwo] <;> norm_num
      rw [mem_eigencurveRight_iff_of_isHermitian hH,
        IsHermitian.eigenvaluesInc_congr heqM _ (symmFinTwo_isHermitian (7 / 9) (7 / 9) (7 / 9))]
      exact symmFinTwo_const_eigenvaluesInc_zero (by norm_num)
  have hstep_pe : IsPencilEigenpair (subprobRightMat A₁ C₁ A₂ C₂ ![1, 0])
      (subprobRightMetric B₁ C₁ B₂ C₂ ![1, 0]) (8 / 9) ![1, -1] := by
    have hu_start : (![(1 : ℝ), 0]) ≠ 0 := fun h ↦ by simpa using congrFun h 0
    refine ((mem_tangentLineLeft_and_right_kernel_iff_isPencilEigenpair hC₁_pd hu_start (8 / 9)
      (2 / 3) ![1, -1]).mp ⟨hstep_mem.1, hu₀, ?_⟩).2
    ext i; fin_cases i <;> simp [A₂, B₂, C₂, symmFinTwo, mulVec, dotProduct] <;> norm_num
  obtain ⟨r, muL, muR, uL, vR, C, hr_pos, hC_nonneg, hmuL1, hmuR1, _, _, hderivL, hderivR, _, _,
      hconv⟩ :=
    exists_local_eigencurve_isQuasiNewtonAltSeq_quadratic hRD hIdx hu₀ hu₀ hker₁ hker₂ hsimple₁
      hsimple₂
  have hdL : deriv muL 1 = -5 / 2 := by
    rw [hderivL]
    simp only [quadForm_apply, B₁, C₁, symmFinTwo, mulVec, dotProduct]
    norm_num
  have hdR : deriv muR 1 = 3 := by
    rw [hderivR]
    simp only [quadForm_apply, B₂, C₂, symmFinTwo, mulVec, dotProduct]
    norm_num
  have hsep_val : |deriv muL 1 - deriv muR 1| = 11 / 2 := by
    rw [hdL, hdR]
    norm_num
  refine ⟨A₁, B₁, C₁, A₂, B₂, C₂, ?_, ?_, ?_, ?_, ?_, ?_, hnoncomm, hRD, hIdx, hsimple₁, hsimple₂,
    hstep_mem, hstep_pe, r, muL, muR, C, hr_pos, hC_nonneg, hmuL1, hmuR1, hdL, hdR, hsep_val, hconv⟩
  · simp [A₁, symmFinTwo]
  · simp [B₁, symmFinTwo]
  · simp [C₁, symmFinTwo]
  · simp [A₂, symmFinTwo]
  · simp [B₂, symmFinTwo]
  · simp [C₂, symmFinTwo]

end Papers.arxiv_2008_03385
