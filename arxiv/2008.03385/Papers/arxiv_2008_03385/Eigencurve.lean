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
public import Papers.arxiv_2008_03385.InertiaAndIndex

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Eigencurves, Implicit Smooth Parametrization, and Tangent-Line Geometry

Formalization of the eigencurve structure, implicit differentiation (Eq. (9)), smooth local
eigencurve parametrization under standard Lean axioms, geometric equivalence with Algorithm 1
subproblems, and strict slope separation under right-definiteness (Assumption A.2) from
Section 2.3 (`main.tex:443-474, 513`) of *Solving two-parameter eigenvalue problems using an
alternating method* (`arXiv:2008.03385v2`).

## Main declarations

* `eigencurveLeft`, `eigencurveRight`,
  `mem_eigencurveLeft_iff_eigenvalues₀`, `mem_eigencurveRight_iff_eigenvalues₀`,
  `mem_eigencurveLeft_inter_eigencurveRight_iff_hasTwoParamIndex`: eigencurve sets matching
  `HasTwoParamIndex`, with descending `eigenvalues₀` bridges via `Fin.rev`.
* `eigencurve_left_deriv_mulVec`, `eigencurve_left_quadForm_eq_zero`,
  `eigencurve_left_hasDerivAt_eq`, `eigencurve_left_hasDerivAt`,
  `eigencurve_left_deriv`, `eigencurve_right_deriv_mulVec`,
  `eigencurve_right_quadForm_eq_zero`, `eigencurve_right_hasDerivAt_eq`,
  `eigencurve_right_hasDerivAt`, `eigencurve_right_deriv`: implicit differentiation
  along eigencurves (Eq. (9)).
* `exists_contDiffOn_local_eigencurveLeft`,
  `exists_contDiffOn_local_eigencurveRight`,
  `exists_contDiffOn_eigencurveLeft_mem`,
  `exists_contDiffOn_eigencurveRight_mem`: `C^∞` local eigencurve existence and
  index preservation near a simple `0` eigenvalue via the Banach implicit function theorem and Weyl
  perturbation bounds.
* `tangentLineLeft`, `tangentLineRight`, `self_mem_tangentLineLeft`,
  `self_mem_tangentLineRight`, `mem_tangentLineLeft_iff_eq_add_mul`,
  `mem_tangentLineRight_iff_eq_add_mul`,
  `mem_tangentLineLeft_and_right_kernel_iff_isPencilEigenpair`,
  `mem_tangentLineRight_and_left_kernel_iff_isPencilEigenpair`,
  `mem_tangentLineLeft_inter_eigencurveRight_iff_eigenvaluesInc`,
  `mem_tangentLineRight_inter_eigencurveLeft_iff_eigenvaluesInc`: tangent lines and their
  exact equivalence with the Algorithm 1 generalized-eigenvalue subproblems.
* `IsRightDefinite.quadForm_div_sub_pos`,
  `IsRightDefinite.abs_quadForm_div_sub_pos`,
  `IsRightDefinite.abs_hasDerivAt_eigencurve_sub_eq`,
  `IsRightDefinite.abs_deriv_eigencurve_sub_eq`: strict eigencurve slope separation under
  `IsRightDefinite`.

## Source correspondence

Corresponds to `arXiv:2008.03385v2` (`main.tex`) Section 2.3:
* Eigencurve sets and derivatives (`main.tex:443-460`, Eq. (9)):
  `eigencurveLeft`, `eigencurveRight`, `eigencurve_left_deriv`,
  `eigencurve_right_deriv`, `exists_contDiffOn_local_eigencurveLeft`,
  `exists_contDiffOn_local_eigencurveRight`, `exists_contDiffOn_eigencurveLeft_mem`,
  `exists_contDiffOn_eigencurveRight_mem`.
* Tangent lines and Algorithm 1 equivalence (`main.tex:461-474`):
  `tangentLineLeft`, `tangentLineRight`,
  `mem_tangentLineLeft_and_right_kernel_iff_isPencilEigenpair`,
  `mem_tangentLineRight_and_left_kernel_iff_isPencilEigenpair`,
  `mem_tangentLineLeft_inter_eigencurveRight_iff_eigenvaluesInc`,
  `mem_tangentLineRight_inter_eigencurveLeft_iff_eigenvaluesInc`.
* Slope separation (`main.tex:513`): `IsRightDefinite.quadForm_div_sub_pos`,
  `IsRightDefinite.abs_quadForm_div_sub_pos`,
  `IsRightDefinite.abs_hasDerivAt_eigencurve_sub_eq`,
  `IsRightDefinite.abs_deriv_eigencurve_sub_eq`.

## Formalization notes

In `main.tex:445-446`, the prose writes "$i$-th largest" vs Definition 5's "$i$-th smallest";
`eigencurveLeft` and `eigencurveRight` follow `HasTwoParamIndex` and bridge to descending
`eigenvalues₀` via `Fin.rev`.
-/

@[expose] public section

open Filter InnerProductSpace
open scoped ContDiff Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2008_03385

open Matrix

/-! ### 1. Eigencurve Sets, Descending Bridges, and Eigencurve Derivatives -/

section EigencurveSets

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- The left eigencurve of index `i`, consisting of all `(lam, mu) : ℝ × ℝ` for which
`A₁ + lam • B₁ + mu • C₁` is symmetric and has `0` as its `i`-th smallest eigenvalue. -/
def eigencurveLeft (A₁ B₁ C₁ : Matrix n n ℝ) (i : Fin (Fintype.card n)) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∃ h : (A₁ + p.1 • B₁ + p.2 • C₁).IsHermitian, h.eigenvaluesInc i = 0}

/-- Definitional expansion of `eigencurveLeft`. -/
theorem eigencurveLeft_def (A₁ B₁ C₁ : Matrix n n ℝ) (i : Fin (Fintype.card n)) :
    eigencurveLeft A₁ B₁ C₁ i =
      {p : ℝ × ℝ | ∃ h : (A₁ + p.1 • B₁ + p.2 • C₁).IsHermitian, h.eigenvaluesInc i = 0} := rfl

/-- Membership characterization for `eigencurveLeft`. -/
@[simp, grind =]
theorem mem_eigencurveLeft_iff {A₁ B₁ C₁ : Matrix n n ℝ} {i : Fin (Fintype.card n)}
    {p : ℝ × ℝ} :
    p ∈ eigencurveLeft A₁ B₁ C₁ i ↔
      ∃ h : (A₁ + p.1 • B₁ + p.2 • C₁).IsHermitian, h.eigenvaluesInc i = 0 := Iff.rfl

/-- Membership characterization for `eigencurveLeft` given a symmetry witness. -/
theorem mem_eigencurveLeft_iff_of_isHermitian {A₁ B₁ C₁ : Matrix n n ℝ} {i : Fin (Fintype.card n)}
    {p : ℝ × ℝ} (h : (A₁ + p.1 • B₁ + p.2 • C₁).IsHermitian) :
    p ∈ eigencurveLeft A₁ B₁ C₁ i ↔ h.eigenvaluesInc i = 0 :=
  ⟨fun ⟨_, h0⟩ ↦ h0, fun h0 ↦ ⟨h, h0⟩⟩

/-- Descending `eigenvalues₀` bridge for `eigencurveLeft` via `Fin.rev`. -/
theorem mem_eigencurveLeft_iff_eigenvalues₀ {A₁ B₁ C₁ : Matrix n n ℝ} {i : Fin (Fintype.card n)}
    {p : ℝ × ℝ} :
    p ∈ eigencurveLeft A₁ B₁ C₁ i ↔
      ∃ h : (A₁ + p.1 • B₁ + p.2 • C₁).IsHermitian, h.eigenvalues₀ i.rev = 0 := by
  simp only [mem_eigencurveLeft_iff, IsHermitian.eigenvaluesInc_def]

/-- The right eigencurve of index `j`, consisting of all `(lam, mu) : ℝ × ℝ` for which
`A₂ + lam • B₂ + mu • C₂` is symmetric and has `0` as its `j`-th smallest eigenvalue. -/
def eigencurveRight (A₂ B₂ C₂ : Matrix m m ℝ) (j : Fin (Fintype.card m)) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∃ h : (A₂ + p.1 • B₂ + p.2 • C₂).IsHermitian, h.eigenvaluesInc j = 0}

/-- Definitional expansion of `eigencurveRight`. -/
theorem eigencurveRight_def (A₂ B₂ C₂ : Matrix m m ℝ) (j : Fin (Fintype.card m)) :
    eigencurveRight A₂ B₂ C₂ j =
      {p : ℝ × ℝ | ∃ h : (A₂ + p.1 • B₂ + p.2 • C₂).IsHermitian, h.eigenvaluesInc j = 0} := rfl

/-- Membership characterization for `eigencurveRight`. -/
@[simp, grind =]
theorem mem_eigencurveRight_iff {A₂ B₂ C₂ : Matrix m m ℝ} {j : Fin (Fintype.card m)}
    {p : ℝ × ℝ} :
    p ∈ eigencurveRight A₂ B₂ C₂ j ↔
      ∃ h : (A₂ + p.1 • B₂ + p.2 • C₂).IsHermitian, h.eigenvaluesInc j = 0 := Iff.rfl

/-- Membership characterization for `eigencurveRight` given a symmetry witness. -/
theorem mem_eigencurveRight_iff_of_isHermitian {A₂ B₂ C₂ : Matrix m m ℝ} {j : Fin (Fintype.card m)}
    {p : ℝ × ℝ} (h : (A₂ + p.1 • B₂ + p.2 • C₂).IsHermitian) :
    p ∈ eigencurveRight A₂ B₂ C₂ j ↔ h.eigenvaluesInc j = 0 :=
  ⟨fun ⟨_, h0⟩ ↦ h0, fun h0 ↦ ⟨h, h0⟩⟩

/-- Descending `eigenvalues₀` bridge for `eigencurveRight` via `Fin.rev`. -/
theorem mem_eigencurveRight_iff_eigenvalues₀ {A₂ B₂ C₂ : Matrix m m ℝ} {j : Fin (Fintype.card m)}
    {p : ℝ × ℝ} :
    p ∈ eigencurveRight A₂ B₂ C₂ j ↔
      ∃ h : (A₂ + p.1 • B₂ + p.2 • C₂).IsHermitian, h.eigenvalues₀ j.rev = 0 := by
  simp only [mem_eigencurveRight_iff, IsHermitian.eigenvaluesInc_def]

/-- Intersection of `eigencurveLeft` and `eigencurveRight` coincides with
`HasTwoParamIndex`. -/
theorem mem_eigencurveLeft_inter_eigencurveRight_iff_hasTwoParamIndex
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    {i : Fin (Fintype.card n)} {j : Fin (Fintype.card m)} {p : ℝ × ℝ} :
    p ∈ eigencurveLeft A₁ B₁ C₁ i ∩ eigencurveRight A₂ B₂ C₂ j ↔
      HasTwoParamIndex A₁ B₁ C₁ A₂ B₂ C₂ i j p.1 p.2 := by
  rw [Set.mem_inter_iff, mem_eigencurveLeft_iff, mem_eigencurveRight_iff, hasTwoParamIndex_iff]
  constructor
  · rintro ⟨⟨h₁, h1⟩, ⟨h₂, h2⟩⟩; exact ⟨h₁, h₂, h1, h2⟩
  · rintro ⟨h₁, h₂, h1, h2⟩; exact ⟨⟨h₁, h1⟩, ⟨h₂, h2⟩⟩

private lemma exists_eigenvector_of_eigenvaluesInc_eq_zero {p : Type*} [Fintype p] [DecidableEq p]
    {M : Matrix p p ℝ} (hM : M.IsHermitian) {k : Fin (Fintype.card p)}
    (hk : hM.eigenvaluesInc k = 0) :
    ∃ x : p → ℝ, x ≠ 0 ∧ M *ᵥ x = 0 := by
  let idx := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card p)) k.rev
  let x : p → ℝ := ⇑(hM.eigenvectorBasis idx)
  have hx0 : x ≠ 0 := fun h0 ↦
    hM.eigenvectorBasis.orthonormal.ne_zero idx (WithLp.ofLp_injective 2 (by simpa [x] using h0))
  have hMx : M *ᵥ x = 0 := by
    have heig : hM.eigenvalues idx = 0 := by
      rw [hM.eigenvalues_apply_equivOfCardEq]
      simpa only [← IsHermitian.eigenvaluesInc_def] using hk
    simpa [x, heig] using hM.mulVec_eigenvectorBasis idx
  exact ⟨x, hx0, hMx⟩

/-- Any point on `eigencurveLeft A₁ B₁ C₁ i` admits a nonzero null vector of
`A₁ + p.1 • B₁ + p.2 • C₁`. -/
theorem mem_eigencurveLeft_exists_eigenvector {A₁ B₁ C₁ : Matrix n n ℝ}
    {i : Fin (Fintype.card n)} {p : ℝ × ℝ} (hp : p ∈ eigencurveLeft A₁ B₁ C₁ i) :
    ∃ u : n → ℝ, u ≠ 0 ∧ (A₁ + p.1 • B₁ + p.2 • C₁) *ᵥ u = 0 := by
  obtain ⟨h, h0⟩ := hp
  exact exists_eigenvector_of_eigenvaluesInc_eq_zero h h0

/-- Any point on `eigencurveRight A₂ B₂ C₂ j` admits a nonzero null vector of
`A₂ + p.1 • B₂ + p.2 • C₂`. -/
theorem mem_eigencurveRight_exists_eigenvector {A₂ B₂ C₂ : Matrix m m ℝ}
    {j : Fin (Fintype.card m)} {p : ℝ × ℝ} (hp : p ∈ eigencurveRight A₂ B₂ C₂ j) :
    ∃ v : m → ℝ, v ≠ 0 ∧ (A₂ + p.1 • B₂ + p.2 • C₂) *ᵥ v = 0 := by
  obtain ⟨h, h0⟩ := hp
  exact exists_eigenvector_of_eigenvaluesInc_eq_zero h h0

end EigencurveSets

section EigencurveDerivatives

private lemma hasDerivAt_mulVec_const {p : Type*} [Fintype p] (M : Matrix p p ℝ)
    {u : ℝ → p → ℝ} {u' : p → ℝ} {t : ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ M *ᵥ u s) (M *ᵥ u') t := by
  have hL : HasFDerivAt (M.mulVecLin.toContinuousLinearMap) (M.mulVecLin.toContinuousLinearMap)
      (u t) := ContinuousLinearMap.hasFDerivAt _
  exact hL.comp_hasDerivAt t hu

private lemma hasDerivAt_pencil_mulVec {p : Type*} [Fintype p] (A B C : Matrix p p ℝ)
    {mu : ℝ → ℝ} {mu' lam₀ : ℝ} {u : ℝ → p → ℝ} {u' : p → ℝ}
    (hmu : HasDerivAt mu mu' lam₀) (hu : HasDerivAt u u' lam₀) :
    HasDerivAt (fun lam ↦ (A + lam • B + mu lam • C) *ᵥ u lam)
      ((A + lam₀ • B + mu lam₀ • C) *ᵥ u' + (B + mu' • C) *ᵥ u lam₀) lam₀ := by
  have h1 := hasDerivAt_mulVec_const A hu
  have h2 := (hasDerivAt_id lam₀).smul (hasDerivAt_mulVec_const B hu)
  have h3 := hmu.smul (hasDerivAt_mulVec_const C hu)
  have hsum := (h1.add h2).add h3
  convert hsum using 1
  · ext lam k
    simp only [Pi.add_apply, Pi.smul_apply', add_mulVec, smul_mulVec, id_eq]
  · simp only [id_eq, one_smul, add_mulVec, smul_mulVec]
    abel

private lemma pencil_deriv_mulVec_eq {p : Type*} [Fintype p] (A B C : Matrix p p ℝ)
    {mu : ℝ → ℝ} {mu' lam₀ : ℝ} {u : ℝ → p → ℝ} {u' : p → ℝ}
    (heq : ∀ᶠ lam in 𝓝 lam₀, (A + lam • B + mu lam • C) *ᵥ u lam = 0)
    (hmu : HasDerivAt mu mu' lam₀) (hu : HasDerivAt u u' lam₀) :
    (A + lam₀ • B + mu lam₀ • C) *ᵥ u' = -((B + mu' • C) *ᵥ u lam₀) := by
  have hd : HasDerivAt (fun lam ↦ (A + lam • B + mu lam • C) *ᵥ u lam) 0 lam₀ :=
    (hasDerivAt_const lam₀ 0).congr_of_eventuallyEq heq
  have huniq := (hasDerivAt_pencil_mulVec A B C hmu hu).unique hd
  exact eq_neg_of_add_eq_zero_left huniq

private lemma pencil_quadForm_eq_zero {p : Type*} [Fintype p] (A B C : Matrix p p ℝ)
    {lam₀ mu₀ : ℝ} {u₀ : p → ℝ} (hker : (A + lam₀ • B + mu₀ • C) *ᵥ u₀ = 0) :
    quadForm A u₀ + lam₀ * quadForm B u₀ + mu₀ * quadForm C u₀ = 0 := by
  have hd := congrArg (fun w ↦ u₀ ⬝ᵥ w) hker
  simpa only [quadForm_apply, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, dotProduct_zero] using hd

private lemma pencil_hasDerivAt_quadForm_eq_zero {p : Type*} [Fintype p]
    {A B C : Matrix p p ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian)
    {mu : ℝ → ℝ} {mu' lam₀ : ℝ} {u : ℝ → p → ℝ} {u' : p → ℝ}
    (heq : ∀ᶠ lam in 𝓝 lam₀, (A + lam • B + mu lam • C) *ᵥ u lam = 0)
    (hmu : HasDerivAt mu mu' lam₀) (hu : HasDerivAt u u' lam₀) :
    quadForm B (u lam₀) + mu' * quadForm C (u lam₀) = 0 := by
  have hker₀ : (A + lam₀ • B + mu lam₀ • C) *ᵥ u lam₀ = 0 := heq.self_of_nhds
  have hH : (A + lam₀ • B + mu lam₀ • C).IsHermitian :=
    (hA.add (hB.smul (IsSelfAdjoint.all lam₀))).add (hC.smul (IsSelfAdjoint.all (mu lam₀)))
  have hH_tr : (A + lam₀ • B + mu lam₀ • C)ᵀ = A + lam₀ • B + mu lam₀ • C := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hH.eq
  have hdiff := congrArg (fun w ↦ u lam₀ ⬝ᵥ w) (pencil_deriv_mulVec_eq A B C heq hmu hu)
  have hleft : u lam₀ ⬝ᵥ (A + lam₀ • B + mu lam₀ • C) *ᵥ u' = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hH_tr, hker₀, zero_dotProduct]
  rw [hleft, dotProduct_neg, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul] at hdiff
  simpa only [quadForm_apply] using neg_eq_zero.mp hdiff.symm

private lemma pencil_hasDerivAt_eq_neg_div {p : Type*} [Fintype p]
    {A B C : Matrix p p ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian)
    {mu : ℝ → ℝ} {mu' lam₀ : ℝ} {u : ℝ → p → ℝ} {u' : p → ℝ}
    (heq : ∀ᶠ lam in 𝓝 lam₀, (A + lam • B + mu lam • C) *ᵥ u lam = 0)
    (hmu : HasDerivAt mu mu' lam₀) (hu : HasDerivAt u u' lam₀)
    (hCu : quadForm C (u lam₀) ≠ 0) :
    mu' = -quadForm B (u lam₀) / quadForm C (u lam₀) := by
  have h0 := pencil_hasDerivAt_quadForm_eq_zero hA hB hC heq hmu hu
  field_simp [hCu]
  linarith

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Differentiating `(A₁ + lam • B₁ + mu lam • C₁) *ᵥ u lam = 0` at `lam₀` yields
`(A₁ + lam₀ • B₁ + mu lam₀ • C₁) *ᵥ u' = -((B₁ + mu' • C₁) *ᵥ u lam₀)`. -/
theorem eigencurve_left_deriv_mulVec (A₁ B₁ C₁ : Matrix n n ℝ)
    {mu : ℝ → ℝ} {mu' lam₀ : ℝ} {u : ℝ → n → ℝ} {u' : n → ℝ}
    (heq : ∀ᶠ lam in 𝓝 lam₀, (A₁ + lam • B₁ + mu lam • C₁) *ᵥ u lam = 0)
    (hmu : HasDerivAt mu mu' lam₀) (hu : HasDerivAt u u' lam₀) :
    (A₁ + lam₀ • B₁ + mu lam₀ • C₁) *ᵥ u' = -((B₁ + mu' • C₁) *ᵥ u lam₀) :=
  pencil_deriv_mulVec_eq A₁ B₁ C₁ heq hmu hu

/-- Contracting `(A₁ + lam₀ • B₁ + mu₀ • C₁) *ᵥ u₀ = 0` with `u₀` yields the quadratic identity
`quadForm A₁ u₀ + lam₀ * quadForm B₁ u₀ + mu₀ * quadForm C₁ u₀ = 0`. -/
theorem eigencurve_left_quadForm_eq_zero (A₁ B₁ C₁ : Matrix n n ℝ)
    {lam₀ mu₀ : ℝ} {u₀ : n → ℝ} (hker : (A₁ + lam₀ • B₁ + mu₀ • C₁) *ᵥ u₀ = 0) :
    quadForm A₁ u₀ + lam₀ * quadForm B₁ u₀ + mu₀ * quadForm C₁ u₀ = 0 :=
  pencil_quadForm_eq_zero A₁ B₁ C₁ hker

/-- Along a differentiable left eigencurve branch for symmetric `A₁, B₁, C₁`,
`quadForm B₁ (u lam₀) + mu' * quadForm C₁ (u lam₀) = 0`. -/
theorem eigencurve_left_hasDerivAt_eq {A₁ B₁ C₁ : Matrix n n ℝ}
    (hA₁ : A₁.IsHermitian) (hB₁ : B₁.IsHermitian) (hC₁ : C₁.IsHermitian)
    {mu : ℝ → ℝ} {mu' lam₀ : ℝ} {u : ℝ → n → ℝ} {u' : n → ℝ}
    (heq : ∀ᶠ lam in 𝓝 lam₀, (A₁ + lam • B₁ + mu lam • C₁) *ᵥ u lam = 0)
    (hmu : HasDerivAt mu mu' lam₀) (hu : HasDerivAt u u' lam₀) :
    quadForm B₁ (u lam₀) + mu' * quadForm C₁ (u lam₀) = 0 :=
  pencil_hasDerivAt_quadForm_eq_zero hA₁ hB₁ hC₁ heq hmu hu

/-- Slope formula along a left eigencurve under `(-C₁).PosDef` (`HasDerivAt` version):
`mu' = -quadForm B₁ (u lam₀) / quadForm C₁ (u lam₀)`. -/
theorem eigencurve_left_hasDerivAt {A₁ B₁ C₁ : Matrix n n ℝ}
    (hA₁ : A₁.IsHermitian) (hB₁ : B₁.IsHermitian) (hC₁ : (-C₁).PosDef)
    {mu : ℝ → ℝ} {mu' lam₀ : ℝ} {u : ℝ → n → ℝ} {u' : n → ℝ}
    (heq : ∀ᶠ lam in 𝓝 lam₀, (A₁ + lam • B₁ + mu lam • C₁) *ᵥ u lam = 0)
    (hmu : HasDerivAt mu mu' lam₀) (hu : HasDerivAt u u' lam₀) (hu0 : u lam₀ ≠ 0) :
    mu' = -quadForm B₁ (u lam₀) / quadForm C₁ (u lam₀) := by
  have hC₁_symm : C₁.IsHermitian := by simpa using hC₁.isHermitian.neg
  have hCu : quadForm C₁ (u lam₀) ≠ 0 := by
    have hpos : 0 < u lam₀ ⬝ᵥ (-C₁) *ᵥ u lam₀ := by
      simpa only [star_trivial] using hC₁.dotProduct_mulVec_pos hu0
    rw [neg_mulVec, dotProduct_neg, ← quadForm_apply] at hpos
    linarith
  exact pencil_hasDerivAt_eq_neg_div hA₁ hB₁ hC₁_symm heq hmu hu hCu

/-- Slope formula along a left eigencurve under `(-C₁).PosDef` (`deriv` version). -/
theorem eigencurve_left_deriv {A₁ B₁ C₁ : Matrix n n ℝ}
    (hA₁ : A₁.IsHermitian) (hB₁ : B₁.IsHermitian) (hC₁ : (-C₁).PosDef)
    {mu : ℝ → ℝ} {lam₀ : ℝ} {u : ℝ → n → ℝ}
    (heq : ∀ᶠ lam in 𝓝 lam₀, (A₁ + lam • B₁ + mu lam • C₁) *ᵥ u lam = 0)
    (hmu : DifferentiableAt ℝ mu lam₀) (hu : DifferentiableAt ℝ u lam₀) (hu0 : u lam₀ ≠ 0) :
    deriv mu lam₀ = -quadForm B₁ (u lam₀) / quadForm C₁ (u lam₀) :=
  eigencurve_left_hasDerivAt hA₁ hB₁ hC₁ heq hmu.hasDerivAt hu.hasDerivAt hu0

/-- Differentiating `(A₂ + lam • B₂ + mu lam • C₂) *ᵥ v lam = 0` at `lam₀` yields
`(A₂ + lam₀ • B₂ + mu lam₀ • C₂) *ᵥ v' = -((B₂ + mu' • C₂) *ᵥ v lam₀)`. -/
theorem eigencurve_right_deriv_mulVec (A₂ B₂ C₂ : Matrix m m ℝ)
    {mu : ℝ → ℝ} {mu' lam₀ : ℝ} {v : ℝ → m → ℝ} {v' : m → ℝ}
    (heq : ∀ᶠ lam in 𝓝 lam₀, (A₂ + lam • B₂ + mu lam • C₂) *ᵥ v lam = 0)
    (hmu : HasDerivAt mu mu' lam₀) (hv : HasDerivAt v v' lam₀) :
    (A₂ + lam₀ • B₂ + mu lam₀ • C₂) *ᵥ v' = -((B₂ + mu' • C₂) *ᵥ v lam₀) :=
  pencil_deriv_mulVec_eq A₂ B₂ C₂ heq hmu hv

/-- Contracting `(A₂ + lam₀ • B₂ + mu₀ • C₂) *ᵥ v₀ = 0` with `v₀` yields the quadratic identity
`quadForm A₂ v₀ + lam₀ * quadForm B₂ v₀ + mu₀ * quadForm C₂ v₀ = 0`. -/
theorem eigencurve_right_quadForm_eq_zero (A₂ B₂ C₂ : Matrix m m ℝ)
    {lam₀ mu₀ : ℝ} {v₀ : m → ℝ} (hker : (A₂ + lam₀ • B₂ + mu₀ • C₂) *ᵥ v₀ = 0) :
    quadForm A₂ v₀ + lam₀ * quadForm B₂ v₀ + mu₀ * quadForm C₂ v₀ = 0 :=
  pencil_quadForm_eq_zero A₂ B₂ C₂ hker

/-- Along a differentiable right eigencurve branch for symmetric `A₂, B₂, C₂`,
`quadForm B₂ (v lam₀) + mu' * quadForm C₂ (v lam₀) = 0`. -/
theorem eigencurve_right_hasDerivAt_eq {A₂ B₂ C₂ : Matrix m m ℝ}
    (hA₂ : A₂.IsHermitian) (hB₂ : B₂.IsHermitian) (hC₂ : C₂.IsHermitian)
    {mu : ℝ → ℝ} {mu' lam₀ : ℝ} {v : ℝ → m → ℝ} {v' : m → ℝ}
    (heq : ∀ᶠ lam in 𝓝 lam₀, (A₂ + lam • B₂ + mu lam • C₂) *ᵥ v lam = 0)
    (hmu : HasDerivAt mu mu' lam₀) (hv : HasDerivAt v v' lam₀) :
    quadForm B₂ (v lam₀) + mu' * quadForm C₂ (v lam₀) = 0 :=
  pencil_hasDerivAt_quadForm_eq_zero hA₂ hB₂ hC₂ heq hmu hv

/-- Slope formula along a right eigencurve under `C₂.PosDef` (`HasDerivAt` version):
`mu' = -quadForm B₂ (v lam₀) / quadForm C₂ (v lam₀)`. -/
theorem eigencurve_right_hasDerivAt {A₂ B₂ C₂ : Matrix m m ℝ}
    (hA₂ : A₂.IsHermitian) (hB₂ : B₂.IsHermitian) (hC₂ : C₂.PosDef)
    {mu : ℝ → ℝ} {mu' lam₀ : ℝ} {v : ℝ → m → ℝ} {v' : m → ℝ}
    (heq : ∀ᶠ lam in 𝓝 lam₀, (A₂ + lam • B₂ + mu lam • C₂) *ᵥ v lam = 0)
    (hmu : HasDerivAt mu mu' lam₀) (hv : HasDerivAt v v' lam₀) (hv0 : v lam₀ ≠ 0) :
    mu' = -quadForm B₂ (v lam₀) / quadForm C₂ (v lam₀) := by
  have hCv : quadForm C₂ (v lam₀) ≠ 0 := by
    have hpos : 0 < v lam₀ ⬝ᵥ C₂ *ᵥ v lam₀ := by
      simpa only [star_trivial] using hC₂.dotProduct_mulVec_pos hv0
    rw [← quadForm_apply] at hpos
    exact hpos.ne'
  exact pencil_hasDerivAt_eq_neg_div hA₂ hB₂ hC₂.isHermitian heq hmu hv hCv

/-- Slope formula along a right eigencurve under `C₂.PosDef` (`deriv` version). -/
theorem eigencurve_right_deriv {A₂ B₂ C₂ : Matrix m m ℝ}
    (hA₂ : A₂.IsHermitian) (hB₂ : B₂.IsHermitian) (hC₂ : C₂.PosDef)
    {mu : ℝ → ℝ} {lam₀ : ℝ} {v : ℝ → m → ℝ}
    (heq : ∀ᶠ lam in 𝓝 lam₀, (A₂ + lam • B₂ + mu lam • C₂) *ᵥ v lam = 0)
    (hmu : DifferentiableAt ℝ mu lam₀) (hv : DifferentiableAt ℝ v lam₀) (hv0 : v lam₀ ≠ 0) :
    deriv mu lam₀ = -quadForm B₂ (v lam₀) / quadForm C₂ (v lam₀) :=
  eigencurve_right_hasDerivAt hA₂ hB₂ hC₂ heq hmu.hasDerivAt hv.hasDerivAt hv0

end EigencurveDerivatives

/-! ### 2. Smooth Local Eigencurve Existence via Implicit Function Theorem -/

section SmoothEigencurveExistence

private noncomputable def dotCLM {p : Type*} [Fintype p] (w : p → ℝ) : (p → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ w ⬝ᵥ v
      map_add' := fun x y ↦ dotProduct_add w x y
      map_smul' := fun c x ↦ by simp only [dotProduct_smul, smul_eq_mul, RingHom.id_apply] }

@[simp]
private lemma dotCLM_apply {p : Type*} [Fintype p] (w v : p → ℝ) : dotCLM w v = w ⬝ᵥ v := rfl

private def pencilCurveMap {p : Type*} [Fintype p] (A B C M : Matrix p p ℝ)
    (q : ℝ × (ℝ × (p → ℝ))) : (p → ℝ) × ℝ :=
  ((A + q.1 • B + q.2.1 • C) *ᵥ q.2.2, q.2.2 ⬝ᵥ M *ᵥ q.2.2 - 1)

private lemma contDiff_pencilCurveMap {p : Type*} [Fintype p] (A B C M : Matrix p p ℝ) :
    ContDiff ℝ ∞ (pencilCurveMap A B C M) := by
  refine ContDiff.prodMk ?_ ?_
  · refine contDiff_pi.mpr fun i ↦ ?_
    have heq : (fun q : ℝ × (ℝ × (p → ℝ)) ↦ ((A + q.1 • B + q.2.1 • C) *ᵥ q.2.2) i) =
        fun q ↦ ∑ j, (A i j + q.1 * B i j + q.2.1 * C i j) * q.2.2 j := by
      ext q
      simp [mulVec, dotProduct]
    rw [heq]
    fun_prop
  · have heq : (fun q : ℝ × (ℝ × (p → ℝ)) ↦ q.2.2 ⬝ᵥ M *ᵥ q.2.2 - 1) =
        fun q ↦ (∑ i, q.2.2 i * ∑ j, M i j * q.2.2 j) - 1 := by
      ext q
      simp [dotProduct, mulVec]
    rw [heq]
    fun_prop

private lemma hasFDerivAt_pencilCurveMap_snd {p : Type*} [Fintype p]
    (A B C : Matrix p p ℝ) {M : Matrix p p ℝ} (hM_symm : M.IsHermitian)
    (lam₀ mu₀ : ℝ) (u₀ : p → ℝ) :
    let H₀ := A + lam₀ • B + mu₀ • C
    let L₁ : ℝ × (p → ℝ) →L[ℝ] (p → ℝ) :=
      (H₀.mulVecLin.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ (p → ℝ))) +
        ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (C *ᵥ u₀)).comp
          (ContinuousLinearMap.fst ℝ ℝ (p → ℝ)))
    let L₂ : ℝ × (p → ℝ) →L[ℝ] ℝ :=
      (2 : ℝ) • ((dotCLM (M *ᵥ u₀)).comp (ContinuousLinearMap.snd ℝ ℝ (p → ℝ)))
    HasFDerivAt (fun z : ℝ × (p → ℝ) ↦ pencilCurveMap A B C M (lam₀, z))
      (L₁.prod L₂) (mu₀, u₀) := by
  intro H₀ L₁ L₂
  have hM_tr : Mᵀ = M := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hM_symm.eq
  have hL₁ : HasFDerivAt (fun z : ℝ × (p → ℝ) ↦ (A + lam₀ • B + z.1 • C) *ᵥ z.2)
      L₁ (mu₀, u₀) := by
    have hAB : HasFDerivAt (fun z : ℝ × (p → ℝ) ↦ (A + lam₀ • B) *ᵥ z.2)
        ((A + lam₀ • B).mulVecLin.toContinuousLinearMap.comp
          (ContinuousLinearMap.snd ℝ ℝ (p → ℝ))) (mu₀, u₀) :=
      (ContinuousLinearMap.hasFDerivAt
        ((A + lam₀ • B).mulVecLin.toContinuousLinearMap)).comp (mu₀, u₀) hasFDerivAt_snd
    have hf : HasFDerivAt (fun z : ℝ × (p → ℝ) ↦ z.1)
        (ContinuousLinearMap.fst ℝ ℝ (p → ℝ)) (mu₀, u₀) := hasFDerivAt_fst
    have hg : HasFDerivAt (fun z : ℝ × (p → ℝ) ↦ C *ᵥ z.2)
        (C.mulVecLin.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ (p → ℝ)))
        (mu₀, u₀) :=
      (ContinuousLinearMap.hasFDerivAt C.mulVecLin.toContinuousLinearMap).comp (mu₀, u₀)
        hasFDerivAt_snd
    have hsum := hAB.add (hf.smul hg)
    convert hsum using 1
    · ext z i
      simp only [Pi.add_apply, Pi.smul_apply', add_mulVec, smul_mulVec]
    · apply ContinuousLinearMap.ext
      rintro ⟨δμ, δv⟩
      funext i
      simp only [L₁, H₀, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, add_mulVec, smul_mulVec,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  have hL₂ : HasFDerivAt (fun z : ℝ × (p → ℝ) ↦ z.2 ⬝ᵥ M *ᵥ z.2 - 1) L₂ (mu₀, u₀) := by
    have hcoord : ∀ i : p, HasFDerivAt (fun z : ℝ × (p → ℝ) ↦ z.2 i * (M *ᵥ z.2) i)
        ((u₀ i • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : p ↦ ℝ) i).comp
          (M.mulVecLin.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ (p → ℝ))))) +
          ((M *ᵥ u₀) i • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : p ↦ ℝ) i).comp
            (ContinuousLinearMap.snd ℝ ℝ (p → ℝ))))) (mu₀, u₀) := fun i ↦ by
      have ha : HasFDerivAt (fun z : ℝ × (p → ℝ) ↦ z.2 i)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : p ↦ ℝ) i).comp
            (ContinuousLinearMap.snd ℝ ℝ (p → ℝ))) (mu₀, u₀) :=
        (ContinuousLinearMap.hasFDerivAt
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : p ↦ ℝ) i)).comp (mu₀, u₀)
          hasFDerivAt_snd
      have hb : HasFDerivAt (fun z : ℝ × (p → ℝ) ↦ (M *ᵥ z.2) i)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : p ↦ ℝ) i).comp
            (M.mulVecLin.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ (p → ℝ))))
          (mu₀, u₀) :=
        (ContinuousLinearMap.hasFDerivAt
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : p ↦ ℝ) i)).comp (mu₀, u₀)
          ((ContinuousLinearMap.hasFDerivAt M.mulVecLin.toContinuousLinearMap).comp (mu₀, u₀)
            hasFDerivAt_snd)
      convert ha.mul hb using 1
    have hsum := (HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hcoord i).sub
      (hasFDerivAt_const (1 : ℝ) (mu₀, u₀))
    convert hsum using 1
    · ext z
      simp only [dotProduct, Pi.sub_apply, Finset.sum_apply]
    · apply ContinuousLinearMap.ext
      rintro ⟨δμ, δv⟩
      suffices 2 * (M *ᵥ u₀ ⬝ᵥ δv) = ∑ x, (u₀ x * (M *ᵥ δv) x + (M *ᵥ u₀) x * δv x) by
        simpa [L₂, dotCLM_apply, mulVecLin_apply, smul_eq_mul] using this
      have hsym : δv ⬝ᵥ M *ᵥ u₀ = u₀ ⬝ᵥ M *ᵥ δv := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hM_tr, dotProduct_comm]
      calc 2 * (M *ᵥ u₀ ⬝ᵥ δv) = 2 * (δv ⬝ᵥ M *ᵥ u₀) := by rw [dotProduct_comm]
        _ = u₀ ⬝ᵥ M *ᵥ δv + δv ⬝ᵥ M *ᵥ u₀ := by rw [hsym]; ring
        _ = ∑ i, u₀ i * (M *ᵥ δv) i + ∑ i, δv i * (M *ᵥ u₀) i := by simp only [dotProduct]
        _ = ∑ x, (u₀ x * (M *ᵥ δv) x + (M *ᵥ u₀) x * δv x) := by
          rw [Finset.sum_add_distrib]
          simp only [mul_comm]
  exact hL₁.prodMk hL₂

private lemma exists_contDiffOn_local_eigencurve_aux {p : Type*} [Fintype p]
    {A B C M : Matrix p p ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian)
    (hM : M.PosDef) {lam₀ mu₀ : ℝ} {u₀ : p → ℝ} (hu₀ : u₀ ≠ 0)
    (hker : (A + lam₀ • B + mu₀ • C) *ᵥ u₀ = 0)
    (hsimple : LinearMap.ker (A + lam₀ • B + mu₀ • C).mulVecLin = Submodule.span ℝ {u₀})
    (hCu₀ : u₀ ⬝ᵥ C *ᵥ u₀ ≠ 0) :
    ∃ (U : Set ℝ) (mu : ℝ → ℝ) (u : ℝ → p → ℝ),
      IsOpen U ∧ lam₀ ∈ U ∧ ContDiffOn ℝ ∞ mu U ∧ ContDiffOn ℝ ∞ u U ∧
      mu lam₀ = mu₀ ∧ u lam₀ = u₀ ∧
      (∀ lam ∈ U, (A + lam • B + mu lam • C) *ᵥ u lam = 0 ∧ u lam ≠ 0) := by
  let s : ℝ := u₀ ⬝ᵥ M *ᵥ u₀
  have hs_pos : 0 < s := by simpa only [s, star_trivial] using hM.dotProduct_mulVec_pos hu₀
  let c : ℝ := Real.sqrt s
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hs_pos
  let u₁ : p → ℝ := c⁻¹ • u₀
  have hu₁ : u₁ ≠ 0 := smul_ne_zero (inv_ne_zero hc_pos.ne') hu₀
  have hMu₁ : u₁ ⬝ᵥ M *ᵥ u₁ = 1 := by
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    change c⁻¹ * (c⁻¹ * s) = 1
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hs_pos.le, inv_mul_cancel₀ hs_pos.ne']
  have hCu₁ : u₁ ⬝ᵥ C *ᵥ u₁ ≠ 0 := by
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero hc_pos.ne') (mul_ne_zero (inv_ne_zero hc_pos.ne') hCu₀)
  let H₀ := A + lam₀ • B + mu₀ • C
  have hH₀_herm : H₀.IsHermitian :=
    (hA.add (hB.smul (IsSelfAdjoint.all lam₀))).add (hC.smul (IsSelfAdjoint.all mu₀))
  have hH₀_tr : H₀ᵀ = H₀ := by simpa only [conjTranspose_eq_transpose_of_trivial] using hH₀_herm.eq
  have hH₀u₁ : H₀ *ᵥ u₁ = 0 := by
    rw [mulVec_smul, show H₀ *ᵥ u₀ = 0 from hker, smul_zero]
  have hsimple₁ : LinearMap.ker H₀.mulVecLin = Submodule.span ℝ {u₁} := by
    rw [hsimple, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero hc_pos.ne'))]
  let F := pencilCurveMap A B C M
  have hF_cd : ContDiffOn ℝ ∞ F Set.univ := (contDiff_pencilCurveMap A B C M).contDiffOn
  let L₁ : ℝ × (p → ℝ) →L[ℝ] (p → ℝ) :=
    (H₀.mulVecLin.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ (p → ℝ))) +
      ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (C *ᵥ u₁)).comp
        (ContinuousLinearMap.fst ℝ ℝ (p → ℝ)))
  let L₂ : ℝ × (p → ℝ) →L[ℝ] ℝ :=
    (2 : ℝ) • ((dotCLM (M *ᵥ u₁)).comp (ContinuousLinearMap.snd ℝ ℝ (p → ℝ)))
  let L : ℝ × (p → ℝ) →L[ℝ] (p → ℝ) × ℝ := L₁.prod L₂
  have hD₂ : fderiv ℝ F (lam₀, (mu₀, u₁)) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × (p → ℝ)) = L := by
    have hF_fderiv :=
      (hF_cd.contDiffAt (x := (lam₀, (mu₀, u₁))) Filter.univ_mem).differentiableAt
        (by simp) |>.hasFDerivAt
    have hcomp := hF_fderiv.comp (mu₀, u₁)
      ((hasFDerivAt_const lam₀ (mu₀, u₁)).prodMk (hasFDerivAt_id (mu₀, u₁)))
    have hsnd := hasFDerivAt_pencilCurveMap_snd A B C hM.isHermitian lam₀ mu₀ u₁
    have heq_f : (fun z : ℝ × (p → ℝ) ↦ F (lam₀, z)) = F ∘ (fun z ↦ (lam₀, z)) := rfl
    rw [heq_f] at hsnd
    have heq_deriv := hcomp.unique hsnd
    have hinr : ContinuousLinearMap.inr ℝ ℝ (ℝ × (p → ℝ)) =
        ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ (ℝ × (p → ℝ))) := rfl
    rw [hinr, heq_deriv]
  have hL_inj : LinearMap.ker L.toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨δμ, δv⟩ h0
    have h1 : H₀ *ᵥ δv + δμ • (C *ᵥ u₁) = 0 := by
      have h0' := ((Prod.mk.injEq _ _ _ _).mp h0).1
      simpa [L, L₁, mulVecLin_apply] using h0'
    have h2 : 2 * (M *ᵥ u₁ ⬝ᵥ δv) = 0 := by
      have h0' := ((Prod.mk.injEq _ _ _ _).mp h0).2
      simpa [L, L₂, dotCLM_apply, smul_eq_mul] using h0'
    have hμ : δμ = 0 := by
      have hd := congrArg (fun w ↦ u₁ ⬝ᵥ w) h1
      have hHδ : u₁ ⬝ᵥ H₀ *ᵥ δv = 0 := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hH₀_tr, hH₀u₁, zero_dotProduct]
      rw [dotProduct_add, hHδ, zero_add, dotProduct_smul, smul_eq_mul, dotProduct_zero] at hd
      exact (mul_eq_zero.mp hd).resolve_right hCu₁
    subst hμ
    rw [zero_smul, add_zero] at h1
    have hker_mem : δv ∈ LinearMap.ker H₀.mulVecLin := by simpa [LinearMap.mem_ker] using h1
    rw [hsimple₁, Submodule.mem_span_singleton] at hker_mem
    obtain ⟨t, rfl⟩ := hker_mem
    have ht : t = 0 := by
      rw [dotProduct_smul, smul_eq_mul, dotProduct_comm, hMu₁, mul_one] at h2
      linarith
    subst ht
    simp
  have hdim : Module.finrank ℝ (ℝ × (p → ℝ)) = Module.finrank ℝ ((p → ℝ) × ℝ) := by
    simp only [Module.finrank_prod, add_comm]
  have hL_surj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
      (LinearMap.ker_eq_bot.mp hL_inj)
  have hi : (fderiv ℝ F (lam₀, (mu₀, u₁)) ∘L
      ContinuousLinearMap.inr ℝ ℝ (ℝ × (p → ℝ))).IsInvertible := by
    rw [hD₂]
    exact ⟨ContinuousLinearEquiv.ofBijective L hL_inj (LinearMap.range_eq_top.mpr hL_surj),
      ContinuousLinearEquiv.coe_ofBijective L _ _⟩
  obtain ⟨U₀, hU₀_open, hlam₀U₀, hψ_cd⟩ :=
    hF_cd.exists_isOpen_contDiffOn_implicitFunction isOpen_univ (Set.mem_univ _) (by simp) hi
  let ψ := (hF_cd.contDiffAt Filter.univ_mem).implicitFunction (by simp) hi
  have hψ_self : ψ (lam₀ : ℝ) = (mu₀, u₁) := ContDiffAt.implicitFunction_apply_self _ _ _
  have hF_base : F (lam₀, (mu₀, u₁)) = (0, 0) := by
    simp only [F, pencilCurveMap, show (A + lam₀ • B + mu₀ • C) *ᵥ u₁ = 0 from hH₀u₁, hMu₁,
      sub_self]
  have hev : ∀ᶠ lam in 𝓝 lam₀, F (lam, ψ lam) = (0, 0) := by
    filter_upwards
      [(hF_cd.contDiffAt Filter.univ_mem).eventually_apply_implicitFunction (by simp) hi]
      with lam hlam
    exact hlam.trans hF_base
  rw [eventually_nhds_iff] at hev
  obtain ⟨V, hV_eq, hV_open, hlam₀V⟩ := hev
  let U := U₀ ∩ V
  let mu : ℝ → ℝ := fun lam ↦ (ψ lam).1
  let u : ℝ → p → ℝ := fun lam ↦ c • (ψ lam).2
  refine ⟨U, mu, u, hU₀_open.inter hV_open, ⟨hlam₀U₀, hlam₀V⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiffOn_fst.comp (hψ_cd.mono Set.inter_subset_left) (Set.mapsTo_univ _ _)
  · exact (contDiffOn_snd.comp (hψ_cd.mono Set.inter_subset_left)
      (Set.mapsTo_univ _ _)).const_smul c
  · simp [mu, hψ_self]
  · simp [u, hψ_self, u₁, smul_smul, mul_inv_cancel₀ hc_pos.ne']
  · intro lam hlam
    have hFl := Prod.ext_iff.mp (hV_eq lam hlam.2)
    have hker_l : (A + lam • B + mu lam • C) *ᵥ u lam = 0 := by
      dsimp only [u, mu]
      rw [mulVec_smul, show (A + lam • B + (ψ lam).1 • C) *ᵥ (ψ lam).2 = 0 from hFl.1, smul_zero]
    have hne_l : u lam ≠ 0 := fun hzero ↦ by
      have hsub : (ψ lam).2 = 0 := (smul_eq_zero_iff_right hc_pos.ne').mp hzero
      have hnorm_eq : (ψ lam).2 ⬝ᵥ M *ᵥ (ψ lam).2 - 1 = 0 := hFl.2
      rw [hsub, mulVec_zero, dotProduct_zero, zero_sub] at hnorm_eq
      linarith
    exact ⟨hker_l, hne_l⟩

/-- **Smooth local left eigencurve existence**: if `A₁, B₁, C₁` are symmetric,
`(-C₁).PosDef`, `H₀ := A₁ + lam₀ • B₁ + mu₀ • C₁` has `u₀ ≠ 0` in its kernel, and `0` is a simple
eigenvalue (`LinearMap.ker H₀.toLin' = Submodule.span ℝ {u₀}`), then on an open neighborhood `U`
of `lam₀` there exist `C^∞` maps `mu : ℝ → ℝ` and `u : ℝ → n → ℝ` solving
`(A₁ + lam • B₁ + mu lam • C₁) *ᵥ u lam = 0` with `u lam ≠ 0`, `mu lam₀ = mu₀`, `u lam₀ = u₀`, and
`deriv mu lam₀ = -quadForm B₁ u₀ / quadForm C₁ u₀`. -/
theorem exists_contDiffOn_local_eigencurveLeft {n : Type*} [Fintype n] [DecidableEq n]
    {A₁ B₁ C₁ : Matrix n n ℝ} (hA₁ : A₁.IsHermitian) (hB₁ : B₁.IsHermitian) (hC₁ : (-C₁).PosDef)
    (lam₀ mu₀ : ℝ) {u₀ : n → ℝ} (hu₀ : u₀ ≠ 0)
    (hker : (A₁ + lam₀ • B₁ + mu₀ • C₁) *ᵥ u₀ = 0)
    (hsimple : LinearMap.ker (A₁ + lam₀ • B₁ + mu₀ • C₁).toLin' = Submodule.span ℝ {u₀}) :
    ∃ (U : Set ℝ) (mu : ℝ → ℝ) (u : ℝ → n → ℝ),
      IsOpen U ∧ lam₀ ∈ U ∧ ContDiffOn ℝ ∞ mu U ∧ ContDiffOn ℝ ∞ u U ∧
      mu lam₀ = mu₀ ∧ u lam₀ = u₀ ∧
      (∀ lam ∈ U, (A₁ + lam • B₁ + mu lam • C₁) *ᵥ u lam = 0 ∧ u lam ≠ 0) ∧
      deriv mu lam₀ = -quadForm B₁ u₀ / quadForm C₁ u₀ := by
  have hC₁_symm : C₁.IsHermitian := by simpa using hC₁.isHermitian.neg
  have hCu₀ : u₀ ⬝ᵥ C₁ *ᵥ u₀ ≠ 0 := by
    have hpos : 0 < u₀ ⬝ᵥ (-C₁) *ᵥ u₀ := by
      simpa only [star_trivial] using hC₁.dotProduct_mulVec_pos hu₀
    rw [neg_mulVec, dotProduct_neg] at hpos
    linarith
  have hsimple' : LinearMap.ker (A₁ + lam₀ • B₁ + mu₀ • C₁).mulVecLin = Submodule.span ℝ {u₀} := by
    rwa [← toLin'_apply']
  obtain ⟨U, mu, u, hU, hlam₀, hmu_cd, hu_cd, hmu0, hu0, hsol⟩ :=
    exists_contDiffOn_local_eigencurve_aux hA₁ hB₁ hC₁_symm hC₁ hu₀ hker hsimple' hCu₀
  have hderiv : deriv mu lam₀ = -quadForm B₁ u₀ / quadForm C₁ u₀ := by
    have hev : ∀ᶠ lam in 𝓝 lam₀, (A₁ + lam • B₁ + mu lam • C₁) *ᵥ u lam = 0 :=
      Filter.Eventually.mono (hU.mem_nhds hlam₀) fun lam hl ↦ (hsol lam hl).1
    have hmu_diff : DifferentiableAt ℝ mu lam₀ :=
      (hmu_cd.contDiffAt (hU.mem_nhds hlam₀)).differentiableAt (by simp)
    have hu_diff : DifferentiableAt ℝ u lam₀ :=
      (hu_cd.contDiffAt (hU.mem_nhds hlam₀)).differentiableAt (by simp)
    simpa only [hu0] using eigencurve_left_deriv hA₁ hB₁ hC₁ hev hmu_diff hu_diff (hu0 ▸ hu₀)
  exact ⟨U, mu, u, hU, hlam₀, hmu_cd, hu_cd, hmu0, hu0, hsol, hderiv⟩

/-- **Smooth local right eigencurve existence**: symmetric counterpart of
`exists_contDiffOn_local_eigencurveLeft` for `(A₂, B₂, C₂)` under `C₂.PosDef`. -/
theorem exists_contDiffOn_local_eigencurveRight {m : Type*} [Fintype m] [DecidableEq m]
    {A₂ B₂ C₂ : Matrix m m ℝ} (hA₂ : A₂.IsHermitian) (hB₂ : B₂.IsHermitian) (hC₂ : C₂.PosDef)
    (lam₀ mu₀ : ℝ) {v₀ : m → ℝ} (hv₀ : v₀ ≠ 0)
    (hker : (A₂ + lam₀ • B₂ + mu₀ • C₂) *ᵥ v₀ = 0)
    (hsimple : LinearMap.ker (A₂ + lam₀ • B₂ + mu₀ • C₂).toLin' = Submodule.span ℝ {v₀}) :
    ∃ (U : Set ℝ) (mu : ℝ → ℝ) (v : ℝ → m → ℝ),
      IsOpen U ∧ lam₀ ∈ U ∧ ContDiffOn ℝ ∞ mu U ∧ ContDiffOn ℝ ∞ v U ∧
      mu lam₀ = mu₀ ∧ v lam₀ = v₀ ∧
      (∀ lam ∈ U, (A₂ + lam • B₂ + mu lam • C₂) *ᵥ v lam = 0 ∧ v lam ≠ 0) ∧
      deriv mu lam₀ = -quadForm B₂ v₀ / quadForm C₂ v₀ := by
  have hCv₀ : v₀ ⬝ᵥ C₂ *ᵥ v₀ ≠ 0 := by
    have hpos : 0 < v₀ ⬝ᵥ C₂ *ᵥ v₀ := by
      simpa only [star_trivial] using hC₂.dotProduct_mulVec_pos hv₀
    exact hpos.ne'
  have hsimple' : LinearMap.ker (A₂ + lam₀ • B₂ + mu₀ • C₂).mulVecLin = Submodule.span ℝ {v₀} := by
    rwa [← toLin'_apply']
  obtain ⟨U, mu, v, hU, hlam₀, hmu_cd, hv_cd, hmu0, hv0, hsol⟩ :=
    exists_contDiffOn_local_eigencurve_aux hA₂ hB₂ hC₂.isHermitian hC₂ hv₀ hker hsimple' hCv₀
  have hderiv : deriv mu lam₀ = -quadForm B₂ v₀ / quadForm C₂ v₀ := by
    have hev : ∀ᶠ lam in 𝓝 lam₀, (A₂ + lam • B₂ + mu lam • C₂) *ᵥ v lam = 0 :=
      Filter.Eventually.mono (hU.mem_nhds hlam₀) fun lam hl ↦ (hsol lam hl).1
    have hmu_diff : DifferentiableAt ℝ mu lam₀ :=
      (hmu_cd.contDiffAt (hU.mem_nhds hlam₀)).differentiableAt (by simp)
    have hv_diff : DifferentiableAt ℝ v lam₀ :=
      (hv_cd.contDiffAt (hU.mem_nhds hlam₀)).differentiableAt (by simp)
    simpa only [hv0] using eigencurve_right_deriv hA₂ hB₂ hC₂ hev hmu_diff hv_diff (hv0 ▸ hv₀)
  exact ⟨U, mu, v, hU, hlam₀, hmu_cd, hv_cd, hmu0, hv0, hsol, hderiv⟩

private lemma card_eigenvaluesInc_eq_zero_eq_finrank_ker {p : Type*} [Fintype p] [DecidableEq p]
    {M : Matrix p p ℝ} (hM : M.IsHermitian) :
    Fintype.card {k : Fin (Fintype.card p) // hM.eigenvaluesInc k = 0} =
      Module.finrank ℝ (LinearMap.ker M.mulVecLin) := by
  classical
  have hrank : M.rank = Fintype.card {k : Fin (Fintype.card p) // ¬hM.eigenvaluesInc k = 0} := by
    rw [hM.rank_eq_card_non_zero_eigenvalues₀]
    refine Fintype.card_congr (Equiv.subtypeEquiv (Fin.revPerm) fun k ↦ ?_)
    simp [IsHermitian.eigenvaluesInc_def]
  have hrn := M.mulVecLin.finrank_range_add_finrank_ker
  rw [← rank, Module.finrank_pi, hrank] at hrn
  have hcompl :=
    Fintype.card_subtype_compl (fun k : Fin (Fintype.card p) ↦ hM.eigenvaluesInc k = 0)
  have hle : Fintype.card {k : Fin (Fintype.card p) // hM.eigenvaluesInc k = 0} ≤ Fintype.card p :=
    by
      simpa only [Fintype.card_fin] using
        Fintype.card_subtype_le (fun k : Fin (Fintype.card p) ↦ hM.eigenvaluesInc k = 0)
  simp only [Fintype.card_fin] at hcompl
  omega

private lemma exists_mem_eigencurve_shrink_aux {p : Type*} [Fintype p] [DecidableEq p]
    {A B C : Matrix p p ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian)
    {U : Set ℝ} (hU : IsOpen U) {mu : ℝ → ℝ} {u : ℝ → p → ℝ}
    (hmu_cd : ContDiffOn ℝ ∞ mu U) {lam₀ mu₀ : ℝ} (hlam₀ : lam₀ ∈ U) (hmu0 : mu lam₀ = mu₀)
    {u₀ : p → ℝ} (hu₀ : u₀ ≠ 0)
    (hsimple : LinearMap.ker (A + lam₀ • B + mu₀ • C).toLin' = Submodule.span ℝ {u₀})
    (hsol : ∀ lam ∈ U, (A + lam • B + mu lam • C) *ᵥ u lam = 0 ∧ u lam ≠ 0)
    {i : Fin (Fintype.card p)}
    (hidx₀ : ((hA.add (hB.smul (IsSelfAdjoint.all lam₀))).add
      (hC.smul (IsSelfAdjoint.all mu₀))).eigenvaluesInc i = 0) :
    ∃ V : Set ℝ, IsOpen V ∧ lam₀ ∈ V ∧ V ⊆ U ∧
      ∀ lam ∈ V, ∃ h : (A + lam • B + mu lam • C).IsHermitian, h.eigenvaluesInc i = 0 := by
  let H₀ := A + lam₀ • B + mu₀ • C
  have hH₀ : H₀.IsHermitian :=
    (hA.add (hB.smul (IsSelfAdjoint.all lam₀))).add (hC.smul (IsSelfAdjoint.all mu₀))
  have hcard1 : Fintype.card {k : Fin (Fintype.card p) // hH₀.eigenvaluesInc k = 0} = 1 := by
    rw [card_eigenvaluesInc_eq_zero_eq_finrank_ker hH₀, ← toLin'_apply', hsimple,
      finrank_span_singleton hu₀]
  have hne_zero : ∀ k : Fin (Fintype.card p), k ≠ i → hH₀.eigenvaluesInc k ≠ 0 := by
    intro k hki hk0
    have hcard2 : 2 ≤ Fintype.card {k : Fin (Fintype.card p) // hH₀.eigenvaluesInc k = 0} := by
      have hinj : Function.Injective (fun b : Bool ↦ if b then (⟨i, hidx₀⟩ :
          {k : Fin (Fintype.card p) // hH₀.eigenvaluesInc k = 0}) else ⟨k, hk0⟩) := by
        intro a b hab
        cases a <;> cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hab
        · rfl
        · exact absurd (by simpa using congrArg Subtype.val hab) hki
        · exact absurd (by simpa using (congrArg Subtype.val hab).symm) hki
        · rfl
      simpa [Fintype.card_bool] using Fintype.card_le_of_injective _ hinj
    omega
  have hgap_ex : ∃ δ > 0, ∀ k : Fin (Fintype.card p), k ≠ i → δ ≤ |hH₀.eigenvaluesInc k| := by
    classical
    by_cases hne : (Finset.univ.erase i).Nonempty
    · obtain ⟨k₀, hk₀, hmin⟩ := (Finset.univ.erase i).exists_min_image
        (fun k ↦ |hH₀.eigenvaluesInc k|) hne
      have hk₀_ne : k₀ ≠ i := (Finset.mem_erase.mp hk₀).1
      refine ⟨|hH₀.eigenvaluesInc k₀|, abs_pos.mpr (hne_zero k₀ hk₀_ne), fun k hk ↦ ?_⟩
      exact hmin k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, one_pos, fun k hk ↦ ?_⟩
      have hk_mem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩
      rw [hne] at hk_mem
      exact absurd hk_mem (Finset.notMem_empty k)
  obtain ⟨δ, hδ_pos, hδ_gap⟩ := hgap_ex
  let H : ℝ → Matrix p p ℝ := fun lam ↦ A + lam • B + mu lam • C
  have hH_cont : ContinuousAt H lam₀ := by
    have hmu_cont : ContinuousAt mu lam₀ :=
      (hmu_cd.contDiffAt (hU.mem_nhds hlam₀)).continuousAt
    exact (continuousAt_const.add (continuousAt_id.smul continuousAt_const)).add
      (hmu_cont.smul continuousAt_const)
  have hev_norm : ∀ᶠ lam in 𝓝 lam₀, ‖H lam - H₀‖ < δ := by
    simpa only [H, H₀, hmu0, dist_eq_norm] using hH_cont.eventually (Metric.ball_mem_nhds _ hδ_pos)
  rw [eventually_nhds_iff] at hev_norm
  obtain ⟨W, hW_norm, hW_open, hlam₀W⟩ := hev_norm
  refine ⟨U ∩ W, hU.inter hW_open, ⟨hlam₀, hlam₀W⟩, Set.inter_subset_left, fun lam hlam ↦ ?_⟩
  have hHlam : (H lam).IsHermitian :=
    (hA.add (hB.smul (IsSelfAdjoint.all lam))).add (hC.smul (IsSelfAdjoint.all (mu lam)))
  refine ⟨hHlam, ?_⟩
  have hlt_lt : ∀ k : Fin (Fintype.card p), k < i → hHlam.eigenvaluesInc k < 0 := by
    intro k hki
    have hneg : hH₀.eigenvaluesInc k < 0 :=
      lt_of_le_of_ne (hidx₀ ▸ hH₀.eigenvaluesInc_mono hki.le) (hne_zero k hki.ne)
    have hw : |hHlam.eigenvaluesInc k - hH₀.eigenvaluesInc k| ≤ ‖H lam - H₀‖ := by
      simpa only [IsHermitian.eigenvaluesInc_def] using
        hHlam.abs_eigenvalues₀_sub_le_norm hH₀ k.rev
    have hgap := (hδ_gap k hki.ne).trans_lt' (hW_norm lam hlam.2)
    rw [abs_of_neg hneg] at hgap
    linarith [abs_le.mp hw]
  have hgt_gt : ∀ k : Fin (Fintype.card p), i < k → 0 < hHlam.eigenvaluesInc k := by
    intro k hik
    have hpos : 0 < hH₀.eigenvaluesInc k :=
      lt_of_le_of_ne (hidx₀ ▸ hH₀.eigenvaluesInc_mono hik.le) (hne_zero k hik.ne').symm
    have hw : |hHlam.eigenvaluesInc k - hH₀.eigenvaluesInc k| ≤ ‖H lam - H₀‖ := by
      simpa only [IsHermitian.eigenvaluesInc_def] using
        hHlam.abs_eigenvalues₀_sub_le_norm hH₀ k.rev
    have hgap := (hδ_gap k hik.ne').trans_lt' (hW_norm lam hlam.2)
    rw [abs_of_pos hpos] at hgap
    linarith [abs_le.mp hw]
  have hzero_ex : ∃ m : Fin (Fintype.card p), hHlam.eigenvaluesInc m = 0 := by
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker (H lam).mulVecLin) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨u lam, by simpa [LinearMap.mem_ker] using (hsol lam hlam.1).1⟩,
          fun h ↦ (hsol lam hlam.1).2 (congrArg Subtype.val h)⟩
    have hcard_pos : 0 < Fintype.card {m : Fin (Fintype.card p) // hHlam.eigenvaluesInc m = 0} := by
      rwa [card_eigenvaluesInc_eq_zero_eq_finrank_ker hHlam]
    obtain ⟨m⟩ := Fintype.card_pos_iff.mp hcard_pos
    exact ⟨m.1, m.2⟩
  obtain ⟨m, hm⟩ := hzero_ex
  rcases lt_trichotomy m i with hlt | rfl | hgt
  · exact absurd hm (hlt_lt m hlt).ne
  · exact hm
  · exact absurd hm (hgt_gt m hgt).ne'

/-- **Smooth local left eigencurve parametrization preserving index `i`**: under the hypotheses of
`exists_contDiffOn_local_eigencurveLeft` together with
`(lam₀, mu₀) ∈ eigencurveLeft A₁ B₁ C₁ i`, shrinking the neighborhood ensures
`(lam, mu lam) ∈ eigencurveLeft A₁ B₁ C₁ i` for all `lam ∈ U`. -/
theorem exists_contDiffOn_eigencurveLeft_mem {n : Type*} [Fintype n] [DecidableEq n]
    {A₁ B₁ C₁ : Matrix n n ℝ} (hA₁ : A₁.IsHermitian) (hB₁ : B₁.IsHermitian) (hC₁ : (-C₁).PosDef)
    {i : Fin (Fintype.card n)} {lam₀ mu₀ : ℝ}
    (hmem : (lam₀, mu₀) ∈ eigencurveLeft A₁ B₁ C₁ i) {u₀ : n → ℝ} (hu₀ : u₀ ≠ 0)
    (hker : (A₁ + lam₀ • B₁ + mu₀ • C₁) *ᵥ u₀ = 0)
    (hsimple : LinearMap.ker (A₁ + lam₀ • B₁ + mu₀ • C₁).toLin' = Submodule.span ℝ {u₀}) :
    ∃ (U : Set ℝ) (mu : ℝ → ℝ) (u : ℝ → n → ℝ),
      IsOpen U ∧ lam₀ ∈ U ∧ ContDiffOn ℝ ∞ mu U ∧ ContDiffOn ℝ ∞ u U ∧
      mu lam₀ = mu₀ ∧ u lam₀ = u₀ ∧
      (∀ lam ∈ U, (A₁ + lam • B₁ + mu lam • C₁) *ᵥ u lam = 0 ∧ u lam ≠ 0 ∧
        (lam, mu lam) ∈ eigencurveLeft A₁ B₁ C₁ i) ∧
      deriv mu lam₀ = -quadForm B₁ u₀ / quadForm C₁ u₀ := by
  have hC₁_symm : C₁.IsHermitian := by simpa using hC₁.isHermitian.neg
  obtain ⟨U, mu, u, hU, hlam₀, hmu_cd, hu_cd, hmu0, hu0, hsol, hderiv⟩ :=
    exists_contDiffOn_local_eigencurveLeft hA₁ hB₁ hC₁ lam₀ mu₀ hu₀ hker hsimple
  obtain ⟨_, hidx₀⟩ := hmem
  have hidx₀' : ((hA₁.add (hB₁.smul (IsSelfAdjoint.all lam₀))).add
      (hC₁_symm.smul (IsSelfAdjoint.all mu₀))).eigenvaluesInc i = 0 := by
    simpa only using hidx₀
  obtain ⟨V, hV, hlam₀V, hVU, hVmem⟩ :=
    exists_mem_eigencurve_shrink_aux hA₁ hB₁ hC₁_symm hU hmu_cd hlam₀ hmu0 hu₀ hsimple hsol hidx₀'
  exact ⟨V, mu, u, hV, hlam₀V, hmu_cd.mono hVU, hu_cd.mono hVU, hmu0, hu0,
    fun lam hlam ↦ ⟨(hsol lam (hVU hlam)).1, (hsol lam (hVU hlam)).2, hVmem lam hlam⟩, hderiv⟩

/-- **Smooth local right eigencurve parametrization preserving index `j`**: symmetric counterpart
of `exists_contDiffOn_eigencurveLeft_mem` for `eigencurveRight`. -/
theorem exists_contDiffOn_eigencurveRight_mem {m : Type*} [Fintype m] [DecidableEq m]
    {A₂ B₂ C₂ : Matrix m m ℝ} (hA₂ : A₂.IsHermitian) (hB₂ : B₂.IsHermitian) (hC₂ : C₂.PosDef)
    {j : Fin (Fintype.card m)} {lam₀ mu₀ : ℝ}
    (hmem : (lam₀, mu₀) ∈ eigencurveRight A₂ B₂ C₂ j) {v₀ : m → ℝ} (hv₀ : v₀ ≠ 0)
    (hker : (A₂ + lam₀ • B₂ + mu₀ • C₂) *ᵥ v₀ = 0)
    (hsimple : LinearMap.ker (A₂ + lam₀ • B₂ + mu₀ • C₂).toLin' = Submodule.span ℝ {v₀}) :
    ∃ (U : Set ℝ) (mu : ℝ → ℝ) (v : ℝ → m → ℝ),
      IsOpen U ∧ lam₀ ∈ U ∧ ContDiffOn ℝ ∞ mu U ∧ ContDiffOn ℝ ∞ v U ∧
      mu lam₀ = mu₀ ∧ v lam₀ = v₀ ∧
      (∀ lam ∈ U, (A₂ + lam • B₂ + mu lam • C₂) *ᵥ v lam = 0 ∧ v lam ≠ 0 ∧
        (lam, mu lam) ∈ eigencurveRight A₂ B₂ C₂ j) ∧
      deriv mu lam₀ = -quadForm B₂ v₀ / quadForm C₂ v₀ := by
  obtain ⟨U, mu, v, hU, hlam₀, hmu_cd, hv_cd, hmu0, hv0, hsol, hderiv⟩ :=
    exists_contDiffOn_local_eigencurveRight hA₂ hB₂ hC₂ lam₀ mu₀ hv₀ hker hsimple
  obtain ⟨_, hidx₀⟩ := hmem
  have hidx₀' : ((hA₂.add (hB₂.smul (IsSelfAdjoint.all lam₀))).add
      (hC₂.isHermitian.smul (IsSelfAdjoint.all mu₀))).eigenvaluesInc j = 0 := by
    simpa only using hidx₀
  obtain ⟨V, hV, hlam₀V, hVU, hVmem⟩ :=
    exists_mem_eigencurve_shrink_aux hA₂ hB₂ hC₂.isHermitian hU hmu_cd hlam₀ hmu0 hv₀ hsimple
      hsol hidx₀'
  exact ⟨V, mu, v, hV, hlam₀V, hmu_cd.mono hVU, hv_cd.mono hVU, hmu0, hv0,
    fun lam hlam ↦ ⟨(hsol lam (hVU hlam)).1, (hsol lam (hVU hlam)).2, hVmem lam hlam⟩, hderiv⟩

end SmoothEigencurveExistence

/-! ### 3. Tangent Lines and Geometric Equivalence with Algorithm 1 -/

section TangentLines

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Tangent line `T_γ` to the left eigencurve at a point with eigenvector `u₀`:
`{(lam, mu) | mu * quadForm C₁ u₀ = -(quadForm A₁ u₀ + lam * quadForm B₁ u₀)}`. -/
def tangentLineLeft (A₁ B₁ C₁ : Matrix n n ℝ) (u₀ : n → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.2 * quadForm C₁ u₀ = -(quadForm A₁ u₀ + p.1 * quadForm B₁ u₀)}

/-- Definitional expansion of `tangentLineLeft`. -/
theorem tangentLineLeft_def (A₁ B₁ C₁ : Matrix n n ℝ) (u₀ : n → ℝ) :
    tangentLineLeft A₁ B₁ C₁ u₀ =
      {p : ℝ × ℝ | p.2 * quadForm C₁ u₀ = -(quadForm A₁ u₀ + p.1 * quadForm B₁ u₀)} := rfl

/-- Membership characterization for `tangentLineLeft`. -/
@[simp, grind =]
theorem mem_tangentLineLeft_iff {A₁ B₁ C₁ : Matrix n n ℝ} {u₀ : n → ℝ} {p : ℝ × ℝ} :
    p ∈ tangentLineLeft A₁ B₁ C₁ u₀ ↔
      p.2 * quadForm C₁ u₀ = -(quadForm A₁ u₀ + p.1 * quadForm B₁ u₀) := Iff.rfl

/-- Tangent line `T_ζ` to the right eigencurve at a point with eigenvector `v₀`:
`{(lam, mu) | mu * quadForm C₂ v₀ = -(quadForm A₂ v₀ + lam * quadForm B₂ v₀)}`. -/
def tangentLineRight (A₂ B₂ C₂ : Matrix m m ℝ) (v₀ : m → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.2 * quadForm C₂ v₀ = -(quadForm A₂ v₀ + p.1 * quadForm B₂ v₀)}

/-- Definitional expansion of `tangentLineRight`. -/
theorem tangentLineRight_def (A₂ B₂ C₂ : Matrix m m ℝ) (v₀ : m → ℝ) :
    tangentLineRight A₂ B₂ C₂ v₀ =
      {p : ℝ × ℝ | p.2 * quadForm C₂ v₀ = -(quadForm A₂ v₀ + p.1 * quadForm B₂ v₀)} := rfl

/-- Membership characterization for `tangentLineRight`. -/
@[simp, grind =]
theorem mem_tangentLineRight_iff {A₂ B₂ C₂ : Matrix m m ℝ} {v₀ : m → ℝ} {p : ℝ × ℝ} :
    p ∈ tangentLineRight A₂ B₂ C₂ v₀ ↔
      p.2 * quadForm C₂ v₀ = -(quadForm A₂ v₀ + p.1 * quadForm B₂ v₀) := Iff.rfl

/-- Any point `(lam₀, mu₀)` with `(A₁ + lam₀ • B₁ + mu₀ • C₁) *ᵥ u₀ = 0` lies on
`tangentLineLeft A₁ B₁ C₁ u₀`. -/
theorem self_mem_tangentLineLeft {A₁ B₁ C₁ : Matrix n n ℝ} {lam₀ mu₀ : ℝ} {u₀ : n → ℝ}
    (hker : (A₁ + lam₀ • B₁ + mu₀ • C₁) *ᵥ u₀ = 0) :
    (lam₀, mu₀) ∈ tangentLineLeft A₁ B₁ C₁ u₀ := by
  rw [mem_tangentLineLeft_iff]
  linarith [eigencurve_left_quadForm_eq_zero A₁ B₁ C₁ hker]

/-- Any point `(lam₀, mu₀)` with `(A₂ + lam₀ • B₂ + mu₀ • C₂) *ᵥ v₀ = 0` lies on
`tangentLineRight A₂ B₂ C₂ v₀`. -/
theorem self_mem_tangentLineRight {A₂ B₂ C₂ : Matrix m m ℝ} {lam₀ mu₀ : ℝ} {v₀ : m → ℝ}
    (hker : (A₂ + lam₀ • B₂ + mu₀ • C₂) *ᵥ v₀ = 0) :
    (lam₀, mu₀) ∈ tangentLineRight A₂ B₂ C₂ v₀ := by
  rw [mem_tangentLineRight_iff]
  linarith [eigencurve_right_quadForm_eq_zero A₂ B₂ C₂ hker]

private lemma mem_tangentLine_iff_eq_add_mul_aux {p : Type*} [Fintype p]
    {A B C : Matrix p p ℝ} {lam₀ mu₀ lam mu : ℝ} {w₀ : p → ℝ}
    (hker : (A + lam₀ • B + mu₀ • C) *ᵥ w₀ = 0) (hCw : quadForm C w₀ ≠ 0) :
    mu * quadForm C w₀ = -(quadForm A w₀ + lam * quadForm B w₀) ↔
      mu = mu₀ + (-quadForm B w₀ / quadForm C w₀) * (lam - lam₀) := by
  have h0 := pencil_quadForm_eq_zero A B C hker
  constructor
  · intro h
    field_simp [hCw] at h ⊢
    linarith
  · intro h
    rw [h]
    field_simp [hCw]
    linarith

/-- Equivalence between `tangentLineLeft` and the linear approximation
`mu = mu₀ + (-quadForm B₁ u₀ / quadForm C₁ u₀) * (lam - lam₀)` under `(-C₁).PosDef`. -/
theorem mem_tangentLineLeft_iff_eq_add_mul {A₁ B₁ C₁ : Matrix n n ℝ} (hC₁ : (-C₁).PosDef)
    {lam₀ mu₀ lam mu : ℝ} {u₀ : n → ℝ} (hu₀ : u₀ ≠ 0)
    (hker : (A₁ + lam₀ • B₁ + mu₀ • C₁) *ᵥ u₀ = 0) :
    (lam, mu) ∈ tangentLineLeft A₁ B₁ C₁ u₀ ↔
      mu = mu₀ + (-quadForm B₁ u₀ / quadForm C₁ u₀) * (lam - lam₀) := by
  have hCu : quadForm C₁ u₀ ≠ 0 := by
    have hpos : 0 < u₀ ⬝ᵥ (-C₁) *ᵥ u₀ := by
      simpa only [star_trivial] using hC₁.dotProduct_mulVec_pos hu₀
    rw [neg_mulVec, dotProduct_neg, ← quadForm_apply] at hpos
    linarith
  exact mem_tangentLine_iff_eq_add_mul_aux hker hCu

/-- Equivalence between `tangentLineRight` and the linear approximation
`mu = mu₀ + (-quadForm B₂ v₀ / quadForm C₂ v₀) * (lam - lam₀)` under `C₂.PosDef`. -/
theorem mem_tangentLineRight_iff_eq_add_mul {A₂ B₂ C₂ : Matrix m m ℝ} (hC₂ : C₂.PosDef)
    {lam₀ mu₀ lam mu : ℝ} {v₀ : m → ℝ} (hv₀ : v₀ ≠ 0)
    (hker : (A₂ + lam₀ • B₂ + mu₀ • C₂) *ᵥ v₀ = 0) :
    (lam, mu) ∈ tangentLineRight A₂ B₂ C₂ v₀ ↔
      mu = mu₀ + (-quadForm B₂ v₀ / quadForm C₂ v₀) * (lam - lam₀) := by
  have hCv : quadForm C₂ v₀ ≠ 0 := by
    have hpos : 0 < v₀ ⬝ᵥ C₂ *ᵥ v₀ := by
      simpa only [star_trivial] using hC₂.dotProduct_mulVec_pos hv₀
    rw [← quadForm_apply] at hpos
    exact hpos.ne'
  exact mem_tangentLine_iff_eq_add_mul_aux hker hCv

/-- **Geometric equivalence for the right alternating subproblem**: for `(-C₁).PosDef` and
`u₀ ≠ 0`, a pair `(lam, mu)` lies on `tangentLineLeft A₁ B₁ C₁ u₀` with `v ≠ 0` in the
kernel of `A₂ + lam • B₂ + mu • C₂` iff `mu = -(quadForm A₁ u₀ + lam * quadForm B₁ u₀) /
quadForm C₁ u₀` and `(lam, v)` is a generalized eigenpair of
`(subprobRightMat A₁ C₁ A₂ C₂ u₀, subprobRightMetric B₁ C₁ B₂ C₂ u₀)`. -/
theorem mem_tangentLineLeft_and_right_kernel_iff_isPencilEigenpair
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ} (hC₁ : (-C₁).PosDef)
    {u₀ : n → ℝ} (hu₀ : u₀ ≠ 0) (lam mu : ℝ) (v : m → ℝ) :
    ((lam, mu) ∈ tangentLineLeft A₁ B₁ C₁ u₀ ∧ v ≠ 0 ∧ (A₂ + lam • B₂ + mu • C₂) *ᵥ v = 0) ↔
      (mu = -(quadForm A₁ u₀ + lam * quadForm B₁ u₀) / quadForm C₁ u₀ ∧
        IsPencilEigenpair (subprobRightMat A₁ C₁ A₂ C₂ u₀)
          (subprobRightMetric B₁ C₁ B₂ C₂ u₀) lam v) := by
  have hpos : 0 < -quadForm C₁ u₀ := by
    have hp : 0 < u₀ ⬝ᵥ (-C₁) *ᵥ u₀ := by
      simpa only [star_trivial] using hC₁.dotProduct_mulVec_pos hu₀
    simpa only [neg_mulVec, dotProduct_neg, ← quadForm_apply] using hp
  have hCu : quadForm C₁ u₀ ≠ 0 := by linarith
  have hsub : subprobRightMat A₁ C₁ A₂ C₂ u₀ - lam • subprobRightMetric B₁ C₁ B₂ C₂ u₀ =
      (-quadForm C₁ u₀) • (A₂ + lam • B₂) + (quadForm A₁ u₀ + lam * quadForm B₁ u₀) • C₂ := by
    rw [subprobRightMat_apply, subprobRightMetric_apply]
    module
  rw [mem_tangentLineLeft_iff, isPencilEigenpair_iff, eq_div_iff hCu]
  constructor
  · rintro ⟨hT, hv, hker⟩
    refine ⟨hT, hv, ?_⟩
    rw [← sub_eq_zero, ← smul_mulVec, ← sub_mulVec, hsub]
    have hcoeff : quadForm A₁ u₀ + lam * quadForm B₁ u₀ = (-quadForm C₁ u₀) * mu := by linarith
    rw [hcoeff, ← smul_smul, ← smul_add, smul_mulVec, hker, smul_zero]
  · rintro ⟨hT, hv, hpe⟩
    refine ⟨hT, hv, ?_⟩
    have hpe' : (subprobRightMat A₁ C₁ A₂ C₂ u₀ - lam • subprobRightMetric B₁ C₁ B₂ C₂ u₀) *ᵥ v =
        0 := by
      rw [sub_mulVec, smul_mulVec, sub_eq_zero]; exact hpe
    rw [hsub] at hpe'
    have hcoeff : quadForm A₁ u₀ + lam * quadForm B₁ u₀ = (-quadForm C₁ u₀) * mu := by linarith
    rw [hcoeff, ← smul_smul, ← smul_add, smul_mulVec] at hpe'
    exact (smul_eq_zero_iff_right hpos.ne').mp hpe'

/-- **Geometric equivalence for the left alternating subproblem**: symmetric counterpart of
`mem_tangentLineLeft_and_right_kernel_iff_isPencilEigenpair` under `C₂.PosDef`. -/
theorem mem_tangentLineRight_and_left_kernel_iff_isPencilEigenpair
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ} (hC₂ : C₂.PosDef)
    {v₀ : m → ℝ} (hv₀ : v₀ ≠ 0) (lam mu : ℝ) (u : n → ℝ) :
    ((lam, mu) ∈ tangentLineRight A₂ B₂ C₂ v₀ ∧ u ≠ 0 ∧ (A₁ + lam • B₁ + mu • C₁) *ᵥ u = 0) ↔
      (mu = -(quadForm A₂ v₀ + lam * quadForm B₂ v₀) / quadForm C₂ v₀ ∧
        IsPencilEigenpair (subprobLeftMat A₁ C₁ A₂ C₂ v₀)
          (subprobLeftMetric B₁ C₁ B₂ C₂ v₀) lam u) := by
  have hpos : 0 < quadForm C₂ v₀ := by
    simpa only [quadForm_apply, star_trivial] using hC₂.dotProduct_mulVec_pos hv₀
  have hsub : subprobLeftMat A₁ C₁ A₂ C₂ v₀ - lam • subprobLeftMetric B₁ C₁ B₂ C₂ v₀ =
      quadForm C₂ v₀ • (A₁ + lam • B₁) - (quadForm A₂ v₀ + lam * quadForm B₂ v₀) • C₁ := by
    rw [subprobLeftMat_apply, subprobLeftMetric_apply]
    module
  rw [mem_tangentLineRight_iff, isPencilEigenpair_iff, eq_div_iff hpos.ne']
  constructor
  · rintro ⟨hT, hu, hker⟩
    refine ⟨hT, hu, ?_⟩
    rw [← sub_eq_zero, ← smul_mulVec, ← sub_mulVec, hsub]
    have hcoeff : quadForm A₂ v₀ + lam * quadForm B₂ v₀ = -(quadForm C₂ v₀ * mu) := by linarith
    rw [hcoeff, neg_smul, sub_neg_eq_add, ← smul_smul, ← smul_add, smul_mulVec, hker, smul_zero]
  · rintro ⟨hT, hu, hpe⟩
    refine ⟨hT, hu, ?_⟩
    have hpe' : (subprobLeftMat A₁ C₁ A₂ C₂ v₀ - lam • subprobLeftMetric B₁ C₁ B₂ C₂ v₀) *ᵥ u =
        0 := by
      rw [sub_mulVec, smul_mulVec, sub_eq_zero]; exact hpe
    rw [hsub] at hpe'
    have hcoeff : quadForm A₂ v₀ + lam * quadForm B₂ v₀ = -(quadForm C₂ v₀ * mu) := by linarith
    rw [hcoeff, neg_smul, sub_neg_eq_add, ← smul_smul, ← smul_add, smul_mulVec] at hpe'
    exact (smul_eq_zero_iff_right hpos.ne').mp hpe'

/-- **Indexed equivalence for the right alternating subproblem**: under `IsRightDefinite`,
intersecting `tangentLineLeft A₁ B₁ C₁ u₀` with `eigencurveRight A₂ B₂ C₂ j`
corresponds to taking the `j`-th smallest generalized eigenvalue of the right subproblem. -/
theorem mem_tangentLineLeft_inter_eigencurveRight_iff_eigenvaluesInc
    [DecidableEq m]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂) {u₀ : n → ℝ} (hu₀ : u₀ ≠ 0)
    (j : Fin (Fintype.card m)) (lam mu : ℝ) :
    (lam, mu) ∈ tangentLineLeft A₁ B₁ C₁ u₀ ∩ eigencurveRight A₂ B₂ C₂ j ↔
      mu = -(quadForm A₁ u₀ + lam * quadForm B₁ u₀) / quadForm C₁ u₀ ∧
        (isHermitian_pencilNormalized
          (isHermitian_subprobRightMat A₁ C₁ hRD.isHermitian_A₂ hRD.isHermitian_C₂ u₀)
          (subprobRightMetric B₁ C₁ B₂ C₂ u₀) (1 : Matrix m m ℝ)).eigenvaluesInc j = lam := by
  have hpos : 0 < -quadForm C₁ u₀ := by
    have hp : 0 < u₀ ⬝ᵥ (-C₁) *ᵥ u₀ := by
      simpa only [star_trivial] using hRD.posDef_neg_C₁.dotProduct_mulVec_pos hu₀
    simpa only [neg_mulVec, dotProduct_neg, ← quadForm_apply] using hp
  have hCu : quadForm C₁ u₀ ≠ 0 := by linarith
  have hMR_herm := isHermitian_subprobRightMat A₁ C₁ hRD.isHermitian_A₂ hRD.isHermitian_C₂ u₀
  have hMD_pd : (subprobRightMetric B₁ C₁ B₂ C₂ u₀).PosDef :=
    subprobRightMetric_posDef hRD.isHermitian_B₂ hRD.isHermitian_C₂ hRD.posDef_kronecker hu₀
  have hH₂ : (A₂ + lam • B₂ + mu • C₂).IsHermitian := hRD.isHermitian_add_smul_right lam mu
  rw [Set.mem_inter_iff, mem_tangentLineLeft_iff, mem_eigencurveRight_iff_of_isHermitian hH₂,
    eq_div_iff hCu, pencilNormalized_eigenvaluesInc_eq_iff_sub_smul_eigenvaluesInc_eq_zero
      hMR_herm hMD_pd lam j]
  refine and_congr_right fun hT ↦ ?_
  have heq : subprobRightMat A₁ C₁ A₂ C₂ u₀ - lam • subprobRightMetric B₁ C₁ B₂ C₂ u₀ =
      (-quadForm C₁ u₀) • (A₂ + lam • B₂ + mu • C₂) := by
    dsimp only at hT
    have hcoeff : quadForm A₁ u₀ = (-quadForm C₁ u₀) * mu - lam * quadForm B₁ u₀ := by linarith
    rw [subprobRightMat_apply, subprobRightMetric_apply, hcoeff]
    module
  rw [IsHermitian.eigenvaluesInc_congr heq _ (hH₂.smul (IsSelfAdjoint.all (-quadForm C₁ u₀))),
    eigenvaluesInc_smul_pos_eq_zero_iff hH₂ hpos j]

/-- **Indexed equivalence for the left alternating subproblem**: symmetric counterpart of
`mem_tangentLineLeft_inter_eigencurveRight_iff_eigenvaluesInc`. -/
theorem mem_tangentLineRight_inter_eigencurveLeft_iff_eigenvaluesInc
    [DecidableEq n]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂) {v₀ : m → ℝ} (hv₀ : v₀ ≠ 0)
    (i : Fin (Fintype.card n)) (lam mu : ℝ) :
    (lam, mu) ∈ tangentLineRight A₂ B₂ C₂ v₀ ∩ eigencurveLeft A₁ B₁ C₁ i ↔
      mu = -(quadForm A₂ v₀ + lam * quadForm B₂ v₀) / quadForm C₂ v₀ ∧
        (isHermitian_pencilNormalized
          (isHermitian_subprobLeftMat A₂ C₂ hRD.isHermitian_A₁ hRD.isHermitian_C₁ v₀)
          (subprobLeftMetric B₁ C₁ B₂ C₂ v₀) (1 : Matrix n n ℝ)).eigenvaluesInc i = lam := by
  have hpos : 0 < quadForm C₂ v₀ := by
    simpa only [quadForm_apply, star_trivial] using hRD.posDef_C₂.dotProduct_mulVec_pos hv₀
  have hML_herm := isHermitian_subprobLeftMat A₂ C₂ hRD.isHermitian_A₁ hRD.isHermitian_C₁ v₀
  have hMD_pd : (subprobLeftMetric B₁ C₁ B₂ C₂ v₀).PosDef :=
    subprobLeftMetric_posDef hRD.isHermitian_B₁ hRD.isHermitian_C₁ hRD.posDef_kronecker hv₀
  have hH₁ : (A₁ + lam • B₁ + mu • C₁).IsHermitian := hRD.isHermitian_add_smul_left lam mu
  rw [Set.mem_inter_iff, mem_tangentLineRight_iff, mem_eigencurveLeft_iff_of_isHermitian hH₁,
    eq_div_iff hpos.ne', pencilNormalized_eigenvaluesInc_eq_iff_sub_smul_eigenvaluesInc_eq_zero
      hML_herm hMD_pd lam i]
  refine and_congr_right fun hT ↦ ?_
  have heq : subprobLeftMat A₁ C₁ A₂ C₂ v₀ - lam • subprobLeftMetric B₁ C₁ B₂ C₂ v₀ =
      quadForm C₂ v₀ • (A₁ + lam • B₁ + mu • C₁) := by
    dsimp only at hT
    have hcoeff : quadForm A₂ v₀ = -(quadForm C₂ v₀ * mu) - lam * quadForm B₂ v₀ := by linarith
    rw [subprobLeftMat_apply, subprobLeftMetric_apply, hcoeff]
    module
  rw [IsHermitian.eigenvaluesInc_congr heq _ (hH₁.smul (IsSelfAdjoint.all (quadForm C₂ v₀))),
    eigenvaluesInc_smul_pos_eq_zero_iff hH₁ hpos i]

end TangentLines

/-! ### 4. Eigencurve Slope Separation under Right-Definiteness (Assumption A.2) -/

section SlopeSeparation

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Under `IsRightDefinite`, for any nonzero `u` and `v`,
`0 < quadForm B₁ u / quadForm C₁ u - quadForm B₂ v / quadForm C₂ v`. -/
theorem IsRightDefinite.quadForm_div_sub_pos
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂)
    {u : n → ℝ} {v : m → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    0 < quadForm B₁ u / quadForm C₁ u - quadForm B₂ v / quadForm C₂ v := by
  have hC₁_neg : quadForm C₁ u < 0 := by
    have hp : 0 < u ⬝ᵥ (-C₁) *ᵥ u := by
      simpa only [star_trivial] using hRD.posDef_neg_C₁.dotProduct_mulVec_pos hu
    rw [neg_mulVec, dotProduct_neg, ← quadForm_apply] at hp
    linarith
  have hC₂_pos : 0 < quadForm C₂ v := by
    simpa only [quadForm_apply, star_trivial] using hRD.posDef_C₂.dotProduct_mulVec_pos hv
  have hk := hRD.kronecker_quadForm_pos hu hv
  rw [← quadForm_apply, ← quadForm_apply, ← quadForm_apply, ← quadForm_apply] at hk
  have hden : quadForm C₁ u * quadForm C₂ v < 0 := mul_neg_of_neg_of_pos hC₁_neg hC₂_pos
  have hdiff : quadForm B₁ u / quadForm C₁ u - quadForm B₂ v / quadForm C₂ v =
      (quadForm C₁ u * quadForm B₂ v - quadForm B₁ u * quadForm C₂ v) /
        (-(quadForm C₁ u * quadForm C₂ v)) := by
    rw [div_sub_div _ _ hC₁_neg.ne hC₂_pos.ne']
    ring
  rw [hdiff]
  exact div_pos hk (neg_pos.mpr hden)

/-- Absolute eigencurve slope separation under `IsRightDefinite`:
`0 < |quadForm B₁ u / quadForm C₁ u - quadForm B₂ v / quadForm C₂ v|`. -/
theorem IsRightDefinite.abs_quadForm_div_sub_pos
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂)
    {u : n → ℝ} {v : m → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    0 < |quadForm B₁ u / quadForm C₁ u - quadForm B₂ v / quadForm C₂ v| :=
  abs_pos.mpr (hRD.quadForm_div_sub_pos hu hv).ne'

/-- Under `IsRightDefinite`, any pair of differentiable left and right eigencurve
branches at `lam₀` with nonzero eigenvectors `uL lam₀` and `vR lam₀` has strictly separated
derivatives (`HasDerivAt` version). -/
theorem IsRightDefinite.abs_hasDerivAt_eigencurve_sub_eq
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂)
    {muL muR : ℝ → ℝ} {muL' muR' lam₀ : ℝ} {uL : ℝ → n → ℝ} {uL' : n → ℝ}
    {vR : ℝ → m → ℝ} {vR' : m → ℝ}
    (heqL : ∀ᶠ lam in 𝓝 lam₀, (A₁ + lam • B₁ + muL lam • C₁) *ᵥ uL lam = 0)
    (heqR : ∀ᶠ lam in 𝓝 lam₀, (A₂ + lam • B₂ + muR lam • C₂) *ᵥ vR lam = 0)
    (hmuL : HasDerivAt muL muL' lam₀) (huL : HasDerivAt uL uL' lam₀)
    (hmuR : HasDerivAt muR muR' lam₀) (hvR : HasDerivAt vR vR' lam₀)
    (hu0 : uL lam₀ ≠ 0) (hv0 : vR lam₀ ≠ 0) :
    |muL' - muR'| = |quadForm B₁ (uL lam₀) / quadForm C₁ (uL lam₀) -
        quadForm B₂ (vR lam₀) / quadForm C₂ (vR lam₀)| ∧
      0 < |muL' - muR'| := by
  have hL := eigencurve_left_hasDerivAt hRD.isHermitian_A₁ hRD.isHermitian_B₁ hRD.posDef_neg_C₁
    heqL hmuL huL hu0
  have hR := eigencurve_right_hasDerivAt hRD.isHermitian_A₂ hRD.isHermitian_B₂ hRD.posDef_C₂
    heqR hmuR hvR hv0
  have heq : |muL' - muR'| = |quadForm B₁ (uL lam₀) / quadForm C₁ (uL lam₀) -
      quadForm B₂ (vR lam₀) / quadForm C₂ (vR lam₀)| := by
    rw [hL, hR, show -quadForm B₁ (uL lam₀) / quadForm C₁ (uL lam₀) -
        -quadForm B₂ (vR lam₀) / quadForm C₂ (vR lam₀) =
      -(quadForm B₁ (uL lam₀) / quadForm C₁ (uL lam₀) -
        quadForm B₂ (vR lam₀) / quadForm C₂ (vR lam₀)) by ring, abs_neg]
  exact ⟨heq, heq ▸ hRD.abs_quadForm_div_sub_pos hu0 hv0⟩

/-- Under `IsRightDefinite`, any pair of differentiable left and right eigencurve
branches at `lam₀` with nonzero eigenvectors has strictly separated derivatives (`deriv` version).
-/
theorem IsRightDefinite.abs_deriv_eigencurve_sub_eq
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂)
    {muL muR : ℝ → ℝ} {lam₀ : ℝ} {uL : ℝ → n → ℝ} {vR : ℝ → m → ℝ}
    (heqL : ∀ᶠ lam in 𝓝 lam₀, (A₁ + lam • B₁ + muL lam • C₁) *ᵥ uL lam = 0)
    (heqR : ∀ᶠ lam in 𝓝 lam₀, (A₂ + lam • B₂ + muR lam • C₂) *ᵥ vR lam = 0)
    (hmuL : DifferentiableAt ℝ muL lam₀) (huL : DifferentiableAt ℝ uL lam₀)
    (hmuR : DifferentiableAt ℝ muR lam₀) (hvR : DifferentiableAt ℝ vR lam₀)
    (hu0 : uL lam₀ ≠ 0) (hv0 : vR lam₀ ≠ 0) :
    |deriv muL lam₀ - deriv muR lam₀| = |quadForm B₁ (uL lam₀) / quadForm C₁ (uL lam₀) -
        quadForm B₂ (vR lam₀) / quadForm C₂ (vR lam₀)| ∧
      0 < |deriv muL lam₀ - deriv muR lam₀| :=
  hRD.abs_hasDerivAt_eigencurve_sub_eq heqL heqR hmuL.hasDerivAt huL.hasDerivAt hmuR.hasDerivAt
    hvR.hasDerivAt hu0 hv0

end SlopeSeparation

end Papers.arxiv_2008_03385
