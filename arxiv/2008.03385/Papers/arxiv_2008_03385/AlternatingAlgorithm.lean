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

public import Papers.arxiv_2008_03385.FixedPoint

import PaperLib.LinearAlgebra.Matrix.Kronecker
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Alternating Algorithm Sequences, Index Preservation, and Projective Convergence

Formalization of Algorithm 1 (`main.tex:261-283`), Theorem 8 (`main.tex:399-425`), Remark 9
(`main.tex:426-428`), generalized eigenvalue continuity, and Corollary 10 (`main.tex:431-437`)
of *Solving two-parameter eigenvalue problems using an alternating method* (`arXiv:2008.03385v2`).

## Main declarations

* `IsAlternatingSeq`, `IsRightDefinite.isAlternatingSeq_iff`,
  `exists_unit_isPencilEigenpair_eigenvaluesInc`, `exists_isAlternatingSeq`: Algorithm 1
  recurrence and unconditional existence of unit-normalized alternating sequences.
* `isAlgoFixedPointAt_hasTwoParamIndex`, `isAlgoFixedPointAt_M₂_hasTwoParamIndex`,
  `isAlgoFixedPointAt_M₂_sign_hasTwoParamIndex`: Theorem 8 and Remark 9 (the `M₂ + μ M₀`
  alternating fixed-point theorem for definite `B₁, B₂`).
* `tendsto_pencilNormalized_eigenvaluesInc`, `isPencilEigenpair_of_tendsto`,
  `isAlternatingSeq_tendsto_of_projective`, `isAlternatingSeq_tendsto_of_signFlip`: continuity of
  generalized eigenvalues and Corollary 10 under projective and sign-flip convergence.
* `exists_isAlgoFixedPointAt_fin_two`: concrete non-diagonal `Fin 2` witness.

## Source correspondence

Corresponds to `arXiv:2008.03385v2` (`main.tex`):
* Algorithm 1 (`main.tex:261-283`): `IsAlternatingSeq`,
  `exists_unit_isPencilEigenpair_eigenvaluesInc`, `exists_isAlternatingSeq`.
* Theorem 8 (`main.tex:399-425`): `isAlgoFixedPointAt_hasTwoParamIndex`.
* Remark 9 (`main.tex:426-428`): `isAlgoFixedPointAt_M₂_hasTwoParamIndex`,
  `isAlgoFixedPointAt_M₂_sign_hasTwoParamIndex`.
* Corollary 10 (`main.tex:431-437`):
  `tendsto_pencilNormalized_eigenvaluesInc`, `isPencilEigenpair_of_tendsto`,
  `isAlternatingSeq_tendsto_of_projective`, `isAlternatingSeq_tendsto_of_signFlip`.

## Formalization notes

In `main.tex:436`, the proof of Corollary 10 writes "$i$-th or respectively $j$-th largest"
(and `x_k` for `X_k`), whereas Algorithm 1 (`main.tex:271, 275`) and Definition 5
(`main.tex:316`) specify the "$i$-th smallest" and "$j$-th smallest" eigenvalues; this module
consistently uses `IsHermitian.eigenvaluesInc`.
-/

@[expose] public section

namespace Papers.arxiv_2008_03385

open Filter Matrix Topology
open scoped Kronecker MatrixOrder

private lemma isHermitian_smul_real {p : Type*} {M : Matrix p p ℝ} (hM : M.IsHermitian) (c : ℝ) :
    (c • M).IsHermitian :=
  hM.smul (IsSelfAdjoint.all c)

/-! ### 3. Algorithm 1 sequences, Theorem 8, and Remark 9 (`M₂ + μ M₀`) -/

section AlgorithmAndMainTh

variable {n m : Type*}

/-- `(u, v, lam)` is an alternating subproblem sequence for index `(i, j)` when `u 0 ≠ 0` and for
every `k : ℕ`, `v (k + 1)` is a generalized eigenvector for the `j`-th smallest eigenvalue of
`(subprobRightMat ... (u k), subprobRightMetric ... (u k))` and `(lam (k + 1), u (k + 1))` is a
generalized eigenpair for the `i`-th smallest eigenvalue of
`(subprobLeftMat ... (v (k + 1)), subprobLeftMetric ... (v (k + 1)))`. -/
def IsAlternatingSeq [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (A₁ B₁ C₁ : Matrix n n ℝ) (A₂ B₂ C₂ : Matrix m m ℝ)
    (i : Fin (Fintype.card n)) (j : Fin (Fintype.card m))
    (u : ℕ → n → ℝ) (v : ℕ → m → ℝ) (lam : ℕ → ℝ) : Prop :=
  u 0 ≠ 0 ∧ ∀ k : ℕ,
    ∃ (hP₂ : (subprobRightMat A₁ C₁ A₂ C₂ (u k)).IsHermitian)
      (hP₁ : (subprobLeftMat A₁ C₁ A₂ C₂ (v (k + 1))).IsHermitian) (lamR : ℝ),
      (subprobRightMetric B₁ C₁ B₂ C₂ (u k)).PosDef ∧
      (subprobLeftMetric B₁ C₁ B₂ C₂ (v (k + 1))).PosDef ∧
      IsPencilEigenpair (subprobRightMat A₁ C₁ A₂ C₂ (u k))
        (subprobRightMetric B₁ C₁ B₂ C₂ (u k)) lamR (v (k + 1)) ∧
      (isHermitian_pencilNormalized hP₂
        (subprobRightMetric B₁ C₁ B₂ C₂ (u k)) 1).eigenvaluesInc j = lamR ∧
      IsPencilEigenpair (subprobLeftMat A₁ C₁ A₂ C₂ (v (k + 1)))
        (subprobLeftMetric B₁ C₁ B₂ C₂ (v (k + 1))) (lam (k + 1)) (u (k + 1)) ∧
      (isHermitian_pencilNormalized hP₁
        (subprobLeftMetric B₁ C₁ B₂ C₂ (v (k + 1))) 1).eigenvaluesInc i = lam (k + 1)

/-- Unfolded definition of `IsAlternatingSeq`. -/
theorem isAlternatingSeq_def [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (A₁ B₁ C₁ : Matrix n n ℝ) (A₂ B₂ C₂ : Matrix m m ℝ)
    (i : Fin (Fintype.card n)) (j : Fin (Fintype.card m))
    (u : ℕ → n → ℝ) (v : ℕ → m → ℝ) (lam : ℕ → ℝ) :
    IsAlternatingSeq A₁ B₁ C₁ A₂ B₂ C₂ i j u v lam = (u 0 ≠ 0 ∧ ∀ k : ℕ,
      ∃ (hP₂ : (subprobRightMat A₁ C₁ A₂ C₂ (u k)).IsHermitian)
        (hP₁ : (subprobLeftMat A₁ C₁ A₂ C₂ (v (k + 1))).IsHermitian) (lamR : ℝ),
        (subprobRightMetric B₁ C₁ B₂ C₂ (u k)).PosDef ∧
        (subprobLeftMetric B₁ C₁ B₂ C₂ (v (k + 1))).PosDef ∧
        IsPencilEigenpair (subprobRightMat A₁ C₁ A₂ C₂ (u k)) (subprobRightMetric B₁ C₁ B₂ C₂
          (u k)) lamR (v (k + 1)) ∧ (isHermitian_pencilNormalized hP₂ (subprobRightMetric B₁ C₁
          B₂ C₂ (u k)) 1).eigenvaluesInc j = lamR ∧ IsPencilEigenpair (subprobLeftMat A₁ C₁ A₂ C₂
          (v (k + 1))) (subprobLeftMetric B₁ C₁ B₂ C₂ (v (k + 1))) (lam (k + 1)) (u (k + 1)) ∧
        (isHermitian_pencilNormalized hP₁ (subprobLeftMetric B₁ C₁ B₂ C₂ (v (k + 1)))
          1).eigenvaluesInc i = lam (k + 1)) := rfl

/-- Characterization of `IsAlternatingSeq`. -/
@[grind =]
theorem isAlternatingSeq_iff [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    {i : Fin (Fintype.card n)} {j : Fin (Fintype.card m)}
    {u : ℕ → n → ℝ} {v : ℕ → m → ℝ} {lam : ℕ → ℝ} :
    IsAlternatingSeq A₁ B₁ C₁ A₂ B₂ C₂ i j u v lam ↔ (u 0 ≠ 0 ∧ ∀ k : ℕ,
      ∃ (hP₂ : (subprobRightMat A₁ C₁ A₂ C₂ (u k)).IsHermitian)
        (hP₁ : (subprobLeftMat A₁ C₁ A₂ C₂ (v (k + 1))).IsHermitian) (lamR : ℝ),
        (subprobRightMetric B₁ C₁ B₂ C₂ (u k)).PosDef ∧
        (subprobLeftMetric B₁ C₁ B₂ C₂ (v (k + 1))).PosDef ∧
        IsPencilEigenpair (subprobRightMat A₁ C₁ A₂ C₂ (u k)) (subprobRightMetric B₁ C₁ B₂ C₂
          (u k)) lamR (v (k + 1)) ∧ (isHermitian_pencilNormalized hP₂ (subprobRightMetric B₁ C₁
          B₂ C₂ (u k)) 1).eigenvaluesInc j = lamR ∧ IsPencilEigenpair (subprobLeftMat A₁ C₁ A₂ C₂
          (v (k + 1))) (subprobLeftMetric B₁ C₁ B₂ C₂ (v (k + 1))) (lam (k + 1)) (u (k + 1)) ∧
        (isHermitian_pencilNormalized hP₁ (subprobLeftMetric B₁ C₁ B₂ C₂ (v (k + 1)))
          1).eigenvaluesInc i = lam (k + 1)) := Iff.rfl

/-- Simplification of `IsAlternatingSeq` under `IsRightDefinite`. -/
theorem IsRightDefinite.isAlternatingSeq_iff
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂)
    {i : Fin (Fintype.card n)} {j : Fin (Fintype.card m)}
    {u : ℕ → n → ℝ} {v : ℕ → m → ℝ} {lam : ℕ → ℝ} :
    IsAlternatingSeq A₁ B₁ C₁ A₂ B₂ C₂ i j u v lam ↔
      u 0 ≠ 0 ∧ ∀ k : ℕ,
        (∃ lamR : ℝ,
          IsPencilEigenpair (subprobRightMat A₁ C₁ A₂ C₂ (u k))
            (subprobRightMetric B₁ C₁ B₂ C₂ (u k)) lamR (v (k + 1)) ∧
          (isHermitian_pencilNormalized
            (isHermitian_subprobRightMat A₁ C₁ hRD.isHermitian_A₂ hRD.isHermitian_C₂ (u k))
            (subprobRightMetric B₁ C₁ B₂ C₂ (u k)) 1).eigenvaluesInc j = lamR) ∧
        IsPencilEigenpair (subprobLeftMat A₁ C₁ A₂ C₂ (v (k + 1)))
          (subprobLeftMetric B₁ C₁ B₂ C₂ (v (k + 1))) (lam (k + 1)) (u (k + 1)) ∧
        (isHermitian_pencilNormalized
          (isHermitian_subprobLeftMat A₂ C₂ hRD.isHermitian_A₁ hRD.isHermitian_C₁ (v (k + 1)))
          (subprobLeftMetric B₁ C₁ B₂ C₂ (v (k + 1))) 1).eigenvaluesInc i = lam (k + 1) := by
  constructor
  · rintro ⟨hu₀, hstep⟩
    refine ⟨hu₀, fun k ↦ ?_⟩
    obtain ⟨_, _, lamR, _, _, hR_pair, hR_idx, hL_pair, hL_idx⟩ := hstep k
    exact ⟨⟨lamR, hR_pair, by simpa only [IsHermitian.eigenvaluesInc_congr rfl] using hR_idx⟩,
      hL_pair, by simpa only [IsHermitian.eigenvaluesInc_congr rfl] using hL_idx⟩
  · rintro ⟨hu₀, hstep⟩
    have hu_ne : ∀ k : ℕ, u k ≠ 0 := fun k ↦ by
      induction k with | zero => exact hu₀ | succ k _ => exact (hstep k).2.1.ne_zero
    refine ⟨hu₀, fun k ↦ ?_⟩
    obtain ⟨⟨lamR, hR_pair, hR_idx⟩, hL_pair, hL_idx⟩ := hstep k
    exact ⟨isHermitian_subprobRightMat A₁ C₁ hRD.isHermitian_A₂ hRD.isHermitian_C₂ (u k),
      isHermitian_subprobLeftMat A₂ C₂ hRD.isHermitian_A₁ hRD.isHermitian_C₁ (v (k + 1)), lamR,
      subprobRightMetric_posDef hRD.isHermitian_B₂ hRD.isHermitian_C₂ hRD.posDef_kronecker
        (hu_ne k),
      subprobLeftMetric_posDef hRD.isHermitian_B₁ hRD.isHermitian_C₁ hRD.posDef_kronecker
        hR_pair.ne_zero,
      hR_pair, hR_idx, hL_pair, hL_idx⟩

/-- For every symmetric matrix pencil `(P, Q)` with `Q.PosDef` and every index `k`, there exists a
Euclidean unit generalized eigenvector `w` (`w ⬝ᵥ w = 1`) for the `k`-th smallest generalized
eigenvalue of `(P, Q)`. -/
theorem exists_unit_isPencilEigenpair_eigenvaluesInc
    {p : Type*} [Fintype p] [DecidableEq p]
    {P Q : Matrix p p ℝ} (hP : P.IsHermitian) (hQ : Q.PosDef) (k : Fin (Fintype.card p)) :
    ∃ w : p → ℝ, w ≠ 0 ∧ w ⬝ᵥ w = 1 ∧
      IsPencilEigenpair P Q
        ((isHermitian_pencilNormalized hP Q (1 : Matrix p p ℝ)).eigenvaluesInc k) w := by
  let H := pencilNormalized P Q (1 : Matrix p p ℝ)
  let hH := isHermitian_pencilNormalized hP Q (1 : Matrix p p ℝ)
  let e : Fin (Fintype.card p) ≃ p := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card p))
  let x : p → ℝ := ⇑(hH.eigenvectorBasis (e k.rev))
  have hx0 : x ≠ 0 := fun h0 ↦ hH.eigenvectorBasis.orthonormal.ne_zero (e k.rev)
    (WithLp.ofLp_injective 2 (by simpa [x] using h0))
  have hx_eig : H *ᵥ x = hH.eigenvaluesInc k • x := by
    have hr : hH.eigenvalues (e k.rev) = hH.eigenvaluesInc k := by
      rw [hH.eigenvalues_apply_equivOfCardEq, ← IsHermitian.eigenvaluesInc_def]
    simpa only [H, x, hr] using hH.mulVec_eigenvectorBasis (e k.rev)
  let y : p → ℝ := (CFC.sqrt Q)⁻¹ *ᵥ x
  have hSy : CFC.sqrt Q *ᵥ y = x := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hQ.posDef_cfcSqrt.2, one_mulVec]
  have hy_pair : IsPencilEigenpair P Q (hH.eigenvaluesInc k) y := by
    rw [isPencilEigenpair_iff_pencilNormalized P hQ, hSy, isPencilEigenpair_iff, one_mulVec]
    exact ⟨hx0, hx_eig⟩
  have hy_pos : 0 < y ⬝ᵥ y := by
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hy_pair.ne_zero
    exact Finset.sum_pos' (fun b _ ↦ mul_self_nonneg (y b))
      ⟨a, Finset.mem_univ a, mul_self_pos.mpr ha⟩
  let c := (Real.sqrt (y ⬝ᵥ y))⁻¹; let w := c • y
  have hw_norm : w ⬝ᵥ w = 1 := by
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      show c * (c * (y ⬝ᵥ y)) = c ^ 2 * (y ⬝ᵥ y) by ring,
      show c ^ 2 = (y ⬝ᵥ y)⁻¹ by dsimp only [c]; rw [inv_pow, Real.sq_sqrt hy_pos.le],
      inv_mul_cancel₀ hy_pos.ne']
  have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_norm
  exact ⟨w, hw0, hw_norm, isPencilEigenpair_iff.mpr
    ⟨hw0, by dsimp only [w]; rw [mulVec_smul, mulVec_smul, hy_pair.mulVec_eq, smul_comm]⟩⟩

private noncomputable def altStep [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂)
    (i : Fin (Fintype.card n)) (j : Fin (Fintype.card m))
    (u₀ : {x : n → ℝ // x ≠ 0}) :
    {s : {x : n → ℝ // x ≠ 0} × (m → ℝ) × ℝ //
      s.1.1 ⬝ᵥ s.1.1 = 1 ∧ s.2.1 ⬝ᵥ s.2.1 = 1 ∧
      (∃ lamR : ℝ,
        IsPencilEigenpair (subprobRightMat A₁ C₁ A₂ C₂ u₀.1)
          (subprobRightMetric B₁ C₁ B₂ C₂ u₀.1) lamR s.2.1 ∧
        (isHermitian_pencilNormalized
          (isHermitian_subprobRightMat A₁ C₁ hRD.isHermitian_A₂ hRD.isHermitian_C₂ u₀.1)
          (subprobRightMetric B₁ C₁ B₂ C₂ u₀.1) 1).eigenvaluesInc j = lamR) ∧
      IsPencilEigenpair (subprobLeftMat A₁ C₁ A₂ C₂ s.2.1)
        (subprobLeftMetric B₁ C₁ B₂ C₂ s.2.1) s.2.2 s.1.1 ∧
      (isHermitian_pencilNormalized
        (isHermitian_subprobLeftMat A₂ C₂ hRD.isHermitian_A₁ hRD.isHermitian_C₁ s.2.1)
        (subprobLeftMetric B₁ C₁ B₂ C₂ s.2.1) 1).eigenvaluesInc i = s.2.2} := by
  classical
  let exR := exists_unit_isPencilEigenpair_eigenvaluesInc
    (isHermitian_subprobRightMat A₁ C₁ hRD.isHermitian_A₂ hRD.isHermitian_C₂ u₀.1)
    (subprobRightMetric_posDef hRD.isHermitian_B₂ hRD.isHermitian_C₂ hRD.posDef_kronecker u₀.2) j
  let vk := Classical.choose exR; have hvk := Classical.choose_spec exR
  have hP₁ := isHermitian_subprobLeftMat A₂ C₂ hRD.isHermitian_A₁ hRD.isHermitian_C₁ vk
  let exL := exists_unit_isPencilEigenpair_eigenvaluesInc hP₁
    (subprobLeftMetric_posDef hRD.isHermitian_B₁ hRD.isHermitian_C₁ hRD.posDef_kronecker hvk.1) i
  let uk := Classical.choose exL; have huk := Classical.choose_spec exL
  let lamk := (isHermitian_pencilNormalized hP₁
    (subprobLeftMetric B₁ C₁ B₂ C₂ vk) (1 : Matrix n n ℝ)).eigenvaluesInc i
  exact ⟨(⟨uk, huk.1⟩, vk, lamk), huk.2.1, hvk.2.1, ⟨_, hvk.2.2, rfl⟩, huk.2.2, rfl⟩

/-- **Existence of alternating subproblem sequences**: under `IsRightDefinite`, for any nonzero
`u₀` and index `(i, j)`, there exists an alternating sequence `(u, v, lam)` starting at `u 0 = u₀`
with Euclidean unit iterates `u (k + 1) ⬝ᵥ u (k + 1) = 1` and `v (k + 1) ⬝ᵥ v (k + 1) = 1`. -/
theorem exists_isAlternatingSeq
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂)
    (i : Fin (Fintype.card n)) (j : Fin (Fintype.card m))
    {u₀ : n → ℝ} (hu₀ : u₀ ≠ 0) :
    ∃ (u : ℕ → n → ℝ) (v : ℕ → m → ℝ) (lam : ℕ → ℝ),
      u 0 = u₀ ∧
      (∀ k : ℕ, u (k + 1) ⬝ᵥ u (k + 1) = 1 ∧ v (k + 1) ⬝ᵥ v (k + 1) = 1) ∧
      IsAlternatingSeq A₁ B₁ C₁ A₂ B₂ C₂ i j u v lam := by
  let seq : ℕ → {x : n → ℝ // x ≠ 0} × (m → ℝ) × ℝ :=
    Nat.rec (⟨u₀, hu₀⟩, 0, 0) (fun _ prev ↦ (altStep hRD i j prev.1).1)
  exact ⟨fun k ↦ (seq k).1.1, fun k ↦ (seq k).2.1, fun k ↦ (seq k).2.2, rfl,
    fun k ↦ ⟨(altStep hRD i j (seq k).1).2.1, (altStep hRD i j (seq k).1).2.2.1⟩,
    (hRD.isAlternatingSeq_iff).mpr ⟨hu₀, fun k ↦ (altStep hRD i j (seq k).1).2.2.2⟩⟩

private lemma pencilNormalized_eigenvaluesInc_eq_implies_scaled_zero
    {p : Type*} [Fintype p] [DecidableEq p] {P Q M : Matrix p p ℝ}
    (hP : P.IsHermitian) (hQ : Q.PosDef) (hM : M.IsHermitian) {lam c : ℝ} (hc : 0 < c)
    {k : Fin (Fintype.card p)}
    (hidx : (isHermitian_pencilNormalized hP Q (1 : Matrix p p ℝ)).eigenvaluesInc k = lam)
    (heq : P - lam • Q = c • M) :
    hM.eigenvaluesInc k = 0 := by
  have hshift := (eigenvaluesInc_sub_smul_add_smul_one_eq_iff_pencilNormalized_eigenvaluesInc_eq
    hP hQ lam k).mpr hidx
  have hzero : (hP.sub (hQ.isHermitian.smul (IsSelfAdjoint.all lam))).eigenvaluesInc k = 0 := by
    rw [eigenvaluesInc_add_smul_one (hP.sub (hQ.isHermitian.smul (IsSelfAdjoint.all lam)))]
      at hshift
    linarith
  rw [IsHermitian.eigenvaluesInc_congr heq _ (hM.smul (IsSelfAdjoint.all c))] at hzero
  exact (eigenvaluesInc_smul_pos_eq_zero_iff hM hc k).mp hzero

/-- **Index preservation at alternating fixed points**: under `IsRightDefinite`, any fixed point
`(u, v, lam, mu)` satisfying `IsAlgoFixedPointAt A₁ B₁ C₁ A₂ B₂ C₂ i j u v lam mu` yields the
two-parameter eigenvalue `(lam, mu)` of index `(i, j)` (`HasTwoParamIndex`), with two-parameter
eigenpair `(lam, mu, u, v)` and rank-one tensor eigenpair `(vecMulVec u v, lam)` for
`M₁ + lam • M₀`. -/
theorem isAlgoFixedPointAt_hasTwoParamIndex
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂)
    {i : Fin (Fintype.card n)} {j : Fin (Fintype.card m)}
    {u : n → ℝ} {v : m → ℝ} {lam mu : ℝ}
    (hFP : IsAlgoFixedPointAt A₁ B₁ C₁ A₂ B₂ C₂ i j u v lam mu) :
    HasTwoParamIndex A₁ B₁ C₁ A₂ B₂ C₂ i j lam mu ∧
      IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam mu u v ∧
      (vecMulVec u v ≠ 0 ∧
        twoParamM₁ A₁ C₁ A₂ C₂ (vecMulVec u v) +
          lam • twoParamM₀ B₁ C₁ B₂ C₂ (vecMulVec u v) = 0) := by
  obtain ⟨⟨lamR, hR_pair, hR_idx⟩, hL_pair, hL_idx, hmu⟩ :=
    (hRD.isAlgoFixedPointAt_iff).mp hFP
  obtain ⟨hlam_eq, -, hmu_eq, hM₁, hPair⟩ :=
    fixed_point_eigenvalues_eq_and_isTwoParamEigenpair hRD hL_pair hR_pair
  rw [← hmu] at hPair
  have hu := hL_pair.ne_zero; have hv := hR_pair.ne_zero
  have hc₂_pos : 0 < quadForm C₂ v := by rw [quadForm_apply]; exact hRD.C₂_dotProduct_mulVec_pos hv
  have hnegc₁_pos : 0 < -quadForm C₁ u := by
    rw [quadForm_apply, ← dotProduct_neg, ← neg_mulVec]; exact hRD.neg_C₁_dotProduct_mulVec_pos hu
  have hleft_eq : subprobLeftMat A₁ C₁ A₂ C₂ v - lam • subprobLeftMetric B₁ C₁ B₂ C₂ v =
      quadForm C₂ v • (A₁ + lam • B₁ + mu • C₁) := by
    have hcoeff : quadForm A₂ v + lam * quadForm B₂ v = -(mu * quadForm C₂ v) := by
      rw [hmu, neg_div, neg_mul, neg_neg, div_mul_cancel₀ _ hc₂_pos.ne']
    ext a b; simp only [subprobLeftMat_apply, subprobLeftMetric_apply, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linarith [congrArg (fun t ↦ t * C₁ a b) hcoeff]
  have hright_eq : subprobRightMat A₁ C₁ A₂ C₂ u - lam • subprobRightMetric B₁ C₁ B₂ C₂ u =
      (-quadForm C₁ u) • (A₂ + lam • B₂ + mu • C₂) := by
    have hc₁_ne : quadForm C₁ u ≠ 0 := by linarith
    have hcoeff : quadForm A₁ u + lam * quadForm B₁ u = -(mu * quadForm C₁ u) := by
      rw [hmu, hmu_eq, neg_div, neg_mul, neg_neg, div_mul_cancel₀ _ hc₁_ne]
    ext a b; simp only [subprobRightMat_apply, subprobRightMetric_apply, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linarith [congrArg (fun t ↦ t * C₂ a b) hcoeff]
  refine ⟨(hRD.hasTwoParamIndex_iff).mpr
    ⟨pencilNormalized_eigenvaluesInc_eq_implies_scaled_zero
        (isHermitian_subprobLeftMat A₂ C₂ hRD.isHermitian_A₁ hRD.isHermitian_C₁ v)
        (subprobLeftMetric_posDef hRD.isHermitian_B₁ hRD.isHermitian_C₁ hRD.posDef_kronecker hv)
        (hRD.isHermitian_add_smul_left lam mu) hc₂_pos hL_idx hleft_eq,
      pencilNormalized_eigenvaluesInc_eq_implies_scaled_zero
        (isHermitian_subprobRightMat A₁ C₁ hRD.isHermitian_A₂ hRD.isHermitian_C₂ u)
        (subprobRightMetric_posDef hRD.isHermitian_B₂ hRD.isHermitian_C₂ hRD.posDef_kronecker hu)
        (hRD.isHermitian_add_smul_right lam mu) hnegc₁_pos (hlam_eq.symm ▸ hR_idx) hright_eq⟩,
    hPair, hM₁⟩

private lemma kronecker_swap_B_C_sign (s₁ s₂ : ℝ) (hs₁ : s₁ = 1 ∨ s₁ = -1)
    (hs₂ : s₂ = 1 ∨ s₂ = -1) (B₁ C₁ : Matrix n n ℝ) (B₂ C₂ : Matrix m m ℝ) :
    (s₁ • B₁) ⊗ₖ ((-s₁) • C₂) - ((-s₂) • C₁) ⊗ₖ (s₂ • B₂) = C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂ := by
  have hs₁_sq : s₁ * s₁ = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
  have hs₂_sq : s₂ * s₂ = 1 := by rcases hs₂ with rfl | rfl <;> norm_num
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.sub_apply, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination (C₁ i₁ j₁ * B₂ i₂ j₂) * hs₂_sq - (B₁ i₁ j₁ * C₂ i₂ j₂) * hs₁_sq

private lemma isHermitian_of_smul_sign_posDef {p : Type*} {s : ℝ} (hs : s = 1 ∨ s = -1)
    {M : Matrix p p ℝ} (hM : (s • M).PosDef) : M.IsHermitian := by
  rcases hs with rfl | rfl
  · simpa only [one_smul] using hM.isHermitian
  · simpa only [neg_one_smul, neg_neg] using hM.isHermitian.neg

private lemma eigenvaluesInc_smul_sign_eq_zero_iff {p : Type*} [Fintype p] [DecidableEq p]
    {M : Matrix p p ℝ} (hM : M.IsHermitian) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hMs : (s • M).IsHermitian) (k : Fin (Fintype.card p)) :
    hMs.eigenvaluesInc k = 0 ↔ hM.eigenvaluesInc (if s = 1 then k else k.rev) = 0 := by
  rcases hs with rfl | rfl
  · simp only [↓reduceIte]; rw [IsHermitian.eigenvaluesInc_congr (one_smul ℝ M) hMs hM]
  · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]
    rw [IsHermitian.eigenvaluesInc_congr (neg_one_smul ℝ M) hMs hM.neg,
      hM.eigenvaluesInc_neg k, neg_eq_zero]

/-- **Parameter-swapped `M₂ + μ M₀` fixed points for signed definite `(B₁, B₂)`**: given signs
`s₁, s₂ ∈ {1, -1}` with `((-s₁) • B₁).PosDef` and `(s₂ • B₂).PosDef` (together with
`(C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂).PosDef`), a fixed point of the `M₂ + μ M₀` subproblems yields a
two-parameter eigenpair `(lam, mu, u, v)` of index `(if s₁ = 1 then i else i.rev, if s₂ = 1
then j else j.rev)` solving `M₂(u ⊗ v) + mu • M₀(u ⊗ v) = 0`. -/
theorem isAlgoFixedPointAt_M₂_sign_hasTwoParamIndex
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hA₁ : A₁.IsHermitian) (hC₁ : C₁.IsHermitian)
    (hA₂ : A₂.IsHermitian) (hC₂ : C₂.IsHermitian)
    {s₁ s₂ : ℝ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    (hB₁ : ((-s₁) • B₁).PosDef) (hB₂ : (s₂ • B₂).PosDef)
    (hK : (C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂).PosDef)
    {i : Fin (Fintype.card n)} {j : Fin (Fintype.card m)}
    {u : n → ℝ} {v : m → ℝ} {lam mu : ℝ}
    (hFP : IsAlgoFixedPointAt (s₁ • A₁) ((-s₂) • C₁) (s₁ • B₁)
      (s₂ • A₂) ((-s₁) • C₂) (s₂ • B₂) i j u v (-s₁ * s₂ * mu) lam) :
    HasTwoParamIndex A₁ B₁ C₁ A₂ B₂ C₂
        (if s₁ = 1 then i else i.rev) (if s₂ = 1 then j else j.rev) lam mu ∧
      IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam mu u v ∧
      (vecMulVec u v ≠ 0 ∧
        twoParamM₂ B₁ A₁ B₂ A₂ (vecMulVec u v) +
          mu • twoParamM₀ B₁ C₁ B₂ C₂ (vecMulVec u v) = 0) := by
  have hs₁_sq : s₁ * s₁ = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
  have hs₂_sq : s₂ * s₂ = 1 := by rcases hs₂ with rfl | rfl <;> norm_num
  have hRD' : IsRightDefinite (s₁ • A₁) ((-s₂) • C₁) (s₁ • B₁)
      (s₂ • A₂) ((-s₁) • C₂) (s₂ • B₂) :=
    ⟨isHermitian_smul_real hA₁ s₁, isHermitian_smul_real hC₁ (-s₂),
      isHermitian_smul_real hA₂ s₂, isHermitian_smul_real hC₂ (-s₁),
      by simpa only [← neg_smul] using hB₁, hB₂,
      by rwa [kronecker_swap_B_C_sign s₁ s₂ hs₁ hs₂]⟩
  obtain ⟨hIdx', hPair', hM'⟩ := isAlgoFixedPointAt_hasTwoParamIndex hRD' hFP
  have hL_eq : s₁ • A₁ + (-s₁ * s₂ * mu) • ((-s₂) • C₁) + lam • (s₁ • B₁) =
      s₁ • (A₁ + lam • B₁ + mu • C₁) := by
    ext a b; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (s₁ * mu * C₁ a b) * hs₂_sq
  have hR_eq : s₂ • A₂ + (-s₁ * s₂ * mu) • ((-s₁) • C₂) + lam • (s₂ • B₂) =
      s₂ • (A₂ + lam • B₂ + mu • C₂) := by
    ext a b; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (s₂ * mu * C₂ a b) * hs₁_sq
  have hPair : IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam mu u v := by
    rw [isTwoParamEigenpair_real_iff] at hPair' ⊢
    rcases hPair' with ⟨hu, hv, h1, h2⟩
    rw [hL_eq, smul_mulVec] at h1; rw [hR_eq, smul_mulVec] at h2
    have hs₁_ne : s₁ ≠ 0 := by rcases hs₁ with rfl | rfl <;> norm_num
    have hs₂_ne : s₂ ≠ 0 := by rcases hs₂ with rfl | rfl <;> norm_num
    exact ⟨hu, hv, (smul_eq_zero_iff_right hs₁_ne).mp h1,
      (smul_eq_zero_iff_right hs₂_ne).mp h2⟩
  have hB₁_herm := isHermitian_of_smul_sign_posDef (by rcases hs₁ with rfl | rfl <;> simp) hB₁
  have hB₂_herm := isHermitian_of_smul_sign_posDef hs₂ hB₂
  have h₁ : (A₁ + lam • B₁ + mu • C₁).IsHermitian :=
    (hA₁.add (isHermitian_smul_real hB₁_herm lam)).add (isHermitian_smul_real hC₁ mu)
  have h₂ : (A₂ + lam • B₂ + mu • C₂).IsHermitian :=
    (hA₂.add (isHermitian_smul_real hB₂_herm lam)).add (isHermitian_smul_real hC₂ mu)
  rw [hasTwoParamIndex_iff] at hIdx'
  obtain ⟨h₁', h₂', hi', hj'⟩ := hIdx'
  have h₁s : (s₁ • (A₁ + lam • B₁ + mu • C₁)).IsHermitian := hL_eq ▸ h₁'
  have h₂s : (s₂ • (A₂ + lam • B₂ + mu • C₂)).IsHermitian := hR_eq ▸ h₂'
  rw [IsHermitian.eigenvaluesInc_congr hL_eq h₁' h₁s] at hi'
  rw [IsHermitian.eigenvaluesInc_congr hR_eq h₂' h₂s] at hj'
  have hIdx : HasTwoParamIndex A₁ B₁ C₁ A₂ B₂ C₂
      (if s₁ = 1 then i else i.rev) (if s₂ = 1 then j else j.rev) lam mu := by
    rw [hasTwoParamIndex_iff_of_isHermitian h₁ h₂]
    exact ⟨(eigenvaluesInc_smul_sign_eq_zero_iff h₁ hs₁ h₁s i).mp hi',
      (eigenvaluesInc_smul_sign_eq_zero_iff h₂ hs₂ h₂s j).mp hj'⟩
  exact ⟨hIdx, hPair, hM'.1, (isTwoParamEigenpair_implies_twoParamM₁_twoParamM₂ hPair).2⟩

/-- **Parameter-swapped `M₂ + μ M₀` fixed points for `(-B₁, B₂)`**: when `-B₁`, `B₂`, and
`C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂` are positive definite, a fixed point `(u, v, -mu, lam)` of the
parameter-swapped problem `(A₁, -C₁, B₁), (A₂, -C₂, B₂)` corresponds to `M₂ + mu • M₀ = 0`,
yielding `HasTwoParamIndex A₁ B₁ C₁ A₂ B₂ C₂ i j lam mu` and
`IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam mu u v`. -/
theorem isAlgoFixedPointAt_M₂_hasTwoParamIndex
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hA₁ : A₁.IsHermitian) (hC₁ : C₁.IsHermitian)
    (hA₂ : A₂.IsHermitian) (hC₂ : C₂.IsHermitian)
    (hB₁ : (-B₁).PosDef) (hB₂ : B₂.PosDef) (hK : (C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂).PosDef)
    {i : Fin (Fintype.card n)} {j : Fin (Fintype.card m)}
    {u : n → ℝ} {v : m → ℝ} {lam mu : ℝ}
    (hFP : IsAlgoFixedPointAt A₁ (-C₁) B₁ A₂ (-C₂) B₂ i j u v (-mu) lam) :
    HasTwoParamIndex A₁ B₁ C₁ A₂ B₂ C₂ i j lam mu ∧
      IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam mu u v ∧
      (vecMulVec u v ≠ 0 ∧
        twoParamM₂ B₁ A₁ B₂ A₂ (vecMulVec u v) +
          mu • twoParamM₀ B₁ C₁ B₂ C₂ (vecMulVec u v) = 0) := by
  have hres := isAlgoFixedPointAt_M₂_sign_hasTwoParamIndex hA₁ hC₁ hA₂ hC₂
    (Or.inl rfl) (Or.inl rfl) (by simpa only [neg_one_smul] using hB₁)
    (by simpa only [one_smul] using hB₂) hK
    (by simpa only [one_smul, neg_one_smul, neg_mul, one_mul] using hFP)
  simpa only [↓reduceIte] using hres

end AlgorithmAndMainTh

/-! ### 4. Continuity of generalized eigenvalues and Corollary 10 -/

section ContinuityAndCorollary

variable {n m : Type*}

private lemma inv_cfcSqrt_symm_unit_mul {p : Type*} [Fintype p] [DecidableEq p]
    {Q : Matrix p p ℝ} (hQ : Q.PosDef) :
    IsUnit ((CFC.sqrt Q)⁻¹).det ∧ ((CFC.sqrt Q)⁻¹)ᵀ = (CFC.sqrt Q)⁻¹ ∧
      ((CFC.sqrt Q)⁻¹)ᵀ * Q * (CFC.sqrt Q)⁻¹ = 1 := by
  have hS_det := hQ.posDef_cfcSqrt.2
  have hU_symm : ((CFC.sqrt Q)⁻¹)ᵀ = (CFC.sqrt Q)⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Q)).isHermitian.inv.eq
  refine ⟨isUnit_nonsing_inv_det _ hS_det, hU_symm, ?_⟩
  rw [hU_symm]
  calc (CFC.sqrt Q)⁻¹ * Q * (CFC.sqrt Q)⁻¹
      = (CFC.sqrt Q)⁻¹ * (CFC.sqrt Q * CFC.sqrt Q) * (CFC.sqrt Q)⁻¹ := by
        rw [CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg]
    _ = ((CFC.sqrt Q)⁻¹ * CFC.sqrt Q) * (CFC.sqrt Q * (CFC.sqrt Q)⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [nonsing_inv_mul _ hS_det, mul_nonsing_inv _ hS_det, Matrix.mul_one]

private lemma tendsto_eigenvaluesInc_of_tendsto {p : Type*} [Fintype p] [DecidableEq p]
    {M : ℕ → Matrix p p ℝ} {M₀ : Matrix p p ℝ} (hM_tend : Tendsto M atTop (𝓝 M₀))
    (hM : ∀ k, (M k).IsHermitian) (hM₀ : M₀.IsHermitian) (i : Fin (Fintype.card p)) :
    Tendsto (fun k ↦ (hM k).eigenvaluesInc i) atTop (𝓝 (hM₀.eigenvaluesInc i)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let δ := ε / (Fintype.card p + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hentry : ∀ᶠ k in atTop, ∀ a b : p, ‖M k a b - M₀ a b‖ ≤ δ := by
    rw [eventually_all]; intro a; rw [eventually_all]; intro b
    have hab := ((continuous_apply_apply a b).tendsto M₀).comp hM_tend
    filter_upwards [(Metric.tendsto_nhds.mp hab) δ hδ] with k hk
    rw [Real.norm_eq_abs]; rw [Real.dist_eq] at hk; exact hk.le
  filter_upwards [hentry] with k hk
  have hweyl := (hM k).abs_eigenvalues₀_sub_le_of_entry_le hM₀ hk i.rev
  rw [← IsHermitian.eigenvaluesInc_def, ← IsHermitian.eigenvaluesInc_def] at hweyl
  rw [Real.dist_eq]
  exact hweyl.trans_lt (by
    dsimp only [δ]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith)

private lemma tendsto_transpose_mul_mul_sub {p : Type*} [Fintype p]
    (R : Matrix p p ℝ) {P Q : ℕ → Matrix p p ℝ} {P₀ Q₀ : Matrix p p ℝ}
    (hP : Tendsto P atTop (𝓝 P₀)) (hQ : Tendsto Q atTop (𝓝 Q₀)) (t : ℝ) :
    Tendsto (fun k ↦ Rᵀ * (P k - t • Q k) * R) atTop (𝓝 (Rᵀ * (P₀ - t • Q₀) * R)) :=
  (tendsto_const_nhds.mul (hP.sub (hQ.const_smul t))).mul tendsto_const_nhds

/-- **Continuity of generalized eigenvalues**: if `P k → P₀` and `Q k → Q₀` with
`(P k).IsHermitian`, `(Q k).PosDef`, `P₀.IsHermitian`, and `Q₀.PosDef`, then the `i`-th smallest
generalized eigenvalue `(isHermitian_pencilNormalized (hP k) (Q k) 1).eigenvaluesInc i` converges
to `(isHermitian_pencilNormalized hP₀ Q₀ 1).eigenvaluesInc i`. -/
theorem tendsto_pencilNormalized_eigenvaluesInc
    [Fintype n] [DecidableEq n]
    {P Q : ℕ → Matrix n n ℝ} {P₀ Q₀ : Matrix n n ℝ}
    (hP_tend : Tendsto P atTop (𝓝 P₀)) (hQ_tend : Tendsto Q atTop (𝓝 Q₀))
    (hP : ∀ k, (P k).IsHermitian) (hQ : ∀ k, (Q k).PosDef)
    (hP₀ : P₀.IsHermitian) (hQ₀ : Q₀.PosDef) (i : Fin (Fintype.card n)) :
    Tendsto (fun k ↦
        (isHermitian_pencilNormalized (hP k) (Q k) (1 : Matrix n n ℝ)).eigenvaluesInc i)
      atTop
      (𝓝 ((isHermitian_pencilNormalized hP₀ Q₀ (1 : Matrix n n ℝ)).eigenvaluesInc i)) := by
  let R := (CFC.sqrt Q₀)⁻¹
  obtain ⟨hR_det, hR_symm, hRQ₀R⟩ := inv_cfcSqrt_symm_unit_mul hQ₀
  let A₀ := pencilNormalized P₀ Q₀ (1 : Matrix n n ℝ)
  have hA₀ := isHermitian_pencilNormalized hP₀ Q₀ (1 : Matrix n n ℝ)
  let μ₀ := hA₀.eigenvaluesInc i
  let μ : ℕ → ℝ := fun k ↦
    (isHermitian_pencilNormalized (hP k) (Q k) (1 : Matrix n n ℝ)).eigenvaluesInc i
  have hM₀_eq : ∀ t : ℝ, Rᵀ * (P₀ - t • Q₀) * R = A₀ - t • 1 := fun t ↦ by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hRQ₀R,
      show Rᵀ * P₀ * R = A₀ by dsimp only [A₀]; rw [hR_symm, pencilNormalized_one]]
  have hneg_eq : ∀ (k : ℕ) (t : ℝ),
      ((isHermitian_pencilNormalized (hP k) (Q k) (1 : Matrix n n ℝ)).sub
        (isHermitian_one.smul (IsSelfAdjoint.all t))).negInertia =
      (isHermitian_transpose_mul_mul R
        ((hP k).sub ((hQ k).isHermitian.smul (IsSelfAdjoint.all t)))).negInertia := by
    intro k t
    obtain ⟨hSk_det, hSk_symm, hSkQk⟩ := inv_cfcSqrt_symm_unit_mul (hQ k)
    let Sk := (CFC.sqrt (Q k))⁻¹
    have hSk_eq : Skᵀ * (P k - t • Q k) * Sk =
        pencilNormalized (P k) (Q k) (1 : Matrix n n ℝ) - t • 1 := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hSkQk,
        pencilNormalized_one]
      nth_rewrite 1 [hSk_symm]; rfl
    have h1 := ((hP k).sub ((hQ k).isHermitian.smul
      (IsSelfAdjoint.all t))).negInertia_transpose_mul_mul hR_det (C := R)
    have h2 := ((hP k).sub ((hQ k).isHermitian.smul
      (IsSelfAdjoint.all t))).negInertia_transpose_mul_mul hSk_det (C := Sk)
    rw [h1, ← h2]; exact IsHermitian.negInertia_congr_eq hSk_eq.symm _ _
  rw [Metric.tendsto_nhds]; intro ε hε
  let t₁ := μ₀ - ε / 2; let t₂ := μ₀ + ε / 2
  let M₁ : ℕ → Matrix n n ℝ := fun k ↦ Rᵀ * (P k - t₁ • Q k) * R
  let M₂ : ℕ → Matrix n n ℝ := fun k ↦ Rᵀ * (P k - t₂ • Q k) * R
  have hM₁ : ∀ k, (M₁ k).IsHermitian := fun k ↦
    isHermitian_transpose_mul_mul R ((hP k).sub ((hQ k).isHermitian.smul (IsSelfAdjoint.all t₁)))
  have hM₂ : ∀ k, (M₂ k).IsHermitian := fun k ↦
    isHermitian_transpose_mul_mul R ((hP k).sub ((hQ k).isHermitian.smul (IsSelfAdjoint.all t₂)))
  have hM₀₁ := hA₀.sub (isHermitian_one.smul (IsSelfAdjoint.all t₁))
  have hM₀₂ := hA₀.sub (isHermitian_one.smul (IsSelfAdjoint.all t₂))
  have hev₁ : ∀ᶠ k in atTop, 0 < (hM₁ k).eigenvaluesInc i :=
    (tendsto_eigenvaluesInc_of_tendsto
      (by simpa only [M₁, hM₀_eq t₁] using tendsto_transpose_mul_mul_sub R hP_tend hQ_tend t₁)
      hM₁ hM₀₁ i).eventually
      (Ioi_mem_nhds (by rw [eigenvaluesInc_sub_smul_one hA₀ t₁ i]; dsimp only [t₁, μ₀]; linarith))
  have hev₂ : ∀ᶠ k in atTop, (hM₂ k).eigenvaluesInc i < 0 :=
    (tendsto_eigenvaluesInc_of_tendsto
      (by simpa only [M₂, hM₀_eq t₂] using tendsto_transpose_mul_mul_sub R hP_tend hQ_tend t₂)
      hM₂ hM₀₂ i).eventually
      (Iio_mem_nhds (by rw [eigenvaluesInc_sub_smul_one hA₀ t₂ i]; dsimp only [t₂, μ₀]; linarith))
  filter_upwards [hev₁, hev₂] with k hk₁ hk₂
  have hlow : t₁ ≤ μ k := by
    have hnot : ¬ (i.1 < (hM₁ k).negInertia) := by
      rw [← eigenvaluesInc_lt_zero_iff_lt_negInertia (hM₁ k) i]; exact not_lt.mpr hk₁.le
    let hPN₁ := (isHermitian_pencilNormalized (hP k) (Q k) (1 : Matrix n n ℝ)).sub
      (isHermitian_one.smul (IsSelfAdjoint.all t₁))
    have hnot' : ¬ (i.1 < hPN₁.negInertia) := by simpa only [hneg_eq k t₁] using hnot
    rw [← eigenvaluesInc_lt_zero_iff_lt_negInertia hPN₁ i,
      eigenvaluesInc_sub_smul_one (isHermitian_pencilNormalized (hP k) (Q k) (1 : Matrix n n ℝ))
        t₁ i] at hnot'
    exact not_lt.mp fun h ↦ hnot' (sub_neg.mpr h)
  have hhigh : μ k < t₂ := by
    have hlt := (eigenvaluesInc_lt_zero_iff_lt_negInertia (hM₂ k) i).mp hk₂
    let hPN₂ := (isHermitian_pencilNormalized (hP k) (Q k) (1 : Matrix n n ℝ)).sub
      (isHermitian_one.smul (IsSelfAdjoint.all t₂))
    have hlt' : i.1 < hPN₂.negInertia := by simpa only [hneg_eq k t₂] using hlt
    rw [← eigenvaluesInc_lt_zero_iff_lt_negInertia hPN₂ i,
      eigenvaluesInc_sub_smul_one (isHermitian_pencilNormalized (hP k) (Q k) (1 : Matrix n n ℝ))
        t₂ i] at hlt'
    exact sub_neg.mp hlt'
  rw [Real.dist_eq, abs_lt]; constructor <;> dsimp only [t₁, t₂] at hlow hhigh <;> linarith

/-- **Limit lemma for generalized eigenpairs**: if `P k → P₀`, `Q k → Q₀`, `r k → r₀`,
`w k → w₀`, `w₀ ≠ 0`, and `IsPencilEigenpair (P k) (Q k) (r k) (w k)` holds eventually, then
`IsPencilEigenpair P₀ Q₀ r₀ w₀`. -/
theorem isPencilEigenpair_of_tendsto [Fintype n]
    {P Q : ℕ → Matrix n n ℝ} {P₀ Q₀ : Matrix n n ℝ}
    {r : ℕ → ℝ} {r₀ : ℝ} {w : ℕ → n → ℝ} {w₀ : n → ℝ}
    (hP : Tendsto P atTop (𝓝 P₀)) (hQ : Tendsto Q atTop (𝓝 Q₀))
    (hr : Tendsto r atTop (𝓝 r₀)) (hw : Tendsto w atTop (𝓝 w₀)) (hw₀ : w₀ ≠ 0)
    (hev : ∀ᶠ k in atTop, IsPencilEigenpair (P k) (Q k) (r k) (w k)) :
    IsPencilEigenpair P₀ Q₀ r₀ w₀ := by
  rw [isPencilEigenpair_iff]
  refine ⟨hw₀, ?_⟩
  have hLHS : Tendsto (fun k ↦ P k *ᵥ w k) atTop (𝓝 (P₀ *ᵥ w₀)) :=
    ((continuous_fst.matrix_mulVec continuous_snd).tendsto (P₀, w₀)).comp (hP.prodMk_nhds hw)
  have hRHS : Tendsto (fun k ↦ r k • (Q k *ᵥ w k)) atTop (𝓝 (r₀ • (Q₀ *ᵥ w₀))) :=
    hr.smul (((continuous_fst.matrix_mulVec continuous_snd).tendsto (Q₀, w₀)).comp
      (hQ.prodMk_nhds hw))
  exact tendsto_nhds_unique (hLHS.congr' (hev.mono fun k hk ↦ hk.mulVec_eq)) hRHS

private lemma subprobMat_continuous {p q : Type*} [Fintype q]
    (X₁ Y₁ : Matrix p p ℝ) (X₂ Y₂ : Matrix q q ℝ) :
    Continuous (fun w : q → ℝ ↦ quadForm X₂ w • X₁ - quadForm Y₂ w • Y₁) := by
  have hq : ∀ M : Matrix q q ℝ, Continuous (fun w : q → ℝ ↦ quadForm M w) := fun M ↦ by
    simpa only [quadForm_apply, id_eq] using
      continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  exact ((hq X₂).smul continuous_const).sub ((hq Y₂).smul continuous_const)

private lemma isPencilEigenpair_smul_pencil_smul_vec
    {p : Type*} [Fintype p] {P Q : Matrix p p ℝ} {r : ℝ} {w : p → ℝ}
    {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    IsPencilEigenpair (α • P) (α • Q) r (β • w) ↔ IsPencilEigenpair P Q r w := by
  rw [isPencilEigenpair_iff, isPencilEigenpair_iff, smul_ne_zero_iff, and_iff_right hβ]
  refine ⟨fun ⟨hw, heq⟩ ↦ ⟨hw, ?_⟩, fun ⟨hw, heq⟩ ↦ ⟨hw, ?_⟩⟩
  · have heq' : (α * β) • (P *ᵥ w) = (α * β) • (r • (Q *ᵥ w)) := by
      ext a; have ha := congrFun heq a
      simp only [smul_mulVec, mulVec_smul, Pi.smul_apply, smul_eq_mul] at ha ⊢; linarith
    exact smul_right_injective (p → ℝ) (mul_ne_zero hα hβ) heq'
  · ext a; have ha := congrFun heq a
    simp only [smul_mulVec, mulVec_smul, Pi.smul_apply, smul_eq_mul] at ha ⊢; rw [ha]; ring

private lemma pencilNormalized_smul_eigenvaluesInc_congr
    {p : Type*} [Fintype p] [DecidableEq p] {P Q P' Q' : Matrix p p ℝ}
    (hP : P.IsHermitian) (hQ : Q.PosDef) (hP' : P'.IsHermitian)
    {α : ℝ} (hα : 0 < α) (hPe : α • P = P') (hQe : α • Q = Q') (k : Fin (Fintype.card p)) :
    (isHermitian_pencilNormalized hP' Q' (1 : Matrix p p ℝ)).eigenvaluesInc k =
      (isHermitian_pencilNormalized hP Q (1 : Matrix p p ℝ)).eigenvaluesInc k := by
  set r := (isHermitian_pencilNormalized hP Q (1 : Matrix p p ℝ)).eigenvaluesInc k
  have hzero :=
    (pencilNormalized_eigenvaluesInc_eq_iff_sub_smul_eigenvaluesInc_eq_zero hP hQ r k).mp rfl
  have hpos :=
    (eigenvaluesInc_smul_pos_eq_zero_iff (hP.sub (hQ.isHermitian.smul (IsSelfAdjoint.all r)))
      hα k).mpr hzero
  have heq : α • (P - r • Q) = α • P - r • (α • Q) := by rw [smul_sub, smul_comm α r Q]
  have hQα : (α • Q).PosDef := hQ.smul hα
  rw [IsHermitian.eigenvaluesInc_congr heq _
    ((isHermitian_smul_real hP α).sub (hQα.isHermitian.smul (IsSelfAdjoint.all r)))] at hpos
  have hsmul := (pencilNormalized_eigenvaluesInc_eq_iff_sub_smul_eigenvaluesInc_eq_zero
    (isHermitian_smul_real hP α) hQα r k).mpr hpos
  have hcongr := IsHermitian.eigenvaluesInc_congr
    (congrArg₂ (fun X Y ↦ pencilNormalized X Y (1 : Matrix p p ℝ)) hPe hQe)
    (isHermitian_pencilNormalized (isHermitian_smul_real hP α) (α • Q) (1 : Matrix p p ℝ))
    (isHermitian_pencilNormalized hP' Q' (1 : Matrix p p ℝ))
  exact (congrFun hcongr k).symm.trans hsmul

/-- **Projective convergence of alternating sequences**: if an alternating sequence `(u, v, lam)`
at index `(i, j)` converges projectively (`c k • u k → u_* ≠ 0` and `d k • v k → v_* ≠ 0` for
nonzero scalars `c k, d k`), then `lam` converges to `lam_*`, `(u_*, v_*, lam_*, mu_*)` satisfies
`IsAlgoFixedPointAt` at index `(i, j)`, `(lam_*, mu_*)` has two-parameter index `(i, j)`, and
`(lam_*, mu_*, u_*, v_*)` is a two-parameter eigenpair. -/
theorem isAlternatingSeq_tendsto_of_projective
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂)
    {i : Fin (Fintype.card n)} {j : Fin (Fintype.card m)}
    {u : ℕ → n → ℝ} {v : ℕ → m → ℝ} {lam : ℕ → ℝ}
    (hAlt : IsAlternatingSeq A₁ B₁ C₁ A₂ B₂ C₂ i j u v lam)
    {u_star : n → ℝ} {v_star : m → ℝ} (hu_star : u_star ≠ 0) (hv_star : v_star ≠ 0)
    {c d : ℕ → ℝ} (hc : ∀ k, c k ≠ 0) (hd : ∀ k, d k ≠ 0)
    (hu_tend : Tendsto (fun k ↦ c k • u k) atTop (𝓝 u_star))
    (hv_tend : Tendsto (fun k ↦ d k • v k) atTop (𝓝 v_star)) :
    ∃ lam_star mu_star : ℝ,
      Tendsto lam atTop (𝓝 lam_star) ∧
      mu_star = -(quadForm A₂ v_star + lam_star * quadForm B₂ v_star) / quadForm C₂ v_star ∧
      IsAlgoFixedPointAt A₁ B₁ C₁ A₂ B₂ C₂ i j u_star v_star lam_star mu_star ∧
      HasTwoParamIndex A₁ B₁ C₁ A₂ B₂ C₂ i j lam_star mu_star ∧
      IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam_star mu_star u_star v_star := by
  obtain ⟨hu₀, hstep⟩ := (hRD.isAlternatingSeq_iff).mp hAlt
  let u' : ℕ → n → ℝ := fun k ↦ c k • u k
  let v' : ℕ → m → ℝ := fun k ↦ d k • v k
  have hu_ne : ∀ k : ℕ, u k ≠ 0 := fun k ↦ by
    induction k with | zero => exact hu₀ | succ k _ => exact (hstep k).2.1.ne_zero
  let P₁ : ℕ → Matrix n n ℝ := fun k ↦ subprobLeftMat A₁ C₁ A₂ C₂ (v' (k + 1))
  let Q₁ : ℕ → Matrix n n ℝ := fun k ↦ subprobLeftMetric B₁ C₁ B₂ C₂ (v' (k + 1))
  let P₁_star := subprobLeftMat A₁ C₁ A₂ C₂ v_star
  let Q₁_star := subprobLeftMetric B₁ C₁ B₂ C₂ v_star
  let P₂ : ℕ → Matrix m m ℝ := fun k ↦ subprobRightMat A₁ C₁ A₂ C₂ (u' k)
  let Q₂ : ℕ → Matrix m m ℝ := fun k ↦ subprobRightMetric B₁ C₁ B₂ C₂ (u' k)
  let P₂_star := subprobRightMat A₁ C₁ A₂ C₂ u_star
  let Q₂_star := subprobRightMetric B₁ C₁ B₂ C₂ u_star
  have hP₁ : ∀ k, (P₁ k).IsHermitian := fun k ↦
    isHermitian_subprobLeftMat A₂ C₂ hRD.isHermitian_A₁ hRD.isHermitian_C₁ (v' (k + 1))
  have hQ₁ : ∀ k, (Q₁ k).PosDef := fun k ↦ subprobLeftMetric_posDef hRD.isHermitian_B₁
    hRD.isHermitian_C₁ hRD.posDef_kronecker
    (smul_ne_zero (hd (k + 1)) (hstep k).1.choose_spec.1.ne_zero)
  have hP₁_star := isHermitian_subprobLeftMat A₂ C₂ hRD.isHermitian_A₁ hRD.isHermitian_C₁ v_star
  have hQ₁_star :=
    subprobLeftMetric_posDef hRD.isHermitian_B₁ hRD.isHermitian_C₁ hRD.posDef_kronecker hv_star
  have hP₂ : ∀ k, (P₂ k).IsHermitian := fun k ↦
    isHermitian_subprobRightMat A₁ C₁ hRD.isHermitian_A₂ hRD.isHermitian_C₂ (u' k)
  have hQ₂ : ∀ k, (Q₂ k).PosDef := fun k ↦ subprobRightMetric_posDef hRD.isHermitian_B₂
    hRD.isHermitian_C₂ hRD.posDef_kronecker (smul_ne_zero (hc k) (hu_ne k))
  have hP₂_star := isHermitian_subprobRightMat A₁ C₁ hRD.isHermitian_A₂ hRD.isHermitian_C₂ u_star
  have hQ₂_star :=
    subprobRightMetric_posDef hRD.isHermitian_B₂ hRD.isHermitian_C₂ hRD.posDef_kronecker hu_star
  have hv'_tend := (tendsto_add_atTop_iff_nat 1).mpr hv_tend
  have hu'_tend := (tendsto_add_atTop_iff_nat 1).mpr hu_tend
  have hP₁_tend : Tendsto P₁ atTop (𝓝 P₁_star) :=
    ((subprobMat_continuous A₁ C₁ C₂ A₂).tendsto v_star).comp hv'_tend
  have hQ₁_tend : Tendsto Q₁ atTop (𝓝 Q₁_star) :=
    ((subprobMat_continuous C₁ B₁ B₂ C₂).tendsto v_star).comp hv'_tend
  have hP₂_tend : Tendsto P₂ atTop (𝓝 P₂_star) :=
    ((subprobMat_continuous C₂ A₂ A₁ C₁).tendsto u_star).comp hu_tend
  have hQ₂_tend : Tendsto Q₂ atTop (𝓝 Q₂_star) :=
    ((subprobMat_continuous B₂ C₂ C₁ B₁).tendsto u_star).comp hu_tend
  let lam_star :=
    (isHermitian_pencilNormalized hP₁_star Q₁_star (1 : Matrix n n ℝ)).eigenvaluesInc i
  let lamR_star :=
    (isHermitian_pencilNormalized hP₂_star Q₂_star (1 : Matrix m m ℝ)).eigenvaluesInc j
  have hP₁_smul : ∀ k, d (k + 1) ^ 2 • subprobLeftMat A₁ C₁ A₂ C₂ (v (k + 1)) = P₁ k :=
    fun k ↦ by simp only [P₁, v', subprobLeftMat_apply, quadForm_smul, smul_sub, smul_smul]
  have hQ₁_smul : ∀ k, d (k + 1) ^ 2 • subprobLeftMetric B₁ C₁ B₂ C₂ (v (k + 1)) = Q₁ k :=
    fun k ↦ by simp only [Q₁, v', subprobLeftMetric_apply, quadForm_smul, smul_sub, smul_smul]
  have hP₂_smul : ∀ k, c k ^ 2 • subprobRightMat A₁ C₁ A₂ C₂ (u k) = P₂ k :=
    fun k ↦ by simp only [P₂, u', subprobRightMat_apply, quadForm_smul, smul_sub, smul_smul]
  have hQ₂_smul : ∀ k, c k ^ 2 • subprobRightMetric B₁ C₁ B₂ C₂ (u k) = Q₂ k :=
    fun k ↦ by simp only [Q₂, u', subprobRightMetric_apply, quadForm_smul, smul_sub, smul_smul]
  have hlam_shift_eq : ∀ k : ℕ,
      (isHermitian_pencilNormalized (hP₁ k) (Q₁ k) (1 : Matrix n n ℝ)).eigenvaluesInc i =
        lam (k + 1) := fun k ↦ by
    rw [pencilNormalized_smul_eigenvaluesInc_congr
      (isHermitian_subprobLeftMat A₂ C₂ hRD.isHermitian_A₁ hRD.isHermitian_C₁ (v (k + 1)))
      (subprobLeftMetric_posDef hRD.isHermitian_B₁ hRD.isHermitian_C₁ hRD.posDef_kronecker
        (hstep k).1.choose_spec.1.ne_zero)
      (hP₁ k) (sq_pos_of_ne_zero (hd (k + 1))) (hP₁_smul k) (hQ₁_smul k) i]
    exact (hstep k).2.2
  have hlam_shift_tend : Tendsto (fun k ↦ lam (k + 1)) atTop (𝓝 lam_star) := by
    simpa only [hlam_shift_eq] using
      tendsto_pencilNormalized_eigenvaluesInc hP₁_tend hQ₁_tend hP₁ hQ₁ hP₁_star hQ₁_star i
  have hL_star : IsPencilEigenpair P₁_star Q₁_star lam_star u_star := by
    refine isPencilEigenpair_of_tendsto hP₁_tend hQ₁_tend hlam_shift_tend hu'_tend hu_star
      (Eventually.of_forall fun k ↦ ?_)
    rw [← hP₁_smul k, ← hQ₁_smul k]
    exact (isPencilEigenpair_smul_pencil_smul_vec (pow_ne_zero 2 (hd (k + 1)))
      (hc (k + 1))).mpr (hstep k).2.1
  let lamR : ℕ → ℝ := fun k ↦
    (isHermitian_pencilNormalized (hP₂ k) (Q₂ k) (1 : Matrix m m ℝ)).eigenvaluesInc j
  have hlamR_tend : Tendsto lamR atTop (𝓝 lamR_star) :=
    tendsto_pencilNormalized_eigenvaluesInc hP₂_tend hQ₂_tend hP₂ hQ₂ hP₂_star hQ₂_star j
  have hR_star : IsPencilEigenpair P₂_star Q₂_star lamR_star v_star := by
    refine isPencilEigenpair_of_tendsto hP₂_tend hQ₂_tend hlamR_tend hv'_tend hv_star
      (Eventually.of_forall fun k ↦ ?_)
    obtain ⟨lamRk, hRk_pair, hRk_idx⟩ := (hstep k).1
    have hlamRk : lamR k = lamRk := by
      dsimp only [lamR]
      rw [pencilNormalized_smul_eigenvaluesInc_congr
        (isHermitian_subprobRightMat A₁ C₁ hRD.isHermitian_A₂ hRD.isHermitian_C₂ (u k))
        (subprobRightMetric_posDef hRD.isHermitian_B₂ hRD.isHermitian_C₂ hRD.posDef_kronecker
          (hu_ne k))
        (hP₂ k) (sq_pos_of_ne_zero (hc k)) (hP₂_smul k) (hQ₂_smul k) j]
      exact hRk_idx
    rw [hlamRk, ← hP₂_smul k, ← hQ₂_smul k]
    exact (isPencilEigenpair_smul_pencil_smul_vec (pow_ne_zero 2 (hc k))
      (hd (k + 1))).mpr hRk_pair
  let mu_star := -(quadForm A₂ v_star + lam_star * quadForm B₂ v_star) / quadForm C₂ v_star
  have hFP : IsAlgoFixedPointAt A₁ B₁ C₁ A₂ B₂ C₂ i j u_star v_star lam_star mu_star :=
    (hRD.isAlgoFixedPointAt_iff).mpr ⟨⟨lamR_star, hR_star, rfl⟩, hL_star, rfl, rfl⟩
  obtain ⟨hIdx, hPair, _⟩ := isAlgoFixedPointAt_hasTwoParamIndex hRD hFP
  exact ⟨lam_star, mu_star, (tendsto_add_atTop_iff_nat 1).mp hlam_shift_tend, rfl, hFP, hIdx,
    hPair⟩

/-- **Sign-flip convergence of alternating sequences**: specialization of
`isAlternatingSeq_tendsto_of_projective` to convergence up to sign flips `s k, t k ∈ {1, -1}`. -/
theorem isAlternatingSeq_tendsto_of_signFlip
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂)
    {i : Fin (Fintype.card n)} {j : Fin (Fintype.card m)}
    {u : ℕ → n → ℝ} {v : ℕ → m → ℝ} {lam : ℕ → ℝ}
    (hAlt : IsAlternatingSeq A₁ B₁ C₁ A₂ B₂ C₂ i j u v lam)
    {u_star : n → ℝ} {v_star : m → ℝ} (hu_star : u_star ≠ 0) (hv_star : v_star ≠ 0)
    {s t : ℕ → ℝ} (hs : ∀ k, s k = 1 ∨ s k = -1) (ht : ∀ k, t k = 1 ∨ t k = -1)
    (hu_tend : Tendsto (fun k ↦ s k • u k) atTop (𝓝 u_star))
    (hv_tend : Tendsto (fun k ↦ t k • v k) atTop (𝓝 v_star)) :
    ∃ lam_star mu_star : ℝ,
      Tendsto lam atTop (𝓝 lam_star) ∧
      mu_star = -(quadForm A₂ v_star + lam_star * quadForm B₂ v_star) / quadForm C₂ v_star ∧
      IsAlgoFixedPointAt A₁ B₁ C₁ A₂ B₂ C₂ i j u_star v_star lam_star mu_star ∧
      HasTwoParamIndex A₁ B₁ C₁ A₂ B₂ C₂ i j lam_star mu_star ∧
      IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam_star mu_star u_star v_star :=
  isAlternatingSeq_tendsto_of_projective hRD hAlt hu_star hv_star
    (fun k ↦ by rcases hs k with h | h <;> simp [h])
    (fun k ↦ by rcases ht k with h | h <;> simp [h])
    hu_tend hv_tend

end ContinuityAndCorollary

/-! ### 5. Concrete non-diagonal `Fin 2` witness -/

section FinTwoWitness

private def symTwo (a c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then a else c

private lemma symTwo_isHermitian (a c : ℝ) : (symTwo a c).IsHermitian := by
  rw [isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;> simp [symTwo]

private lemma symTwo_posDef {a c : ℝ} (ha : 0 < a) (hdet : c ^ 2 < a ^ 2) :
    (symTwo a c).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (symTwo_isHermitian a c) fun x hx ↦ ?_
  have hx01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h; apply hx; ext i; fin_cases i <;> simp [h.1, h.2]
  have hsq : star x ⬝ᵥ symTwo a c *ᵥ x =
      a * (x 0 + (c / a) * x 1) ^ 2 + ((a ^ 2 - c ^ 2) / a) * x 1 ^ 2 := by
    simp only [symTwo, star_trivial, dotProduct, mulVec, Fin.sum_univ_two, of_apply, Fin.isValue]
    norm_num; field_simp [ha.ne']; ring
  change 0 < star x ⬝ᵥ symTwo a c *ᵥ x; rw [hsq]
  have h1 : 0 < (a ^ 2 - c ^ 2) / a := div_pos (sub_pos.mpr hdet) ha
  rcases hx01 with h0 | h1x
  · by_cases hx1 : x 1 = 0
    · simp only [hx1, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact mul_pos ha (sq_pos_of_ne_zero h0)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (sq_nonneg _))
        (mul_pos h1 (sq_pos_of_ne_zero hx1))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (sq_nonneg _))
      (mul_pos h1 (sq_pos_of_ne_zero h1x))

private lemma symTwo_mulVec_w (a c : ℝ) : symTwo a c *ᵥ ![1, -1] = (a - c) • ![1, -1] := by
  ext i; fin_cases i <;>
    simp [symTwo, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue] <;> ring

private lemma symTwo_neg (a c : ℝ) : -symTwo a c = symTwo (-a) (-c) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [symTwo]

private lemma symTwo_comb (p q a₁ c₁ a₂ c₂ : ℝ) :
    p • symTwo a₁ c₁ - q • symTwo a₂ c₂ = symTwo (p * a₁ - q * a₂) (p * c₁ - q * c₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [symTwo]

private lemma symTwo_two_two_eigenvaluesInc :
    (symTwo_isHermitian (2 : ℝ) 2).eigenvaluesInc 0 = 0 ∧
      (symTwo_isHermitian (2 : ℝ) 2).eigenvaluesInc 1 = 4 := by
  have hM := symTwo_isHermitian (2 : ℝ) 2
  have h0 : (finCongr (Fintype.card_fin 2)).symm 0 = 0 := Fin.ext rfl
  have h1 : (finCongr (Fintype.card_fin 2)).symm 1 = 1 := Fin.ext rfl
  have hsum : ∑ k : Fin (Fintype.card (Fin 2)), hM.eigenvalues₀ k =
      hM.eigenvaluesInc 0 + hM.eigenvaluesInc 1 := by
    rw [IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvaluesInc_def,
      show (0 : Fin (Fintype.card (Fin 2))).rev = 1 from by decide,
      show (1 : Fin (Fintype.card (Fin 2))).rev = 0 from by decide,
      ← Equiv.sum_comp (finCongr (Fintype.card_fin 2)).symm, Fin.sum_univ_two, h0, h1]; ring
  have hprod : ∏ k : Fin (Fintype.card (Fin 2)), hM.eigenvalues₀ k =
      hM.eigenvaluesInc 0 * hM.eigenvaluesInc 1 := by
    rw [IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvaluesInc_def,
      show (0 : Fin (Fintype.card (Fin 2))).rev = 1 from by decide,
      show (1 : Fin (Fintype.card (Fin 2))).rev = 0 from by decide,
      ← Equiv.prod_comp (finCongr (Fintype.card_fin 2)).symm, Fin.prod_univ_two, h0, h1]; ring
  have htr : hM.eigenvaluesInc 0 + hM.eigenvaluesInc 1 = 4 := by
    have ht : (symTwo (2 : ℝ) 2).trace = 4 := by simp [symTwo, trace_fin_two]; norm_num
    rw [hM.trace_eq_sum_eigenvalues,
      ← Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2))))] at ht
    simpa only [hM.eigenvalues_apply_equivOfCardEq, RCLike.ofReal_real_eq_id, id_eq, hsum] using ht
  have hdet : hM.eigenvaluesInc 0 * hM.eigenvaluesInc 1 = 0 := by
    have hd : (symTwo (2 : ℝ) 2).det = 0 := by simp [symTwo, det_fin_two]
    rw [hM.det_eq_prod_eigenvalues,
      ← Equiv.prod_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2))))] at hd
    simpa only [hM.eigenvalues_apply_equivOfCardEq, RCLike.ofReal_real_eq_id, id_eq, hprod] using hd
  have hmono := hM.eigenvaluesInc_mono (show (0 : Fin (Fintype.card (Fin 2))) ≤ 1 by decide)
  rcases mul_eq_zero.mp hdet with h0 | h1
  · exact ⟨h0, by linarith⟩
  · exfalso; linarith

/-- **Joint non-vacuity `Fin 2` witness**: non-diagonal symmetric `2 × 2` matrices satisfying
`IsRightDefinite`, with a fixed point `(![1, -1], ![1, -1], 1, 1)` satisfying `IsAlgoFixedPointAt`
at index `(1, 0)` and yielding `HasTwoParamIndex` and `IsTwoParamEigenpair`. -/
theorem exists_isAlgoFixedPointAt_fin_two :
    ∃ (A₁ B₁ C₁ A₂ B₂ C₂ : Matrix (Fin 2) (Fin 2) ℝ),
      A₁ 0 1 ≠ 0 ∧ B₁ 0 1 ≠ 0 ∧ C₁ 0 1 ≠ 0 ∧
      A₂ 0 1 ≠ 0 ∧ B₂ 0 1 ≠ 0 ∧ C₂ 0 1 ≠ 0 ∧
      IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂ ∧
      IsAlgoFixedPointAt A₁ B₁ C₁ A₂ B₂ C₂ 1 0 ![1, -1] ![1, -1] 1 1 ∧
      HasTwoParamIndex A₁ B₁ C₁ A₂ B₂ C₂ 1 0 1 1 ∧
      IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ (1 : ℝ) 1 ![1, -1] ![1, -1] := by
  let A₁ := symTwo 4 1; let B₁ := symTwo (-3) (-1); let C₁ := symTwo (-2) (-1)
  let A₂ := symTwo 3 1; let B₂ := symTwo (-4) (-1); let C₂ := symTwo 2 1
  let w : Fin 2 → ℝ := ![1, -1]
  have hC₁_pd : (-C₁).PosDef := by
    rw [show -C₁ = symTwo 2 1 by rw [symTwo_neg]; norm_num]
    exact symTwo_posDef (by norm_num) (by norm_num)
  have hC₂_pd : C₂.PosDef := symTwo_posDef (by norm_num) (by norm_num)
  have hB₁_pd : (-B₁).PosDef := by
    rw [show -B₁ = symTwo 3 1 by rw [symTwo_neg]; norm_num]
    exact symTwo_posDef (by norm_num) (by norm_num)
  have hB₂_pd : (-B₂).PosDef := by
    rw [show -B₂ = symTwo 4 1 by rw [symTwo_neg]; norm_num]
    exact symTwo_posDef (by norm_num) (by norm_num)
  have hK_pd : (C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂).PosDef := by
    rw [show C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂ = (-C₁) ⊗ₖ (-B₂) + (-B₁) ⊗ₖ C₂ by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      simp only [Matrix.sub_apply, Matrix.add_apply, kroneckerMap_apply, Matrix.neg_apply]; ring]
    exact (hC₁_pd.kronecker hB₂_pd).add (hB₁_pd.kronecker hC₂_pd)
  have hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂ :=
    ⟨symTwo_isHermitian 4 1, symTwo_isHermitian (-3) (-1),
      symTwo_isHermitian 3 1, symTwo_isHermitian (-4) (-1), hC₁_pd, hC₂_pd, hK_pd⟩
  have hq : ∀ a c : ℝ, quadForm (symTwo a c) w = 2 * (a - c) := fun a c ↦ by
    rw [quadForm_apply, symTwo_mulVec_w, dotProduct_smul, smul_eq_mul]
    simp only [w, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  have hw0 : w ≠ 0 := fun h ↦ by simpa [w] using congrFun h 0
  have hP₁_eq : subprobLeftMat A₁ C₁ A₂ C₂ w = symTwo 16 6 := by
    rw [subprobLeftMat_apply, hq 3 1, hq 2 1, symTwo_comb]; norm_num
  have hQ₁_eq : subprobLeftMetric B₁ C₁ B₂ C₂ w = symTwo 18 8 := by
    rw [subprobLeftMetric_apply, hq (-4) (-1), hq 2 1, symTwo_comb]; norm_num
  have hP₂_eq : subprobRightMat A₁ C₁ A₂ C₂ w = symTwo 18 8 := by
    rw [subprobRightMat_apply, hq 4 1, hq (-2) (-1), symTwo_comb]; norm_num
  have hQ₂_eq : subprobRightMetric B₁ C₁ B₂ C₂ w = symTwo 16 6 := by
    rw [subprobRightMetric_apply, hq (-3) (-1), hq (-2) (-1), symTwo_comb]; norm_num
  have hL_pair : IsPencilEigenpair (subprobLeftMat A₁ C₁ A₂ C₂ w)
      (subprobLeftMetric B₁ C₁ B₂ C₂ w) 1 w := by
    rw [isPencilEigenpair_iff, hP₁_eq, hQ₁_eq]
    exact ⟨hw0, by simp [w, symTwo_mulVec_w]; norm_num⟩
  have hR_pair : IsPencilEigenpair (subprobRightMat A₁ C₁ A₂ C₂ w)
      (subprobRightMetric B₁ C₁ B₂ C₂ w) 1 w := by
    rw [isPencilEigenpair_iff, hP₂_eq, hQ₂_eq]
    exact ⟨hw0, by simp [w, symTwo_mulVec_w]; norm_num⟩
  have hP₁ := isHermitian_subprobLeftMat A₂ C₂ hRD.isHermitian_A₁ hRD.isHermitian_C₁ w
  have hQ₁ :=
    subprobLeftMetric_posDef hRD.isHermitian_B₁ hRD.isHermitian_C₁ hRD.posDef_kronecker hw0
  have hP₂ := isHermitian_subprobRightMat A₁ C₁ hRD.isHermitian_A₂ hRD.isHermitian_C₂ w
  have hQ₂ :=
    subprobRightMetric_posDef hRD.isHermitian_B₂ hRD.isHermitian_C₂ hRD.posDef_kronecker hw0
  have hL_idx : (isHermitian_pencilNormalized hP₁
      (subprobLeftMetric B₁ C₁ B₂ C₂ w) (1 : Matrix (Fin 2) (Fin 2) ℝ)).eigenvaluesInc 1 = 1 := by
    rw [pencilNormalized_eigenvaluesInc_eq_iff_sub_smul_eigenvaluesInc_eq_zero hP₁ hQ₁ 1 1]
    have hdiff : subprobLeftMat A₁ C₁ A₂ C₂ w - (1 : ℝ) • subprobLeftMetric B₁ C₁ B₂ C₂ w =
        -(symTwo (2 : ℝ) 2) := by
      rw [hP₁_eq, hQ₁_eq, ← one_smul ℝ (symTwo 16 6), symTwo_comb, symTwo_neg]; norm_num
    rw [IsHermitian.eigenvaluesInc_congr hdiff _ (symTwo_isHermitian (2 : ℝ) 2).neg,
      (symTwo_isHermitian (2 : ℝ) 2).eigenvaluesInc_neg 1,
      show (1 : Fin (Fintype.card (Fin 2))).rev = 0 from by decide,
      symTwo_two_two_eigenvaluesInc.1, neg_zero]
  have hR_idx : (isHermitian_pencilNormalized hP₂
      (subprobRightMetric B₁ C₁ B₂ C₂ w) (1 : Matrix (Fin 2) (Fin 2) ℝ)).eigenvaluesInc 0 = 1 := by
    rw [pencilNormalized_eigenvaluesInc_eq_iff_sub_smul_eigenvaluesInc_eq_zero hP₂ hQ₂ 1 0]
    have hdiff : subprobRightMat A₁ C₁ A₂ C₂ w - (1 : ℝ) • subprobRightMetric B₁ C₁ B₂ C₂ w =
        symTwo (2 : ℝ) 2 := by
      rw [hP₂_eq, hQ₂_eq, ← one_smul ℝ (symTwo 18 8), symTwo_comb]; norm_num
    rw [IsHermitian.eigenvaluesInc_congr hdiff _ (symTwo_isHermitian (2 : ℝ) 2),
      symTwo_two_two_eigenvaluesInc.1]
  have hmu : (1 : ℝ) = -(quadForm A₂ w + (1 : ℝ) * quadForm B₂ w) / quadForm C₂ w := by
    rw [hq 3 1, hq (-4) (-1), hq 2 1]; norm_num
  have hFP : IsAlgoFixedPointAt A₁ B₁ C₁ A₂ B₂ C₂ 1 0 w w 1 1 :=
    (hRD.isAlgoFixedPointAt_iff).mpr ⟨⟨1, hR_pair, hR_idx⟩, hL_pair, hL_idx, hmu⟩
  obtain ⟨hIdx, hPair, -⟩ := isAlgoFixedPointAt_hasTwoParamIndex hRD hFP
  refine ⟨A₁, B₁, C₁, A₂, B₂, C₂, ?_, ?_, ?_, ?_, ?_, ?_, hRD, hFP, hIdx, hPair⟩
  all_goals simp [A₁, B₁, C₁, A₂, B₂, C₂, symTwo]

end FinTwoWitness

end Papers.arxiv_2008_03385
