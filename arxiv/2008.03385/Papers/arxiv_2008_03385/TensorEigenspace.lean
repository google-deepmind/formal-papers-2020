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

public import Papers.arxiv_2008_03385.SylvesterRankOne

import PaperLib.LinearAlgebra.Matrix.Kronecker
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Rank-One Tensor Eigenpairs and Complete `M₁ + λ M₀` Eigenspace Structure

Formalization of the second half of Lemma 3 (`main.tex:191-220`) of *Solving
two-parameter eigenvalue problems using an alternating method* (`arXiv:2008.03385v2`):

1. **Rank-one tensor solutions yield two-parameter eigenpairs**: Any rank-one solution
   `vecMulVec u v` (`u ≠ 0`, `v ≠ 0`) to `M₁(X) + lam • M₀(X) = 0` determines a unique `mu : ℝ`
   making `(lam, mu, u, v)` a two-parameter eigenpair, with the symmetric counterpart for
   `M₂(X) + mu • M₀(X) = 0` when `B₁ *ᵥ u ≠ 0` and `B₂ *ᵥ v ≠ 0`.
2. **Eigenspace spanning by rank-one two-parameter eigenvectors**: Every solution `X` of
   `M₁(X) + lam • M₀(X) = 0` under `IsRightDefinite` is a finite linear combination of rank-one
   two-parameter eigenvectors at `lam`, and nonzero solutions are either rank-one two-parameter
   eigenvectors or finite sums thereof, together with a concrete non-diagonal `Fin 2` witness.

## Main declarations

* `isTwoParamEigenpair_mu_eq`, `exists_mu_isTwoParamEigenpair_of_twoParamM₁_vecMulVec`,
  `twoParamM₁_add_smul_twoParamM₀_vecMulVec_eq_zero_iff`,
  `twoParamM₁_eigenvalue_implies_isTwoParamEigenvalue`,
  `exists_ne_zero_twoParamM₁_add_smul_twoParamM₀_eq_zero_iff`,
  `exists_lam_isTwoParamEigenpair_of_twoParamM₂_vecMulVec`,
  `twoParamM₂_add_smul_twoParamM₀_vecMulVec_eq_zero_iff`: equivalence between rank-one tensor
  eigenvectors and two-parameter eigenpairs.
* `exists_congr_orthonormal_rankOne_basis_of_twoParamM₁_add_smul_twoParamM₀`,
  `exists_rankOne_sum_of_twoParamM₁_add_smul_twoParamM₀_eq_zero`,
  `mem_span_rankOne_iff_twoParamM₁_add_smul_twoParamM₀_eq_zero`,
  `mem_span_rank_eq_one_iff_twoParamM₁_add_smul_twoParamM₀_eq_zero`,
  `twoParamM₁_add_smul_twoParamM₀_rank_one_or_sum`: `(-C₁, C₂)`-orthonormal rank-one basis and
  rank-one spanning of `M₁ + lam • M₀` eigenspaces.
* `twoParam_tensorEigenspace_fin_two_witness`: non-diagonal `Fin 2` witness with a rank-two
  eigenvector decomposing into two rank-one two-parameter eigenpairs.

## Source correspondence

Corresponds to `arXiv:2008.03385v2` (`main.tex`) Section 2.1 (Lemma 3, `main.tex:191-220`).
-/

@[expose] public section

namespace Papers.arxiv_2008_03385

open Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace Kronecker MatrixOrder

private lemma vecMulVec_ne_zero_rect {n m R : Type*} [MulZeroClass R] [NoZeroDivisors R]
    {u : n → R} {v : m → R} (hu : u ≠ 0) (hv : v ≠ 0) :
    vecMulVec u v ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  exact fun h ↦ mul_ne_zero hi hj (by simpa [vecMulVec_apply] using congrFun (congrFun h i) j)

private lemma frobenius_real_inner_smul_right {n m : Type*} [Fintype n] [Fintype m]
    (c : ℝ) (X Y : Matrix n m ℝ) :
    ⟪X, c • Y⟫_ℝ = c * ⟪X, Y⟫_ℝ := by
  rw [real_inner_comm, frobenius_inner_smul_left, conj_trivial, real_inner_comm]

/-! ### 3. Rank-one solutions yield two-parameter eigenpairs -/

section RankOneToTwoParam

variable {n m : Type*}

private lemma exists_smul_of_vecMulVec_eq_vecMulVec {K : Type*} [Field K]
    {a c : n → K} {b d : m → K} (ha : a ≠ 0) (hd : d ≠ 0)
    (h : vecMulVec a b = vecMulVec c d) :
    ∃ t : K, c = t • a ∧ b = t • d := by
  by_cases hb : b = 0
  · refine ⟨0, ?_, by simp [hb]⟩
    rw [hb] at h
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hd
    have hj' : d j ≠ 0 := hj
    ext l
    have h0 : (vecMulVec c d) l j = 0 := by rw [← h]; simp [vecMulVec_apply]
    simp only [vecMulVec_apply, mul_eq_zero] at h0
    simp [h0.resolve_right hj']
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hb
    have hi' : a i ≠ 0 := hi
    have hj' : b j ≠ 0 := hj
    have hij : c i * d j = a i * b j :=
      (by simpa [vecMulVec_apply] using congrFun (congrFun h i) j : a i * b j = c i * d j).symm
    have hne : c i * d j ≠ 0 := by rw [hij]; exact mul_ne_zero hi' hj'
    have hdj : d j ≠ 0 := right_ne_zero_of_mul hne
    refine ⟨c i / a i, ?_, ?_⟩
    · ext l
      have hlj : c l * d j = a l * b j :=
        (by simpa [vecMulVec_apply] using congrFun (congrFun h l) j : a l * b j = c l * d j).symm
      have hratio : b j / d j = c i / a i := by
        rw [div_eq_div_iff hdj hi', mul_comm (b j) (a i), ← hij, mul_comm]
      calc
        c l = (c l * d j) / d j := (mul_div_cancel_right₀ _ hdj).symm
        _ = (a l * b j) / d j := by rw [hlj]
        _ = a l * (b j / d j) := mul_div_assoc _ _ _
        _ = (c i / a i) * a l := by rw [hratio, mul_comm]
    · ext k
      have hik : a i * b k = c i * d k := by
        simpa [vecMulVec_apply] using congrFun (congrFun h i) k
      calc
        b k = (a i * b k) / a i := (mul_div_cancel_left₀ _ hi').symm
        _ = (c i * d k) / a i := by rw [hik]
        _ = (c i / a i) * d k := mul_div_right_comm (c i) (d k) (a i)

private lemma twoParamM₁_comb_vecMulVec [Fintype n] [Fintype m]
    (A₁ B₁ C₁ : Matrix n n ℝ) (A₂ B₂ C₂ : Matrix m m ℝ)
    (lam : ℝ) (u : n → ℝ) (v : m → ℝ) :
    twoParamM₁ A₁ C₁ A₂ C₂ (vecMulVec u v) +
        lam • twoParamM₀ B₁ C₁ B₂ C₂ (vecMulVec u v) =
      vecMulVec ((A₁ + lam • B₁) *ᵥ u) (C₂ *ᵥ v) -
        vecMulVec (C₁ *ᵥ u) ((A₂ + lam • B₂) *ᵥ v) := by
  ext i j
  simp only [twoParamM₁_apply, twoParamM₀_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, mul_vecMulVec_mul_transpose, vecMulVec_apply, add_mulVec,
    smul_mulVec, Pi.add_apply, Pi.smul_apply]
  ring

private lemma twoParamM₂_comb_vecMulVec [Fintype n] [Fintype m]
    (A₁ B₁ C₁ : Matrix n n ℝ) (A₂ B₂ C₂ : Matrix m m ℝ)
    (mu : ℝ) (u : n → ℝ) (v : m → ℝ) :
    twoParamM₂ B₁ A₁ B₂ A₂ (vecMulVec u v) +
        mu • twoParamM₀ B₁ C₁ B₂ C₂ (vecMulVec u v) =
      vecMulVec (B₁ *ᵥ u) ((A₂ + mu • C₂) *ᵥ v) -
        vecMulVec ((A₁ + mu • C₁) *ᵥ u) (B₂ *ᵥ v) := by
  ext i j
  simp only [twoParamM₂_apply, twoParamM₀_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, mul_vecMulVec_mul_transpose, vecMulVec_apply, add_mulVec,
    smul_mulVec, Pi.add_apply, Pi.smul_apply]
  ring

private lemma neg_C₁_mulVec_ne_zero [Fintype n] {C₁ : Matrix n n ℝ}
    (hC₁ : (-C₁).PosDef) {u : n → ℝ} (hu : u ≠ 0) :
    C₁ *ᵥ u ≠ 0 := by
  have hpos : 0 < u ⬝ᵥ (-C₁) *ᵥ u := by
    simpa only [star_trivial] using hC₁.dotProduct_mulVec_pos hu
  intro h0
  rw [neg_mulVec, dotProduct_neg, h0, dotProduct_zero, neg_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma C₂_mulVec_ne_zero [Fintype m] {C₂ : Matrix m m ℝ}
    (hC₂ : C₂.PosDef) {v : m → ℝ} (hv : v ≠ 0) :
    C₂ *ᵥ v ≠ 0 := by
  have hpos : 0 < v ⬝ᵥ C₂ *ᵥ v := by
    simpa only [star_trivial] using hC₂.dotProduct_mulVec_pos hv
  intro h0
  rw [h0, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- For any real two-parameter eigenpair `(lam, mu, u, v)` with `(-C₁).PosDef` and `C₂.PosDef`,
the parameter `mu` is uniquely determined by both the left and right Rayleigh formulas. -/
theorem isTwoParamEigenpair_mu_eq [Fintype n] [Fintype m]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hC₁ : (-C₁).PosDef) (hC₂ : C₂.PosDef)
    {lam mu : ℝ} {u : n → ℝ} {v : m → ℝ}
    (h : IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam mu u v) :
    mu = -(u ⬝ᵥ (A₁ + lam • B₁) *ᵥ u) / (u ⬝ᵥ C₁ *ᵥ u) ∧
      mu = -(v ⬝ᵥ (A₂ + lam • B₂) *ᵥ v) / (v ⬝ᵥ C₂ *ᵥ v) := by
  rw [isTwoParamEigenpair_real_iff] at h
  rcases h with ⟨hu, hv, h1, h2⟩
  have hC₁_neg : u ⬝ᵥ C₁ *ᵥ u < 0 := by
    have hpos : 0 < u ⬝ᵥ (-C₁) *ᵥ u := by
      simpa only [star_trivial] using hC₁.dotProduct_mulVec_pos hu
    rw [neg_mulVec, dotProduct_neg] at hpos
    linarith
  have hC₂_pos : 0 < v ⬝ᵥ C₂ *ᵥ v := by
    simpa only [star_trivial] using hC₂.dotProduct_mulVec_pos hv
  have hdot1 : u ⬝ᵥ (A₁ + lam • B₁) *ᵥ u + mu * (u ⬝ᵥ C₁ *ᵥ u) = 0 := by
    have hd := congrArg (dotProduct u) h1
    simpa [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul] using hd
  have hdot2 : v ⬝ᵥ (A₂ + lam • B₂) *ᵥ v + mu * (v ⬝ᵥ C₂ *ᵥ v) = 0 := by
    have hd := congrArg (dotProduct v) h2
    simpa [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul] using hd
  refine ⟨?_, ?_⟩
  · field_simp [hC₁_neg.ne]
    linarith
  · field_simp [hC₂_pos.ne']
    linarith

/-- Under `(-C₁).PosDef` and `C₂.PosDef`, any rank-one solution `vecMulVec u v` (`u ≠ 0`, `v ≠ 0`)
to `M₁(X) + lam • M₀(X) = 0` yields a unique `mu : ℝ` such that `(lam, mu, u, v)` is a
two-parameter eigenpair. -/
theorem exists_mu_isTwoParamEigenpair_of_twoParamM₁_vecMulVec [Fintype n] [Fintype m]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hC₁ : (-C₁).PosDef) (hC₂ : C₂.PosDef)
    {lam : ℝ} {u : n → ℝ} {v : m → ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : twoParamM₁ A₁ C₁ A₂ C₂ (vecMulVec u v) +
      lam • twoParamM₀ B₁ C₁ B₂ C₂ (vecMulVec u v) = 0) :
    ∃! mu : ℝ, IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam mu u v := by
  rw [twoParamM₁_comb_vecMulVec] at h
  have heq : vecMulVec (C₁ *ᵥ u) ((A₂ + lam • B₂) *ᵥ v) =
      vecMulVec ((A₁ + lam • B₁) *ᵥ u) (C₂ *ᵥ v) := (sub_eq_zero.mp h).symm
  obtain ⟨t, ht1, ht2⟩ := exists_smul_of_vecMulVec_eq_vecMulVec
    (neg_C₁_mulVec_ne_zero hC₁ hu) (C₂_mulVec_ne_zero hC₂ hv) heq
  refine ⟨-t, ?_, ?_⟩
  · dsimp only
    rw [isTwoParamEigenpair_real_iff]
    refine ⟨hu, hv, ?_, ?_⟩
    · rw [add_mulVec, smul_mulVec, ht1, neg_smul, add_neg_cancel]
    · rw [add_mulVec, smul_mulVec, ht2, neg_smul, add_neg_cancel]
  · intro mu' hmu'
    have h_eq₁ := (isTwoParamEigenpair_mu_eq hC₁ hC₂ hmu').1
    have h_eq₂ : -t = -(u ⬝ᵥ (A₁ + lam • B₁) *ᵥ u) / (u ⬝ᵥ C₁ *ᵥ u) := by
      have hC₁_neg : u ⬝ᵥ C₁ *ᵥ u ≠ 0 := by
        have hpos : 0 < u ⬝ᵥ (-C₁) *ᵥ u := by
          simpa only [star_trivial] using hC₁.dotProduct_mulVec_pos hu
        rw [neg_mulVec, dotProduct_neg] at hpos
        linarith
      rw [ht1, dotProduct_smul, smul_eq_mul]
      field_simp [hC₁_neg]
    exact h_eq₁.trans h_eq₂.symm

/-- For nonzero `u` and `v` under `(-C₁).PosDef` and `C₂.PosDef`, `vecMulVec u v` solves
`M₁(X) + lam • M₀(X) = 0` if and only if there exists `mu : ℝ` making `(lam, mu, u, v)` a
two-parameter eigenpair. -/
theorem twoParamM₁_add_smul_twoParamM₀_vecMulVec_eq_zero_iff [Fintype n] [Fintype m]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hC₁ : (-C₁).PosDef) (hC₂ : C₂.PosDef)
    {lam : ℝ} {u : n → ℝ} {v : m → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    twoParamM₁ A₁ C₁ A₂ C₂ (vecMulVec u v) +
        lam • twoParamM₀ B₁ C₁ B₂ C₂ (vecMulVec u v) = 0 ↔
      ∃ mu : ℝ, IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam mu u v :=
  ⟨fun h ↦ let ⟨mu, hmu, _⟩ :=
      exists_mu_isTwoParamEigenpair_of_twoParamM₁_vecMulVec hC₁ hC₂ hu hv h
      ⟨mu, hmu⟩,
   fun ⟨_, hmu⟩ ↦ (isTwoParamEigenpair_implies_twoParamM₁_twoParamM₂ hmu).1⟩

/-- Symmetric counterpart for `M₂ + mu • M₀`: if `u ≠ 0`, `v ≠ 0`, `B₁ *ᵥ u ≠ 0`, `B₂ *ᵥ v ≠ 0`,
and `vecMulVec u v` solves `M₂(X) + mu • M₀(X) = 0`, then there exists a unique `lam : ℝ` making
`(lam, mu, u, v)` a two-parameter eigenpair. -/
theorem exists_lam_isTwoParamEigenpair_of_twoParamM₂_vecMulVec [Fintype n] [Fintype m]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    {mu : ℝ} {u : n → ℝ} {v : m → ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hBu : B₁ *ᵥ u ≠ 0) (hBv : B₂ *ᵥ v ≠ 0)
    (h : twoParamM₂ B₁ A₁ B₂ A₂ (vecMulVec u v) +
      mu • twoParamM₀ B₁ C₁ B₂ C₂ (vecMulVec u v) = 0) :
    ∃! lam : ℝ, IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam mu u v := by
  rw [twoParamM₂_comb_vecMulVec] at h
  have heq : vecMulVec (B₁ *ᵥ u) ((A₂ + mu • C₂) *ᵥ v) =
      vecMulVec ((A₁ + mu • C₁) *ᵥ u) (B₂ *ᵥ v) := sub_eq_zero.mp h
  obtain ⟨t, ht1, ht2⟩ := exists_smul_of_vecMulVec_eq_vecMulVec hBu hBv heq
  refine ⟨-t, ?_, ?_⟩
  · dsimp only
    rw [isTwoParamEigenpair_real_iff]
    refine ⟨hu, hv, ?_, ?_⟩
    · rw [add_mulVec, add_mulVec, smul_mulVec, smul_mulVec]
      have hsum : A₁ *ᵥ u + mu • (C₁ *ᵥ u) = t • (B₁ *ᵥ u) := by
        simpa only [add_mulVec, smul_mulVec] using ht1
      calc
        A₁ *ᵥ u + (-t) • (B₁ *ᵥ u) + mu • (C₁ *ᵥ u) =
            (A₁ *ᵥ u + mu • (C₁ *ᵥ u)) + (-t) • (B₁ *ᵥ u) := by abel
        _ = t • (B₁ *ᵥ u) + (-t) • (B₁ *ᵥ u) := by rw [hsum]
        _ = 0 := by rw [neg_smul, add_neg_cancel]
    · rw [add_mulVec, add_mulVec, smul_mulVec, smul_mulVec]
      have hsum : A₂ *ᵥ v + mu • (C₂ *ᵥ v) = t • (B₂ *ᵥ v) := by
        simpa only [add_mulVec, smul_mulVec] using ht2
      calc
        A₂ *ᵥ v + (-t) • (B₂ *ᵥ v) + mu • (C₂ *ᵥ v) =
            (A₂ *ᵥ v + mu • (C₂ *ᵥ v)) + (-t) • (B₂ *ᵥ v) := by abel
        _ = t • (B₂ *ᵥ v) + (-t) • (B₂ *ᵥ v) := by rw [hsum]
        _ = 0 := by rw [neg_smul, add_neg_cancel]
  · intro lam' hlam'
    have h1 := hlam'.eq_zero_left
    simp only [add_mulVec, smul_mulVec] at h1
    have hsum : A₁ *ᵥ u + mu • (C₁ *ᵥ u) = t • (B₁ *ᵥ u) := by
      simpa only [add_mulVec, smul_mulVec] using ht1
    have hdiff : (lam' + t) • (B₁ *ᵥ u) = 0 := by
      calc
        (lam' + t) • (B₁ *ᵥ u) = lam' • (B₁ *ᵥ u) + t • (B₁ *ᵥ u) := add_smul _ _ _
        _ = lam' • (B₁ *ᵥ u) + (A₁ *ᵥ u + mu • (C₁ *ᵥ u)) := by rw [hsum]
        _ = A₁ *ᵥ u + lam' • (B₁ *ᵥ u) + mu • (C₁ *ᵥ u) := by abel
        _ = 0 := h1
    have hscalar := (smul_eq_zero.mp hdiff).resolve_right hBu
    linarith

/-- For nonzero `u` and `v` with `B₁ *ᵥ u ≠ 0` and `B₂ *ᵥ v ≠ 0`, `vecMulVec u v` solves
`M₂(X) + mu • M₀(X) = 0` if and only if there exists `lam : ℝ` making `(lam, mu, u, v)` a
two-parameter eigenpair. -/
theorem twoParamM₂_add_smul_twoParamM₀_vecMulVec_eq_zero_iff [Fintype n] [Fintype m]
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    {mu : ℝ} {u : n → ℝ} {v : m → ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hBu : B₁ *ᵥ u ≠ 0) (hBv : B₂ *ᵥ v ≠ 0) :
    twoParamM₂ B₁ A₁ B₂ A₂ (vecMulVec u v) +
        mu • twoParamM₀ B₁ C₁ B₂ C₂ (vecMulVec u v) = 0 ↔
      ∃ lam : ℝ, IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam mu u v :=
  ⟨fun h ↦ let ⟨lam, hlam, _⟩ :=
      exists_lam_isTwoParamEigenpair_of_twoParamM₂_vecMulVec hu hv hBu hBv h
      ⟨lam, hlam⟩,
   fun ⟨_, hlam⟩ ↦ (isTwoParamEigenpair_implies_twoParamM₁_twoParamM₂ hlam).2⟩

end RankOneToTwoParam

/-! ### 4. Complete eigenspace structure for `M₁ + lam • M₀` under right-definiteness -/

section EigenspaceStructure

variable {n m : Type*} [Fintype n] [Fintype m]

private lemma congr_eigenpair_of_sylvester
    {A₁ B₁ C₁ S₁ R₁ : Matrix n n ℝ} {A₂ B₂ C₂ S₂ R₂ : Matrix m m ℝ}
    (hS₁_sq : S₁ * S₁ = -C₁) (hS₂_sq : S₂ * S₂ = C₂)
    (hSRw₁ : ∀ w : n → ℝ, S₁ *ᵥ (R₁ *ᵥ w) = w)
    (hSRw₂ : ∀ w : m → ℝ, S₂ *ᵥ (R₂ *ᵥ w) = w)
    {lam d₁ d₂ : ℝ} {w₁ : n → ℝ} {w₂ : m → ℝ}
    (hu_ne : R₁ *ᵥ w₁ ≠ 0) (hv_ne : R₂ *ᵥ w₂ ≠ 0)
    (hK₁ : (R₁ * (A₁ + lam • B₁) * R₁) *ᵥ w₁ = d₁ • w₁)
    (hK₂ : (R₂ * (A₂ + lam • B₂) * R₂) *ᵥ w₂ = d₂ • w₂)
    (hp : d₁ + d₂ = 0) :
    IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam d₁ (R₁ *ᵥ w₁) (R₂ *ᵥ w₂) := by
  rw [isTwoParamEigenpair_real_iff]
  refine ⟨hu_ne, hv_ne, ?_, ?_⟩
  · have hK₁u : (A₁ + lam • B₁) *ᵥ (R₁ *ᵥ w₁) = d₁ • (S₁ *ᵥ w₁) := by
      calc
        (A₁ + lam • B₁) *ᵥ (R₁ *ᵥ w₁) =
            S₁ *ᵥ (R₁ *ᵥ ((A₁ + lam • B₁) *ᵥ (R₁ *ᵥ w₁))) := (hSRw₁ _).symm
        _ = S₁ *ᵥ ((R₁ * (A₁ + lam • B₁) * R₁) *ᵥ w₁) := by
          simp only [Matrix.mul_assoc, ← mulVec_mulVec]
        _ = d₁ • (S₁ *ᵥ w₁) := by rw [hK₁, mulVec_smul]
    have hC₁u : C₁ *ᵥ (R₁ *ᵥ w₁) = -(S₁ *ᵥ w₁) := by
      calc
        C₁ *ᵥ (R₁ *ᵥ w₁) = -((-C₁) *ᵥ (R₁ *ᵥ w₁)) := by rw [neg_mulVec, neg_neg]
        _ = -((S₁ * S₁) *ᵥ (R₁ *ᵥ w₁)) := by rw [hS₁_sq]
        _ = -(S₁ *ᵥ (S₁ *ᵥ (R₁ *ᵥ w₁))) := by rw [mulVec_mulVec (R₁ *ᵥ w₁) S₁ S₁]
        _ = -(S₁ *ᵥ w₁) := by rw [hSRw₁ w₁]
    rw [add_mulVec, smul_mulVec, hK₁u, hC₁u, smul_neg, add_neg_cancel]
  · have hK₂v : (A₂ + lam • B₂) *ᵥ (R₂ *ᵥ w₂) = d₂ • (S₂ *ᵥ w₂) := by
      calc
        (A₂ + lam • B₂) *ᵥ (R₂ *ᵥ w₂) =
            S₂ *ᵥ (R₂ *ᵥ ((A₂ + lam • B₂) *ᵥ (R₂ *ᵥ w₂))) := (hSRw₂ _).symm
        _ = S₂ *ᵥ ((R₂ * (A₂ + lam • B₂) * R₂) *ᵥ w₂) := by
          simp only [Matrix.mul_assoc, ← mulVec_mulVec]
        _ = d₂ • (S₂ *ᵥ w₂) := by rw [hK₂, mulVec_smul]
    have hC₂v : C₂ *ᵥ (R₂ *ᵥ w₂) = S₂ *ᵥ w₂ := by
      calc
        C₂ *ᵥ (R₂ *ᵥ w₂) = (S₂ * S₂) *ᵥ (R₂ *ᵥ w₂) := by rw [hS₂_sq]
        _ = S₂ *ᵥ (S₂ *ᵥ (R₂ *ᵥ w₂)) := (mulVec_mulVec (R₂ *ᵥ w₂) S₂ S₂).symm
        _ = S₂ *ᵥ w₂ := by rw [hSRw₂ w₂]
    have hd_eq : d₁ = -d₂ := eq_neg_of_add_eq_zero_left hp
    rw [add_mulVec, smul_mulVec, hK₂v, hC₂v, hd_eq, neg_smul, add_neg_cancel]

/-- Under `IsRightDefinite`, for any `lam : ℝ`, there exist symmetric factors `S₁, S₂` with
`S₁ * S₁ = -C₁`, `S₂ * S₂ = C₂`, and a `(-C₁, C₂)`-orthonormal rank-one family
`E p = vecMulVec (u p) (v p)` (`u p ≠ 0`, `v p ≠ 0`) forming a basis of `Matrix n m ℝ` such
that:
- `Y ↦ S₁ * Y * S₂` maps `E` to a Frobenius-orthonormal basis of `Matrix n m ℝ`,
- `(u p ⬝ᵥ (-C₁) *ᵥ u p) * (v p ⬝ᵥ C₂ *ᵥ v p) = 1` and
  `(u p ⬝ᵥ (-C₁) *ᵥ u q) * (v p ⬝ᵥ C₂ *ᵥ v q) = 0` for `p ≠ q`,
- `E` is linearly independent over `ℝ`,
- every `p` in the active index set `d₁ p.1 + d₂ p.2 = 0` yields a rank-one two-parameter
  eigenpair `(lam, d₁ p.1, u p, v p)`, and
- every solution `X` of `M₁(X) + lam • M₀(X) = 0` expands in the active elements of `E`. -/
theorem exists_congr_orthonormal_rankOne_basis_of_twoParamM₁_add_smul_twoParamM₀
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂) (lam : ℝ) :
    ∃ (S₁ : Matrix n n ℝ) (S₂ : Matrix m m ℝ)
      (u : n × m → n → ℝ) (v : n × m → m → ℝ) (d₁ : n → ℝ) (d₂ : m → ℝ),
      S₁ᵀ = S₁ ∧ S₂ᵀ = S₂ ∧ S₁ * S₁ = -C₁ ∧ S₂ * S₂ = C₂ ∧
      (∀ p, u p ≠ 0 ∧ v p ≠ 0) ∧
      Orthonormal ℝ (fun p : n × m ↦ S₁ * vecMulVec (u p) (v p) * S₂) ∧
      (∀ p : n × m, (u p ⬝ᵥ (-C₁) *ᵥ u p) * (v p ⬝ᵥ C₂ *ᵥ v p) = 1) ∧
      (∀ p q : n × m, p ≠ q → (u p ⬝ᵥ (-C₁) *ᵥ u q) * (v p ⬝ᵥ C₂ *ᵥ v q) = 0) ∧
      LinearIndependent ℝ (fun p : n × m ↦ vecMulVec (u p) (v p)) ∧
      (∀ p : n × m, d₁ p.1 + d₂ p.2 = 0 →
        IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam (d₁ p.1) (u p) (v p)) ∧
      (∀ p : n × m, d₁ p.1 + d₂ p.2 = 0 →
        twoParamM₁ A₁ C₁ A₂ C₂ (vecMulVec (u p) (v p)) +
          lam • twoParamM₀ B₁ C₁ B₂ C₂ (vecMulVec (u p) (v p)) = 0) ∧
      (∀ X : Matrix n m ℝ,
        twoParamM₁ A₁ C₁ A₂ C₂ X + lam • twoParamM₀ B₁ C₁ B₂ C₂ X = 0 ↔
          ∃ c : n × m → ℝ,
            (∀ p, d₁ p.1 + d₂ p.2 ≠ 0 → c p = 0) ∧
            X = ∑ p : n × m, c p • vecMulVec (u p) (v p)) := by
  classical
  obtain ⟨S₁, R₁, S₂, R₂, hS₁_tr, hR₁_tr, hS₂_tr, hR₂_tr, hS₁_sq, hS₂_sq, _, hRSX,
    hR₁_inj, hR₂_inj, hSRw₁, hSRw₂, hK₁_herm, hK₂_herm, hcongr, h_syl_iff⟩ :=
    exists_sylvester_congr_of_isRightDefinite hRD lam
  obtain ⟨w₁, w₂, d₁, d₂, hw₁, hw₂, h_orth, h_eigMat, h_expand, h_ker_iff⟩ :=
    exists_orthonormal_rankOne_of_isHermitian_sylvester hK₁_herm hK₂_herm
  let u : n × m → n → ℝ := fun p ↦ R₁ *ᵥ w₁ p.1
  let v : n × m → m → ℝ := fun p ↦ R₂ *ᵥ w₂ p.2
  have huv_ne : ∀ p : n × m, u p ≠ 0 ∧ v p ≠ 0 := fun p ↦
    ⟨hR₁_inj (w₁ p.1) (hw₁ p.1).1, hR₂_inj (w₂ p.2) (hw₂ p.2).1⟩
  have hR_vec : ∀ p : n × m, R₁ * vecMulVec (w₁ p.1) (w₂ p.2) * R₂ = vecMulVec (u p) (v p) :=
    fun p ↦ by rw [← hR₂_tr]; exact mul_vecMulVec_mul_transpose R₁ R₂ (w₁ p.1) (w₂ p.2)
  have hS_vec : ∀ p : n × m,
      S₁ * vecMulVec (u p) (v p) * S₂ = vecMulVec (w₁ p.1) (w₂ p.2) := fun p ↦ by
    calc
      S₁ * vecMulVec (u p) (v p) * S₂ = S₁ * vecMulVec (u p) (v p) * S₂ᵀ := by rw [hS₂_tr]
      _ = vecMulVec (S₁ *ᵥ u p) (S₂ *ᵥ v p) := mul_vecMulVec_mul_transpose S₁ S₂ (u p) (v p)
      _ = vecMulVec (w₁ p.1) (w₂ p.2) := by rw [hSRw₁ (w₁ p.1), hSRw₂ (w₂ p.2)]
  have h_orth_S : Orthonormal ℝ (fun p : n × m ↦ S₁ * vecMulVec (u p) (v p) * S₂) := by
    simpa only [hS_vec] using h_orth
  have h_metric_inner : ∀ p q : n × m,
      (u p ⬝ᵥ (-C₁) *ᵥ u q) * (v p ⬝ᵥ C₂ *ᵥ v q) =
        ⟪vecMulVec (w₁ p.1) (w₂ p.2), vecMulVec (w₁ q.1) (w₂ q.2)⟫_ℝ := fun p q ↦ by
    have h1 : u p ⬝ᵥ (-C₁) *ᵥ u q = w₁ p.1 ⬝ᵥ w₁ q.1 := by
      rw [← hS₁_sq, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hS₁_tr,
        hSRw₁ (w₁ p.1), hSRw₁ (w₁ q.1)]
    have h2 : v p ⬝ᵥ C₂ *ᵥ v q = w₂ p.2 ⬝ᵥ w₂ q.2 := by
      rw [← hS₂_sq, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hS₂_tr,
        hSRw₂ (w₂ p.2), hSRw₂ (w₂ q.2)]
    rw [h1, h2, ← frobenius_real_inner_vecMulVec]
  have h_metric_norm : ∀ p : n × m, (u p ⬝ᵥ (-C₁) *ᵥ u p) * (v p ⬝ᵥ C₂ *ᵥ v p) = 1 :=
    fun p ↦ by rw [h_metric_inner p p]; simpa using orthonormal_iff_ite.mp h_orth p p
  have h_metric_orth : ∀ p q : n × m, p ≠ q →
      (u p ⬝ᵥ (-C₁) *ᵥ u q) * (v p ⬝ᵥ C₂ *ᵥ v q) = 0 := fun p q hpq ↦ by
    rw [h_metric_inner p q]
    simpa [hpq] using orthonormal_iff_ite.mp h_orth p q
  have h_linIndep : LinearIndependent ℝ (fun p : n × m ↦ vecMulVec (u p) (v p)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc q
    have h0 := congrArg (fun X : Matrix n m ℝ ↦
      ⟪vecMulVec (w₁ q.1) (w₂ q.2), S₁ * X * S₂⟫_ℝ) hc
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hS_vec,
      inner_sum, frobenius_real_inner_smul_right, Matrix.mul_zero, Matrix.zero_mul,
      inner_zero_right] at h0
    simpa [orthonormal_iff_ite.mp h_orth q] using h0
  have hM_eig : ∀ p : n × m, d₁ p.1 + d₂ p.2 = 0 →
      twoParamM₁ A₁ C₁ A₂ C₂ (vecMulVec (u p) (v p)) +
        lam • twoParamM₀ B₁ C₁ B₂ C₂ (vecMulVec (u p) (v p)) = 0 := fun p hp ↦ by
    rw [h_syl_iff, hS_vec p, h_eigMat p.1 p.2, hp, zero_smul]
  have hpair_eig : ∀ p : n × m, d₁ p.1 + d₂ p.2 = 0 →
      IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam (d₁ p.1) (u p) (v p) := fun p hp ↦
    congr_eigenpair_of_sylvester hS₁_sq hS₂_sq hSRw₁ hSRw₂ (huv_ne p).1 (huv_ne p).2
      (hw₁ p.1).2 (hw₂ p.2).2 hp
  refine ⟨S₁, S₂, u, v, d₁, d₂, hS₁_tr, hS₂_tr, hS₁_sq, hS₂_sq, huv_ne, h_orth_S,
    h_metric_norm, h_metric_orth, h_linIndep, hpair_eig, hM_eig, fun X ↦ ?_⟩
  constructor
  · intro hX
    let Y : Matrix n m ℝ := S₁ * X * S₂
    have hY : (R₁ * (A₁ + lam • B₁) * R₁) * Y + Y * (R₂ * (A₂ + lam • B₂) * R₂) = 0 :=
      (h_syl_iff X).mp hX
    refine ⟨fun p ↦ ⟪vecMulVec (w₁ p.1) (w₂ p.2), Y⟫_ℝ, (h_ker_iff Y).mp hY, ?_⟩
    calc
      X = R₁ * Y * R₂ := (hRSX X).symm
      _ = R₁ * (∑ p : n × m,
            ⟪vecMulVec (w₁ p.1) (w₂ p.2), Y⟫_ℝ • vecMulVec (w₁ p.1) (w₂ p.2)) * R₂ := by
        rw [← h_expand Y]
      _ = ∑ p : n × m, ⟪vecMulVec (w₁ p.1) (w₂ p.2), Y⟫_ℝ • vecMulVec (u p) (v p) := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Matrix.mul_smul, Matrix.smul_mul, hR_vec p]
  · rintro ⟨c, hc, rfl⟩
    rw [twoParamM₁_apply, twoParamM₀_apply]
    simp_rw [Matrix.mul_sum, Matrix.sum_mul]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hlin : (A₁ * (c p • vecMulVec (u p) (v p)) * C₂ᵀ -
        C₁ * (c p • vecMulVec (u p) (v p)) * A₂ᵀ) +
        lam • (B₁ * (c p • vecMulVec (u p) (v p)) * C₂ᵀ -
          C₁ * (c p • vecMulVec (u p) (v p)) * B₂ᵀ) =
        c p • (twoParamM₁ A₁ C₁ A₂ C₂ (vecMulVec (u p) (v p)) +
          lam • twoParamM₀ B₁ C₁ B₂ C₂ (vecMulVec (u p) (v p))) := by
      rw [twoParamM₁_apply, twoParamM₀_apply]
      simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_comm lam (c p), ← smul_add]
    rw [hlin]
    by_cases hp : d₁ p.1 + d₂ p.2 = 0
    · rw [hM_eig p hp, smul_zero]
    · rw [hc p hp, zero_smul]

/-- Under `IsRightDefinite`, every matrix `X` solving
`twoParamM₁ A₁ C₁ A₂ C₂ X + lam • twoParamM₀ B₁ C₁ B₂ C₂ X = 0` is a finite linear combination
of rank-one two-parameter eigenvectors `vecMulVec (u p) (v p)` (`u p ≠ 0`, `v p ≠ 0`) with
`IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam (mu p) (u p) (v p)`. -/
theorem exists_rankOne_sum_of_twoParamM₁_add_smul_twoParamM₀_eq_zero
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂) (lam : ℝ) (X : Matrix n m ℝ)
    (hX : twoParamM₁ A₁ C₁ A₂ C₂ X + lam • twoParamM₀ B₁ C₁ B₂ C₂ X = 0) :
    ∃ (s : Finset (n × m)) (c : n × m → ℝ) (mu : n × m → ℝ)
      (u : n × m → n → ℝ) (v : n × m → m → ℝ),
      (∀ p ∈ s, u p ≠ 0 ∧ v p ≠ 0 ∧
        IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam (mu p) (u p) (v p) ∧
        twoParamM₁ A₁ C₁ A₂ C₂ (vecMulVec (u p) (v p)) +
          lam • twoParamM₀ B₁ C₁ B₂ C₂ (vecMulVec (u p) (v p)) = 0) ∧
      X = ∑ p ∈ s, c p • vecMulVec (u p) (v p) := by
  classical
  obtain ⟨_, _, u, v, d₁, d₂, _, _, _, _, huv_ne, _, _, _, _, hpair_eig, hM_eig, h_iff⟩ :=
    exists_congr_orthonormal_rankOne_basis_of_twoParamM₁_add_smul_twoParamM₀ hRD lam
  obtain ⟨c, hc, hX_sum⟩ := (h_iff X).mp hX
  let s : Finset (n × m) := Finset.univ.filter (fun p ↦ d₁ p.1 + d₂ p.2 = 0)
  refine ⟨s, c, fun p ↦ d₁ p.1, u, v, ?_, ?_⟩
  · intro p hp
    have hp0 : d₁ p.1 + d₂ p.2 = 0 := (Finset.mem_filter.mp hp).2
    exact ⟨(huv_ne p).1, (huv_ne p).2, hpair_eig p hp0, hM_eig p hp0⟩
  · rw [hX_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p ↦ d₁ p.1 + d₂ p.2 = 0)]
    have hzero : ∑ p ∈ Finset.univ.filter (fun p : n × m ↦ ¬ d₁ p.1 + d₂ p.2 = 0),
        c p • vecMulVec (u p) (v p) = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by
        rw [hc p (Finset.mem_filter.mp hp).2, zero_smul]
    rw [hzero, add_zero]

/-- Under `IsRightDefinite`, a matrix `X : Matrix n m ℝ` solves `M₁(X) + lam • M₀(X) = 0` if and
only if it lies in the `ℝ`-linear span of rank-one two-parameter eigenvectors at `lam`. -/
theorem mem_span_rankOne_iff_twoParamM₁_add_smul_twoParamM₀_eq_zero
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂) (lam : ℝ) (X : Matrix n m ℝ) :
    X ∈ Submodule.span ℝ { Y : Matrix n m ℝ |
        ∃ (mu : ℝ) (u : n → ℝ) (v : m → ℝ), u ≠ 0 ∧ v ≠ 0 ∧ Y = vecMulVec u v ∧
          IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam mu u v } ↔
      twoParamM₁ A₁ C₁ A₂ C₂ X + lam • twoParamM₀ B₁ C₁ B₂ C₂ X = 0 := by
  constructor
  · intro hmem
    induction hmem using Submodule.span_induction with
    | mem Y hY =>
      obtain ⟨mu, u, v, -, -, rfl, huv⟩ := hY
      exact (isTwoParamEigenpair_implies_twoParamM₁_twoParamM₂ huv).1
    | zero =>
      simp [twoParamM₁_apply, twoParamM₀_apply]
    | add Y Z _ _ hY hZ =>
      rw [twoParamM₁_add, twoParamM₀_add, smul_add]
      calc
        twoParamM₁ A₁ C₁ A₂ C₂ Y + twoParamM₁ A₁ C₁ A₂ C₂ Z +
            (lam • twoParamM₀ B₁ C₁ B₂ C₂ Y + lam • twoParamM₀ B₁ C₁ B₂ C₂ Z) =
            (twoParamM₁ A₁ C₁ A₂ C₂ Y + lam • twoParamM₀ B₁ C₁ B₂ C₂ Y) +
              (twoParamM₁ A₁ C₁ A₂ C₂ Z + lam • twoParamM₀ B₁ C₁ B₂ C₂ Z) := by abel
        _ = 0 := by rw [hY, hZ, add_zero]
    | smul a Y _ hY =>
      rw [twoParamM₁_smul, twoParamM₀_smul, smul_comm lam a, ← smul_add, hY, smul_zero]
  · intro hX
    obtain ⟨s, c, mu, u, v, hs, rfl⟩ :=
      exists_rankOne_sum_of_twoParamM₁_add_smul_twoParamM₀_eq_zero hRD lam X hX
    refine Submodule.sum_mem _ fun p hp ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨mu p, u p, v p, (hs p hp).1, (hs p hp).2.1, rfl, (hs p hp).2.2.1⟩

/-- Under `IsRightDefinite`, `X` solves `M₁(X) + lam • M₀(X) = 0` if and only if `X` lies in the
`ℝ`-span of rank-`1` solutions to `M₁(Y) + lam • M₀(Y) = 0`. -/
theorem mem_span_rank_eq_one_iff_twoParamM₁_add_smul_twoParamM₀_eq_zero
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂) (lam : ℝ) (X : Matrix n m ℝ) :
    X ∈ Submodule.span ℝ { Y : Matrix n m ℝ |
        Y.rank = 1 ∧ twoParamM₁ A₁ C₁ A₂ C₂ Y + lam • twoParamM₀ B₁ C₁ B₂ C₂ Y = 0 } ↔
      twoParamM₁ A₁ C₁ A₂ C₂ X + lam • twoParamM₀ B₁ C₁ B₂ C₂ X = 0 := by
  have hset : { Y : Matrix n m ℝ |
      ∃ (mu : ℝ) (u : n → ℝ) (v : m → ℝ), u ≠ 0 ∧ v ≠ 0 ∧ Y = vecMulVec u v ∧
        IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam mu u v } =
      { Y : Matrix n m ℝ |
        Y.rank = 1 ∧ twoParamM₁ A₁ C₁ A₂ C₂ Y + lam • twoParamM₀ B₁ C₁ B₂ C₂ Y = 0 } := by
    ext Y
    constructor
    · rintro ⟨mu, u, v, hu, hv, rfl, huv⟩
      exact ⟨(rank_vecMulVec_eq_one_iff u v).mpr ⟨hu, hv⟩,
        (isTwoParamEigenpair_implies_twoParamM₁_twoParamM₂ huv).1⟩
    · rintro ⟨hr, hY⟩
      obtain ⟨u, v, hu, hv, rfl⟩ := (rank_eq_one_iff_exists_vecMulVec Y).mp hr
      obtain ⟨mu, hmu, _⟩ := exists_mu_isTwoParamEigenpair_of_twoParamM₁_vecMulVec
        hRD.posDef_neg_C₁ hRD.posDef_C₂ hu hv hY
      exact ⟨mu, u, v, hu, hv, rfl, hmu⟩
  rw [← hset]
  exact mem_span_rankOne_iff_twoParamM₁_add_smul_twoParamM₀_eq_zero hRD lam X

/-- **Rank-one spanning of generalized tensor eigenspaces**: under `IsRightDefinite`, any nonzero
eigenvector `X` of `M₁(X) + lam • M₀(X) = 0` is either a rank-one two-parameter eigenvector at
`lam`, or a finite linear combination of rank-one two-parameter eigenvectors at `lam`. -/
theorem twoParamM₁_add_smul_twoParamM₀_rank_one_or_sum
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂) {lam : ℝ} {X : Matrix n m ℝ} (hX_ne : X ≠ 0)
    (hX : twoParamM₁ A₁ C₁ A₂ C₂ X + lam • twoParamM₀ B₁ C₁ B₂ C₂ X = 0) :
    (X.rank = 1 ∧ ∃ (mu : ℝ) (u : n → ℝ) (v : m → ℝ),
      X = vecMulVec u v ∧ IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam mu u v) ∨
    (2 ≤ X.rank ∧ ∃ (s : Finset (n × m)) (c : n × m → ℝ) (mu : n × m → ℝ)
      (u : n × m → n → ℝ) (v : n × m → m → ℝ),
      (∀ p ∈ s, u p ≠ 0 ∧ v p ≠ 0 ∧
        IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ lam (mu p) (u p) (v p)) ∧
      X = ∑ p ∈ s, c p • vecMulVec (u p) (v p)) := by
  by_cases hr0 : X.rank = 0
  · exfalso
    have hmul0 : X.mulVecLin = 0 := by
      rw [← LinearMap.range_eq_bot]
      exact Submodule.finrank_eq_zero.mp hr0
    apply hX_ne
    ext i j
    classical
    have hcol : X.mulVecLin (Pi.single j 1) i = 0 := by rw [hmul0]; rfl
    simpa [mulVec, dotProduct, Pi.single_apply] using hcol
  · by_cases hr1 : X.rank = 1
    · left
      obtain ⟨u, v, hu, hv, rfl⟩ := (rank_eq_one_iff_exists_vecMulVec X).mp hr1
      obtain ⟨mu, hmu, _⟩ := exists_mu_isTwoParamEigenpair_of_twoParamM₁_vecMulVec
        hRD.posDef_neg_C₁ hRD.posDef_C₂ hu hv hX
      exact ⟨hr1, mu, u, v, rfl, hmu⟩
    · right
      obtain ⟨s, c, mu, u, v, hs, hsum⟩ :=
        exists_rankOne_sum_of_twoParamM₁_add_smul_twoParamM₀_eq_zero hRD lam X hX
      exact ⟨by omega, s, c, mu, u, v, fun p hp ↦
        ⟨(hs p hp).1, (hs p hp).2.1, (hs p hp).2.2.1⟩, hsum⟩

/-- Under `IsRightDefinite`, if `lam : ℝ` is a generalized eigenvalue of `(M₁, M₀)` (i.e., there
exists nonzero `X` with `M₁(X) + lam • M₀(X) = 0`), then there exists `mu : ℝ` such that
`(lam, mu)` is a two-parameter eigenvalue. -/
theorem twoParamM₁_eigenvalue_implies_isTwoParamEigenvalue
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂) {lam : ℝ}
    {X : Matrix n m ℝ} (hX_ne : X ≠ 0)
    (hX : twoParamM₁ A₁ C₁ A₂ C₂ X + lam • twoParamM₀ B₁ C₁ B₂ C₂ X = 0) :
    ∃ mu : ℝ, IsTwoParamEigenvalue A₁ B₁ C₁ A₂ B₂ C₂ lam mu := by
  obtain ⟨s, c, mu, u, v, hs, hsum⟩ :=
    exists_rankOne_sum_of_twoParamM₁_add_smul_twoParamM₀_eq_zero hRD lam X hX
  have hs_ne : s.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum
    exact hX_ne hsum
  obtain ⟨p, hp⟩ := hs_ne
  exact ⟨mu p, IsTwoParamEigenvalue.of_eigenpair (hs p hp).2.2.1⟩

/-- Under `IsRightDefinite`, `lam : ℝ` is a generalized eigenvalue of `M₁(X) + lam • M₀(X) = 0`
if and only if there exists `mu : ℝ` such that `(lam, mu)` is a real two-parameter eigenvalue. -/
theorem exists_ne_zero_twoParamM₁_add_smul_twoParamM₀_eq_zero_iff
    {A₁ B₁ C₁ : Matrix n n ℝ} {A₂ B₂ C₂ : Matrix m m ℝ}
    (hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂) (lam : ℝ) :
    (∃ X : Matrix n m ℝ, X ≠ 0 ∧
      twoParamM₁ A₁ C₁ A₂ C₂ X + lam • twoParamM₀ B₁ C₁ B₂ C₂ X = 0) ↔
      ∃ mu : ℝ, IsTwoParamEigenvalue A₁ B₁ C₁ A₂ B₂ C₂ lam mu := by
  constructor
  · rintro ⟨X, hX_ne, hX⟩
    exact twoParamM₁_eigenvalue_implies_isTwoParamEigenvalue hRD hX_ne hX
  · rintro ⟨mu, hmu⟩
    obtain ⟨u, v, huv⟩ := isTwoParamEigenvalue_iff.mp hmu
    exact ⟨vecMulVec u v, vecMulVec_ne_zero_rect huv.ne_zero_left huv.ne_zero_right,
      (isTwoParamEigenpair_implies_twoParamM₁_twoParamM₂ huv).1⟩

end EigenspaceStructure

/-! ### 5. Non-diagonal `Fin 2` non-vacuity witness -/

section FinTwoWitness

private lemma fin_two_non_diag_posDef_witness :
    (Matrix.of (fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1)).PosDef := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun i j : Fin 2 ↦ if i = j then 2 else 1)
  refine PosDef.of_dotProduct_mulVec_pos
    (by ext i j; fin_cases i <;> fin_cases j <;> simp) fun x hx ↦ ?_
  have hx01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    ext i
    fin_cases i <;> simp [h.1, h.2]
  have hval : star x ⬝ᵥ C *ᵥ x = (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
    simp only [C, star_trivial, dotProduct, mulVec, Fin.sum_univ_two, of_apply]
    norm_num
    ring
  change 0 < star x ⬝ᵥ C *ᵥ x
  rw [hval]
  rcases hx01 with h0 | h1
  · nlinarith [sq_nonneg (x 0 + x 1), sq_pos_of_ne_zero h0, sq_nonneg (x 1)]
  · nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_pos_of_ne_zero h1]

/-- Explicit non-diagonal `Fin 2` witness satisfying `IsRightDefinite`, together with a
rank-`2` eigenvector `X` of `M₁(X) + 2 • M₀(X) = 0` decomposing as the sum of two rank-one
two-parameter eigenpairs `(2, 1, ![1, 0], ![0, 1])` and `(2, -1, ![1, -2], ![2, -1])`. -/
theorem twoParam_tensorEigenspace_fin_two_witness :
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 6 else 3) else 3
    let B₁ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then (-2) else (-1)
    let C₁ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then (-2) else (-1)
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 5 else 1) else (if j = 0 then 1 else 2)
    let B₂ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then (-2) else (-1)
    let C₂ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then 2 else 1
    let u₁ : Fin 2 → ℝ := ![1, 0]
    let v₁ : Fin 2 → ℝ := ![0, 1]
    let u₂ : Fin 2 → ℝ := ![1, -2]
    let v₂ : Fin 2 → ℝ := ![2, -1]
    let X : Matrix (Fin 2) (Fin 2) ℝ := vecMulVec u₁ v₁ + vecMulVec u₂ v₂
    IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂ ∧
      X.rank = 2 ∧
      twoParamM₁ A₁ C₁ A₂ C₂ X + (2 : ℝ) • twoParamM₀ B₁ C₁ B₂ C₂ X = 0 ∧
      IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ (2 : ℝ) 1 u₁ v₁ ∧
      IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ (2 : ℝ) (-1) u₂ v₂ := by
  intro A₁ B₁ C₁ A₂ B₂ C₂ u₁ v₁ u₂ v₂ X
  have hC₂_pos : C₂.PosDef := fin_two_non_diag_posDef_witness
  have hnegC₁_eq : -C₁ = C₂ := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [C₁, C₂]
  have hK_eq : C₁ ⊗ₖ B₂ - B₁ ⊗ₖ C₂ = (2 : ℝ) • (C₂ ⊗ₖ C₂) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      norm_num [B₁, C₁, B₂, C₂, kroneckerMap_apply]
  have hRD : IsRightDefinite A₁ B₁ C₁ A₂ B₂ C₂ := by
    refine ⟨?_, ?_, ?_, ?_, hnegC₁_eq ▸ hC₂_pos, hC₂_pos, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [A₁]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [B₁]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [A₂]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [B₂]
    · rw [hK_eq]
      exact (hC₂_pos.kronecker hC₂_pos).smul two_pos
  have hdetX : X.det ≠ 0 := by
    have hdet : X.det = 4 := by
      rw [Matrix.det_fin_two]
      simp [X, u₁, v₁, u₂, v₂]
      norm_num
    rw [hdet]
    norm_num
  have hrankX : X.rank = 2 := by
    simpa only [Fintype.card_fin] using rank_of_det_ne_zero hdetX
  have hp1 : IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ (2 : ℝ) 1 u₁ v₁ := by
    rw [isTwoParamEigenpair_real_iff]
    refine ⟨fun h ↦ by have h0 := congrFun h 0; simp [u₁] at h0,
      fun h ↦ by have h1 := congrFun h 1; simp [v₁] at h1, ?_, ?_⟩
    · ext i; fin_cases i <;>
        (simp [A₁, B₁, C₁, u₁, mulVec, dotProduct, Fin.sum_univ_two]; norm_num)
    · ext i; fin_cases i <;>
        (simp [A₂, B₂, C₂, v₁, mulVec, dotProduct, Fin.sum_univ_two]; norm_num)
  have hp2 : IsTwoParamEigenpair A₁ B₁ C₁ A₂ B₂ C₂ (2 : ℝ) (-1) u₂ v₂ := by
    rw [isTwoParamEigenpair_real_iff]
    refine ⟨fun h ↦ by have h0 := congrFun h 0; simp [u₂] at h0,
      fun h ↦ by have h1 := congrFun h 1; simp [v₂] at h1, ?_, ?_⟩
    · ext i; fin_cases i <;>
        norm_num [A₁, B₁, C₁, u₂, mulVec, dotProduct, Fin.sum_univ_two]
    · ext i; fin_cases i <;>
        norm_num [A₂, B₂, C₂, v₂, mulVec, dotProduct, Fin.sum_univ_two]
  have hXeq : twoParamM₁ A₁ C₁ A₂ C₂ X + (2 : ℝ) • twoParamM₀ B₁ C₁ B₂ C₂ X = 0 := by
    have h1 := (isTwoParamEigenpair_implies_twoParamM₁_twoParamM₂ hp1).1
    have h2 := (isTwoParamEigenpair_implies_twoParamM₁_twoParamM₂ hp2).1
    rw [twoParamM₁_add, twoParamM₀_add, smul_add]
    calc
      twoParamM₁ A₁ C₁ A₂ C₂ (vecMulVec u₁ v₁) + twoParamM₁ A₁ C₁ A₂ C₂ (vecMulVec u₂ v₂) +
          ((2 : ℝ) • twoParamM₀ B₁ C₁ B₂ C₂ (vecMulVec u₁ v₁) +
            (2 : ℝ) • twoParamM₀ B₁ C₁ B₂ C₂ (vecMulVec u₂ v₂)) =
          (twoParamM₁ A₁ C₁ A₂ C₂ (vecMulVec u₁ v₁) +
            (2 : ℝ) • twoParamM₀ B₁ C₁ B₂ C₂ (vecMulVec u₁ v₁)) +
          (twoParamM₁ A₁ C₁ A₂ C₂ (vecMulVec u₂ v₂) +
            (2 : ℝ) • twoParamM₀ B₁ C₁ B₂ C₂ (vecMulVec u₂ v₂)) := by abel
      _ = 0 := by rw [h1, h2, add_zero]
  exact ⟨hRD, hrankX, hXeq, hp1, hp2⟩

end FinTwoWitness

end Papers.arxiv_2008_03385
