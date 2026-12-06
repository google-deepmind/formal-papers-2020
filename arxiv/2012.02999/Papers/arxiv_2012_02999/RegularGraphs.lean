module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Arrigo, Desmond J. Higham, Vanni
   Noferini, "A Theory for Backtrack-Downweighted Walks", arXiv:2012.02999v1,
   https://arxiv.org/abs/2012.02999v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import Papers.arxiv_2012_02999.ResolventKatz

import Papers.arxiv_2012_02999.GraphExamples

/-!
# Regular Undirected Graphs and BTDW Singularity

This module formalizes the regular-graph portion of Section 5 (lines 978–998) of Francesca Arrigo,
Desmond J. Higham, and Vanni Noferini, *A Theory for Backtrack-Downweighted Walks*
(`btdws_arxiv.tex`, `arXiv:2012.02999v1`), built on Mathlib's
`SimpleGraph.IsRegularOfDegree`, `Papers/arxiv_2012_02999/GraphExamples.lean`, and
`Papers/arxiv_2012_02999/ResolventKatz.lean`:

1. **Regular undirected graphs and uniform BTDW Katz centrality**:
   For any finite `d`-regular simple graph `G` (`G.IsRegularOfDegree d`),
   `Papers.arxiv_2012_02999.returnDegMatrix_toDigraph_of_isRegularOfDegree` proves `Δ = d • 1` and
   `adjSpectralRadius_of_isRegularOfDegree` proves `G.adjSpectralRadius = d`.
   The all-ones vector is an eigenvector of every backtrack-downweighted walk matrix
   `G.toDigraph.backtrackWalkMatrix θ k`
   (`Papers.arxiv_2012_02999.backtrackWalkMatrix_toDigraph_mulVec_one_of_isRegularOfDegree`) and of
   `Papers.arxiv_2012_02999.btdwPolyMatrix G.toDigraph θ α`
   (`Papers.arxiv_2012_02999.btdwPolyMatrix_toDigraph_mulVec_one_of_isRegularOfDegree`).
   Consequently, whenever `1 - (d - 1 + θ) * α ≠ 0` (and in particular across `θ ∈ [0, 1]`,
   `0 ≤ α < d⁻¹`), every vertex receives uniform centrality
   `(1 + (1 - θ) * α) / (1 - (d - 1 + θ) * α)`.
2. **Coefficient matrix singularity at `α = (d - 1 + θ)⁻¹`**:
   Assuming `[Nonempty V]` and `(d : R) - 1 + θ ≠ 0`,
   `Papers.arxiv_2012_02999.not_isUnit_btdwPolyMatrix_toDigraph_of_isRegularOfDegree` and
   `det_btdwPolyMatrix_toDigraph_eq_zero_of_isRegularOfDegree` establish that
   `btdwPolyMatrix G.toDigraph θ ((d - 1 + θ)⁻¹)` annihilates `1`, hence is singular with zero
   determinant.

## Main declarations

- `Papers.arxiv_2012_02999.returnDegMatrix_toDigraph_of_isRegularOfDegree`
- `Papers.arxiv_2012_02999.adjSpectralRadius_of_isRegularOfDegree`
- `Papers.arxiv_2012_02999.backtrackWalkMatrix_toDigraph_mulVec_one_of_isRegularOfDegree`
- `Papers.arxiv_2012_02999.btdwPolyMatrix_toDigraph_mulVec_one_of_isRegularOfDegree`
- `Papers.arxiv_2012_02999.btdwPolyMatrix_toDigraph_mulVec_const_solves_of_isRegularOfDegree`
- `Papers.arxiv_2012_02999.btdwKatzCentrality_toDigraph_of_isRegularOfDegree`
- `Papers.arxiv_2012_02999.not_isUnit_btdwPolyMatrix_toDigraph_of_isRegularOfDegree`
- `Papers.arxiv_2012_02999.det_btdwPolyMatrix_toDigraph_eq_zero_of_isRegularOfDegree`

## Source correspondence

- `btdws_arxiv.tex`:
  - Section 5 (lines 978–998):
    `Papers.arxiv_2012_02999.returnDegMatrix_toDigraph_of_isRegularOfDegree`,
    `Papers.arxiv_2012_02999.adjSpectralRadius_of_isRegularOfDegree`,
    `Papers.arxiv_2012_02999.backtrackWalkMatrix_toDigraph_mulVec_one_of_isRegularOfDegree`,
    `Papers.arxiv_2012_02999.btdwPolyMatrix_toDigraph_mulVec_one_of_isRegularOfDegree`,
    `Papers.arxiv_2012_02999.btdwPolyMatrix_toDigraph_mulVec_const_solves_of_isRegularOfDegree`,
    `Papers.arxiv_2012_02999.btdwKatzCentrality_toDigraph_of_isRegularOfDegree`,
    `Papers.arxiv_2012_02999.not_isUnit_btdwPolyMatrix_toDigraph_of_isRegularOfDegree`,
    `Papers.arxiv_2012_02999.det_btdwPolyMatrix_toDigraph_eq_zero_of_isRegularOfDegree`.
-/

@[expose] public section

open Filter Finset Function
open scoped Matrix

namespace Papers.arxiv_2012_02999

/-! ### Regular Undirected Graphs and Coefficient Singularity (Section 5, lines 978–998) -/

section RegularGraph

/-- On a `d`-regular simple graph `G` (`G.IsRegularOfDegree d`), the return-degree diagonal matrix
of `G.toDigraph` is the scalar matrix `(d : R) • 1` over any semiring `R`. -/
theorem returnDegMatrix_toDigraph_of_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : G.IsRegularOfDegree d) (R : Type*)
    [Semiring R] :
    G.toDigraph.returnDegMatrix R = (d : R) • (1 : Matrix V V R) := by
  rw [Digraph.returnDegMatrix_toDigraph G R]
  ext u v
  simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hd.degree_eq]
  split_ifs <;> simp

/-- For any nonempty finite `d`-regular simple graph `G`, the adjacency spectral radius equals `d`.
-/
theorem adjSpectralRadius_of_isRegularOfDegree {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : G.IsRegularOfDegree d) :
    G.adjSpectralRadius = (d : ℝ) := by
  have hnn : ∀ i j, 0 ≤ G.adjMatrix ℝ i j := fun i j ↦ by
    simp only [SimpleGraph.adjMatrix_apply]
    split_ifs <;> norm_num
  have heig : G.adjMatrix ℝ *ᵥ (1 : V → ℝ) = (d : ℝ) • (1 : V → ℝ) := by
    ext v
    simpa [Pi.one_apply, Pi.smul_apply, smul_eq_mul] using
      G.adjMatrix_mulVec_const_apply_of_regular hd (α := ℝ) (a := 1) (v := v)
  rw [G.adjSpectralRadius_def]
  exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hnn (fun _ ↦ zero_lt_one) heig

/-- On any finite `d`-regular simple graph `G` over a commutative ring `R`, the all-ones vector
is an eigenvector of every backtrack-downweighted walk matrix `G.toDigraph.backtrackWalkMatrix θ k`
(whose eigenvalues are determined recursively by `1`, `d`, and `d ^ 2 - (1 - θ) * d`). -/
theorem backtrackWalkMatrix_toDigraph_mulVec_one_of_isRegularOfDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : G.IsRegularOfDegree d)
    {R : Type*} [CommRing R] (θ : R) :
    ∀ k : ℕ, ∃ c : R, G.toDigraph.backtrackWalkMatrix θ k *ᵥ (1 : V → R) = c • (1 : V → R) := by
  classical
  have hA1 : G.adjMatrix R *ᵥ (1 : V → R) = (d : R) • (1 : V → R) := by
    ext v
    simpa [Pi.one_apply, Pi.smul_apply, smul_eq_mul] using
      G.adjMatrix_mulVec_const_apply_of_regular hd (α := R) (a := 1) (v := v)
  have hΔ1 : (Matrix.diagonal fun u : V ↦ (G.degree u : R)) *ᵥ (1 : V → R) =
      (d : R) • (1 : V → R) := by
    ext v
    simp [Matrix.mulVec_diagonal, hd.degree_eq]
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | _ | m
    · refine ⟨1, ?_⟩
      rw [Digraph.backtrackWalkMatrix_zero, Matrix.one_mulVec, one_smul]
    · refine ⟨d, ?_⟩
      rw [Digraph.backtrackWalkMatrix_one, G.adjMatrix_toDigraph, hA1]
    · refine ⟨(d : R) ^ 2 - (1 - θ) * (d : R), ?_⟩
      rw [Digraph.backtrackWalkMatrix_two, G.adjMatrix_toDigraph,
        Digraph.returnDegMatrix_toDigraph, Matrix.sub_mulVec, Matrix.smul_mulVec, sq,
        ← Matrix.mulVec_mulVec, hA1, Matrix.mulVec_smul, hA1, hΔ1, smul_smul, smul_smul,
        ← sub_smul, ← sq]
    · obtain ⟨_, _⟩ := ih m (by omega)
      obtain ⟨c₁, hc₁⟩ := ih (m + 1) (by omega)
      obtain ⟨c₂, hc₂⟩ := ih (m + 2) (by omega)
      refine ⟨c₂ * (d : R) + (1 - θ) * (c₁ * (1 - θ - (d : R))), ?_⟩
      rw [G.backtrackWalkMatrix_toDigraph_add_three θ m, Matrix.add_mulVec, Matrix.smul_mulVec,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hA1, Matrix.mulVec_smul, hc₂,
        Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hΔ1, ← sub_smul,
        Matrix.mulVec_smul, hc₁, smul_smul, smul_smul, smul_smul, ← add_smul]
      congr 1
      ring

/-- Action of the BTDW resolvent polynomial matrix on the all-ones vector for a finite `d`-regular
simple graph `G` over a commutative ring `R`:
`btdwPolyMatrix G.toDigraph θ α *ᵥ 1 = ((1 - (1 - θ) * α) * (1 - (d - 1 + θ) * α)) • 1`. -/
theorem btdwPolyMatrix_toDigraph_mulVec_one_of_isRegularOfDegree {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : G.IsRegularOfDegree d)
    {R : Type*} [CommRing R] (θ α : R) :
    btdwPolyMatrix G.toDigraph θ α *ᵥ (1 : V → R) =
      ((1 - (1 - θ) * α) * (1 - ((d : R) - 1 + θ) * α)) • (1 : V → R) := by
  have hA1 : G.adjMatrix R *ᵥ (1 : V → R) = (d : R) • (1 : V → R) := by
    ext v
    simpa [Pi.one_apply, Pi.smul_apply, smul_eq_mul] using
      G.adjMatrix_mulVec_const_apply_of_regular hd (α := R) (a := 1) (v := v)
  have hΔ1 : (Matrix.diagonal fun u : V ↦ (G.degree u : R)) *ᵥ (1 : V → R) =
      (d : R) • (1 : V → R) := by
    ext v
    simp [Matrix.mulVec_diagonal, hd.degree_eq]
  rw [btdwPolyMatrix_toDigraph, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, hA1, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, hΔ1, smul_smul]
  ext v
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
  ring

/-- Constant solution of the BTDW Katz linear system on any `d`-regular simple graph over a field
`R`: whenever `1 - (d - 1 + θ) * α ≠ 0`, the uniform vector
`((1 + (1 - θ) * α) / (1 - (d - 1 + θ) * α)) • 1` solves
`btdwPolyMatrix G.toDigraph θ α *ᵥ y = (1 - (1 - θ) ^ 2 * α ^ 2) • 1`. -/
theorem btdwPolyMatrix_toDigraph_mulVec_const_solves_of_isRegularOfDegree {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : G.IsRegularOfDegree d)
    {R : Type*} [Field R] {θ α : R} (hden : 1 - ((d : R) - 1 + θ) * α ≠ 0) :
    btdwPolyMatrix G.toDigraph θ α *ᵥ
        (((1 + (1 - θ) * α) / (1 - ((d : R) - 1 + θ) * α)) • (1 : V → R)) =
      (1 - (1 - θ) ^ 2 * α ^ 2) • (1 : V → R) := by
  rw [Matrix.mulVec_smul, btdwPolyMatrix_toDigraph_mulVec_one_of_isRegularOfDegree hd θ α,
    smul_smul]
  congr 1
  calc (((1 + (1 - θ) * α) / (1 - ((d : R) - 1 + θ) * α)) *
          ((1 - (1 - θ) * α) * (1 - ((d : R) - 1 + θ) * α)))
      = (1 + (1 - θ) * α) * (1 - (1 - θ) * α) := by
        rw [mul_left_comm, mul_comm (1 - (1 - θ) * α), div_mul_cancel₀ _ hden]
    _ = 1 - (1 - θ) ^ 2 * α ^ 2 := by ring

/-- **Uniform BTDW Katz centrality on `d`-regular simple graphs**:
for any finite `d`-regular simple graph `G`, `θ ∈ [0, 1]`, and `0 ≤ α` with `α * d < 1`, every
vertex has identical BTDW Katz centrality `(1 + (1 - θ) * α) / (1 - (d - 1 + θ) * α)`. -/
theorem btdwKatzCentrality_toDigraph_of_isRegularOfDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : G.IsRegularOfDegree d) {θ α : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hα0 : 0 ≤ α) (hα : α * (d : ℝ) < 1) :
    btdwKatzCentrality G.toDigraph θ α =
      ((1 + (1 - θ) * α) / (1 - ((d : ℝ) - 1 + θ) * α)) • (1 : V → ℝ) := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · ext v; exact hV.elim v
  · have hρ : (G.toDigraph.adjMatrix ℝ).realSpectralRadius = (d : ℝ) := by
      rw [G.adjMatrix_toDigraph ℝ, ← G.adjSpectralRadius_def,
        adjSpectralRadius_of_isRegularOfDegree hd]
    rcases eq_or_ne d 0 with rfl | hd0
    · have hbot : G = ⊥ := by
        ext u v
        simp only [SimpleGraph.bot_adj, iff_false]
        intro huv
        have hpos : 0 < G.degree u := by
          rw [SimpleGraph.degree, Finset.card_pos]
          exact ⟨v, (G.mem_neighborFinset u v).mpr huv⟩
        have h0 := hd.degree_eq u
        omega
      have hkatz : btdwKatzCentrality G.toDigraph θ α = (1 : V → ℝ) := by
        ext v
        rw [btdwKatzCentrality_apply]
        have hzero : ∀ k : ℕ, ∀ j : V, G.toDigraph.backtrackWalkMatrix θ (k + 1) v j = 0 := by
          intro k j
          rw [Digraph.backtrackWalkMatrix_apply]
          have hemp : IsEmpty (G.toDigraph.WalkOfLength (k + 1) v j) := ⟨fun p ↦ by
            cases hwalk : p.1 with
            | nil =>
              have hlen : p.1.length = 0 := by rw [hwalk]; rfl
              have hp2 := p.2
              omega
            | cons _ e =>
              have hadj : G.Adj _ j := e.down
              rw [hbot] at hadj
              exact hadj⟩
          simp
        simp only [hzero, mul_zero, Finset.sum_const_zero, tsum_zero, add_zero, Pi.one_apply]
      have hcoef : (1 + (1 - θ) * α) / (1 - ((0 : ℝ) - 1 + θ) * α) = 1 := by
        have hden0 : 1 - ((0 : ℝ) - 1 + θ) * α ≠ 0 := by
          have : 0 ≤ (1 - θ) * α := mul_nonneg (sub_nonneg.mpr hθ.2) hα0
          linarith
        rw [div_eq_one_iff_eq hden0]
        ring
      rw [hkatz, Nat.cast_zero, hcoef, one_smul]
    · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd0
      have hsum : Summable fun k : ℕ ↦ α ^ k • G.toDigraph.backtrackWalkMatrix θ k :=
        summable_btdw_of_mem_Icc_of_mul_realSpectralRadius_lt_one G.toDigraph hθ hα0 (hρ ▸ hα)
      have hden : 1 - ((d : ℝ) - 1 + θ) * α ≠ 0 := by
        have h1 : ((d : ℝ) - 1 + θ) * α ≤ (d : ℝ) * α :=
          mul_le_mul_of_nonneg_right (by linarith [hθ.2]) hα0
        linarith
      have h1θ : 0 ≤ (1 - θ) * α := mul_nonneg (sub_nonneg.mpr hθ.2) hα0
      have hlt1 : (1 - θ) * α < 1 := by
        have : (1 - θ) * α ≤ (d : ℝ) * α :=
          mul_le_mul_of_nonneg_right (by linarith [hθ.1, hd1]) hα0
        linarith
      have hμ : 1 - (1 - θ) ^ 2 * α ^ 2 ≠ 0 := by
        have hsq_lt : (1 - θ) ^ 2 * α ^ 2 < 1 := by
          nlinarith [sq_nonneg ((1 - θ) * α)]
        linarith
      symm
      exact (btdwPolyMatrix_mulVec_eq_iff hsum hμ).mp
        (btdwPolyMatrix_toDigraph_mulVec_const_solves_of_isRegularOfDegree hd hden)

/-- **Singularity of the BTDW coefficient matrix at `α = (d - 1 + θ)⁻¹`**:
for a nonempty finite `d`-regular simple graph `G` over a field `R` with `(d : R) - 1 + θ ≠ 0`,
`btdwPolyMatrix G.toDigraph θ (((d : R) - 1 + θ)⁻¹)` annihilates the nonzero all-ones vector `1`
and is therefore non-invertible (`¬ IsUnit ...`). -/
theorem not_isUnit_btdwPolyMatrix_toDigraph_of_isRegularOfDegree {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : G.IsRegularOfDegree d) {R : Type*} [Field R] {θ : R} (hden : (d : R) - 1 + θ ≠ 0) :
    let α : R := ((d : R) - 1 + θ)⁻¹
    btdwPolyMatrix G.toDigraph θ α *ᵥ (1 : V → R) = 0 ∧
      ¬ IsUnit (btdwPolyMatrix G.toDigraph θ α) := by
  intro α
  have hmul : btdwPolyMatrix G.toDigraph θ α *ᵥ (1 : V → R) = 0 := by
    rw [btdwPolyMatrix_toDigraph_mulVec_one_of_isRegularOfDegree hd θ α,
      show α = ((d : R) - 1 + θ)⁻¹ from rfl, mul_inv_cancel₀ hden, sub_self, mul_zero,
      zero_smul]
  refine ⟨hmul, fun hunit ↦ ?_⟩
  have hdet : IsUnit (btdwPolyMatrix G.toDigraph θ α).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hinv := congrArg ((btdwPolyMatrix G.toDigraph θ α)⁻¹ *ᵥ ·) hmul
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hinv
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have h10 := congrFun hinv v₀
  simp only [Pi.one_apply, Pi.zero_apply] at h10
  exact one_ne_zero h10

/-- Vanishing determinant of `btdwPolyMatrix G.toDigraph θ (((d : R) - 1 + θ)⁻¹)` on any nonempty
finite `d`-regular simple graph `G` over a field `R` with `(d : R) - 1 + θ ≠ 0`. -/
theorem det_btdwPolyMatrix_toDigraph_eq_zero_of_isRegularOfDegree {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : G.IsRegularOfDegree d) {R : Type*} [Field R] {θ : R} (hden : (d : R) - 1 + θ ≠ 0) :
    (btdwPolyMatrix G.toDigraph θ (((d : R) - 1 + θ)⁻¹)).det = 0 := by
  have hnot := (not_isUnit_btdwPolyMatrix_toDigraph_of_isRegularOfDegree hd hden).2
  rwa [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hnot

end RegularGraph

end Papers.arxiv_2012_02999
