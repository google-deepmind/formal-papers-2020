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

import Papers.arxiv_2012_02999.WalkRecurrence

/-!
# Squid Graph Spectral Iso-Centrality and BTDW Katz Crossover

This module formalizes the squid-graph portion of Section 5 of Francesca Arrigo, Desmond J. Higham,
and Vanni Noferini, *A Theory for Backtrack-Downweighted Walks*
(`btdws_arxiv.tex`, `arXiv:2012.02999v1`), analyzing the 11-node
undirected squid graph under Perron–Frobenius eigenvector centrality and BTDW Katz centrality:

1. **The 11-node squid graph, spectral iso-centrality, and BTDW Katz crossover**:
   `Papers.arxiv_2012_02999.squidGraph` and `Papers.arxiv_2012_02999.squidDigraph` formalize the
   connected 11-vertex, 12-edge undirected squid graph (`0`-indexed on `Fin 11` for paper nodes
   `1, …, 11`). Despite pairwise distinct topological environments (degrees, leaf-neighbor counts,
   3-clique participation, and automorphism orbits), nodes `{0, 5, 7, 9}` and `{6, 8, 10}` share
   identical Perron–Frobenius eigenvector coordinates under `Papers.arxiv_2012_02999.squidPerronVec`
   for spectral radius `Papers.arxiv_2012_02999.squidLambda = (1 + √17) / 2`. At fixed rational
   attenuation `α = 39 / 100 < squidLambda⁻¹`, the BTDW walk series converges across `θ ∈ [0, 1]`,
   and solving the linear system exactly at `θ = 0` and `θ = 1` exhibits the complete strict
   ranking crossover between `0`, `5`, and `7` (`x(0)_0 < x(0)_5 < x(0)_7` versus
   `x(1)_7 < x(1)_5 < x(1)_0`).

## Main declarations

- `Papers.arxiv_2012_02999.summable_btdw_of_mem_Icc_of_mul_realSpectralRadius_lt_one`
- `Papers.arxiv_2012_02999.squidGraph`, `Papers.arxiv_2012_02999.squidDigraph`,
  `Papers.arxiv_2012_02999.squidGraph_edgeFinset`,
  `Papers.arxiv_2012_02999.squidGraph_degree`, `Papers.arxiv_2012_02999.squidGraph_connected`,
  `Papers.arxiv_2012_02999.squidGraph_leaf_neighbors`,
  `Papers.arxiv_2012_02999.squidGraph_three_clique_distinction`,
  `Papers.arxiv_2012_02999.squidSwapIso`,
  `Papers.arxiv_2012_02999.squidGraph_iso_topological_distinction`,
  `Papers.arxiv_2012_02999.btdwKatzCentrality_squidDigraph_nine_eq_seven`
- `Papers.arxiv_2012_02999.squidLambda`, `Papers.arxiv_2012_02999.squidLambda_sq`,
  `Papers.arxiv_2012_02999.squidLambda_bounds`, `Papers.arxiv_2012_02999.squidLambda_pos`,
  `Papers.arxiv_2012_02999.squidPerronVec`, `Papers.arxiv_2012_02999.squidPerronVec_pos`,
  `Papers.arxiv_2012_02999.squidPerronVec_strict_order`,
  `Papers.arxiv_2012_02999.adjMatrix_squidGraph_mulVec_squidPerronVec`,
  `Papers.arxiv_2012_02999.adjSpectralRadius_squidGraph`,
  `Papers.arxiv_2012_02999.realSpectralRadius_squidDigraph`
- `Papers.arxiv_2012_02999.squidAlpha_lt_inv_squidLambda`,
  `Papers.arxiv_2012_02999.summable_btdw_squidDigraph`,
  `Papers.arxiv_2012_02999.btdwKatzCentrality_squidDigraph_zero_lt`,
  `Papers.arxiv_2012_02999.btdwKatzCentrality_squidDigraph_one_lt`,
  `Papers.arxiv_2012_02999.squidDigraph_btdwKatzCentrality_crossover`

## Source correspondence

- `btdws_arxiv.tex`:
  - Section 5 (lines 775–889):
    - Squid graph topology and symmetry (Figure 2, lines 782–825):
      `Papers.arxiv_2012_02999.squidGraph`, `Papers.arxiv_2012_02999.squidDigraph`,
      `Papers.arxiv_2012_02999.squidGraph_degree`,
      `Papers.arxiv_2012_02999.squidGraph_connected`,
      `Papers.arxiv_2012_02999.squidGraph_leaf_neighbors`,
      `Papers.arxiv_2012_02999.squidGraph_three_clique_distinction`,
      `Papers.arxiv_2012_02999.squidSwapIso`,
      `Papers.arxiv_2012_02999.squidGraph_iso_topological_distinction`,
      `Papers.arxiv_2012_02999.btdwKatzCentrality_squidDigraph_nine_eq_seven`.
    - Squid BTDW Katz crossover (Figure 3, lines 816–840):
      `Papers.arxiv_2012_02999.squidAlpha_lt_inv_squidLambda`,
      `Papers.arxiv_2012_02999.summable_btdw_squidDigraph`,
      `Papers.arxiv_2012_02999.btdwKatzCentrality_squidDigraph_zero_lt`,
      `Papers.arxiv_2012_02999.btdwKatzCentrality_squidDigraph_one_lt`,
      `Papers.arxiv_2012_02999.squidDigraph_btdwKatzCentrality_crossover`.
    - Squid Perron–Frobenius spectral iso-centrality (Remark 5.1, lines 862–889):
      `Papers.arxiv_2012_02999.squidLambda`, `Papers.arxiv_2012_02999.squidPerronVec`,
      `Papers.arxiv_2012_02999.squidLambda_sq`,
      `Papers.arxiv_2012_02999.adjMatrix_squidGraph_mulVec_squidPerronVec`,
      `Papers.arxiv_2012_02999.adjSpectralRadius_squidGraph`,
      `Papers.arxiv_2012_02999.squidPerronVec_strict_order`.
  - Star graph walk polynomials (Theorem 5.2, Appendix A) are formalized in
    `Papers/arxiv_2012_02999/StarGraphs.lean`; star graph Katz centrality (Corollary 5.3) in
    `Papers/arxiv_2012_02999/StarKatz.lean`; and regular graph results (lines 978–998) in
    `Papers/arxiv_2012_02999/RegularGraphs.lean`.
-/

@[expose] public section

open Filter Finset Function
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2012_02999

/-! ### Shared Convergence Helper -/

section ConvergenceHelper
variable {V : Type*} [Fintype V]

/-- For `θ ∈ [0, 1]` and `0 ≤ α` satisfying `α * (D.adjMatrix ℝ).realSpectralRadius < 1`, the
backtrack-downweighted walk generating series on `D` is summable by `θ`-monotonicity. -/
theorem summable_btdw_of_mem_Icc_of_mul_realSpectralRadius_lt_one
    (D : Digraph V) {θ α : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hα0 : 0 ≤ α)
    (hα : α * (D.adjMatrix ℝ).realSpectralRadius < 1) :
    Summable fun k : ℕ ↦ α ^ k • D.backtrackWalkMatrix θ k := by
  classical
  have habs : |α| * (D.adjMatrix ℝ).realSpectralRadius < 1 := by rwa [abs_of_nonneg hα0]
  have hsum1 : Summable fun k : ℕ ↦ α ^ k • D.backtrackWalkMatrix (1 : ℝ) k := by
    simpa only [Digraph.backtrackWalkMatrix_one_weight] using summable_pow_smul_adjMatrix_pow D habs
  rw [summable_btdw_iff_forall_entry] at hsum1 ⊢
  intro i j
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (pow_nonneg hα0 k)
    (D.backtrackWalkMatrix_apply_nonneg hθ.1 k i j)) (fun k ↦ ?_) (hsum1 i j)
  exact mul_le_mul_of_nonneg_left (D.backtrackWalkMatrix_apply_mono hθ.1 hθ.2 k i j)
    (pow_nonneg hα0 k)

end ConvergenceHelper

/-! ### 1. The 11-Node Squid Graph, Spectral Iso-Centrality, and Katz Crossover -/

section SquidGraph

/-- The 11-vertex undirected squid graph on `Fin 11` (`0`-indexed for paper nodes `1, …, 11`),
with hub `0` joined to four leaves `1, 2, 3, 4` and neck vertex `5`, arms `5 - 6 - 7` and
`5 - 10 - 9`, and bottom triangle `{7, 8, 9}`. -/
def squidGraph : SimpleGraph (Fin 11) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5)) ∨
      ((u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4) ∧ v = 0) ∨
      (u = 5 ∧ (v = 0 ∨ v = 6 ∨ v = 10)) ∨
      (u = 6 ∧ (v = 5 ∨ v = 7)) ∨
      (u = 7 ∧ (v = 6 ∨ v = 8 ∨ v = 9)) ∨
      (u = 8 ∧ (v = 7 ∨ v = 9)) ∨
      (u = 9 ∧ (v = 7 ∨ v = 8 ∨ v = 10)) ∨
      (u = 10 ∧ (v = 5 ∨ v = 9))
  symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp_all⟩

/-- Definitional unfolding of `BTDW.squidGraph`. -/
lemma squidGraph_def :
    squidGraph.Adj = fun u v : Fin 11 ↦
      (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5)) ∨
        ((u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4) ∧ v = 0) ∨
        (u = 5 ∧ (v = 0 ∨ v = 6 ∨ v = 10)) ∨
        (u = 6 ∧ (v = 5 ∨ v = 7)) ∨
        (u = 7 ∧ (v = 6 ∨ v = 8 ∨ v = 9)) ∨
        (u = 8 ∧ (v = 7 ∨ v = 9)) ∨
        (u = 9 ∧ (v = 7 ∨ v = 8 ∨ v = 10)) ∨
        (u = 10 ∧ (v = 5 ∨ v = 9)) := rfl

/-- Adjacency characterization of `BTDW.squidGraph`. -/
@[simp, grind =] theorem squidGraph_adj (u v : Fin 11) :
    squidGraph.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5)) ∨
        ((u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4) ∧ v = 0) ∨
        (u = 5 ∧ (v = 0 ∨ v = 6 ∨ v = 10)) ∨
        (u = 6 ∧ (v = 5 ∨ v = 7)) ∨
        (u = 7 ∧ (v = 6 ∨ v = 8 ∨ v = 9)) ∨
        (u = 8 ∧ (v = 7 ∨ v = 9)) ∨
        (u = 9 ∧ (v = 7 ∨ v = 8 ∨ v = 10)) ∨
        (u = 10 ∧ (v = 5 ∨ v = 9)) := .rfl

/-- Decidable adjacency relation on `BTDW.squidGraph`. -/
instance instDecidableRelSquidGraphAdj : DecidableRel squidGraph.Adj :=
  fun u v ↦
    inferInstanceAs (Decidable
      ((u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5)) ∨
        ((u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4) ∧ v = 0) ∨
        (u = 5 ∧ (v = 0 ∨ v = 6 ∨ v = 10)) ∨
        (u = 6 ∧ (v = 5 ∨ v = 7)) ∨
        (u = 7 ∧ (v = 6 ∨ v = 8 ∨ v = 9)) ∨
        (u = 8 ∧ (v = 7 ∨ v = 9)) ∨
        (u = 9 ∧ (v = 7 ∨ v = 8 ∨ v = 10)) ∨
        (u = 10 ∧ (v = 5 ∨ v = 9))))

/-- The bidirected digraph associated to `BTDW.squidGraph`. -/
def squidDigraph : Digraph (Fin 11) := squidGraph.toDigraph

/-- Definitional unfolding of `BTDW.squidDigraph`. -/
lemma squidDigraph_def : squidDigraph = squidGraph.toDigraph := rfl

/-- Adjacency characterization of `BTDW.squidDigraph`. -/
@[simp, grind =] theorem squidDigraph_adj (u v : Fin 11) :
    squidDigraph.Adj u v ↔ squidGraph.Adj u v := .rfl

/-- Decidable adjacency relation on `BTDW.squidDigraph`. -/
instance instDecidableRelSquidDigraphAdj : DecidableRel squidDigraph.Adj :=
  fun u v ↦ decidable_of_iff _ (squidDigraph_adj u v).symm

/-- `BTDW.squidGraph` has `12` undirected edges, matching the twelve unordered pairs
`{0,1}, {0,2}, {0,3}, {0,4}, {0,5}, {5,6}, {5,10}, {6,7}, {10,9}, {7,8}, {9,8}, {7,9}`. -/
theorem squidGraph_edgeFinset :
    squidGraph.edgeFinset =
      {s(0, 1), s(0, 2), s(0, 3), s(0, 4), s(0, 5),
        s(5, 6), s(5, 10), s(6, 7), s(10, 9), s(7, 8), s(9, 8), s(7, 9)} ∧
      #squidGraph.edgeFinset = 12 := by
  decide

/-- Complete degree table of `BTDW.squidGraph`: vertex `0` has degree `5`, leaves `1, 2, 3, 4` have
degree `1`, vertices `5, 7, 9` have degree `3`, and vertices `6, 8, 10` have degree `2`. -/
theorem squidGraph_degree (v : Fin 11) :
    squidGraph.degree v =
      match v.1 with
      | 0 => 5
      | 1 | 2 | 3 | 4 => 1
      | 5 | 7 | 9 => 3
      | 6 | 8 | 10 => 2
      | _ => 0 := by
  revert v
  decide

/-- Connectedness of `BTDW.squidGraph`. -/
theorem squidGraph_connected : squidGraph.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun v ↦ ?_⟩
  have h05 : squidGraph.Reachable 0 5 := SimpleGraph.Adj.reachable (by decide)
  have h06 : squidGraph.Reachable 0 6 := h05.trans (SimpleGraph.Adj.reachable (by decide))
  have h010 : squidGraph.Reachable 0 10 := h05.trans (SimpleGraph.Adj.reachable (by decide))
  have h07 : squidGraph.Reachable 0 7 := h06.trans (SimpleGraph.Adj.reachable (by decide))
  have h09 : squidGraph.Reachable 0 9 := h010.trans (SimpleGraph.Adj.reachable (by decide))
  have h08 : squidGraph.Reachable 0 8 := h07.trans (SimpleGraph.Adj.reachable (by decide))
  fin_cases v
  · exact SimpleGraph.Reachable.refl 0
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact h05
  · exact h06
  · exact h07
  · exact h08
  · exact h09
  · exact h010

/-- Vertex `0` has `4` degree-`1` leaf neighbors (`{1, 2, 3, 4}`), whereas vertices `5` and `7`
have `0` degree-`1` neighbors. -/
theorem squidGraph_leaf_neighbors :
    #{v ∈ squidGraph.neighborFinset 0 | squidGraph.degree v = 1} = 4 ∧
      #{v ∈ squidGraph.neighborFinset 5 | squidGraph.degree v = 1} = 0 ∧
      #{v ∈ squidGraph.neighborFinset 7 | squidGraph.degree v = 1} = 0 := by
  decide

/-- Vertices `{7, 8, 9}` form a `3`-clique (triangle) in `BTDW.squidGraph`, whereas neither vertex
`5` nor vertex `6` belongs to any `3`-clique. -/
theorem squidGraph_three_clique_distinction :
    squidGraph.IsNClique 3 {7, 8, 9} ∧
      (∀ u v : Fin 11, squidGraph.Adj 5 u → squidGraph.Adj 5 v → ¬ squidGraph.Adj u v) ∧
      (∀ u v : Fin 11, squidGraph.Adj 6 u → squidGraph.Adj 6 v → ¬ squidGraph.Adj u v) := by
  refine ⟨?_, by decide, by decide⟩
  decide

/-- Topological distinction of spectrally iso-central vertices under graph automorphisms: every
automorphism `φ : squidGraph ≃g squidGraph` fixes `0`, `5`, and `8`, preserves `{7, 9}`, and
preserves `{6, 10}`, so `{0, 5, 7}` and `{6, 8}` lie in pairwise disjoint automorphism orbits. -/
theorem squidGraph_iso_topological_distinction (φ : squidGraph ≃g squidGraph) :
    φ 0 = 0 ∧ φ 5 = 5 ∧ φ 8 = 8 ∧ (φ 7 = 7 ∨ φ 7 = 9) ∧ (φ 6 = 6 ∨ φ 6 = 10) := by
  have hdeg : ∀ v : Fin 11, squidGraph.degree (φ v) = squidGraph.degree v := fun v ↦
    φ.degree_eq v
  have h0 : φ 0 = 0 := by
    have hd0 := hdeg 0
    have h0eq : squidGraph.degree 0 = 5 := by decide
    rw [h0eq] at hd0
    have hcases : ∀ w : Fin 11, squidGraph.degree w = 5 → w = 0 := by decide
    exact hcases (φ 0) hd0
  have h5 : φ 5 = 5 := by
    have hadj05 : squidGraph.Adj (φ 0) (φ 5) := φ.map_rel_iff.mpr (by decide)
    rw [h0] at hadj05
    have hd5 := hdeg 5
    have h5eq : squidGraph.degree 5 = 3 := by decide
    rw [h5eq] at hd5
    have hcases : ∀ w : Fin 11, squidGraph.Adj 0 w → squidGraph.degree w = 3 → w = 5 := by decide
    exact hcases (φ 5) hadj05 hd5
  have h6 : φ 6 = 6 ∨ φ 6 = 10 := by
    have hadj56 : squidGraph.Adj (φ 5) (φ 6) := φ.map_rel_iff.mpr (by decide)
    rw [h5] at hadj56
    have hd6 := hdeg 6
    have h6eq : squidGraph.degree 6 = 2 := by decide
    rw [h6eq] at hd6
    have hcases : ∀ w : Fin 11, squidGraph.Adj 5 w → squidGraph.degree w = 2 →
        w = 6 ∨ w = 10 := by decide
    exact hcases (φ 6) hadj56 hd6
  have h7 : φ 7 = 7 ∨ φ 7 = 9 := by
    have hd7 := hdeg 7
    have h7eq : squidGraph.degree 7 = 3 := by decide
    rw [h7eq] at hd7
    have hne5 : φ 7 ≠ 5 := fun heq ↦ by
      have : (7 : Fin 11) = 5 := φ.injective (heq.trans h5.symm)
      revert this; decide
    have hcases : ∀ w : Fin 11, squidGraph.degree w = 3 → w ≠ 5 → w = 7 ∨ w = 9 := by decide
    exact hcases (φ 7) hd7 hne5
  have h8 : φ 8 = 8 := by
    have hd8 := hdeg 8
    have h8eq : squidGraph.degree 8 = 2 := by decide
    rw [h8eq] at hd8
    have hn58 : ¬ squidGraph.Adj (φ 5) (φ 8) := by
      rw [φ.map_rel_iff]; decide
    rw [h5] at hn58
    have hcases : ∀ w : Fin 11, squidGraph.degree w = 2 → ¬ squidGraph.Adj 5 w → w = 8 := by decide
    exact hcases (φ 8) hd8 hn58
  exact ⟨h0, h5, h8, h7, h6⟩

/-- The nontrivial bilateral reflection automorphism of `BTDW.squidGraph`, swapping the symmetric
arms `6 ↔ 10` and `7 ↔ 9` while fixing all remaining vertices. -/
def squidSwapIso : squidGraph ≃g squidGraph where
  toFun := fun v ↦
    if v = 6 then 10 else if v = 10 then 6 else if v = 7 then 9 else if v = 9 then 7 else v
  invFun := fun v ↦
    if v = 6 then 10 else if v = 10 then 6 else if v = 7 then 9 else if v = 9 then 7 else v
  left_inv := by intro v; revert v; decide
  right_inv := by intro v; revert v; decide
  map_rel_iff' := by
    intro u v; revert u v; decide

/-- Definitional evaluation of `BTDW.squidSwapIso` on `7` and `9`. -/
@[simp] theorem squidSwapIso_seven : squidSwapIso 7 = 9 := rfl

/-- Definitional evaluation of `BTDW.squidSwapIso` on `9` and `7`. -/
@[simp] theorem squidSwapIso_nine : squidSwapIso 9 = 7 := rfl

private lemma backtrackWalkMatrix_submatrix_iso {V : Type*} [Fintype V]
    {D : Digraph V} (φ : D.Iso D) {R : Type*} [CommRing R] (θ : R) :
    ∀ n : ℕ, (D.backtrackWalkMatrix θ n).submatrix φ φ = D.backtrackWalkMatrix θ n := by
  classical
  have h1 : (1 : Matrix V V R).submatrix φ φ = 1 := by
    ext u v; simp [Matrix.one_apply]
  have hA : (D.adjMatrix R).submatrix φ φ = D.adjMatrix R := by
    ext u v; simp [Digraph.adjMatrix_apply, φ.map_rel_iff]
  have hS : (D.recipAdjMatrix R).submatrix φ φ = D.recipAdjMatrix R := by
    ext u v; simp [Digraph.recipAdjMatrix_apply, φ.map_rel_iff]
  have hmul : ∀ M N : Matrix V V R,
      (M * N).submatrix φ φ = M.submatrix φ φ * N.submatrix φ φ := fun M N ↦
    (Matrix.submatrix_mul_equiv M N φ.toEquiv φ.toEquiv φ.toEquiv).symm
  have hA2 : (D.adjMatrix R ^ 2).submatrix φ φ = D.adjMatrix R ^ 2 := by
    calc (D.adjMatrix R ^ 2).submatrix φ φ
        = (D.adjMatrix R * D.adjMatrix R).submatrix φ φ := by rw [sq]
      _ = (D.adjMatrix R).submatrix φ φ * (D.adjMatrix R).submatrix φ φ := hmul _ _
      _ = D.adjMatrix R * D.adjMatrix R := by rw [hA]
      _ = D.adjMatrix R ^ 2 := (sq _).symm
  have hΔ : (D.returnDegMatrix R).submatrix φ φ = D.returnDegMatrix R := by
    ext u v
    simp only [Matrix.submatrix_apply, Digraph.returnDegMatrix_apply]
    split_ifs with hφ huv huv
    · rw [φ.injective hφ]
      exact congrFun (congrFun hA2 v) v
    · exfalso; exact huv (φ.injective hφ)
    · exfalso; exact hφ (congrArg φ huv)
    · rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | m
    · rw [Digraph.backtrackWalkMatrix_zero, h1]
    · rw [Digraph.backtrackWalkMatrix_one, hA]
    · rw [Digraph.backtrackWalkMatrix_two]
      ext u v
      simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      rw [← Matrix.submatrix_apply (D.adjMatrix R ^ 2) φ φ u v, hA2,
        ← Matrix.submatrix_apply (D.returnDegMatrix R) φ φ u v, hΔ]
    · rw [D.backtrackWalkMatrix_add_three θ m]
      have ih0 := ih m (by omega)
      have ih1 := ih (m + 1) (by omega)
      have ih2 := ih (m + 2) (by omega)
      ext u v
      simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul]
      rw [← Matrix.submatrix_apply (D.backtrackWalkMatrix θ (m + 2) * D.adjMatrix R) φ φ u v,
        hmul, ih2, hA,
        ← Matrix.submatrix_apply (D.backtrackWalkMatrix θ (m + 1) *
          ((1 - θ) • (1 : Matrix V V R) - D.returnDegMatrix R)) φ φ u v,
        hmul, ih1,
        ← Matrix.submatrix_apply (D.backtrackWalkMatrix θ m *
          (D.adjMatrix R - D.recipAdjMatrix R)) φ φ u v,
        hmul, ih0]
      have hsub1 : ((1 - θ) • (1 : Matrix V V R) - D.returnDegMatrix R).submatrix φ φ =
          (1 - θ) • (1 : Matrix V V R) - D.returnDegMatrix R := by
        ext x y
        simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        rw [← Matrix.submatrix_apply (1 : Matrix V V R) φ φ x y, h1,
          ← Matrix.submatrix_apply (D.returnDegMatrix R) φ φ x y, hΔ]
      have hsub2 : (D.adjMatrix R - D.recipAdjMatrix R).submatrix φ φ =
          D.adjMatrix R - D.recipAdjMatrix R := by
        ext x y
        simp only [Matrix.submatrix_apply, Matrix.sub_apply]
        rw [← Matrix.submatrix_apply (D.adjMatrix R) φ φ x y, hA,
          ← Matrix.submatrix_apply (D.recipAdjMatrix R) φ φ x y, hS]
      rw [hsub1, hsub2]

/-- Bilateral symmetry of BTDW Katz centrality on `BTDW.squidDigraph`: vertices `9` and `7` (paper
nodes `10` and `8`) have identical BTDW Katz centrality for all real parameters `θ` and `α`. -/
theorem btdwKatzCentrality_squidDigraph_nine_eq_seven (θ α : ℝ) :
    btdwKatzCentrality squidDigraph θ α 9 = btdwKatzCentrality squidDigraph θ α 7 := by
  let φ : squidDigraph.Iso squidDigraph :=
    { toEquiv := squidSwapIso.toEquiv
      map_rel_iff' := squidSwapIso.map_rel_iff }
  have hφ7 : φ 7 = 9 := squidSwapIso_seven
  rw [← hφ7, btdwKatzCentrality_apply, btdwKatzCentrality_apply]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [← φ.toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hQ := congrFun (congrFun (backtrackWalkMatrix_submatrix_iso φ θ (k + 1)) 7) j
  exact congrArg (α ^ (k + 1) * ·) hQ

/-! #### Perron–Frobenius Eigenpair and Spectral Iso-Centrality -/

/-- The Perron–Frobenius adjacency spectral radius `(1 + √17) / 2` of `BTDW.squidGraph`. -/
noncomputable def squidLambda : ℝ := (1 + √17) / 2

/-- Definitional unfolding of `BTDW.squidLambda`. -/
lemma squidLambda_def : squidLambda = (1 + √17) / 2 := rfl

/-- `BTDW.squidLambda` satisfies the quadratic equation `squidLambda ^ 2 = squidLambda + 4`. -/
theorem squidLambda_sq : squidLambda ^ 2 = squidLambda + 4 := by
  rw [squidLambda_def]
  have h17 : √17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Strict two-sided rational bounds `2 < squidLambda < 3` (and hence `0 < squidLambda`). -/
theorem squidLambda_bounds : 0 < squidLambda ∧ 2 < squidLambda ∧ squidLambda < 3 := by
  rw [squidLambda_def]
  have hlow : (4 : ℝ) < √17 := by
    rw [show (4 : ℝ) = √(4 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhigh : √17 < (5 : ℝ) := by
    rw [show (5 : ℝ) = √(5 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Strict positivity of `BTDW.squidLambda`. -/
theorem squidLambda_pos : 0 < squidLambda := squidLambda_bounds.1

/-- The Perron–Frobenius eigenvector of `BTDW.squidGraph` normalized so that `v 0 = 1`, taking
value `1` on `{0, 5, 7, 9}`, `(squidLambda - 1) / 2` on `{6, 8, 10}`, and
`(squidLambda - 1) / 4` on the leaves `{1, 2, 3, 4}`. -/
noncomputable def squidPerronVec (v : Fin 11) : ℝ :=
  match v.1 with
  | 0 | 5 | 7 | 9 => 1
  | 6 | 8 | 10 => (squidLambda - 1) / 2
  | _ => (squidLambda - 1) / 4

/-- Definitional unfolding of `BTDW.squidPerronVec`. -/
lemma squidPerronVec_def :
    squidPerronVec = fun v : Fin 11 ↦
      match v.1 with
      | 0 | 5 | 7 | 9 => 1
      | 6 | 8 | 10 => (squidLambda - 1) / 2
      | _ => (squidLambda - 1) / 4 := rfl

/-- Coordinatewise evaluation of `BTDW.squidPerronVec`. -/
@[simp, grind =] theorem squidPerronVec_apply (v : Fin 11) :
    squidPerronVec v =
      match v.1 with
      | 0 | 5 | 7 | 9 => 1
      | 6 | 8 | 10 => (squidLambda - 1) / 2
      | _ => (squidLambda - 1) / 4 := rfl

private lemma squidPerronVec_vals :
    squidPerronVec 0 = 1 ∧ squidPerronVec 1 = (squidLambda - 1) / 4 ∧
      squidPerronVec 2 = (squidLambda - 1) / 4 ∧ squidPerronVec 3 = (squidLambda - 1) / 4 ∧
      squidPerronVec 4 = (squidLambda - 1) / 4 ∧ squidPerronVec 5 = 1 ∧
      squidPerronVec 6 = (squidLambda - 1) / 2 ∧ squidPerronVec 7 = 1 ∧
      squidPerronVec 8 = (squidLambda - 1) / 2 ∧ squidPerronVec 9 = 1 ∧
      squidPerronVec 10 = (squidLambda - 1) / 2 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Strict positivity of all coordinates of `BTDW.squidPerronVec`. -/
theorem squidPerronVec_pos (v : Fin 11) : 0 < squidPerronVec v := by
  have h2 := squidLambda_bounds.2.1
  obtain ⟨hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10⟩ := squidPerronVec_vals
  fin_cases v
  · change 0 < squidPerronVec 0; rw [hv0]; exact zero_lt_one
  · change 0 < squidPerronVec 1; rw [hv1]; linarith
  · change 0 < squidPerronVec 2; rw [hv2]; linarith
  · change 0 < squidPerronVec 3; rw [hv3]; linarith
  · change 0 < squidPerronVec 4; rw [hv4]; linarith
  · change 0 < squidPerronVec 5; rw [hv5]; exact zero_lt_one
  · change 0 < squidPerronVec 6; rw [hv6]; linarith
  · change 0 < squidPerronVec 7; rw [hv7]; exact zero_lt_one
  · change 0 < squidPerronVec 8; rw [hv8]; linarith
  · change 0 < squidPerronVec 9; rw [hv9]; exact zero_lt_one
  · change 0 < squidPerronVec 10; rw [hv10]; linarith

/-- Spectral iso-centrality classes and strict component hierarchy `0 < v 1 < v 6 < v 0` of
`BTDW.squidPerronVec`. -/
theorem squidPerronVec_strict_order :
    (squidPerronVec 0 = 1 ∧ squidPerronVec 5 = 1 ∧
      squidPerronVec 7 = 1 ∧ squidPerronVec 9 = 1) ∧
    (squidPerronVec 6 = (squidLambda - 1) / 2 ∧ squidPerronVec 8 = (squidLambda - 1) / 2 ∧
      squidPerronVec 10 = (squidLambda - 1) / 2) ∧
    (squidPerronVec 1 = (squidLambda - 1) / 4 ∧ squidPerronVec 2 = (squidLambda - 1) / 4 ∧
      squidPerronVec 3 = (squidLambda - 1) / 4 ∧ squidPerronVec 4 = (squidLambda - 1) / 4) ∧
    0 < squidPerronVec 1 ∧ squidPerronVec 1 < squidPerronVec 6 ∧
    squidPerronVec 6 < squidPerronVec 0 := by
  obtain ⟨_, h2, h3⟩ := squidLambda_bounds
  obtain ⟨hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10⟩ := squidPerronVec_vals
  refine ⟨⟨hv0, hv5, hv7, hv9⟩, ⟨hv6, hv8, hv10⟩, ⟨hv1, hv2, hv3, hv4⟩, ?_, ?_, ?_⟩
  · rw [hv1]; linarith
  · rw [hv1, hv6]; linarith
  · rw [hv6, hv0]; linarith

private lemma squidGraph_neighborFinset :
    squidGraph.neighborFinset 0 = {1, 2, 3, 4, 5} ∧
      squidGraph.neighborFinset 1 = {0} ∧
      squidGraph.neighborFinset 2 = {0} ∧
      squidGraph.neighborFinset 3 = {0} ∧
      squidGraph.neighborFinset 4 = {0} ∧
      squidGraph.neighborFinset 5 = {0, 6, 10} ∧
      squidGraph.neighborFinset 6 = {5, 7} ∧
      squidGraph.neighborFinset 7 = {6, 8, 9} ∧
      squidGraph.neighborFinset 8 = {7, 9} ∧
      squidGraph.neighborFinset 9 = {7, 8, 10} ∧
      squidGraph.neighborFinset 10 = {5, 9} := by
  decide

private lemma adjMatrix_squidGraph_mulVec_apply (v : Fin 11 → ℝ) (i : Fin 11) :
    (squidGraph.adjMatrix ℝ *ᵥ v) i =
      match i.1 with
      | 0 => v 1 + v 2 + v 3 + v 4 + v 5
      | 1 | 2 | 3 | 4 => v 0
      | 5 => v 0 + v 6 + v 10
      | 6 => v 5 + v 7
      | 7 => v 6 + v 8 + v 9
      | 8 => v 7 + v 9
      | 9 => v 7 + v 8 + v 10
      | 10 => v 5 + v 9
      | _ => 0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := squidGraph_neighborFinset
  rw [SimpleGraph.adjMatrix_mulVec_apply]
  fin_cases i
  · change ∑ u ∈ squidGraph.neighborFinset 0, v u = _; rw [h0]; simp [add_assoc]
  · change ∑ u ∈ squidGraph.neighborFinset 1, v u = _; rw [h1]; simp
  · change ∑ u ∈ squidGraph.neighborFinset 2, v u = _; rw [h2]; simp
  · change ∑ u ∈ squidGraph.neighborFinset 3, v u = _; rw [h3]; simp
  · change ∑ u ∈ squidGraph.neighborFinset 4, v u = _; rw [h4]; simp
  · change ∑ u ∈ squidGraph.neighborFinset 5, v u = _; rw [h5]; simp [add_assoc]
  · change ∑ u ∈ squidGraph.neighborFinset 6, v u = _; rw [h6]; simp
  · change ∑ u ∈ squidGraph.neighborFinset 7, v u = _; rw [h7]; simp [add_assoc]
  · change ∑ u ∈ squidGraph.neighborFinset 8, v u = _; rw [h8]; simp
  · change ∑ u ∈ squidGraph.neighborFinset 9, v u = _; rw [h9]; simp [add_assoc]
  · change ∑ u ∈ squidGraph.neighborFinset 10, v u = _; rw [h10]; simp

/-- Exact eigenvalue identity
`squidGraph.adjMatrix ℝ *ᵥ squidPerronVec = squidLambda • squidPerronVec`. -/
theorem adjMatrix_squidGraph_mulVec_squidPerronVec :
    squidGraph.adjMatrix ℝ *ᵥ squidPerronVec = squidLambda • squidPerronVec := by
  have hsq := squidLambda_sq
  obtain ⟨hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10⟩ := squidPerronVec_vals
  ext i
  rw [adjMatrix_squidGraph_mulVec_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases i
  · change squidPerronVec 1 + squidPerronVec 2 + squidPerronVec 3 + squidPerronVec 4 +
      squidPerronVec 5 = squidLambda * squidPerronVec 0
    rw [hv1, hv2, hv3, hv4, hv5, hv0]; linarith
  · change squidPerronVec 0 = squidLambda * squidPerronVec 1; rw [hv0, hv1]; nlinarith
  · change squidPerronVec 0 = squidLambda * squidPerronVec 2; rw [hv0, hv2]; nlinarith
  · change squidPerronVec 0 = squidLambda * squidPerronVec 3; rw [hv0, hv3]; nlinarith
  · change squidPerronVec 0 = squidLambda * squidPerronVec 4; rw [hv0, hv4]; nlinarith
  · change squidPerronVec 0 + squidPerronVec 6 + squidPerronVec 10 =
      squidLambda * squidPerronVec 5
    rw [hv0, hv6, hv10, hv5]; linarith
  · change squidPerronVec 5 + squidPerronVec 7 = squidLambda * squidPerronVec 6
    rw [hv5, hv7, hv6]; nlinarith
  · change squidPerronVec 6 + squidPerronVec 8 + squidPerronVec 9 =
      squidLambda * squidPerronVec 7
    rw [hv6, hv8, hv9, hv7]; linarith
  · change squidPerronVec 7 + squidPerronVec 9 = squidLambda * squidPerronVec 8
    rw [hv7, hv9, hv8]; nlinarith
  · change squidPerronVec 7 + squidPerronVec 8 + squidPerronVec 10 =
      squidLambda * squidPerronVec 9
    rw [hv7, hv8, hv10, hv9]; linarith
  · change squidPerronVec 5 + squidPerronVec 9 = squidLambda * squidPerronVec 10
    rw [hv5, hv9, hv10]; nlinarith

/-- By Perron–Frobenius uniqueness on connected graphs, the adjacency spectral radius of
`BTDW.squidGraph` equals `BTDW.squidLambda = (1 + √17) / 2`. -/
theorem adjSpectralRadius_squidGraph : squidGraph.adjSpectralRadius = squidLambda := by
  have hne : squidPerronVec ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    rw [squidPerronVec_vals.1] at h0
    exact one_ne_zero h0
  exact (squidGraph_connected.eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul
    (fun i ↦ (squidPerronVec_pos i).le) hne adjMatrix_squidGraph_mulVec_squidPerronVec).symm

/-- The real spectral radius of `squidDigraph.adjMatrix ℝ` equals `BTDW.squidLambda`. -/
theorem realSpectralRadius_squidDigraph :
    (squidDigraph.adjMatrix ℝ).realSpectralRadius = squidLambda := by
  rw [squidDigraph_def, squidGraph.adjMatrix_toDigraph ℝ, ← squidGraph.adjSpectralRadius_def,
    adjSpectralRadius_squidGraph]

/-! #### Quantitative BTDW Katz Crossover at `α = 39 / 100` -/

/-- The rational attenuation `39 / 100` (approximating `0.99 / squidLambda ≈ 0.3865`) lies strictly
below `squidLambda⁻¹`. -/
theorem squidAlpha_lt_inv_squidLambda : (39 / 100 : ℝ) < squidLambda⁻¹ := by
  have hpos := squidLambda_pos
  rw [lt_inv_comm₀ (by norm_num) hpos]
  rw [squidLambda_def]
  have h17 : 39 * √17 < (161 : ℝ) := by
    have hsq : (39 * √17) ^ 2 < (161 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 17]
  linarith

/-- For every downweighting weight `θ ∈ [0, 1]`, the backtrack-downweighted walk generating series
on `BTDW.squidDigraph` converges at `α = 39 / 100`. -/
theorem summable_btdw_squidDigraph {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    Summable fun k : ℕ ↦ (39 / 100 : ℝ) ^ k • squidDigraph.backtrackWalkMatrix θ k := by
  refine summable_btdw_of_mem_Icc_of_mul_realSpectralRadius_lt_one squidDigraph hθ (by norm_num) ?_
  rw [realSpectralRadius_squidDigraph]
  have hpos := squidLambda_pos
  calc (39 / 100 : ℝ) * squidLambda
      < squidLambda⁻¹ * squidLambda := mul_lt_mul_of_pos_right squidAlpha_lt_inv_squidLambda hpos
    _ = 1 := inv_mul_cancel₀ hpos.ne'

private noncomputable def squidKatzZeroVec (v : Fin 11) : ℝ :=
  match v.1 with
  | 0 => 10389913027432869263 / 2891860050641937500
  | 1 | 2 | 3 | 4 => 325203710881905890941 / 144593002532096875000
  | 5 => 105455697355596521 / 28918600506419375
  | 6 | 10 => 3717670682809631 / 1156744020256775
  | 7 | 9 => 339941796952195 / 92539521620542
  | 8 => 149127186010229 / 46269760810271
  | _ => 0

private lemma btdwKatzCentrality_squidDigraph_zero_eq :
    btdwKatzCentrality squidDigraph 0 (39 / 100) = squidKatzZeroVec := by
  have hsum := summable_btdw_squidDigraph (θ := 0) ⟨le_rfl, zero_le_one⟩
  symm
  rw [← btdwPolyMatrix_mulVec_eq_iff hsum (by norm_num), squidDigraph_def,
    btdwPolyMatrix_toDigraph]
  ext i
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_diagonal,
    Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, adjMatrix_squidGraph_mulVec_apply]
  fin_cases i <;>
    (simp only [squidGraph_degree, squidKatzZeroVec]; dsimp; norm_num)

private noncomputable def squidKatzOneVec (v : Fin 11) : ℝ :=
  match v.1 with
  | 0 => 14787619325 / 11962832
  | 1 | 2 | 3 | 4 => 23116537475 / 47851328
  | 5 => 14769761225 / 11962832
  | 6 | 10 => 23052889375 / 23925664
  | 7 | 9 => 14754551225 / 11962832
  | 8 => 23041025575 / 23925664
  | _ => 0

private lemma btdwKatzCentrality_squidDigraph_one_eq :
    btdwKatzCentrality squidDigraph 1 (39 / 100) = squidKatzOneVec := by
  have hsum := summable_btdw_squidDigraph (θ := 1) ⟨zero_le_one, le_rfl⟩
  symm
  rw [← btdwPolyMatrix_mulVec_eq_iff hsum (by norm_num), btdwPolyMatrix_one_left,
    squidDigraph_def, squidGraph.adjMatrix_toDigraph ℝ]
  ext i
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, adjMatrix_squidGraph_mulVec_apply]
  fin_cases i <;>
    (simp only [squidKatzOneVec]; dsimp; norm_num)

/-- At `θ = 0` (fully nonbacktracking Katz centrality) and `α = 39 / 100` on `BTDW.squidDigraph`,
hub vertex `0` (node `1`) is ranked strictly below neck vertex `5` (node `6`), which in turn is
ranked strictly below triangle vertex `7` (node `8`). -/
theorem btdwKatzCentrality_squidDigraph_zero_lt :
    btdwKatzCentrality squidDigraph 0 (39 / 100) 0 <
      btdwKatzCentrality squidDigraph 0 (39 / 100) 5 ∧
    btdwKatzCentrality squidDigraph 0 (39 / 100) 5 <
      btdwKatzCentrality squidDigraph 0 (39 / 100) 7 := by
  rw [btdwKatzCentrality_squidDigraph_zero_eq]
  change (10389913027432869263 / 2891860050641937500 : ℝ) <
      105455697355596521 / 28918600506419375 ∧
    (105455697355596521 / 28918600506419375 : ℝ) <
      339941796952195 / 92539521620542
  norm_num

/-- At `θ = 1` (classical Katz centrality) and `α = 39 / 100` on `BTDW.squidDigraph`, the ranking
reverses completely: triangle vertex `7` (node `8`) is ranked strictly below neck vertex `5`
(node `6`), which is ranked strictly below hub vertex `0` (node `1`). -/
theorem btdwKatzCentrality_squidDigraph_one_lt :
    btdwKatzCentrality squidDigraph 1 (39 / 100) 7 <
      btdwKatzCentrality squidDigraph 1 (39 / 100) 5 ∧
    btdwKatzCentrality squidDigraph 1 (39 / 100) 5 <
      btdwKatzCentrality squidDigraph 1 (39 / 100) 0 := by
  rw [btdwKatzCentrality_squidDigraph_one_eq]
  change (14754551225 / 11962832 : ℝ) < 14769761225 / 11962832 ∧
    (14769761225 / 11962832 : ℝ) < 14787619325 / 11962832
  norm_num

/-- **Squid graph BTDW Katz centrality crossover** at `α = 39 / 100 < squidLambda⁻¹`: the BTDW walk
series converges for every `θ ∈ [0, 1]`, while varying `θ` from `0` to `1` reverses the strict
centrality ordering of the spectrally iso-central vertices `0`, `5`, and `7`. -/
theorem squidDigraph_btdwKatzCentrality_crossover :
    (∀ θ ∈ Set.Icc (0 : ℝ) 1,
      Summable fun k : ℕ ↦ (39 / 100 : ℝ) ^ k • squidDigraph.backtrackWalkMatrix θ k) ∧
    (btdwKatzCentrality squidDigraph 0 (39 / 100) 0 <
        btdwKatzCentrality squidDigraph 0 (39 / 100) 5 ∧
      btdwKatzCentrality squidDigraph 0 (39 / 100) 5 <
        btdwKatzCentrality squidDigraph 0 (39 / 100) 7) ∧
    (btdwKatzCentrality squidDigraph 1 (39 / 100) 7 <
        btdwKatzCentrality squidDigraph 1 (39 / 100) 5 ∧
      btdwKatzCentrality squidDigraph 1 (39 / 100) 5 <
        btdwKatzCentrality squidDigraph 1 (39 / 100) 0) :=
  ⟨fun _ hθ ↦ summable_btdw_squidDigraph hθ,
    btdwKatzCentrality_squidDigraph_zero_lt,
    btdwKatzCentrality_squidDigraph_one_lt⟩

end SquidGraph

end Papers.arxiv_2012_02999

