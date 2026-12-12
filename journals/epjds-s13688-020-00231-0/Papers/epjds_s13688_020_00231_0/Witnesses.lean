/-
Copyright (c) 2026 Carlos Ortiz Marrero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carlos Ortiz Marrero
-/
module

/- Source paper attribution (adapted work):
   Adapted from: Sinan G. Aksoy, Cliff Joslyn, Carlos Ortiz Marrero, Brenda Praggastis, and
   Emilie Purvine, "Hypernetwork science via high-order hypergraph walks", EPJ Data Science 9,
   Article 16 (2020), DOI: https://doi.org/10.1140/epjds/s13688-020-00231-0 (preprint
   arXiv:1906.11295v2). Original paper copyright (c) 2020 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   definitions, theorems, edge-case refinements, and proofs translated and formalized in Lean 4;
   contributed by co-author Carlos Ortiz Marrero under Apache-2.0. See README.md.
-/
public import Papers.epjds_s13688_020_00231_0.Defs
import Papers.epjds_s13688_020_00231_0.CounterexamplesDefs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.NormNum

/-!
# Non-Vacuity Witnesses and Concrete Sanity Checks

Unconditional non-degenerate inhabiting witnesses, positive checks on concrete paper examples
(including Figure 1 dual hypergraphs), and negative boundary tests for
`Papers.epjds_s13688_020_00231_0`.
-/

public section
noncomputable section

open scoped Matrix

namespace Papers.epjds_s13688_020_00231_0.Witnesses

/-! ### Concrete Non-Degenerate Witness Hypergraphs -/

/-- Non-degenerate 4-vertex, 3-edge hypergraph: `e_0 = {0,1,2}`, `e_1 = {1,2,3}`, `e_2 = {2,3,0}`.
Every hyperedge has size 3, pairwise intersections have size 2 (`{1,2}`, `{2,3}`, `{0,2}`), and
they are pairwise incomparable (so `H` has a 2-triangle and a 1-triangle). -/
@[expose]
def witnessTri : Hypergraph (Fin 4) (Fin 3) where
  edges
    | 0 => {0, 1, 2}
    | 1 => {1, 2, 3}
    | 2 => {2, 3, 0}

/-- Figure 1 leftmost author-as-hyperedge dual (EPJ Data Science 9, Article 16 (2020)):
6 papers `{0..5}`, 3 authors `A = {0,2,3,5}`, `B = {0,1,3,4}`, `C = {1,2,4,5}`.
Pairwise intersections `A ∩ B = {0,3}`, `B ∩ C = {1,4}`, `C ∩ A = {2,5}` are size 2, disjoint. -/
@[expose]
def fig1LeftDual : Hypergraph (Fin 6) (Fin 3) where
  edges
    | 0 => {0, 2, 3, 5}
    | 1 => {0, 1, 3, 4}
    | 2 => {1, 2, 4, 5}

/-- Figure 1 rightmost author-as-hyperedge dual (EPJ Data Science 9, Article 16 (2020)):
2 shared papers `{0,1}` authored by all 3 authors `A = B = C = {0, 1}`. -/
@[expose]
def fig1RightDual : Hypergraph (Fin 2) (Fin 3) where
  edges _ := {0, 1}

/-- Cycle graph `C_3 = K_3` on `Fin 3` (2-regular, connected, no isolated vertices,
non-bipartite). -/
abbrev cycle3 : SimpleGraph (Fin 3) := ⊤

/-- Path graph `P_3` on `Fin 3` (`0 - 1 - 2`, connected, bipartite, no isolated vertices). -/
@[expose]
def path3 : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨by rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩
  loopless := ⟨by rintro u (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;> cases h⟩

instance : DecidableRel path3.Adj := fun u v => by
  unfold path3; dsimp; infer_instance

/-! ### 1. Inhabiting Non-Vacuity Witnesses for Exported Theorem Hypothesis Bundles -/

/-- Witness inhabiting `thm_one_line_graph_iso_line_graph` (`∀ i, (H.edges i).Nonempty`)
and `thm_efficiency_and_harmonic_closeness_bounds` (`2 ≤ Fintype.card (H.EsType 2)`). -/
example : (∀ i : Fin 3, (witnessTri.edges i).Nonempty) ∧
    2 ≤ Fintype.card (witnessTri.EsType 2) := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> decide
  · decide

/-- Witness inhabiting `thm_bipartite_bicolorings_count` (`path3.IsBipartite`, non-empty connected
bipartite graph). -/
example : path3.IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun v : Fin 3 => if v = 1 then 1 else 0) ?_⟩
  intro u v huv
  unfold path3 at huv
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Witness inhabiting `thm_graph_connected_and_dist_iff_dual` (`Nonempty`, no isolated vertices)
and `thm_simple_graph_dual_and_two_regular` (`cycle3` is 2-regular). -/
example : (∀ v : Fin 3, ∃ w : Fin 3, cycle3.Adj v w) ∧
    (∀ v : Fin 3, cycle3.degree v = 2) := by
  refine ⟨fun v => ?_, fun v => ?_⟩
  · fin_cases v
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
  · fin_cases v <;> decide

/-- Witness inhabiting `thm_disconnected_def8_collapse` (`¬ H.IsSConnected 1`). -/
example : ¬ twoDisjointSingletons.IsSConnected 1 := by
  intro hconn
  have h0 : (0 : Fin 2) ∈ twoDisjointSingletons.edgesAtLeast 1 := by
    -- Unfold `edgesAtLeast` membership into the edge-size inequality.
    change 1 ≤ (twoDisjointSingletons.edges 0).card; decide
  have h1 : (1 : Fin 2) ∈ twoDisjointSingletons.edgesAtLeast 1 := by
    -- Unfold `edgesAtLeast` membership into the edge-size inequality.
    change 1 ≤ (twoDisjointSingletons.edges 1).card; decide
  obtain ⟨w⟩ := hconn.right 0 h0 1 h1
  rcases w with ⟨nodes, hhead, hlast, _, hchain⟩
  cases nodes with
  | nil => simp at hhead
  | cons a tl =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases tl with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      exact absurd hlast (by decide)
    | cons b tl2 =>
      rw [List.isChain_cons_cons] at hchain
      rcases hchain.left with ⟨hne, hcard⟩
      fin_cases b
      · exact hne rfl
      · exact absurd hcard (by decide)

/-- Witness inhabiting `thm_striangle_implies_estrada` (`IsSTriangleSet 2 {0, 1, 2}` on
`witnessTri` and on `fig1LeftDual`). -/
example : witnessTri.IsSTriangleSet 2 {0, 1, 2} ∧ fig1LeftDual.IsSTriangleSet 2 {0, 1, 2} := by
  refine ⟨⟨0, 1, 2, rfl, by decide, by decide, by decide, ?_⟩,
    ⟨0, 1, 2, rfl, by decide, by decide, by decide, ?_⟩⟩
  · decide
  · decide

/-! ### 2. Positive Sanity Checks on Concrete Paper Examples (Including Fig. 1 Duals) -/

/-- Positive check for Defs. 1–4: vertex degrees, edge sizes, incidence Gram matrix, and weighted
line-graph adjacency on `witnessTri`. -/
example :
    witnessTri.vertexDegree 2 = 3 ∧
    witnessTri.edgeSize 0 = 3 ∧
    (witnessTri.incidenceMatrixᵀ * witnessTri.incidenceMatrix) 0 1 = 2 ∧
    witnessTri.weightedLineAdj 0 1 = 2 ∧
    witnessTri.weightedLineAdj 0 0 = 0 := by
  refine ⟨by decide, by decide, ?_, by decide, by decide⟩
  have hu4 : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rw [Matrix.mul_apply, hu4]
  simp only [Matrix.transpose_apply, Hypergraph.incidenceMatrix, witnessTri,
    Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4))),
    Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
    Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)]
  decide

/-- Positive check for Claim C4.4.8 (EPJ Data Science 9, Article 16 (2020)):
In `fig1LeftDual`, `0, 1, 2, 0` is a closed `2`-cycle (`2`-triangle), while in `fig1RightDual`,
`0, 1, 2, 0` is a closed `2`-trace that is NOT a closed `2`-meander (all intersections equal
`{0, 1}`). -/
example :
    (∃ w : fig1LeftDual.SWalk 2 0 0, w.length = 3 ∧ w.IsSCycle) ∧
    (∃ w : fig1RightDual.SWalk 2 0 0, w.length = 3 ∧ w.IsClosedSTrace ∧ ¬ w.IsClosedSMeander) := by
  refine ⟨⟨{
      nodes := [0, 1, 2, 0]
      head_eq := rfl
      last_eq := rfl
      start_large := by decide
      step_adj := by
        rw [List.isChain_cons_cons, List.isChain_cons_cons, List.isChain_cons_cons]
        exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
          List.isChain_singleton _⟩
    }, rfl, ?_⟩, ⟨{
      nodes := [0, 1, 2, 0]
      head_eq := rfl
      last_eq := rfl
      start_large := by decide
      step_adj := by
        rw [List.isChain_cons_cons, List.isChain_cons_cons, List.isChain_cons_cons]
        exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
          List.isChain_singleton _⟩
    }, rfl, ⟨rfl, by decide⟩, ?_⟩⟩
  · refine ⟨⟨⟨rfl, by decide⟩, ?_⟩, ?_⟩
    · decide
    · decide
  · intro hmeander
    have hnodup := hmeander.right
    simp [Hypergraph.SWalk.intersections, fig1RightDual] at hnodup

/-- Positive check for Claim C4.2.6 (EPJ Data Science 9, Article 16 (2020)):
`fig1LeftDual` and `fig1RightDual` have identical `L_1` and `L_2` adjacency (`K_3` on `Fin 3`),
even though `fig1LeftDual` has 6 vertices and `fig1RightDual` has 2 vertices. -/
example :
    (∀ i j : Fin 3, fig1LeftDual.SAdj 2 i j ↔ i ≠ j) ∧
    (∀ i j : Fin 3, fig1RightDual.SAdj 2 i j ↔ i ≠ j) := by
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp only [Hypergraph.SAdj, fig1LeftDual, fig1RightDual] <;> decide

/-- Positive check for Def. 10: a length-2 `2`-path on `witnessTri` (`0 -> 1 -> 2`) has
incomparable consecutive intersections `{1, 2}` and `{2, 3}`. -/
example : ∃ w : witnessTri.SWalk 2 0 2, w.length = 2 ∧ w.IsSPath := by
  refine ⟨{
    nodes := [0, 1, 2]
    head_eq := rfl
    last_eq := rfl
    start_large := by decide
    step_adj := by
      rw [List.isChain_cons_cons, List.isChain_cons_cons]
      exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, List.isChain_singleton _⟩
  }, rfl, ?_⟩
  refine ⟨⟨by simp only [Hypergraph.SWalk.IsSTrace]; decide, ?_⟩, ?_⟩
  · simp only [Hypergraph.SWalk.intersections, witnessTri]; decide
  · simp only [Hypergraph.SWalk.intersections, witnessTri]; decide

/-! ### 3. Negative and Boundary Sanity Tests -/

/-- Negative test for `thm_bipartite_bicolorings_count`: `K_3` (`cycle3`) is NOT bipartite
(`¬ cycle3.IsBipartite`), confirming `IsBipartite` is non-tautological. -/
example : ¬ cycle3.IsBipartite := by
  rintro ⟨c⟩
  have h01 : c 0 ≠ c 1 := c.valid (by decide)
  have h12 : c 1 ≠ c 2 := c.valid (by decide)
  have h02 : c 0 ≠ c 2 := c.valid (by decide)
  have h0 := (c 0).isLt
  have h1 := (c 1).isLt
  have h2 := (c 2).isLt
  omega

/-- Negative test for `thm_one_line_graph_iso_line_graph`: `withEmptyEdge` violates the nonempty
hyperedges hypothesis (`¬ ∀ i, (withEmptyEdge.edges i).Nonempty`). -/
example : ¬ ∀ i : Fin 2, (withEmptyEdge.edges i).Nonempty := by
  intro h
  exact absurd (h 1) (by decide)

/-- Negative test for `thm_graph_connected_and_dist_iff_dual`: `k2DisjointK1` violates the
no-isolated-vertices hypothesis (`¬ ∀ v, ∃ w, k2DisjointK1.Adj v w`). -/
example : ¬ ∀ v : Fin 3, ∃ w : Fin 3, k2DisjointK1.Adj v w := by
  intro h
  obtain ⟨w, hw⟩ := h 2
  unfold k2DisjointK1 at hw
  simp at hw

/-- Boundary test for Def. 9 (`|E_s| < 2`, Erratum E7): on a 1-edge hypergraph (`|E_1| = 1`),
`sEfficiency 1 = 0` (does not accidentally hit `1` or a junk value) and violates `2 ≤ |E_1|`. -/
example :
    let H : Hypergraph (Fin 1) (Fin 1) := ⟨fun _ => {0}⟩
    ¬ 2 ≤ Fintype.card (H.EsType 1) ∧ H.sEfficiency 1 = 0 := by
  dsimp only
  have hcard : Fintype.card ((⟨fun _ => {0}⟩ : Hypergraph (Fin 1) (Fin 1)).EsType 1) = 1 := by
    decide
  refine ⟨by omega, ?_⟩
  unfold Hypergraph.sEfficiency
  simp [hcard]

/-- Boundary test for Def. 11 (`sWedgeCount = 0`, Erratum E9): on a 3-edge star sharing a single
common intersection `{0}`, no `1`-wedge or `1`-triangle exists, so `sGCC 1 = 0` and `sLCC 1 0 =
  0`. -/
example :
    let star : Hypergraph (Fin 4) (Fin 3) := ⟨fun i =>
      match i with
      | 0 => {0, 1}
      | 1 => {0, 2}
      | 2 => {0, 3}⟩
    ∀ p : Sym2 (Fin 3), ¬ star.IsSWedgeAt 1 0 p := by
  intro star p hp
  refine Sym2.inductionOn p (fun a b hp => ?_) hp
  rcases hp with ⟨ha0, hb0, hab, _, _, hnsub1, _⟩
  fin_cases a <;> fin_cases b
  · exact ha0 rfl
  · exact ha0 rfl
  · exact ha0 rfl
  · exact hb0 rfl
  · exact hab rfl
  · exact hnsub1 (by decide)
  · exact hb0 rfl
  · exact hnsub1 (by decide)
  · exact hab rfl

end Papers.epjds_s13688_020_00231_0.Witnesses
end
end
