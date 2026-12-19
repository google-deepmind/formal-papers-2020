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
public import Papers.epjds_s13688_020_00231_0.CounterexamplesDefs
public import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Tactic.NormNum

/-!
# Formal Edge-Case Counterexamples for Sections 2, 3, and 4.2

Kernel-checked counterexamples showing necessity of explicit simple-graph, `k ≥ 0` / `|e| ≥ s`,
nonempty-edge, and no-isolated-vertex hypotheses for literal claims in Sections 2, 3, and 4.2 of
*EPJ Data Science* 9, Article 16 (2020).
-/

public section
noncomputable section

namespace Papers.epjds_s13688_020_00231_0

/-! ### Erratum E1: Multigraphs Break `L(G*) = G` and "No `s`-Walks for `s > 1`" -/

/-- **Erratum E1 (`/lean disprove`)** (EPJ Data Science 9, Art. 16, Secs. 2 & 3).
`parallelDigon` is a 2-uniform hypergraph (a loopless multigraph per Footnote 2) with 2 edges, yet:
1. Its dual line graph `L(H*)` is simple and has only `1` edge (`Nat.card edgeSet = 1 ≠ 2`), so
   there is no bijection between the edges of `L(H*)` and the edges of `H`, directly refuting
   `L(G*) = G` without a simple-graph hypothesis.
2. Both `H` and its dual `H*` admit length-1 `2`-walks (`0 -> 1`), directly refuting that
   `s`-walks for `s > 1` cannot occur on 2-uniform multigraphs. -/
theorem disprove_E1_multigraph_dual_line_graph :
    parallelDigon.IsKUniform 2 ∧
    Nat.card parallelDigon.dual.lineGraph.edgeSet = 1 ∧
    Fintype.card (Fin 2) = 2 ∧
    IsEmpty (parallelDigon.dual.lineGraph.edgeSet ≃ Fin 2) ∧
    (∃ w : parallelDigon.SWalk 2 0 1, w.length = 1) ∧
    (∃ w : parallelDigon.dual.SWalk 2 0 1, w.length = 1) := by
  have h_adj : ∀ u v : Fin 2, parallelDigon.dual.lineGraph.Adj u v ↔ u ≠ v := by
    intro u v
    constructor
    · intro h; exact h.left
    · intro hne
      refine ⟨hne, ⟨0, ?_⟩⟩
      fin_cases u <;> fin_cases v <;> simp_all [Hypergraph.dual, parallelDigon]
  have h_edge_eq : parallelDigon.dual.lineGraph.edgeSet = {s((0 : Fin 2), 1)} := by
    ext e
    rcases e with ⟨a, b⟩
    simp only [SimpleGraph.mem_edgeSet, Set.mem_singleton_iff, h_adj]
    fin_cases a <;> fin_cases b <;> decide
  have h_edge_card : Nat.card parallelDigon.dual.lineGraph.edgeSet = 1 := by
    rw [h_edge_eq, Nat.card_coe_set_eq, Set.ncard_singleton]
  refine ⟨?_, h_edge_card, by decide, ⟨fun e => ?_⟩, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · have hc := Nat.card_congr e
    rw [h_edge_card] at hc
    simp at hc
  · refine ⟨{
      nodes := [0, 1]
      head_eq := rfl
      last_eq := rfl
      start_large := by decide
      step_adj := by
        rw [List.isChain_cons_cons]
        exact ⟨⟨by decide, by decide⟩, List.isChain_singleton _⟩
    }, rfl⟩
  · refine ⟨{
      nodes := [0, 1]
      head_eq := rfl
      last_eq := rfl
      start_large := by decide
      step_adj := by
        rw [List.isChain_cons_cons]
        exact ⟨⟨by decide, by decide⟩, List.isChain_singleton _⟩
    }, rfl⟩

/-! ### Erratum E2: Length `k = 0` and `|e_{i_0}| ≥ s` Dilemma in Definitions 5 & 6 -/

/-- **Erratum E2 (`/lean disprove`)** (EPJ Data Science 9, Art. 16, Secs. 3, 4.2, & 4.3).
1. If length `k = 0` is disallowed in Definition 5, then on `doubleSingleton` the literal
   positive-length `1`-distance from edge `0` to itself equals `2 ≠ 0`, falsifying Proposition 1
   reflexivity.
2. If length `k = 0` is allowed without requiring `|e_{i_0}| ≥ s` and Definition 6 ranges over
   arbitrary `C ⊆ E`, then on `mixedSizeHypergraph` at `s = 2`, edge `0 ∉ E_2` forms a genuine
   maximal literal `2`-component `{0}` alongside `{1}`, yielding 2 literal `2`-components even
   though `|E_2| = 1` (and `L_2(H)` has only 1 vertex and 1 component). -/
theorem disprove_E2_k_ge_1_and_unrestricted_k0 :
    literalPosLenSDist doubleSingleton 1 ⟨0, by decide⟩ ⟨0, by decide⟩ = 2 ∧
    (0 : Fin 2) ∉ mixedSizeHypergraph.edgesAtLeast 2 ∧
    LiteralIsSConnectedComponent mixedSizeHypergraph 2 {0} ∧
    LiteralIsSConnectedComponent mixedSizeHypergraph 2 {1} ∧
    Fintype.card (mixedSizeHypergraph.EsType 2) = 1 := by
  have h_pos_ge2 : ∀ w : doubleSingleton.SWalk 1 0 0, 1 ≤ w.length → 2 ≤ w.length := by
    intro w hpos
    rcases w with ⟨nodes, hhead, hlast, _, hchain⟩
    simp only [Hypergraph.SWalk.length] at hpos ⊢
    cases nodes with
    | nil => simp at hhead
    | cons a tl =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      cases tl with
      | nil => simp at hpos
      | cons b tl2 =>
        cases tl2 with
        | nil =>
          simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
          subst hlast
          rw [List.isChain_cons_cons] at hchain
          exact absurd rfl hchain.left.left
        | cons c tl3 =>
          simp
  let w2 : doubleSingleton.SWalk 1 0 0 :=
    { nodes := [0, 1, 0]
      head_eq := rfl
      last_eq := rfl
      start_large := by decide
      step_adj := by
        rw [List.isChain_cons_cons, List.isChain_cons_cons]
        exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, List.isChain_singleton _⟩ }
  have h_pos_dist : literalPosLenSDist doubleSingleton 1 ⟨0, by decide⟩ ⟨0, by decide⟩ = 2 := by
    apply le_antisymm
    · exact csInf_le ⟨0, fun _ _ => bot_le⟩ ⟨w2, by decide, rfl⟩
    · refine le_csInf ⟨2, w2, by decide, rfl⟩ ?_
      rintro d ⟨w, hpos, rfl⟩
      exact_mod_cast h_pos_ge2 w hpos
  have h_no_sadj : ∀ a b : Fin 2, ¬ mixedSizeHypergraph.SAdj 2 a b := by
    intro a b ⟨hne, hcard⟩
    fin_cases a <;> fin_cases b
    · exact hne rfl
    · exact absurd hcard (by decide)
    · exact absurd hcard (by decide)
    · exact hne rfl
  have h_no_walk_ne : ∀ a b : Fin 2, a ≠ b →
      IsEmpty (LiteralUnrestrictedSWalk mixedSizeHypergraph 2 a b) := by
    intro a b hab
    refine ⟨fun w => ?_⟩
    rcases w with ⟨nodes, hhead, hlast, hchain⟩
    cases nodes with
    | nil => simp at hhead
    | cons x tl =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      cases tl with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        exact hab hlast
      | cons y tl2 =>
        rw [List.isChain_cons_cons] at hchain
        exact h_no_sadj x y hchain.left
  have h_comp_singleton : ∀ x : Fin 2, LiteralIsSConnectedComponent mixedSizeHypergraph 2 {x} := by
    intro x
    refine ⟨⟨x, rfl⟩, ?_, ?_⟩
    · intro f hf g hg
      rw [Set.mem_singleton_iff] at hf hg
      rw [hf, hg]
      exact ⟨{ nodes := [x], head_eq := rfl, last_eq := rfl, step_adj := List.isChain_singleton x }⟩
    · intro J hJ hsub
      apply Set.Subset.antisymm hsub
      intro y hy
      by_contra hne
      have hne' : x ≠ y := fun h => hne (by simp [h])
      have ⟨w⟩ := hJ x (hsub rfl) y hy
      exact (h_no_walk_ne x y hne').false w
  refine ⟨h_pos_dist, ?_, h_comp_singleton 0, h_comp_singleton 1, by decide⟩
  -- Unfold `edgesAtLeast` membership on edge `0`.
  change ¬ 2 ≤ (mixedSizeHypergraph.edges 0).card
  decide

/-! ### Erratum E3: Empty Hyperedges Break `L_1(H) = L(H)` -/

/-- **Erratum E3 (`/lean disprove`)** (EPJ Data Science 9, Art. 16, Sec. 4.2).
On `withEmptyEdge` (`e_0 = {0}`, `e_1 = ∅`, permitted by Def. 1), `L_1(H)` has 1 vertex while
`L(H)` has 2 vertices, so `L_1(H)` and `L(H)` are not isomorphic. -/
theorem disprove_E3_empty_edge_breaks_L1_eq_L :
    Fintype.card (withEmptyEdge.EsType 1) = 1 ∧
    Fintype.card (Fin 2) = 2 ∧
    IsEmpty (withEmptyEdge.sLineGraph 1 ≃g withEmptyEdge.lineGraph) := by
  have hcard : Fintype.card (withEmptyEdge.EsType 1) = 1 := by decide
  refine ⟨hcard, by decide, ⟨fun iso => ?_⟩⟩
  have h := Fintype.card_congr iso.toEquiv
  rw [hcard] at h
  norm_num at h

/-! ### Erratum E4: Isolated Vertices Break Graph-Case Equivalences on `H*` -/

/-! #### Private helpers for `disprove_E4_isolated_vertex_breaks_graph_dual_equiv` -/

private lemma e4_k2DisjointK1_dual_sconn_and_eff :
    ¬ k2DisjointK1.Connected ∧
    (Hypergraph.ofSimpleGraph k2DisjointK1).dual.IsSConnected 1 ∧
    (2 : Fin 3) ∉ (Hypergraph.ofSimpleGraph k2DisjointK1).dual.edgesAtLeast 1 ∧
    (Hypergraph.ofSimpleGraph k2DisjointK1).dual.sEfficiency 1 = 1 := by
  have h_not_conn : ¬ k2DisjointK1.Connected := by
    intro hconn
    have hreach : k2DisjointK1.Reachable 0 2 := hconn 0 2
    obtain ⟨w⟩ := hreach
    cases w with
    | cons _ _ =>
      have : ∀ x : Fin 3, k2DisjointK1.Reachable 2 x → x = 2 := by
        intro x ⟨p⟩
        cases p with
        | nil => rfl
        | cons ha _ =>
          unfold k2DisjointK1 at ha
          simp at ha
      have := this 0 (hconn 2 0)
      omega
  have h_e01_mem : s((0 : Fin 3), 1) ∈ k2DisjointK1.edgeSet := by simp [k2DisjointK1]
  have h_edges2_empty : ((Hypergraph.ofSimpleGraph k2DisjointK1).dual.edges 2) = ∅ := by
    ext e
    simp only [Hypergraph.dual, Hypergraph.ofSimpleGraph, Finset.mem_filter, Finset.mem_univ,
      true_and, Sym2.mem_toFinset, Finset.notMem_empty, iff_false]
    rcases e with ⟨⟨a, b⟩, hab⟩
    -- Unfold `edgeSet` membership `s(a, b) ∈ k2DisjointK1.edgeSet` to `k2DisjointK1.Adj a b`.
    change k2DisjointK1.Adj a b at hab
    unfold k2DisjointK1 at hab
    dsimp at hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have h_not_mem2 : (2 : Fin 3) ∉ (Hypergraph.ofSimpleGraph k2DisjointK1).dual.edgesAtLeast 1 := by
    simp [Hypergraph.edgesAtLeast, h_edges2_empty]
  have h_mem0 : 1 ≤ ((Hypergraph.ofSimpleGraph k2DisjointK1).dual.edges 0).card :=
    Finset.one_le_card.mpr
      ⟨⟨s(0, 1), h_e01_mem⟩, by simp [Hypergraph.dual, Hypergraph.ofSimpleGraph]⟩
  have h_mem1 : 1 ≤ ((Hypergraph.ofSimpleGraph k2DisjointK1).dual.edges 1).card :=
    Finset.one_le_card.mpr
      ⟨⟨s(0, 1), h_e01_mem⟩, by simp [Hypergraph.dual, Hypergraph.ofSimpleGraph]⟩
  have h_sadj01 : (Hypergraph.ofSimpleGraph k2DisjointK1).dual.SAdj 1 0 1 :=
    ⟨by decide, Finset.one_le_card.mpr ⟨⟨s(0, 1), h_e01_mem⟩,
      by simp [Hypergraph.dual, Hypergraph.ofSimpleGraph]⟩⟩
  have h_sadj10 : (Hypergraph.ofSimpleGraph k2DisjointK1).dual.SAdj 1 1 0 :=
    ⟨by decide, Finset.one_le_card.mpr ⟨⟨s(0, 1), h_e01_mem⟩,
      by simp [Hypergraph.dual, Hypergraph.ofSimpleGraph]⟩⟩
  let hw01 : (Hypergraph.ofSimpleGraph k2DisjointK1).dual.SWalk 1 0 1 :=
    { nodes := [0, 1], head_eq := rfl, last_eq := rfl, start_large := h_mem0,
      step_adj := by rw [List.isChain_cons_cons]; exact ⟨h_sadj01, List.isChain_singleton _⟩ }
  let hw10 : (Hypergraph.ofSimpleGraph k2DisjointK1).dual.SWalk 1 1 0 :=
    { nodes := [1, 0], head_eq := rfl, last_eq := rfl, start_large := h_mem1,
      step_adj := by rw [List.isChain_cons_cons]; exact ⟨h_sadj10, List.isChain_singleton _⟩ }
  have h_sconn : (Hypergraph.ofSimpleGraph k2DisjointK1).dual.IsSConnected 1 := by
    refine ⟨Set.Subset.refl _, fun f hf g hg => ?_⟩
    have hf2 : f ≠ 2 := fun h => h_not_mem2 (h ▸ hf)
    have hg2 : g ≠ 2 := fun h => h_not_mem2 (h ▸ hg)
    fin_cases f <;> fin_cases g
    · exact ⟨Hypergraph.SWalk.nil _ 1 0 h_mem0⟩
    · exact ⟨hw01⟩
    · exact absurd rfl hg2
    · exact ⟨hw10⟩
    · exact ⟨Hypergraph.SWalk.nil _ 1 1 h_mem1⟩
    · exact absurd rfl hg2
    · exact absurd rfl hf2
    · exact absurd rfl hf2
    · exact absurd rfl hf2
  have h_sdist_one : ∀ (u v : (Hypergraph.ofSimpleGraph k2DisjointK1).dual.EsType 1),
      u.val ≠ v.val →
      (w : (Hypergraph.ofSimpleGraph k2DisjointK1).dual.SWalk 1 u.val v.val) →
      w.length = 1 → (Hypergraph.ofSimpleGraph k2DisjointK1).dual.sDist 1 u v = 1 := by
    intro u v huv w0 hw0
    apply le_antisymm
    · exact csInf_le ⟨0, fun _ _ => bot_le⟩ ⟨w0, by simp [hw0]⟩
    · refine le_csInf ⟨1, w0, by simp [hw0]⟩ ?_
      rintro d ⟨w, rfl⟩
      rcases w with ⟨nodes, hhead, hlast, _, _⟩
      cases nodes with
      | nil => simp at hhead
      | cons a tl =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        cases tl with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast
          exact absurd hlast huv
        | cons _ _ =>
          simp only [Hypergraph.SWalk.length, List.length_cons, Nat.add_sub_cancel]
          exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have h_sdist01 := h_sdist_one ⟨0, h_mem0⟩ ⟨1, h_mem1⟩ (by decide : (0 : Fin 3) ≠ 1) hw01 rfl
  have h_sdist10 := h_sdist_one ⟨1, h_mem1⟩ ⟨0, h_mem0⟩ (by decide : (1 : Fin 3) ≠ 0) hw10 rfl
  have h_eff : (Hypergraph.ofSimpleGraph k2DisjointK1).dual.sEfficiency 1 = 1 := by
    let H := (Hypergraph.ofSimpleGraph k2DisjointK1).dual
    have h_univ : (Finset.univ : Finset (H.EsType 1)) = {⟨0, h_mem0⟩, ⟨1, h_mem1⟩} := by
      ext ⟨x, hx⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
        true_iff]
      fin_cases x
      · left; rfl
      · right; rfl
      · exact absurd hx h_not_mem2
    have h_card : Fintype.card (H.EsType 1) = 2 := by
      rw [Fintype.card_eq_sum_ones, h_univ, Finset.sum_pair (by intro h; simp at h)]
    unfold Hypergraph.sEfficiency
    -- Unfold `let` bindings in `sEfficiency` using `H`.
    change (if Fintype.card (H.EsType 1) < 2 then 0
      else ((2 * Nat.choose (Fintype.card (H.EsType 1)) 2 : ℕ) : ℝ)⁻¹ *
        ∑ a : H.EsType 1, ∑ b : H.EsType 1,
          if a ≠ b then Hypergraph.invENatDist (H.sDist 1 a b) else 0) = 1
    rw [h_card]
    have hne01 : (⟨0, h_mem0⟩ : H.EsType 1) ≠ ⟨1, h_mem1⟩ := by intro h; simp at h
    rw [h_univ]
    simp only [Finset.sum_pair hne01, ne_eq, not_true_eq_false, ↓reduceIte, hne01, hne01.symm,
      not_false_eq_true, zero_add, add_zero]
    rw [h_sdist01, h_sdist10, invENatDist_one]
    norm_num
  exact ⟨h_not_conn, h_sconn, h_not_mem2, h_eff⟩

private lemma e4_k2DisjointK1_graph_eff : graphEfficiency k2DisjointK1 = 1 / 3 := by
  have h_nr : ∀ u : Fin 3, u ≠ 2 → ¬ k2DisjointK1.Reachable u 2 := by
    rintro u hu ⟨w⟩
    have h2 : ∀ x : Fin 3, k2DisjointK1.Reachable 2 x → x = 2 := by
      intro x ⟨p⟩
      cases p with
      | nil => rfl
      | cons ha _ => unfold k2DisjointK1 at ha; simp at ha
    exact hu (h2 u w.reverse.reachable)
  have h_ed01 : k2DisjointK1.edist 0 1 = 1 := by
    apply le_antisymm
    · exact SimpleGraph.edist_le (SimpleGraph.Walk.cons (by decide : k2DisjointK1.Adj 0 1) .nil)
    · exact Order.succ_le_of_lt (SimpleGraph.edist_pos_of_ne (by decide))
  have h_ed10 : k2DisjointK1.edist 1 0 = 1 := by rw [SimpleGraph.edist_comm]; exact h_ed01
  have h_ed02 : k2DisjointK1.edist 0 2 = ⊤ :=
    SimpleGraph.edist_eq_top_of_not_reachable (h_nr 0 (by decide))
  have h_ed20 : k2DisjointK1.edist 2 0 = ⊤ := by rw [SimpleGraph.edist_comm]; exact h_ed02
  have h_ed12 : k2DisjointK1.edist 1 2 = ⊤ :=
    SimpleGraph.edist_eq_top_of_not_reachable (h_nr 1 (by decide))
  have h_ed21 : k2DisjointK1.edist 2 1 = ⊤ := by rw [SimpleGraph.edist_comm]; exact h_ed12
  unfold graphEfficiency
  have hu3 : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  have hc3 : Fintype.card (Fin 3) = 3 := by decide
  rw [hc3]
  simp only [hu3, Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
    Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte,
    (by decide : (0 : Fin 3) ≠ 1), (by decide : (0 : Fin 3) ≠ 2),
    (by decide : (1 : Fin 3) ≠ 0), (by decide : (1 : Fin 3) ≠ 2),
    (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1),
    not_false_eq_true, h_ed01, h_ed10, h_ed02, h_ed20, h_ed12, h_ed21,
    invENatDist_one, invENatDist_top]
  norm_num

private lemma e4_k3DisjointK1_dual_e3_empty :
    (Hypergraph.ofSimpleGraph k3DisjointK1).dual.edges 3 = ∅ := by
  ext e
  simp only [Hypergraph.dual, Hypergraph.ofSimpleGraph, Finset.mem_filter, Finset.mem_univ,
    true_and, Sym2.mem_toFinset, Finset.notMem_empty, iff_false]
  rcases e with ⟨⟨a, b⟩, hab⟩
  -- Unfold `edgeSet` membership `s(a, b) ∈ k3DisjointK1.edgeSet` to `k3DisjointK1.Adj a b`.
  change k3DisjointK1.Adj a b at hab
  intro hmem
  simp only [Sym2.mem_iff] at hmem
  rcases hmem with rfl | rfl
  · exact hab.right.left rfl
  · exact hab.right.right rfl

private lemma e4_k3DisjointK1_dual_inter_ne
    (a b : Fin 4) (hab : a ≠ b) (ha3 : a ≠ 3) (hb3 : b ≠ 3) :
    (Hypergraph.ofSimpleGraph k3DisjointK1).dual.edges a ∩
      (Hypergraph.ofSimpleGraph k3DisjointK1).dual.edges b =
        {⟨s(a, b), by simp [k3DisjointK1, hab, ha3, hb3]⟩} := by
  ext e
  simp only [Hypergraph.dual, Hypergraph.ofSimpleGraph, Finset.mem_inter, Finset.mem_filter,
    Finset.mem_univ, true_and, Sym2.mem_toFinset, Finset.mem_singleton]
  constructor
  · rintro ⟨ha, hb⟩
    apply Subtype.ext
    rcases e with ⟨⟨x, y⟩, _⟩
    exact Sym2.eq_iff.mpr (by
      simp only [Sym2.mem_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · left; exact ⟨rfl, rfl⟩
      · right; exact ⟨rfl, rfl⟩
      · exact absurd rfl hab)
  · rintro rfl
    exact ⟨Sym2.mem_mk_left a b, Sym2.mem_mk_right a b⟩

private lemma e4_k3DisjointK1_tri_set (f a b : Fin 4)
    (hf3 : f ≠ 3) (ha3 : a ≠ 3) (hb3 : b ≠ 3) (hfa : f ≠ a) (hfb : f ≠ b) (hab : a ≠ b) :
    (Hypergraph.ofSimpleGraph k3DisjointK1).dual.IsSTriangleSet 1 {f, a, b} := by
  refine ⟨f, a, b, rfl, hfa, hab, hfb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [e4_k3DisjointK1_dual_inter_ne f a hfa hf3 ha3,
      e4_k3DisjointK1_dual_inter_ne a b hab ha3 hb3,
      e4_k3DisjointK1_dual_inter_ne b f hfb.symm hb3 hf3]
  · simp
  · simp
  · simp
  · intro h; have := congrArg Subtype.val (Finset.singleton_subset_singleton.mp h)
    rw [Sym2.eq_iff] at this; rcases this with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hfa h1
    · exact hfb h1
  · intro h; have := congrArg Subtype.val (Finset.singleton_subset_singleton.mp h)
    rw [Sym2.eq_iff] at this; rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hfa.symm h1
    · exact hfb.symm h2
  · intro h; have := congrArg Subtype.val (Finset.singleton_subset_singleton.mp h)
    rw [Sym2.eq_iff] at this; rcases this with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hab h1
    · exact hfa.symm h1
  · intro h; have := congrArg Subtype.val (Finset.singleton_subset_singleton.mp h)
    rw [Sym2.eq_iff] at this; rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hab.symm h1
    · exact hfa h2
  · intro h; have := congrArg Subtype.val (Finset.singleton_subset_singleton.mp h)
    rw [Sym2.eq_iff] at this; rcases this with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hfb.symm h1
    · exact hab.symm h1
  · intro h; have := congrArg Subtype.val (Finset.singleton_subset_singleton.mp h)
    rw [Sym2.eq_iff] at this; rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hfb h1
    · exact hab h2

private lemma e4_k3DisjointK1_wedge_and_tri_at (f a b : Fin 4)
    (hf3 : f ≠ 3) (ha3 : a ≠ 3) (hb3 : b ≠ 3) (hfa : f ≠ a) (hfb : f ≠ b) (hab : a ≠ b) :
    (Hypergraph.ofSimpleGraph k3DisjointK1).dual.sWedgeCountAt 1 f = 1 ∧
      (Hypergraph.ofSimpleGraph k3DisjointK1).dual.sTriangleCountAt 1 f = 1 := by
  let H3 := (Hypergraph.ofSimpleGraph k3DisjointK1).dual
  have h_e3_empty : H3.edges 3 = ∅ := e4_k3DisjointK1_dual_e3_empty
  have h_all_ne : ∀ x : Fin 4, x = f ∨ x = a ∨ x = b ∨ x = 3 := by
    intro x
    have hcard4 : ({f, a, b, 3} : Finset (Fin 4)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hfa, hfb, hf3]),
        Finset.card_insert_of_notMem (by simp [hab, ha3]),
        Finset.card_insert_of_notMem (by simp [hb3]), Finset.card_singleton]
    have hequniv : ({f, a, b, 3} : Finset (Fin 4)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hcard4]; decide)
    have hmem : x ∈ ({f, a, b, 3} : Finset (Fin 4)) := by rw [hequniv]; exact Finset.mem_univ x
    simpa using hmem
  have h_s3_not_wedge : ∀ x : Fin 4, ¬ H3.IsSWedgeAt 1 f s(3, x) := by
    intro x hw
    rcases hw with ⟨_, _, _, hcard, _⟩
    simp [h_e3_empty] at hcard
  have hw_ab : H3.IsSWedgeAt 1 f s(a, b) := by
    -- Unfold `IsSWedgeAt` on `s(a, b)` centered at `f`.
    change a ≠ f ∧ b ≠ f ∧ a ≠ b ∧
      1 ≤ (H3.edges a ∩ H3.edges f).card ∧ 1 ≤ (H3.edges f ∩ H3.edges b).card ∧
      ¬ (H3.edges a ∩ H3.edges f ⊆ H3.edges f ∩ H3.edges b) ∧
      ¬ (H3.edges f ∩ H3.edges b ⊆ H3.edges a ∩ H3.edges f)
    rw [e4_k3DisjointK1_dual_inter_ne a f hfa.symm ha3 hf3,
      e4_k3DisjointK1_dual_inter_ne f b hfb hf3 hb3]
    refine ⟨hfa.symm, hfb.symm, hab, by simp, by simp, ?_, ?_⟩
    · intro hsub
      have hsym : s(a, f) = s(f, b) :=
        congrArg Subtype.val (Finset.singleton_subset_singleton.mp hsub)
      rw [Sym2.eq_iff] at hsym; rcases hsym with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hfa.symm h1
      · exact hab h1
    · intro hsub
      have hsym : s(f, b) = s(a, f) :=
        congrArg Subtype.val (Finset.singleton_subset_singleton.mp hsub)
      rw [Sym2.eq_iff] at hsym; rcases hsym with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hfa h1
      · exact hab.symm h2
  have h_tri_set : H3.IsSTriangleSet 1 {f, a, b} :=
    e4_k3DisjointK1_tri_set f a b hf3 ha3 hb3 hfa hfb hab
  constructor
  · classical
    unfold Hypergraph.sWedgeCountAt
    have h_eq : (Finset.univ.filter fun p : Sym2 (Fin 4) => H3.IsSWedgeAt 1 f p) = {s(a, b)} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hp
        refine Sym2.inductionOn p (fun x y hp => ?_) hp
        have hx3 : x ≠ 3 := fun hx => by subst hx; exact h_s3_not_wedge y hp
        have hy3 : y ≠ 3 := fun hy => by
          subst hy; rw [Sym2.eq_swap] at hp; exact h_s3_not_wedge x hp
        rcases hp with ⟨hxf, hyf, hxy, _⟩
        rcases h_all_ne x with rfl | rfl | rfl | rfl
        · exact absurd rfl hxf
        · rcases h_all_ne y with rfl | rfl | rfl | rfl
          · exact absurd rfl hyf
          · exact absurd rfl hxy
          · rfl
          · exact absurd rfl hy3
        · rcases h_all_ne y with rfl | rfl | rfl | rfl
          · exact absurd rfl hyf
          · exact Sym2.eq_swap
          · exact absurd rfl hxy
          · exact absurd rfl hy3
        · exact absurd rfl hx3
      · rintro rfl; exact hw_ab
    simpa using congrArg Finset.card h_eq
  · classical
    unfold Hypergraph.sTriangleCountAt
    have h_eq : (Finset.univ.filter fun T : Finset (Fin 4) => f ∈ T ∧ H3.IsSTriangleSet 1 T) =
        {{f, a, b}} := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨_, x, y, z, rfl, hxy, hyz, hxz, h1, h2, h3, _⟩
        have hx3 : x ≠ 3 := by intro h; subst h; simp [h_e3_empty] at h1
        have hy3 : y ≠ 3 := by intro h; subst h; simp [h_e3_empty] at h2
        have hz3 : z ≠ 3 := by intro h; subst h; simp [h_e3_empty] at h3
        have hsub : ({x, y, z} : Finset (Fin 4)) ⊆ {f, a, b} := by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
          rcases hu with rfl | rfl | rfl
          · rcases h_all_ne u with rfl | rfl | rfl | rfl <;> simp_all
          · rcases h_all_ne u with rfl | rfl | rfl | rfl <;> simp_all
          · rcases h_all_ne u with rfl | rfl | rfl | rfl <;> simp_all
        have hcard_xyz : ({x, y, z} : Finset (Fin 4)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
            Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
        have hcard_fab : ({f, a, b} : Finset (Fin 4)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hfa, hfb]),
            Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]
        exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard_fab, hcard_xyz])
      · rintro rfl; exact ⟨by simp, h_tri_set⟩
    simpa using congrArg Finset.card h_eq

private lemma e4_k3DisjointK1_dual_mlcc :
    (3 : Fin 4) ∉ (Hypergraph.ofSimpleGraph k3DisjointK1).dual.edgesAtLeast 1 ∧
    (Hypergraph.ofSimpleGraph k3DisjointK1).dual.meanSLCC 1 = 1 := by
  let H3 := (Hypergraph.ofSimpleGraph k3DisjointK1).dual
  have h_e01 : s((0 : Fin 4), 1) ∈ k3DisjointK1.edgeSet := by simp [k3DisjointK1]
  have h_e12 : s((1 : Fin 4), 2) ∈ k3DisjointK1.edgeSet := by simp [k3DisjointK1]
  have h_m0 : 1 ≤ (H3.edges 0).card :=
    Finset.one_le_card.mpr ⟨⟨s(0, 1), h_e01⟩, by simp [H3, Hypergraph.dual,
      Hypergraph.ofSimpleGraph]⟩
  have h_m1 : 1 ≤ (H3.edges 1).card :=
    Finset.one_le_card.mpr ⟨⟨s(0, 1), h_e01⟩, by simp [H3, Hypergraph.dual,
      Hypergraph.ofSimpleGraph]⟩
  have h_m2 : 1 ≤ (H3.edges 2).card :=
    Finset.one_le_card.mpr ⟨⟨s(1, 2), h_e12⟩, by simp [H3, Hypergraph.dual,
      Hypergraph.ofSimpleGraph]⟩
  have h_not_m3 : ¬ 1 ≤ (H3.edges 3).card := by simp [H3, e4_k3DisjointK1_dual_e3_empty]
  have h_lcc0 : H3.sLCC 1 0 = 1 := by
    have ⟨hw, ht⟩ := e4_k3DisjointK1_wedge_and_tri_at 0 1 2 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    simp [Hypergraph.sLCC, H3, hw, ht]
  have h_lcc1 : H3.sLCC 1 1 = 1 := by
    have ⟨hw, ht⟩ := e4_k3DisjointK1_wedge_and_tri_at 1 0 2 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    simp [Hypergraph.sLCC, H3, hw, ht]
  have h_lcc2 : H3.sLCC 1 2 = 1 := by
    have ⟨hw, ht⟩ := e4_k3DisjointK1_wedge_and_tri_at 2 0 1 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    simp [Hypergraph.sLCC, H3, hw, ht]
  have h_univ3 : (Finset.univ : Finset (H3.EsType 1)) = {⟨0, h_m0⟩, ⟨1, h_m1⟩, ⟨2, h_m2⟩} := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      true_iff]
    fin_cases x
    · left; rfl
    · right; left; rfl
    · right; right; rfl
    · exact absurd hx h_not_m3
  have h_card3 : Fintype.card (H3.EsType 1) = 3 := by
    rw [Fintype.card_eq_sum_ones, h_univ3,
      Finset.sum_insert (by simp), Finset.sum_pair (by intro h; simp at h)]
    norm_num
  refine ⟨by simp [Hypergraph.edgesAtLeast, e4_k3DisjointK1_dual_e3_empty], ?_⟩
  unfold Hypergraph.meanSLCC
  -- Unfold `let` bindings in `meanSLCC` using `H3`.
  change (if Fintype.card (H3.EsType 1) = 0 then 0
    else ((Fintype.card (H3.EsType 1) : ℕ) : ℝ)⁻¹ * ∑ f : H3.EsType 1, H3.sLCC 1 f.val) = 1
  rw [h_card3, h_univ3, Finset.sum_insert (by simp), Finset.sum_pair (by intro h; simp at h),
    h_lcc0, h_lcc1, h_lcc2]
  norm_num

private lemma e4_k3DisjointK1_graph_mlcc : graphMeanLCC k3DisjointK1 = 3 / 4 := by
  have hdeg3 : k3DisjointK1.degree 3 = 0 := by decide
  have hdeg0 : k3DisjointK1.degree 0 = 2 := by decide
  have hdeg1 : k3DisjointK1.degree 1 = 2 := by decide
  have hdeg2 : k3DisjointK1.degree 2 = 2 := by decide
  have h_lcc_v : ∀ v a b : Fin 4, v ≠ 3 → a ≠ 3 → b ≠ 3 → v ≠ a → v ≠ b → a ≠ b →
      k3DisjointK1.degree v = 2 → graphLCC k3DisjointK1 v = 1 := by
    intro v a b hv3 ha3 hb3 hva hvb hab hdeg
    classical
    unfold graphLCC
    dsimp only
    rw [hdeg]
    have hcard4 : ({v, a, b, 3} : Finset (Fin 4)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hva, hvb, hv3]),
        Finset.card_insert_of_notMem (by simp [hab, ha3]),
        Finset.card_insert_of_notMem (by simp [hb3]), Finset.card_singleton]
    have h_all4 : ∀ x : Fin 4, x = v ∨ x = a ∨ x = b ∨ x = 3 := by
      intro x
      have heq4 : ({v, a, b, 3} : Finset (Fin 4)) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [hcard4]; decide)
      have hm : x ∈ ({v, a, b, 3} : Finset (Fin 4)) := by rw [heq4]; exact Finset.mem_univ x
      simpa using hm
    have h_filt : (Finset.univ.filter fun p : Sym2 (Fin 4) =>
        Sym2.lift ⟨fun x y => k3DisjointK1.Adj v x ∧ k3DisjointK1.Adj v y ∧ k3DisjointK1.Adj x y,
          by intro x y; apply propext; constructor <;> rintro ⟨h1, h2, h3⟩ <;>
            exact ⟨h2, h1, h3.symm⟩⟩ p) = {s(a, b)} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hp
        refine Sym2.inductionOn p (fun x y hp => ?_) hp
        rcases hp with ⟨hvx, hvy, hxy⟩
        rcases h_all4 x with rfl | rfl | rfl | rfl
        · exact absurd hvx (k3DisjointK1.loopless.irrefl _)
        · rcases h_all4 y with rfl | rfl | rfl | rfl
          · exact absurd hvy (k3DisjointK1.loopless.irrefl _)
          · exact absurd hxy (k3DisjointK1.loopless.irrefl _)
          · rfl
          · exact absurd rfl hvy.right.right
        · rcases h_all4 y with rfl | rfl | rfl | rfl
          · exact absurd hvy (k3DisjointK1.loopless.irrefl _)
          · exact Sym2.eq_swap
          · exact absurd hxy (k3DisjointK1.loopless.irrefl _)
          · exact absurd rfl hvy.right.right
        · exact absurd rfl hvx.right.right
      · rintro rfl
        exact ⟨⟨hva, hv3, ha3⟩, ⟨hvb, hv3, hb3⟩, ⟨hab, ha3, hb3⟩⟩
    simp only [Nat.lt_irrefl, h_filt, Finset.card_singleton]
    norm_num
  have hg0 := h_lcc_v 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hdeg0
  have hg1 := h_lcc_v 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hdeg1
  have hg2 := h_lcc_v 2 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hdeg2
  have hg3 : graphLCC k3DisjointK1 3 = 0 := by unfold graphLCC; simp [hdeg3]
  unfold graphMeanLCC
  have hu4 : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  have hc4 : Fintype.card (Fin 4) = 4 := by decide
  rw [hc4]
  simp only [hu4, Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4))),
    Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
    Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3), hg0, hg1, hg2, hg3]
  norm_num

/-- **Erratum E4 (`/lean disprove`)** (EPJ Data Science 9, Art. 16, Secs. 4.2, 4.3, & 4.4).
Even after applying the E6 and E9 repairs (isolating Erratum E4 from E6/E9):
1. `k2DisjointK1 = K_2 ⊔ K_1` is disconnected (`¬ k2DisjointK1.Connected`), yet its dual is
   `1`-connected (`(ofSimpleGraph k2DisjointK1).dual.IsSConnected 1`), and vertex `2` drops out of
   `E_1(G*)` (`2 ∉ edgesAtLeast 1`).
2. `k2DisjointK1` has standard graph efficiency `1 / 3`, while its dual has `1`-efficiency `1`
   (`1 / 3 ≠ 1`).
3. `k3DisjointK1 = K_3 ⊔ K_1` drops isolated vertex `3` from `E_1(G*)` and has Watts-Strogatz mean
   graph LCC `3 / 4`, while its dual has mean `1`-LCC `1` over `E_1` (`3 / 4 ≠ 1`). -/
theorem disprove_E4_isolated_vertex_breaks_graph_dual_equiv :
    ¬ k2DisjointK1.Connected ∧
    (Hypergraph.ofSimpleGraph k2DisjointK1).dual.IsSConnected 1 ∧
    (2 : Fin 3) ∉ (Hypergraph.ofSimpleGraph k2DisjointK1).dual.edgesAtLeast 1 ∧
    graphEfficiency k2DisjointK1 = 1 / 3 ∧
    (Hypergraph.ofSimpleGraph k2DisjointK1).dual.sEfficiency 1 = 1 ∧
    graphEfficiency k2DisjointK1 ≠ (Hypergraph.ofSimpleGraph k2DisjointK1).dual.sEfficiency 1 ∧
    (3 : Fin 4) ∉ (Hypergraph.ofSimpleGraph k3DisjointK1).dual.edgesAtLeast 1 ∧
    graphMeanLCC k3DisjointK1 = 3 / 4 ∧
    (Hypergraph.ofSimpleGraph k3DisjointK1).dual.meanSLCC 1 = 1 ∧
    graphMeanLCC k3DisjointK1 ≠ (Hypergraph.ofSimpleGraph k3DisjointK1).dual.meanSLCC 1 := by
  obtain ⟨h_not_conn, h_sconn, h_not_mem2, h_eff⟩ := e4_k2DisjointK1_dual_sconn_and_eff
  have h_geff := e4_k2DisjointK1_graph_eff
  obtain ⟨h_not_mem3, h_mlcc⟩ := e4_k3DisjointK1_dual_mlcc
  have h_glcc := e4_k3DisjointK1_graph_mlcc
  exact ⟨h_not_conn, h_sconn, h_not_mem2, h_geff, h_eff, by rw [h_geff, h_eff]; norm_num,
    h_not_mem3, h_glcc, h_mlcc, by rw [h_glcc, h_mlcc]; norm_num⟩

end Papers.epjds_s13688_020_00231_0
end
end
