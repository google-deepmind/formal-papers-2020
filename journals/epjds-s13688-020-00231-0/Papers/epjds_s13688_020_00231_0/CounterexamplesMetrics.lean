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
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Tactic.NormNum

/-!
# Formal Edge-Case Counterexamples for Sections 4.3 and 4.4

Kernel-checked counterexamples for disconnected `s`-distance infinity, the factor-of-2 ordered-pair
efficiency normalization in Definition 9(ii), Section 4.4 graph-case open `1`-trace and `s ≥ 2`
claims, and factor-of-3 ordered-sequence clustering in Definition 11 of *EPJ Data Science* 9,
Article 16 (2020).
-/

public section
noncomputable section

namespace Papers.epjds_s13688_020_00231_0

/-! ### Erratum E5: Disconnected Hypergraphs Yield Infinite `s`-Distance -/

/-- **Erratum E5 (`/lean disprove`)** (EPJ Data Science 9, Art. 16, Prop. 1).
On `twoDisjointSingletons` (`e_0 = {0}`, `e_1 = {1}`), both hyperedges lie in `E_1`, yet
`d_1(e_0, e_1) = ⊤` (not in `ℤ_{≥ 0}`), showing Proposition 1 requires an extended metric space
(`ℕ∞`) codomain rather than a finite metric space. -/
theorem disprove_E5_disconnected_sdist_infinite :
    ∃ (a b : twoDisjointSingletons.EsType 1),
      twoDisjointSingletons.sDist 1 a b = ⊤ ∧
      ∀ n : ℕ, twoDisjointSingletons.sDist 1 a b ≠ (n : ℕ∞) := by
  refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ?_, ?_⟩
  · have h_empty : {d : ℕ∞ | ∃ w : twoDisjointSingletons.SWalk 1 0 1, d = (w.length : ℕ∞)} = ∅ := by
      ext d
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      rintro ⟨nodes, hhead, hlast, _, hchain⟩ _
      cases nodes with
      | nil => simp at hhead
      | cons x tl =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        cases tl with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast
          exact absurd hlast (by decide)
        | cons y tl2 =>
          rw [List.isChain_cons_cons] at hchain
          rcases hchain.left with ⟨hne, hcard⟩
          fin_cases y
          · exact hne rfl
          · exact absurd hcard (by decide)
    rw [Hypergraph.sDist, h_empty, sInf_empty]
  · intro n
    have h_empty : {d : ℕ∞ | ∃ w : twoDisjointSingletons.SWalk 1 0 1, d = (w.length : ℕ∞)} = ∅ := by
      ext d
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      rintro ⟨nodes, hhead, hlast, _, hchain⟩ _
      cases nodes with
      | nil => simp at hhead
      | cons x tl =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        cases tl with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast
          exact absurd hlast (by decide)
        | cons y tl2 =>
          rw [List.isChain_cons_cons] at hchain
          rcases hchain.left with ⟨hne, hcard⟩
          fin_cases y
          · exact hne rfl
          · exact absurd hcard (by decide)
    rw [Hypergraph.sDist, h_empty, sInf_empty]
    exact ENat.top_ne_natCast n

/-! ### Erratum E6: Factor-of-2 Ordered-vs.-Unordered Pair Bug in Defs. 8(ii) and 9(ii) -/

/-- **Erratum E6 (`/lean disprove`)** (EPJ Data Science 9, Art. 16, Sec. 4.3 Defs. 8(ii) & 9(ii)).
On `twoOverlappingEdges` (`e_0 = {0, 1}`, `e_1 = {1, 2}`), `|E_1| = 2` and `d_1(e_0, e_1) = 1`:
1. The literal published Def. 9(ii) formula evaluates to `2 > 1`, directly contradicting the
   published claim that average `s`-efficiency lies in `[0, 1]`.
2. The literal published Def. 8(ii) formula evaluates to `2` instead of the true mean distance `1`.
3. Under the repaired unordered-pair normalization, `sEfficiency 1 = 1` and `sAvgDist 1 = 1`. -/
theorem disprove_E6_ordered_sum_factor_two_efficiency_gt_one :
    literalPublishedEfficiency twoOverlappingEdges 1 = 2 ∧
    1 < literalPublishedEfficiency twoOverlappingEdges 1 ∧
    twoOverlappingEdges.sEfficiency 1 = 1 ∧
    literalPublishedAvgDist twoOverlappingEdges 1 = 2 ∧
    twoOverlappingEdges.sAvgDist 1 = 1 := by
  have h0 : 1 ≤ (twoOverlappingEdges.edges 0).card := by decide
  have h1 : 1 ≤ (twoOverlappingEdges.edges 1).card := by decide
  have h_dist_self : ∀ a : twoOverlappingEdges.EsType 1, twoOverlappingEdges.sDist 1 a a = 0 := by
    intro a
    apply le_antisymm
    · exact csInf_le ⟨0, fun _ _ => bot_le⟩ ⟨Hypergraph.SWalk.nil _ 1 a.val a.property, rfl⟩
    · exact bot_le
  have h_dist_ne : ∀ (a b : twoOverlappingEdges.EsType 1), a ≠ b →
      twoOverlappingEdges.sDist 1 a b = 1 := by
    intro a b hab
    have hval : a.val ≠ b.val := fun h => hab (Subtype.ext h)
    have hadj : twoOverlappingEdges.SAdj 1 a.val b.val := by
      rcases a with ⟨a, _⟩; rcases b with ⟨b, _⟩
      -- Unfold `SAdj 1` on concrete indices `a, b : Fin 2`.
      change a ≠ b ∧ 1 ≤ (twoOverlappingEdges.edges a ∩ twoOverlappingEdges.edges b).card
      fin_cases a <;> fin_cases b
      · exact absurd rfl hval
      · exact ⟨by decide, by decide⟩
      · exact ⟨by decide, by decide⟩
      · exact absurd rfl hval
    let hw : twoOverlappingEdges.SWalk 1 a.val b.val :=
      { nodes := [a.val, b.val]
        head_eq := rfl
        last_eq := rfl
        start_large := a.property
        step_adj := by rw [List.isChain_cons_cons]; exact ⟨hadj, List.isChain_singleton _⟩ }
    apply le_antisymm
    · exact csInf_le ⟨0, fun _ _ => bot_le⟩ ⟨hw, rfl⟩
    · refine le_csInf ⟨1, hw, rfl⟩ ?_
      rintro d ⟨w, rfl⟩
      rcases w with ⟨nodes, hhead, hlast, _, _⟩
      cases nodes with
      | nil => simp at hhead
      | cons x tl =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        cases tl with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast
          exact absurd hlast hval
        | cons y tl2 =>
          simp only [Hypergraph.SWalk.length, List.length_cons, Nat.add_sub_cancel]
          exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have h_univ : (Finset.univ : Finset (twoOverlappingEdges.EsType 1)) = {⟨0, h0⟩, ⟨1, h1⟩} := by
    ext ⟨x, hx⟩
    fin_cases x <;> simp
  have h_card : Fintype.card (twoOverlappingEdges.EsType 1) = 2 := by
    rw [Fintype.card_eq_sum_ones, h_univ, Finset.sum_pair (by intro h; simp at h)]
  have hne01 : (⟨0, h0⟩ : twoOverlappingEdges.EsType 1) ≠ ⟨1, h1⟩ := by intro h; simp at h
  have h_lit_eff : literalPublishedEfficiency twoOverlappingEdges 1 = 2 := by
    unfold literalPublishedEfficiency
    dsimp only
    rw [h_card, h_univ]
    simp only [Finset.sum_pair hne01, ne_eq, not_true_eq_false, ↓reduceIte, hne01, hne01.symm,
      not_false_eq_true, zero_add, add_zero]
    rw [h_dist_ne ⟨0, h0⟩ ⟨1, h1⟩ hne01, h_dist_ne ⟨1, h1⟩ ⟨0, h0⟩ hne01.symm, invENatDist_one]
    norm_num
  have h_rep_eff : twoOverlappingEdges.sEfficiency 1 = 1 := by
    unfold Hypergraph.sEfficiency
    dsimp only
    rw [h_card, h_univ]
    simp only [Finset.sum_pair hne01, ne_eq, not_true_eq_false, ↓reduceIte, hne01, hne01.symm,
      not_false_eq_true, zero_add, add_zero]
    rw [h_dist_ne ⟨0, h0⟩ ⟨1, h1⟩ hne01, h_dist_ne ⟨1, h1⟩ ⟨0, h0⟩ hne01.symm, invENatDist_one]
    norm_num
  have h_lit_avg : literalPublishedAvgDist twoOverlappingEdges 1 = 2 := by
    unfold literalPublishedAvgDist
    dsimp only
    rw [h_card, h_univ]
    simp only [Finset.sum_pair hne01]
    rw [h_dist_self ⟨0, h0⟩, h_dist_self ⟨1, h1⟩,
      h_dist_ne ⟨0, h0⟩ ⟨1, h1⟩ hne01, h_dist_ne ⟨1, h1⟩ ⟨0, h0⟩ hne01.symm,
      enatToENNReal_zero, enatToENNReal_one]
    norm_num
  have h_rep_avg : twoOverlappingEdges.sAvgDist 1 = 1 := by
    unfold Hypergraph.sAvgDist
    dsimp only
    rw [h_card, h_univ]
    simp only [Finset.sum_pair hne01, ne_eq, not_true_eq_false, ↓reduceIte, hne01, hne01.symm,
      not_false_eq_true, zero_add, add_zero]
    rw [h_dist_ne ⟨0, h0⟩ ⟨1, h1⟩ hne01, h_dist_ne ⟨1, h1⟩ ⟨0, h0⟩ hne01.symm, enatToENNReal_one]
    norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by simp)
  exact ⟨h_lit_eff, by linarith, h_rep_eff, h_lit_avg, h_rep_avg⟩

/-! ### Erratum E8a: Open `1`-Traces on Any Simple Graph Dual Cannot Repeat an Edge -/

/-- **Erratum E8a (`/lean disprove`)** (EPJ Data Science 9, Art. 16, Sec. 4.4).
Universal impossibility refuting "If `H` is a graph, a `1`-trace on `H*` is equivalent to a walk
on `H` in which vertices are distinct but edges may be repeated": for EVERY finite simple graph
`G`, every open `1`-trace on `G*` has pairwise distinct consecutive intersections
(`w.intersections.Nodup`), so no edge can ever be repeated. -/
theorem disprove_E8a_graph_open_one_trace_cannot_repeat_edge
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (w : (Hypergraph.ofSimpleGraph G).dual.SWalk 1 u v)
    (htrace : w.IsSTrace) :
    w.intersections.Nodup := by
  have h_inter_eq : ∀ a b : V, (Hypergraph.ofSimpleGraph G).dual.SAdj 1 a b →
      ∃ hab : G.Adj a b,
        (Hypergraph.ofSimpleGraph G).dual.edges a ∩ (Hypergraph.ofSimpleGraph G).dual.edges b =
          {⟨s(a, b), hab⟩} := by
    intro a b ⟨hne, hcard⟩
    obtain ⟨⟨e, he⟩, hmem⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hcard)
    simp only [Hypergraph.dual, Hypergraph.ofSimpleGraph, Finset.mem_inter, Finset.mem_filter,
      Finset.mem_univ, true_and, Sym2.mem_toFinset] at hmem
    have heq : e = s(a, b) := by
      rcases e with ⟨x, y⟩
      simp only [Sym2.mem_iff] at hmem
      rcases hmem with ⟨rfl | rfl, rfl | rfl⟩
      · exact absurd rfl hne
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hne
    have hab : G.Adj a b := by
      have : s(a, b) ∈ G.edgeSet := heq ▸ he
      simpa using this
    refine ⟨hab, ?_⟩
    ext ⟨e', he'⟩
    simp only [Hypergraph.dual, Hypergraph.ofSimpleGraph, Finset.mem_inter, Finset.mem_filter,
      Finset.mem_univ, true_and, Sym2.mem_toFinset, Finset.mem_singleton]
    constructor
    · intro hm
      apply Subtype.ext
      rcases e' with ⟨x, y⟩
      simp only [Sym2.mem_iff] at hm
      rcases hm with ⟨rfl | rfl, rfl | rfl⟩
      · exact absurd rfl hne
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hne
    · intro h
      have heq' : e' = s(a, b) := congrArg Subtype.val h
      subst heq'
      exact ⟨Sym2.mem_mk_left a b, Sym2.mem_mk_right a b⟩
  -- Prove by induction on the node list `w.nodes`
  have h_aux : ∀ (L : List V), L.Nodup → L.IsChain ((Hypergraph.ofSimpleGraph G).dual.SAdj 1) →
      ((L.zip L.tail).map fun p =>
        (Hypergraph.ofSimpleGraph G).dual.edges p.fst ∩
          (Hypergraph.ofSimpleGraph G).dual.edges p.snd).Nodup := by
    intro L
    induction L with
    | nil => intro _ _; simp
    | cons a tl ih =>
      intro hnodup hchain
      cases tl with
      | nil => simp
      | cons b tl2 =>
        simp only [List.tail_cons, List.zip_cons_cons, List.map_cons, List.nodup_cons]
        rw [List.nodup_cons] at hnodup
        rw [List.isChain_cons_cons] at hchain
        refine ⟨?_, ih hnodup.right hchain.right⟩
        intro hmem
        rw [List.mem_map] at hmem
        rcases hmem with ⟨⟨x, y⟩, hxy_mem, hxy_eq⟩
        -- Since `(x, y) ∈ (b :: tl2).zip tl2`, both `x, y ∈ b :: tl2`, and `x, y` are adjacent
        have h_adj_xy : (Hypergraph.ofSimpleGraph G).dual.SAdj 1 x y := by
          have h_chain_zip : ∀ (M : List V) (p : V × V),
              M.IsChain ((Hypergraph.ofSimpleGraph G).dual.SAdj 1) →
              p ∈ M.zip M.tail → (Hypergraph.ofSimpleGraph G).dual.SAdj 1 p.fst p.snd := by
            intro M
            induction M with
            | nil => intro _ _ hp; simp at hp
            | cons m mt im =>
              intro p hm hp
              cases mt with
              | nil => simp at hp
              | cons m2 mt2 =>
                simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp
                rw [List.isChain_cons_cons] at hm
                rcases hp with rfl | hp'
                · exact hm.left
                · exact im p hm.right hp'
          exact h_chain_zip (b :: tl2) (x, y) hchain.right hxy_mem
        obtain ⟨hab, hI_ab⟩ := h_inter_eq a b hchain.left
        obtain ⟨hxy, hI_xy⟩ := h_inter_eq x y h_adj_xy
        rw [hI_xy, hI_ab] at hxy_eq
        have hsym : s(x, y) = s(a, b) :=
          congrArg Subtype.val (Finset.singleton_injective hxy_eq)
        have hx_in : x ∈ b :: tl2 := (List.of_mem_zip hxy_mem).left
        have hy_in : y ∈ b :: tl2 := List.mem_cons_of_mem b (List.of_mem_zip hxy_mem).right
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnodup.left hx_in
        · exact hnodup.left hy_in
  exact h_aux w.nodes htrace w.step_adj

/-! ### Erratum E8b: "`s`-Meanders and `s`-Paths on `H*`" Fails for Every `s ≥ 2` -/

/-- **Erratum E8b (`/lean disprove`)** (EPJ Data Science 9, Art. 16, Sec. 4.4).
On the simple graph `K_2` (`⊤ : SimpleGraph (Fin 2)`), there is a graph path of length `1` from
`0` to `1`, yet for EVERY `s ≥ 2` there is NO `s`-walk (and hence no `s`-meander or `s`-path)
from `0` to `1` in `K_2*`, refuting the published claim for all `s ≥ 2`. -/
theorem disprove_E8b_graph_higher_s_meander_and_path_fail :
    Nonempty ((⊤ : SimpleGraph (Fin 2)).Path 0 1) ∧
    ∀ s : ℕ, 2 ≤ s →
      IsEmpty ((Hypergraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))).dual.SWalk s 0 1) := by
  refine ⟨⟨⟨SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1) .nil,
    SimpleGraph.Walk.IsPath.mk' (by decide)⟩⟩, fun s hs => ⟨fun w => ?_⟩⟩
  have h_card0 : ((Hypergraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))).dual.edges 0).card ≤ 1 := by
    have hsub : (Hypergraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))).dual.edges 0 ⊆
        {⟨s(0, 1), by simp⟩} := by
      intro ⟨e, he⟩ hm
      simp only [Hypergraph.dual, Hypergraph.ofSimpleGraph, Finset.mem_filter, Finset.mem_univ,
        true_and, Sym2.mem_toFinset] at hm
      simp only [Finset.mem_singleton, Subtype.mk.injEq]
      rcases e with ⟨a, b⟩
      -- Unfold `s(a, b) ∈ (⊤ : SimpleGraph (Fin 2)).edgeSet` to `a ≠ b`.
      change a ≠ b at he
      fin_cases a <;> fin_cases b
      · exact absurd rfl he
      · rfl
      · exact Sym2.eq_swap
      · simp at hm
    exact le_trans (Finset.card_le_card hsub) (by simp)
  have h_ge := w.start_large
  omega

/-! ### Erratum E9: Literal Sequence Counting in Definition 11 Gives `1-LCC = 1-GCC = 3 > 1` -/

/-! #### Private helpers for `disprove_E9_literal_sequence_clustering_exceeds_one` -/

private lemma e9_mk_cycle_and_wedge (a b c : Fin 3) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (∃ w : triangleDual.SWalk 1 a a, w.nodes = [a, b, c, a] ∧ w.length = 3 ∧ w.IsSCycle) ∧
    (∃ w : triangleDual.SWalk 1 a c, w.nodes = [a, b, c] ∧ w.length = 2 ∧ w.IsSPath) := by
  have hs1 : triangleDual.SAdj 1 a b := by
    fin_cases a <;> fin_cases b <;> first | (exfalso; exact hab rfl) | exact ⟨by decide, by decide⟩
  have hs2 : triangleDual.SAdj 1 b c := by
    fin_cases b <;> fin_cases c <;> first | (exfalso; exact hbc rfl) | exact ⟨by decide, by decide⟩
  have hs3 : triangleDual.SAdj 1 c a := by
    fin_cases c <;> fin_cases a <;> first | (exfalso; exact hac rfl) | exact ⟨by decide, by decide⟩
  have hstart : 1 ≤ (triangleDual.edges a).card := by fin_cases a <;> decide
  constructor
  · let w : triangleDual.SWalk 1 a a :=
      { nodes := [a, b, c, a], head_eq := rfl, last_eq := rfl, start_large := hstart,
        step_adj := by
          rw [List.isChain_cons_cons, List.isChain_cons_cons, List.isChain_cons_cons]
          exact ⟨hs1, hs2, hs3, List.isChain_singleton _⟩ }
    refine ⟨w, rfl, rfl, ⟨⟨⟨rfl, by simp [w, hab, hac, hbc]⟩, ?_⟩, ?_⟩⟩
    · fin_cases a <;> fin_cases b <;> fin_cases c <;>
        first
        | (exfalso; omega)
        | (simp only [w, Hypergraph.SWalk.intersections, triangleDual]; decide)
    · fin_cases a <;> fin_cases b <;> fin_cases c <;>
        first
        | (exfalso; omega)
        | (simp only [w, Hypergraph.SWalk.intersections, triangleDual]; decide)
  · let w : triangleDual.SWalk 1 a c :=
      { nodes := [a, b, c], head_eq := rfl, last_eq := rfl, start_large := hstart,
        step_adj := by
          rw [List.isChain_cons_cons, List.isChain_cons_cons]
          exact ⟨hs1, hs2, List.isChain_singleton _⟩ }
    refine ⟨w, rfl, rfl, ⟨⟨by simp [Hypergraph.SWalk.IsSTrace, w, hab, hac, hbc], ?_⟩, ?_⟩⟩
    · fin_cases a <;> fin_cases b <;> fin_cases c <;>
        first
        | (exfalso; omega)
        | (simp only [w, Hypergraph.SWalk.intersections, triangleDual]; decide)
    · fin_cases a <;> fin_cases b <;> fin_cases c <;>
        first
        | (exfalso; omega)
        | (simp only [w, Hypergraph.SWalk.intersections, triangleDual]; decide)

private lemma e9_triangleDual_seq_counts :
    literalSeqTriangleCount triangleDual 1 = 6 ∧
    literalSeqTriangleCountAt triangleDual 1 0 = 6 ∧
    literalSeqWedgeCountAt triangleDual 1 0 = 2 ∧
    literalSeqWedgeCount triangleDual 1 = 6 := by
  classical
  have h_seq_tri : literalSeqTriangleCount triangleDual 1 = 6 := by
    unfold literalSeqTriangleCount
    have heq : (Finset.univ.filter fun t : Fin 3 × Fin 3 × Fin 3 × Fin 3 =>
        let ⟨a, b, c, d⟩ := t
        ∃ w : triangleDual.SWalk 1 a d,
          w.nodes = [a, b, c, d] ∧ w.length = 3 ∧ w.IsSCycle) =
        Finset.univ.filter fun t : Fin 3 × Fin 3 × Fin 3 × Fin 3 =>
          let ⟨a, b, c, d⟩ := t
          a = d ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c := by
      ext ⟨a, b, c, d⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨w, hnodes, _, ⟨⟨⟨hda, hnodup⟩, _⟩, _⟩⟩
        rw [hnodes] at hnodup
        simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true] at hnodup
        exact ⟨hda, hnodup.left.left, hnodup.right.left, hnodup.left.right⟩
      · rintro ⟨rfl, hab, hbc, hac⟩
        exact (e9_mk_cycle_and_wedge a b c hab hbc hac).left
    rw [heq]; decide
  have h_seq_tri0 : literalSeqTriangleCountAt triangleDual 1 0 = 6 := by
    unfold literalSeqTriangleCountAt
    have heq : (Finset.univ.filter fun t : Fin 3 × Fin 3 × Fin 3 × Fin 3 =>
        let ⟨a, b, c, d⟩ := t
        (0 : Fin 3) ∈ ([a, b, c, d] : List (Fin 3)) ∧
        ∃ w : triangleDual.SWalk 1 a d,
          w.nodes = [a, b, c, d] ∧ w.length = 3 ∧ w.IsSCycle) =
        Finset.univ.filter fun t : Fin 3 × Fin 3 × Fin 3 × Fin 3 =>
          let ⟨a, b, c, d⟩ := t
          a = d ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c := by
      ext ⟨a, b, c, d⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, w, hnodes, _, ⟨⟨⟨hda, hnodup⟩, _⟩, _⟩⟩
        rw [hnodes] at hnodup
        simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true] at hnodup
        exact ⟨hda, hnodup.left.left, hnodup.right.left, hnodup.left.right⟩
      · rintro ⟨rfl, hab, hbc, hac⟩
        refine ⟨?_, (e9_mk_cycle_and_wedge a b c hab hbc hac).left⟩
        fin_cases a <;> fin_cases b <;> fin_cases c <;> first | (exfalso; omega) | decide
    rw [heq]; decide
  have h_seq_w0 : literalSeqWedgeCountAt triangleDual 1 0 = 2 := by
    unfold literalSeqWedgeCountAt
    have heq : (Finset.univ.filter fun t : Fin 3 × Fin 3 × Fin 3 =>
        let ⟨a, b, c⟩ := t
        b = 0 ∧
        ∃ w : triangleDual.SWalk 1 a c,
          w.nodes = [a, b, c] ∧ w.length = 2 ∧ w.IsSPath) =
        Finset.univ.filter fun t : Fin 3 × Fin 3 × Fin 3 =>
          let ⟨a, b, c⟩ := t
          b = 0 ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c := by
      ext ⟨a, b, c⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hb0, w, hnodes, _, ⟨⟨htrace, _⟩, _⟩⟩
        rw [Hypergraph.SWalk.IsSTrace, hnodes] at htrace
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true] at htrace
        exact ⟨hb0, htrace.left.left, htrace.right.left, htrace.left.right⟩
      · rintro ⟨hb0, hab, hbc, hac⟩
        exact ⟨hb0, (e9_mk_cycle_and_wedge a b c hab hbc hac).right⟩
    rw [heq]; decide
  have h_seq_wtot : literalSeqWedgeCount triangleDual 1 = 6 := by
    unfold literalSeqWedgeCount
    have heq : (Finset.univ.filter fun t : Fin 3 × Fin 3 × Fin 3 =>
        let ⟨a, b, c⟩ := t
        ∃ w : triangleDual.SWalk 1 a c,
          w.nodes = [a, b, c] ∧ w.length = 2 ∧ w.IsSPath) =
        Finset.univ.filter fun t : Fin 3 × Fin 3 × Fin 3 =>
          let ⟨a, b, c⟩ := t
          a ≠ b ∧ b ≠ c ∧ a ≠ c := by
      ext ⟨a, b, c⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨w, hnodes, _, ⟨⟨htrace, _⟩, _⟩⟩
        rw [Hypergraph.SWalk.IsSTrace, hnodes] at htrace
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true] at htrace
        exact ⟨htrace.left.left, htrace.right.left, htrace.left.right⟩
      · rintro ⟨hab, hbc, hac⟩
        exact (e9_mk_cycle_and_wedge a b c hab hbc hac).right
    rw [heq]; decide
  exact ⟨h_seq_tri, h_seq_tri0, h_seq_w0, h_seq_wtot⟩

private lemma e9_triangleDual_unordered_counts :
    triangleDual.sTriangleCount 1 = 1 ∧
    triangleDual.sWedgeCount 1 = 3 ∧
    triangleDual.sLCC 1 0 = 1 ∧
    triangleDual.sGCC 1 = 1 := by
  classical
  have hw_at : ∀ f a b : Fin 3, f ≠ a → f ≠ b → a ≠ b →
      triangleDual.sWedgeCountAt 1 f = 1 ∧ triangleDual.sTriangleCountAt 1 f = 1 := by
    intro f a b hfa hfb hab
    have h_all : ∀ x : Fin 3, x = f ∨ x = a ∨ x = b := by
      intro x; fin_cases f <;> fin_cases a <;> fin_cases b <;> fin_cases x <;>
        first | decide | (exfalso; omega)
    have hw_ab : triangleDual.IsSWedgeAt 1 f s(a, b) := by
      -- Unfold `IsSWedgeAt` on `s(a, b)` centered at `f`.
      change a ≠ f ∧ b ≠ f ∧ a ≠ b ∧
        1 ≤ (triangleDual.edges a ∩ triangleDual.edges f).card ∧
        1 ≤ (triangleDual.edges f ∩ triangleDual.edges b).card ∧
        ¬ (triangleDual.edges a ∩ triangleDual.edges f ⊆
            triangleDual.edges f ∩ triangleDual.edges b) ∧
        ¬ (triangleDual.edges f ∩ triangleDual.edges b ⊆
            triangleDual.edges a ∩ triangleDual.edges f)
      fin_cases f <;> fin_cases a <;> fin_cases b <;> first | (exfalso; omega) | decide
    have ht_set : triangleDual.IsSTriangleSet 1 {f, a, b} := by
      refine ⟨f, a, b, rfl, hfa, hab, hfb, ?_⟩
      fin_cases f <;> fin_cases a <;> fin_cases b <;> first | (exfalso; omega) | decide
    constructor
    · unfold Hypergraph.sWedgeCountAt
      have heq : (Finset.univ.filter fun p : Sym2 (Fin 3) => triangleDual.IsSWedgeAt 1 f p) =
          {s(a, b)} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hp
          refine Sym2.inductionOn p (fun x y hp => ?_) hp
          rcases hp with ⟨hxf, hyf, hxy, _⟩
          rcases h_all x with rfl | rfl | rfl
          · exact absurd rfl hxf
          · rcases h_all y with rfl | rfl | rfl
            · exact absurd rfl hyf
            · exact absurd rfl hxy
            · rfl
          · rcases h_all y with rfl | rfl | rfl
            · exact absurd rfl hyf
            · exact Sym2.eq_swap
            · exact absurd rfl hxy
        · rintro rfl; exact hw_ab
      simpa using congrArg Finset.card heq
    · unfold Hypergraph.sTriangleCountAt
      have heq : (Finset.univ.filter fun T : Finset (Fin 3) =>
          f ∈ T ∧ triangleDual.IsSTriangleSet 1 T) = {{f, a, b}} := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨_, x, y, z, rfl, hxy, hyz, hxz, _⟩
          have hsub : ({x, y, z} : Finset (Fin 3)) ⊆ {f, a, b} := by
            intro u _; rcases h_all u with rfl | rfl | rfl <;> simp
          have hc1 : ({x, y, z} : Finset (Fin 3)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
              Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
          have hc2 : ({f, a, b} : Finset (Fin 3)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hfa, hfb]),
              Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]
          exact Finset.eq_of_subset_of_card_le hsub (by rw [hc1, hc2])
        · rintro rfl; exact ⟨by simp, ht_set⟩
      simpa using congrArg Finset.card heq
  have htri_total : triangleDual.sTriangleCount 1 = 1 := by
    unfold Hypergraph.sTriangleCount
    have heq : (Finset.univ.filter fun T : Finset (Fin 3) => triangleDual.IsSTriangleSet 1 T) =
        {Finset.univ} := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨x, y, z, rfl, hxy, hyz, hxz, _⟩
        have hc : ({x, y, z} : Finset (Fin 3)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
            Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
        exact Finset.eq_univ_of_card _ (by simpa using hc)
      · rintro rfl
        refine ⟨0, 1, 2, by decide, by decide, by decide, by decide, by decide⟩
    simpa using congrArg Finset.card heq
  have hw0 := hw_at 0 1 2 (by decide) (by decide) (by decide)
  have hw1 := hw_at 1 0 2 (by decide) (by decide) (by decide)
  have hw2 := hw_at 2 0 1 (by decide) (by decide) (by decide)
  have hwedge_total : triangleDual.sWedgeCount 1 = 3 := by
    have hu : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    rw [Hypergraph.sWedgeCount, hu, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      hw0.left, hw1.left, hw2.left]
    norm_num
  have hlcc0 : triangleDual.sLCC 1 0 = 1 := by simp [Hypergraph.sLCC, hw0.left, hw0.right]
  have hgcc : triangleDual.sGCC 1 = 1 := by simp [Hypergraph.sGCC, hwedge_total, htri_total]
  exact ⟨htri_total, hwedge_total, hlcc0, hgcc⟩

/-- **Erratum E9 (`/lean disprove`)** (EPJ Data Science 9, Art. 16, Def. 11).
On `triangleDual = K_3*` (`e_0 = {0, 1}`, `e_1 = {1, 2}`, `e_2 = {2, 0}`):
1. Counting actual ordered closed `1`-path sequences (`SWalk.IsSCycle`, length 3) gives `6` total
   (all `6` containing `0`), and actual ordered `1`-path sequences (`SWalk.IsSPath`, length 2)
   gives `6` total (`2` centered at `0`).
2. Plugging those literal sequence counts into Definition 11 yields `1-LCC(0) = 6 / 2 = 3 > 1`
   and `1-GCC(K_3*) = (3 * 6) / 6 = 3 > 1`, violating the `[0, 1]` range and graph reduction.
3. Under the repaired unordered motif definitions in `Defs.lean`, `sTriangleCount 1 = 1`,
   `sWedgeCount 1 = 3`, `sLCC 1 0 = 1`, and `sGCC 1 = 1`. -/
theorem disprove_E9_literal_sequence_clustering_exceeds_one :
    literalSeqTriangleCount triangleDual 1 = 6 ∧
    literalSeqTriangleCountAt triangleDual 1 0 = 6 ∧
    literalSeqWedgeCountAt triangleDual 1 0 = 2 ∧
    literalSeqWedgeCount triangleDual 1 = 6 ∧
    literalPublishedSeqLCC triangleDual 1 0 = 3 ∧
    1 < literalPublishedSeqLCC triangleDual 1 0 ∧
    literalPublishedSeqGCC triangleDual 1 = 3 ∧
    1 < literalPublishedSeqGCC triangleDual 1 ∧
    triangleDual.sTriangleCount 1 = 1 ∧
    triangleDual.sWedgeCount 1 = 3 ∧
    triangleDual.sLCC 1 0 = 1 ∧
    triangleDual.sGCC 1 = 1 := by
  obtain ⟨h_seq_tri, h_seq_tri0, h_seq_w0, h_seq_wtot⟩ := e9_triangleDual_seq_counts
  obtain ⟨htri_total, hwedge_total, hlcc0, hgcc⟩ := e9_triangleDual_unordered_counts
  have h_lit_lcc : literalPublishedSeqLCC triangleDual 1 0 = 3 := by
    unfold literalPublishedSeqLCC; rw [h_seq_tri0, h_seq_w0]; norm_num
  have h_lit_gcc : literalPublishedSeqGCC triangleDual 1 = 3 := by
    unfold literalPublishedSeqGCC; rw [h_seq_tri, h_seq_wtot]; norm_num
  exact ⟨h_seq_tri, h_seq_tri0, h_seq_w0, h_seq_wtot, h_lit_lcc, by rw [h_lit_lcc]; norm_num,
    h_lit_gcc, by rw [h_lit_gcc]; norm_num, htri_total, hwedge_total, hlcc0, hgcc⟩

end Papers.epjds_s13688_020_00231_0
end
end
