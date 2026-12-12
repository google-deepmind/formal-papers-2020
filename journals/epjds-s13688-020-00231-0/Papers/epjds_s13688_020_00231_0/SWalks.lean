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
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.NormNum

/-!
# Sections 3 and 4.2: `s`-Walks, `s`-Components, and `s`-Line Graphs

Formalizes the length-preserving bijection between `s`-walks on `H` and walks in `L_s(H)`,
`s`-component correspondence, `1`-component dual bijection, higher-`s` dual divergence,
`L_1(H) ≃g L(H)` for empty-edge-free hypergraphs, and simple-graph connectedness/distance on `G*`.
-/

public section
noncomputable section

namespace Papers.epjds_s13688_020_00231_0

/-! ### Sections 3 & 4.2: `s`-Walks, `s`-Components, and `s`-Line Graphs -/

/-! #### Private helpers for Sections 3 & 4.2: `SWalk` <-> `(sLineGraph s).Walk` bijection -/

lemma swalk_ext {V I : Type*} [DecidableEq V] {H : Hypergraph V I} {s : ℕ} {f g : I}
    {w₁ w₂ : H.SWalk s f g} (h : w₁.nodes = w₂.nodes) : w₁ = w₂ := by
  cases w₁; cases w₂; simp_all

private def walkToSWalk {V I : Type*} [DecidableEq V] {H : Hypergraph V I} {s : ℕ}
    {a b : H.EsType s} : (H.sLineGraph s).Walk a b → H.SWalk s a.val b.val
  | .nil => Hypergraph.SWalk.nil H s a.val a.property
  | @SimpleGraph.Walk.cons _ _ a' c b' hadj q =>
    let wq := walkToSWalk q
    { nodes := a'.val :: wq.nodes
      head_eq := rfl
      last_eq := by
        cases h : wq.nodes with
        | nil =>
          have := wq.head_eq
          simp [h] at this
        | cons x tl =>
          have hl := wq.last_eq
          rw [h] at hl
          simpa [List.getLast?_cons_cons] using hl
      start_large := a'.property
      step_adj := by
        cases hnodes : wq.nodes with
        | nil =>
          have := wq.head_eq
          simp [hnodes] at this
        | cons x tl =>
          have hxc : x = c.val := by
            have := wq.head_eq
            rw [hnodes] at this
            simpa using this
          rw [List.isChain_cons_cons]
          refine ⟨hxc ▸ hadj, ?_⟩
          have := wq.step_adj
          rwa [hnodes] at this }

private lemma walkToSWalk_nodes {V I : Type*} [DecidableEq V] {H : Hypergraph V I} {s : ℕ}
    {a b : H.EsType s} (p : (H.sLineGraph s).Walk a b) :
    (walkToSWalk p).nodes = p.support.map Subtype.val := by
  induction p with
  | nil => rfl
  | cons hadj q ih =>
    simp only [walkToSWalk, SimpleGraph.Walk.support_cons, List.map_cons, ih]

private lemma walkToSWalk_length {V I : Type*} [DecidableEq V] {H : Hypergraph V I} {s : ℕ}
    {a b : H.EsType s} (p : (H.sLineGraph s).Walk a b) :
    (walkToSWalk p).length = p.length := by
  simp only [Hypergraph.SWalk.length, walkToSWalk_nodes, List.length_map,
    SimpleGraph.Walk.length_support, Nat.add_sub_cancel]

private def listToWalk {V I : Type*} [DecidableEq V] {H : Hypergraph V I} {s : ℕ} :
    (L : List I) → ∀ {a b : H.EsType s},
      L.head? = some a.val → L.getLast? = some b.val → L.IsChain (H.SAdj s) →
      (H.sLineGraph s).Walk a b
  | [], _, _, hhead, _, _ => by simp at hhead
  | [x], a, b, hhead, hlast, _ => by
    have hax : x = a.val := by simpa using hhead
    have hbx : x = b.val := by simpa using hlast
    have hab : a = b := Subtype.ext (hax.symm.trans hbx)
    exact SimpleGraph.Walk.nil.copy rfl hab
  | x :: y :: tl, a, b, hhead, hlast, hchain => by
    have hax : x = a.val := by simpa using hhead
    rw [List.isChain_cons_cons] at hchain
    have hy_card : s ≤ (H.edges y).card :=
      le_trans hchain.left.right (Finset.card_le_card Finset.inter_subset_right)
    let c : H.EsType s := ⟨y, hy_card⟩
    have hadj : (H.sLineGraph s).Adj a c := by
      -- Unfold `(H.sLineGraph s).Adj a c` on `c = ⟨y, hy_card⟩`.
      change a.val ≠ y ∧ s ≤ (H.edges a.val ∩ H.edges y).card
      rw [← hax]
      exact hchain.left
    have hlast' : (y :: tl).getLast? = some b.val := by
      simpa [List.getLast?_cons] using hlast
    exact SimpleGraph.Walk.cons hadj (listToWalk (y :: tl) rfl hlast' hchain.right)

private lemma listToWalk_support_map {V I : Type*} [DecidableEq V] {H : Hypergraph V I} {s : ℕ} :
    ∀ (L : List I) {a b : H.EsType s}
      (hhead : L.head? = some a.val) (hlast : L.getLast? = some b.val)
      (hchain : L.IsChain (H.SAdj s)),
      (listToWalk L hhead hlast hchain).support.map Subtype.val = L
  | [], _, _, hhead, _, _ => by simp at hhead
  | [x], a, b, hhead, hlast, _ => by
    have hax : x = a.val := by simpa using hhead
    simp [listToWalk, hax]
  | x :: y :: tl, a, b, hhead, hlast, hchain => by
    have hax : x = a.val := by simpa using hhead
    simp only [listToWalk, SimpleGraph.Walk.support_cons, List.map_cons, hax]
    congr 1
    exact listToWalk_support_map (y :: tl) rfl _ _

private lemma walk_ext_of_support_map {V I : Type*} [DecidableEq V] {H : Hypergraph V I} {s : ℕ}
    {a b : H.EsType s} {p q : (H.sLineGraph s).Walk a b}
    (h : p.support.map Subtype.val = q.support.map Subtype.val) : p = q := by
  have hsupp : p.support = q.support := List.map_injective_iff.mpr Subtype.val_injective h
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | cons _ _ => simp at hsupp
  | cons hadj₁ r₁ ih =>
    cases q with
    | nil => simp at hsupp
    | cons hadj₂ r₂ =>
      simp only [SimpleGraph.Walk.support_cons, List.cons.injEq] at hsupp
      have hhead : ∀ {x y} (r : (H.sLineGraph s).Walk x y), r.support.head? = some x :=
        fun r => by cases r <;> rfl
      have hmid : some _ = some _ := (hhead r₁).symm.trans (by rw [hsupp.right, hhead r₂])
      simp only [Option.some.injEq] at hmid
      cases hmid
      congr 1
      exact ih (congrArg (List.map Subtype.val) hsupp.right) hsupp.right

/-- Length-preserving bijection between `s`-walks on `H` and walks in `H.sLineGraph s`. -/
def sWalkEquivLineWalk {V I : Type*} [DecidableEq V] (H : Hypergraph V I) (s : ℕ)
    (a b : H.EsType s) : H.SWalk s a.val b.val ≃ (H.sLineGraph s).Walk a b where
  toFun w := listToWalk w.nodes w.head_eq w.last_eq w.step_adj
  invFun p := walkToSWalk p
  left_inv w := by
    apply swalk_ext
    rw [walkToSWalk_nodes, listToWalk_support_map]
  right_inv p := by
    apply walk_ext_of_support_map
    rw [listToWalk_support_map, walkToSWalk_nodes]

lemma sWalkEquivLineWalk_support_map {V I : Type*} [DecidableEq V] (H : Hypergraph V I) (s : ℕ)
    (a b : H.EsType s) (w : H.SWalk s a.val b.val) :
    (sWalkEquivLineWalk H s a b w).support.map Subtype.val = w.nodes :=
  listToWalk_support_map w.nodes w.head_eq w.last_eq w.step_adj

lemma sWalkEquivLineWalk_length {V I : Type*} [DecidableEq V] (H : Hypergraph V I) (s : ℕ)
    (a b : H.EsType s) (w : H.SWalk s a.val b.val) :
    (sWalkEquivLineWalk H s a b w).length = w.length := by
  have h := walkToSWalk_length (sWalkEquivLineWalk H s a b w)
  have hinv : walkToSWalk (sWalkEquivLineWalk H s a b w) = w :=
    (sWalkEquivLineWalk H s a b).left_inv w
  rw [hinv] at h
  exact h.symm

/-- **Sections 3 & 4.2 (Definitions 5, 6, 7; Claims C3.3, C4.2.1, C4.2.4 repaired per Erratum E2)**
(EPJ Data Science 9, Art. 16, Secs. 3 & 4.2).
Under the repaired Definition 5 (`k ≥ 0` and `|e_{i_0}| ≥ s`, per Erratum E2), for any hypergraph
`H` and any `s : ℕ` (in particular `s ≥ 1`):
1. For all `a, b ∈ E_s`, there is a length-preserving bijection between `H.SWalk s a b` and
   walks `(H.sLineGraph s).Walk a b` in the `s`-line graph `L_s(H)`.
2. `SReachable s` on `E_s` is an equivalence relation coinciding with `(H.sLineGraph s).Reachable`.
3. The `s`-connected components of `H` are precisely the images of the connected components of
   `L_s(H)` (and hence partition `E_s`).
4. `H` is `s`-connected iff `L_s(H)` is preconnected (and iff `L_s(H)` is connected when `E_s` is
   nonempty).
5. Any hyperedge with `|e_i| < s` admits no `s`-walk to or from any hyperedge. -/
theorem thm_swalk_equiv_slinegraph
    {V I : Type*} [DecidableEq V] (H : Hypergraph V I) (s : ℕ) :
    (∀ a b : H.EsType s,
      ∃ e : H.SWalk s a.val b.val ≃ (H.sLineGraph s).Walk a b, ∀ w, (e w).length = w.length) ∧
    (Equivalence fun a b : H.EsType s => H.SReachable s a.val b.val) ∧
    (∀ a b : H.EsType s, H.SReachable s a.val b.val ↔ (H.sLineGraph s).Reachable a b) ∧
    (∀ C : Set I, H.IsSConnectedComponent s C ↔
      ∃ c : (H.sLineGraph s).ConnectedComponent, C = Subtype.val '' c.supp) ∧
    (H.IsSConnected s ↔ (H.sLineGraph s).Preconnected) ∧
    (∀ i j : I, (H.edges i).card < s → IsEmpty (H.SWalk s i j) ∧ IsEmpty (H.SWalk s j i)) := by
  have hreach_iff : ∀ a b : H.EsType s, H.SReachable s a.val b.val ↔
    (H.sLineGraph s).Reachable a b := by
    intro a b
    exact (sWalkEquivLineWalk H s a b).nonempty_congr
  refine ⟨fun a b => ⟨sWalkEquivLineWalk H s a b, sWalkEquivLineWalk_length H s a b⟩, ?_,
    hreach_iff, ?_, ?_, ?_⟩
  · refine ⟨fun a => (hreach_iff a a).mpr .rfl,
      fun h => (hreach_iff _ _).mpr ((hreach_iff _ _).mp h).symm,
      fun h1 h2 => (hreach_iff _ _).mpr (((hreach_iff _ _).mp h1).trans ((hreach_iff _ _).mp h2))⟩
  · intro C
    constructor
    · rintro ⟨⟨x, hxC⟩, ⟨hsub, hconn⟩, hmax⟩
      let a : H.EsType s := ⟨x, hsub hxC⟩
      refine ⟨(H.sLineGraph s).connectedComponentMk a, ?_⟩
      let J : Set I := Subtype.val '' ((H.sLineGraph s).connectedComponentMk a).supp
      have hJ_sconn : H.IsSConnectedSet s J := by
        refine ⟨?_, ?_⟩
        · rintro _ ⟨b, _, rfl⟩
          exact b.property
        · rintro _ ⟨b₁, hb₁, rfl⟩ _ ⟨b₂, hb₂, rfl⟩
          rw [hreach_iff]
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff,
            SimpleGraph.ConnectedComponent.eq] at hb₁ hb₂
          exact hb₁.trans hb₂.symm
      have hCJ : C ⊆ J := by
        intro y hyC
        refine ⟨⟨y, hsub hyC⟩, ?_, rfl⟩
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
        exact ((hreach_iff a ⟨y, hsub hyC⟩).mp (hconn x hxC y hyC)).symm
      exact hmax J hJ_sconn hCJ
    · rintro ⟨c, rfl⟩
      obtain ⟨a, ha⟩ := c.exists_rep
      refine ⟨⟨a.val, ⟨a, ha, rfl⟩⟩, ⟨?_, ?_⟩, ?_⟩
      · rintro _ ⟨b, _, rfl⟩; exact b.property
      · rintro _ ⟨b₁, hb₁, rfl⟩ _ ⟨b₂, hb₂, rfl⟩
        rw [hreach_iff]
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hb₁ hb₂
        exact SimpleGraph.ConnectedComponent.exact (hb₁.trans hb₂.symm)
      · intro J ⟨hJsub, hJconn⟩ hsubJ
        apply Set.Subset.antisymm hsubJ
        intro y hyJ
        have haJ : a.val ∈ J := hsubJ ⟨a, ha, rfl⟩
        refine ⟨⟨y, hJsub hyJ⟩, ?_, rfl⟩
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
        have hr : (H.sLineGraph s).Reachable a ⟨y, hJsub hyJ⟩ :=
          (hreach_iff a ⟨y, hJsub hyJ⟩).mp (hJconn a.val haJ y hyJ)
        rw [← ha]
        exact SimpleGraph.ConnectedComponent.sound hr.symm
  · constructor
    · intro h a b
      exact (hreach_iff a b).mp (h.right a.val a.property b.val b.property)
    · intro h
      refine ⟨Set.Subset.refl _, fun f hf g hg => ?_⟩
      exact (hreach_iff ⟨f, hf⟩ ⟨g, hg⟩).mpr (h ⟨f, hf⟩ ⟨g, hg⟩)
  · intro i j hi
    constructor
    · refine ⟨fun w => ?_⟩
      have := w.start_large
      omega
    · refine ⟨fun w => ?_⟩
      rcases w with ⟨nodes, hhead, hlast, hstart, hchain⟩
      cases nodes with
      | nil => simp at hhead
      | cons x tl =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        cases tl with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast
          subst hlast
          omega
        | cons y tl2 =>
          have hlast_adj : ∀ (u : I) (M : List I), (u :: M).IsChain (H.SAdj s) →
              ∀ z : I, (u :: M).getLast? = some z → M ≠ [] → s ≤ (H.edges z).card := by
            intro u M
            induction M generalizing u with
            | nil => intro _ _ _ hne; exact absurd rfl hne
            | cons m mt ih =>
              intro hc z hl _
              rw [List.isChain_cons_cons] at hc
              cases mt with
              | nil =>
                simp only [List.getLast?_cons_cons, List.getLast?_singleton,
                  Option.some.injEq] at hl
                subst hl
                exact le_trans hc.left.right (Finset.card_le_card Finset.inter_subset_right)
              | cons m2 mt2 =>
                have hl' : (m :: m2 :: mt2).getLast? = some z := by
                  simpa [List.getLast?_cons] using hl
                exact ih m hc.right z hl' (List.cons_ne_nil _ _)
          have hge := hlast_adj x (y :: tl2) hchain i hlast (List.cons_ne_nil _ _)
          omega

/-! #### Private helper for Section 4.2: `1`-components <-> nontrivial `B(H)` components -/

private def oneCompEquivNontrivialBip {V I : Type*} [DecidableEq V] (H : Hypergraph V I) :
    (H.sLineGraph 1).ConnectedComponent ≃
      {c : H.bipartiteGraph.ConnectedComponent // ∃ u v, u ≠ v ∧ u ∈ c.supp ∧ v ∈ c.supp} := by
  have hadj_to_bip : ∀ a b : H.EsType 1, (H.sLineGraph 1).Adj a b →
      H.bipartiteGraph.Reachable (Sum.inr a.val) (Sum.inr b.val) := by
    intro a b ⟨_, hcard⟩
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hcard)
    rw [Finset.mem_inter] at hv
    have h1 : H.bipartiteGraph.Adj (Sum.inr a.val) (Sum.inl v) := hv.left
    have h2 : H.bipartiteGraph.Adj (Sum.inl v) (Sum.inr b.val) := hv.right
    exact ⟨SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 .nil)⟩
  have hreach_to_bip : ∀ a b : H.EsType 1, (H.sLineGraph 1).Reachable a b →
      H.bipartiteGraph.Reachable (Sum.inr a.val) (Sum.inr b.val) := by
    intro a b ⟨p⟩
    induction p with
    | nil => exact .rfl
    | cons hadj _ ih => exact (hadj_to_bip _ _ hadj).trans ih
  have hbip_to_reach : ∀ {a b : H.EsType 1}
      (p : H.bipartiteGraph.Walk (Sum.inr a.val) (Sum.inr b.val)),
      (H.sLineGraph 1).Reachable a b := by
    intro a b p
    have hgen : ∀ (n : ℕ) {x y : V ⊕ I} (p : H.bipartiteGraph.Walk x y)
        (a b : H.EsType 1), x = Sum.inr a.val → y = Sum.inr b.val →
        p.length ≤ n → (H.sLineGraph 1).Reachable a b := by
      intro n
      induction n with
      | zero =>
        intro x y p a b hx hy hlen
        cases p with
        | nil =>
          have hab : a = b := Subtype.ext (Sum.inr.inj (hx.symm.trans hy))
          rw [hab]
        | cons _ _ => simp at hlen
      | succ n ih =>
        intro x y p a b hx hy hlen
        cases p with
        | nil =>
          have hab : a = b := Subtype.ext (Sum.inr.inj (hx.symm.trans hy))
          rw [hab]
        | @cons _ w _ h1 q =>
          subst hx
          rcases w with v | k
          · cases q with
            | nil => simp at hy
            | @cons _ z _ h2 r =>
              rcases z with w' | j
              · exact False.elim h2
              · have hj : 1 ≤ (H.edges j).card := Finset.one_le_card.mpr ⟨v, h2⟩
                let c : H.EsType 1 := ⟨j, hj⟩
                have hac : (H.sLineGraph 1).Reachable a c := by
                  by_cases heq : a.val = j
                  · have : a = c := Subtype.ext heq
                    rw [this]
                  · exact SimpleGraph.Adj.reachable ⟨heq,
                      Finset.one_le_card.mpr ⟨v, Finset.mem_inter.mpr ⟨h1, h2⟩⟩⟩
                have hcb : (H.sLineGraph 1).Reachable c b :=
                  ih r c b rfl hy (by simp only [SimpleGraph.Walk.length_cons] at hlen; omega)
                exact hac.trans hcb
          · exact False.elim h1
    exact hgen p.length p a b rfl rfl le_rfl
  let toFun : (H.sLineGraph 1).ConnectedComponent →
      {c : H.bipartiteGraph.ConnectedComponent // ∃ u v, u ≠ v ∧ u ∈ c.supp ∧ v ∈ c.supp} :=
    fun c =>
      ⟨c.lift (fun a => H.bipartiteGraph.connectedComponentMk (Sum.inr a.val))
        (fun a b p _ => SimpleGraph.ConnectedComponent.sound (hreach_to_bip a b p.reachable)),
      by
        refine c.ind fun a => ?_
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one a.property)
        refine ⟨Sum.inl v, Sum.inr a.val, by simp, ?_, rfl⟩
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.lift_mk,
          SimpleGraph.ConnectedComponent.eq]
        exact SimpleGraph.Adj.reachable hv⟩
  have hbij : Function.Bijective toFun := by
    constructor
    · intro c₁ c₂
      refine SimpleGraph.ConnectedComponent.ind₂ (fun a b heq => ?_) c₁ c₂
      have hmk : H.bipartiteGraph.connectedComponentMk (Sum.inr a.val) =
          H.bipartiteGraph.connectedComponentMk (Sum.inr b.val) := congrArg Subtype.val heq
      obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hmk
      exact SimpleGraph.ConnectedComponent.sound (hbip_to_reach p)
    · rintro ⟨c, u, v, huv, hu, hv⟩
      have hreach : H.bipartiteGraph.Reachable u v :=
        SimpleGraph.ConnectedComponent.exact (hu.trans hv.symm)
      obtain ⟨p⟩ := hreach
      cases p with
      | nil => exact absurd rfl huv
      | @cons _ w _ hadj _ =>
        rcases u with x | i <;> rcases w with y | j
        · exact False.elim hadj
        · have hj : 1 ≤ (H.edges j).card := Finset.one_le_card.mpr ⟨x, hadj⟩
          refine ⟨(H.sLineGraph 1).connectedComponentMk ⟨j, hj⟩, Subtype.ext ?_⟩
          -- Unfold `toFun` applied to `connectedComponentMk ⟨j, hj⟩` via `lift_mk`.
          change H.bipartiteGraph.connectedComponentMk (Sum.inr j) = c
          rw [← hu]
          exact SimpleGraph.ConnectedComponent.sound hadj.symm.reachable
        · have hi : 1 ≤ (H.edges i).card := Finset.one_le_card.mpr ⟨y, hadj⟩
          refine ⟨(H.sLineGraph 1).connectedComponentMk ⟨i, hi⟩, Subtype.ext ?_⟩
          exact hu
        · exact False.elim hadj
  exact Equiv.ofBijective toFun hbij

/-- **Section 4.2 (after Definition 6, Claim C4.2.2 part 1)**
(EPJ Data Science 9, Art. 16, Sec. 4.2).
For any finite hypergraph `H`, the `1`-connected components of `H`, the `1`-connected components
of `H*`, and the nontrivial connected components (having at least two vertices, excluding isolated
vertices) of the bipartite incidence graph `B(H)` are in canonical bijection. -/
theorem thm_one_components_dual_bijection
    {V I : Type*} [Fintype I] [DecidableEq V] [DecidableEq I]
    (H : Hypergraph V I) :
    Nonempty ((H.sLineGraph 1).ConnectedComponent ≃ (H.dual.sLineGraph 1).ConnectedComponent) ∧
    Nonempty ((H.sLineGraph 1).ConnectedComponent ≃
      {c : H.bipartiteGraph.ConnectedComponent // ∃ u v, u ≠ v ∧ u ∈ c.supp ∧ v ∈ c.supp}) := by
  let e1 := oneCompEquivNontrivialBip H
  let e2 := oneCompEquivNontrivialBip H.dual
  let bipIso : H.bipartiteGraph ≃g H.dual.bipartiteGraph :=
    { toEquiv := Equiv.sumComm V I
      map_rel_iff' := by
        rintro (v | i) (w | j) <;> simp [Hypergraph.bipartiteGraph, Hypergraph.dual] }
  let compEquiv :
      {c : H.bipartiteGraph.ConnectedComponent // ∃ u v, u ≠ v ∧ u ∈ c.supp ∧ v ∈ c.supp} ≃
      {c : H.dual.bipartiteGraph.ConnectedComponent // ∃ u v, u ≠ v ∧ u ∈ c.supp ∧ v ∈ c.supp} :=
    { toFun := fun ⟨c, hc⟩ =>
        ⟨bipIso.connectedComponentEquiv c, by
          rcases hc with ⟨u, v, huv, hu, hv⟩
          exact ⟨bipIso u, bipIso v, fun h => huv (bipIso.injective h),
            by simpa using hu, by simpa using hv⟩⟩
      invFun := fun ⟨c, hc⟩ =>
        ⟨bipIso.symm.connectedComponentEquiv c, by
          rcases hc with ⟨u, v, huv, hu, hv⟩
          exact ⟨bipIso.symm u, bipIso.symm v, fun h => huv (bipIso.symm.injective h),
            by simpa using hu, by simpa using hv⟩⟩
      left_inv := fun ⟨c, _⟩ => Subtype.ext (by simp)
      right_inv := fun ⟨c, _⟩ => Subtype.ext (by simp) }
  exact ⟨⟨(e1.trans compEquiv).trans e2.symm⟩, ⟨e1⟩⟩

/-- **Section 4.2 (after Definition 6, Claim C4.2.2 part 2)**
(EPJ Data Science 9, Art. 16, Sec. 4.2).
For every `s ≥ 2`, there exists a finite hypergraph `H` whose number of `s`-connected components
differs from that of its dual `H*`. -/
theorem thm_higher_s_components_dual_divergence (s : ℕ) (hs : 2 ≤ s) :
    ∃ (H : Hypergraph (Fin s) (Fin 1)),
      Nat.card (H.sLineGraph s).ConnectedComponent ≠
        Nat.card (H.dual.sLineGraph s).ConnectedComponent := by
  let H : Hypergraph (Fin s) (Fin 1) := ⟨fun _ => Finset.univ⟩
  refine ⟨H, ?_⟩
  have h1 : Nat.card (H.sLineGraph s).ConnectedComponent = 1 := by
    rw [SimpleGraph.card_connectedComponent_eq_one_iff]
    have : Nonempty (H.EsType s) := ⟨⟨0, by simp [H]⟩⟩
    refine SimpleGraph.Connected.mk fun a b => ?_
    have hab : a = b := Subtype.ext (Subsingleton.elim a.val b.val)
    rw [hab]
  have h2 : Nat.card (H.dual.sLineGraph s).ConnectedComponent = 0 := by
    have hempty : IsEmpty (H.dual.EsType s) := ⟨fun ⟨v, hv⟩ => by
      have hcard : (H.dual.edges v).card = 1 := by
        have heq : H.dual.edges v = {0} := by
          ext i
          simp [H, Hypergraph.dual, Subsingleton.elim i 0]
        rw [heq, Finset.card_singleton]
      omega⟩
    have : IsEmpty (H.dual.sLineGraph s).ConnectedComponent :=
      SimpleGraph.isEmpty_connectedComponent_iff.mpr hempty
    simp
  rw [h1, h2]
  omega

/-- **Section 4.2 (after Definition 7, Claim C4.2.3 repaired per Erratum E3)**
(EPJ Data Science 9, Art. 16, Sec. 4.2).
If `H` has no empty hyperedges (the missing side-condition from Erratum E3), then the `1`-line
graph `L_1(H)` is canonically isomorphic to the line graph `L(H)` via the index-preserving map. -/
theorem thm_one_line_graph_iso_line_graph
    {V I : Type*} [DecidableEq V] (H : Hypergraph V I)
    (hnonempty : ∀ i : I, (H.edges i).Nonempty) :
    ∃ φ : H.sLineGraph 1 ≃g H.lineGraph, ∀ a : H.EsType 1, φ a = a.val := by
  let e : H.EsType 1 ≃ I := Equiv.subtypeUnivEquiv fun i => Finset.one_le_card.mpr (hnonempty i)
  refine ⟨{
    toEquiv := e
    map_rel_iff' := by
      intro a b
      simp only [Hypergraph.lineGraph, Hypergraph.sLineGraph, Equiv.subtypeUnivEquiv_apply, e,
        Finset.one_le_card]
  }, fun _ => rfl⟩

/-- **Sections 4.2 & 4.3 (Graph case & equivalence, Claims C4.2.5 & C4.3.1, Erratum E4)**
(EPJ Data Science 9, Art. 16, Secs. 4.2 & 4.3).
For any finite nonempty simple graph `G` with **no isolated vertices** (the missing side-condition
from Erratum E4):
1. Every vertex of `G` belongs to `(E(G*))_1`.
2. `G` is connected iff `G*` is `1`-connected.
3. For all vertices `u, v`, the graph extended distance `G.edist u v` equals the `1`-distance
   `d_1(u*, v*)` in `G*`. -/
theorem thm_graph_connected_and_dist_iff_dual
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hnoiso : ∀ v : V, ∃ w : V, G.Adj v w) :
    (∀ v : V, 1 ≤ ((Hypergraph.ofSimpleGraph G).dual.edges v).card) ∧
    (G.Connected ↔ (Hypergraph.ofSimpleGraph G).dual.IsSConnected 1) ∧
    (∀ (u v : V)
      (hu : 1 ≤ ((Hypergraph.ofSimpleGraph G).dual.edges u).card)
      (hv : 1 ≤ ((Hypergraph.ofSimpleGraph G).dual.edges v).card),
      G.edist u v = (Hypergraph.ofSimpleGraph G).dual.sDist 1 ⟨u, hu⟩ ⟨v, hv⟩) := by
  let H := (Hypergraph.ofSimpleGraph G).dual
  have hmem : ∀ v : V, 1 ≤ (H.edges v).card := by
    intro v
    obtain ⟨w, hvw⟩ := hnoiso v
    refine Finset.one_le_card.mpr ⟨⟨s(v, w), hvw⟩, ?_⟩
    simp [H, Hypergraph.dual, Hypergraph.ofSimpleGraph]
  have hadj_iff : ∀ a b : H.EsType 1, (H.sLineGraph 1).Adj a b ↔ G.Adj a.val b.val := by
    intro a b
    simp only [Hypergraph.sLineGraph, Finset.one_le_card, Finset.Nonempty, Finset.mem_inter,
      H, Hypergraph.dual, Hypergraph.ofSimpleGraph, Finset.mem_filter, Finset.mem_univ,
      true_and, Sym2.mem_toFinset]
    constructor
    · rintro ⟨hne, ⟨⟨e, he⟩, ha, hb⟩⟩
      rcases e with ⟨x, y⟩
      simp only [Sym2.mem_iff] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact absurd (ha.trans hb.symm) hne
      · rw [ha, hb]; exact he
      · rw [ha, hb]; exact he.symm
      · exact absurd (ha.trans hb.symm) hne
    · intro hab
      exact ⟨hab.ne, ⟨⟨s(a.val, b.val), hab⟩, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩⟩
  let φ : H.sLineGraph 1 ≃g G :=
    { toEquiv := Equiv.subtypeUnivEquiv hmem
      map_rel_iff' := fun {a b} => (hadj_iff a b).symm }
  refine ⟨hmem, ?_, ?_⟩
  · obtain ⟨_, _, _, _, hpre, _⟩ := thm_swalk_equiv_slinegraph H 1
    rw [hpre]
    constructor
    · intro hG a b
      obtain ⟨p⟩ := hG.preconnected (φ a) (φ b)
      exact ⟨(p.map φ.symm.toHom).copy (φ.left_inv a) (φ.left_inv b)⟩
    · intro hH
      refine SimpleGraph.Connected.mk fun u v => ?_
      obtain ⟨p⟩ := hH (φ.symm u) (φ.symm v)
      exact ⟨(p.map φ.toHom).copy (φ.right_inv u) (φ.right_inv v)⟩
  · intro u v hu hv
    let a : H.EsType 1 := ⟨u, hu⟩
    let b : H.EsType 1 := ⟨v, hv⟩
    have hset : Set.range (fun p : G.Walk u v => (p.length : ℕ∞)) =
        {d : ℕ∞ | ∃ w : H.SWalk 1 u v, d = (w.length : ℕ∞)} := by
      ext d
      simp only [Set.mem_range, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨p, rfl⟩
        let q : (H.sLineGraph 1).Walk a b :=
          (p.map φ.symm.toHom).copy (Subtype.ext rfl) (Subtype.ext rfl)
        refine ⟨(sWalkEquivLineWalk H 1 a b).symm q, ?_⟩
        have hlen := sWalkEquivLineWalk_length H 1 a b ((sWalkEquivLineWalk H 1 a b).symm q)
        rw [Equiv.apply_symm_apply] at hlen
        rw [← hlen]
        simp [q]
      · rintro ⟨w, rfl⟩
        let q : (H.sLineGraph 1).Walk a b := sWalkEquivLineWalk H 1 a b w
        have ha : φ.toHom a = u := rfl
        have hb : φ.toHom b = v := rfl
        refine ⟨(q.map φ.toHom).copy ha hb, ?_⟩
        rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map]
        exact congrArg Nat.cast (sWalkEquivLineWalk_length H 1 a b w)
    -- Rewrite the target in terms of `H = (Hypergraph.ofSimpleGraph G).dual`, `a`, and `b`.
    change G.edist u v = H.sDist 1 a b
    rw [SimpleGraph.edist_eq_sInf, Hypergraph.sDist, hset]

end Papers.epjds_s13688_020_00231_0
end
end
