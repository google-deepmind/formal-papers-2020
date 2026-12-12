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
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.NormNum

/-!
# Section 2: Hypergraph Duality, Incidence Matrices, Line Graphs, and Bipartite Graphs

Formalizes Section 2 of *EPJ Data Science* 9, Article 16 (2020): incidence matrix and bicolored
graph bijections, dual involution, weighted line-graph Gram identity, 2-section, degree-`k` cliques,
simple-graph `L(G*) = G` and 2-regular cycle decomposition, and bipartite bicoloring counts.
-/

public section
noncomputable section

open scoped Matrix

namespace Papers.epjds_s13688_020_00231_0

/-! ### Section 2: Hypergraph Duality, Incidence Matrices, Line Graphs, and Bipartite Graphs -/

/-- **Section 2 (Definitions 2–3, Claims C2.1, C2.3, & C2.4)**
(EPJ Data Science 9, Art. 16, Sec. 2).
For any finite hypergraph `H = (V, E)`:
1. Compatibility: `B(H)` links `inl v` and `inr i` iff `S v i = 1`, and `B(H)` is bipartite.
2. Faithful bijections (Claim C2.1): `incidenceMatrix` is a bijection from `Hypergraph V I` to
   `{0, 1}`-valued `V × I` matrices, and `bipartiteGraph` is a bijection from `Hypergraph V I` to
   bicolored graphs on `V ⊕ I` respecting the fixed `(V, I)` bipartition.
3. Duality is an involution `(H*)^* = H` with incidence matrix `Sᵀ`.
4. Distinct twin vertices in `H` correspond to duplicate (identical-member) hyperedges in `H*`.
5. Isolated vertices in `H` correspond to empty hyperedges in `H*`. -/
theorem thm_dual_involution_and_incidence
    {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    (H : Hypergraph V I) :
    (∀ v : V, ∀ i : I, H.bipartiteGraph.Adj (Sum.inl v) (Sum.inr i) ↔ H.incidenceMatrix v i = 1) ∧
    H.bipartiteGraph.IsBipartite ∧
    (∀ M : Matrix V I ℕ, (∀ v i, M v i = 0 ∨ M v i = 1) →
      ∃! H' : Hypergraph V I, H'.incidenceMatrix = M) ∧
    (∀ G : SimpleGraph (V ⊕ I), (∀ a b, G.Adj a b → (a.isLeft ↔ b.isRight)) →
      ∃! H' : Hypergraph V I, H'.bipartiteGraph = G) ∧
    H.dual.dual = H ∧
    H.dual.incidenceMatrix = H.incidenceMatrixᵀ ∧
    (∀ u v : V, u ≠ v →
      ((∀ i : I, u ∈ H.edges i ↔ v ∈ H.edges i) ↔ H.dual.edges u = H.dual.edges v)) ∧
    (∀ v : V, (∀ i : I, v ∉ H.edges i) ↔ H.dual.edges v = ∅) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v i
    simp [Hypergraph.bipartiteGraph, Hypergraph.incidenceMatrix]
  · refine ⟨SimpleGraph.Coloring.mk (Sum.elim (fun _ => (0 : Fin 2)) (fun _ => 1)) ?_⟩
    rintro (v | i) (w | j) h <;> simp [Hypergraph.bipartiteGraph] at h ⊢
  · intro M hM
    refine ⟨⟨fun i => Finset.univ.filter fun v : V => M v i = 1⟩, ?_, ?_⟩
    · ext v i
      simp only [Hypergraph.incidenceMatrix, Matrix.of_apply, Finset.mem_filter, Finset.mem_univ,
        true_and]
      rcases hM v i with h0 | h1
      · simp [h0]
      · simp [h1]
    · intro H' hH'
      ext i v
      have hvi : H'.incidenceMatrix v i = M v i := congrFun (congrFun hH' v) i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hvi, Hypergraph.incidenceMatrix,
        Matrix.of_apply]
      by_cases hv : v ∈ H'.edges i <;> simp [hv]
  · intro G hG
    classical
    refine ⟨⟨fun i => Finset.univ.filter fun v : V => G.Adj (Sum.inl v) (Sum.inr i)⟩, ?_, ?_⟩
    · ext a b
      rcases a with v | i <;> rcases b with w | j
      · simp only [Hypergraph.bipartiteGraph, false_iff]
        intro hadj
        have := (hG _ _ hadj).mp rfl
        simp at this
      · simp [Hypergraph.bipartiteGraph]
      · simp only [Hypergraph.bipartiteGraph, Finset.mem_filter, Finset.mem_univ, true_and]
        exact G.adj_comm _ _
      · simp only [Hypergraph.bipartiteGraph, false_iff]
        intro hadj
        have := (hG _ _ hadj).mpr rfl
        simp at this
    · intro H' hH'
      ext i v
      have hvi : H'.bipartiteGraph.Adj (Sum.inl v) (Sum.inr i) ↔ G.Adj (Sum.inl v) (Sum.inr i) := by
        rw [hH']
      simpa [Hypergraph.bipartiteGraph] using hvi
  · ext i v
    simp [Hypergraph.dual]
  · ext i v
    simp [Hypergraph.dual, Hypergraph.incidenceMatrix, Matrix.transpose_apply]
  · intro u v _
    constructor
    · intro h
      ext i
      simpa [Hypergraph.dual] using h i
    · intro h i
      have hi : i ∈ H.dual.edges u ↔ i ∈ H.dual.edges v := by rw [h]
      simpa [Hypergraph.dual] using hi
  · intro v
    constructor
    · intro h
      ext i
      simp [Hypergraph.dual, h i]
    · intro h i hv
      have : i ∈ H.dual.edges v := by simp [Hypergraph.dual, hv]
      rw [h] at this
      simp at this

/-- **Section 2 (Definition 4, Claims C2.6, C2.7 part 1, & C2.8)**
(EPJ Data Science 9, Art. 16, Sec. 2).
For any finite hypergraph `H = (V, E)`:
1. The Gram matrix `Sᵀ * S` has `(i, j)`-entry `|e_i ∩ e_j|`.
2. The weighted line-graph adjacency matrix equals `Sᵀ * S` with diagonal entries zeroed.
3. The line graph `L(H*)` of the dual is the 2-section (clique expansion) of `H`:
   `u, v` are adjacent in `L(H*)` iff `u ≠ v` and some hyperedge contains both `u` and `v`.
4. Each vertex `v` of degree `k` in `H` induces a `k`-clique in `L(H)` whose unordered
   distinct pairs have cardinality `Nat.choose k 2`. -/
theorem thm_weighted_line_graph_gram
    {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    (H : Hypergraph V I) :
    (∀ i j : I, (H.incidenceMatrixᵀ * H.incidenceMatrix) i j = (H.edges i ∩ H.edges j).card) ∧
    (∀ i j : I, H.weightedLineAdj i j =
      if i = j then 0 else (H.incidenceMatrixᵀ * H.incidenceMatrix) i j) ∧
    (∀ u v : V, H.dual.lineGraph.Adj u v ↔ u ≠ v ∧ ∃ i : I, u ∈ H.edges i ∧ v ∈ H.edges i) ∧
    (∀ v : V,
      let S : Finset I := Finset.univ.filter fun i : I => v ∈ H.edges i
      H.lineGraph.IsClique (S : Set I) ∧
      (S.powersetCard 2).card = Nat.choose (H.vertexDegree v) 2) := by
  have hgram : ∀ i j : I,
      (H.incidenceMatrixᵀ * H.incidenceMatrix) i j = (H.edges i ∩ H.edges j).card := by
    intro i j
    rw [Matrix.mul_apply]
    have hsum : (∑ v : V, H.incidenceMatrixᵀ i v * H.incidenceMatrix v j) =
        ∑ v : V, if v ∈ H.edges i ∩ H.edges j then 1 else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [Matrix.transpose_apply, Hypergraph.incidenceMatrix, Matrix.of_apply,
        Finset.mem_inter]
      by_cases hi : v ∈ H.edges i <;> by_cases hj : v ∈ H.edges j <;> simp [hi, hj]
    rw [hsum, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rfl
  refine ⟨hgram, ?_, ?_, ?_⟩
  · intro i j
    rw [hgram i j]
    rfl
  · intro u v
    simp only [Hypergraph.lineGraph, Hypergraph.dual, Finset.Nonempty, Finset.mem_inter,
      Finset.mem_filter, Finset.mem_univ, true_and]
  · intro v
    dsimp only
    refine ⟨?_, ?_⟩
    · intro i hi j hj hne
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact ⟨hne, ⟨v, Finset.mem_inter.mpr ⟨hi, hj⟩⟩⟩
    · rw [Finset.card_powersetCard]
      rfl

/-! #### Private helpers for Footnote 5: 2-regular finite simple graph cycle decomposition -/

open Classical in
private lemma two_regular_induce_conn_and_deg
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v = 2) (c : G.ConnectedComponent) :
    (G.induce c.supp).Connected ∧
      ∀ x : c.supp, (G.induce c.supp).degree x = 2 := by
  let H : SimpleGraph c.supp := G.induce c.supp
  have hneW : Nonempty c.supp := let ⟨v, hv⟩ := c.exists_rep; ⟨⟨v, hv⟩⟩
  refine ⟨SimpleGraph.Connected.mk fun x y => ?_, fun x => ?_⟩
  · have hreach : G.Reachable x.val y.val := by
      rw [← SimpleGraph.ConnectedComponent.eq]
      exact x.property.trans y.property.symm
    obtain ⟨p⟩ := hreach
    have hp_mem : ∀ v ∈ p.support, v ∈ c.supp := by
      intro v hv
      have hr : G.Reachable x.val v := (p.takeUntil v hv).reachable
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, ← x.property,
        SimpleGraph.ConnectedComponent.eq]
      exact hr.symm
    exact ⟨p.induce c.supp hp_mem⟩
  · have hbij : (H.neighborFinset x).card = (G.neighborFinset x.val).card := by
      refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
      · intro y hy
        simp only [SimpleGraph.mem_neighborFinset] at hy ⊢
        exact hy
      · intro y₁ _ y₂ _ h
        exact Subtype.ext h
      · intro w hw
        simp only [SimpleGraph.mem_neighborFinset] at hw
        have hwc : w ∈ c.supp := by
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff, ← x.property,
            SimpleGraph.ConnectedComponent.eq]
          exact hw.symm.reachable
        exact ⟨⟨w, hwc⟩, (SimpleGraph.mem_neighborFinset H x ⟨w, hwc⟩).mpr hw, rfl⟩
    rw [SimpleGraph.degree, hbij, ← SimpleGraph.degree, hdeg x.val]

private lemma two_regular_other_nb_and_pair
    {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (hH_deg : ∀ x : W, H.degree x = 2) :
    (∀ x y : W, H.Adj x y → ∃! z : W, H.Adj y z ∧ z ≠ x) ∧
    (∀ x y₁ y₂ z : W, H.Adj x y₁ → H.Adj x y₂ → y₁ ≠ y₂ → H.Adj x z → z = y₁ ∨ z = y₂) := by
  classical
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have hx_mem : x ∈ H.neighborFinset y := (SimpleGraph.mem_neighborFinset H y x).mpr hxy.symm
    have hcard_er : ((H.neighborFinset y).erase x).card = 1 := by
      rw [Finset.card_erase_of_mem hx_mem, ← SimpleGraph.degree, hH_deg y]
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard_er
    refine ⟨z, ?_, ?_⟩
    · have hzmem : z ∈ (H.neighborFinset y).erase x := by rw [hz]; simp
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hzmem
      exact ⟨hzmem.right, hzmem.left⟩
    · intro z' ⟨hyz', hz'x⟩
      have hz'mem : z' ∈ (H.neighborFinset y).erase x :=
        Finset.mem_erase.mpr ⟨hz'x, (SimpleGraph.mem_neighborFinset H y z').mpr hyz'⟩
      rw [hz, Finset.mem_singleton] at hz'mem
      exact hz'mem
  · intro x y₁ y₂ z h1 h2 hne hz
    have hsub : ({y₁, y₂} : Finset W) ⊆ H.neighborFinset x := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with hw | hw
      · rw [hw]; exact (SimpleGraph.mem_neighborFinset H x y₁).mpr h1
      · rw [hw]; exact (SimpleGraph.mem_neighborFinset H x y₂).mpr h2
    have heq : ({y₁, y₂} : Finset W) = H.neighborFinset x :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne, ← SimpleGraph.degree,
        hH_deg x])
    have hzmem : z ∈ ({y₁, y₂} : Finset W) := by
      rw [heq]; exact (SimpleGraph.mem_neighborFinset H x z).mpr hz
    simpa using hzmem

private lemma two_regular_cycle_closure_surj
    {W : Type*} (H : SimpleGraph W) (hH_conn : H.Connected)
    (h_two_nbs : ∀ x y₁ y₂ z : W, H.Adj x y₁ → H.Adj x y₂ → y₁ ≠ y₂ → H.Adj x z →
      z = y₁ ∨ z = y₂)
    (f : ℕ → W) (m : ℕ) (hm_ge_3 : 3 ≤ m)
    (hf_adj : ∀ k, H.Adj (f k) (f (k + 1))) (hf_noback : ∀ k, f (k + 2) ≠ f k)
    (hf_m_eq_0 : f m = f 0) (hf_inj_lt : ∀ i j, i < m → j < m → f i = f j → i = j) :
    ∀ w : W, ∃ k < m, f k = w := by
  have hS_closed : ∀ k < m, ∀ w : W, H.Adj (f k) w → ∃ j < m, w = f j := by
    intro k hk w hkw
    by_cases hk0 : k = 0
    · subst hk0
      have h1 : H.Adj (f 0) (f 1) := hf_adj 0
      have h2 : H.Adj (f 0) (f (m - 1)) := by
        rw [← hf_m_eq_0]
        have := (hf_adj (m - 1)).symm
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)] at this
      have hne : f 1 ≠ f (m - 1) := fun h => by
        have := hf_inj_lt 1 (m - 1) (by omega) (by omega) h
        omega
      rcases h_two_nbs (f 0) (f 1) (f (m - 1)) w h1 h2 hne hkw with rfl | rfl
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨m - 1, by omega, rfl⟩
    · by_cases hkm : k = m - 1
      · subst hkm
        have h1 : H.Adj (f (m - 1)) (f (m - 2)) := by
          have := (hf_adj (m - 2)).symm
          rwa [show m - 2 + 1 = m - 1 by omega] at this
        have h2 : H.Adj (f (m - 1)) (f 0) := by
          rw [← hf_m_eq_0]
          have := hf_adj (m - 1)
          rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)] at this
        have hne : f (m - 2) ≠ f 0 := fun h => by
          have := hf_inj_lt (m - 2) 0 (by omega) (by omega) h
          omega
        rcases h_two_nbs (f (m - 1)) (f (m - 2)) (f 0) w h1 h2 hne hkw with rfl | rfl
        · exact ⟨m - 2, by omega, rfl⟩
        · exact ⟨0, by omega, rfl⟩
      · have h1 : H.Adj (f k) (f (k - 1)) := by
          have := (hf_adj (k - 1)).symm
          rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at this
        have h2 : H.Adj (f k) (f (k + 1)) := hf_adj k
        have hne : f (k - 1) ≠ f (k + 1) := by
          have := hf_noback (k - 1)
          rw [show k - 1 + 2 = k + 1 by omega] at this
          exact this.symm
        rcases h_two_nbs (f k) (f (k - 1)) (f (k + 1)) w h1 h2 hne hkw with rfl | rfl
        · exact ⟨k - 1, by omega, rfl⟩
        · exact ⟨k + 1, by omega, rfl⟩
  intro w
  obtain ⟨p⟩ := hH_conn (f 0) w
  have hp : ∀ {u v : W} (q : H.Walk u v), (∃ k < m, f k = u) → ∃ j < m, f j = v := by
    intro u v q
    induction q with
    | nil => exact id
    | cons hadj _ ih =>
      rintro ⟨k, hk, rfl⟩
      obtain ⟨j, hj, rfl⟩ := hS_closed k hk _ hadj
      exact ih ⟨j, hj, rfl⟩
  exact hp p ⟨0, by omega, rfl⟩

private lemma two_regular_iso_cycle_of_enum
    {W : Type*} [Finite W] (H : SimpleGraph W)
    (h_two_nbs : ∀ x y₁ y₂ z : W, H.Adj x y₁ → H.Adj x y₂ → y₁ ≠ y₂ → H.Adj x z →
      z = y₁ ∨ z = y₂)
    (f : ℕ → W) (m : ℕ) (hm_ge_3 : 3 ≤ m)
    (hf_adj : ∀ k, H.Adj (f k) (f (k + 1))) (hf_m_eq_0 : f m = f 0)
    (hf_inj_lt : ∀ i j, i < m → j < m → f i = f j → i = j)
    (hS_surj : ∀ w : W, ∃ k < m, f k = w) :
    3 ≤ Nat.card W ∧ Nonempty (H ≃g SimpleGraph.cycleGraph (Nat.card W)) := by
  let : Fintype W := Fintype.ofFinite W
  have hcard_eq : Fintype.card W = Nat.card W := (Nat.card_eq_fintype_card).symm
  have hf_bij : Function.Bijective (fun j : Fin m => f j.val) := by
    refine ⟨fun a b h => Fin.ext (hf_inj_lt a.val b.val a.isLt b.isLt h), fun w => ?_⟩
    obtain ⟨k, hk, hkw⟩ := hS_surj w
    exact ⟨⟨k, hk⟩, hkw⟩
  let e : Fin m ≃ W := Equiv.ofBijective (fun j : Fin m => f j.val) hf_bij
  have hm_eq_card : m = Nat.card W := by
    rw [← hcard_eq, ← Fintype.card_fin m]
    exact Fintype.card_congr e
  have : NeZero m := ⟨by omega⟩
  have h1val : (1 : Fin m).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have h_adj_iff : ∀ a b : Fin m, (SimpleGraph.cycleGraph m).Adj a b ↔ H.Adj (e a) (e b) := by
    intro a b
    have hstep_mod : ∀ x : Fin m, H.Adj (f x.val) (f ((x + (1 : Fin m)).val)) := by
      intro x
      have hadd : (x + (1 : Fin m)).val = (x.val + 1) % m := by
        rw [Fin.val_add, h1val]
      rw [hadd]
      by_cases hxm : x.val + 1 < m
      · rw [Nat.mod_eq_of_lt hxm]
        exact hf_adj x.val
      · have hxlast : x.val + 1 = m := by omega
        have h0 : f 0 = f (x.val + 1) := by rw [← hf_m_eq_0, hxlast]
        rw [hxlast, Nat.mod_self, h0]
        exact hf_adj x.val
    have hpred_mod : ∀ x : Fin m, H.Adj (f x.val) (f ((x - (1 : Fin m)).val)) := by
      intro x
      have := (hstep_mod (x - 1)).symm
      rwa [sub_add_cancel] at this
    have hne_pm : ∀ x : Fin m, f ((x + (1 : Fin m)).val) ≠ f ((x - (1 : Fin m)).val) := by
      intro x h
      have hval := hf_inj_lt _ _ (x + 1).isLt (x - 1).isLt h
      have hfin : x + (1 : Fin m) = x - (1 : Fin m) := Fin.ext hval
      have h11 : (1 : Fin m) + (1 : Fin m) = 0 := by
        have := congrArg (fun t => t - x + 1) hfin
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
      have h2v : ((1 : Fin m) + (1 : Fin m)).val = (0 : Fin m).val := congrArg Fin.val h11
      rw [Fin.val_add, h1val, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at h2v
      omega
    have hcyc_iff : (SimpleGraph.cycleGraph m).Adj a b ↔ b = a + 1 ∨ b = a - 1 := by
      have hadj' := SimpleGraph.cycleGraph_adj' (n := m) (u := a) (v := b)
      rw [hadj']
      constructor
      · rintro (h | h)
        · right
          have hsub : a - b = 1 := Fin.ext (h.trans h1val.symm)
          have := congrArg (fun t => t + b - 1) hsub
          simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this.symm
        · left
          have hsub : b - a = 1 := Fin.ext (h.trans h1val.symm)
          have := congrArg (fun t => t + a) hsub
          simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
      · rintro (rfl | rfl)
        · right
          rw [add_sub_cancel_left]
          exact h1val
        · left
          rw [sub_sub_cancel]
          exact h1val
    rw [hcyc_iff]
    constructor
    · rintro (rfl | rfl)
      · exact hstep_mod a
      · exact hpred_mod a
    · intro hadj
      rcases h_two_nbs (f a.val) (f (a + 1).val) (f (a - 1).val) (f b.val)
        (hstep_mod a) (hpred_mod a) (hne_pm a) hadj with hcase | hcase
      · left; exact Fin.ext (hf_inj_lt b.val (a + 1).val b.isLt (a + 1).isLt hcase)
      · right; exact Fin.ext (hf_inj_lt b.val (a - 1).val b.isLt (a - 1).isLt hcase)
  let iso : SimpleGraph.cycleGraph m ≃g H :=
    { toEquiv := e
      map_rel_iff' := fun {a b} => (h_adj_iff a b).symm }
  refine ⟨by omega, ?_⟩
  rw [← hm_eq_card]
  exact ⟨iso.symm⟩

private lemma two_regular_component_iso_cycle
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v = 2) (c : G.ConnectedComponent) :
    3 ≤ Nat.card c.supp ∧
      Nonempty (G.induce c.supp ≃g SimpleGraph.cycleGraph (Nat.card c.supp)) := by
  classical
  let H : SimpleGraph c.supp := G.induce c.supp
  obtain ⟨hH_conn, hH_deg⟩ := two_regular_induce_conn_and_deg G hdeg c
  obtain ⟨h_other_nb, h_two_nbs⟩ := two_regular_other_nb_and_pair H hH_deg
  obtain ⟨u₀⟩ := hH_conn.nonempty
  have hdeg0 : (H.neighborFinset u₀).card = 2 := hH_deg u₀
  obtain ⟨a₀, _, _, hnb0⟩ := Finset.card_eq_two.mp hdeg0
  have ha₀ : H.Adj u₀ a₀ := (SimpleGraph.mem_neighborFinset H u₀ a₀).mp (by rw [hnb0]; simp)
  -- Build deterministic non-backtracking walk `f`
  let step : {p : c.supp × c.supp // H.Adj p.fst p.snd} →
      {p : c.supp × c.supp // H.Adj p.fst p.snd} := fun p =>
    let z := Classical.choose (h_other_nb p.val.fst p.val.snd p.property)
    let hz := (Classical.choose_spec (h_other_nb p.val.fst p.val.snd p.property)).left
    ⟨(p.val.snd, z), hz.left⟩
  let seq : ℕ → {p : c.supp × c.supp // H.Adj p.fst p.snd} := fun k => step^[k] ⟨(u₀, a₀), ha₀⟩
  let f : ℕ → c.supp := fun k => (seq k).val.fst
  have hseq_succ : ∀ k, seq (k + 1) = step (seq k) := fun k => Function.iterate_succ_apply' step k _
  have hf_snd : ∀ k, (seq k).val.snd = f (k + 1) := by
    intro k
    -- Unfold `f (k + 1)` as `(seq (k + 1)).val.fst` and apply `hseq_succ`.
    change (seq k).val.snd = (seq (k + 1)).val.fst
    rw [hseq_succ k]
  have hf_adj : ∀ k, H.Adj (f k) (f (k + 1)) := by
    intro k
    rw [← hf_snd k]
    exact (seq k).property
  have hf_noback : ∀ k, f (k + 2) ≠ f k := by
    intro k
    have h1 : f (k + 2) = (step (seq k)).val.snd := by
      rw [← hf_snd (k + 1), hseq_succ k]
    rw [h1]
    exact (Classical.choose_spec
      (h_other_nb (seq k).val.fst (seq k).val.snd (seq k).property)).left.right
  -- Find least repeat index `m`
  have h_exists_rep : ∃ m : ℕ, ∃ i < m, f i = f m := by
    have hnotinj : ¬ Function.Injective (fun j : Fin (Fintype.card c.supp + 1) => f j.val) := by
      intro hinj
      have := Fintype.card_le_of_injective _ hinj
      simp at this
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    obtain ⟨a, b, hab, hne⟩ := hnotinj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨b.val, a.val, hlt, hab⟩
    · exact ⟨a.val, b.val, hgt, hab.symm⟩
  let m : ℕ := Nat.find h_exists_rep
  have hm_spec : ∃ i < m, f i = f m := Nat.find_spec h_exists_rep
  have hm_min : ∀ k < m, ∀ i < k, f i ≠ f k := fun k hk i hik hfi =>
    Nat.find_min h_exists_rep hk ⟨i, hik, hfi⟩
  have hf_inj_lt : ∀ i j, i < m → j < m → f i = f j → i = j := by
    intro i j hi hj hfeq
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact absurd hfeq (hm_min j hj i hlt)
    · exact heq
    · exact absurd hfeq.symm (hm_min i hi j hgt)
  -- First repeat must return to `f 0`, with `3 ≤ m`
  have hf_m_eq_0 : f m = f 0 := by
    obtain ⟨i, him, hfim⟩ := hm_spec
    by_cases hi0 : i = 0
    · rw [← hi0, hfim]
    · have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
      have hm_pos : 0 < m := lt_trans hi_pos him
      have h1 : H.Adj (f i) (f (i - 1)) := by
        have := (hf_adj (i - 1)).symm
        rwa [Nat.sub_add_cancel hi_pos] at this
      have h2 : H.Adj (f i) (f (i + 1)) := hf_adj i
      have h12 : f (i - 1) ≠ f (i + 1) := by
        have := hf_noback (i - 1)
        rw [show i - 1 + 2 = i + 1 by omega] at this
        exact this.symm
      have h3 : H.Adj (f i) (f (m - 1)) := by
        rw [hfim]
        have := (hf_adj (m - 1)).symm
        rwa [Nat.sub_add_cancel hm_pos] at this
      rcases h_two_nbs (f i) (f (i - 1)) (f (i + 1)) (f (m - 1)) h1 h2 h12 h3 with hcase | hcase
      · exact absurd hcase.symm (hm_min (m - 1) (by omega) (i - 1) (by omega))
      · by_cases hmi : i + 1 = m - 1
        · rw [show m = i + 2 by omega] at hfim
          exact absurd hfim.symm (hf_noback i)
        · by_cases hlt : i + 1 < m - 1
          · exact absurd hcase.symm (hm_min (m - 1) (by omega) (i + 1) hlt)
          · rw [show m = i + 1 by omega] at hfim
            exact absurd hfim (hf_adj i).ne
  have hm_ge_3 : 3 ≤ m := by
    by_contra hlt
    obtain ⟨i, him, _⟩ := hm_spec
    rcases (by omega : m = 1 ∨ m = 2) with hm1 | hm2
    · rw [hm1] at hf_m_eq_0
      exact (hf_adj 0).ne hf_m_eq_0.symm
    · rw [hm2] at hf_m_eq_0
      exact hf_noback 0 hf_m_eq_0
  have hS_surj := two_regular_cycle_closure_surj H hH_conn h_two_nbs f m hm_ge_3
    hf_adj hf_noback hf_m_eq_0 hf_inj_lt
  exact two_regular_iso_cycle_of_enum H h_two_nbs f m hm_ge_3 hf_adj hf_m_eq_0 hf_inj_lt hS_surj

/-- **Section 2 (Definition 3 Footnote 5 & Definition 4, Claims C2.5 & C2.7, Erratum E1)**
(EPJ Data Science 9, Art. 16, Sec. 2 & Note 5).
For any finite **simple** graph `G` on `V` (repaired from 2-uniform multigraphs per Erratum E1):
1. `ofSimpleGraph G` is 2-uniform.
2. `L(G*) = G` identically (even when `G` has isolated vertices).
3. `G*` is 2-uniform iff `G` is 2-regular (`∀ v, G.degree v = 2`).
4. When `G` is 2-regular, `G*` is simple (injective hyperedges) and every connected component of
   `G` is isomorphic to a cycle graph `C_n` with `n ≥ 3` (so `G` is a disjoint union of cycles,
   allowing the 0-component empty union when `V` is empty). -/
theorem thm_simple_graph_dual_and_two_regular
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Hypergraph.ofSimpleGraph G).IsKUniform 2 ∧
    (Hypergraph.ofSimpleGraph G).dual.lineGraph = G ∧
    ((Hypergraph.ofSimpleGraph G).dual.IsKUniform 2 ↔ ∀ v : V, G.degree v = 2) ∧
    ((∀ v : V, G.degree v = 2) →
      Function.Injective (Hypergraph.ofSimpleGraph G).dual.edges ∧
      ∀ c : G.ConnectedComponent,
        3 ≤ Nat.card c.supp ∧
        Nonempty (G.induce c.supp ≃g SimpleGraph.cycleGraph (Nat.card c.supp))) := by
  have h_dual_card : ∀ v : V, ((Hypergraph.ofSimpleGraph G).dual.edges v).card = G.degree v := by
    intro v
    rw [SimpleGraph.degree]
    symm
    refine Finset.card_bij
      (fun (w : V) (hw : w ∈ G.neighborFinset v) =>
        (⟨s(v, w), (SimpleGraph.mem_neighborFinset G v w).mp hw⟩ : G.edgeSet))
      ?_ ?_ ?_
    · intro w hw
      simp [Hypergraph.dual, Hypergraph.ofSimpleGraph]
    · intro w₁ hw₁ w₂ hw₂ h
      have hsym : s(v, w₁) = s(v, w₂) := congrArg Subtype.val h
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · rfl
      · exact absurd ((SimpleGraph.mem_neighborFinset G v v).mp hw₂) (G.loopless.irrefl v)
    · intro e he
      simp only [Hypergraph.dual, Hypergraph.ofSimpleGraph, Finset.mem_filter, Finset.mem_univ,
        true_and, Sym2.mem_toFinset] at he
      rcases e with ⟨⟨a, b⟩, hab⟩
      simp only [Sym2.mem_iff] at he
      rcases he with h | h
      · subst h; exact ⟨b, (SimpleGraph.mem_neighborFinset G v b).mpr hab, rfl⟩
      · subst h; exact ⟨a, (SimpleGraph.mem_neighborFinset G v a).mpr hab.symm,
        Subtype.ext Sym2.eq_swap⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ⟨e, he⟩
    rcases e with ⟨a, b⟩
    have hne : a ≠ b := G.ne_of_adj he
    -- Unfold `edgeSize` and `ofSimpleGraph` on `⟨s(a, b), he⟩`.
    change (s(a, b).toFinset).card = 2
    rw [Sym2.toFinset_mk_eq, Finset.card_pair hne]
  · ext u v
    simp only [Hypergraph.lineGraph, Hypergraph.dual, Hypergraph.ofSimpleGraph, Finset.Nonempty,
      Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_toFinset]
    constructor
    · rintro ⟨hne, ⟨⟨e, he⟩, hu, hv⟩⟩
      rcases e with ⟨a, b⟩
      simp only [Sym2.mem_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl hne
      · exact he
      · exact he.symm
      · exact absurd rfl hne
    · intro huv
      exact ⟨huv.ne, ⟨⟨s(u, v), huv⟩, Sym2.mem_mk_left u v, Sym2.mem_mk_right u v⟩⟩
  · constructor
    · intro h v
      rw [← h_dual_card v]
      exact h v
    · intro h v
      -- Unfold `edgeSize` on `dual` of `ofSimpleGraph G`.
      change ((Hypergraph.ofSimpleGraph G).dual.edges v).card = 2
      rw [h_dual_card v, h v]
  · intro hdeg
    refine ⟨?_, fun c => two_regular_component_iso_cycle G hdeg c⟩
    intro u v huv
    by_contra hne
    have hcard : ((Hypergraph.ofSimpleGraph G).dual.edges u).card = 2 := by
      rw [h_dual_card u, hdeg u]
    obtain ⟨e₁, e₂, he12, hset⟩ := Finset.card_eq_two.mp hcard
    have he1u : u ∈ e₁.val := by
      have : e₁ ∈ (Hypergraph.ofSimpleGraph G).dual.edges u := by rw [hset]; simp
      simpa [Hypergraph.dual, Hypergraph.ofSimpleGraph] using this
    have he1v : v ∈ e₁.val := by
      have : e₁ ∈ (Hypergraph.ofSimpleGraph G).dual.edges v := by rw [← huv, hset]; simp
      simpa [Hypergraph.dual, Hypergraph.ofSimpleGraph] using this
    have he2u : u ∈ e₂.val := by
      have : e₂ ∈ (Hypergraph.ofSimpleGraph G).dual.edges u := by rw [hset]; simp
      simpa [Hypergraph.dual, Hypergraph.ofSimpleGraph] using this
    have he2v : v ∈ e₂.val := by
      have : e₂ ∈ (Hypergraph.ofSimpleGraph G).dual.edges v := by rw [← huv, hset]; simp
      simpa [Hypergraph.dual, Hypergraph.ofSimpleGraph] using this
    have hmk : ∀ e : G.edgeSet, u ∈ e.val → v ∈ e.val → e.val = s(u, v) := by
      rintro ⟨⟨a, b⟩, _⟩ hu hv
      simp only [Sym2.mem_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl hne
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hne
    exact he12 (Subtype.ext ((hmk e₁ he1u he1v).trans (hmk e₂ he2u he2v).symm))

/-- **Section 2 (after Definition 2, Claim C2.2)**
(EPJ Data Science 9, Art. 16, Sec. 2).
A finite bipartite graph `G` with `k = Nat.card G.ConnectedComponent` connected components
admits exactly `2 ^ k` proper 2-colorings (bicolorings). -/
theorem thm_bipartite_bicolorings_count
    {V : Type*} [Finite V] (G : SimpleGraph V) (hbip : G.IsBipartite) :
    Nat.card (G.Coloring (Fin 2)) = 2 ^ Nat.card G.ConnectedComponent := by
  obtain ⟨c₀⟩ := hbip
  have h_edge_xor : ∀ (c : G.Coloring (Fin 2)) {u v : V}, G.Adj u v →
      c u + c₀ u = c v + c₀ v := by
    intro c u v hadj
    have hc : c u ≠ c v := c.valid hadj
    have h0 : c₀ u ≠ c₀ v := c₀.valid hadj
    generalize c u = a at hc ⊢
    generalize c v = b at hc ⊢
    generalize c₀ u = x at h0 ⊢
    generalize c₀ v = y at h0 ⊢
    fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> simp_all
  have h_walk_xor : ∀ (c : G.Coloring (Fin 2)) {u v : V} (p : G.Walk u v),
      c u + c₀ u = c v + c₀ v := by
    intro c u v p
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (h_edge_xor c hadj).trans ih
  let toMask : G.Coloring (Fin 2) → (G.ConnectedComponent → Fin 2) := fun c comp =>
    comp.lift (fun v => c v + c₀ v) (fun _ _ p _ => h_walk_xor c p)
  let fromMask : (G.ConnectedComponent → Fin 2) → G.Coloring (Fin 2) := fun m =>
    SimpleGraph.Coloring.mk (fun v => c₀ v + m (G.connectedComponentMk v)) (by
      intro u v hadj
      have hcomp : G.connectedComponentMk u = G.connectedComponentMk v :=
        SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj
      rw [hcomp]
      intro h
      exact c₀.valid hadj (add_right_cancel h))
  have h_equiv : G.Coloring (Fin 2) ≃ (G.ConnectedComponent → Fin 2) :=
    { toFun := toMask
      invFun := fromMask
      left_inv := fun c => by
        apply DFunLike.ext
        intro v
        -- Unfold `fromMask (toMask c) v` via `ConnectedComponent.lift_mk`.
        change c₀ v + (c v + c₀ v) = c v
        generalize c v = a; generalize c₀ v = b
        fin_cases a <;> fin_cases b <;> decide
      right_inv := fun m => by
        funext comp
        refine comp.ind fun v => ?_
        -- Unfold `toMask (fromMask m) (connectedComponentMk v)` via `lift_mk`.
        change (c₀ v + m (G.connectedComponentMk v)) + c₀ v = m (G.connectedComponentMk v)
        generalize m (G.connectedComponentMk v) = a; generalize c₀ v = b
        fin_cases a <;> fin_cases b <;> decide }
  rw [Nat.card_congr h_equiv, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_fin]

end Papers.epjds_s13688_020_00231_0
end
end
