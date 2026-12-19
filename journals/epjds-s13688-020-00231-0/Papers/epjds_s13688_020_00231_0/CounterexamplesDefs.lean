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
import Mathlib.Basic.ENNReal.Inv

/-!
# Literal Source-Formula Definitions and Counterexample Instances

Helper definitions capturing literal published formulas from *EPJ Data Science* 9, Article 16
(2020) together with concrete finite counterexample hypergraphs and graphs used in
`CounterexamplesWalks`, `CounterexamplesMetrics`, and `Witnesses`.
-/

public section
noncomputable section

namespace Papers.epjds_s13688_020_00231_0

/-! ### Helper Definitions for Literal Published Formulas Being Disproved -/

/-- Literal positive-length (`k ≥ 1`) `s`-distance (omitting length-0 walks, Erratum E2 part 1). -/
@[expose]
def literalPosLenSDist {V I : Type*} [DecidableEq V]
    (H : Hypergraph V I) (s : ℕ) (a b : H.EsType s) : ℕ∞ :=
  sInf {d : ℕ∞ | ∃ w : H.SWalk s a.val b.val, 1 ≤ w.length ∧ d = (w.length : ℕ∞)}

/-- Literal Definition 5 `s`-walk allowing length `k = 0` WITHOUT requiring `|e_{i_0}| ≥ s`
(Erratum E2 part 2). -/
structure LiteralUnrestrictedSWalk {V I : Type*} [DecidableEq V]
    (H : Hypergraph V I) (s : ℕ) (f g : I) where
  /-- Nonempty list of hyperedge indices traversed by the unrestricted `s`-walk. -/
  nodes : List I
  head_eq : nodes.head? = some f
  last_eq : nodes.getLast? = some g
  step_adj : nodes.IsChain (H.SAdj s)

/-- Literal Definition 6 `s`-connected subset `C ⊆ E` under unrestricted `k = 0` walks
(without `C ⊆ E_s`, Erratum E2 part 2). -/
@[expose]
def LiteralIsSConnectedSet {V I : Type*} [DecidableEq V]
    (H : Hypergraph V I) (s : ℕ) (C : Set I) : Prop :=
  ∀ f ∈ C, ∀ g ∈ C, Nonempty (LiteralUnrestrictedSWalk H s f g)

/-- Literal Definition 6 maximal `s`-connected component under unrestricted `k = 0` walks
(Erratum E2 part 2). -/
@[expose]
def LiteralIsSConnectedComponent {V I : Type*} [DecidableEq V]
    (H : Hypergraph V I) (s : ℕ) (C : Set I) : Prop :=
  C.Nonempty ∧ LiteralIsSConnectedSet H s C ∧
    ∀ J : Set I, LiteralIsSConnectedSet H s J → C ⊆ J → C = J

/-- Standard Latora-Marchiori graph efficiency of a finite simple graph `G` using `G.edist`
(for comparison against `G*.sEfficiency 1`, Erratum E4). -/
@[expose]
def graphEfficiency {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℝ :=
  let n : ℕ := Fintype.card V
  if n < 2 then 0
  else
    ((2 * Nat.choose n 2 : ℕ) : ℝ)⁻¹ *
      ∑ u : V, ∑ v : V,
        if u ≠ v then Hypergraph.invENatDist (G.edist u v) else 0

/-- Standard Watts-Strogatz local clustering coefficient of a vertex `v` in a finite simple graph
`G` (0 when `G.degree v < 2`, Erratum E4). -/
@[expose]
def graphLCC {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℝ := by
  classical
  let k : ℕ := G.degree v
  if k < 2 then
    exact 0
  else
    let triAtV : ℕ := (Finset.univ.filter fun p : Sym2 V =>
      Sym2.lift ⟨fun a b => G.Adj v a ∧ G.Adj v b ∧ G.Adj a b, by
        intro a b; apply propext; constructor <;> rintro ⟨h1, h2, h3⟩
        · exact ⟨h2, h1, h3.symm⟩
        · exact ⟨h2, h1, h3.symm⟩⟩ p).card
    exact (triAtV : ℝ) / (Nat.choose k 2 : ℝ)

/-- Standard mean local clustering coefficient averaged over all vertices `v : V` of a finite
simple graph `G` (Erratum E4). -/
@[expose]
def graphMeanLCC {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  let n : ℕ := Fintype.card V
  if n = 0 then 0
  else (n : ℝ)⁻¹ * ∑ v : V, graphLCC G v

/-- Literal Definition 11 count of ordered closed `s`-path sequences of length 3 in `H`
(`w.IsSCycle` with `w.length = 3`, Erratum E9). -/
@[expose]
def literalSeqTriangleCount {V I : Type*} [Fintype I] [DecidableEq V]
    (H : Hypergraph V I) (s : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun t : I × I × I × I =>
    let ⟨a, b, c, d⟩ := t
    ∃ w : H.SWalk s a d,
      w.nodes = [a, b, c, d] ∧ w.length = 3 ∧ w.IsSCycle).card

/-- Literal Definition 11(i) numerator: ordered closed `s`-path sequences of length 3 containing
`f` in their vertex list (Erratum E9). -/
@[expose]
def literalSeqTriangleCountAt {V I : Type*} [Fintype I] [DecidableEq V] [DecidableEq I]
    (H : Hypergraph V I) (s : ℕ) (f : I) : ℕ := by
  classical
  exact (Finset.univ.filter fun t : I × I × I × I =>
    let ⟨a, b, c, d⟩ := t
    f ∈ ([a, b, c, d] : List I) ∧
    ∃ w : H.SWalk s a d,
      w.nodes = [a, b, c, d] ∧ w.length = 3 ∧ w.IsSCycle).card

/-- Literal Definition 11(i) denominator: ordered open `s`-path sequences of length 2 centered at
`f` (`w.IsSPath` with `w.length = 2` and middle node `f`, Erratum E9). -/
@[expose]
def literalSeqWedgeCountAt {V I : Type*} [Fintype I] [DecidableEq V] [DecidableEq I]
    (H : Hypergraph V I) (s : ℕ) (f : I) : ℕ := by
  classical
  exact (Finset.univ.filter fun t : I × I × I =>
    let ⟨a, b, c⟩ := t
    b = f ∧
    ∃ w : H.SWalk s a c,
      w.nodes = [a, b, c] ∧ w.length = 2 ∧ w.IsSPath).card

/-- Literal Definition 11(ii) denominator: total ordered open `s`-path sequences of length 2
(Erratum E9). -/
@[expose]
def literalSeqWedgeCount {V I : Type*} [Fintype I] [DecidableEq V]
    (H : Hypergraph V I) (s : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun t : I × I × I =>
    let ⟨a, b, c⟩ := t
    ∃ w : H.SWalk s a c,
      w.nodes = [a, b, c] ∧ w.length = 2 ∧ w.IsSPath).card

/-- Literal sequence-counting Definition 11(i) `s`-LCC ratio (Erratum E9). -/
@[expose]
def literalPublishedSeqLCC {V I : Type*} [Fintype I] [DecidableEq V] [DecidableEq I]
    (H : Hypergraph V I) (s : ℕ) (f : I) : ℝ :=
  (literalSeqTriangleCountAt H s f : ℝ) / (literalSeqWedgeCountAt H s f : ℝ)

/-- Literal sequence-counting Definition 11(ii) `s`-GCC ratio (Erratum E9). -/
@[expose]
def literalPublishedSeqGCC {V I : Type*} [Fintype I] [DecidableEq V]
    (H : Hypergraph V I) (s : ℕ) : ℝ :=
  (3 * literalSeqTriangleCount H s : ℝ) / (literalSeqWedgeCount H s : ℝ)

/-- Literal ordered-pair formula printed in published Definition 9(ii)
(EPJ Data Science 9, Art. 16, Sec. 4.3): prefactor `binom(|E_s|, 2)⁻¹` multiplied by
the ordered sum over all `a ≠ b` (which double-counts unordered pairs, Erratum E6). -/
@[expose]
def literalPublishedEfficiency {V I : Type*} [Fintype I] [DecidableEq V] [DecidableEq I]
    (H : Hypergraph V I) (s : ℕ) : ℝ :=
  letI : DecidablePred (fun i : I => s ≤ (H.edges i).card) := inferInstance
  let n : ℕ := Fintype.card (H.EsType s)
  ((Nat.choose n 2 : ℕ) : ℝ)⁻¹ *
    ∑ a : H.EsType s, ∑ b : H.EsType s,
      if a ≠ b then Hypergraph.invENatDist (H.sDist s a b) else 0

/-- Literal ordered-pair formula printed in published Definition 8(ii)
(EPJ Data Science 9, Art. 16, Sec. 4.3): prefactor `binom(|E_s|, 2)⁻¹` multiplied by
the ordered sum over all `a, b ∈ E_s` (double-counting unordered pairs, Erratum E6). -/
@[expose]
def literalPublishedAvgDist {V I : Type*} [Fintype I] [DecidableEq V]
    (H : Hypergraph V I) (s : ℕ) : ENNReal :=
  letI : DecidablePred (fun i : I => s ≤ (H.edges i).card) := inferInstance
  let n : ℕ := Fintype.card (H.EsType s)
  ((Nat.choose n 2 : ℕ) : ENNReal)⁻¹ *
    ∑ a : H.EsType s, ∑ b : H.EsType s,
      Hypergraph.enatToENNReal (H.sDist s a b)

/-- Concrete hypergraph on `Fin 2` with two parallel edges `{0, 1}` (2-uniform multigraph, E1). -/
@[expose]
def parallelDigon : Hypergraph (Fin 2) (Fin 2) where
  edges _ := {0, 1}

/-- Concrete hypergraph on `Fin 1` with two identical singleton edges `{0}` (E2 part 1). -/
@[expose]
def doubleSingleton : Hypergraph (Fin 1) (Fin 2) where
  edges _ := {0}

/-- Concrete hypergraph on `Fin 2` with one size-1 edge `{0}` and one size-2 edge `{0, 1}`
(E2 part 2). -/
@[expose]
def mixedSizeHypergraph : Hypergraph (Fin 2) (Fin 2) where
  edges
    | 0 => {0}
    | 1 => {0, 1}

/-- Concrete hypergraph on `Fin 1` with one nonempty edge `{0}` and one empty edge `∅` (E3). -/
@[expose]
def withEmptyEdge : Hypergraph (Fin 1) (Fin 2) where
  edges
    | 0 => {0}
    | 1 => ∅

/-- Simple graph `K_2 ⊔ K_1` on `Fin 3`: edge `{0, 1}` and isolated vertex `2` (E4). -/
@[expose]
def k2DisjointK1 : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
  symm := ⟨by rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩
  loopless := ⟨by rintro u (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> cases h⟩

instance : DecidableRel k2DisjointK1.Adj := fun u v => by
  unfold k2DisjointK1
  dsimp
  infer_instance

/-- Simple graph `K_3 ⊔ K_1` on `Fin 4`: triangle `{0, 1, 2}` and isolated vertex `3` (E4). -/
@[expose]
def k3DisjointK1 : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ u ≠ 3 ∧ v ≠ 3
  symm := ⟨by rintro u v ⟨hne, hu, hv⟩; exact ⟨hne.symm, hv, hu⟩⟩
  loopless := ⟨by rintro u ⟨hne, _, _⟩; exact hne rfl⟩

instance : DecidableRel k3DisjointK1.Adj := fun u v => by
  unfold k3DisjointK1
  dsimp
  infer_instance

/-- Two disjoint singleton edges `{0}` and `{1}` on `Fin 2` (E5). -/
@[expose]
def twoDisjointSingletons : Hypergraph (Fin 2) (Fin 2) where
  edges
    | 0 => {0}
    | 1 => {1}

/-- Two overlapping 2-edges `{0, 1}` and `{1, 2}` on `Fin 3` (E6). -/
@[expose]
def twoOverlappingEdges : Hypergraph (Fin 3) (Fin 2) where
  edges
    | 0 => {0, 1}
    | 1 => {1, 2}

/-- Triangle dual `K_3*` on `Fin 3` with edges `{0, 1}`, `{1, 2}`, `{2, 0}` (E9). -/
@[expose]
def triangleDual : Hypergraph (Fin 3) (Fin 3) where
  edges
    | 0 => {0, 1}
    | 1 => {1, 2}
    | 2 => {2, 0}

end Papers.epjds_s13688_020_00231_0
end
end
