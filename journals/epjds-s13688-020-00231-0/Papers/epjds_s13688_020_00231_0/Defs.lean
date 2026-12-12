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
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Sym.Sym2

/-!
# Core Definitions for High-Order Hypergraph Walks

Definitions 1 through 11 of Aksoy, Joslyn, Ortiz Marrero, Praggastis, and Purvine,
*Hypernetwork science via high-order hypergraph walks* (*EPJ Data Science* 9, Article 16, 2020,
DOI `10.1140/epjds/s13688-020-00231-0`).
-/

public section
noncomputable section

open scoped Matrix

namespace Papers.epjds_s13688_020_00231_0

/-! ### Definition 1: Hypergraph, Vertex Degree, Edge Size, k-Uniformity, and Simple Graphs -/

/-- **Definition 1** (EPJ Data Science 9, Art. 16, Sec. 2 Def. 1).
A hypergraph `H = (V, E)` consists of a vertex type `V` and an indexed family of hyperedges
`edges : I → Finset V`. Indexing hyperedges by `I` faithfully permits isolated vertices,
empty hyperedges, singleton hyperedges, and duplicate (parallel) hyperedges distinguished by
index. -/
@[ext]
structure Hypergraph (V I : Type*) where
  /-- Indexed family of hyperedges `e_i ⊆ V`. -/
  edges : I → Finset V

namespace Hypergraph

variable {V I : Type*}

/-- Vertex degree `d(v) = |{i ∈ I : v ∈ e_i}|` counting incident hyperedge indices
(EPJ Data Science 9, Article 16 (2020)). -/
@[expose]
def vertexDegree [Fintype I] [DecidableEq V] (H : Hypergraph V I) (v : V) : ℕ :=
  (Finset.univ.filter fun i : I => v ∈ H.edges i).card

/-- Hyperedge size `|e_i|` (EPJ Data Science 9, Article 16 (2020)). -/
@[expose]
def edgeSize (H : Hypergraph V I) (i : I) : ℕ :=
  (H.edges i).card

/-- A hypergraph is `k`-uniform when every hyperedge has cardinality `k`
(EPJ Data Science 9, Article 16 (2020)). -/
@[expose]
def IsKUniform (H : Hypergraph V I) (k : ℕ) : Prop :=
  ∀ i : I, H.edgeSize i = k

/-- Convert a Mathlib simple graph `G` on `V` into its canonical 2-uniform hypergraph indexed by
`G.edgeSet`, mapping each unordered edge `s(u, v)` to the 2-element Finset `{u, v}`. -/
@[expose]
def ofSimpleGraph [DecidableEq V] (G : SimpleGraph V) : Hypergraph V G.edgeSet where
  edges e := e.val.toFinset

/-! ### Definition 2: Incidence Matrix and Bipartite Representation -/

/-- **Definition 2** (EPJ Data Science 9, Art. 16, Sec. 2 Def. 2).
The `|V| × |I|` Boolean incidence matrix `S` with `S v i = 1` if `v ∈ e_i` and `0` otherwise. -/
@[expose]
def incidenceMatrix [DecidableEq V] (H : Hypergraph V I) : Matrix V I ℕ :=
  Matrix.of fun v i => if v ∈ H.edges i then 1 else 0

/-- Bipartite incidence graph `B(H)` on `V ⊕ I` linking `Sum.inl v` and `Sum.inr i` iff
`v ∈ H.edges i` (EPJ Data Science 9, Article 16 (2020), Sec. 4.2 lines 1210-1213). -/
@[expose]
def bipartiteGraph (H : Hypergraph V I) : SimpleGraph (V ⊕ I) where
  Adj a b :=
    match a, b with
    | Sum.inl v, Sum.inr i => v ∈ H.edges i
    | Sum.inr i, Sum.inl v => v ∈ H.edges i
    | _, _ => False
  symm := ⟨by
    rintro (v | i) (w | j) h <;> exact h⟩
  loopless := ⟨by
    rintro (v | i) h <;> exact h⟩

/-! ### Definition 3: Dual Hypergraph -/

/-- **Definition 3** (EPJ Data Science 9, Art. 16, Sec. 2 Def. 3).
The dual hypergraph `H* = (E*, V*)` swaps vertices and hyperedge indices, mapping each vertex
`v` to the Finset of hyperedge indices containing `v`. -/
@[expose]
def dual [Fintype I] [DecidableEq V] (H : Hypergraph V I) : Hypergraph I V where
  edges v := Finset.univ.filter fun i : I => v ∈ H.edges i

/-! ### Definition 4: Line Graph and Weighted Line-Graph Adjacency Matrix -/

/-- **Definition 4** (EPJ Data Science 9, Art. 16, Sec. 2 Def. 4).
The line graph `L(H)` has vertex set `I` (all hyperedge indices, including empty hyperedges)
and links distinct `i ≠ j` whenever `e_i ∩ e_j ≠ ∅`. -/
@[expose]
def lineGraph [DecidableEq V] (H : Hypergraph V I) : SimpleGraph I where
  Adj i j := i ≠ j ∧ (H.edges i ∩ H.edges j).Nonempty
  symm := ⟨by
    rintro i j ⟨hne, hne_inter⟩
    refine ⟨hne.symm, ?_⟩
    simpa [Finset.inter_comm] using hne_inter⟩
  loopless := ⟨by
    intro i ⟨hne, _⟩
    exact hne rfl⟩

/-- Weighted line-graph adjacency matrix (EPJ Data Science 9, Article 16 (2020)) assigning weight
`|e_i ∩ e_j|` to distinct indices `i ≠ j` and `0` on the diagonal. -/
@[expose]
def weightedLineAdj [DecidableEq V] [DecidableEq I] (H : Hypergraph V I) : Matrix I I ℕ :=
  Matrix.of fun i j => if i = j then 0 else (H.edges i ∩ H.edges j).card

/-! ### Definition 5: `s`-Adjacency, `E_s`, and `s`-Walks -/

/-- The subset `E_s = {i ∈ I : |e_i| ≥ s}` of hyperedge indices of size at least `s`
(EPJ Data Science 9, Article 16 (2020)). -/
@[expose]
def edgesAtLeast (H : Hypergraph V I) (s : ℕ) : Set I :=
  {i : I | s ≤ (H.edges i).card}

/-- Subtype of hyperedge indices in `E_s`. -/
abbrev EsType (H : Hypergraph V I) (s : ℕ) : Type _ :=
  {i : I // s ≤ (H.edges i).card}

/-- Step relation for `s`-walks: distinct indices `i ≠ j` whose hyperedges intersect in at least
`s` vertices (EPJ Data Science 9, Article 16 (2020)). -/
@[expose]
def SAdj [DecidableEq V] (H : Hypergraph V I) (s : ℕ) (i j : I) : Prop :=
  i ≠ j ∧ s ≤ (H.edges i ∩ H.edges j).card

/-- **Definition 5** (EPJ Data Science 9, Art. 16, Sec. 3 Def. 5, repaired per
Erratum E2).
An `s`-walk of length `k = nodes.length - 1` (`k ≥ 0`) from `f` to `g` is a nonempty list of
hyperedge indices starting at `f ∈ E_s`, ending at `g`, and advancing along `SAdj H s`
(`i_{j-1} ≠ i_j` and `s ≤ |e_{i_{j-1}} ∩ e_{i_j}|`). Requiring `s ≤ |e_f|` ensures length-0
walks stay inside `E_s` so `s`-components partition `E_s` and Proposition 1 reflexivity holds. -/
structure SWalk [DecidableEq V] (H : Hypergraph V I) (s : ℕ) (f g : I) where
  /-- Nonempty list of hyperedge indices traversed by the `s`-walk. -/
  nodes : List I
  head_eq : nodes.head? = some f
  last_eq : nodes.getLast? = some g
  start_large : s ≤ (H.edges f).card
  step_adj : nodes.IsChain (H.SAdj s)

/-- Number of steps `k` in an `s`-walk `e_{i_0}, ..., e_{i_k}`. -/
@[expose]
def SWalk.length [DecidableEq V] {H : Hypergraph V I} {s : ℕ} {f g : I}
    (w : H.SWalk s f g) : ℕ :=
  w.nodes.length - 1

/-- Ordered list of consecutive intersections `I_j = e_{i_{j-1}} ∩ e_{i_j}` (`j = 1, ..., k`)
along an `s`-walk (EPJ Data Science 9, Article 16 (2020)). -/
@[expose]
def SWalk.intersections [DecidableEq V] {H : Hypergraph V I} {s : ℕ} {f g : I}
    (w : H.SWalk s f g) : List (Finset V) :=
  (w.nodes.zip w.nodes.tail).map fun p => H.edges p.fst ∩ H.edges p.snd

/-- Length-0 trivial `s`-walk at any hyperedge `f ∈ E_s`. -/
@[expose]
def SWalk.nil [DecidableEq V] (H : Hypergraph V I) (s : ℕ) (f : I)
    (hf : s ≤ (H.edges f).card) : H.SWalk s f f where
  nodes := [f]
  head_eq := rfl
  last_eq := rfl
  start_large := hf
  step_adj := List.isChain_singleton f

/-! ### Definitions 6 & 7: `s`-Connected Components and `s`-Line Graph -/

/-- Reachability by an `s`-walk (EPJ Data Science 9, Article 16 (2020)). -/
@[expose]
def SReachable [DecidableEq V] (H : Hypergraph V I) (s : ℕ) (f g : I) : Prop :=
  Nonempty (H.SWalk s f g)

/-- **Definition 6 (part 1)** (EPJ Data Science 9, Art. 16, Sec. 4.2 Def. 6).
A subset `C ⊆ E_s` is `s`-connected if every pair `f, g ∈ C` is joined by an `s`-walk. -/
@[expose]
def IsSConnectedSet [DecidableEq V] (H : Hypergraph V I) (s : ℕ) (C : Set I) : Prop :=
  C ⊆ H.edgesAtLeast s ∧ ∀ f ∈ C, ∀ g ∈ C, H.SReachable s f g

/-- **Definition 6 (part 2)** (EPJ Data Science 9, Art. 16, Sec. 4.2 Def. 6).
An `s`-connected component is a nonempty maximal `s`-connected subset of `E_s`. -/
@[expose]
def IsSConnectedComponent [DecidableEq V] (H : Hypergraph V I) (s : ℕ) (C : Set I) : Prop :=
  C.Nonempty ∧ H.IsSConnectedSet s C ∧ ∀ J : Set I, H.IsSConnectedSet s J → C ⊆ J → C = J

/-- A hypergraph `H` is `s`-connected if `E_s` is `s`-connected
(EPJ Data Science 9, Article 16 (2020)). -/
@[expose]
def IsSConnected [DecidableEq V] (H : Hypergraph V I) (s : ℕ) : Prop :=
  H.IsSConnectedSet s (H.edgesAtLeast s)

/-- **Definition 7** (EPJ Data Science 9, Art. 16, Sec. 4.2 Def. 7).
The `s`-line graph `L_s(H)` is the simple graph on `E_s` linking distinct `a ≠ b` whenever
`|e_a ∩ e_b| ≥ s`. -/
@[expose]
def sLineGraph [DecidableEq V] (H : Hypergraph V I) (s : ℕ) : SimpleGraph (H.EsType s) where
  Adj a b := a.val ≠ b.val ∧ s ≤ (H.edges a.val ∩ H.edges b.val).card
  symm := ⟨by
    rintro a b ⟨hne, hcard⟩
    refine ⟨hne.symm, ?_⟩
    simpa [Finset.inter_comm] using hcard⟩
  loopless := ⟨by
    intro a ⟨hne, _⟩
    exact hne rfl⟩

/-! ### Proposition 1 & Definitions 8–9: Extended `s`-Distance, Efficiency, and Closeness -/

/-- **Proposition 1 (`s`-distance)** (EPJ Data Science 9, Art. 16, Sec. 4.3
Prop. 1, repaired to `ℕ∞` codomain per Erratum E5).
Length of the shortest `s`-walk between `a, b ∈ E_s`, or `⊤` (`∞`) when no `s`-walk exists. -/
@[expose]
def sDist [DecidableEq V] (H : Hypergraph V I) (s : ℕ) (a b : H.EsType s) : ℕ∞ :=
  sInf {d : ℕ∞ | ∃ w : H.SWalk s a.val b.val, d = (w.length : ℕ∞)}

/-- Reciprocal extended distance taking `1 / ∞ = 0` (EPJ Data Science 9, Article 16 (2020)). -/
@[expose]
def invENatDist (d : ℕ∞) : ℝ :=
  match d with
  | ⊤ => 0
  | (n : ℕ) => (n : ℝ)⁻¹

/-- Embed an extended natural distance `ℕ∞` into `ℝ≥0∞` (`ENNReal`), preserving `⊤`. -/
@[expose]
def enatToENNReal (d : ℕ∞) : ENNReal :=
  match d with
  | ⊤ => ⊤
  | (n : ℕ) => (n : ENNReal)

/-- **Definition 8(i) (`s`-eccentricity)** (EPJ Data Science 9, Art. 16, Sec. 4.3
Def. 8(i)): maximum `s`-distance from `f ∈ E_s` to all `g ∈ E_s`. -/
@[expose]
def sEccentricity [Fintype I] [DecidableEq V]
    (H : Hypergraph V I) (s : ℕ) (f : H.EsType s) : ℕ∞ :=
  letI : DecidablePred (fun i : I => s ≤ (H.edges i).card) := inferInstance
  Finset.univ.sup fun g : H.EsType s => H.sDist s f g

/-- **Definition 8(i) (`s`-diameter)** (EPJ Data Science 9, Art. 16, Sec. 4.3 Def. 8(i)):
maximum `s`-eccentricity across `E_s`. -/
@[expose]
def sDiameter [Fintype I] [DecidableEq V]
    (H : Hypergraph V I) (s : ℕ) : ℕ∞ :=
  letI : DecidablePred (fun i : I => s ≤ (H.edges i).card) := inferInstance
  Finset.univ.sup fun f : H.EsType s => H.sEccentricity s f

/-- **Definition 8(i) (`s`-radius)** (EPJ Data Science 9, Art. 16, Sec. 4.3 Def. 8(i)):
minimum `s`-eccentricity across `E_s`. -/
@[expose]
def sRadius [Fintype I] [DecidableEq V]
    (H : Hypergraph V I) (s : ℕ) : ℕ∞ :=
  letI : DecidablePred (fun i : I => s ≤ (H.edges i).card) := inferInstance
  Finset.univ.inf fun f : H.EsType s => H.sEccentricity s f

/-- **Definition 8(ii) (average `s`-distance)** (EPJ Data Science 9, Art. 16, Sec. 4.3
Def. 8(ii), repaired unordered-pair normalization per Erratum E6, codomain `ℝ≥0∞`):
mean `s`-distance over unordered distinct pairs in `E_s` (`0` when `|E_s| < 2`). -/
@[expose]
def sAvgDist [Fintype I] [DecidableEq V] [DecidableEq I]
    (H : Hypergraph V I) (s : ℕ) : ENNReal :=
  letI : DecidablePred (fun i : I => s ≤ (H.edges i).card) := inferInstance
  let n : ℕ := Fintype.card (H.EsType s)
  if n < 2 then 0
  else
    ((2 * Nat.choose n 2 : ℕ) : ENNReal)⁻¹ *
      ∑ a : H.EsType s, ∑ b : H.EsType s,
        if a ≠ b then enatToENNReal (H.sDist s a b) else 0

/-- **Definition 8(iii) (`s`-closeness centrality)** (EPJ Data Science 9, Art. 16, Sec. 4.3):
`(|E_s| - 1) / ∑_{g ∈ E_s} d_s(f, g)` with `c / ∞ = 0` (`0` when `|E_s| < 2`). -/
@[expose]
def sCloseness [Fintype I] [DecidableEq V]
    (H : Hypergraph V I) (s : ℕ) (f : H.EsType s) : ℝ :=
  letI : DecidablePred (fun i : I => s ≤ (H.edges i).card) := inferInstance
  let n : ℕ := Fintype.card (H.EsType s)
  if n < 2 then 0
  else
    ((n - 1 : ℕ) : ℝ) * invENatDist (∑ g : H.EsType s, H.sDist s f g)

/-- **Definition 9(i) (per-component `s`-eccentricity)** (EPJ Data Science 9, Art. 16, Sec. 4.3):
maximum `s`-distance from `f ∈ E_s` within its `s`-component. -/
@[expose]
def sCompEccentricity [Fintype I] [DecidableEq V]
    (H : Hypergraph V I) (s : ℕ) (f : H.EsType s) : ℕ∞ := by
  classical
  letI : DecidablePred (fun i : I => s ≤ (H.edges i).card) := inferInstance
  exact (Finset.univ.filter fun g : H.EsType s => H.SReachable s f.val g.val).sup
    fun g => H.sDist s f g

/-- **Definition 9(i) (per-component `s`-diameter)** (EPJ Data Science 9, Art. 16, Sec. 4.3):
maximum per-component `s`-eccentricity across `E_s`. -/
@[expose]
def sCompDiameter [Fintype I] [DecidableEq V]
    (H : Hypergraph V I) (s : ℕ) : ℕ∞ :=
  letI : DecidablePred (fun i : I => s ≤ (H.edges i).card) := inferInstance
  Finset.univ.sup fun f : H.EsType s => H.sCompEccentricity s f

/-- **Definition 9(i) (per-component `s`-radius)** (EPJ Data Science 9, Art. 16, Sec. 4.3):
minimum per-component `s`-eccentricity across `E_s`. -/
@[expose]
def sCompRadius [Fintype I] [DecidableEq V]
    (H : Hypergraph V I) (s : ℕ) : ℕ∞ :=
  letI : DecidablePred (fun i : I => s ≤ (H.edges i).card) := inferInstance
  Finset.univ.inf fun f : H.EsType s => H.sCompEccentricity s f

/-- **Definition 9(ii)** (EPJ Data Science 9, Art. 16, Sec. 4.3 Def. 9(ii),
repaired unordered-pair normalization per Erratum E6).
Average `s`-efficiency over unordered distinct pairs in `E_s`, equivalently
`(|E_s| * (|E_s| - 1))⁻¹ * ∑_{a ≠ b} 1 / d_s(a, b)` (defined as `0` when `|E_s| < 2`). -/
@[expose]
def sEfficiency [Fintype I] [DecidableEq V] [DecidableEq I]
    (H : Hypergraph V I) (s : ℕ) : ℝ :=
  letI : DecidablePred (fun i : I => s ≤ (H.edges i).card) := inferInstance
  let n : ℕ := Fintype.card (H.EsType s)
  if n < 2 then 0
  else
    ((2 * Nat.choose n 2 : ℕ) : ℝ)⁻¹ *
      ∑ a : H.EsType s, ∑ b : H.EsType s,
        if a ≠ b then invENatDist (H.sDist s a b) else 0

/-- **Definition 9(iii)** (EPJ Data Science 9, Art. 16, Sec. 4.3 Def. 9(iii)).
Harmonic `s`-closeness centrality index of `f ∈ E_s` (`0` when `|E_s| < 2`). -/
@[expose]
def sHarmonicCloseness [Fintype I] [DecidableEq V] [DecidableEq I]
    (H : Hypergraph V I) (s : ℕ) (f : H.EsType s) : ℝ :=
  letI : DecidablePred (fun i : I => s ≤ (H.edges i).card) := inferInstance
  let n : ℕ := Fintype.card (H.EsType s)
  if n < 2 then 0
  else
    ((n - 1 : ℕ) : ℝ)⁻¹ *
      ∑ g : H.EsType s, if g ≠ f then invENatDist (H.sDist s f g) else 0

/-! ### Definition 10: `s`-Trace, `s`-Meander, `s`-Path, and Closed `s`-Cycles -/

/-- **Definition 10(i)** (EPJ Data Science 9, Art. 16, Sec. 4.4 Def. 10(i)):
an open `s`-walk whose hyperedge indices are pairwise distinct. -/
@[expose]
def SWalk.IsSTrace [DecidableEq V] {H : Hypergraph V I} {s : ℕ} {f g : I}
    (w : H.SWalk s f g) : Prop :=
  w.nodes.Nodup

/-- **Definition 10(ii)** (EPJ Data Science 9, Art. 16, Sec. 4.4 Def. 10(ii)):
an `s`-trace whose consecutive intersections `I_1, ..., I_k` are pairwise distinct. -/
@[expose]
def SWalk.IsSMeander [DecidableEq V] {H : Hypergraph V I} {s : ℕ} {f g : I}
    (w : H.SWalk s f g) : Prop :=
  w.IsSTrace ∧ w.intersections.Nodup

/-- **Definition 10(iii)** (EPJ Data Science 9, Art. 16, Sec. 4.4 Def. 10(iii)):
an `s`-meander in which no consecutive intersection is a subset of another
(`I_x \ I_y ≠ ∅` for all `x ≠ y`). -/
@[expose]
def SWalk.IsSPath [DecidableEq V] {H : Hypergraph V I} {s : ℕ} {f g : I}
    (w : H.SWalk s f g) : Prop :=
  w.IsSMeander ∧ w.intersections.Pairwise (fun A B => ¬ A ⊆ B ∧ ¬ B ⊆ A)

/-- Closed `s`-trace (EPJ Data Science 9, Article 16 (2020)): endpoints coincide (`f = g`) and
only the terminal pair `{0, k}` is exempt from index distinctness. -/
@[expose]
def SWalk.IsClosedSTrace [DecidableEq V] {H : Hypergraph V I} {s : ℕ} {f g : I}
    (w : H.SWalk s f g) : Prop :=
  f = g ∧ w.nodes.dropLast.Nodup

/-- Closed `s`-meander (EPJ Data Science 9, Article 16 (2020)). -/
@[expose]
def SWalk.IsClosedSMeander [DecidableEq V] {H : Hypergraph V I} {s : ℕ} {f g : I}
    (w : H.SWalk s f g) : Prop :=
  w.IsClosedSTrace ∧ w.intersections.Nodup

/-- Closed `s`-path (`s`-cycle, EPJ Data Science 9, Article 16 (2020)). -/
@[expose]
def SWalk.IsSCycle [DecidableEq V] {H : Hypergraph V I} {s : ℕ} {f g : I}
    (w : H.SWalk s f g) : Prop :=
  w.IsClosedSMeander ∧ w.intersections.Pairwise (fun A B => ¬ A ⊆ B ∧ ¬ B ⊆ A)

/-! ### Definition 11: Unordered `s`-Wedges, `s`-Triangles, `s`-LCC, `s`-GCC, and Estrada Cycles -/

/-- Unordered `s`-wedge centered at `f` with unordered leaf pair `p = s(a, b)`
(EPJ Data Science 9, Article 16 (2020), repaired to unordered motif counting per Erratum E9):
`a, f, b` are pairwise distinct, `|e_a ∩ e_f| ≥ s`, `|e_f ∩ e_b| ≥ s`, and the two
intersections are incomparable (`¬ (e_a ∩ e_f ⊆ e_f ∩ e_b) ∧ ¬ (e_f ∩ e_b ⊆ e_a ∩ e_f)`). -/
@[expose]
def IsSWedgeAt [DecidableEq V] (H : Hypergraph V I) (s : ℕ) (f : I) (p : Sym2 I) : Prop :=
  Sym2.lift ⟨fun a b =>
    a ≠ f ∧ b ≠ f ∧ a ≠ b ∧
    s ≤ (H.edges a ∩ H.edges f).card ∧
    s ≤ (H.edges f ∩ H.edges b).card ∧
    ¬ (H.edges a ∩ H.edges f ⊆ H.edges f ∩ H.edges b) ∧
    ¬ (H.edges f ∩ H.edges b ⊆ H.edges a ∩ H.edges f), by
      intro a b
      apply propext
      constructor <;> rintro ⟨haf, hbf, hab, h1, h2, h3, h4⟩
      · refine ⟨hbf, haf, hab.symm, ?_, ?_, ?_, ?_⟩
        · simpa [Finset.inter_comm] using h2
        · simpa [Finset.inter_comm] using h1
        · simpa [Finset.inter_comm] using h4
        · simpa [Finset.inter_comm] using h3
      · refine ⟨hbf, haf, hab.symm, ?_, ?_, ?_, ?_⟩
        · simpa [Finset.inter_comm] using h2
        · simpa [Finset.inter_comm] using h1
        · simpa [Finset.inter_comm] using h4
        · simpa [Finset.inter_comm] using h3⟩ p

/-- Unordered `s`-triangle as a 3-element `Finset I` whose three pairwise intersections have size
at least `s` and are pairwise incomparable (EPJ Data Science 9, Art. 16, repaired to unordered
motif counting per Erratum E9). -/
@[expose]
def IsSTriangleSet [DecidableEq V] [DecidableEq I]
    (H : Hypergraph V I) (s : ℕ) (T : Finset I) : Prop :=
  ∃ a b c : I,
    T = {a, b, c} ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
    s ≤ (H.edges a ∩ H.edges b).card ∧
    s ≤ (H.edges b ∩ H.edges c).card ∧
    s ≤ (H.edges c ∩ H.edges a).card ∧
    ¬ (H.edges a ∩ H.edges b ⊆ H.edges b ∩ H.edges c) ∧
    ¬ (H.edges b ∩ H.edges c ⊆ H.edges a ∩ H.edges b) ∧
    ¬ (H.edges b ∩ H.edges c ⊆ H.edges c ∩ H.edges a) ∧
    ¬ (H.edges c ∩ H.edges a ⊆ H.edges b ∩ H.edges c) ∧
    ¬ (H.edges c ∩ H.edges a ⊆ H.edges a ∩ H.edges b) ∧
    ¬ (H.edges a ∩ H.edges b ⊆ H.edges c ∩ H.edges a)

/-- Number of unordered `s`-wedges centered at `f`. -/
@[expose]
def sWedgeCountAt [Fintype I] [DecidableEq V]
    (H : Hypergraph V I) (s : ℕ) (f : I) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : Sym2 I => H.IsSWedgeAt s f p).card

/-- Total number of unordered `s`-wedges in `H` (summed over centers `f`). -/
@[expose]
def sWedgeCount [Fintype I] [DecidableEq V]
    (H : Hypergraph V I) (s : ℕ) : ℕ :=
  ∑ f : I, H.sWedgeCountAt s f

/-- Number of unordered `s`-triangles containing `f`. -/
@[expose]
def sTriangleCountAt [Fintype I] [DecidableEq V] [DecidableEq I]
    (H : Hypergraph V I) (s : ℕ) (f : I) : ℕ := by
  classical
  exact (Finset.univ.filter fun T : Finset I => f ∈ T ∧ H.IsSTriangleSet s T).card

/-- Total number of unordered `s`-triangles in `H`. -/
@[expose]
def sTriangleCount [Fintype I] [DecidableEq V] [DecidableEq I]
    (H : Hypergraph V I) (s : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun T : Finset I => H.IsSTriangleSet s T).card

/-- **Definition 11(i)** (EPJ Data Science 9, Art. 16, Sec. 4.4 Def. 11(i)):
`s`-local clustering coefficient of `f` (`0` when `f` is not the center of any `s`-wedge). -/
@[expose]
def sLCC [Fintype I] [DecidableEq V] [DecidableEq I]
    (H : Hypergraph V I) (s : ℕ) (f : I) : ℝ :=
  if H.sWedgeCountAt s f = 0 then 0
  else (H.sTriangleCountAt s f : ℝ) / (H.sWedgeCountAt s f : ℝ)

/-- **Definition 11(ii)** (EPJ Data Science 9, Art. 16, Sec. 4.4 Def. 11(ii),
with explicit `0` fallback when total `s`-wedges is `0` per Erratum E9):
`s`-global clustering coefficient of `H`. -/
@[expose]
def sGCC [Fintype I] [DecidableEq V] [DecidableEq I]
    (H : Hypergraph V I) (s : ℕ) : ℝ :=
  if H.sWedgeCount s = 0 then 0
  else (3 * H.sTriangleCount s : ℝ) / (H.sWedgeCount s : ℝ)

/-- Mean `s`-local clustering coefficient over `E_s` (EPJ Data Science 9, Art. 16, Sec. 4.4;
`0` when `E_s` is empty). -/
@[expose]
def meanSLCC [Fintype I] [DecidableEq V] [DecidableEq I]
    (H : Hypergraph V I) (s : ℕ) : ℝ :=
  letI : DecidablePred (fun i : I => s ≤ (H.edges i).card) := inferInstance
  let n : ℕ := Fintype.card (H.EsType s)
  if n = 0 then 0
  else (n : ℝ)⁻¹ * ∑ f : H.EsType s, H.sLCC s f.val

/-- Estrada hypertriangle (EPJ Data Science 9, Article 16 (2020)): an alternating 6-cycle in the
bipartite incidence graph consisting of 3 distinct vertices `u₁, u₂, u₃` and 3 distinct
hyperedge indices `i₁, i₂, i₃` with `u₁ ∈ e_{i₁} ∩ e_{i₂}`, `u₂ ∈ e_{i₂} ∩ e_{i₃}`, and
`u₃ ∈ e_{i₃} ∩ e_{i₁}`. -/
@[expose]
def HasEstradaHypertriangle (H : Hypergraph V I) : Prop :=
  ∃ (u₁ u₂ u₃ : V) (i₁ i₂ i₃ : I),
    u₁ ≠ u₂ ∧ u₂ ≠ u₃ ∧ u₁ ≠ u₃ ∧
    i₁ ≠ i₂ ∧ i₂ ≠ i₃ ∧ i₁ ≠ i₃ ∧
    u₁ ∈ H.edges i₁ ∧ u₁ ∈ H.edges i₂ ∧
    u₂ ∈ H.edges i₂ ∧ u₂ ∈ H.edges i₃ ∧
    u₃ ∈ H.edges i₃ ∧ u₃ ∈ H.edges i₁

end Hypergraph

/-! ### Basic Evaluation Lemmas for `invENatDist` and `enatToENNReal` -/

lemma invENatDist_top : Hypergraph.invENatDist (⊤ : ℕ∞) = 0 := rfl

lemma invENatDist_one : Hypergraph.invENatDist (1 : ℕ∞) = 1 := by
  -- View `(1 : ℕ∞)` as the natural coercion `((1 : ℕ) : ℕ∞)` to match `invENatDist`.
  change Hypergraph.invENatDist ((1 : ℕ) : ℕ∞) = 1
  simp [Hypergraph.invENatDist]

lemma enatToENNReal_zero : Hypergraph.enatToENNReal (0 : ℕ∞) = 0 := by
  -- View `(0 : ℕ∞)` as the natural coercion `((0 : ℕ) : ℕ∞)` to match `enatToENNReal`.
  change Hypergraph.enatToENNReal ((0 : ℕ) : ℕ∞) = 0
  simp [Hypergraph.enatToENNReal]

lemma enatToENNReal_one : Hypergraph.enatToENNReal (1 : ℕ∞) = 1 := by
  -- View `(1 : ℕ∞)` as the natural coercion `((1 : ℕ) : ℕ∞)` to match `enatToENNReal`.
  change Hypergraph.enatToENNReal ((1 : ℕ) : ℕ∞) = 1
  simp [Hypergraph.enatToENNReal]

end Papers.epjds_s13688_020_00231_0
end
end
