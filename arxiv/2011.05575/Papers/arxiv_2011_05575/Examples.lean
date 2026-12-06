module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avraham N. Trahtman, "Some new Features and
   Algorithms for the Study of DFA", arXiv:2011.05575, https://arxiv.org/abs/2011.05575.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_05575.Stability
public import Papers.arxiv_2011_05575.RoadColoring
public import Papers.arxiv_2011_05575.MinimalSyncWord
public import Papers.arxiv_2011_05575.Visualization

/-!
# Input Format, Paper Examples, and Non-Vacuity Witnesses (Section 5)

This module formalizes the Section 5 Cayley-matrix and transition-semigroup input formats of
Trahtman (arXiv:2011.05575, `main.tex:393-536`), the two concrete automata from Section 5
(6-state complete Černý-extremal DFA and 5-state partial DFA), and unconditional non-degenerate
joint non-vacuity witnesses for every headline theorem in this formalization:

- **Theorem 1** (`theorem_1_road_coloring`): positive AGW witness (`example1Graph`, 6 states,
  `cycleGcd = 1`) and negative non-AGW witness (`bipartite4Graph`, 4 states, `cycleGcd = 2`).
- **Section 3.1 ($k$-synchronizing Road Coloring)** (`hasKSynchronizingColoring_iff`,
  `minimal_kSynchronizing_eq_cycleGcd`): `bipartite4Graph` admits a `2`-synchronizing coloring
  and no `1`-synchronizing coloring.
- **Theorem 2** (`theorem_2_stability_congruence`): 4-state non-synchronizing AGW coloring
  `nonSyncAGW4Coloring` whose stability congruence has strictly nontrivial quotient (`2` classes,
  strictly between `1` and `4`), lifting a synchronizing quotient recoloring to `nonSyncAGW4Graph`.
- **Section 2.1 Minimal Synchronizing Word BFS** (`minimalSyncWordBFS_spec_flts`): 3-state Černý
  automaton `cerny3FLTS` where `minimalSyncWordBFS` shortens a 6-letter synchronizing word to an
  optimal 4-letter synchronizing word.
- **Section 4 & Lemma 4.1 / Lemma 1** (`lemma_1_visualization_linear_complexity`,
  `twoLevelCircularLayout_injective`, `twoLevelCircularLayout_diffSCC_sqDist_gt`): verified on
  both `example1FLTS` (complete 6-state DFA) and `example2PartialDFA` (non-complete 5-state DFA).
- **Section 3.1 source-phrasing counterexamples** (`counterexample_literal_atLeastK_synchronizing`,
  `counterexample_nonStronglyConnected_cycleGcd_one`): verify why `"at least on k-element subset"`
  (`main.tex:270-272`) means at most `k`, and why strong connectivity (`main.tex:272-276`) is
  required for `minimal_kSynchronizing_eq_cycleGcd`.
-/

public section

namespace Papers.arxiv_2011_05575

open Cslib.WordRAM
open Cslib.Algorithms.Lean.DFS
open Cslib.Algorithms.WordRAM.DFS

/-! ### Section 5 Cayley matrix and transition-semigroup table (`main.tex:398-416, 527-534`) -/

/-- Rectangular `vertices × labels` Cayley transition matrix (`main.tex:398-416`), with `none`
representing an empty (`;`) cell in a non-complete automaton. -/
abbrev CayleyMatrix (n d : ℕ) := Fin n → Fin d → Option (Fin n)

/-- Interpret a `CayleyMatrix n d` as a `PartialDFA (Fin n) (Fin d)`. -/
def CayleyMatrix.toPartialDFA {n d : ℕ} (M : CayleyMatrix n d) : PartialDFA (Fin n) (Fin d) where
  step u a := M u a

/-- Interpret a flat token list (where `none` represents `;` and `some k` represents vertex `k`)
of length `n * d` as a `CayleyMatrix n d` (`main.tex:410-416`). -/
def parseCayleyTokens (n d : ℕ) (tokens : List (Option ℕ)) : Option (CayleyMatrix n d) :=
  if hlen : tokens.length = n * d then
    if hvalid : tokens.all (fun o => o.elim true (fun v => decide (v < n))) = true then
      some fun u a =>
        have hidx : u.val * d + a.val < tokens.length := by
          rw [hlen]
          have hu : u.val + 1 ≤ n := u.isLt
          have hmul : (u.val + 1) * d ≤ n * d := Nat.mul_le_mul_right d hu
          have hadd : u.val * d + d = (u.val + 1) * d := (Nat.succ_mul u.val d).symm
          omega
        match htok : tokens[u.val * d + a.val]'hidx with
        | none => none
        | some v =>
          have hv : v < n := by
            have hmem : some v ∈ tokens := by
              rw [← htok]
              exact List.getElem_mem hidx
            have hok := List.all_eq_true.mp hvalid (some v) hmem
            simpa using hok
          some ⟨v, hv⟩
    else
      none
  else
    none

/-- A transition (syntactic) semigroup right-action table (`elements × generators`,
`main.tex:527-534`) for a `PartialDFA (Fin n) (Fin d)`. -/
@[ext]
structure SemigroupTable (k d : ℕ) where
  /-- Right multiplication table: cell `(i, j)` gives the index of element `i` times
  generator `j`. -/
  mul : Fin k → Fin d → Fin k

/-- Specification that `tbl` accurately presents `M.transitionSemigroup` via a bijection `elem`. -/
def IsTransitionSemigroupTable {n d k : ℕ} (M : PartialDFA (Fin n) (Fin d))
    (tbl : SemigroupTable k d) : Prop :=
  ∃ elem : Fin k → (Fin n → Option (Fin n)),
    Function.Injective elem ∧
    (∀ f : Fin n → Option (Fin n), f ∈ M.transitionSemigroup ↔ ∃ i : Fin k, elem i = f) ∧
    (∀ (i : Fin k) (j : Fin d) (x : Fin n),
      elem (tbl.mul i j) x = (elem i x).bind fun y => M.step y j)

/-! ### Paper Example 1: 6-state complete DFA (`main.tex:412, 419-430, 446-484`) -/

/-- Transition function of Example 1 (`main.tex:419-430`): `a = 0`, `b = 1`. -/
def example1Tr (x : Fin 6) (a : Fin 2) : Fin 6 :=
  match x.val, a.val with
  | 0, 0 => 1 | 0, _ => 0
  | 1, 0 => 2 | 1, _ => 1
  | 2, 0 => 0 | 2, _ => 3
  | 3, 0 => 5 | 3, _ => 2
  | 4, 0 => 3 | 4, _ => 2
  | _, 0 => 4 | _, _ => 5

/-- Complete automaton (`Cslib.FLTS`) of Example 1 (`main.tex:419-430`). -/
def example1FLTS : Cslib.FLTS (Fin 6) (Fin 2) where
  tr := example1Tr

/-- Underlying 2-outregular multidigraph of Example 1 (`main.tex:419-430`). -/
def example1Graph : Multidigraph (Fin 6) (Fin 6 × Fin 2) where
  src e := e.1
  tgt e := example1Tr e.1 e.2

/-- Complete edge coloring of `example1Graph` reproducing `example1FLTS`. -/
def example1Coloring : example1Graph.CompleteColoring (Fin 2) where
  color e := e.2
  deterministic := by
    rintro ⟨x₁, a₁⟩ ⟨x₂, a₂⟩ hsrc hcol
    exact Prod.ext hsrc hcol
  complete x a := ⟨(x, a), rfl, rfl⟩

/-- The 25-letter synchronizing word `baabababaabbabaabaababaab` (`0 = a`, `1 = b`) of Example 1
(achieving the Černý bound `(6 - 1)² = 25`, mapping every state to state `2`). -/
def example1SyncWord : List (Fin 2) :=
  [1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1]

theorem example1_syncWord_valid : IsSynchronizingWord example1FLTS example1SyncWord := by
  refine (isSynchronizingWord_iff example1FLTS example1SyncWord).mpr
    ⟨by decide, 2, fun x => ?_⟩
  fin_cases x <;> rfl

private theorem prodGraph_hasConstantOutdegree {n d : ℕ} (tgt : Fin n × Fin d → Fin n) :
    ({ src := Prod.fst, tgt := tgt } : Multidigraph (Fin n) (Fin n × Fin d)).HasConstantOutdegree
      d := by
  rw [Multidigraph.hasConstantOutdegree_iff]
  intro x
  let e : { p : Fin n × Fin d // p.1 = x } ≃ Fin d :=
    { toFun := fun p => p.1.2
      invFun := fun a => ⟨(x, a), rfl⟩
      left_inv := fun ⟨⟨x', a⟩, hx⟩ => by subst hx; rfl
      right_inv := fun _ => rfl }
  simpa [Nat.card_fin] using Nat.card_congr e

theorem example1Graph_hasConstantOutdegree : example1Graph.HasConstantOutdegree 2 :=
  prodGraph_hasConstantOutdegree fun e => example1Tr e.1 e.2

theorem example1Graph_isStronglyConnected : example1Graph.IsStronglyConnected := by
  rw [example1Graph.isStronglyConnected_iff_reflTransGen]
  have h01 : example1Graph.toDigraph.Adj 0 1 :=
    (example1Graph.toDigraph_adj).mpr ⟨(0, 0), rfl, rfl⟩
  have h12 : example1Graph.toDigraph.Adj 1 2 :=
    (example1Graph.toDigraph_adj).mpr ⟨(1, 0), rfl, rfl⟩
  have h23 : example1Graph.toDigraph.Adj 2 3 :=
    (example1Graph.toDigraph_adj).mpr ⟨(2, 1), rfl, rfl⟩
  have h35 : example1Graph.toDigraph.Adj 3 5 :=
    (example1Graph.toDigraph_adj).mpr ⟨(3, 0), rfl, rfl⟩
  have h54 : example1Graph.toDigraph.Adj 5 4 :=
    (example1Graph.toDigraph_adj).mpr ⟨(5, 0), rfl, rfl⟩
  have h42 : example1Graph.toDigraph.Adj 4 2 :=
    (example1Graph.toDigraph_adj).mpr ⟨(4, 1), rfl, rfl⟩
  have h20 : example1Graph.toDigraph.Adj 2 0 :=
    (example1Graph.toDigraph_adj).mpr ⟨(2, 0), rfl, rfl⟩
  -- Every vertex lies on the closed walk `0 → 1 → 2 → 3 → 5 → 4 → 2 → 0`.
  have hreach_from_0 : ∀ y : Fin 6, Relation.ReflTransGen example1Graph.toDigraph.Adj 0 y := by
    intro y
    fin_cases y
    · exact .refl
    · exact Relation.ReflTransGen.single h01
    · exact (Relation.ReflTransGen.single h01).tail h12
    · exact ((Relation.ReflTransGen.single h01).tail h12).tail h23
    · exact ((((Relation.ReflTransGen.single h01).tail h12).tail h23).tail h35).tail h54
    · exact (((Relation.ReflTransGen.single h01).tail h12).tail h23).tail h35
  have hreach_to_0 : ∀ x : Fin 6, Relation.ReflTransGen example1Graph.toDigraph.Adj x 0 := by
    intro x
    fin_cases x
    · exact .refl
    · exact (Relation.ReflTransGen.single h12).tail h20
    · exact Relation.ReflTransGen.single h20
    · exact (((Relation.ReflTransGen.single h35).tail h54).tail h42).tail h20
    · exact (Relation.ReflTransGen.single h42).tail h20
    · exact ((Relation.ReflTransGen.single h54).tail h42).tail h20
  intro x y
  exact (hreach_to_0 x).trans (hreach_from_0 y)

theorem example1Graph_cycleGcd_eq_one : example1Graph.cycleGcd = 1 := by
  have hmem : 1 ∈ example1Graph.cycleLengths :=
    (example1Graph.mem_cycleLengths_iff 1).mpr
      ⟨Nat.one_pos, 0, .cons (0, 1) rfl rfl (.nil 0), rfl⟩
  exact Nat.eq_one_of_dvd_one (example1Graph.cycleGcd_dvd_of_mem_cycleLengths hmem)

/-- **Non-vacuity witness for Theorem 1 (positive case):** `example1Graph` is a 6-state AGW graph
admitting a synchronizing coloring (`example1Coloring`, synchronized by `example1SyncWord`). -/
theorem witness_theorem_1_positive :
    example1Graph.IsAGWGraph ∧ example1Graph.HasSynchronizingColoring := by
  have hagw : example1Graph.IsAGWGraph :=
    (example1Graph.isAGWGraph_iff).mpr
      ⟨inferInstance, inferInstance, example1Graph_isStronglyConnected,
        ⟨2, example1Graph_hasConstantOutdegree⟩,
        example1Graph_cycleGcd_eq_one⟩
  exact ⟨hagw,
    (theorem_1_road_coloring example1Graph_isStronglyConnected
      ⟨2, example1Graph_hasConstantOutdegree⟩).mpr example1Graph_cycleGcd_eq_one⟩

/-! ### Paper Example 2: 5-state non-complete (partial) DFA (`main.tex:431-441, 487-524`) -/

/-- Partial DFA of Example 2 (`main.tex:431-441`): state `2` has no `a`-transition and state `3`
has no outgoing transitions. -/
def example2PartialDFA : PartialDFA (Fin 5) (Fin 2) where
  step x a :=
    match x.val, a.val with
    | 0, 0 => some 1 | 0, _ => some 0
    | 1, 0 => some 2 | 1, _ => some 1
    | 2, 0 => none   | 2, _ => some 3
    | 3, _ => none
    | _, 0 => some 3 | _, _ => some 2

/-- Example 2 has no careful synchronizing word because state `3` has no outgoing transitions. -/
theorem example2_not_synchronizing :
    ¬ ∃ s : List (Fin 2), example2PartialDFA.IsSynchronizingWord s := by
  rintro ⟨s, hs⟩
  obtain ⟨hs_ne, q, hq⟩ := (example2PartialDFA.isSynchronizingWord_iff s).mp hs
  cases s with
  | nil => exact hs_ne rfl
  | cons a s' =>
    have h3 := hq 3
    simp only [PartialDFA.evalFrom_cons] at h3
    have hnone : example2PartialDFA.step 3 a = none := by
      fin_cases a <;> rfl
    rw [hnone] at h3
    simp at h3

/-- **Non-vacuity witness for Lemma 1 and Section 4 visualization (`main.tex:385-391`):**
both Example 1 (complete 6-state DFA) and Example 2 (partial 5-state DFA, with distinct SCCs)
are accepted by `visualizationProgram` in linear Word-RAM time and space, and receive injective
two-level circular layouts where inter-SCC pairs are strictly farther apart than intra-SCC pairs. -/
theorem witness_lemma_1_examples :
    (∃ t m v,
      Runs 12 visualizationProgram (.init (fltsToDFSGraph example1FLTS).encodeCSR) t m ∧
      step 12 visualizationProgram t = .halt v ∧
      outputList t.data.mem v = visualizationWords (fltsToDFSGraph example1FLTS) ∧
      m + 1 ≤ visTimeBound (fltsToDFSGraph example1FLTS)) ∧
    (∃ t m v,
      Runs 12 visualizationProgram (.init example2PartialDFA.toDFSGraph.encodeCSR) t m ∧
      step 12 visualizationProgram t = .halt v ∧
      outputList t.data.mem v = visualizationWords example2PartialDFA.toDFSGraph ∧
      m + 1 ≤ visTimeBound example2PartialDFA.toDFSGraph) ∧
    Function.Injective (twoLevelCircularLayout example2PartialDFA.toDFSGraph) ∧
    36 < sqDist2D (twoLevelCircularLayout example2PartialDFA.toDFSGraph (0 : Fin 5))
      (twoLevelCircularLayout example2PartialDFA.toDFSGraph (3 : Fin 5)) := by
  have hfit1 : Fits 12 (visWordBound (fltsToDFSGraph example1FLTS)) := by
    have hm : (fltsToDFSGraph example1FLTS).m = 12 := by
      simpa using fltsToDFSGraph_m example1FLTS
    have hle := visWordBound_le_of_nm (fltsToDFSGraph example1FLTS) (N := 6) (M := 12)
      le_rfl (le_of_eq hm)
    exact lt_of_le_of_lt hle (by decide)
  have hfit2 : Fits 12 (visWordBound example2PartialDFA.toDFSGraph) := by
    have hm : example2PartialDFA.toDFSGraph.m ≤ 10 := by
      simpa using example2PartialDFA.toDFSGraph_m_le
    have hle := visWordBound_le_of_nm example2PartialDFA.toDFSGraph (N := 5) (M := 10) le_rfl hm
    exact lt_of_le_of_lt hle (by decide)
  obtain ⟨t₁, m₁, v₁, hr₁, hh₁, ho₁, hm₁, -, -⟩ :=
    lemma_1_visualization_linear_complexity.2 (fltsToDFSGraph example1FLTS) 12 hfit1
  obtain ⟨t₂, m₂, v₂, hr₂, hh₂, ho₂, hm₂, -, -⟩ :=
    lemma_1_visualization_linear_complexity.2 example2PartialDFA.toDFSGraph 12 hfit2
  have hnot_scc :
      ¬ StronglyConnected example2PartialDFA.toDFSGraph.adj (0 : Fin 5) (3 : Fin 5) := by
    intro hsc
    have hreach : Relation.ReflTransGen (Edge example2PartialDFA.toDFSGraph.adj)
        (3 : Fin 5) (0 : Fin 5) := hsc.2
    cases hreach using Relation.ReflTransGen.head_induction_on with
    | head hstep _ =>
      have hmem : _ ∈ ([] : List (Fin 5)) := hstep
      exact List.not_mem_nil hmem
  exact ⟨⟨t₁, m₁, v₁, hr₁, hh₁, ho₁, hm₁⟩, ⟨t₂, m₂, v₂, hr₂, hh₂, ho₂, hm₂⟩,
    twoLevelCircularLayout_injective _,
    twoLevelCircularLayout_diffSCC_sqDist_gt _ hnot_scc⟩

/-! ### Non-vacuity witness for Theorem 1 (negative) & Section 3.1 ($k$-synchronizing coloring) -/

/-- 4-vertex bipartite 2-outregular strongly connected graph on `Fin 4` with `cycleGcd = 2`. -/
def bipartite4Graph : Multidigraph (Fin 4) (Fin 4 × Fin 2) where
  src e := e.1
  tgt e :=
    match e.1.val, e.2.val with
    | 0, 0 => 1 | 0, _ => 3
    | 1, 0 => 2 | 1, _ => 0
    | 2, 0 => 3 | 2, _ => 1
    | _, 0 => 0 | _, _ => 2

theorem bipartite4Graph_hasConstantOutdegree : bipartite4Graph.HasConstantOutdegree 2 :=
  prodGraph_hasConstantOutdegree bipartite4Graph.tgt

theorem bipartite4Graph_isStronglyConnected : bipartite4Graph.IsStronglyConnected := by
  rw [bipartite4Graph.isStronglyConnected_iff_reflTransGen]
  have h01 : bipartite4Graph.toDigraph.Adj 0 1 :=
    (bipartite4Graph.toDigraph_adj).mpr ⟨(0, 0), rfl, rfl⟩
  have h12 : bipartite4Graph.toDigraph.Adj 1 2 :=
    (bipartite4Graph.toDigraph_adj).mpr ⟨(1, 0), rfl, rfl⟩
  have h23 : bipartite4Graph.toDigraph.Adj 2 3 :=
    (bipartite4Graph.toDigraph_adj).mpr ⟨(2, 0), rfl, rfl⟩
  have h30 : bipartite4Graph.toDigraph.Adj 3 0 :=
    (bipartite4Graph.toDigraph_adj).mpr ⟨(3, 0), rfl, rfl⟩
  have hfrom0 : ∀ y : Fin 4, Relation.ReflTransGen bipartite4Graph.toDigraph.Adj 0 y := by
    intro y; fin_cases y
    · exact .refl
    · exact Relation.ReflTransGen.single h01
    · exact (Relation.ReflTransGen.single h01).tail h12
    · exact ((Relation.ReflTransGen.single h01).tail h12).tail h23
  have hto0 : ∀ x : Fin 4, Relation.ReflTransGen bipartite4Graph.toDigraph.Adj x 0 := by
    intro x; fin_cases x
    · exact .refl
    · exact ((Relation.ReflTransGen.single h12).tail h23).tail h30
    · exact (Relation.ReflTransGen.single h23).tail h30
    · exact Relation.ReflTransGen.single h30
  intro x y
  exact (hto0 x).trans (hfrom0 y)

theorem bipartite4Graph_cycleGcd_eq_two : bipartite4Graph.cycleGcd = 2 := by
  have hedge_par : ∀ e : Fin 4 × Fin 2,
      (bipartite4Graph.tgt e).val % 2 = ((bipartite4Graph.src e).val + 1) % 2 := by
    rintro ⟨x, a⟩
    fin_cases x <;> fin_cases a <;> decide
  have hwalk_par : ∀ {x y : Fin 4} (p : bipartite4Graph.Walk x y),
      y.val % 2 = (x.val + p.length) % 2 := by
    intro x y p
    induction p with
    | nil x => simp
    | cons e hsrc htgt q ih =>
      have h1 := hedge_par e
      rw [hsrc, htgt] at h1
      simp only [Multidigraph.Walk.length_cons]
      omega
  have hdvd1 : 2 ∣ bipartite4Graph.cycleGcd := by
    rw [bipartite4Graph.dvd_cycleGcd_iff]
    intro n hn
    obtain ⟨_, x, p, hlen⟩ := (bipartite4Graph.mem_cycleLengths_iff n).mp hn
    have h1 := hwalk_par p
    rw [hlen] at h1
    omega
  have hmem2 : 2 ∈ bipartite4Graph.cycleLengths :=
    (bipartite4Graph.mem_cycleLengths_iff 2).mpr
      ⟨by omega, 0, .cons (0, 0) rfl rfl (.cons (1, 1) rfl rfl (.nil 0)), rfl⟩
  have hdvd2 : bipartite4Graph.cycleGcd ∣ 2 :=
    bipartite4Graph.cycleGcd_dvd_of_mem_cycleLengths hmem2
  exact Nat.dvd_antisymm hdvd2 hdvd1

/-- **Non-vacuity witness for Theorem 1 (negative case) and Section 3.1 ($k$-synchronizing Road
Coloring):** `bipartite4Graph` has `cycleGcd = 2`, so it admits no synchronizing coloring, admits
a `2`-synchronizing coloring, and does not admit a `1`-synchronizing coloring. -/
theorem witness_kSynchronizing_bipartite4 :
    ¬ bipartite4Graph.HasSynchronizingColoring ∧
    bipartite4Graph.HasKSynchronizingColoring 2 ∧
    ¬ bipartite4Graph.HasKSynchronizingColoring 1 := by
  have h1 := theorem_1_road_coloring bipartite4Graph_isStronglyConnected
    ⟨2, bipartite4Graph_hasConstantOutdegree⟩
  have h2 := hasKSynchronizingColoring_iff bipartite4Graph_isStronglyConnected
    bipartite4Graph_hasConstantOutdegree (by omega) 2
  have h3 := hasKSynchronizingColoring_iff bipartite4Graph_isStronglyConnected
    bipartite4Graph_hasConstantOutdegree (by omega) 1
  rw [bipartite4Graph_cycleGcd_eq_two] at h1 h2 h3
  exact ⟨by simpa using h1, h2.mpr le_rfl, by simpa using h3⟩

/-! ### Non-vacuity witness for Theorem 2 (Stability congruence & quotient lift) -/

/-- Transition function of a 4-state non-synchronizing AGW coloring whose stability congruence
collapses `{1, 2, 3}` while keeping `0` separate. -/
def nonSyncAGW4Tr (x : Fin 4) (a : Fin 2) : Fin 4 :=
  match x.val, a.val with
  | 0, 0 => 0 | 0, _ => 1
  | 1, 0 => 2 | 1, _ => 0
  | 2, 0 => 3 | 2, _ => 0
  | _, 0 => 2 | _, _ => 0

/-- Underlying 2-outregular AGW multigraph for the Theorem 2 witness. -/
def nonSyncAGW4Graph : Multidigraph (Fin 4) (Fin 4 × Fin 2) where
  src e := e.1
  tgt e := nonSyncAGW4Tr e.1 e.2

/-- Non-synchronizing complete coloring of `nonSyncAGW4Graph`. -/
def nonSyncAGW4Coloring : nonSyncAGW4Graph.CompleteColoring (Fin 2) where
  color e := e.2
  deterministic := by
    rintro ⟨x₁, a₁⟩ ⟨x₂, a₂⟩ hsrc hcol
    exact Prod.ext hsrc hcol
  complete x a := ⟨(x, a), rfl, rfl⟩

private theorem nonSyncAGW4Coloring_toFLTS_tr (x : Fin 4) (a : Fin 2) :
    nonSyncAGW4Coloring.toFLTS.tr x a = nonSyncAGW4Tr x a :=
  nonSyncAGW4Coloring.toFLTS_tr_eq_tgt (e := (x, a)) rfl rfl

theorem nonSyncAGW4Graph_isAGWGraph : nonSyncAGW4Graph.IsAGWGraph := by
  have hSC : nonSyncAGW4Graph.IsStronglyConnected := by
    rw [nonSyncAGW4Graph.isStronglyConnected_iff_reflTransGen]
    have h01 : nonSyncAGW4Graph.toDigraph.Adj 0 1 :=
      (nonSyncAGW4Graph.toDigraph_adj).mpr ⟨(0, 1), rfl, rfl⟩
    have h12 : nonSyncAGW4Graph.toDigraph.Adj 1 2 :=
      (nonSyncAGW4Graph.toDigraph_adj).mpr ⟨(1, 0), rfl, rfl⟩
    have h23 : nonSyncAGW4Graph.toDigraph.Adj 2 3 :=
      (nonSyncAGW4Graph.toDigraph_adj).mpr ⟨(2, 0), rfl, rfl⟩
    have h30 : nonSyncAGW4Graph.toDigraph.Adj 3 0 :=
      (nonSyncAGW4Graph.toDigraph_adj).mpr ⟨(3, 1), rfl, rfl⟩
    have hfrom0 : ∀ y : Fin 4, Relation.ReflTransGen nonSyncAGW4Graph.toDigraph.Adj 0 y := by
      intro y; fin_cases y
      · exact .refl
      · exact Relation.ReflTransGen.single h01
      · exact (Relation.ReflTransGen.single h01).tail h12
      · exact ((Relation.ReflTransGen.single h01).tail h12).tail h23
    have hto0 : ∀ x : Fin 4, Relation.ReflTransGen nonSyncAGW4Graph.toDigraph.Adj x 0 := by
      intro x; fin_cases x
      · exact .refl
      · exact ((Relation.ReflTransGen.single h12).tail h23).tail h30
      · exact (Relation.ReflTransGen.single h23).tail h30
      · exact Relation.ReflTransGen.single h30
    intro x y
    exact (hto0 x).trans (hfrom0 y)
  have hd : nonSyncAGW4Graph.HasConstantOutdegree 2 :=
    prodGraph_hasConstantOutdegree nonSyncAGW4Graph.tgt
  have hgcd : nonSyncAGW4Graph.cycleGcd = 1 :=
    Nat.eq_one_of_dvd_one (nonSyncAGW4Graph.cycleGcd_dvd_of_mem_cycleLengths
      ((nonSyncAGW4Graph.mem_cycleLengths_iff 1).mpr
        ⟨Nat.one_pos, 0, .cons (0, 0) rfl rfl (.nil 0), rfl⟩))
  exact (nonSyncAGW4Graph.isAGWGraph_iff).mpr
    ⟨inferInstance, inferInstance, hSC, ⟨2, hd⟩, hgcd⟩

/-- **Non-vacuity witness for Theorem 2 (`theorem_2_stability_congruence`):**
`nonSyncAGW4Coloring` is a non-synchronizing coloring of a 4-state AGW graph whose stability
congruence `ρ` is genuinely nontrivial (`ρ 1 3` with `1 ≠ 3`, while `¬ ρ 0 1`), whose quotient is
AGW, and whose synchronizing quotient recoloring lifts to a synchronizing coloring of
`nonSyncAGW4Graph`. -/
theorem witness_theorem_2_nontrivial :
    stabilityClosure nonSyncAGW4Coloring.toFLTS 1 3 ∧
    ¬ stabilityClosure nonSyncAGW4Coloring.toFLTS 0 1 ∧
    ¬ nonSyncAGW4Coloring.IsSynchronizing ∧
    (quotientMultidigraph nonSyncAGW4Coloring.toFLTS
      (isCongruence_stabilityClosure nonSyncAGW4Coloring.toFLTS)).IsAGWGraph ∧
    nonSyncAGW4Graph.HasSynchronizingColoring := by
  have h13 : stabilityClosure nonSyncAGW4Coloring.toFLTS 1 3 := by
    rw [stabilityClosure_iff_stablePair, stablePair_iff]
    intro u
    cases u with
    | nil =>
      refine ⟨[0], ?_⟩
      change nonSyncAGW4Coloring.toFLTS.tr 1 0 = nonSyncAGW4Coloring.toFLTS.tr 3 0
      rw [nonSyncAGW4Coloring_toFLTS_tr, nonSyncAGW4Coloring_toFLTS_tr]; rfl
    | cons a u' =>
      refine ⟨[], ?_⟩
      simp only [List.append_nil]
      change nonSyncAGW4Coloring.toFLTS.mtr (nonSyncAGW4Coloring.toFLTS.tr 1 a) u' =
        nonSyncAGW4Coloring.toFLTS.mtr (nonSyncAGW4Coloring.toFLTS.tr 3 a) u'
      rw [nonSyncAGW4Coloring_toFLTS_tr, nonSyncAGW4Coloring_toFLTS_tr]
      fin_cases a <;> rfl
  -- Invariant 2-partition `{0}` vs `{1, 2, 3}`: letter `0` preserves class, letter `1` flips class.
  have hpart_step : ∀ (x : Fin 4) (a : Fin 2),
      decide (nonSyncAGW4Coloring.toFLTS.tr x a = 0) =
        if a = 0 then decide (x = 0) else !decide (x = 0) := by
    intro x a
    rw [nonSyncAGW4Coloring_toFLTS_tr]
    fin_cases x <;> fin_cases a <;> rfl
  have hpart_word : ∀ (w : List (Fin 2)),
      decide (nonSyncAGW4Coloring.toFLTS.mtr 0 w = 0) ≠
        decide (nonSyncAGW4Coloring.toFLTS.mtr 1 w = 0) := by
    intro w
    have hgen : ∀ (x y : Fin 4), decide (x = 0) ≠ decide (y = 0) →
        decide (nonSyncAGW4Coloring.toFLTS.mtr x w = 0) ≠
          decide (nonSyncAGW4Coloring.toFLTS.mtr y w = 0) := by
      induction w with
      | nil => intro x y h; exact h
      | cons a w ih =>
        intro x y h
        apply ih
        rw [hpart_step x a, hpart_step y a]
        split_ifs
        · exact h
        · intro heq; exact h (Bool.not_inj heq)
    exact hgen 0 1 (by decide)
  have hnot01 : ¬ stabilityClosure nonSyncAGW4Coloring.toFLTS 0 1 := by
    rw [stabilityClosure_iff_stablePair, stablePair_iff]
    intro h
    obtain ⟨v, hv⟩ := h []
    simp only [List.nil_append] at hv
    exact hpart_word v (congrArg (fun z => decide (z = 0)) hv)
  have hnot_sync : ¬ nonSyncAGW4Coloring.IsSynchronizing := by
    intro hs
    obtain ⟨w, hw⟩ := (nonSyncAGW4Coloring.isSynchronizing_iff).mp hs
    obtain ⟨_, q, hq⟩ := (isSynchronizingWord_iff _ w).mp hw
    have h01 : nonSyncAGW4Coloring.toFLTS.mtr 0 w = nonSyncAGW4Coloring.toFLTS.mtr 1 w :=
      (hq 0).trans (hq 1).symm
    exact hpart_word w (congrArg (fun z => decide (z = 0)) h01)
  obtain ⟨_, hagw_Q, hlift⟩ :=
    theorem_2_stability_congruence nonSyncAGW4Graph_isAGWGraph nonSyncAGW4Coloring
  have hSC_Q := (Multidigraph.isAGWGraph_iff _).mp hagw_Q
  have hsync_Q : (quotientMultidigraph nonSyncAGW4Coloring.toFLTS
      (isCongruence_stabilityClosure nonSyncAGW4Coloring.toFLTS)).HasSynchronizingColoring :=
    (theorem_1_road_coloring hSC_Q.2.2.1 hSC_Q.2.2.2.1).mpr hSC_Q.2.2.2.2
  exact ⟨h13, hnot01, hnot_sync, hagw_Q, hlift hsync_Q⟩

/-! ### Non-vacuity witness for Section 2.1 (`minimalSyncWordBFS_spec_flts`) -/

/-- The 3-state Černý automaton (`0: a↦1, b↦0; 1: a↦2, b↦1; 2: a↦0, b↦0`), whose shortest
synchronizing word `baab` has length `4 = (3 - 1)²`. -/
def cerny3FLTS : Cslib.FLTS (Fin 3) (Fin 2) where
  tr x a :=
    match x.val, a.val with
    | 0, 0 => 1 | 0, _ => 0
    | 1, 0 => 2 | 1, _ => 1
    | _, 0 => 0 | _, _ => 0

/-- **Non-vacuity witness for Section 2.1 (`minimalSyncWordBFS_spec_flts`):**
Given the non-minimal 6-letter synchronizing word `baabaa` of `cerny3FLTS`, `minimalSyncWordBFS`
returns a synchronizing word `u` of exact optimal length `4`. -/
theorem witness_minimalSyncWordBFS_cerny3 :
    ∃ u : List (Fin 2),
      minimalSyncWordBFS (PartialDFA.ofFLTS cerny3FLTS) [0, 1] [1, 0, 0, 1, 0, 0] = some u ∧
      IsSynchronizingWord cerny3FLTS u ∧
      u.length = 4 := by
  have hs_init : IsSynchronizingWord cerny3FLTS [1, 0, 0, 1, 0, 0] := by
    refine (isSynchronizingWord_iff cerny3FLTS _).mpr ⟨by decide, 2, fun x => ?_⟩
    fin_cases x <;> rfl
  have hs_opt : IsSynchronizingWord cerny3FLTS [1, 0, 0, 1] := by
    refine (isSynchronizingWord_iff cerny3FLTS _).mpr ⟨by decide, 0, fun x => ?_⟩
    fin_cases x <;> rfl
  have hα : ∀ a : Fin 2, a ∈ ([0, 1] : List (Fin 2)) := fun a => by fin_cases a <;> decide
  obtain ⟨u, hres, hu_sync, hu_min⟩ :=
    minimalSyncWordBFS_spec_flts cerny3FLTS [0, 1] hα hs_init
  have hle4 : u.length ≤ 4 := hu_min [1, 0, 0, 1] hs_opt
  -- Exhaustively verify no nonempty word of length `≤ 3` synchronizes `cerny3FLTS`.
  have hge4 : 4 ≤ u.length := by
    by_contra hlt
    obtain ⟨hu_ne, q, hq⟩ := (isSynchronizingWord_iff cerny3FLTS u).mp hu_sync
    have h01 : cerny3FLTS.mtr 0 u = cerny3FLTS.mtr 1 u := (hq 0).trans (hq 1).symm
    have h02 : cerny3FLTS.mtr 0 u = cerny3FLTS.mtr 2 u := (hq 0).trans (hq 2).symm
    match u with
    | [] => exact hu_ne rfl
    | [a] =>
      fin_cases a <;> exact absurd h01 (by decide)
    | [a, b] =>
      fin_cases a <;> fin_cases b <;> exact absurd h01 (by decide)
    | [a, b, c] =>
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        (first | exact absurd h01 (by decide) | exact absurd h02 (by decide))
    | _ :: _ :: _ :: _ :: _ =>
      simp at hlt
  exact ⟨u, hres, hu_sync, le_antisymm hle4 hge4⟩

/-! ### Section 3.1 counterexamples (`main.tex:270-287`) -/

/-- Canonical complete `Fin 2` coloring of `bipartite4Graph`. -/
def bipartite4Coloring : bipartite4Graph.CompleteColoring (Fin 2) where
  color e := e.2
  deterministic := by
    rintro ⟨x₁, a₁⟩ ⟨x₂, a₂⟩ hsrc hcol
    exact Prod.ext hsrc hcol
  complete x a := ⟨(x, a), rfl, rfl⟩

/-- Counterexample showing why `main.tex:270-272` (`"at least on k-element subset"`) must mean at
most `k`: on `bipartite4Graph` (`IsStronglyConnected`, `HasConstantOutdegree 2`, `cycleGcd = 2`),
every nonempty word maps `Fin 4` onto a subset of size at least `1` (indeed at least `2`), so
under a literal lower-bound reading `1 ≤ (graphImage c.toFLTS s).ncard`, `k = 1` would already be
satisfied even though `cycleGcd = 2` (`main.tex:284-286`). -/
theorem counterexample_literal_atLeastK_synchronizing :
    bipartite4Graph.IsStronglyConnected ∧
    bipartite4Graph.HasConstantOutdegree 2 ∧
    bipartite4Graph.cycleGcd = 2 ∧
    ∀ s : List (Fin 2), s ≠ [] → 1 ≤ (graphImage bipartite4Coloring.toFLTS s).ncard := by
  refine ⟨bipartite4Graph_isStronglyConnected, bipartite4Graph_hasConstantOutdegree,
    bipartite4Graph_cycleGcd_eq_two, fun s _ => ?_⟩
  have hge2 := cycleGcd_le_graphImage_ncard bipartite4Graph_isStronglyConnected
    (by rw [bipartite4Graph_cycleGcd_eq_two]; omega) bipartite4Coloring s
  rw [bipartite4Graph_cycleGcd_eq_two] at hge2
  omega

/-- Disconnected 2-vertex graph where each vertex has a single self-loop (`outdegree = 1`,
`cycleGcd = 1`). -/
def disconnectedLoop2Graph : Multidigraph (Fin 2) (Fin 2) where
  src e := e
  tgt e := e

/-- Counterexample showing why Section 3.1 (`main.tex:284-286`) requires strong connectivity
(`main.tex:272-276`): `disconnectedLoop2Graph` has constant outdegree `1` and `cycleGcd = 1`, yet
admits no synchronizing (`1`-synchronizing) coloring. -/
theorem counterexample_nonStronglyConnected_cycleGcd_one :
    disconnectedLoop2Graph.HasConstantOutdegree 1 ∧
    disconnectedLoop2Graph.cycleGcd = 1 ∧
    ¬ disconnectedLoop2Graph.HasSynchronizingColoring ∧
    ¬ disconnectedLoop2Graph.HasKSynchronizingColoring 1 := by
  have hd : disconnectedLoop2Graph.HasConstantOutdegree 1 := by
    rw [Multidigraph.hasConstantOutdegree_iff]
    intro v
    have heq : {e : Fin 2 // disconnectedLoop2Graph.src e = v} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨v, rfl⟩
        left_inv := fun ⟨e, he⟩ => Subtype.ext he.symm
        right_inv := fun () => rfl }
    rw [Nat.card_congr heq, Nat.card_unique]
  have hgcd : disconnectedLoop2Graph.cycleGcd = 1 := by
    have hmem1 : 1 ∈ disconnectedLoop2Graph.cycleLengths :=
      (disconnectedLoop2Graph.mem_cycleLengths_iff 1).mpr
        ⟨Nat.one_pos, 0, .single (0 : Fin 2), rfl⟩
    have hdvd : disconnectedLoop2Graph.cycleGcd ∣ 1 :=
      disconnectedLoop2Graph.cycleGcd_dvd_of_mem_cycleLengths hmem1
    exact Nat.dvd_one.mp hdvd
  have hfix : ∀ {d : ℕ} (c : disconnectedLoop2Graph.CompleteColoring (Fin d))
      (x : Fin 2) (s : List (Fin d)), c.toFLTS.mtr x s = x := by
    intro d c x s
    induction s generalizing x with
    | nil => rfl
    | cons a t ih =>
      have htr : c.toFLTS.tr x a = x := by
        have hsrc : disconnectedLoop2Graph.src (c.edgeOf x a) = x := c.src_edgeOf x a
        exact (c.toFLTS_tr_eq_tgt hsrc (c.color_edgeOf x a)).trans hsrc
      change c.toFLTS.mtr (c.toFLTS.tr x a) t = x
      rw [htr]
      exact ih x
  have hnosync : ¬ disconnectedLoop2Graph.HasSynchronizingColoring := by
    rw [Multidigraph.hasSynchronizingColoring_iff]
    rintro ⟨d, c, hc⟩
    rw [Multidigraph.CompleteColoring.isSynchronizing_iff] at hc
    obtain ⟨s, hs⟩ := hc
    rw [isSynchronizingWord_iff] at hs
    obtain ⟨_, q, hq⟩ := hs
    have h0 := (hq 0).symm.trans (hfix c 0 s)
    have h1 := (hq 1).symm.trans (hfix c 1 s)
    have h01 : (0 : Fin 2) = 1 := h0.symm.trans h1
    exact absurd h01 (by decide)
  have hnok1 : ¬ disconnectedLoop2Graph.HasKSynchronizingColoring 1 := by
    rw [Multidigraph.hasKSynchronizingColoring_iff]
    rintro ⟨d, c, hc⟩
    rw [Multidigraph.CompleteColoring.isKSynchronizing_iff] at hc
    obtain ⟨s, hs⟩ := hc
    obtain ⟨hs_ne, q, hq⟩ := (isSynchronizingWord_iff _ _).mp
      ((isKSynchronizingWord_one_iff c.toFLTS s).mp hs)
    exact hnosync ((Multidigraph.hasSynchronizingColoring_iff _).mpr
      ⟨d, c, (Multidigraph.CompleteColoring.isSynchronizing_iff _).mpr
        ⟨s, (isSynchronizingWord_iff _ _).mpr ⟨hs_ne, q, hq⟩⟩⟩)
  exact ⟨hd, hgcd, hnosync, hnok1⟩

end Papers.arxiv_2011_05575
