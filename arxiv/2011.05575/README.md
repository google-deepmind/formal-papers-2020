# Some new Features and Algorithms for the Study of DFA

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Avraham N. Trahtman, *"Some new Features and Algorithms for the Study of
DFA"* (`arXiv:2011.05575`). All results are proved unconditionally under standard Lean axioms with
zero `sorry`s.

## Source & Attribution

- **Title**: *Some new Features and Algorithms for the Study of DFA*
- **Author(s)**: Avraham N. Trahtman
- **Copyright**: Copyright © 2020 Avraham N. Trahtman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.05575 (`arXiv:2011.05575v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

This formalization builds directly on canonical upstream types and verified libraries:

- `Cslib.Foundations.Semantics.FLTS.Basic` (`Cslib.FLTS`, `Cslib.FLTS.mtr`): deterministic
  automata and word actions.
- `Mathlib.Computability.DFA` (`DFA`): canonical DFA equivalence (`CompleteColoring.toDFA`).
- `CslibFrontier.Foundations.Combinatorics.Multidigraph.Basic` (`Cslib.Multidigraph`): multidigraph
  reachability bridge (`Multidigraph.toDigraph`).
- `CslibFrontier.Foundations.Combinatorics.FunctionalGraph` (`transientDepth`, `cycleLength`,
  `orbit_prefix_injective`, `exists_first_visit`): functional-graph combinatorics for the road
  coloring proof.
- `CslibFrontier.Algorithms.Lean.DFS.SCC` (`sccs`, `isSCCCondensation_sccs`, `indexComponents`):
  Kosaraju strongly connected components specification.
- `CslibFrontier.Algorithms.WordRAM.DFS.Programs` (`Graph`, `encodeCSR`, `sccIndexCode`,
  `sccIndexCode_spec`) and `CslibFrontier.Computability.WordRAM.{ListOutput,Footprint}`
  (`ComputesListInTime`, `Runs.exists_footprints`): linear-time and linear-space Word-RAM execution
  for Lemma 1.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2011_05575.Defs` | Multidigraphs, strong connectivity, constant outdegree, cycle-length gcd, AGW graphs, complete colorings, synchronizing and $k$-synchronizing words, stability, congruences, quotients, and partial DFAs. |
| `Papers.arxiv_2011_05575.Stability` | Stability congruence, cyclic partition lower bound `G.cycleGcd ≤ |Γ s|`, quotient AGW preservation, recoloring lift, **Theorem 2**, and unique-maximal-root stable-pair existence. |
| `Papers.arxiv_2011_05575.FunctionalFlips` | Functional-graph flip lemmas supporting the road coloring proof. |
| `Papers.arxiv_2011_05575.RoadColoring` | **Theorem 1** (Road Coloring Theorem) and Section 3.1 **$k$-synchronizing Road Coloring Theorem**. |
| `Papers.arxiv_2011_05575.MinimalSyncWord` | Section 2.1 subset-pruning BFS algorithm for minimal-length synchronizing words on complete and partial DFAs, with soundness, minimality, and complexity bounds. |
| `Papers.arxiv_2011_05575.VisualizationLayout` | Section 4 discrete and 2D Euclidean two-level circular SCC layout specification and geometric separation theorems. |
| `Papers.arxiv_2011_05575.VisualizationLoops` | Word-RAM loop subroutines and invariants for Section 4. |
| `Papers.arxiv_2011_05575.Visualization` | Standard-basis Word-RAM program (`visualizationProgram`) and **Lemma 4.1** / Lemma 1 (linear time and space). |
| `Papers.arxiv_2011_05575.Examples` | Section 5 Cayley-matrix and semigroup-table formats, Examples 1 and 2, non-degenerate joint non-vacuity witnesses, and Section 3.1 counterexamples. |

## Correspondence with Source Paper

| Source item (`main.tex`) | Lean declaration (`namespace Papers.arxiv_2011_05575`) |
| :--- | :--- |
| Section 1 — Preliminary definitions (`main.tex:108-155`) | `Multidigraph`, `Multidigraph.IsStronglyConnected`, `Multidigraph.HasConstantOutdegree`, `Multidigraph.cycleGcd`, `Multidigraph.IsAGWGraph`, `Multidigraph.CompleteColoring`, `IsSynchronizingWord`, `PartialDFA` |
| Section 2.1 — Minimal synchronizing word BFS (`main.tex:166-235`) | `PartialDFA.transitionSemigroup`, `minimalSyncWordBFS`, `minimalSyncWordBFS_spec`, `minimalSyncWordBFS_spec_flts`, `minimalSyncWordBFS_space_bound`, `minimalSyncWordBFS_time_bound`, `minimalSyncWordBFS_quadratic_time_bound` |
| Section 3 — **Theorem 1** (source label `t2`, `main.tex:241-247`) | `theorem_1_road_coloring` |
| Section 3 — **Theorem 2** (source label `ck`, `main.tex:249-257`) | `theorem_2_stability_congruence` |
| Section 3.1 — $k$-synchronizing coloring (`main.tex:268-291`) | `IsKSynchronizingWord`, `hasKSynchronizingColoring_iff`, `minimal_kSynchronizing_eq_cycleGcd` |
| Section 4 — Two-level circular SCC layout (`main.tex:292-384`) | `visualizationWords`, `visOuterIdx_eq_iff`, `visCompSize_le_of_visOuterIdx_lt`, `visLocalIdx_inj_on_scc`, `visEdgeShift_strictMono_same_target`, `twoLevelCircularLayout`, `twoLevelCircularLayout_injective`, `twoLevelCircularLayout_sameSCC_sqDist_le`, `twoLevelCircularLayout_diffSCC_sqDist_gt` |
| Section 4 — **Lemma 4.1** / Lemma 1 (source label `p4`, `main.tex:385-388`) | `visualizationProgram`, `not_readsWidth_visualizationProgram`, `isRandFree_visualizationProgram`, `visualizationCode_spec`, `lemma_1_visualization_linear_complexity` |
| Section 5 — Input formats & Examples 1–2 (`main.tex:393-536`) | `CayleyMatrix`, `parseCayleyTokens`, `SemigroupTable`, `IsTransitionSemigroupTable`, `example1FLTS`, `example1SyncWord`, `example1_syncWord_valid`, `example2PartialDFA`, `example2_not_synchronizing` |
| Non-vacuity witnesses & counterexamples | `witness_theorem_1_positive`, `witness_kSynchronizing_bipartite4`, `witness_theorem_2_nontrivial`, `witness_minimalSyncWordBFS_cerny3`, `witness_lemma_1_examples`, `counterexample_literal_atLeastK_synchronizing`, `counterexample_nonStronglyConnected_cycleGcd_one` |

## Formalization Notes

- **Section 3.1 $k$-synchronizing word definition (`main.tex:270-272, 284-286`):** The source text at `main.tex:270-272` writes `"at least on k-element subset"`, whereas `main.tex:284-286` characterizes the minimal $k$ as the cycle-length gcd (and $1$-synchronizing matches synchronizing, `|Γ s| = 1`). `IsKSynchronizingWord` (`Papers/arxiv_2011_05575/Defs.lean`) formalizes the intended upper-bound condition `S.card ≤ k` (`(graphImage A s).ncard ≤ k`); `counterexample_literal_atLeastK_synchronizing` (`Papers/arxiv_2011_05575/Examples.lean`) verifies on `bipartite4Graph` (`cycleGcd = 2`) that under a literal lower-bound reading `1 ≤ (graphImage c.toFLTS s).ncard` holds for every nonempty word `s`.
- **Section 3.1 standing hypotheses (`main.tex:272-287`):** `hasKSynchronizingColoring_iff` and `minimal_kSynchronizing_eq_cycleGcd` (`Papers/arxiv_2011_05575/RoadColoring.lean`) retain the Section 3.1 hypotheses from `main.tex:272-276` (`[Nonempty V]`, `G.IsStronglyConnected`, `G.HasConstantOutdegree d`, and `0 < d`) rather than the summary prose `"for any finite digraph"` at `main.tex:284-286`; `counterexample_nonStronglyConnected_cycleGcd_one` (`Papers/arxiv_2011_05575/Examples.lean`) exhibits a disconnected 2-vertex graph with constant outdegree `1` and `cycleGcd = 1` admitting no synchronizing coloring.
- **Section 2.1 BFS pruning and complexity parameters (`main.tex:166-235`):** At `main.tex:205-208`, prefix-subset pruning compares `v_i α` against `s_j` for `j < i` (the BFS sequence index) instead of `j < l(v_i α)` (the candidate word length). `bfsTryLetter` (`Papers/arxiv_2011_05575/MinimalSyncWord.lean`) prunes against strictly shorter prefixes `pref.take (parentNode.word.length + 1)` so optimal branches are never pruned by longer prefixes of `s`, and `minimalSyncWordBFS` returns a single defined letter `[a]` when `Fintype.card V = 1` so the result is always a nonempty word. For complexity (`main.tex:210-212, 231-234`), `BFSState.comparisons` counts exact subset-inclusion vector comparisons over `2 ^ |V| + 1` BFS steps; `minimalSyncWordBFS_time_bound` holds for any initial synchronizing word `s`, and `minimalSyncWordBFS_quadratic_time_bound` specializes to `O(|Γ| · d · |N|²)` under `s.length ≤ |N|` (always achievable via `PartialDFA.exists_syncWord_length_le_transitionSemigroup`).
- **Section 4 circular layout and compiled lemma numbering (`main.tex:319-391`):** `twoLevelCircularLayout` (`Papers/arxiv_2011_05575/VisualizationLayout.lean`) embeds the discrete Word-RAM coordinates into `ℚ × ℚ` along exact first-quadrant rational stereographic circle arcs (`unitCirclePt`) rather than transcendental angles in `[0, 2π)`, preserving inner-circle membership (`twoLevelCircularLayout_on_inner_circle`), global injectivity (`twoLevelCircularLayout_injective`), and strict intra-/inter-SCC separation (`twoLevelCircularLayout_sameSCC_sqDist_le`, `twoLevelCircularLayout_diffSCC_sqDist_gt`). In `main.tex:385`, the lemma environment shares the section-scoped `defn` counter (`main.tex:5, 8`) and therefore compiles as `Lemma 4.1` (source label `p4`); the formalization preserves the existing Lean identifier `lemma_1_visualization_linear_complexity` for this sole lemma of the paper.
- **Section 5 Example 2 disambiguation (`main.tex:414, 431-441, 487-524`):** The inline input list at `main.tex:414` (`2 5 1 0 2 1 ; 3 5 ; 3 ;`, which references out-of-range vertex `5` on a 5-state graph), the second table at `main.tex:431-441`, and the second diagram at `main.tex:487-524` differ slightly at states `2`–`4`; `example2PartialDFA` (`Papers/arxiv_2011_05575/Examples.lean`) follows the tabular transition matrix at `main.tex:431-441`.
