# Formalization of `epjds-s13688-020-00231-0`

> This formalization is of the published Version of Record in *EPJ Data Science* **9**, Article 16 (2020) (DOI `10.1140/epjds/s13688-020-00231-0`); see [`formalization.yaml`](formalization.yaml) for details. Any remarks here refer specifically to this published version.

Lean 4 formalization of *Hypernetwork science via high-order hypergraph walks* (*EPJ Data Science* **9**, Article 16, 2020, DOI `10.1140/epjds/s13688-020-00231-0`), covering Definitions 1 through 11, Proposition 1, and the structural claims in Sections 2, 3, and 4.2 through 4.4 (20 theorems), together with 9 kernel-checked edge-case counterexamples and concrete non-vacuity witnesses. All declarations compile `sorry`-free under standard Lean axioms.

## Source & Attribution

- **Title:** *Hypernetwork science via high-order hypergraph walks*
- **Authors:** Sinan G. Aksoy, Cliff Joslyn, Carlos Ortiz Marrero, Brenda Praggastis, and Emilie Purvine
- **Published Source:** *EPJ Data Science* **9**, Article 16 (published 2020-06-10), <https://link.springer.com/article/10.1140/epjds/s13688-020-00231-0>, DOI: <https://doi.org/10.1140/epjds/s13688-020-00231-0> (preprint: `arXiv:1906.11295v2`)
- **Copyright:** Original paper Copyright (c) 2020 Sinan G. Aksoy, Cliff Joslyn, Carlos Ortiz Marrero, Brenda Praggastis, and Emilie Purvine (retained under CC BY 4.0).
- **Source Paper License:** Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties:** Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications & Contribution Basis:** Lean 4 formalization Copyright (c) 2026 Carlos Ortiz Marrero, contributed by paper co-author Carlos Ortiz Marrero under the Apache License, Version 2.0 (see [`LICENSE`](LICENSE)) and the Google Individual CLA. Modifications: mathematical definitions, theorems, edge-case refinements, and proofs translated and formalized in Lean 4.

## Module Structure

All Lean modules live under `Papers/epjds_s13688_020_00231_0/` in namespace `Papers.epjds_s13688_020_00231_0`:

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Core definitions (Definitions 1 through 11): `Hypergraph`, incidence matrix, bipartite graph, dual, line graphs, `SWalk`, `sLineGraph`, extended `sDist`, Definitions 8-9 invariants, `s`-walk hierarchy, unordered `s`-wedges/triangles/clustering, and Estrada hypertriangles. |
| `Foundations.lean` | Section 2: duality involution, incidence/bipartite bijections, Gram identity `SᵀS`, 2-section, degree-`k` cliques, simple-graph `L(G*) = G` and 2-regular cycle decomposition, and bipartite bicoloring count `2^c`. |
| `SWalks.lean` | Sections 3 and 4.2: length-preserving bijection between `s`-walks and `L_s(H)` walks, `s`-components, `1`-component dual bijection, higher-`s` dual divergence, `L_1(H) ≃g L(H)`, and graph-dual connectedness/distance equivalence. |
| `DistanceEfficiency.lean` | Section 4.3: Proposition 1 (`sDist` extended metric space and `L_s(H).edist` identity), disconnected Definition 8 collapse, `[0, 1]` efficiency and harmonic closeness bounds and mean identity, and non-monotonicity in `s`. |
| `Paths.lean` | Section 4.4 (Part 1): shortening non-`s`-paths, geodesic theorem (shortest `s`-walk = `s`-path), strictness of `s-path ⊂ s-meander ⊂ s-trace ⊂ s-walk` (and `L_s(H)` path non-equivalence), and graph-case open `1`-trace / `1`-path equivalence on `G*`. |
| `Clustering.lean` | Section 4.4 (Part 2): unordered `s`-clustering `[0, 1]` bounds, non-determinability of `s`-clustering from all `k`-line graphs and `SᵀS`, and strict one-way implication from `s`-triangles to Estrada hypertriangles. |
| `CounterexamplesDefs.lean` | Literal published-formula definitions and concrete finite hypergraphs/graphs used in the edge-case counterexamples. |
| `CounterexamplesWalks.lean` | Formal edge-case counterexamples for Sections 2, 3, and 4.2 (`disprove_E1` through `disprove_E4`). |
| `CounterexamplesMetrics.lean` | Formal edge-case counterexamples for Sections 4.3 and 4.4 (`disprove_E5`, `disprove_E6`, `disprove_E8a`, `disprove_E8b`, `disprove_E9`). |
| `Witnesses.lean` | Unconditional non-vacuity witnesses, concrete Figure 1 dual sanity checks, and boundary checks. |

## Main Results

| Source Result (*EPJ Data Science* 9, Art. 16, 2020) | Lean Declaration | File |
| :--- | :--- | :--- |
| Sec. 2, Defs. 2-3: incidence matrix, bicolored graph, and dual involution | `Papers.epjds_s13688_020_00231_0.thm_dual_involution_and_incidence` | `Papers/epjds_s13688_020_00231_0/Foundations.lean` |
| Sec. 2, Def. 4 remarks: weighted line-graph Gram identity, 2-section, and degree-`k` clique | `Papers.epjds_s13688_020_00231_0.thm_weighted_line_graph_gram` | `Papers/epjds_s13688_020_00231_0/Foundations.lean` |
| Sec. 2, Footnote 5 & Def. 4: `L(G*) = G` and 2-regular cycle decomposition | `Papers.epjds_s13688_020_00231_0.thm_simple_graph_dual_and_two_regular` | `Papers/epjds_s13688_020_00231_0/Foundations.lean` |
| Sec. 2: `2^c` valid 2-colorings of a `c`-component bipartite graph | `Papers.epjds_s13688_020_00231_0.thm_bipartite_bicolorings_count` | `Papers/epjds_s13688_020_00231_0/Foundations.lean` |
| Secs. 3 & 4.2, Defs. 5-7: `s`-walks, `s`-components, and `L_s(H)` correspondence | `Papers.epjds_s13688_020_00231_0.thm_swalk_equiv_slinegraph` | `Papers/epjds_s13688_020_00231_0/SWalks.lean` |
| Sec. 4.2: `1`-connected component bijection across `H`, `H*`, and nontrivial `B(H)` | `Papers.epjds_s13688_020_00231_0.thm_one_components_dual_bijection` | `Papers/epjds_s13688_020_00231_0/SWalks.lean` |
| Sec. 4.2: higher-order (`s ≥ 2`) dual `s`-component divergence | `Papers.epjds_s13688_020_00231_0.thm_higher_s_components_dual_divergence` | `Papers/epjds_s13688_020_00231_0/SWalks.lean` |
| Sec. 4.2, after Def. 7: `L_1(H) ≃g L(H)` without empty hyperedges | `Papers.epjds_s13688_020_00231_0.thm_one_line_graph_iso_line_graph` | `Papers/epjds_s13688_020_00231_0/SWalks.lean` |
| Secs. 4.2 & 4.3: graph-dual connectedness and distance equivalence at `s = 1` | `Papers.epjds_s13688_020_00231_0.thm_graph_connected_and_dist_iff_dual` | `Papers/epjds_s13688_020_00231_0/SWalks.lean` |
| Sec. 4.3, Proposition 1: extended `s`-distance metric space and `L_s(H).edist` identity | `Papers.epjds_s13688_020_00231_0.thm_sdist_emetric_and_linegraph_eq` | `Papers/epjds_s13688_020_00231_0/DistanceEfficiency.lean` |
| Sec. 4.3, Def. 8: disconnected-hypergraph collapse to `⊤` and `0` | `Papers.epjds_s13688_020_00231_0.thm_disconnected_def8_collapse` | `Papers/epjds_s13688_020_00231_0/DistanceEfficiency.lean` |
| Sec. 4.3, Def. 9: `[0, 1]` bounds, mean identity, and completeness for `s`-efficiency | `Papers.epjds_s13688_020_00231_0.thm_efficiency_and_harmonic_closeness_bounds` | `Papers/epjds_s13688_020_00231_0/DistanceEfficiency.lean` |
| Sec. 4.3: non-monotonicity of per-component `s`-diameter and `s`-efficiency in `s` | `Papers.epjds_s13688_020_00231_0.thm_nonmonotonicity_in_s` | `Papers/epjds_s13688_020_00231_0/DistanceEfficiency.lean` |
| Sec. 4.4, Def. 10: shortening to `s`-paths and geodesic property (shortest `s`-walk = `s`-path) | `Papers.epjds_s13688_020_00231_0.thm_shortest_swalk_eq_spath` | `Papers/epjds_s13688_020_00231_0/Paths.lean` |
| Sec. 4.4, Def. 10: strictness of `s-path ⊂ s-meander ⊂ s-trace ⊂ s-walk` and `L_s(H)` non-equivalence | `Papers.epjds_s13688_020_00231_0.thm_walk_hierarchy_strict` | `Papers/epjds_s13688_020_00231_0/Paths.lean` |
| Sec. 4.4: graph-case equivalence of open `1`-traces, `1`-meanders, and `1`-paths on `G*` | `Papers.epjds_s13688_020_00231_0.thm_graph_open_one_trace_is_path` | `Papers/epjds_s13688_020_00231_0/Paths.lean` |
| Sec. 4.4, Def. 11: unordered `s`-clustering `[0, 1]` bounds (`s`-LCC, mean `s`-LCC, `s`-GCC) | `Papers.epjds_s13688_020_00231_0.thm_sclustering_bounds` | `Papers/epjds_s13688_020_00231_0/Clustering.lean` |
| Sec. 4.4: non-determinability of `s`-clustering from all `k`-line graphs and `SᵀS` | `Papers.epjds_s13688_020_00231_0.thm_clustering_not_determined_by_gram` | `Papers/epjds_s13688_020_00231_0/Clustering.lean` |
| Sec. 4.4: every `s`-triangle induces an Estrada bipartite 6-cycle | `Papers.epjds_s13688_020_00231_0.thm_striangle_implies_estrada` | `Papers/epjds_s13688_020_00231_0/Clustering.lean` |
| Sec. 4.4: Estrada hypertriangle does not imply an `s`-triangle in `H` or `H*` | `Papers.epjds_s13688_020_00231_0.thm_estrada_not_implies_striangle` | `Papers/epjds_s13688_020_00231_0/Clustering.lean` |

## Formalization Notes

Formalizing *EPJ Data Science* **9**, Article 16 (2020) surfaced nine edge-case preconditions and normalization details that are left implicit or stated slightly loosely in the published text. Each item below is accompanied by a formal counterexample in `CounterexamplesWalks.lean` or `CounterexamplesMetrics.lean` and is incorporated cleanly into the definitions and theorem hypotheses:

1. **Simple-graph restriction (`disprove_E1_multigraph_dual_line_graph`):** Footnote 2 allows duplicate edges in 2-uniform hypergraphs (multigraphs), but `L(G*) = G`, 2-regular cycle decomposition (with simple cycles of order `≥ 3`), and the exclusion of `s > 1` walks fail on parallel-edge multigraphs (`parallelDigon`). `thm_simple_graph_dual_and_two_regular` states these explicitly for finite simple graphs.
2. **Length-0 walks and `|e_{i_0}| ≥ s` (`disprove_E2_k_ge_1_and_unrestricted_k0`):** Definition 5 omits whether `k = 0` is allowed and whether `|e_{i_0}| ≥ s` is required. Restricting to `k ≥ 1` makes `d_1(f, f) = 2 ≠ 0` on `doubleSingleton`, while permitting `k = 0` without `|e_{i_0}| ≥ s` creates spurious singleton components outside `E_s` on `mixedSizeHypergraph`. `Hypergraph.SWalk` includes `k ≥ 0` together with `start_large : s ≤ (H.edges f).card`, ensuring exact equivalence with `L_s(H)`.
3. **Empty hyperedges and `L_1(H) ≃g L(H)` (`disprove_E3_empty_edge_breaks_L1_eq_L`):** Because Definition 1 permits empty hyperedges while Definition 7 restricts `V(L_1(H)) = E_1`, `L_1(H)` and `L(H)` have different vertex cardinalities on `withEmptyEdge`. `thm_one_line_graph_iso_line_graph` adds the sharp precondition `∀ i, (H.edges i).Nonempty`.
4. **Isolated vertices in graph-to-dual equivalences (`disprove_E4_isolated_vertex_breaks_graph_dual_equiv`):** An isolated vertex of `G` maps to an empty hyperedge in `G*`, dropping out of `(E(G*))_1` and breaking graph-dual connectedness (`K_2 ⊔ K_1`), distance, efficiency (`1/3` vs. `1`), and mean LCC (`3/4` vs. `1` on `K_3 ⊔ K_1`). `thm_graph_connected_and_dist_iff_dual` adds the sharp precondition that `G` is nonempty with no isolated vertices.
5. **Extended metric space codomain in Proposition 1 (`disprove_E5_disconnected_sdist_infinite`):** On disconnected hypergraphs (`twoDisjointSingletons`), `s`-distance takes the value `∞` (`⊤ : ℕ∞`), outside `ℤ_{≥ 0}`. `Hypergraph.sDist` uses codomain `ℕ∞` and `thm_sdist_emetric_and_linegraph_eq` certifies the extended metric axioms plus finiteness iff `s`-connectedness.
6. **Ordered-vs.-unordered pair normalization in Definitions 8(ii) and 9(ii) (`disprove_E6_ordered_sum_factor_two_efficiency_gt_one`):** The published formulas write `binom(|E_s|, 2)⁻¹` in front of an ordered double sum over `f ≠ g`, which double-counts unordered pairs and evaluates to `2 > 1` on `twoOverlappingEdges`. `sAvgDist` and `sEfficiency` normalize by `|E_s|(|E_s| - 1) = 2 * binom(|E_s|, 2)` (matching unordered pairs), restoring the `[0, 1]` range and mean harmonic closeness identity in `thm_efficiency_and_harmonic_closeness_bounds`.
7. **Boundary domains and overloaded names in Definitions 8 and 9:** `sAvgDist`, `sCloseness`, `sEfficiency`, and `sHarmonicCloseness` totalize cleanly to `0` when `|E_s| < 2` (covering both `|E_s| = 1` and `|E_s| = 0`), restrict `f` to `H.EsType s`, and distinguish global (`sEccentricity`, `sDiameter`, `sRadius`) from per-component (`sCompEccentricity`, `sCompDiameter`, `sCompRadius`) invariants.
8. **Section 4.4 graph-case open `1`-traces and `s = 1` specialization (`disprove_E8a_graph_open_one_trace_cannot_repeat_edge`, `disprove_E8b_graph_higher_s_meander_and_path_fail`):** On a simple graph dual `G*`, an open `1`-trace cannot repeat graph edges (all intersections are distinct), and for every `s ≥ 2`, `K_2*` admits no `s`-walk between distinct vertices. `thm_graph_open_one_trace_is_path` certifies the exact equivalence at `s = 1` for non-isolated endpoints.
9. **Unordered motif counting in Definition 11 (`disprove_E9_literal_sequence_clustering_exceeds_one`):** Counting literal ordered sequences of length 3 and 2 in Definition 11 yields `1-LCC = 6/2 = 3` and `1-GCC = 18/6 = 3` on `K_3*`. `Defs.lean` counts unordered `s`-wedges `(f, {a, b})` and unordered `s`-triangles `{a, b, c}` with a `0` fallback when the wedge count is `0`, certifying `[0, 1]` bounds in `thm_sclustering_bounds`.

**Scope:** Empirical data analyses (Sections 4.1 and 5) and random-walk heuristic discussions (Appendix) contain no formal theorems and are outside the scope of this formalization. All formal hypotheses are inhabited by unconditional concrete witnesses in `Witnesses.lean`.

## Verification

From this package directory (`journals/epjds-s13688-020-00231-0/`):

```bash
lake exe cache get
lake build --no-ansi -q
lake exe runLinter --no-build Papers.epjds_s13688_020_00231_0
lake exe module-system Papers.epjds_s13688_020_00231_0
lake exe axioms --root Papers
```
