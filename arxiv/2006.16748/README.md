# Symbolic Powers in Weighted Oriented Graphs (`arXiv:2006.16748v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Mousumi Mandal and Dipak Kumar Pradhan**, *"Symbolic powers in weighted oriented graphs"*, `arXiv:2006.16748v2` (https://arxiv.org/abs/2006.16748; *International Journal of Algebra and Computation*, 2021).

All definitions, intermediate lemmas, propositions, theorems, corollaries, examples, and proofs in the compiled source (`main.tex`) are formalized in `namespace Papers.arxiv_2006_16748` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or conjecture hypotheses.

## Mathematical Scope & Overview

Let $D = (V(D), E(D))$ be a finite weighted oriented graph with underlying simple graph $G$, vertex weights $w : V(D) \to \mathbb{N}_{\ge 1}$, nontrivial-weight locus $V^+ = \{x \in V(D) \mid w(x) \neq 1\}$, and weighted edge ideal $I(D) = (\{x_u x_v^{w(v)} \mid (u, v) \in E(D)\}) \subseteq K[X_v \mid v \in V(D)]$ over a field $K$. Because $I(D)$ can possess embedded associated primes (whenever $V(D)$ itself is a strong vertex cover), the paper defines the $k$-th symbolic power via **all** associated primes:

$$
I^{(k)} = \bigcap_{\mathfrak{p} \in \mathrm{Ass}(I)} (I^k R_{\mathfrak{p}} \cap R).
$$

This formalization establishes:

1. **Symbolic Powers via Associated Primes & Monomial Primary Decompositions (Section 2)**:
   - Localization-saturation equivalence for $I^{(k)}$ (`symbolicPower`, `symbolicPower_eq_iInf_saturationBy`), containment $I^k \subseteq I^{(k)}$, multiplicative subadditivity $I^{(a)} I^{(b)} \subseteq I^{(a + b)}$, and irreducible pure-power primary decompositions over fields (`symbolicPower_eq_finset_inf_purePowerIdeal_pow`).
   - Edge-ideal minimal-cover symbolic powers (`edgeIdeal_eq_iInf_minimalVertexCover`, `symbolicPower_edgeIdeal_eq_iInf_minimalVertexCover_pow`, Lemma 2.1).
   - Squarefree and edge-ideal symbolic monomial membership (`monomial_mem_symbolicPower_squarefree_iff`, `monomial_mem_symbolicPower_edgeIdeal_iff`, Lemma 2.2).
   - Initial degree $\alpha(I)$ (`initialDegree`), Waldschmidt constant $\widehat{\alpha}(I) = \lim_{s \to \infty} \alpha(I^{(s)}) / s$ (`waldschmidtConstant`), and existence/infimum characterization of the limit for nonzero monomial ideals via Fekete's subadditivity lemma (`tendsto_waldschmidtConstant`).
   - Directed vertex covers (`IsVertexCoverD`, `IsMinimalVertexCoverD`, Definition 2.3 & Remark 2.4).
   - Layered vertex covers $L_1(C), L_2(C), L_3(C)$ (`coverLayer1`, `coverLayer2`, `coverLayer3`, Definition 2.6) and minimal cover characterization (`coverLayer3_eq_empty_iff_isMinimalVertexCoverD`, Lemma 2.7).
   - Strong vertex covers (`IsStrongVertexCover`, Definition 2.8) and minimal-strong property (`HasMinimalStrongProperty`, Definition 2.9; `hasMinimalStrongProperty_of_sinks`, Lemma 2.10).
   - Pitones–Reyes–Toledo's irredundant irreducible primary decomposition $I(D) = \bigcap_C I_C$ (`weightedEdgeIdeal_eq_iInf_strongCoverIdeal`, `isMinimalPrimaryDecomposition_weightedEdgeIdeal`, `infIrred_strongCoverIdeal`, Lemma 2.11).
   - Associated-prime characterization (`mem_associatedPrimes_weightedEdgeIdeal_iff`, Corollary 2.12).
   - Equivalence of strong and minimal vertex covers when elements of $V^+$ are sinks (`isStrongVertexCover_iff_isMinimalVertexCover_of_sinks`), and naturally oriented unicyclic subdigraph covers (`IsNaturallyOrientedUnicyclic`, bridged to `SimpleGraph.IsUnicyclic`).

2. **Equality of Ordinary and Symbolic Powers & Weight Substitution (Section 3)**:
   - Equality $I(D)^{(k)} = I(D)^k$ when $V(D)$ is a strong vertex cover (`symbolicPower_weightedEdgeIdeal_eq_pow_of_isStrongVertexCover_univ`, Lemma 3.1).
   - Equality for weighted oriented graphs partitioned into naturally oriented unicyclic subdigraphs whose vertices of degree $> 1$ have nontrivial weight (`symbolicPower_weightedEdgeIdeal_eq_pow_of_naturallyOrientedUnicyclic_partition`, Corollary 3.2).
   - Equality for orientations of $K_n$ containing a naturally oriented Hamiltonian cycle with all weights $\neq 1$ (`symbolicPower_weightedEdgeIdeal_eq_pow_of_complete_directedCycle`, `symbolicPower_weightedEdgeIdeal_eq_pow_of_complete_fin_directedCycle`, Corollary 3.3).
   - Irredundant irreducible power intersection $I(D)^{(m)} = \bigcap_C I_C^m$ (`symbolicPower_weightedEdgeIdeal_eq_finsetInf_strongCoverIdeal_pow_of_sinks`, `symbolicPower_weightedEdgeIdeal_eq_iInf_strongCoverIdeal_pow_of_sinks`, Theorem 3.4) when elements of $V^+$ are sinks.
   - Minimal monomial generator structure (`monomial_mem_symbolicPower_weightedEdgeIdeal_iff_of_sinks`, `exists_eq_sinkWeightedExponent_of_mem_minimalMonomialExponents_symbolicPower_of_sinks`, Proposition 3.5) when elements of $V^+$ are sinks.
   - Weight-substitution $K$-algebra endomorphism $\Phi : X_u \mapsto X_u^{w(u)}$ (`weightSubstitutionAlgHom`, Notation 3.6) and the pushforward theorem $\Phi(I(G)^k) = I(D)^k$ and $\Phi(I(G)^{(k)}) = I(D)^{(k)}$ whenever elements of $V^+$ are sinks (`map_weightSubstitutionAlgHom_edgeIdeal_pow`, `map_weightSubstitutionAlgHom_symbolicPower_edgeIdeal`, Theorem 3.7).
   - Symbolic-ordinary equality for weighted oriented bipartite graphs (`symbolicPower_weightedEdgeIdeal_eq_pow_of_isBipartite`, Corollary 3.8).
   - Symbolic power decompositions, initial degrees, and Waldschmidt constants for unicyclic graphs with an odd cycle $C_{2n+1}$ (Proposition 3.9).
   - Symbolic power decompositions, initial degrees, and Waldschmidt constants for complete graphs $K_n$ (Proposition 3.10, with $n \ge 3$ and $V^+ \neq \emptyset$ explicit on the initial-degree and Waldschmidt formulas `(n - 1) / (n - 2)`).
   - The two weighted 5-cycle orientations $D_1, D_2$ of Remark 3.11 / Figure 1 (`fig1Digraph1`, `fig1Digraph2`).
   - Symbolic power decompositions, initial degrees, and Waldschmidt constants for 1-clique sums of two odd cycles $C_{2n+1}$ (Proposition 3.12).

3. **Castelnuovo–Mumford Regularity on Weighted Oriented Odd Cycles (Section 4)**:
   - For an orientation $D$ of $C_{2n+1}$ ($n \ge 1$) whose nontrivial-weight set $V^+ \neq \emptyset$ consists of sinks, with $w_v = \max_{x \in V^+} w(x)$ (`maxNonTrivialWeight`), $w = \sum_{x \in V^+} (w(x) - 1)$ (`excessWeightSum`), and $c = \prod_{x \notin V^+} X_x \prod_{x \in V^+} X_x^{w(x)}$ (`oddCycleWeightedMonomial`):
     - Non-containment $\mathfrak{m}^{(t - 1) w_v + w} (c)^t \nsubseteq I(D)^{t(n + 1)}$ for $t \ge 1$ (`pow_idealOfVars_mul_span_oddCycleWeightedMonomial_pow_not_le`, Lemma 4.1).
     - Annihilation $\mathfrak{m}^{\lfloor s/(n+1) \rfloor w_v + w + 1 - w_v} I(D)^{(s)} \subseteq I(D)^s$ for all $s \in \mathbb{N}$ and $\mathfrak{m}^{(\lfloor s/(n+1) \rfloor - 1) w_v + w + 1} I(D)^{(s)} \subseteq I(D)^s$ for $s \ge n + 1$ (`pow_idealOfVars_mul_symbolicPower_le_pow`, `pow_idealOfVars_mul_symbolicPower_le_pow_of_ge`, Lemma 4.2).
     - Symbolic regularity bound $\mathrm{reg}(I(D)^{(s)}) \le \mathrm{reg}(I(D)^s)$ for all $s \in \mathbb{N}$ (`reg_symbolicPower_le_reg_pow_of_oddCycle`, Theorem 4.3).
     - Exact graded subquotient regularity $\mathrm{reg}(I(D)^{(s)} / I(D)^s) = (s - n - 1)(1 + w_v) + 2w + 2n + 1$ for $s \ge n + 1$ (`reg_idealSubquotient_symbolicPower_pow_of_oddCycle`, Theorem 4.4).
     - Equality $\mathrm{reg}(I(D)^{(s)}) = \mathrm{reg}(I(D)^s)$ for all $s \in \mathbb{N}$ when $|V^+| = 1$ (`reg_symbolicPower_eq_reg_pow_of_oddCycle_singleton`, Corollary 4.5).

## Module Map

- `Papers/arxiv_2006_16748/AssociatedSymbolicPower.lean` — Symbolic powers via `Submodule.associatedPrimes`, pure-power monomial primary decompositions, edge-ideal minimal-cover symbolic powers, and Stanley–Reisner monomial membership.
- `Papers/arxiv_2006_16748/WaldschmidtConstant.lean` — Homogeneous initial degree `initialDegree`, `waldschmidtConstant`, and convergence via Fekete's subadditivity lemma.
- `Papers/arxiv_2006_16748/StrongVertexCover.lean` — Directed vertex covers, strong vertex covers, primary decomposition of `MvPolynomial.weightedEdgeIdeal`, sink/source specializations, and naturally oriented unicyclic digraphs.
- `Papers/arxiv_2006_16748/WeightedSymbolicPowers.lean` — Full-strong-cover equalities, strong cover power intersections, sink-weighted minimal generators, and the weight-substitution homomorphism `weightSubstitutionAlgHom`.
- `Papers/arxiv_2006_16748/UndirectedGraphSymbolic.lean` — Undirected symbolic power decompositions for bipartite graphs, odd cycles, and unicyclic graphs with an odd cycle.
- `Papers/arxiv_2006_16748/CompleteCliqueSymbolic.lean` — Undirected symbolic power decompositions for complete graphs $K_n$ and 1-clique sums of two odd cycles.
- `Papers/arxiv_2006_16748/WaldschmidtUnicyclicComplete.lean` — Weighted cycle monomials, bipartite equality, unicyclic and complete-graph symbolic power decompositions, initial degrees, Waldschmidt constants, and concrete witnesses.
- `Papers/arxiv_2006_16748/WaldschmidtCliqueSum.lean` — Distinguishing 5-cycle orientations `fig1Digraph1` and `fig1Digraph2`, 1-clique sums of two odd cycles, and concrete witnesses.
- `Papers/arxiv_2006_16748/OddCycleConductor.lean` — Section 4 odd-cycle weight invariants, weighted cycle monomial `oddCycleWeightedMonomial`, non-containment, and irrelevant-power annihilation.
- `Papers/arxiv_2006_16748/OddCycleRegularity.lean` — Graded ideal subquotients in `TauCeti.GradedModuleCat`, symbolic regularity bounds, exact subquotient regularity, single-sink equality, and concrete odd-cycle witnesses.

## Source Correspondence

Every numbered statement and standing definition in `main.tex` (`arXiv:2006.16748v2`) maps to declarations in `Papers.arxiv_2006_16748`:

| Paper Item | Compiled TeX Location | Primary Lean Declarations |
|---|---|---|
| Section 1 ($V^+$, $I(D)$, $I^{(k)}$) | `main.tex:196-209` | `nonTrivialVertices`, `MvPolynomial.weightedEdgeIdeal`, `symbolicPower` |
| **Lemma 2.1** (`o.s.1`) | `main.tex:230-232` | `symbolicPower_edgeIdeal_eq_iInf_minimalVertexCover_pow` |
| **Lemma 2.2** (`o.s.2`) | `main.tex:234-237` | `monomial_mem_symbolicPower_squarefree_iff`, `monomial_mem_symbolicPower_edgeIdeal_iff` |
| **Definition 2.3** | `main.tex:239-243` | `IsVertexCoverD`, `IsMinimalVertexCoverD` |
| **Remark 2.4** (`s.v.00`) | `main.tex:244-246` | `isVertexCoverD_iff_isVertexCover`, `isMinimalVertexCoverD_iff_isMinimalVertexCover` |
| **Definition 2.5** | `main.tex:247-250` | `neighborSetD`, `degreeD`, `isSource_iff_neighborSetD_eq_outNeighborSet`, `isSink_iff_neighborSetD_eq_inNeighborSet` |
| **Definition 2.6** | `main.tex:251-257` | `coverLayer1`, `coverLayer2`, `coverLayer3` |
| **Lemma 2.7** (`s.v.0`) | `main.tex:258-261` | `coverLayer3_eq_empty_iff_isMinimalVertexCoverD` |
| **Definition 2.8** | `main.tex:263-266` | `IsStrongVertexCover` |
| **Definition 2.9** | `main.tex:268-273` | `HasMinimalStrongProperty` |
| **Lemma 2.10** (`s.v.4`) | `main.tex:275-277` | `hasMinimalStrongProperty_of_sinks` |
| **Lemma 2.11** (`s.v.2`) | `main.tex:280-284` | `strongCoverIdeal`, `weightedEdgeIdeal_eq_iInf_strongCoverIdeal`, `isMinimalPrimaryDecomposition_weightedEdgeIdeal` |
| **Corollary 2.12** (`s.v.3`) | `main.tex:285-288` | `mem_associatedPrimes_weightedEdgeIdeal_iff` |
| **Notation 2.13** ($\deg(m)$) | `main.tex:289-293` | `Finsupp.degree`, `MvPolynomial.totalDegree` |
| Section 2 ($\mathrm{reg}$, $\alpha$, $\widehat{\alpha}$) | `main.tex:295-305` | `Ideal.castelnuovoMumfordReg`, `TauCeti.castelnuovoMumfordReg`, `initialDegree`, `waldschmidtConstant`, `tendsto_waldschmidtConstant` |
| **Lemma 3.1** (`sym.lemma.1`) | `main.tex:311-313` | `symbolicPower_weightedEdgeIdeal_eq_pow_of_isStrongVertexCover_univ` |
| **Corollary 3.2** (`unicycle`) | `main.tex:317-321` | `IsNaturallyOrientedUnicyclic`, `symbolicPower_weightedEdgeIdeal_eq_pow_of_naturallyOrientedUnicyclic_partition` |
| **Corollary 3.3** (`tournament`) | `main.tex:326-328` | `symbolicPower_weightedEdgeIdeal_eq_pow_of_complete_directedCycle`, `symbolicPower_weightedEdgeIdeal_eq_pow_of_complete_fin_directedCycle` |
| **Theorem 3.4** (`sym.lemma.2`) | `main.tex:335-339` | `infIrred_strongCoverIdeal`, `coordVarIdeal_mem_minimalPrimes_weightedEdgeIdeal_of_sinks`, `symbolicPower_weightedEdgeIdeal_eq_finsetInf_strongCoverIdeal_pow_of_sinks`, `symbolicPower_weightedEdgeIdeal_eq_iInf_strongCoverIdeal_pow_of_sinks` |
| **Proposition 3.5** (`sym.cor.1`) | `main.tex:345-350` | `monomial_mem_strongCoverIdeal_pow_iff_of_sinks`, `monomial_mem_symbolicPower_weightedEdgeIdeal_iff_of_sinks`, `mem_minimalMonomialExponents_symbolicPower_weightedEdgeIdeal_iff_of_sinks`, `exists_eq_sinkWeightedExponent_of_mem_minimalMonomialExponents_symbolicPower_of_sinks` |
| **Notation 3.6** (`phi`) | `main.tex:358-363` | `weightSubstitutionAlgHom`, `weightSubstitutionAlgHom_injective` |
| **Theorem 3.7** (`sym.theorem.1`) | `main.tex:366-368` | `map_weightSubstitutionAlgHom_edgeIdeal`, `map_weightSubstitutionAlgHom_edgeIdeal_pow`, `map_weightSubstitutionAlgHom_symbolicPower_edgeIdeal` |
| **Corollary 3.8** (Bipartite) | `main.tex:381-385` | `symbolicPower_weightedEdgeIdeal_eq_pow_of_isBipartite` |
| **Proposition 3.9** (`uni-sym`) | `main.tex:393-408` | `symbolicPower_weightedEdgeIdeal_eq_pow_of_unicyclic_le`, `symbolicPower_weightedEdgeIdeal_eq_iSup_of_unicyclic`, `initialDegree_symbolicPower_weightedEdgeIdeal_of_unicyclic_disjoint`, `waldschmidtConstant_weightedEdgeIdeal_of_unicyclic_disjoint`, `initialDegree_symbolicPower_weightedEdgeIdeal_of_unicyclic_inter`, `waldschmidtConstant_weightedEdgeIdeal_of_unicyclic_inter` |
| **Proposition 3.10** (`com-sym`) | `main.tex:422-433` | `symbolicPower_weightedEdgeIdeal_complete_eq_iSup`, `initialDegree_symbolicPower_weightedEdgeIdeal_complete`, `waldschmidtConstant_weightedEdgeIdeal_complete`, `counterexample_prop_3_10_two_vertices` |
| **Remark 3.11** (Figure 1, `oddcycle.figure`) | `main.tex:468-541` | `fig1Digraph1`, `fig1Weight1`, `symbolicPower_weightedEdgeIdeal_fig1Digraph1`, `fig1Digraph2`, `fig1Weight2`, `symbolicPower_weightedEdgeIdeal_fig1Digraph2_le`, `symbolicPower_weightedEdgeIdeal_fig1Digraph2_ne_pow` |
| **Proposition 3.12** (`clique-sym`) | `main.tex:544-564` | `symbolicPower_weightedEdgeIdeal_eq_pow_of_oddCycleCliqueSum_le`, `symbolicPower_weightedEdgeIdeal_eq_iSup_of_oddCycleCliqueSum`, `initialDegree_symbolicPower_weightedEdgeIdeal_of_oddCycleCliqueSum_one_disjoint`, `waldschmidtConstant_weightedEdgeIdeal_of_oddCycleCliqueSum_one_disjoint`, `initialDegree_symbolicPower_weightedEdgeIdeal_of_oddCycleCliqueSum_both_inter`, `waldschmidtConstant_weightedEdgeIdeal_of_oddCycleCliqueSum_both_inter` |
| **Lemma 4.1** (`maximal.3`) | `main.tex:584-588` | `pow_idealOfVars_mul_span_oddCycleWeightedMonomial_pow_not_le`, `pow_idealOfVars_mul_span_oddCycleWeightedMonomial_pow_not_le_of_add` |
| **Lemma 4.2** (`maximal.1`) | `main.tex:605-609` | `pow_idealOfVars_mul_span_oddCycleWeightedMonomial_pow_le`, `pow_idealOfVars_mul_symbolicPower_le_pow_of_ge`, `pow_idealOfVars_mul_symbolicPower_le_pow`, `pow_idealOfVars_mul_symbolicPower_le_pow_add` |
| **Theorem 4.3** (`maximal.2`) | `main.tex:639-642` | `reg_symbolicPower_le_reg_pow_of_oddCycle` |
| **Theorem 4.4** (`maximal.4`) | `main.tex:656-659` | `reg_idealSubquotient_symbolicPower_pow_of_oddCycle` |
| **Corollary 4.5** (`maximal.5`) | `main.tex:688-694` | `reg_symbolicPower_eq_reg_pow_of_oddCycle_singleton` |

## Formalization Notes

- **Authors**: Mousumi Mandal, Dipak Kumar Pradhan
- **Source**: https://arxiv.org/abs/2006.16748 (`arXiv:2006.16748v2`)

1. **Proposition 3.10(2) (`main.tex:422-433`, with Section 3 standing assumption $V^+ \neq \emptyset$ at `main.tex:334`)**: For an orientation $D$ of the complete graph $K_n$ whose nontrivial-weight vertices $V^+$ are sinks, the symbolic power decomposition `symbolicPower_weightedEdgeIdeal_complete_eq_iSup` holds for all $n \ge 2$ (`hn : 2 ≤ n`), whereas the closed-form initial-degree and Waldschmidt-constant formulas in `initialDegree_symbolicPower_weightedEdgeIdeal_complete` and `waldschmidtConstant_weightedEdgeIdeal_complete` require $n \ge 3$ (`hn : 3 ≤ n`) together with $V^+ \neq \emptyset$ (`hne : (nonTrivialVertices w).Nonempty`). At $n = 2$, the printed denominator $n - 2$ vanishes, and on $K_2$ (`0 → 1` with $w = ![1, 2]$) one has $\alpha(I(D)^{(s)}) = 3s$ and $\widehat{\alpha}(I(D)) = 3$ rather than $s + \lceil s / (n - 2) \rceil$ or $(n - 1)/(n - 2)$ (verified under standard Lean axioms in `counterexample_prop_3_10_two_vertices`). Requiring $n \ge 3$ makes the implicit domain of Proposition 3.10(2) explicit while preserving the full statement for every $n \ge 3$.
2. **Corollary 3.3 (`main.tex:326-332`)**: `symbolicPower_weightedEdgeIdeal_eq_pow_of_complete_directedCycle` and `symbolicPower_weightedEdgeIdeal_eq_pow_of_complete_fin_directedCycle` state $n \ge 3$ (`hm : 3 ≤ m` / `hn : 3 ≤ n`) explicitly so that the orientation of $K_n$ can contain a directed simple Hamiltonian cycle (a simple oriented $K_2$ has only one directed edge and no directed 2-cycle).
3. **Section 4 Castelnuovo–Mumford regularity (`main.tex:295-301, 639-694`)**: `main.tex` defines $\mathrm{reg}(M)$ via local cohomology $H_{\mathfrak{m}}^i(M)$, whereas `OddCycleRegularity.lean` uses `TauCeti`'s graded $\mathrm{Ext}$/syzygy regularity (`Ideal.castelnuovoMumfordReg` and `TauCeti.castelnuovoMumfordReg`), which agrees identically with local-cohomology regularity for finitely generated graded modules over standard-graded polynomial rings $K[x_1, \dots, x_m]$.
4. **Standing conventions & boundary cases**: Vertex weights satisfy `1 ≤ w x` (`ℕ_{\ge 1}` in `main.tex:196`); odd cycles $C_{2n+1}$ carry `1 ≤ n` (`Fin (2 * n + 1)` zero-indexed); and `symbolicPower I 0 = ⊤` aligns the $k = 0$ / $s = 0$ boundary case with ordinary power $I^0 = \top$ and initial degree $0$.

## Source & Attribution

- **Title**: *Symbolic powers in weighted oriented graphs*
- **Author(s)**: Mousumi Mandal, Dipak Kumar Pradhan
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2006.16748 (`arXiv:2006.16748v2`); International Journal of Algebra and Computation, 2021
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
