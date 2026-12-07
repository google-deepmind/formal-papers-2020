# Formalization of `arXiv:2007.08293v4`: *Polymer Dynamics via Cliques: New Conditions for Approximations*

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tobias Friedrich, Andreas Göbel, Martin S. Krejca, and Marcus Pappik, *Polymer Dynamics via Cliques: New Conditions for Approximations* (`arXiv:2007.08293v4`; published in *Theoretical Computer Science*, 2023, DOI `10.1016/j.tcs.2022.11.035`).

## Formalization Notes

All theorems in `arXiv:2007.08293v4` (*Polymer Dynamics via Cliques: New Conditions for Approximations*) formalize cleanly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) after seven localized statement repairs documented below, together with the standing finite-space and oracle-cost conventions noted in items 8–9. Each literal source discrepancy has a machine-checked counterexample/disproof in module `Papers.arxiv_2007_08293.Errata` (`Papers/arxiv_2007_08293/Errata.lean`) together with the amended theorem in the corresponding paper module.

1. **Additive `+ 2 ln 2` shift, ceiling, and near-`1` boundary in Theorem 5 (`content/preliminaries.tex:88-111`, lines 105–110)**
   - **Literal discrepancy**: Line 105 states $\tau_M(\varepsilon) \le \frac{(\ln(D/d) + 2\ln 2)^2}{\ln(1+\eta)^2 \kappa} \ln(1/\varepsilon)$ for all $\varepsilon \in (0, 1]$, omitting the $\lceil e \cdot B \rceil \cdot \lceil \max(0, \ln(1/\varepsilon)) \rceil$ ceiling / $e$-phase factor from the proof at `content/appendix.tex:294-327`. When $\varepsilon$ is close to $1$, $\ln(1/\varepsilon)$ can be arbitrarily small while $\tau_M(\varepsilon) \ge 1$. Similarly, the asymptotic simplification at lines 107–110 assumes $\ln(D/d) \in \Omega(1)$ and $\ln(1/\varepsilon)$ bounded away from $0$.
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_2007_08293.not_exp_potential_literal` (`Errata.lean`) constructs an explicit ergodic uniform chain on `Fin 100` (`d = D = 1`, `η = κ = 0.9`, `ε = 0.98`) satisfying every hypothesis of Theorem 5 with `kernelMixingTime P π ε ≥ 1` exceeding the literal right-hand side (`< 1`). The amended versions `Papers.arxiv_2007_08293.exp_potential` (`ε ∈ (0, 1]`, with explicit `Nat.ceil` factors and `max 0 (Real.log (1 / ε))`) and `Papers.arxiv_2007_08293.exp_potential_asymptotic` (`2 * d ≤ D`, `ε ∈ (0, 1 / 2]`) are proved in `Papers/arxiv_2007_08293/StoppingMixing.lean`.

2. **Minimum cycle length `6 ≤ n` in Example 20 (`content/appendix.tex:27-54`)**
   - **Literal discrepancy**: `content/appendix.tex:29` introduces the cycle length as $n \in \mathbb{N}_{> 2}$ ($3 \le n$), and lines 45–47 assert that adjacent vertices $x = y + 1$ transition to $(x + 1, y - 1)$ at distance $\delta(x + 1, y - 1) = 3$, giving $\mathbb{E}[\delta(X_{t+1}, Y_{t+1})] = \delta(x, y) = 1$. In fact, on the $n$-cycle, $\delta(x + 1, y - 1) = \min(3, n - 3)$, which equals $0, 1, 2$ for $n = 3, 4, 5$ respectively, making the expectation $(n - 2)/4 < 1$.
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_2007_08293.not_counterexampleToCouplingTheorem_3_4_5` (`Errata.lean`) proves the exact expectation $(n - 2)/4 < 1$ for $n \in \{3, 4, 5\}$. The repaired `Papers.arxiv_2007_08293.counterexample_to_coupling_theorem` in `Papers/arxiv_2007_08293/StoppingMixing.lean` assumes `6 ≤ n`, where $\delta(x + 1, y - 1) = 3$ and equality $\mathbb{E}[\delta'] = 1$ holds.

3. **Missing `+ 2 ln 2` shift and `max 1 (ln(1/ε))` floor in Lemma 8 and Theorem 9 (`content/polymer_dynamics.tex:73-107`)**
   - **Literal discrepancy**: Both Lemma 8 (`content/polymer_dynamics.tex:73-87`) and Theorem 9 (`content/polymer_dynamics.tex:91-107`) write $\ln(\dots)^2 \ln(1/\varepsilon)$ without the $+ 2\ln 2$ additive shift inherited from Theorem 5 (notice inside $\ln(m \, d_{\max} / d_{\min})$ this can equal $\ln 1 = 0$ when $m = 1$ and $d_{\max} = d_{\min}$, and $\ln(m^2 Z_{\max}^2 f_{\max} / f_{\min}) \to 0$ as $w \to 0^+$ when $m = 1$), and without guarding $\ln(1/\varepsilon)$ near $\varepsilon = 1$.
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_2007_08293.not_mixing_literal` (`Errata.lean`) exhibits `singletonPolymerModel` (`m = 1, w = 2, f ≡ 1, ε = 1/2`), where `ln(m * dMax / dMin) = 0` while `kernelMixingTime ≥ 1`; `Papers.arxiv_2007_08293.not_markov_chain_literal` (`Errata.lean`) shows for every constant `C > 0` that small `w` with `ε = w / (2 * (1 + w))` yields `1 ≤ kernelMixingTime` while `C * (...) < 1`. The repaired mixing bounds `Papers.arxiv_2007_08293.mixing_finite`, `Papers.arxiv_2007_08293.mixing`, `Papers.arxiv_2007_08293.markov_chain_mixing_finite`, and `Papers.arxiv_2007_08293.markov_chain_mixing` (with `+ 2 * Real.log 2` and `max 1 (Real.log (1 / ε))`) are proved in `Papers/arxiv_2007_08293/PolymerDynamics.lean`.

4. **Exact size `= k` vs. cumulative `≤ k` in Lemma 25 (`content/appendix.tex:771-774`)**
   - **Literal discrepancy**: `content/appendix.tex:773` states Lemma 25 (citing Borgs–Chayes–Kahn–Lovász 2013, Lemma 2.1) for connected induced subgraphs containing $v$ with *at most* $k \in \mathbb{N}_{> 0}$ vertices, rather than *exactly* $k$ vertices. On $K_2$ (`Δ = 1, k = 2`), there is $1$ connected induced subset of exact size $2$ containing vertex $0$, whereas there are $2$ of size at most $2$, and $2 > e^2 / (2^{3/2} \sqrt{2\pi}) \approx 1.04$.
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_2007_08293.not_count_vertex_at_most_k` (`Errata.lean`, via `SimpleGraph.not_ncard_setOf_connected_induce_le_two_top_fin_two` in `PaperLib.Combinatorics.SimpleGraph.RootedConnectedRaney`) refutes the cumulative-size version on $K_2$. The exact-cardinality `Papers.arxiv_2007_08293.count_vertex` is proved in `Papers/arxiv_2007_08293/ExpanderPolymers.lean`, and all downstream sums in `ExpanderConditions.lean` sum over exact sizes $k \ge 1$ as in `content/appendix.tex:827`.

5. **Nonempty edge set hypothesis in Lemma 24 (`content/appendix.tex:756-766`)**
   - **Literal discrepancy**: On the edgeless $2$-vertex graph $K_2^c$ with $V_L = \{0\}, V_R = \{1\}$, the smallness condition $|S| \le |V_i|/2 = 1/2$ holds only for $S = \emptyset$, making `IsBipartiteAlphaExpander` hold vacuously for any $\alpha \in (0, 1)$, while both polymer sets $C^{(L)}, C^{(R)}$ are empty (`Z^{(L)} = Z^{(R)} = 1`) and $Z(K_2^c, \lambda) = (1 + \lambda)^2$, violating $(1 - e^{-2})(1 + \lambda)^2 \le 2(1 + \lambda)$ for $\lambda \ge e^{11/\alpha}$.
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_2007_08293.not_hc_alpha_edgeless` (`Errata.lean`) exhibits this on `⊥ : SimpleGraph (Fin 2)` with `α = 1/2` and `lam = Real.exp 22`. The repaired `Papers.arxiv_2007_08293.hc_alpha` in `Papers/arxiv_2007_08293/ExpanderPolymers.lean` includes the non-triviality assumption `G.edgeSet.Nonempty` (satisfied by $K_2$ and every bipartite $\alpha$-expander with $|V_L| \ge 2$ or $|V_R| \ge 2$).

6. **Minimum degree `2 ≤ Δ` for `exp (O(k log Δ))` in Lemma 26 (`content/appendix.tex:784-788`)**
   - **Literal discrepancy**: `content/appendix.tex:785-788` states that all connected vertex-induced subgraphs containing $v$ of size at most $k \in \mathbb{N}_{>0}$ can be enumerated in time $e^{\mathcal{O}(k \log \Delta)}$ without excluding $\Delta = 1$ (or replacing $\log \Delta$ with $1 + \log \Delta$). At $\Delta = 1$ and $k = 2$ on $K_2$, there are two such subgraphs ($\{0\}$ and $\{0, 1\}$), so any valid enumerator outputs at least $2$ sets while $\exp(C \cdot 2 \cdot \ln 1) = 1 < 2$ for every constant $C \in \mathbb{R}$.
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_2007_08293.not_enum_vertex_deg_one` (`Errata.lean`) proves on `⊤ : SimpleGraph (Fin 2)` (`Δ = 1, k = 2`) that both any exact enumerator cardinality `out.card ≥ 2` and `enumRootedConnectedRuntime 1 2 ≥ 2` strictly exceed `Real.exp (C * 2 * Real.log 1) = 1` for all `C : ℝ`. The repaired `Papers.arxiv_2007_08293.enum_vertex` assumes `2 ≤ d`, while `Papers.arxiv_2007_08293.enumRootedConnectedRuntime_le_exp_one_add_log` (`Papers/arxiv_2007_08293/ExpanderPolymers.lean`) establishes the `1 + log d` bound for all `1 ≤ d`.

7. **Nonempty edge set and `2 ≤ Δ` for `(n/ε)^{O(log Δ)}` in Proposition 27 (`content/appendix.tex:792-796`)**
   - **Literal discrepancy**: `content/appendix.tex:794-795` states Proposition 27 for every bipartite $\alpha$-expander with $\Delta \in \mathbb{N}_{>0}$ and runtime $(n / \varepsilon)^{\mathcal{O}(\ln \Delta)}$. First, without `G.edgeSet.Nonempty`, the edgeless graph $K_2^c$ has $\Delta = 1$ and fails the underlying Lemma 24 approximation (`not_hc_alpha_edgeless`). Second, even on $K_2$ (`Δ = 1, n = 2`), $(n / \varepsilon)^{C \ln 1} = 1$ for every constant $C \in \mathbb{R}$, whereas any nontrivial algorithm (and specifically the FPRAS witness `hcApproxAlg` produced by `hc_appx_of_one_le_deg`) runs in time at least $2$ steps ($3 \le \mathrm{time}$).
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_2007_08293.not_hc_appx_deg_one` (`Errata.lean`) verifies all `1 ≤ Δ` expander hypotheses on `⊤ : SimpleGraph (Fin 2)` and proves `((2 : ℝ) / ε) ^ (C * Real.log 1) = 1 < (alg.time ε ω : ℝ)` both for the `hcApproxAlg` witness and for any `ProbAlg` taking at least `2` steps. The repaired `Papers.arxiv_2007_08293.hc_appx` assumes `G.edgeSet.Nonempty` and `2 ≤ Δ`, while `Papers.arxiv_2007_08293.hc_appx_of_one_le_deg` (`Papers/arxiv_2007_08293/BipartiteExpanders.lean`) proves the `(n / ε)^{O(1 + log Δ)}` bound for all `1 ≤ Δ` with `G.edgeSet.Nonempty`.

8. **Finite polymer space in exact `min`/`max` mixing bounds (`Lemma 8` and `Theorem 9`, `content/polymer_dynamics.tex:73-107`)**
   - The paper's statements of Lemma 8 and Theorem 9 write $\min_{\gamma \in \mathcal{C}}$ and $\max_{\gamma \in \mathcal{C}}$ over a countable polymer set $\mathcal{C}$. In Lean, `sInf`/`sSup` over an infinite `Countable C` can collapse to `0` or fail boundedness if $f$ or $z_\gamma$ is unbounded. Accordingly, `Papers.arxiv_2007_08293.mixing`, `mixing_finite`, `markov_chain_mixing`, and `markov_chain_mixing_finite` assume `[Finite C]` so the exact infima/suprema over `C` are positive and finite, while `Papers.arxiv_2007_08293.mixing_of_bounds` and `Papers.arxiv_2007_08293.markov_chain_mixing_of_bounds` (`Papers/arxiv_2007_08293/PolymerDynamics.lean`) prove the corresponding mixing-time bounds for arbitrary `Countable C` under explicit uniform bounds `zMin ≤ zWeight`, `dMin ≤ deltaAtom ≤ dMax`, and `fMin ≤ f ≤ fMax`.

9. **Oracle-cost model for real-weighted polymer operations (`Theorems 2, 3, 19`, and `Proposition 27`)**
   - Following Section 4 (`content/algorithmic.tex:8-24`), computational feasibility is formalized in the real-weighted oracle model `PolymerOracleAlg` (`Defs.lean`) using `Computability.ProbAlg` runtime counts (`gibbsSamplerAlg`, `approxPartitionAlg`, `truncGibbsSamplerAlg`, `truncApproxPartitionAlg`, `hcApproxAlg`), charging elementary random draws, clique-membership queries, incompatibility checks, real weight evaluations, and finite family updates at polynomial cost in `m` rather than bit-level Turing-machine arithmetic.

Combined non-vacuity witnesses confirming that all amended hypotheses are jointly inhabited on concrete mathematical objects (`Fin 2` lazy chain, $C_6$, `twoCompatPolymerModel`, and `K_{2,2}`) are provided in `Papers.arxiv_2007_08293.repaired_theorems_nonvacuous` (`Papers/arxiv_2007_08293/Errata.lean`).

## Source & Attribution

- **Title**: *Polymer Dynamics via Cliques: New Conditions for Approximations*
- **Author(s)**: Tobias Friedrich, Andreas Göbel, Martin S. Krejca, Marcus Pappik
- **Copyright**: Copyright © 2023 Tobias Friedrich, Andreas Göbel, Martin S. Krejca, and Marcus Pappik
- **Source**: https://arxiv.org/abs/2007.08293 (`arXiv:2007.08293v4`); DOI: https://doi.org/10.1016/j.tcs.2022.11.035; *Theoretical Computer Science* (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, theorems, lemmas, propositions, corollaries, observations, algorithms, remarks, and examples in `arXiv:2007.08293v4` (Sections 1–5 and Appendices A–E, including row 1 of Table 1 via `hc_appx`) are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems and zero `sorry`s. All algorithmic runtime bounds (`sampling_from_gibbs`, `appx_partition_function`, `sampling_trunc_of_enumBound`, `sampling_trunc`, `hc_appx_of_one_le_deg`, `hc_appx`) are stated uniformly over clique-cover size `m` (resp. graph size `n` and degree bound `Δ`) directly on the concrete public algorithms (`gibbsSamplerAlg`, `approxPartitionAlg`, `truncGibbsSamplerAlg`, `truncApproxPartitionAlg`, `hcApproxAlg`). Seven minor literal discrepancies in theorem/example hypotheses and asymptotic expressions are refuted by standard-Lean-axioms counterexamples in `Papers.arxiv_2007_08293.Errata` and proved under adjusted formulations (see `## Formalization Notes`). Rows 2–4 of Table 1 (`content/introduction.tex:197-208`) summarize comparative parameter ranges for Potts, unbalanced bipartite hard-core, and perfect-matching models discussed informally at `content/appendix.tex:878-880` without standalone theorems in the paper.

## TeX-to-Lean Correspondence

| Compiled TeX Item | Source Location | Lean Declaration(s) (`Papers.arxiv_2007_08293`) |
| --- | --- | --- |
| Polymer model, families, Eq. (1), Eq. (2) | `content/introduction.tex:26-40` | `PolymerModel`, `IsPolymerFamily`, `PolymerFamily`, `partitionFunction`, `gibbsPMF`, `gibbsMeasure` |
| Condition 1 (Clique Dynamics) | `content/introduction.tex:87-93` | `SatisfiesPMC` |
| Theorem 2 (Gibbs Sampling) | `content/introduction.tex:143-157`, `content/appendix.tex:517-546` | `gibbsSamplerAlg`, `sampling_from_gibbs`, `sampling_from_gibbs_explicit` |
| Theorem 3 (Partition Function Approximation) | `content/introduction.tex:161-167`, `content/appendix.tex:634-638` | `approxPartitionAlg`, `appx_partition_function`, `appx_partition_function_explicit` |
| Condition 4 (Clique Truncation) | `content/introduction.tex:175-182` | `SatisfiesCTC` |
| Approximate sampling & randomized `ε`-approximation | `content/preliminaries.tex:5-15` | `IsEpsApproxDist`, `IsRandEpsApprox` |
| Restricted models, cliques, clique covers | `content/preliminaries.tex:66-78` | `RestrictedFamily`, `restrictedPartitionFunction`, `restrictedGibbsPMF`, `IsPolymerClique`, `CliqueCover`, `zMax` |
| Mixing time `τ_M(ε)` | `content/preliminaries.tex:84` | `kernelMixingTime` |
| Theorem 5 (Exponential-potential mixing; Eq. (3), Eq. (4)) | `content/preliminaries.tex:88-111`, `content/appendix.tex:172-328` | `exp_potential`, `exp_potential_asymptotic` |
| Definition 6 (Polymer Clique Dynamics) | `content/polymer_dynamics.tex:6-27` | `cliqueStepTarget`, `cliqueStepPMF`, `cliqueDynamicsPMF`, `cliqueDynamicsKernel` |
| Transition & detailed balance identities (Eq. (19)) | `content/polymer_dynamics.tex:49-62`, `content/appendix.tex:342-357` | `cliqueDynamics_transitions`, `cliqueDynamicsPMF_insert`, `cliqueDynamicsPMF_erase`, `cliqueDynamicsPMF_detailedBalance` |
| Lemma 7 (Ergodicity & Convergence) | `content/polymer_dynamics.tex:66-69`, `content/appendix.tex:334-363` | `convergence`, `cliqueDynamicsKernel_isIrreducible`, `cliqueDynamicsKernel_isAperiodic`, `cliqueDynamicsKernel_invariant_gibbsMeasure` |
| Lemma 8 (Clique Dynamics Mixing Time) | `content/polymer_dynamics.tex:73-87`, `content/appendix.tex:365-491` | `mixing`, `mixing_finite`, `mixing_of_bounds`, `mixing_isEpsApproxDist` |
| Theorem 9 (Main Mixing Theorem) | `content/polymer_dynamics.tex:91-107` | `markov_chain_mixing`, `markov_chain_mixing_finite`, `markov_chain_mixing_of_bounds`, `markov_chain_mixing_isEpsApproxDist` |
| Definition 10 (Fernández–Procacci Condition) | `content/polymer_dynamics.tex:112-118` | `SatisfiesFPC` |
| Proposition 11 (FPC implies PMC) | `content/polymer_dynamics.tex:126-129`, `content/appendix.tex:493-512` | `comparison_fpc_pmc`, `satisfiesFPC_implies_satisfiesSPMC`, `satisfiesSPMC_implies_satisfiesPMC` |
| Computational feasibility | `content/algorithmic.tex:8-24` | `PolymerOracleAlg` |
| Observation 12 (Strong PMC, Eq. (5)) | `content/algorithmic.tex:52-60` | `SatisfiesSPMC`, `spmc_implies_pmc_and_zMax_le_two`, `spmc_implies_zMax_le_two`, `spmc_implies_restrictedPartitionFunction_le_two` |
| Self-reducibility prefixes & Eq. (6) | `content/algorithmic.tex:121-145` | `selfReducibilityPrefix`, `selfReducibilityRatio`, `selfReducibility_prod_eq`, `selfReducibilityRatio_bounds`, `measureReal_restricted_prefix_eq` |
| Algorithm 1 (Partition Function Approximation) | `content/algorithmic.tex:148-161` | `approxPartitionAlg`, `approxPartitionEstimator`, `hatSigma` |
| Lemma 13 (Concentration Analysis; Eq. (21), Eq. (22)) | `content/algorithmic.tex:165-171`, `content/appendix.tex:549-632` | `appx_algo` |
| Definition 14 (Size Function) | `content/clique_truncation.tex:11-15` | `SizeFunction` |
| Definition 15 (Truncation) | `content/clique_truncation.tex:19-24` | `truncSet`, `truncTailSet`, `truncModel` |
| Lemma 16 (Clique Truncation; Eq. (7)) | `content/clique_truncation.tex:31-41`, `content/appendix.tex:643-667` | `clique_truncation` |
| Lemma 17 (CTC Tail Bound) | `content/clique_truncation.tex:57-66`, `content/appendix.tex:669-685` | `ctc_implies_tail_le` |
| Corollary 18 (Model Truncation) | `content/clique_truncation.tex:71-77` | `model_truncation` |
| Theorem 19 (Truncated Sampling & Counting) | `content/clique_truncation.tex:81-96`, `content/appendix.tex:687-725` | `truncGibbsSamplerAlg`, `truncApproxPartitionAlg`, `sampling_trunc`, `sampling_trunc_of_enumBound` |
| Example 20 (Cycle Coupling Counterexample) | `content/appendix.tex:27-59` | `counterexample_to_coupling_theorem`, `counterexample_nonadjacent_obstruction` |
| Theorem 21 (Greenberg Stopping; Eq. (8)–Eq. (10)) | `content/appendix.tex:65-119` | `greenberg_stopping`, `greenberg_stopping_integral_le` |
| Remark 22 (Filtration-to-Events Reduction) | `content/appendix.tex:125-137` | `filtrations_to_events` |
| Definition 23 (Bipartite `α`-Expander) | `content/appendix.tex:732-736` | `IsBipartiteAlphaExpander` |
| Hard-core polymer models `P^{(L)}, P^{(R)}` | `content/appendix.tex:738-753` | `hcPartitionFunction`, `hcPolymer`, `hcPolymerModel`, `hcSidePartition` |
| Lemma 24 (Expander Polymer Approximation) | `content/appendix.tex:756-766` | `hc_alpha` |
| Lemma 25 (Rooted Connected Subgraph Count) | `content/appendix.tex:771-774` | `count_vertex`, `count_vertex_finset` |
| Lemma 26 (Rooted Connected Subgraph Enumeration) | `content/appendix.tex:784-788` | `enumRootedConnected`, `enum_vertex`, `enumRootedConnectedRuntime_le_exp_one_add_log` |
| Proposition 27 (Hard-Core Expander FPRAS) | `content/appendix.tex:792-868` | `hcApproxAlg`, `hc_appx`, `hc_appx_of_one_le_deg`, `hcCliqueCover`, `hcSizeFunction`, `hcPolymerModel_satisfiesSPMC`, `hcPolymerModel_satisfiesCTC` |

### Literal Discrepancy Counterexamples (`Errata.lean`)

| Source Claim Refuted Literally | Source Location | Lean Disproof Declaration |
| --- | --- | --- |
| Theorem 5 (unrepaired `ε → 1⁻` / no ceiling) | `content/preliminaries.tex:88-111` (line 105) | `not_exp_potential_literal` |
| Example 20 (cycle length `n ∈ {3, 4, 5}`) | `content/appendix.tex:27-47` | `not_counterexampleToCouplingTheorem_3_4_5` |
| Lemma 8 (missing `+ 2 ln 2` and `max 1`) | `content/polymer_dynamics.tex:73-87` | `not_mixing_literal` |
| Theorem 9 (missing `+ 2 ln 2` and `max 1`) | `content/polymer_dynamics.tex:91-107` | `not_markov_chain_literal` |
| Lemma 25 (cumulative `≤ k` instead of exact `= k`) | `content/appendix.tex:771-774` | `not_count_vertex_at_most_k` |
| Lemma 24 (missing `G.edgeSet.Nonempty`) | `content/appendix.tex:756-766` | `not_hc_alpha_edgeless` |
| Lemma 26 (missing `2 ≤ Δ` for `O(k log Δ)`) | `content/appendix.tex:784-788` | `not_enum_vertex_deg_one` |
| Proposition 27 (missing `2 ≤ Δ` for `(n/ε)^{O(ln Δ)}`) | `content/appendix.tex:792-796` | `not_hc_appx_deg_one` |

## Module Map

### Paper Modules (`Papers.arxiv_2007_08293`)
- `Papers/arxiv_2007_08293/TotalVariationAndStopping.lean` — probability total variation distance (`probTvDist`) on canonical `MeasureTheory.tvDist` and truncated stopping-time optional stopping helpers (`minStoppingTime`, `submartingale_integral_stoppedValue_min_ge`).
- `Papers/arxiv_2007_08293/Defs.lean` — abstract polymer models (`PolymerModel`), restricted families, clique covers (`CliqueCover`), mixing conditions (`SatisfiesPMC`, `SatisfiesSPMC`, `SatisfiesFPC`), size truncation (`SizeFunction`, `truncSet`, `truncModel`, `SatisfiesCTC`), polymer clique dynamics (`cliqueDynamicsKernel`, `kernelMixingTime`), computational feasibility (`PolymerOracleAlg`), bipartite `α`-expanders (`IsBipartiteAlphaExpander`, `hcPolymerModel`), and non-vacuity witnesses.
- `Papers/arxiv_2007_08293/StoppingMixing.lean` — Greenberg-style multiplicative drift stopping-time theorem (`greenberg_stopping`, Theorem 21), event-to-filtration reduction (`filtrations_to_events`, Remark 22), repaired exponential-potential mixing theorem (`exp_potential`, `exp_potential_asymptotic`, Theorem 5), and lazy cycle counterexample (`counterexample_to_coupling_theorem` for `6 ≤ n`, Example 20).
- `Papers/arxiv_2007_08293/PolymerDynamics.lean` — exact transition identities and detailed balance (`cliqueDynamics_transitions`), ergodicity and total-variation convergence (`convergence`, Lemma 7), repaired mixing bounds (`mixing`, Lemma 8; `markov_chain_mixing`, Theorem 9), Fernández–Procacci comparison (`comparison_fpc_pmc`, Proposition 11), and strong mixing condition remarks (`spmc_implies_pmc_and_zMax_le_two`, Observation 12).
- `Papers/arxiv_2007_08293/Truncation.lean` — submultiplicativity of restricted partition functions, `clique_truncation` (Lemma 16), `ctc_implies_tail_le` (Lemma 17), `model_truncation` (Corollary 18), and preservation of mixing conditions under truncation.
- `Papers/arxiv_2007_08293/Sampling.lean` — uniform approximate Gibbs sampling theorem (`sampling_from_gibbs`, Theorem 2) on explicit `gibbsSamplerAlg` and clique-based self-reducibility identities (`selfReducibility_prod_eq`, `selfReducibilityRatio_bounds`).
- `Papers/arxiv_2007_08293/SelfReducibility.lean` — Chebyshev concentration for self-reducibility (`appx_algo`, Lemma 13) and uniform partition-function FPRAS (`appx_partition_function`, Theorem 3) on explicit `approxPartitionAlg` (Algorithm 1).
- `Papers/arxiv_2007_08293/Algorithmic.lean` — explicit uniform `[0, 1)` truncated clique sampler, uniform parameterized enumeration runtime bound (`sampling_trunc_of_enumBound`), and uniform truncated sampling/counting theorem (`sampling_trunc`, Theorem 19) on explicit `truncGibbsSamplerAlg` and `truncApproxPartitionAlg`.
- `Papers/arxiv_2007_08293/ExpanderPolymers.lean` — hard-core partition function approximation on bipartite `α`-expanders (`hc_alpha`, Lemma 24, repaired with `G.edgeSet.Nonempty`), exact-size rooted connected subgraph bound (`count_vertex`, Lemma 25), and explicit BFS rooted connected subgraph enumerator (`enumRootedConnected`, `enum_vertex`, Lemma 26).
- `Papers/arxiv_2007_08293/ExpanderConditions.lean` — verification of `SatisfiesSPMC` (via `k = 6` split) and `SatisfiesCTC` (via `k = 8` split) for the bipartite expander hard-core polymer models.
- `Papers/arxiv_2007_08293/BipartiteExpanders.lean` — explicit `(n / ε)^{O(ln Δ)}` FPRAS (`hcApproxAlg`, `hc_appx`, `hc_appx_of_one_le_deg`, Proposition 27) for the hard-core partition function on bipartite `α`-expanders and `K_{2,2}` non-vacuity witness (`bipartiteExpander_witness_k22`).
- `Papers/arxiv_2007_08293/Errata.lean` — standard-Lean-axioms disproofs of all seven literal source discrepancies and combined non-vacuity theorems (`repaired_theorems_nonvacuous`).

### Shared Upstream Library Additions (`PaperLib`)
- `PaperLib/Combinatorics/SimpleGraph/RootedConnectedRaney.lean` — Raney cyclic-shift division bound `k * #C_k(G, u) ≤ (d * k).choose (k - 1)` and Stirling upper bound `e^k d^(k - 1) / (k^(3/2) √(2π))` for exact-size rooted connected induced subgraphs (Borgs–Chayes–Kahn–Lovász 2013, Lemma 2.1), plus concrete positive and exact-cardinality sharpness witnesses (`K₁`, `K₂`, `K₄`).

## Verification

```bash
lake build
python3 .lake/packages/PaperLib/scripts/pre_commit.py
```
