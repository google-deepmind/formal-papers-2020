# A game of quantum advantage: linking verification and simulation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Daniel Stilck França and Raul Garcia-Patron, *A game of quantum advantage: linking verification and simulation* (`arXiv:2011.12173v1`). All compiled definitions, algorithms, lemmas, propositions, theorems, examples, and source-note counterexamples are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *A game of quantum advantage: linking verification and simulation*
- **Author(s)**: Daniel Stilck França, Raul Garcia-Patron
- **Copyright**: Copyright © 2020 Daniel Stilck França, Raul Garcia-Patron (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.12173 (`arXiv:2011.12173v1`); DOI: https://doi.org/10.22331/q-2022-06-30-753
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All definitions and theorems live in `namespace Papers.arxiv_2011_12173` across the standalone modules under `Papers/arxiv_2011_12173/`:

- `Papers/arxiv_2011_12173/Preliminaries.lean` — Binary strings `{0, 1}^n`, uniform distribution `𝒰`, total variation distance duality, Hoeffding sample certification and geometric union bound, Shannon/Rényi entropy inequalities, and normalized MAXCUT (`Example 2.1`).
- `Papers/arxiv_2011_12173/MirrorDescent.lean` — Gibbs distributions, Algorithm 1 (mirror descent), Lemma 3.1, Theorem 3.1, Algorithm 2 (rejection sampling), and Lemma 3.2.
- `Papers/arxiv_2011_12173/HaarMoments.lean` — Haar measure on `U(2^n)`, circuit output distribution `ν_U`, and exact 2nd and 4th Haar moments.
- `Papers/arxiv_2011_12173/UnitaryDesigns.lean` — Diamond norm and approximate unitary `t`-designs, Proposition A.1, Lemma 4.1, Theorem 4.1, and Theorem 2.1.
- `Papers/arxiv_2011_12173/DistinguishingUniform.lean` — Linear XEB / XHOG fidelity, Lemma 5.1, Lemma 5.2, Theorem 5.1, Theorem 2.2, and Lemma B.1.
- `Papers/arxiv_2011_12173/MatrixLogResolvent.lean`, `MatrixLogDeriv.lean`, `MatrixEntropy.lean` — Compact-interval resolvent representation of matrix `log`, Fréchet derivative of `tr(A log A)`, and the unconditional two-point matrix 2-entropy inequality.
- `Papers/arxiv_2011_12173/DepolarizingChannel.lean`, `DepolarizingSDPI.lean` — Canonical `n`-qubit local depolarizing channel `Φ_p^{⊗ n}`, `n`-qubit matrix 2-logarithmic Sobolev inequality, Stroock–Varopoulos inequality, and an unconditional proof of the Müller-Hermes–Stilck França–Wolf (2016) strong data processing inequality `S(Φ_p^{⊗ n}(ρ) ‖ I / 2^n) ≤ (1 - p)^2 S(ρ ‖ I / 2^n)`.
- `Papers/arxiv_2011_12173/NoisyDevices.lean` — Kraus-represented CPTP channels, Definition 6.1 (SDPI), computational-basis measurement channel and classical KL bridge, Theorem 6.1, Theorem 2.3, Eq. (23), and Example 2.3 (noisy MAXCUT).
- `Papers/arxiv_2011_12173/StabilizerStates.lean` — Hermitian Pauli strings, Clifford unitaries, tensor Hadamard `H^{⊗ n}`, stabilizer generators, Proposition C.1 over `𝔽_2^{2n}`, and non-degenerate joint-hypothesis non-vacuity witnesses.

## Formalized Results

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2011_12173` |
| :--- | :--- |
| Example 2.1 (`main.tex:342-348`) | `maxCutFn`, `maxCutFn_mem_Icc` |
| Example 2.2 (MAXCUT & mirror descent, `main.tex:362-369`) | `mirrorDescentDist`, `noisy_maxCut_gibbs_approximation` (at `p = 0`) |
| Theorem 2.1 (`main.tex:374-378`) | `distinguishing_implies_classical_simulation`, `distinguishing_poly_sampling_bound` |
| Theorem 2.2 (Distinguishing from uniform & HOG, `main.tex:389-396`) | `distinguishing_uniform_fools_xhog` |
| Theorem 2.3 (`main.tex:406-417`) | `noisy_circuit_localDepolarizing_complexity` |
| Example 2.3 (Noisy MAXCUT, `main.tex:420-426`) | `noisy_maxCut_gibbs_approximation` |
| TV duality (Eq. (3), `main.tex:446-457`) | `tvDist_eq_indicator_diff`, `tvDist_eq_sSup_expectVal_sub`, `tvDist_le_of_forall_expectVal_sub_lt` |
| Hoeffding certification & union bound (Eqs. (4)–(5), `main.tex:464-485`) | `empiricalMean`, `tvDist_ge_of_empirical_gap`, `hoeffding_empiricalMean_le`, `geom_tail_union_bound` |
| Shannon & Rényi entropy inequalities (`main.tex:487-500`) | `klBits_nonneg`, `tvDist_le_sqrt_two_mul_klBits`, `klBits_uniformBitString`, `shannon_le_numQubits`, `renyiEntropy_le_shannon`, `renyiTwoEntropy_le_shannon` |
| Approximate unitary `t`-design (`main.tex:502-514`) | `kronPow`, `twirlChannel`, `diamondNorm`, `IsApproxUnitaryDesign`, `isApproxUnitaryDesign_haar`, `circuitOutputDist` |
| Algorithm 1 (Eq. (7), `main.tex:532-564`) | `gibbsDist`, `mirrorDescentHamiltonian`, `mirrorDescentDist`, `runMirrorDescent`, `runMirrorDescent_spec` |
| Lemma 3.1 (Eq. (8), `main.tex:570-576`) | `mirrorDescent_klBits_le` |
| Theorem 3.1 (Eqs. (9)–(10), `main.tex:583-599`) | `mirrorDescent_tvDist_le`, `mirrorDescent_steps_le`, `mirrorDescent_terminates_tvDist_le`, `mirrorDescent_finset_converges` |
| Algorithm 2 (`main.tex:632-646`) & Lemma 3.2 (`main.tex:657-682`) | `rejectionRatio`, `rejectionOutputDist`, `rejectionSampling_correct`, `geometric_expected_trials`, `mirrorDescentM`, `mirrorDescent_rejectionRatio_eq`, `rejectionSampling_expectedTrials_le` |
| Lemma 4.1 (`main.tex:723-731`) | `entropy_lower_bound_approxTwoDesign` |
| Theorem 4.1 (Eqs. (11)–(12), `main.tex:733-762`) | `distinguishing_implies_classical_simulation`, `distinguishing_poly_sampling_bound` |
| Linear XEB / XHOG (Eqs. (13)–(14), `main.tex:787-802`) | `linearXEBFidelity`, `expectVal_circuitProb_eq_linearXEB` |
| Lemma 5.1 (`main.tex:815-843`) | `card_ge_of_renyiTwo_ge` |
| Lemma 5.2 (Eqs. (17)–(19), `main.tex:846-880`) | `from_distinguishing_to_hog` |
| Theorem 5.1 (From distinguishing to fooling XHOG, `main.tex:885-895`) | `distinguishing_uniform_fools_xhog` |
| Definition 6.1 (Strong data processing inequality, `main.tex:917-922`) | `QuantumChannel`, `QuantumChannel.IsDoublyStochastic`, `SatisfiesSDPI` |
| Local depolarizing SDPI (`main.tex:925-932`) | `localDepolarizing`, `localDepolarizing_sdpi`, `localDepolarizingChannel_satisfiesSDPI` |
| Noisy circuit output distribution (Eq. (22), `main.tex:938-948`) | `zeroState`, `computationalMeasureChannel`, `noisyCircuitState`, `noisyCircuitMeasuredState`, `noisyCircuitOutputDist` |
| Theorem 6.1 (`main.tex:950-992`) & Eq. (23) (`main.tex:995-997`) | `klBits_noisyCircuitOutputDist_le`, `noisy_circuit_mirrorDescent_complexity`, `noisy_circuit_localDepolarizing_complexity` |
| Proposition A.1 (Eq. (24), `main.tex:1013-1049`) | `haar_second_moment`, `haar_fourth_moment`, `approxTwoDesign_fourth_moment_le`, `approxTwoDesign_collision_prob_le`, `approxTwoDesign_shannon_entropy_ge` |
| Lemma B.1 (Eq. (25), `main.tex:1057-1093`) | `exists_binary_distinguisher_of_unitInterval` |
| Appendix C stabilizer distinguishing (`main.tex:1098-1117`) | `hermitianPauliString`, `IsCliffordUnitary`, `clifford_pauli_expect_mem`, `zString_distinguisher_gap`, `hadamardTensor`, `circuitOutputDist_hadamardTensor`, `hadamardTensor_no_nonidentity_zString`, `pauli_expect_pm_one_iff_mem_stabilizer` |
| Proposition C.1 (Eq. (26), `main.tex:1122-1135`) | `pauliVec`, `StabilizerGenerators`, `exists_nonidentity_zString_stabilizer_iff` |

## Formalization Notes

This formalization targets the staged `arXiv:2011.12173v1` manuscript (`main.tex`, 1141 lines), which uses `[0, 1]`-valued test functions `f : {0, 1}^n → [0, 1]`, mirror-descent step size `ε / 4`, one-step KL drop `ε² / 16`, and iteration bound `16 ε⁻² S(ν ‖ 𝒰)` (`main.tex:522-588`, `main.tex:951-967`, `main.tex:1058`). (Later revisions and the journal version `doi:10.22331/q-2022-06-30-753` affinely rescale test functions to `[-1, 1]`, changing the constants `4` and `16` to `2` and `8`, and add an additional appendix.)

Minor typographical discrepancies in the compiled source `main.tex` (`arXiv:2011.12173v1`) were noted and repaired with sharp statements while retaining compiling counterexamples to the literal printed expressions under standard Lean axioms:

1. **Factor of 2 in the dual total variation formula (`main.tex:447`, `main.tex:456`)**: The source prints `‖p - q‖_TV = 2 sup_A |p(A) - q(A)|` alongside the standard `1/2 ∑_x |p(x) - q(x)|` definition (`main.tex:442`). On two orthogonal point masses (disproved in `Papers.arxiv_2011_12173.not_tvDist_eq_two_mul_indicator_diff`), the right-hand side equals `2` while `‖p - q‖_TV = 1`. The sharp dual identity without the factor of 2 is proved in `tvDist_eq_indicator_diff` and `tvDist_eq_sSup_expectVal_sub`.
2. **Reversed kernel inclusion for quantum relative entropy (`main.tex:491`)**: The source prints `kern ρ ⊂ kern σ` as the finiteness condition for `D(ρ ‖ σ)`, reversing the standard support condition `supp ρ ⊆ supp σ` (`ker σ ⊆ ker ρ`, `Cslib.Quantum.SupportLE ρ σ`). For `ρ = |0⟩⟨0|` and `σ = I / 2` on one qubit, `ker ρ ⊈ ker σ` even though `D(|0⟩⟨0| ‖ I / 2) = 1` bit is finite (`Papers.arxiv_2011_12173.not_literal_kernel_inclusion_at_zero_state`).
3. **Rényi entropy prefactor (`main.tex:494`)**: The source prints `S_α(ν) = -(α / (α - 1)) log₂(∑_x ν(x)^α)` rather than `(1 / (1 - α)) log₂(∑_x ν(x)^α)`. On the uniform distribution over `{0, 1}^1` with `α = 2`, the literal formula evaluates to `2 > S(ν) = 1`, violating the monotonicity bound `S_α(ν) ≤ S(ν) ≤ n` stated at `main.tex:499` (`Papers.arxiv_2011_12173.not_literal_renyi_le_shannon`). The standard Rényi definition `renyiEntropy` satisfies `renyiEntropy_le_shannon` and `renyiTwoEntropy_le_shannon`.
4. **Sign typo in Proposition A.1 (`main.tex:1016`)**: The source prints `S(ν_U) ≥ n - log₂(2 - ε) + log₂(δ)` (with `2 - ε` instead of `2 + ε`), which reverses the perturbation sign in the fourth-moment bound `2 + 2^n (2^n + 1) η` (`main.tex:1046`). For `ε = 7 / 4` and `δ = 1 / 2`, the literal lower bound `1 - log₂(1/4) + log₂(1/2) = 2 > 1` fails on `n = 1` qubit (`Papers.arxiv_2011_12173.not_prop_lowershannon_literal_sub`). The sharp `2 + ε` bound is proved in `approxTwoDesign_shannon_entropy_ge` and yields Lemma 4.1 (`entropy_lower_bound_approxTwoDesign`) with `2 + ε = 3` at `ε = 1`.
5. **Equality versus inequality in Theorem 4.1 (`main.tex:741`, Eq. (12))**: Eq. (12) prints `‖ν_U - μ_t‖_TV = √(2(log₂ 3 - log₂ δ - t ε² / 16))` where the proof (`main.tex:750-762`) establishes `≤`. At `t = 0` and `δ = 1 / 2`, `‖ν_U - μ_0‖_TV ≤ 1 < √(2 (log₂ 3 + 1))` (`Papers.arxiv_2011_12173.not_thm_distinguishing_literal_eq`). The faithful `≤` conclusion is proved in `distinguishing_implies_classical_simulation`.
6. **Integer lattice `ℤ^{2n}` versus binary field `𝔽_2^{2n}` in Proposition C.1 (`main.tex:1123`, `main.tex:1125`, Eq. (26))**: Although the surrounding text (`main.tex:1119`) explicitly places generator vectors `(x_i, z_i)` in `𝔽_2^{2n}`, Proposition C.1 prints `ℤ^{2n}` and `{0} × ℤ^n`. Over `ℤ`, the 3-qubit commuting stabilizer generators with `x_0 = (1, 1, 0)`, `x_1 = (0, 1, 1)`, `x_2 = (1, 0, 1)` and `z_i = (1, 1, 1)` have `det([x_i]) = 2 ≠ 0`, so their `ℤ`-span intersects `{0} × ℤ^3` trivially even though `Z_0 Z_1 Z_2` stabilizes the state (`Papers.arxiv_2011_12173.not_prop_stabilizer_literal_int_span`). Proposition C.1 holds over `𝔽_2` (`ZMod 2`) and is proved in `exists_nonidentity_zString_stabilizer_iff`.
7. **Gibbs exponent and prefactor in Examples 2.2 and 2.3 (`main.tex:365`, `main.tex:425`)**: In Example 2.2 (`main.tex:365`), the Gibbs weight is printed as `(t / (4ε)) f_G(x)` instead of `(t ε / 4) f_G(x)` (from `t` mirror-descent updates of step `ε / 4`, `main.tex:544`). In Example 2.3 (`main.tex:425`), the inverse temperature bound is written as `β = ε⁻¹ (1 - p)^{2D+2} n`, omitting the factor `4` (from `t ≤ 16 ε⁻² (1 - p)^{2D+2} n` times `ε / 4`) and sign; `noisy_maxCut_gibbs_approximation` proves the sharp bound `|β| ≤ 4 (1 - p)^{2D+2} n / ε`.
