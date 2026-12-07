# Towards a Theoretical Foundation of PID Control for Uncertain Nonlinear Systems

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Cheng Zhao, Lei Guo
- **Source**: `arXiv:2010.06864v2` (*Automatica* 142 (2022), 110360; DOI: `10.1016/j.automatica.2022.110360`)
- **Lean Namespace**: `Papers.arxiv_2010_06864` (`Papers/arxiv_2010_06864/*.lean`)

## Formalization Notes

The notes below record two minor typographical discrepancies encountered while formalizing Cheng Zhao and
Lei Guo, *Towards a Theoretical Foundation of PID Control for Uncertain Nonlinear Systems*,
`arXiv:2010.06864v2` (`PID_4.tex`). Neither affects the validity of
the paper's main control theorems (Theorems 3.1, 3.2, and 3.3).

### 1. Tuple Coordinate Order in Proposition 4.2 (`PID_4.tex`, line 358, `arXiv:2010.06864v2`)

- **Source statement**: Proposition 4.2 (`PID_4.tex`, line 358) begins with
  *"Assume that $(k_i, k_p, k_d) \in \Omega_{pid}$, then the following $3n \times 3n$ matrix is
  positive definite..."*, where the $(2, 2)$ block of $P$ in Eq. (9) (line 362)
  is $(2 k_p k_d \underline{b} - k_i) I_n$.
- **Observation**: In Definition 2, Eq. (3) (`PID_4.tex`, lines 193–201), $\Omega_{pid}$ is defined
  as a set of ordered triples $(k_p, k_i, k_d) \in \mathbb{R}_+^3$ satisfying
  $k_p^2 > 2 k_i k_d + \bar{k}(k_p, k_d)$ and $k_d^2 > k_p / \underline{b} + \bar{k}(k_p, k_d)$, and
  Theorem 3.1 (line 213), its proof (line 398), and Step 4 of Proposition 4.2's own proof (line 813)
  all write $(k_p, k_i, k_d) \in \Omega_{pid}$. If the transposed condition
  $(k_i, k_p, k_d) \in \Omega_{pid}$ in line 358 is read literally, then for $n = 1$,
  $L_1 = L_2 = 1/10$, $\underline{b} = 1$, $k_p = 1$, $k_i = 100$, and $k_d = 20$ (all strictly
  positive), $(k_i, k_p, k_d) = (100, 1, 20) \in \Omega_{pid}$ holds while the $(2, 2)$ entry of $P$
  is $2 k_p k_d \underline{b} - k_i = -60 < 0$, so $P$ is not positive definite.
- **Counterexample and amended statement**:
  - Counterexample: `Papers.arxiv_2010_06864.not_posDef_pidLyapunovP_of_swapped_omegaPID`
    (`Papers/arxiv_2010_06864/LyapunovMatrices.lean`).
  - Amended statements: `Papers.arxiv_2010_06864.posDef_pidLyapunovP` and
    `Papers.arxiv_2010_06864.exists_pid_common_lyapunov_decay`
    (`Papers/arxiv_2010_06864/LyapunovMatrices.lean`), using the intended membership hypothesis
    `(kp, ki, kd) ∈ omegaPID L₁ L₂ b_min`.

### 2. Initial Integral State `z_0(0)` in the Proof of Theorem 3.3 (`PID_4.tex`, lines 572–576, `arXiv:2010.06864v2`)

- **Source step**: In the proof of Theorem 3.3, Eq. (23) (`PID_4.tex`, lines 543–545), the
  shifted integral variable is defined by $z_0(t) = \int_0^t e(s)\,ds - u^* / k_i$, so
  $z_0(0) = -u^* / k_i$. Lines 572–576 subsequently write $z_0(0) = u^*$ and display the
  intermediate bound
  $\|x(t) - y^*\| \le \|z(t)\| \le M e^{-\lambda t} (\|x(0) - y^*\| + \|u^*\|)$ with
  $M = \sqrt{\lambda_{\max}(P) / \lambda_{\min}(P)}$.
- **Observation**: When $0 < k_i < 1$ and $u^* \neq 0$, $\|z(0)\| = \|u^*\| / k_i$ can exceed
  $\sqrt{\lambda_{\max}(P) / \lambda_{\min}(P)} \, \|u^*\|$: for instance, with $n = 1$, $L = 1$,
  $\underline{b} = 1$, $(k_p, k_i) = (3, 1/100) \in \Omega_{pi}$, $f(x, u) = x + u - 1 \in
  \mathcal{F}_{1, 1}$, $y^* = 0$ ($u^* = 1$), and $x(0) = 0$, at $t = 0$ one has $\|z(0)\| = 100$
  whereas $\sqrt{\lambda_{\max}(P) / \lambda_{\min}(P)} \le \sqrt{80} < 100$. Replacing $M$ by
  $\max\{M_1, M_1 / k_i\}$ with $M_1 = \sqrt{\lambda_{\max}(P) / \lambda_{\min}(P)}$ (exactly as in
  lines 486–487 of the proof of Theorem 3.1) restores the intermediate exponential bound, and the
  stated conclusion $\lim_{t \to \infty} x(t) = y^*$ of Theorem 3.3 holds without modification.
- **Counterexample and amended statement**:
  - Counterexample: `Papers.arxiv_2010_06864.not_norm_piErrorCurve_zero_le_sqrt_cond_of_small_ki`
    (`Papers/arxiv_2010_06864/PIRegulation.lean`).
  - Repaired intermediate bound and main theorem:
    `Papers.arxiv_2010_06864.pi_exponential_regulation_of_mem_omegaPI` and
    `Papers.arxiv_2010_06864.pi_global_regulation_of_mem_omegaPI`
    (`Papers/arxiv_2010_06864/PIRegulation.lean`).

## Source & Attribution

- **Title**: *Towards a Theoretical Foundation of PID Control for Uncertain Nonlinear Systems*
- **Author(s)**: Cheng Zhao, Lei Guo
- **Copyright**: Copyright © 2020 Cheng Zhao, Lei Guo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2010.06864v2 (`arXiv:2010.06864v2`); DOI: https://doi.org/10.1016/j.automatica.2022.110360; Automatica, 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, parameter-set geometry, auxiliary matrix and
global-inversion propositions, and closed-loop stabilization and regulation theorems of
`arXiv:2010.06864v2` (`PID_4.tex`) on Euclidean spaces `EuclideanSpace ℝ (Fin n)` and real matrix
algebras:

- **Uncertain plant spaces and stabilizing gain sets** (Sections 2.1–2.2, 3.1–3.3, and 6.2):
  Euclidean operator norms, matrix symmetrization $\mathrm{Sym}[P]$, extremal eigenvalues
  $\lambda_{\min}$ and $\lambda_{\max}$, partial Jacobians, the uncertain non-affine $C^1$ MIMO
  plant classes $\mathcal{F}_{L_1, L_2, \underline{b}}$,
  $\mathcal{F}_{L_1, L_2, \underline{b}, y^*}$, and $\mathcal{F}_{L, \underline{b}}$, the gain
  parameter regions $\Omega_{\mathrm{pid}}$, $\Omega_{\mathrm{pd}}$, $\Omega_{\mathrm{pi}}$, and
  $\Omega'_{\mathrm{pi}}$, openness, nonemptiness, unboundedness, semi-cone scaling (Remarks 3.1,
  3.5, and 3.6), strict inclusion $\Omega_{\mathrm{pi}} \subsetneq \Omega'_{\mathrm{pi}}$, and
  coupled two-dimensional non-affine MIMO plant witnesses with nonsymmetric input Jacobians.
- **Hadamard global inversion and equilibrium inputs** (Section 4, Theorem A1 and Proposition 4.1):
  Hadamard's global $C^1$ inverse theorem on $\mathbb{R}^n$, global $C^1$ diffeomorphism and
  surjectivity under $\mathrm{Sym}[\partial \Phi / \partial x] \ge R > 0$, existence and
  uniqueness of the equilibrium control input $u^*$ solving $f(y^*, 0, u^*) = 0$ (or
  $f(y^*, u^*) = 0$), and exact segment-averaged Jacobian factorizations of the shifted nonlinear
  dynamics.
- **Block Schur complements and common quadratic Lyapunov matrices** (Section 4, Propositions
  4.2–4.4; Section 6.1, Lemmas 6.1–6.3): block positive-definiteness criteria, positivity of the
  infimum of $\lambda_{\min}$ over nonempty compact sets, and uniform common quadratic Lyapunov
  inequalities $P A + A^{\mathsf{T}} P \le -\alpha I$ across all uncertain matrices satisfying the
  derivative bounds.
- **Global MIMO PID, PD, and PI regulation and scalar PI characterization** (Theorems 3.1, 3.2,
  3.3, and A2): global forward existence and uniqueness on $[0, \infty)$ together with uniform
  exponential regulation for MIMO PID control on $\Omega_{\mathrm{pid}}$ (Theorem 3.1), MIMO PD
  control on $\Omega_{\mathrm{pd}}$ (Theorem 3.2), and MIMO PI control on $\Omega_{\mathrm{pi}}$
  (yielding $\lim_{t \to \infty} x(t) = y^*$, Theorem 3.3, first part), together with the full
  scalar ($n = 1$) PI regulation characterization $(k_p, k_i) \in \Omega'_{\mathrm{pi}}$ across
  all spectral discriminant regimes (Theorem 3.3, with sufficiency via the two-dimensional
  Markus–Yamabe theorem, Theorem A2).

## Section-to-Module Mapping

| Paper Section (`PID_4.tex`, `arXiv:2010.06864v2`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §2.1–§2.2 Notations & Control System; §3.1–§3.3 Definitions 1–2, PD/PI spaces, Remarks 3.1, 3.5, 3.6; §6.2 Proof of Remark 3.1 | `Papers/arxiv_2010_06864/Defs.lean` | `Papers.arxiv_2010_06864.matOpNorm`, `Papers.arxiv_2010_06864.symmPart`, `Papers.arxiv_2010_06864.minEig`, `Papers.arxiv_2010_06864.maxEig`, `Papers.arxiv_2010_06864.jacobianMat`, `Papers.arxiv_2010_06864.funcSpacePID`, `Papers.arxiv_2010_06864.omegaPID`, `Papers.arxiv_2010_06864.funcSpacePD`, `Papers.arxiv_2010_06864.omegaPD`, `Papers.arxiv_2010_06864.funcSpacePI`, `Papers.arxiv_2010_06864.omegaPI`, `Papers.arxiv_2010_06864.omegaPIPrime`, `Papers.arxiv_2010_06864.isOpen_omegaPID`, `Papers.arxiv_2010_06864.smul_mem_omegaPID_of_one_le`, `Papers.arxiv_2010_06864.omegaPI_ssubset_omegaPIPrime`, `Papers.arxiv_2010_06864.coupledNonlinearPlant2D`, `Papers.arxiv_2010_06864.coupledPDPlant2D`, `Papers.arxiv_2010_06864.coupledPIPlant2D` |
| §4 Theorem A1, Proposition 4.1, equilibrium input $u^*$, and integral mean-value decompositions | `Papers/arxiv_2010_06864/HadamardDiffeo.lean` | `Papers.arxiv_2010_06864.hadamard_global_diffeomorph_iff`, `Papers.arxiv_2010_06864.isContDiffDiffeomorph_of_posDef_le_symmPart_jacobianMat`, `Papers.arxiv_2010_06864.surjective_of_posDef_le_symmPart_jacobianMat`, `Papers.arxiv_2010_06864.existsUnique_eq_zero_of_mem_funcSpacePID`, `Papers.arxiv_2010_06864.existsUnique_eq_zero_of_mem_funcSpacePI`, `Papers.arxiv_2010_06864.shiftedPlant2nd_decomposition_and_bounds`, `Papers.arxiv_2010_06864.shiftedPlant1st_decomposition_and_bounds` |
| §4 Propositions 4.2–4.4; §6.1 Lemmas 6.1–6.3 | `Papers/arxiv_2010_06864/LyapunovMatrices.lean` | `Papers.arxiv_2010_06864.fromBlocks_posDef_iff_schur`, `Papers.arxiv_2010_06864.fromBlocks_posDef_of_sq_matOpNorm_lt_mul_minEig`, `Papers.arxiv_2010_06864.pos_sInf_minEig_of_isCompact`, `Papers.arxiv_2010_06864.pidLyapunovP`, `Papers.arxiv_2010_06864.posDef_pidLyapunovP`, `Papers.arxiv_2010_06864.exists_pid_common_lyapunov_decay`, `Papers.arxiv_2010_06864.pdLyapunovP`, `Papers.arxiv_2010_06864.exists_pd_common_lyapunov_decay`, `Papers.arxiv_2010_06864.piLyapunovP`, `Papers.arxiv_2010_06864.exists_pi_common_lyapunov_decay` |
| §3.1 Theorem 3.1 (PID); §3.2 Theorem 3.2 (PD); §4 Proofs of Theorems 3.1–3.2 | `Papers/arxiv_2010_06864/PIDRegulation.lean` | `Papers.arxiv_2010_06864.existsUnique_isClosedLoopPIDSol`, `Papers.arxiv_2010_06864.pid_exponential_regulation`, `Papers.arxiv_2010_06864.pid_closedLoop_existsUnique_and_exponential_regulation`, `Papers.arxiv_2010_06864.existsUnique_isClosedLoopPDSol`, `Papers.arxiv_2010_06864.pd_exponential_regulation`, `Papers.arxiv_2010_06864.pd_closedLoop_existsUnique_and_exponential_regulation`, `Papers.arxiv_2010_06864.coupledNonlinearPlant2D_pid_global_regulation`, `Papers.arxiv_2010_06864.coupledPDPlant2D_pd_global_regulation` |
| §3.3 Theorem 3.3 (MIMO & scalar PI); §4 Theorem A2 & Proof of Theorem 3.3 | `Papers/arxiv_2010_06864/PIRegulation.lean` | `Papers.arxiv_2010_06864.markus_yamabe_planar_zero`, `Papers.arxiv_2010_06864.existsUnique_isClosedLoopPISol_of_mem_omegaPI`, `Papers.arxiv_2010_06864.pi_exponential_regulation_of_mem_omegaPI`, `Papers.arxiv_2010_06864.pi_global_regulation_of_mem_omegaPI`, `Papers.arxiv_2010_06864.pi_scalar_tendsto_of_mem_omegaPIPrime`, `Papers.arxiv_2010_06864.mem_omegaPIPrime_of_forall_isClosedLoopPISol_tendsto`, `Papers.arxiv_2010_06864.pi_scalar_global_regulation_iff_mem_omegaPIPrime`, `Papers.arxiv_2010_06864.nonAffineScalarPIWitness_pi_global_regulation` |

## Axioms

All declarations in `Papers.arxiv_2010_06864` (`Defs.lean`, `HadamardDiffeo.lean`,
`LyapunovMatrices.lean`, `PIDRegulation.lean`, and the MIMO PI and scalar PI necessity results in
`PIRegulation.lean`) use only the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with one external `PaperLib` `@[megatheorem]` dependency:

- `ODE.fessler_gutierrez_glutsyuk_markus_yamabe_two` (`PaperLib.Analysis.MarkusYamabe.FesslerGutierrez`):
  the two-dimensional Markus–Yamabe global asymptotic stability theorem (Glutsyuk 1994; Fessler
  1995; Gutierrez 1995), corresponding to Theorem A2 in `PID_4.tex`. Within this formalization, it
  is used strictly in `Papers/arxiv_2010_06864/PIRegulation.lean` for Theorem A2
  (`markus_yamabe_planar_zero*`) and the scalar ($n = 1$) PI sufficiency results on
  $\Omega'_{\mathrm{pi}}$ (`pi_scalar_existsUnique_and_tendsto_of_mem_omegaPIPrime`,
  `pi_scalar_tendsto_of_mem_omegaPIPrime`, `pi_scalar_global_regulation_iff_mem_omegaPIPrime`,
  `pi_scalar_exists_closedLoop_tendsto_iff_mem_omegaPIPrime`, and
  `nonAffineScalarPIWitness_pi_global_regulation`).

## Build and Verification

```bash
lake build --no-ansi -q Papers_arxiv_2010_06864
```
