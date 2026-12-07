# Formalization of `arXiv:2005.05965v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Continuation Method with the Trusty Time-stepping Scheme for Linearly Constrained Optimization with Noisy Data** by Xin-long Luo, Jia-hui Lv, and Geng Sun.

## Formalization Notes

The notes below record five statement clarifications, explicit regularity hypotheses, and algorithmic safeguards identified while formalizing `ptctr_bold.tex` (`arXiv:2005.05965v3`) in `Papers/arxiv_2005_05965/`, including two compiling Lean counterexamples on the paper's matrix and Euclidean carriers together with the corresponding sharp statements.

---

### 1. Omitted Factor of `2` in the Penalty Hessian Maximum-Eigenvalue Bound (Eq. (6))

- **Source location**: `ptctr_bold.tex` (`arXiv:2005.05965v3`), Section 1 (Eqs. (3) and (6), lines 206–207 and 233–243).
- **Note**: Eq. (3) computes the Hessian of the quadratic penalty objective $P_\sigma(x) = f(x) + \sigma \|A x - b\|^2$ as
  $$H_\sigma(x) = \nabla_{xx}^2 P_\sigma(x) = \nabla^2 f(x) + 2\sigma A^T A.$$
  When expanding $\mu_{\max}(H_\sigma(x)) = \max_{\|y\|=1} y^T H_\sigma(x) y$ in Eq. (6), the factor of $2$ multiplying $\sigma$ is omitted, asserting the identity
  $$\mu_{\max}(H_\sigma(x)) = \max_{\|y\|=1}\left(\sigma y^T A^T A y + y^T \nabla^2 f(x) y\right)
    \ge \sigma \mu_{\max}(A^T A) + \mu_{\min}(\nabla^2 f(x)).$$
  For $\sigma \ge 0$, the resulting lower bound $\sigma \mu_{\max}(A^T A) + \mu_{\min}(\nabla^2 f(x)) \le \mu_{\max}(H_\sigma(x))$ remains valid because $\sigma \mu_{\max}(A^T A) \le 2\sigma \mu_{\max}(A^T A)$, so the asymptotic condition-number divergence Eq. (7) holds, but the intermediate single-$\sigma$ identity in Eq. (6) is false whenever $\sigma \ne 0$ and $A \ne 0$.
- **Formal counterexample**: `Papers.arxiv_2005_05965.erratum1_penaltyHessian_single_sigma_ne_maxEigenvalue` (`Papers/arxiv_2005_05965/PenaltyAndFlow.lean`) constructs the instance $m = n = 2$, $A = \mathrm{diag}(1, 0)$ (satisfying $\mathrm{rank}(A) = 1 < \min\{m, n\}$), $b = 0$, $f(x) = \tfrac{1}{2}\|x\|^2$ ($C^\infty$), and $\sigma = 1$, for which $\mu_{\max}(H_1(x)) = 3 \ne 2 = \mu_{\max}(\nabla^2 f(x) + \sigma A^T A)$.
- **Amended statements**:
  - `Papers.arxiv_2005_05965.two_mul_sigma_maxEigenvalue_add_minEigenvalue_le_maxEigenvalue_penaltyHessian` proves the sharp lower bound $2\sigma \mu_{\max}(A^T A) + \mu_{\min}(\nabla^2 f(x)) \le \mu_{\max}(H_\sigma(x))$ for every $\sigma \in \mathbb{R}$.
  - `Papers.arxiv_2005_05965.sigma_maxEigenvalue_add_minEigenvalue_le_maxEigenvalue_penaltyHessian` and `Papers.arxiv_2005_05965.two_mul_sigma_maxEigenvalue_add_minEigenvalue_div_le_cond` derive both the printed $\sigma$ bound (for $\sigma \ge 0$) and the sharp $2\sigma$ condition-number lower bound, establishing Eq. (7) (`tendsto_penaltyHessian_cond_atTop`).

---

### 2. Inverted Collinearity Ratio and Missing Secant Factor in the BFGS Cholesky Proof (Eq. (40))

- **Source location**: `ptctr_bold.tex` (`arXiv:2005.05965v3`), Section 2.5 (lines 665–668, following Eq. (40)).
- **Note**: In the proof that the BFGS update
  $B_{k+1} = B_k - \frac{B_k s_k s_k^T B_k}{s_k^T B_k s_k} + \frac{y_k y_k^T}{y_k^T s_k}$
  is positive definite when $B_k = L_k L_k^T \succ 0$ and $y_k^T s_k > 0$, the text sets
  $\alpha_k = L_k^T s_k$ and $\beta_k = L_k^T z$ for $z \ne 0$, analyzes the Cauchy–Schwarz equality case $\beta_k = t \alpha_k$, and states:
  > "In this case, we have $s_k = t z$ since $\alpha_k = L_k^T s_k = t \beta_k = t L_k^T z$. Thus, we have $(z^T y_k)^2 / y_k^T s_k = t^2 > 0$."

  Two algebraic slips occur in this deduction:
  1. From $\beta_k = t \alpha_k$, i.e., $L_k^T z = t L_k^T s_k$, nonsingularity of $L_k^T$ yields $z = t s_k$ (with $t \ne 0$ since $z \ne 0$), rather than $s_k = t z$.
  2. Substituting $z = t s_k$ gives
     $$\frac{(z^T y_k)^2}{y_k^T s_k} = \frac{t^2 (s_k^T y_k)^2}{y_k^T s_k} = t^2 (y_k^T s_k) > 0,$$
     retaining the positive curvature factor $y_k^T s_k > 0$ rather than simplifying to $t^2$.
- **Formal counterexample**: `Papers.arxiv_2005_05965.erratum2_cholesky_cs_equality_counterexample` (`Papers/arxiv_2005_05965/SVDAndBFGS.lean`) exhibits $n = 2$, $B = L = I_2$, $s = (1, 0)^T$, $y = (2, 0)^T$, $z = (2, 0)^T$, and $t = 2$, satisfying $B \succ 0$, $B = L L^T$, $y^T s = 2 > 0$, $L^T z = t L^T s$, and $z \ne 0$, for which $s \ne t z$ and $(z^T y)^2 / (y^T s) = 8 \ne 4 = t^2$.
- **Formalized statement**: `Papers.arxiv_2005_05965.bfgs_cs_equality_repaired` (`Papers/arxiv_2005_05965/SVDAndBFGS.lean`) proves that whenever $B = L L^T$ is positive definite, $y^T s > 0$, $z \ne 0$, and $L^T z = t L^T s$, one has $t \ne 0$, $z = t s$, $(z^T y)^2 / (y^T s) = t^2 (y^T s) > 0$, and $z^T B_{k+1} z > 0$.

---

### 3. Explicit Regularity Hypotheses for Penalty Hessian Condition-Number Divergence (Eq. (7))

- **Source location**: `ptctr_bold.tex` (`arXiv:2005.05965v3`), Section 1 (Eqs. (3)–(7), lines 206–254).
- **Note**: Section 1 derives $\lim_{\sigma \to \infty} \mathrm{cond}_2(H_\sigma(x)) = \infty$ (Eq. (7)) from the eigenvalue bounds in Eqs. (5)–(6). To keep the spectral quotient $\max_i |\mu_i(H_\sigma(x))| / \min_i |\mu_i(H_\sigma(x))|$ well-defined with a strictly positive, uniformly bounded denominator and a growing numerator as $\sigma \to \infty$, three implicit non-degeneracy conditions are required:
  1. $0 < \mathrm{rank}(A)$ (if $A = 0$, then $H_\sigma(x) = \nabla^2 f(x)$ does not depend on $\sigma$);
  2. $0 < \max_j |\mu_j(\nabla^2 f(x))|$ (so the upper bound $M(x)$ in Eq. (5) is strictly positive);
  3. Debreu-type strict positivity $d^T \nabla^2 f(x) d > 0$ for all nonzero $d \in \ker(A)$, which ensures $H_\sigma(x) \succ 0$ and hence $\min_i |\mu_i(H_\sigma(x))| > 0$ for all sufficiently large $\sigma$. Without this condition, $H_\sigma(x)$ can remain singular for all $\sigma$ (for example, $n = 2$, $A = \mathrm{diag}(1, 0)$ with $\mathrm{rank}(A) = 1 < 2$, and $f(x) = x_0^2$, where $H_\sigma(x) = \mathrm{diag}(2 + 2\sigma, 0)$).
- **Formalized statement**: `Papers.arxiv_2005_05965.tendsto_penaltyHessian_cond_atTop` (`Papers/arxiv_2005_05965/PenaltyAndFlow.lean`) makes these hypotheses explicit as `hArank_pos : 0 < prob.A.rank`, `hArank_lt : prob.A.rank < n`, `hM_pos : 0 < maxAbsEig (hessianMatrix prob.f x) ...`, and `hpos : ∀ d, d ≠ 0 → prob.A.toEuclideanLin d = 0 → 0 < ⟪d, (hessianMatrix prob.f x).toEuclideanLin d⟫_ℝ`.

---

### 4. Explicit Null-Space Non-Triviality Guard for the Projector Norm (Eq. (17))

- **Source location**: `ptctr_bold.tex` (`arXiv:2005.05965v3`), Section 2.1 (Eqs. (16)–(17), lines 354–364).
- **Note**: Section 2.1 defines the orthogonal projector $P = I - A^T (A A^T)^{-1} A$ onto $\ker(A)$ (Eq. (16)) and records $\|P\|_2 = 1$ (Eq. (17)), implicitly assuming $m < n$ (more generally $\mathrm{rank}(A) < n$) so that $\ker(A) \ne \{0\}$. In the boundary case $m = n$ with $A$ invertible ($\mathrm{rank}(A) = n$), $\ker(A) = \{0\}$, $P = 0$, and $\|P\|_2 = 0 \ne 1$.
- **Formalized statement**: `Papers.arxiv_2005_05965.l2_opNorm_projMatrix_eq_one` (`Papers/arxiv_2005_05965/PenaltyAndFlow.lean`) makes this non-trivial null-space guard explicit via `hArank : A.rank < n`.

---

### 5. BFGS Update, Totalizations, and Time-Step Safeguards (Algorithm 1, Eqs. (29), (39), (68))

- **Source location**: `ptctr_bold.tex` (`arXiv:2005.05965v3`), Section 2.3 (Eq. (29), `ptctr_bold.tex:521-527`), Section 2.5 (Eq. (39), `ptctr_bold.tex:631-645`), Algorithm 1 (`ptctr_bold.tex:678-761`, line 747), and Section 3 (Lemma 2, Eq. (68), `ptctr_bold.tex:1040-1065`).
- **Note**: `Papers.arxiv_2005_05965.ptctrStep` (`Papers/arxiv_2005_05965/PtctrAlgorithm.lean`) applies `Optimization.bfgsUpdate` (Eq. (39)) unconditionally on every accepted step, matching Algorithm 1 (`ALGPTCTR`, `ptctr_bold.tex:747`) directly (while retaining `ptctrBfgsStep` as a standalone curvature-guarded helper). Matrix symmetry (`ptctrSeq_B_isSymm`) holds unconditionally along every trajectory, while hereditary positive definiteness (`ptctrSeq_B_posDef`) is proved under the Section 2.5 curvature condition $y_k^T s_k > 0$ (`ptctr_bold.tex:642-644`); Lemma 2 (`DTBOUND`) and Theorem 1 require only symmetry and boundedness $\|B_k\| \le M_B$. Five minor totalization, hypothesis, and constant conventions align Algorithm 1, Lemma 2, and Theorem 1 with total Lean definitions:
  1. **Initial time-step totalization (Algorithm 1)**: `Papers.arxiv_2005_05965.ptctrInitDt` (`Papers/arxiv_2005_05965/PtctrAlgorithm.lean`) returns $10^{-2}$ when $p_{g_0} = 0$ instead of relying on Mathlib's `1 / 0 = 0`, matching the continuous limit of $\min(10^{-2}, 1 / \|p_{g_0}\|)$ as $\|p_{g_0}\| \to 0^+$ and keeping $\Delta t_0 > 0$ unconditionally.
  2. **Reduction-ratio totalization (Eq. (29), Algorithm 1)**: `Papers.arxiv_2005_05965.ptctrRatio` returns $-1$ when the predicted quadratic reduction $q_k(x_k) - q_k(y)$ vanishes, and `ptctrStepRatio` (`Papers/arxiv_2005_05965/PtctrAlgorithm.lean`) returns $-1$ when the positive-definiteness guard `PtctrPDCond` fails, ensuring non-positive-definite or zero-denominator steps are rejected rather than accepted via `0 / 0 = 0`.
  3. **Explicit time-step threshold constant (Eq. (68), Lemma 2)**: `Papers.arxiv_2005_05965.abs_ptctrStepRatio_sub_one_le_eta1_of_dt_le` (`Papers/arxiv_2005_05965/GlobalConvergence.lean`) caps $\Delta t_k$ by $\min(M_d / (M_g + M_d M_B),\, 1 / (3 M_B))$ (strictly below $1 / (2 M_B)$ to guarantee `PtctrPDCond` and control the denominator $1 / \Delta t_k - M_B$), preserving the exact existential uniform lower bound of Lemma 2 (`ptctr_dt_lower_bound`) and global convergence in Theorem 1 (`ptctr_liminf_norm_pg_eq_zero`).
  4. **Explicit initial feasibility and termination tolerance (Lemma 2, Theorem 1)**: Following Section 2.4 (`ptctr_bold.tex:617`), which sets $x_0 = x_0^F$ before Section 3, `ptctr_dt_lower_bound`, `ptctr_liminf_norm_pg_le_eps`, and `ptctr_liminf_norm_pg_eq_zero` take `hx0 : prob.IsFeasible x₀` explicitly; Theorem 1 (`ptctr_liminf_norm_pg_eq_zero`, unlabeled in `ptctr_bold.tex:1075-1085`) assumes the non-terminating regime `params.eps = 0`, while `ptctr_liminf_norm_pg_le_eps` establishes $\liminf_{k \to \infty} \|p_{g_k}\| \le \epsilon$ for any $\epsilon \ge 0$ (`ptctr_bold.tex:725`).
  5. **Nonzero Hessian-approximation guard in Lemma 1 (`LBSOAM`) and differentiability in KKT predicates**: `ptctr_quadApprox_decrease_dir`, `ptctr_quadApprox_decrease`, and `ptctr_quadApprox_decrease_state` (`Papers/arxiv_2005_05965/PtctrAlgorithm.lean`) require `B ≠ 0` so `‖P g‖ / (3 ‖B‖)` does not collapse via division by zero (`x / 0 = 0`), while `ptctr_quadApprox_decrease_of_norm_le` and `ptctr_quadApprox_decrease_state_of_norm_le` prove the uniform `‖P g‖ / (3 M_B)` bound for any `‖B‖ ≤ M_B` with `M_B > 0` (including `B = 0`). Likewise, `IsFirstOrderKKT` and `IsApproxKKT` (`Papers/arxiv_2005_05965/PenaltyAndFlow.lean`) conjoin `DifferentiableAt ℝ prob.f x` so Mathlib's `gradient = 0` totalization at non-differentiable points is excluded.

## Source & Attribution

- **Title**: *Continuation Method with the Trusty Time-stepping Scheme for Linearly Constrained Optimization with Noisy Data* (preprint TeX title: *Continuation methods with the trusty time-stepping scheme for linearly constrained optimization with noisy data*)
- **Author(s)**: Xin-long Luo, Jia-hui Lv, Geng Sun
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: [arXiv:2005.05965v3](https://arxiv.org/abs/2005.05965) (`ptctr_bold.tex`, updated 2020-10-31); arXiv `math.NA` (2020)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication — [License Deed](https://creativecommons.org/publicdomain/zero/1.0/) | [Legal Code](https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see [legal code](https://creativecommons.org/publicdomain/zero/1.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2005_05965/*.lean`) and companion documentation (`README.md`) are an AI-generated mathematical formalization adapted from the source preprint.
- **Non-Endorsement**: No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers the mathematical definitions, dynamical-system derivations, linear-algebraic and quasi-Newton building blocks, Algorithm 1 (`ALGPTCTR`, Ptctr), global convergence theorems (Lemmas 1–2 and Theorem 1), visual-inertial navigation formulation, and Appendix A benchmark problems (Examples 1–10) of `arXiv:2005.05965v3` (`ptctr_bold.tex`). Empirical MATLAB R2018a CPU runtime measurements comparing `Ptctr`, `fmincon` (SQP), `fminunc` (PFM), and `ode15s` in Section 4 (Tables 1–4 and Figures 1, 2, 4, and 5) are empirical software benchmarks rather than mathematical theorems and lie outside formal proof scope.

All declarations in `Papers.arxiv_2005_05965` are proved in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s, no external axioms, and no open-conjecture hypotheses. Five statement notes, explicit regularity guards, and algorithmic conventions for `arXiv:2005.05965v3` are documented with compiling counterexamples and sharp statements in `## Formalization Notes`.

## Module and Source Map

| Source section / item | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1 (Eqs. (1)–(7), `ptctr_bold.tex:157-254`) | `Papers/arxiv_2005_05965/PenaltyAndFlow.lean` | `LinearEqProblem`, `IsFeasible`, `feasibleSet`, `IsLocalSolution`, `IsGlobalSolution`, `FullRowRank`, `penaltyObj`, `hessianMatrix`, `penaltyHessian`, `maxAbsEig`, `minAbsEig`, `minEigenvalue_hessianMatrix_le_penaltyHessian`, `minAbsEig_penaltyHessian_le`, `two_mul_sigma_maxEigenvalue_add_minEigenvalue_le_maxEigenvalue_penaltyHessian`, `erratum1_penaltyHessian_single_sigma_ne_maxEigenvalue`, `tendsto_penaltyHessian_cond_atTop` |
| Section 2.1 (Eqs. (8)–(17), Remarks 1–2, `ptctr_bold.tex:299-395`) & Section 4.1 (Eqs. (80)–(81), `ptctr_bold.tex:1248-1256`) | `Papers/arxiv_2005_05965/PenaltyAndFlow.lean` | `lagrangian`, `hasGradientAt_lagrangian`, `IsFirstOrderKKT`, `IsApproxKKT`, `multiplierMap`, `projMatrix`, `isHermitian_projMatrix`, `projMatrix_mul_self`, `eigenvalues_projMatrix_zero_or_one`, `l2_opNorm_projMatrix_eq_one`, `multiplierMap_eq_and_hasDerivWithinAt_proj_of_dae`, `feasible_along_projFlow`, `antitoneOn_obj_projFlow` |
| Sections 2.2, 2.4 & 2.5 (Eqs. (23)–(27), (31)–(40), `ptctr_bold.tex:400-669`) | `Papers/arxiv_2005_05965/SVDAndBFGS.lean` | `projectToAffine`, `projectToAffine_isUniqueMin`, `projectToAffine_add_eq`, `kerProjector_grad_eq`, `reducedU`, `reducedV`, `reducedSigma`, `reducedRhs`, `kerProjector_eq_one_sub_reducedV_mul_transpose`, `isLeastSquaresSol_iff_reducedV_transpose_eq`, `projectReduced`, `projectReduced_isUniqueMin`, `bfgsUpdate_isSymm_posDef_secant`, `dotProduct_bfgsUpdate_mulVec_via_cholesky`, `erratum2_cholesky_cs_equality_counterexample`, `bfgs_cs_equality_repaired` |
| Section 2.3 (Eqs. (28)–(30), `ptctr_bold.tex:497-538`), Algorithm 1 (`ALGPTCTR`, `ptctr_bold.tex:678-761`) & Section 3 Lemma 1 (`LBSOAM`, Eqs. (41)–(52), `ptctr_bold.tex:776-908`) | `Papers/arxiv_2005_05965/PtctrAlgorithm.lean` | `PtctrParams`, `standardPtctrParams`, `ptctrQuadApprox`, `ptctrRatio`, `ptctrAdjustDt`, `ptctrInitDt`, `ptctr_quadApprox_sub_eq`, `ptctr_quadApprox_decrease_dir`, `ptctr_quadApprox_decrease`, `ptctr_quadApprox_decrease_of_norm_le`, `PtctrState`, `PtctrPDCond`, `ptctrSearchDir`, `ptctrTrialPoint`, `ptctrInit`, `ptctrStep`, `ptctrSeq`, `ptctrSeq_isLeastSquaresSol`, `ptctrSeq_isFeasible_of_consistent`, `ptctrSeq_B_isSymm`, `ptctrSeq_B_posDef`, `ptctrSeq_fVal_antitone`, `ptctr_example1_step0_witness` |
| Section 3 Lemma 2 (`DTBOUND`, Eqs. (53)–(68), `ptctr_bold.tex:919-1065`) & Theorem 1 (unlabeled in `ptctr_bold.tex:1075-1085`, Eqs. (69)–(79)) | `Papers/arxiv_2005_05965/GlobalConvergence.lean` | `constrainedSublevelSet`, `isCompact_constrainedSublevelSet`, `ptctrSeq_mem_constrainedSublevelSet`, `ptctrPDCond_of_lt_inv_two_mul`, `norm_ptctrSearchDir_le`, `abs_actual_sub_predicted_le`, `abs_ptctrStepRatio_sub_one_le_eta1_of_dt_le`, `ptctr_dt_lower_bound`, `ptctr_liminf_norm_pg_le_eps`, `ptctr_liminf_norm_pg_eq_zero` |
| Section 4.2 (Eqs. (82)–(93), Figure 3, `ptctr_bold.tex:1367-1711`) & Appendix A (Examples 1–10, `ptctr_bold.tex:1740-1856`) | `Papers/arxiv_2005_05965/NavigationAndTestProblems.lean` | `navObj`, `navBlockB`, `navBlockC`, `navMatrix`, `navRhs`, `NavFramePair`, `navPinholeProj`, `navNoisyPinholeProj`, `navTrueState`, `navRelScaleVec`, `rank_navMatrix_lt_of_deltaH_eq_zero`, `navTrj1`–`navTrj3`, `navBenchmarkLandmarks`, `rank_navBenchmarkPair_trj1_lt`–`rank_navBenchmarkPair_trj3_lt`, `testEx1Obj`–`testEx10Obj`, `testEx1Matrix`–`testEx10Matrix`, `testEx1Rhs`–`testEx10Rhs`, `testEx1Init`–`testEx10Init`, `testEx1Opt` |

## Verification

- Build: `lake build --no-ansi -q`
- Lint: `lake exe runLinter --no-build Papers.arxiv_2005_05965.PenaltyAndFlow Papers.arxiv_2005_05965.SVDAndBFGS Papers.arxiv_2005_05965.NavigationAndTestProblems Papers.arxiv_2005_05965.PtctrAlgorithm Papers.arxiv_2005_05965.GlobalConvergence Papers.arxiv_2005_05965.Umbrella`
- Module system: `lake exe module-system Papers.arxiv_2005_05965.PenaltyAndFlow Papers.arxiv_2005_05965.SVDAndBFGS Papers.arxiv_2005_05965.NavigationAndTestProblems Papers.arxiv_2005_05965.PtctrAlgorithm Papers.arxiv_2005_05965.GlobalConvergence Papers.arxiv_2005_05965.Umbrella`
- Axiom audit: `lake exe axioms --root Papers`
