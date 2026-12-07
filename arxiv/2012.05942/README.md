# Convex Potential Flows: Universal Probability Distributions with Optimal Transport and Convex Optimization (`arXiv:2012.05942v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All citations below refer to compiled source lines in `main.tex`
and its `\input` appendices (`arXiv:2012.05942v2`, submitted 2020-12-10, updated 2021-02-23) by Chin-Wei Huang,
Ricky T. Q. Chen, Christos Tsirigotis, and Aaron Courville.

---

### 1. Twice Differentiability of ReLU-Convolved Densities (`appendix/softplus.tex`)

- **Source location**: Appendix B, Proposition 1 (lines 19–23) and proof (line 48) of
  `appendix/softplus.tex` (`arXiv:2012.05942v2`).
- **Note**: Proposition 1 states for an arbitrary probability density function $p$
  of a random variable with mean zero that $s := p * r$ is "at least twice differentiable", arguing
  on line 48 that "Twice differentiability follows from the differentiability of $F_p$." All
  softplus-type properties (`IsSoftplusType (softplusConv p)`), the integral representation
  $s(x) = \int_{-\infty}^x F_p(y)\,dy$, and continuous first differentiability ($s \in C^1(\mathbb{R})$
  with $s' = F_p$) hold unconditionally for every mean-zero $L^1$ probability density $p$.
  However, without a continuity hypothesis on $p$ (satisfied by all smooth densities and every entry
  of Table 4 in `appendix/softplus.tex`), the distribution function $F_p$ can have corner points
  where $s' = F_p$ is not differentiable: for the symmetric uniform density
  $p(y) = \frac{1}{2}\mathbf{1}_{[-1, 1]}(y)$, $p$ is a valid mean-zero $L^1$ probability density, yet
  $F_p$ has left derivative $1/2$ and right derivative $0$ at $x = 1$.
- **Lean counterexample**:
  - `Papers.arxiv_2012_05942.isMeanZeroPdf_uniformSymPdf`,
    `Papers.arxiv_2012_05942.not_differentiableAt_deriv_softplusConv_uniformSymPdf_one`,
    `Papers.arxiv_2012_05942.not_contDiff_two_softplusConv_uniformSymPdf`
    (`Papers/arxiv_2012_05942/Softplus.lean`).
- **Sharp repaired Lean theorems**:
  - Pointwise second derivative at continuity points of $p$:
    `Papers.arxiv_2012_05942.hasDerivAt_deriv_softplusConv_of_continuousAt`,
    `Papers.arxiv_2012_05942.differentiableAt_deriv_softplusConv_of_continuousAt`
    (`Papers/arxiv_2012_05942/Softplus.lean`).
  - Unconditional Proposition 1 conclusions and global $C^2(\mathbb{R})$ regularity under
    `Continuous p`:
    `Papers.arxiv_2012_05942.prop_softplus_conv_unconditional`,
    `Papers.arxiv_2012_05942.contDiff_two_softplusConv`,
    `Papers.arxiv_2012_05942.differentiable_deriv_softplusConv`,
    `Papers.arxiv_2012_05942.prop_softplus_conv`
    (`Papers/arxiv_2012_05942/Softplus.lean`).

---

### 2. Unbounded-Target Brenier Potential in the Proof of Theorem 3 (`appendix/universal_proof.tex`)

- **Source location**: Appendix C, proof of Theorem 3,
  `appendix/universal_proof.tex:117–124` (`arXiv:2012.05942v2`).
- **Proof-step discrepancy**: In the first paragraph of the proof of Theorem 3, for probability
  measures $\mu, \nu$ with finite second moments and $\mu \ll \mathrm{Leb}$, the proof asserts that
  Brenier's theorem produces a convex function $G : \mathbb{R}^d \to \mathbb{R}$ and applies
  Proposition 3 (`appendix/universal_proof.tex:47–50`) on compact cubes $[-n, n]^d$ to obtain ICNN
  potentials converging pointwise everywhere on $\mathbb{R}^d$ to $G$. When $\nu$ has unbounded
  support (for example, $\mu = \mathrm{Unif}([0, 1])$ and $\nu = \mathcal{N}(0, 1)$ on
  $\mathbb{R}$), both measures have finite second moments and $\mu \ll \mathrm{Leb}$, yet no
  globally finite real-valued convex function $G : \mathbb{R} \to \mathbb{R}$ can push $\mu$ to
  $\nu$: any such $G$ is locally Lipschitz on $[0, 1]$, so its gradient is bounded on $[0, 1]$ and
  cannot push $\mu$ onto a distribution with unbounded support. In general, Brenier's potential is
  extended-real valued ($G : \mathbb{R}^d \to (-\infty, +\infty]$) and takes $+\infty$ outside the
  source support (here $G(x) = +\infty$ outside $[0, 1]$).
- **Resolution**: In the second paragraph of the proof (`appendix/universal_proof.tex:125–140`),
  the paper truncates and redistributes $\mu, \nu$ onto bounded balls $B_k$. For any compactly
  supported target $\nu_k$ (contained in a ball of radius $R$), a globally finite $R$-Lipschitz
  convex Brenier potential $G_k : \mathbb{R}^d \to \mathbb{R}$ does exist via inf-convolution
  extension (`exists_convexOn_univ_brenier_of_bounded_target`). Applying the bounded-target ICNN
  approximation to the truncated pairs $(\mu_k, \nu_k)$ yields Theorem 3 in full generality without
  extra hypotheses.
- **Lean counterexample**:
  - `Papers.arxiv_2012_05942.not_exists_convexOn_univ_gradient_hasLaw_gaussian`
    (`Papers/arxiv_2012_05942/Universality.lean`).
- **Sharp repaired Lean theorems**:
  - Bounded-target globally finite Brenier potential and bounded-target ICNN universality:
    `Papers.arxiv_2012_05942.exists_convexOn_univ_brenier_of_bounded_target`,
    `Papers.arxiv_2012_05942.exists_seq_icnnPotential_tendstoInDistribution_of_bounded`
    (`Papers/arxiv_2012_05942/Universality.lean`).
  - Full Theorem 3 and strongly convex CP-Flow universality:
    `Papers.arxiv_2012_05942.thm_cpflow_universal`,
    `Papers.arxiv_2012_05942.thm_cpflow_universal_cpFlow`
    (`Papers/arxiv_2012_05942/Universality.lean`).

---

### 3. Hessian Positive-Definiteness Step for Strictly Convex Potentials (`appendix/invertibility.tex`)

- **Source location**: Appendix A (`appendix/invertibility.tex:5–12`, especially line 7)
  (`arXiv:2012.05942v2`).
- **Proof-step discrepancy**: To verify that $f := \nabla F$ is injective when $F$ is $C^2$ and
  strictly convex, `appendix/invertibility.tex:7` asserts that the Hessian matrix
  $H := \nabla^2 F$ is symmetric positive definite everywhere ($z^\top H z > 0$ for every nonzero
  $z$). That intermediate claim fails even for smooth strictly convex potentials: for
  $F(x) = x_0^4 + x_1^4$ on $\mathbb{R}^2$, $F \in C^2(\mathbb{R}^2)$ and $F$ is strictly convex,
  yet $H(0) = 0$ vanishes identically.
- **Resolution**: Injectivity of $\nabla F$ holds directly for every differentiable strictly convex
  potential $F$ via first-order strict monotonicity
  $(x_1 - x_2)^\top (\nabla F(x_1) - \nabla F(x_2)) > 0$ (`injective_gradient_of_strictConvexOn`),
  without assuming $H \succ 0$ everywhere. Under strong convexity ($\alpha > 0$), $\nabla F$ is
  globally bijective and satisfies $\nabla F^* = (\nabla F)^{-1}$ both for general strongly convex
  potentials (`bijective_gradient_of_strongConvexOn`,
  `gradient_fenchelConjugate_gradient_of_strongConvexOn`) and for `cpPotential α F`
  (`bijective_cpFlow`, `cpFlowInv_eq_gradient_fenchelConjugate`, `fderiv_cpFlow_loewner_ge`,
  `det_fderiv_cpFlow_pos`).
- **Lean counterexample**:
  - `Papers.arxiv_2012_05942.not_posDef_hessian_quartic_zero`
    (`Papers/arxiv_2012_05942/Modeling.lean`).
- **Sharp repaired Lean theorems**:
  - `Papers.arxiv_2012_05942.inner_gradient_sub_pos_of_strictConvexOn`,
    `Papers.arxiv_2012_05942.injective_gradient_of_strictConvexOn`,
    `Papers.arxiv_2012_05942.surjective_gradient_of_strongConvexOn`,
    `Papers.arxiv_2012_05942.bijective_gradient_of_strongConvexOn`,
    `Papers.arxiv_2012_05942.hasGradientAt_fenchelConjugate_of_strongConvexOn`,
    `Papers.arxiv_2012_05942.gradient_fenchelConjugate_gradient_of_strongConvexOn`
    (`Papers/arxiv_2012_05942/Modeling.lean`).

## Source & Attribution

- **Title**: *Convex Potential Flows: Universal Probability Distributions with Optimal Transport and Convex Optimization*
- **Author(s)**: Chin-Wei Huang, Ricky T. Q. Chen, Christos Tsirigotis, Aaron Courville
- **Copyright**: Copyright © 2020 Chin-Wei Huang, Ricky T. Q. Chen, Christos Tsirigotis, Aaron Courville (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.05942 (`arXiv:2012.05942v2`, submitted 2020-12-10, updated 2021-02-23); arXiv cs.LG / math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

- **Theoretical scope**: Every mathematical definition, proposition, theorem, corollary, algorithm
  identity, and proof argument across Sections 2–5 and Appendices A–D of `arXiv:2012.05942v2` is
  formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ (Fin d)`,
  `Optimization.Ficnn`, `Real.softplus`, `Real.relu`, `TauCeti.IsMongeMinimizer`,
  `TauCeti.IsKantorovichOptimalTransportMap`, `MeasureTheory.TendstoInDistribution`,
  `MeasureTheory.levyProkhorovDist`, `ProbabilityTheory.hutchinsonEst`, and `Matrix.cgIterate`).
  In particular, `Modeling.lean` formalizes Appendix A (`appendix/invertibility.tex:1–27`),
  establishing strict-convexity injectivity (`injective_gradient_of_strictConvexOn`), strong-convexity
  bijectivity and Fenchel-conjugate inversion (`bijective_gradient_of_strongConvexOn`,
  `gradient_fenchelConjugate_gradient_of_strongConvexOn`), and positive-definite Hessian and
  invertibility for `cpPotential α F` under strong convexity $\alpha > 0$.
  Section 5's input-augmented ICNN architecture (`AugIcnn`, `main.tex:534–546`) and its convexity
  (`AugIcnn.convexOn_evalPotential`) are formalized, whereas empirical neural-network training
  experiments, benchmark tables, and Appendices E–F PyTorch implementation variants and training
  heuristics (reparameterized activation offsets/weights, hyperparameter choices, tabular/image NLL
  evaluations, GPU runtime/memory plots, and VAE ELBO benchmarks) are outside the scope of
  mathematical theorem proving.
- **Discrepancies documented in `## Formalization Notes`**: Three proof/hypothesis discrepancies
  (continuity of `p` for global $C^2$ regularity in Proposition 1, the unbounded-target real-valued
  Brenier step in the proof of Theorem 3, and the strict-convexity Hessian positive-definiteness
  step in Appendix A) are recorded with compiling genuine-carrier counterexamples and sharp amended
  theorems in `## Formalization Notes`.

---

## Module Structure

| Module | Scope |
|:--- |:--- |
| `Papers/arxiv_2012_05942/Defs.lean` | Softplus-type predicate (`IsSoftplusType`, Definition 1), ReLU scaling approximation, `ficnnPotential`, `IsIcnnPotential`, `AugIcnn`, `cpPotential`, `cpFlow`, `cpConjugateLoss`, and `quadraticCost` Monge bridge |
| `Papers/arxiv_2012_05942/Softplus.lean` | Appendix B (`appendix/softplus.tex:1–93`): `IsMeanZeroPdf`, `softplusConv`, `densityCdf`, Proposition 1 (`prop_softplus_conv_unconditional`, `prop_softplus_conv`, `isSoftplusType_softplusConv`, CDF integral, sharp `ContDiff ℝ 2` + `uniformSymPdf` counterexample), Logistic/Laplace/Gaussian softplus formulas (Table 4, `appendix/softplus.tex:69–84`) |
| `Papers/arxiv_2012_05942/Modeling.lean` | Sections 2–3 & Appendix A (`main.tex:146–151, 256–440`; `appendix/invertibility.tex:1–27`): strict-convexity injectivity (+ quartic Hessian counterexample), general and `cpPotential` strong monotonicity, coercivity, bijectivity, Fenchel conjugate inverse, positive-definite Hessian under strong convexity $\alpha > 0$, Jacobian change-of-variables (Equation (1)), Jacobi/adjugate/Rademacher Hutchinson gradient estimator (Equation (3)), CG exactness & exponential convergence (Equation (4), Algorithm 2), Sylvester & 1D sigmoidal flow equivalences (Equations (5)–(6)) |
| `Papers/arxiv_2012_05942/Approximation.lean` | Appendix C & Section 4 (`appendix/universal_proof.tex:17–110`, `main.tex:484–491`): Proposition 2 (`prop_maxout`, `prop_maxout_closedCube`) uniform approximation on cubes, width-1 ReLU-ICNN maxout ladder & Proposition 3 (`prop_icnn_density_convex`), compact cube exhaustion on `ℝ^d`, Theorem 2 (`thm_diff_convex_converge`) pointwise & a.e. gradient convergence, and `EReal` proper-convex counterexample |
| `Papers/arxiv_2012_05942/Universality.lean` | Sections 2 & 4, Appendix C (`main.tex:201–205, 496–500`; `appendix/universal_proof.tex:116–147`): Brenier's theorem (Theorem 1, `thm_brenier`), bounded-target real-valued Brenier potential (+ unbounded Gaussian counterexample), ball-truncation & uniform redistribution (`truncateRedistributeLaw`, `truncateRedistributeRV`), Lemma 1 of Huang et al., Theorem 3 (`thm_cpflow_universal`), and strongly convex bijective `cpFlow` corollary |
| `Papers/arxiv_2012_05942/Optimality.lean` | Section 4 & Appendix D (`main.tex:508–512`, `appendix/optimality_proof.tex:1–39`): Rüschendorf–Rachev Fenchel–Young covariance maximization & uniqueness, pointwise convex limit, Lévy–Prokhorov identification, Theorem 4 (`thm_optimal` & `thm_optimal_ereal`), non-convex sharpness counterexample, and `d = 2` anisotropic Gaussian joint witness |

---

## Source-to-Lean Traceability

| Source Item (`arXiv:2012.05942v2`) | Lean Declaration(s) | Status |
|:--- |:--- |:--- |
| Section 2, Equation (1): Change of Variables (`main.tex:146–151`) | `map_cpFlow_withDensity_eq`, `cpFlowDensity`, `cpFlowDensity_apply_cpFlow`, `cpFlowDensity_eq_det_fderiv_inv` | Formalized |
| Section 2, Equation (2) & Theorem 1: Brenier's Theorem (`main.tex:196–205`) | `thm_brenier`, `thm_brenier_withDensity`, `quadraticCost`, `mongeCost_quadraticCost_eq`, `isMongeMinimizer_quadraticCost_iff` | Formalized |
| Section 3.1 & Section 5: ICNN & Input-Augmented ICNN (`main.tex:262–268, 532–546`) | `ficnnPotential`, `IsIcnnPotential`, `convexOn_ficnnPotential`, `AugIcnn`, `AugIcnn.toFicnn`, `AugIcnn.convexOn_evalPotential` | Formalized |
| Section 3.1, Algorithm 1 & Footnote 1: CP-Flow Invertibility & Inversion (`main.tex:274–308`) | `bijective_cpFlow`, `cpFlowInv_eq_gradient_fenchelConjugate`, `cpPotential`, `cpFlow`, `cpConjugateLoss`, `strongConvexOn_cpPotential`, `inner_cpFlow_sub_ge`, `injective_cpFlow`, `existsUnique_isMinOn_cpConjugateLoss`, `surjective_cpFlow`, `cpFlowInv`, `cpFlowEquiv`, `isMinOn_sum_cpConjugateLoss_iff`, `fderiv_cpFlow_loewner_ge`, `det_fderiv_cpFlow_pos` | Formalized |
| Appendix A: Invertibility of CP-Flow (`appendix/invertibility.tex:1–27`) | `injective_gradient_of_strictConvexOn`, `bijective_gradient_of_strongConvexOn`, `gradient_fenchelConjugate_gradient_of_strongConvexOn`, `not_posDef_hessian_quartic_zero`, `bijective_cpFlow`, `cpFlowInv_eq_gradient_fenchelConjugate`, `fderiv_cpFlow_loewner_ge`, `det_fderiv_cpFlow_pos` | Repaired (see `## Formalization Notes` §3) |
| Section 3.2, Equations (3)–(4) & Algorithm 2: Unbiased `∇ log det H` Estimator & CG Surrogate (`main.tex:344–404`) | `deriv_log_det_eq_integral_rademacher`, `integral_deriv_cgSurrogateObj_eq_deriv_log_det`, `hasDerivAt_log_det`, `deriv_log_det_eq_inv_det_mul_deriv_det`, `inv_det_mul_deriv_det_eq_adjugate_trace`, `adjugate_trace_eq_inv_trace`, `trace_inv_mul_eq_integral_hutchinsonEst_rademacher`, `cgQuadObj`, `isMinOn_cgQuadObj_iff`, `existsUnique_isMinOn_cgQuadObj`, `cgIterate_eq_inv_mulVec`, `energyNorm_cgIterate_rate`, `cgSurrogateObj`, `hasDerivAt_cgSurrogateObj` | Formalized |
| Section 3.3, Equations (5)–(6): Sylvester & 1D Sigmoidal Flow Connections (`main.tex:412–440`) | `cpFlow_one_ficnnPotential_sylvester`, `softplusPotential1D`, `deriv_softplusPotential1D`, `deriv_softplusPotential1D_eq_abs_sign`, `monotone_deriv_softplusPotential1D` | Formalized |
| Section 4, Theorem 2 & Appendix C (`main.tex:484–491`, `appendix/universal_proof.tex:77–110`, Equation (10)) | `thm_diff_convex_converge`, `tendsto_gradient_of_convexOn_differentiableAt`, `ae_tendsto_gradient_of_convexOn_tendsto`, `ae_tendsto_gradient_toReal_of_mem_interior`; counterexample `exists_proper_ereal_convex_not_ae_differentiable` | Formalized |
| Appendix C, Proposition 2 (`appendix/universal_proof.tex:17–41`) | `prop_maxout`, `prop_maxout_closedCube`, `IsMaxout`, `closedCube`, `unitCube`, `convexContOn` | Formalized |
| Appendix C, Proposition 3 (`appendix/universal_proof.tex:47–74`) | `prop_icnn_density_convex`, `prop_icnn_density_convex_closedCube`, `prop_icnn_density_convex_relu`, `IsMaxout.isIcnnPotential_relu`, `rescaleFicnn`, `exists_isIcnnPotential_approx_relu_global`, `exists_seq_icnnPotential_tendsto` | Formalized |
| Section 4, Theorem 3 (Universality) & Appendix C (`main.tex:496–500`, `appendix/universal_proof.tex:116–147`) | `thm_cpflow_universal`, `thm_cpflow_universal_cpFlow`, `exists_convexOn_univ_brenier_of_bounded_target`, `exists_seq_icnnPotential_tendstoInDistribution_of_bounded`, `ballUniformMeasure`, `truncateRedistributeLaw`, `truncateRedistributeLaw_eq_withDensity`, `truncateRedistributeRV`, `ae_tendsto_truncateRedistributeRV`, `tendsto_truncateRedistributeLaw`, `tendstoInDistribution_of_ae_norm_sub_tendsto_zero`, `norm_map_truncateRedistributeRV_sub_gt_subset`, `measure_limsup_norm_map_truncateRedistributeRV_eq_zero`; counterexample `not_exists_convexOn_univ_gradient_hasLaw_gaussian` | Formalized (unbounded-target proof step noted in `## Formalization Notes` §2) |
| Section 4, Theorem 4 (Optimality) & Appendix D (`main.tex:508–512`, `appendix/optimality_proof.tex:1–39`) | `thm_optimal`, `thm_optimal_ereal`, `integral_norm_sub_sq_eq_moments_sub_two_inner`, `fenchelYoung_eq_of_convexOn_differentiableAt`, `integral_inner_le_via_fenchelConjugate`, `integral_inner_le_of_convex_gradient_hasLaw`, `ruschendorf_rachev_ae_eq_ereal`, `ruschendorf_rachev_ae_eq`, `convexOn_univ_of_tendsto`, `levyProkhorovDist_map_le_add`, `hasLaw_limit_of_ae_tendsto_and_tendstoInDistribution`, `exists_not_ae_eq_without_convex`, `exists_d2_cpflow_joint_witness` | Formalized |
| Appendix B, Definition 1 & ReLU rescaling (`appendix/softplus.tex:4–15`) | `IsSoftplusType`, `IsSoftplusType.continuous`, `IsSoftplusType.monotone`, `IsSoftplusType.tendstoUniformly_div_relu`, `isSoftplusType_softplus`, `isSoftplusType_relu` | Formalized |
| Appendix B, Proposition 1 (`appendix/softplus.tex:19–61`, Equations (8)–(9)) | `prop_softplus_conv`, `prop_softplus_conv_unconditional`, `isSoftplusType_softplusConv`, `softplusConv_eq_integral_Iic_densityCdf`, `contDiff_two_softplusConv`, `differentiable_deriv_softplusConv`, `IsMeanZeroPdf`, `softplusConv`, `densityCdf`, `tendsto_mul_densityCdf_atBot`, `tendsto_mul_one_sub_densityCdf_atTop`, `softplusConv_eq_integral_max`, `softplusConv_eq_mul_densityCdf_add_integral_Ioi`, `hasDerivAt_softplusConv`; counterexample `not_differentiableAt_deriv_softplusConv_uniformSymPdf_one` | Repaired (see `## Formalization Notes` §1) |
| Appendix B, Table 4 (`appendix/softplus.tex:69–84`) | `logisticPdf`, `softplusConv_logisticPdf`, `laplacePdf`, `softplusConv_laplacePdf`, `gaussianPdf`, `softplusConv_gaussianPdf_eq_erf`, `softplusConv_gaussianPdf_eq_intervalIntegral` | Formalized |
