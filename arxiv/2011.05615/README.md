# Hybrid Metric-Palatini Cosmology from Dynamical Symmetries (`arXiv:2011.05615v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *New cosmological solutions in hybrid metric-Palatini gravity from dynamical symmetries*
- **Author(s)**: Andronikos Paliathanasis
- **Copyright**: Copyright © 2020 Andronikos Paliathanasis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.05615 (`arXiv:2011.05615v2`); DOI: https://doi.org/10.1142/S0217732321501005; arXiv gr-qc (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

The notes below record mathematical and typographical discrepancies identified in the compiled LaTeX source of `arXiv:2011.05615v2` (*"New cosmological solutions in hybrid metric-Palatini gravity from dynamical symmetries"* by Andronikos Paliathanasis). Each item states the printed expression in `arXiv:2011.05615v2`, the amended formula formalized in Lean 4, and the compiling counterexample under the paper's standing assumptions. Three items (Notes 6, 7, and 8) expose unrepairable discrepancies in the source's Section 4 singularity/asymptotic claims and replace them with the formally proved real-domain results.

---

### 1. Conformal Ricci Tensor `Eq. (3)` and Inline Ricci Scalar Expression (Sec. 2)

- **Printed in `arXiv:2011.05615v2`**: For the conformally related metric $h_{\mu\nu} = f'(\mathcal{R}) g_{\mu\nu}$, `Eq. (3)` writes $f(\mathcal{R})$ in place of $\phi = f'(\mathcal{R})$ in every conformal-factor derivative and Hessian term; likewise the inline scalar display between `Eq. (5)` and `Eq. (6)` writes $\mathcal{R} = R + \frac{3}{2}\left(\left(\frac{f'(\mathcal{R})}{f(\mathcal{R})}\right)^2 - 2 f(\mathcal{R})_{;\kappa\lambda} g^{\kappa\lambda}\right)$, omitting the metric contraction on $(\partial\phi)^2$, mixing $f$ and $f'$, and carrying coefficient $-2$ instead of $-3/\phi$.
- **Amended form**: With $\phi = f'(\mathcal{R}) > 0$,
  $$\mathcal{R}_{\mu\nu} = R_{\mu\nu} + \frac{3}{2\phi^2}\phi_{,\mu}\phi_{,\nu} - \frac{1}{\phi}\phi_{;\mu\nu} - \frac{1}{2\phi}g_{\mu\nu}\Box_g\phi, \qquad g^{\mu\nu}\mathcal{R}_{\mu\nu} = R + \frac{3}{2\phi^2}g^{\mu\nu}\phi_{,\mu}\phi_{,\nu} - \frac{3}{\phi}\Box_g\phi.$$
- **Counterexample & Lean theorems**: `erratum_s03_flrw_counterexample` in `WitnessesAndErrata.lean` evaluates flat FLRW (`N = 1, a = 1`, `f(R) = R^2 / 4`, `φ(t) = 1 + t` at `t = 0`), where the printed `Eq. (3)` RHS with `F = f(R)` gives `3` against the true `(0, 0)` Ricci entry `3/2`, and the printed inline scalar expression gives `15/2` against `-(3/2)`. Proved conformal identities: `palatiniConformalMetric_ricciTensor`, `palatiniConformalMetric_scalarCurvature`, and `palatiniConformalMetric_ricci_gTrace` on arbitrary curved 4D manifolds (`BackgroundGeometry.lean`), plus `palatiniFLRWRicci_eq_conformal`, `palatiniMetric_ricci_gTrace_eq`, and `palatiniFLRWScalar_eq` on 4D flat FLRW (`HybridGravity.lean`).

---

### 2. Factor of `2` in Quadratic Killing–Potential Compatibility `Eq. (20)` (Sec. 3)

- **Printed in `arXiv:2011.05615v2`**: For $L = \frac{1}{2}\gamma_{ab}\dot{q}^a\dot{q}^b - V(q)$ (`Eq. (17)`) and $\Phi = K_{ab}\dot{q}^a\dot{q}^b - f(q)$ (`Eq. (21)`), `Eq. (20)` reads $K_{ab} V^{,b} + f_{,a} = 0$.
- **Amended form**: Differentiating $\Phi$ along Euler–Lagrange trajectories ($\ddot{q}^a_{\mathrm{cov}} = -V^{,a}$) yields $\dot{\Phi} = -(2 K_{ab} V^{,b} + f_{,a})\dot{q}^a$, requiring $2 K_{ab} V^{,b} + f_{,a} = 0$ (or equivalently $\Phi = \frac{1}{2} K_{ab}\dot{q}^a\dot{q}^b - f$).
- **Counterexample & Lean theorems**: `erratum_LB09_factor_two_counterexample` (`WitnessesAndErrata.lean`), specializing `Variational.harmonic_oscillator_factor_two_sharpness` (`PaperLib.Analysis.Variational.DynamicalNoether`) on the 1D harmonic oscillator `L = (1/2) q̇^2 - q^2/2` with `K = 1`, `f = -V`, where `K V' + f' = 0` holds without the factor `2` yet `Φ` varies between `t = 0` and `t = π / 2`. Repaired theory: `Variational.IsKillingPotentialPairOn` and `Variational.quadraticCharge_eq_of_killing`.

---

### 3. Inline Clairaut Dual `f_C(R)` for `V₁ = 0` (Sec. 3.1)

- **Printed in `arXiv:2011.05615v2`**: For $V_C(\phi) = V_0\sqrt{\phi}(1+\phi)$ ($V_1 = 0$), the inline text following `Eq. (25)` in Section 3.1 prints
  $$f_C(\mathcal{R}) = -\frac{1}{3}\mathcal{R} + \frac{2}{27 V_0^2}\mathcal{R}^3 + (\mathcal{R}^2 - 3 V_0^2)^{\frac{2}{2}},$$
  omitting the factor $\frac{2}{27 V_0^2}$ on the radical term and printing exponent $\frac{2}{2}$ ($=1$) instead of $\frac{3}{2}$.
- **Amended form**: $f_C(\mathcal{R}) = -\frac{1}{3}\mathcal{R} + \frac{2}{27 V_0^2}\mathcal{R}^3 + \frac{2}{27 V_0^2}(\mathcal{R}^2 - 3 V_0^2)^{3/2}$ for $\mathcal{R} > \sqrt{3} V_0 > 0$.
- **Counterexample & Lean theorems**: `erratum_fC_clairaut_counterexample` (`WitnessesAndErrata.lean`) verifies failure of the Clairaut ODE at `V₀ = 1, R = 2`, while `hasDerivAt_clairautFC_V1Zero` (`PotentialsAndSymmetries.lean`) proves `clairautFCV1Zero` solves it.

---

### 4. Omitted `a^5` Factor in Conservation Law `Φ_D` (`Eq. (29)`, Sec. 3.1)

- **Printed in `arXiv:2011.05615v2`**: `Eq. (29)` writes
  $$\Phi_D = \frac{a^2}{\sqrt{\phi}}\dot{a}\dot{\phi} - \left(\frac{2}{3} V_0 \sqrt{\phi}(1 + 2\phi) + \frac{V_1}{6} a^5 \frac{1 + 8\phi(1+\phi)}{\sqrt{1+\phi}}\right),$$
  omitting $a^5$ on the $V_0$ potential term.
- **Amended form**: Both potential terms carry $a^5$:
  $$\Phi_D = \frac{a^2}{\sqrt{\phi}}\dot{a}\dot{\phi} - a^5\left(\frac{2}{3} V_0 \sqrt{\phi}(1 + 2\phi) + \frac{V_1}{6}\frac{1 + 8\phi(1+\phi)}{\sqrt{1+\phi}}\right).$$
- **Counterexample & Lean theorems**: `erratum_phiD_missing_a5_counterexample` (`WitnessesAndErrata.lean`) shows the source expression `sourcePhiDPhase` has nonzero Poisson bracket (`5/6 ≠ 0`) with `hybridHamiltonian (potentialD 1 0)` at `z = (![1, 1], proj 0 + proj 1)` and `sourcePhiD` fails conservation along the `(uSolD 5 (-3) 0, vSolD 5 (-3) 0)` trajectory between `t = 1` and `t = 2`, while `conservedPhiD` and `phasePhiD` satisfy `conservedPhiD_eq_of_eulerLagrange` and `poissonBracket_hybridHamiltonian_phasePhiD` (`PotentialsAndSymmetries.lean`).

---

### 5. Leading-Order Balance Relation for `r_A(t)` (`Eqs. (35)` and `(38)`, Sec. 4.1)

- **Printed in `arXiv:2011.05615v2`**: `Eqs. (35)` and `(38)` write $V_0 = \frac{6}{r_0^6}$ for the $p = -1$ leading-order solution $r_A(t) = r_0(t - t_0)^{-1}$ of `Eq. (33)` ($\dot{r}^2 + \frac{\Phi_A}{4r^2} - \frac{V_0}{6}r^4 = 0$).
- **Amended form**: Substituting $r = r_0 \tau^{-1}$ gives $\dot{r}^2 - \frac{V_0}{6}r^4 = (r_0^2 - \frac{V_0}{6}r_0^4)\tau^{-4}$, so $V_0 = \frac{6}{r_0^2}$.
- **Counterexample & Lean theorems**: `erratum_rA_V0_power_counterexample` (`WitnessesAndErrata.lean`) refutes `HasLeadingOrderBalance` for `V₀ = 6 / r₀^6` at `r₀ = 2`, while `hasLeadingOrderBalance_reducedOdeA_neg_one`, `isARSConsistentUpTo_rA_laurent4`, and `exists_analytic_inv_sol_reducedOdeA` (`SolutionsA.lean`) establish the exact `V₀ = 6 / r₀^2` balance, resonance, `O(τ^{14})` expansion, and convergent analytic solution.

---

### 6. Real-Domain Obstruction for `V_A` (`Eqs. (36)`–`(37)` and Sec. 4.1 Text)

- **Printed in `arXiv:2011.05615v2`**: For the `p = 1/2` leading-order solution $r_B(t) = r_0 (t - t_0)^{1/2}$ with $\Phi_A = -r_0^4$ (`Eq. (36)`), `Eq. (37)` and the following text display $\theta_A(t) \simeq (t - t_0)^3$, $\theta_B(t) \simeq \ln(t - t_0) + \theta_1$, and infer $a_B(t) \simeq r_B(t)$ as $t \to t_0$.
- **Amended form and real-domain obstruction**: Integrating $\ddot{\theta} + 2\frac{\dot{r}}{r}\dot{\theta} = 0$ yields $\theta_B(t) = c\ln(t - t_0) + \theta_1$, whose conserved charge is $\Phi_A = 4 r_B^4 \dot{\theta}_B^2 = 4 c^2 r_0^4 \ge 0$. Over $\mathbb{R}$, $4 c^2 r_0^4 = -r_0^4 < 0$ has no real solution for any $r_0 \ne 0$ and $c \in \mathbb{R}$ (realizing $\Phi_A = -r_0^4$ would require $c = \pm i/2$, making $\phi = \tan^2\theta_B$ non-real). Moreover, for any real $c \ne 0$, $\cos(c\ln(t - t_0) + \theta_1)$ oscillates between $-1$ and $1$ without limit as $t \to t_0^+$, so $a_B(t) / r_B(t) = \cos(\theta_B(t)) \to 1$ also fails. For the $p = -1$ branch, the general leading angle $\theta_A(t) = c(t - t_0)^3 + \theta_1$ gives $\Phi_A = 36 c^2 r_0^4$ and $a_A(t) / r_A(t) \to \cos\theta_1$ ($1$ when $\theta_1 \in 2\pi\mathbb{Z}$).
- **Counterexample & Lean theorems**: `erratum_VA_thetaB_real_obstruction` (`WitnessesAndErrata.lean`) proves `4 c^2 r₀^4 ≠ -r₀^4` for all `r₀ ≠ 0, c : ℝ` (instantiated at `r₀ = 1, c = 1, t = 1` giving `4 ≠ -1`) and non-convergence of `cos(c ln(s - t₀) + θ₁) → 1` for every `c ≠ 0`; `thetaA_leading_sol`, `thetaB_leading_sol`, and `thetaB_real_obstruction` (`SolutionsA.lean`) record the exact real angular formulas and obstruction.

---

### 7. Power-Law, Linear, Constant, and Laurent Expansions for `V_B` (`Eqs. (44)`–`(46)` and Sec. 4.2)

- **Printed in `arXiv:2011.05615v2`**:
  1. Inline text after `Eq. (43)`: For $h_1 = 0$, prints $a(t) = \frac{24}{V_0}(t - t_0)^{-2}$ and $\psi(t) = \frac{24}{V_1}(t - t_0)^{-2}$.
  2. `Eqs. (44)`–`(45)`: Print Laurent expansions with leading term $\frac{24}{V_0}(t - t_0)^{-2} + a_6(t - t_0)^4 + \dots$, $a_6 = -\frac{V_0 h_1}{4032}$, and repeat $V_0$ instead of $V_1$ in `Eq. (45)` for $\psi$.
  3. Inline text after `Eq. (45)`: For $V_0 = 0$, prints $a(t) = h_1(t - t_0)$ (which collapses to $0$ when $h_1 = 0$).
  4. `Eq. (46)`: Prints conformal line-element prefactor $(t - t_0)^4$ for $h_1 = 0$ (interpreted as a dust-fluid universe).
- **Amended form**: For $6\dot{a}^2 - V_0 a^4 = h_1$ ($\ddot{a} - \frac{V_0}{3}a^3 = 0$, `Eqs. (42)`–`(43)`):
  1. When $h_1 = 0$ and $V_0 > 0$, exact solutions are $a(t) = \pm\sqrt{6/V_0}\,(t - t_0)^{-1}$ (and $\psi(t) = \pm\sqrt{6/V_1}\,(t - t_0)^{-1}$), giving conformal metric prefactor $(6/V_0)(t - t_0)^{-2}$.
  2. The ARS leading-order pole has $p = -1$, $V_0 = 6/a_0^2$, resonance $s = -1$, and step-4 Laurent series $a(\tau) = a_0 \tau^{-1} - \frac{h_1}{60 a_0}\tau^3 + \dots$.
  3. When $V_0 = 0$ and $h_1 \ge 0$, the general solution is $a(t) = a_0 \pm \sqrt{h_1 / 6}\,(t - t_0)$; in particular, for $V_0 = 0, h_1 = 0$, the exact solution is constant $a(t) = a_0$ (which may be strictly positive), rather than $0$.
- **Counterexample & Lean theorems**: `erratum_VB_power_law_and_laurent_counterexample` (`WitnessesAndErrata.lean`) refutes all four printed forms (including the `V₀ = 0, h₁ = 0` nonzero constant `a₀ = 1` vs `0`), while `h1_zero_exact_sol`, `v0_zero_exact_sol`, `h1_zero_conformal_metric`, `hasLeadingOrderBalance_separatedOdeB`, `isARSConsistentUpTo_aB_laurent2`, and `exists_analytic_inv_sol_separatedOdeB` (`SolutionsB.lean`) prove the repaired solutions.

---

### 8. Lagrangian Normalization, Separated Coefficient, and Laurent Era for `V_C` (`Eqs. (47)`–`(48)`, Sec. 4.3)

- **Printed in `arXiv:2011.05615v2`**:
  1. Unnumbered display between `Eq. (47)` and `Eq. (48)`: Prints $L(u, \dot{u}, v, \dot{v}) = 6(\dot{u}^2 + \dot{v}^2) + \bar{V}_0 u^4 + \bar{V}_1 v^4$, omitting an overall factor of $2$ relative to the pullback of `Eq. (11)` at $N = a$ under `Eq. (47)`.
  2. `Eq. (48)`: With $\bar{V}_0 = V_0 + 4V_1$ and $\bar{V}_1 = 4V_1 - V_0$, prints $6\dot{v}^2 - V_1 v^4 = -h_1$, using $V_1$ instead of $\bar{V}_1$.
  3. Text following `Eq. (48)`: Asserts that *"in terms of Laurent expansion the analytic solution is expressed as in `Eq. (45)`, in which the leading-order behaviour describes the matter dominated era"* ($p = -2$ leading pole and $ds^2 \propto \tau^4(-d\tau^2 + d\mathbf{x}^2)$).
- **Amended form**:
  1. Pulling back `hybridGaugeLagrangian` along `uvToHybridC` gives `2 * lagrangianC` (preserving the Euler–Lagrange equations identically).
  2. The separated first-order equations are $6\dot{u}^2 - (V_0 + 4V_1) u^4 = h_1$ and $6\dot{v}^2 - (4V_1 - V_0) v^4 = -h_1$.
  3. Neither separated equation admits a leading-order balance at $p = -2$ when its quartic coefficient is nonzero. Instead, both have leading-order pole $p = -1$ ($V_0 + 4V_1 = 6/u_0^2$, $4V_1 - V_0 = 6/v_0^2$), resonance $s = -1$, step-4 Laurent series $u(\tau) = u_0 \tau^{-1} - \frac{h_1}{60 u_0}\tau^3 + \dots$, $v(\tau) = v_0 \tau^{-1} + \frac{h_1}{60 v_0}\tau^3 + \dots$, and leading-order scale factor $a(t) = u(t) + v(t) \simeq (u_0 + v_0)(t - t_0)^{-1}$, describing a **de Sitter** era $ds^2 \simeq (u_0 + v_0)^2 \tau^{-2}(-d\tau^2 + d\mathbf{x}^2)$ rather than a matter-dominated era.
- **Counterexample & Lean theorems**: `erratum_VC_separated_coeff_counterexample` (`V₀ = 2, V₁ = 1`) and `erratum_VC_factor_two_and_laurent_counterexample` (`WitnessesAndErrata.lean`) establish the `2 * lagrangianC` factor, refute `V₁` vs `4 V₁ - V₀`, refute the `Eq. (45)` `p = -2` balance, and verify the repaired `p = -1` ARS / de Sitter `τ⁻²` scaling (`hybridGaugeLagrangian_uvToHybridC`, `separatedOdeC`, `not_hasLeadingOrderBalance_separatedOdeB_neg_two`, `hasLeadingOrderBalance_separatedOdeC_u`/`_v`, `isARSResonance_separatedOdeC_u`/`_v`, `isARSConsistentUpTo_separatedOdeC`, and `exists_analytic_inv_sol_separatedOdeC` in `SolutionsC.lean`).

---

### 9. Hamiltonian Denominator, Sign, and Factor of `24` for `V_D` (`Eqs. (51)`–`(56)` and Sec. 4.4)

- **Printed in `arXiv:2011.05615v2`**:
  1. `Eqs. (51)`–`(56)`: Write $\frac{1}{6(\dot{u}^2 + \dot{v}^2)}$ in place of $\frac{1}{24(u^2 + v^2)}$ in the constraint Hamiltonian (`Eq. (51)`) and Hamilton–Jacobi equation (`Eq. (52)`), reverse the sign of $v^{10}$ in `Eq. (51)`, and use $6(V_0 \pm V_1)$ instead of $24(V_0 \pm V_1)$ throughout `Eqs. (51)`–`(56)` (while `Eqs. (54)`–`(55)` correctly carry $p_u = 12(u^2+v^2)\dot{u}$ on the LHS).
  2. Minor typographical omissions around `Eq. (57)`: the sentence introducing `Eq. (57)` writes "for which $h_1$" without "$= 0$", and the subsequent text writes $c_0$ followed by $(2 c (t - t_0))^{-1/2}$.
- **Amended form**: $H_D = \frac{1}{24(u^2+v^2)}(p_u^2 + p_v^2 - 24(V_0+V_1)u^{10} - 24(V_0-V_1)v^{10})$ and separated equations $12(u^2+v^2)\dot{u} = -\sqrt{h_1 + 24(V_0+V_1)u^{10}}$, $12(u^2+v^2)\dot{v} = -\sqrt{-h_1 + 24(V_0-V_1)v^{10}}$.
- **Counterexample & Lean theorems**: `erratum_VD_factor_six_counterexample` (`WitnessesAndErrata.lean`) at `V₀ = 5, V₁ = -3`. Repaired derivations: `hamiltonianD`, `hamiltonianD_eq_legendre`, `separatedOdeD`, `parametricOdeD_of_separatedOdeD`, and `uSolD_vSolD_solves_all` (`SolutionsD.lean`).

## Scope

This formalization covers all mathematical definitions, general curved 4D Lorentzian/pseudo-Riemannian conformal Palatini identities and action/field-equation equivalences with matter (`Eqs. (1)`–`(6)`), 4D flat-FLRW metric/action-density identities and minisuperspace reductions (`Eqs. (7)`–`(11)`), jet-space Lie-bracket and variational dynamical symmetry theory (`Eqs. (12)`–`(21)`), quadratic Killing tensor conservation laws and Liouville integrability (`Eqs. (22)`–`(29)`), ARS singularity analyses, and closed-form/analytic cosmological solutions in Sections 2–4 of `arXiv:2011.05615v2`, proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

- **Scope notes**:
  - `Eqs. (1)`–`(6)` are formalized both in full generality on arbitrary smooth curved 4D pseudo-Riemannian and Lorentzian manifolds `(M, g)` with matter action `S_m` and energy-momentum tensor `T_{μν}` (`BackgroundGeometry.lean`) and explicitly in coordinates on 4D spatially flat FLRW spacetimes (`HybridGravity.lean`).
  - Section 3 formalizes `Eqs. (12)`–`(14)` (`[X^{[1]}, Γ] = λ Γ`) on first jet space `ℝ × E × E` (`DynamicalSymmetryJet.lean`), and `Eqs. (13)`, `(15)`–`(16)`, and `(17)`–`(21)` in `PaperLib.Analysis.Variational.DynamicalNoether`.
  - Section 3.1 verifies the four listed integrable potentials `V_A–V_D` (`Eqs. (22)`–`(25)`), their Clairaut duals `f_A–f_D` (in the stated specializations `V₁ = 0` or `V₀ = 0`), and their quadratic Killing conservation laws and Liouville integrability; no exhaustiveness proof that `V_A–V_D` are the sole integrable potentials is proved (none is given in `arXiv:2011.05615v2`).
  - Sections 1 and 5 are narrative introduction/conclusion without theorem statements, and physical terminology ("stiff fluid", "dust fluid") is captured mathematically via the corresponding FLRW metric line elements and solution branches. Statement, sign, exponent, factor, and real-domain discrepancies in `arXiv:2011.05615v2` are amended in the formalized theorems and verified with compiling counterexamples in `## Formalization Notes`.
- **Shared library foundation**: Reuses `TauCeti` (Euler–Lagrange and Legendre duality, geodesic kinetic Lagrangians, Levi-Civita Christoffel symbols, cotangent symplectic forms, Liouville integrable systems, Jacobi elliptic functions) and `PaperLib` (`PaperLib.Geometry.PseudoRiemannian.{ConformalRescale,EinsteinTensor,VolumeDensity}` for curved 4D Lorentzian conformal curvature, Einstein tensor, and boundaryless divergence theorem, `PaperLib.Analysis.ODE.AnalyticSystem` for Cauchy-majorant real-analytic autonomous ODE existence, and `PaperLib.Analysis.Variational.DynamicalNoether` for dynamical/contact Noether symmetries and quadratic Killing conservation laws).

## Module Map

- [`BackgroundGeometry.lean`](Papers/arxiv_2011_05615/BackgroundGeometry.lean): Section 2 (`Eqs. (1)`–`(6)`) on arbitrary smooth 4D curved pseudo-Riemannian/Lorentzian manifolds `(M, g)` with matter `S_m` and `T_{μν}` — `palatiniConformalMetric`, `palatiniConformalMetric_ricciTensor` (`Eq. (3)` repaired), `palatiniConformalMetric_scalarCurvature`, `palatiniConformalMetric_ricci_gTrace`, `hybridMetricPalatiniAction` (`Eq. (1)`), `SatisfiesHybridMetricPalatiniFieldEq` and `hybridMetricPalatiniFieldLHS_eq_scalarTensor` (`Eq. (2)`), Lagrange-multiplier and scalar-tensor action equivalence `hybridLagrangeMultiplierAction_eq_scalarTensorAction` (`Eqs. (4)`–`(6)`), and curved 4D Lorentzian non-vacuity witness `witness_curved4D_lorentzian_conformal_and_action`.
- [`HybridGravity.lean`](Papers/arxiv_2011_05615/HybridGravity.lean): Section 2 & Section 2.1 (`Eqs. (1)`–`(11)`) — 4D spatially flat FLRW metric `flrwMetric`, inverse, determinant `-N^2 a^6`, volume density `N a^3`, `flrwMetricCLM`, `flrwChristoffel` (matching the Koszul identity and `TauCeti.Manifold.christoffelSecondKind`), coordinate Ricci tensor `flrwRicci` & scalar `flrwRicciScalar`, conformal Palatini metric `palatiniMetric` (`h = φ g`), scalar-tensor vacuum action density `hybridActionDensity`, point-like Lagrangian `hybridLagrangian`, equivalence with `friedmannEq`, `raychaudhuriEq`, and `kleinGordonEq` at `N = 1`, conformal-time (`N = a`) minisuperspace metric `hybridMinisuperspaceMetric` on `hybridDomain`, flat isometry `hybridToCartesian` / `cartesianToHybrid`, and cotangent Hamiltonian `hybridHamiltonian`.
- [`DynamicalSymmetryJet.lean`](Papers/arxiv_2011_05615/DynamicalSymmetryJet.lean): Section 3 (`Eqs. (12)`–`(14)`) — first-jet vector field `jetVectorField` (`Γ`), total derivative `jetTotalDeriv`, first prolongation `firstProlongation` (`X^{[1]}`), Lie bracket `jetLieBracket` (bridged to `VectorField.mlieBracket`), symmetry condition `IsDynamicalLieSymmetry` (`[X^{[1]}, Γ] = λ Γ`), component characterization `isDynamicalLieSymmetry_at_iff`, `ξ = 0` gauge characterization `isDynamicalLieSymmetry_gauge_zero_iff`, and harmonic-oscillator non-vacuity witness `witness_dynamicalLieSymmetry_harmonicOscillator`.
- [`PotentialsAndSymmetries.lean`](Papers/arxiv_2011_05615/PotentialsAndSymmetries.lean): Section 3.1 (`Eqs. (22)`–`(29)`) — potentials `potentialA`–`potentialD`, Clairaut duals `clairautFA`, `clairautFB`, `clairautFCV1Zero`, `clairautFCV0Zero`, `clairautFDV1Zero`, quadratic Killing tensors `killingTensorA`–`D` and potentials `killingPotentialA`–`D`, conservation laws `conservedPhiA`–`D`, vanishing Poisson brackets, and `TauCeti.SmoothTwoForm.IsIntegrableSystem` (`isIntegrableSystem_potentialA`–`D`) on `hybridPhaseDomain`.
- [`SolutionsA.lean`](Papers/arxiv_2011_05615/SolutionsA.lean): Sections 3.2 and 4.1 (`Eqs. (30)`–`(40)`) — ARS leading-order balance, resonance, and consistency predicates; Cauchy-majorant inverse ODE existence `exists_analytic_inv_ode_sol`; polar reduction `polarToHybrid`, quadrature `quadratureA_integral`, `p = -1` Laurent (`rALaurent4`, `O(τ^{14})`) and Cauchy-majorant analyticity (`exists_analytic_inv_sol_reducedOdeA`), `p = 1/2` Puiseux (`rBPuiseux3`, `O(τ^8)`), leading angular solutions `thetaA_leading_sol`/`thetaB_leading_sol`, real-domain obstruction `thetaB_real_obstruction`, and conformal FLRW scaling.
- [`SolutionsB.lean`](Papers/arxiv_2011_05615/SolutionsB.lean): Section 4.2 (`Eqs. (41)`–`(46)`) — Cartesian separation (`cartesianToHybrid`, `lagrangianB`, `separatedOdeB`), Jacobi elliptic (`jacobiCn`, `1/jacobiCn`, `jacobiSn/(1+jacobiCn)`) solutions, repaired `h₁ = 0` (`h1_zero_exact_sol`, `h1_zero_conformal_metric`) and `V₀ = 0` (`v0_zero_exact_sol`) branches, and step-4 ARS Laurent convergence (`aBLaurent2`, `exists_analytic_inv_sol_separatedOdeB`) for `V_B`.
- [`SolutionsC.lean`](Papers/arxiv_2011_05615/SolutionsC.lean): Section 4.3 (`Eqs. (47)`–`(48)`) — hyperbolic coordinate reduction `uvToHybridC` (`2 * lagrangianC`), separated ODEs `separatedOdeC`, Jacobi elliptic (`negPosPos` and `posPosPos` with `eulerLagrangeC` and `hybridDomain` witnesses), `h₁ = 0` exact solutions, and `p = -1` ARS / de Sitter `τ⁻¹` convergent analytic solutions (`exists_analytic_inv_sol_separatedOdeC`) for `V_C`.
- [`SolutionsD.lean`](Papers/arxiv_2011_05615/SolutionsD.lean): Section 4.4 (`Eqs. (49)`–`(57)`) — parabolic coordinates `uvToHybridD`, `lagrangianD`, repaired `hamiltonianD`, separated Hamilton–Jacobi actions `actionUD`/`actionVD`, `separatedOdeD`, parametric ODE, `h₁ = 0` invariant locus `ratioD`, and de Sitter `1 / t` solution `uvToHybridD_uSolD_vSolD_deSitter` for `V_D`.
- [`WitnessesAndErrata.lean`](Papers/arxiv_2011_05615/WitnessesAndErrata.lean): Non-degenerate intended-domain joint-satisfiability witnesses (`witness_hybridFLRW_cosmic_and_conformal`, `witness_hybridPhaseRegular_all_potentials`, `witness_deSitter_potentialD`, `witness_jacobi_potentialB`) and compiling counterexamples for all verified discrepancies in `arXiv:2011.05615v2`.
- `PaperLib.Analysis.Variational.DynamicalNoether`: Paper-independent, universe-polymorphic theory of dynamical/contact Noether symmetries (`Eqs. (13)`, `(15)`–`(16)`), quadratic Killing conservation (`Eqs. (17)`–`(21)`), Poisson-bracket involution, Clairaut Legendre duality, energy base case, and factor-of-2 sharpness counterexample.

## Section and Equation Correspondence

`arXiv:2011.05615v2` (`main.tex`, 938 lines) contains zero theorem-like environments and presents all mathematical results via 57 numbered equations (36 labeled equations plus 4 labeled sections) and inline displays across Sections 2–4.

| Compiled item (`TeX label`, `main.tex` span) | Topic | Lean declaration(s) | Status |
| :--- | :--- | :--- | :--- |
| Section 1 (`main.tex:80-168`) | Introduction | — | Narrative introduction |
| Section 2 (`sec2`, `main.tex:169-242`) | Hybrid gravity | `BackgroundGeometry.lean`, `HybridGravity.lean` | Formalized |
| `Eq. (1)` (`s.01`, `main.tex:181-183`) | Hybrid metric-Palatini action with $S_m$ | `hybridMetricPalatiniDensity`, `hybridMetricPalatiniAction` (`BackgroundGeometry.lean`) | Formalized |
| `Eq. (2)` (`s.02`, `main.tex:188-191`) | Metric field equations with $T_{\mu\nu}$ | `hybridMetricPalatiniFieldLHS`, `SatisfiesHybridMetricPalatiniFieldEq`, `hybridMetricPalatiniFieldLHS_eq_scalarTensor`, `metricTrace_hybridMetricPalatiniFieldLHS` (`BackgroundGeometry.lean`) | Formalized |
| `Eq. (3)` (`s.03`, `main.tex:196-202`) | Conformal Ricci tensor $\mathcal{R}_{\mu\nu}$ for $h = \phi g$ | `palatiniConformalMetric`, `palatiniConformalMetric_ricciTensor` (`BackgroundGeometry.lean`); `palatiniMetric`, `palatiniFLRWRicci_eq_conformal` (`HybridGravity.lean`); `erratum_s03_flrw_counterexample` (`WitnessesAndErrata.lean`) | Repaired (Note 1) |
| `Eq. (4)` (`s.04`, `main.tex:215-218`) | Lagrange-multiplier action with $\lambda, \hat{R}, S_m$ | `hybridLagrangeMultiplierDensity`, `hybridLagrangeMultiplierAction` (`BackgroundGeometry.lean`) | Formalized |
| `Eq. (5)` (`s.05`, `main.tex:225-228`) | $\hat{R}$-variation constraint $\lambda = f'(\hat{R})$ | `hybridLagrangeMultiplier_variation_rHat` (`BackgroundGeometry.lean`) | Formalized |
| Inline display (`main.tex:229-232`) | Conformal Ricci scalar trace $g^{\mu\nu}\mathcal{R}_{\mu\nu}$ | `palatiniConformalMetric_scalarCurvature`, `palatiniConformalMetric_ricci_gTrace` (`BackgroundGeometry.lean`); `palatiniFLRWScalar_eq`, `palatiniMetric_ricci_gTrace_eq` (`HybridGravity.lean`) | Repaired (Note 1) |
| `Eq. (6)` (`s.07`, `main.tex:237-240`) | Scalar-tensor action equivalence with $S_m$ | `hybridScalarTensorDensity`, `hybridScalarTensorAction`, `hybridLagrangeMultiplierDensity_eq_scalarTensorDensity`, `hybridLagrangeMultiplierAction_eq_scalarTensorAction`, `hybridLagrangeMultiplierAction_eq_scalarTensorAction_of_compactSpace` (`BackgroundGeometry.lean`); `hybridActionDensity`, `palatiniActionDensity_sub_hybridActionDensity` (`HybridGravity.lean`) | Formalized |
| Section 2.1 (`main.tex:243-301`) | Hybrid cosmology (flat FLRW) | `HybridGravity.lean` | Formalized |
| `Eq. (7)` (`s.08`, `main.tex:247-250`) | 4D spatially flat FLRW metric & curvature | `flrwMetric`, `flrwInvMetric`, `flrwMetric_det`, `flrwVolumeDensity`, `flrwChristoffel`, `flrwRicci`, `flrwRicciScalar` (`HybridGravity.lean`) | Formalized |
| `Eq. (8)` (`s.10`, `main.tex:253-256`) | Friedmann constraint ($N = 1$) | `friedmannEq`, `partialN_hybridLagrangian_eq_zero_iff_friedmannEq` (`HybridGravity.lean`) | Formalized |
| `Eq. (9)` (`s.11`, `main.tex:257-261`) | Raychaudhuri equation ($N = 1$) | `raychaudhuriEq`, `eulerLagrange_a_hybridLagrangian_iff_raychaudhuriEq` (`HybridGravity.lean`) | Formalized |
| `Eq. (10)` (`s.12`, `main.tex:264-267`) | Klein–Gordon equation ($N = 1$) | `kleinGordonEq`, `eulerLagrange_phi_hybridLagrangian_iff_kleinGordonEq` (`HybridGravity.lean`) | Formalized |
| `Eq. (11)` (`s.13`, `main.tex:273-277`) | Point-like Lagrangian & minisuperspace | `hybridLagrangian`, `hybridActionDensity_add_hybridLagrangian_eq_deriv`, `hybridMinisuperspaceMetric`, `hybridGaugeLagrangian`, `hybridToCartesian`, `cartesianToHybrid`, `hybridHamiltonian` (`HybridGravity.lean`) | Formalized |
| Section 3 (`sec3`, `main.tex:302-401`) | Dynamical symmetries | `DynamicalSymmetryJet.lean`, `PaperLib.Analysis.Variational.DynamicalNoether` | Formalized |
| `Eq. (12)` (`FL.0`, `main.tex:307-309`) | Second-order ODE $\ddot{q}^a = \omega^a$ | `jetVectorField`, `hasDerivAt_along_secondOrderODE` (`DynamicalSymmetryJet.lean`) | Formalized |
| `Eq. (13)` (`fl.01`, `main.tex:311-314`) | Jet-space generator $X$ and prolongation $X^{[1]}$ | `firstProlongation` (`DynamicalSymmetryJet.lean`); `Variational.noetherProlongation` (`PaperLib.Analysis.Variational.DynamicalNoether`) | Formalized |
| `Eq. (14)` (`fl.02`, `main.tex:327-330`) | Lie-bracket symmetry $[X^{[1]}, \Gamma] = \lambda \Gamma$ | `jetLieBracket`, `jetLieBracket_eq_mlieBracket`, `IsDynamicalLieSymmetry`, `isDynamicalLieSymmetry_at_iff`, `isDynamicalLieSymmetry_gauge_zero_iff`, `witness_dynamicalLieSymmetry_harmonicOscillator` (`DynamicalSymmetryJet.lean`) | Formalized |
| `Eq. (15)` (`fl.03`, `main.tex:347-349`) | First Noether symmetry condition | `Variational.IsNoetherSymmetryAlong`, `Variational.isNoetherSymmetryAlong_of_hasDerivAt` (`PaperLib.Analysis.Variational.DynamicalNoether`) | Formalized |
| `Eq. (16)` (`fl.04`, `main.tex:358-362`) | Noether conservation law $\Phi$ | `Variational.noetherCharge`, `Variational.hasDerivAt_noetherCharge_of_eulerLagrange`, `Variational.noetherCharge_eq_of_isNoetherSymmetry` (`PaperLib.Analysis.Variational.DynamicalNoether`) | Formalized |
| `Eq. (17)` (`LB.06`, `main.tex:368-371`) | Natural geodesic-potential Lagrangian | `Variational.naturalLagrangian`, `Variational.isTimeDepEulerLagrange_naturalLagrangian_iff` (`PaperLib.Analysis.Variational.DynamicalNoether`) | Formalized |
| `Eq. (18)` (`LB.07`, `main.tex:375-377`) | Quadratic Killing tensor $K_{(ab;c)} = 0$ | `Variational.IsQuadraticKillingTensorOn`, `Variational.isQuadraticKillingTensorOn_iff_cyclic` (`PaperLib.Analysis.Variational.DynamicalNoether`) | Formalized |
| `Eq. (19)` (`LB.08`, `main.tex:378-380`) | Time-independence $K_{ab,t} = 0, f_{,t} = 0$ | Autonomous `K, f` in `Variational.IsQuadraticKillingTensorOn`, `Variational.IsKillingPotentialPairOn` (`PaperLib.Analysis.Variational.DynamicalNoether`) | Formalized |
| `Eq. (20)` (`LB.09`, `main.tex:381-383`) | Killing–potential compatibility $2 K_{ab} V^{,b} + f_{,a} = 0$ | `Variational.IsKillingPotentialPairOn`, `Variational.isKillingPotentialPairOn_iff_fin` (`PaperLib.Analysis.Variational.DynamicalNoether`); `erratum_LB09_factor_two_counterexample` (`WitnessesAndErrata.lean`) | Repaired (Note 2) |
| `Eq. (21)` (`LB.10`, `main.tex:393-395`) | Quadratic conservation law $\Phi$ | `Variational.quadraticCharge`, `Variational.quadraticCharge_eq_of_killing`, `Variational.poissonBracket_naturalHamiltonian_quadraticPhaseCharge_eq_zero` (`PaperLib.Analysis.Variational.DynamicalNoether`) | Formalized |
| Section 3.1 (`main.tex:402-466`) | Integrable dynamical systems | `PotentialsAndSymmetries.lean` | Formalized |
| `Eq. (22)` (`LB.11`, `main.tex:407-409`) | Potential $V_A(\phi)$ | `potentialA`, `contDiffOn_potentialA`, `hasDerivAt_potentialA` (`PotentialsAndSymmetries.lean`) | Formalized |
| `Eq. (23)` (`LB.12`, `main.tex:410-412`) | Potential $V_B(\phi)$ | `potentialB`, `contDiffOn_potentialB`, `hasDerivAt_potentialB` (`PotentialsAndSymmetries.lean`) | Formalized |
| `Eq. (24)` (`LB.13`, `main.tex:413-416`) | Potential $V_C(\phi)$ | `potentialC`, `contDiffOn_potentialC`, `hasDerivAt_potentialC` (`PotentialsAndSymmetries.lean`) | Formalized |
| `Eq. (25)` (`LB.14`, `main.tex:417-421`) | Potential $V_D(\phi)$ | `potentialD`, `contDiffOn_potentialD`, `hasDerivAt_potentialD` (`PotentialsAndSymmetries.lean`) | Formalized |
| Clairaut display & inline $f_A$–$f_D$ (`main.tex:425-444`) | Clairaut Legendre duals $f_A, f_B, f_C, f_D$ | `clairautFA`, `clairautFB`, `clairautFCV1Zero`, `clairautFCV0Zero`, `clairautFDV1Zero`, `hasDerivAt_clairautFA`, `hasDerivAt_clairautFB`, `hasDerivAt_clairautFC_V1Zero`, `hasDerivAt_clairautFC_V0Zero`, `hasDerivAt_clairautFD_V1Zero` (`PotentialsAndSymmetries.lean`); `erratum_fC_clairaut_counterexample` (`WitnessesAndErrata.lean`) | Repaired $f_C$ (Note 3) |
| `Eq. (26)` (`LB.16`, `main.tex:448-450`) | Conservation law $\Phi_A$ & integrability | `killingTensorA`, `killingPotentialA`, `conservedPhiA`, `phasePhiA`, `isIntegrableSystem_potentialA` (`PotentialsAndSymmetries.lean`) | Formalized |
| `Eq. (27)` (`LB.17`, `main.tex:451-453`) | Conservation law $\Phi_B$ & integrability | `killingTensorB`, `killingPotentialB`, `conservedPhiB`, `phasePhiB`, `isIntegrableSystem_potentialB` (`PotentialsAndSymmetries.lean`) | Formalized |
| `Eq. (28)` (`LB.18`, `main.tex:454-458`) | Conservation law $\Phi_C$ & integrability | `killingTensorC`, `killingPotentialC`, `conservedPhiC`, `phasePhiC`, `isIntegrableSystem_potentialC` (`PotentialsAndSymmetries.lean`) | Formalized |
| `Eq. (29)` (`LB.19`, `main.tex:460-464`) | Conservation law $\Phi_D$ ($a^5$ restored) & integrability | `killingTensorD`, `killingPotentialD`, `conservedPhiD`, `phasePhiD`, `isIntegrableSystem_potentialD` (`PotentialsAndSymmetries.lean`); `erratum_phiD_missing_a5_counterexample` (`WitnessesAndErrata.lean`) | Repaired (Note 4) |
| Section 3.2 (`main.tex:467-494`) | ARS singularity analysis framework | `HasLeadingOrderBalance`, `arsPerturbedResidual`, `arsLinearizedCoeff`, `IsARSResonance`, `IsARSConsistentUpTo`, `exists_analytic_inv_ode_sol` (`SolutionsA.lean`) | Formalized |
| Section 4 (`sec4`, `main.tex:495-741`) | Exact & analytic cosmological solutions | `SolutionsA.lean`–`SolutionsD.lean` | Formalized |
| Section 4.1 (`main.tex:507-596`) | Potential $V_A(\phi)$ | `SolutionsA.lean` | Formalized |
| `Eq. (30)` (`mm.01`, `main.tex:511-513`) | Polar transform $(r, \theta) \mapsto (a, \phi)$ | `polarToHybrid`, `polarToHybrid_mem_hybridDomain` (`SolutionsA.lean`) | Formalized |
| `Eq. (31)` (`mm.02`, `main.tex:515-518`) | Polar Lagrangian $L(r, \dot{r}, \theta, \dot{\theta})$ | `lagrangianA`, `hybridGaugeLagrangian_pullback_polarToHybrid` (`SolutionsA.lean`) | Formalized |
| `Eq. (32)` (`mm.03`, `main.tex:520-523`) | Polar Euler–Lagrange & constraint | `eulerLagrangeA`, `constraintA`, `lagrangianA_el_iff` (`SolutionsA.lean`) | Formalized |
| `Eq. (33)` (`mm.04a`, `main.tex:527-529`) | Reduced first-order ODE for $r$ | `phiAPolar`, `reducedOdeA`, `reducedOdeA_of_constraintA` (`SolutionsA.lean`) | Formalized |
| `Eq. (34)` (`mm.04`, `main.tex:531-534`) | Quadrature integral | `quadratureA_integral` (`SolutionsA.lean`) | Formalized |
| `Eq. (35)` (`main.tex:541-544`) | $p = -1$ leading balance ($V_0 = 6/r_0^2$) | `hasLeadingOrderBalance_reducedOdeA_neg_one` (`SolutionsA.lean`); `erratum_rA_V0_power_counterexample` (`WitnessesAndErrata.lean`) | Repaired (Note 5) |
| `Eq. (36)` (`main.tex:546-549`) | $p = 1/2$ leading balance ($\Phi_A = -r_0^4$) | `hasLeadingOrderBalance_reducedOdeA_half` (`SolutionsA.lean`) | Formalized |
| `Eq. (37)` (`main.tex:554-558`) | Leading angular terms $\theta_A, \theta_B$ | `thetaA_leading_sol`, `thetaB_leading_sol`, `thetaB_real_obstruction` (`SolutionsA.lean`); `erratum_VA_thetaB_real_obstruction` (`WitnessesAndErrata.lean`) | Real-domain obstruction (Note 6) |
| `Eq. (38)` (`main.tex:572-576`) | $p = -1$ Laurent series $r_A(t)$ & analyticity | `rALaurent4`, `isARSResonance_reducedOdeA_neg_one`, `isARSConsistentUpTo_rA_laurent4`, `exists_analytic_inv_sol_reducedOdeA` (`SolutionsA.lean`) | Repaired (Note 5) |
| `Eq. (39)` (`main.tex:581-585`) | $p = 1/2$ Puiseux series $r_B(t)$ | `rBPuiseux3`, `isARSResonance_reducedOdeA_half`, `isARSConsistentUpTo_rB_puiseux3` (`SolutionsA.lean`) | Formalized |
| `Eq. (40)` (`main.tex:590-593`) | Near-singularity metric scaling | `conformal_flrwMetric_power_law` (`SolutionsA.lean`) | Formalized |
| Section 4.2 (`main.tex:597-649`) | Potential $V_B(\phi)$ | `SolutionsB.lean` | Formalized |
| `Eq. (41)` (`main.tex:602-605`) | Cartesian Lagrangian $L(a, \dot{a}, \psi, \dot{\psi})$ | `lagrangianB`, `hybridGaugeLagrangian_pullback_cartesianToHybrid` (`SolutionsB.lean`) | Formalized |
| `Eq. (42)` (`main.tex:607-609`) | Separated Euler–Lagrange & constraint | `eulerLagrangeB`, `constraintB`, `lagrangianB_el_iff` (`SolutionsB.lean`) | Formalized |
| `Eq. (43)` (`main.tex:613-615`) | Separated ODEs, Jacobi elliptic & $h_1 = 0$ solutions | `separatedOdeB`, `jacobiCn_quartic_ode`, `jacobiInvCn_quartic_ode`, `jacobiSnOneAddCn_quartic_ode`, `jacobi_coupledB_neg_pos_sol`, `h1_zero_exact_sol` (`SolutionsB.lean`) | Repaired $h_1 = 0$ (Note 7) |
| `Eq. (44)` (`mm.02a`, `main.tex:624-627`) | Laurent expansion for $a(t)$ | `hasLeadingOrderBalance_separatedOdeB`, `isARSResonance_separatedOdeB`, `aBLaurent2`, `isARSConsistentUpTo_aB_laurent2`, `exists_analytic_inv_sol_separatedOdeB` (`SolutionsB.lean`); `erratum_VB_power_law_and_laurent_counterexample` (`WitnessesAndErrata.lean`) | Repaired (Note 7) |
| `Eq. (45)` (`mm.02b`, `main.tex:630-634`) | Laurent expansion for $\psi(t)$ (same quartic ODE with $V_1$) | `hasLeadingOrderBalance_separatedOdeB`, `isARSResonance_separatedOdeB`, `aBLaurent2`, `isARSConsistentUpTo_aB_laurent2`, `exists_analytic_inv_sol_separatedOdeB` (`SolutionsB.lean`); `erratum_VB_power_law_and_laurent_counterexample` (`WitnessesAndErrata.lean`) | Repaired (Note 7) |
| Inline $V_0 = 0$ branch (`main.tex:637-640`) | Exact solution for $V_0 = 0$ | `v0_zero_exact_sol` (`SolutionsB.lean`); `erratum_VB_power_law_and_laurent_counterexample` (`WitnessesAndErrata.lean`) | Repaired (Note 7) |
| `Eq. (46)` (`main.tex:642-645`) | Conformal metric line element | `h1_zero_conformal_metric` (`SolutionsB.lean`) | Repaired (Note 7) |
| Section 4.3 (`main.tex:650-670`) | Potential $V_C(\phi)$ | `SolutionsC.lean` | Formalized |
| `Eq. (47)` (`main.tex:653-655`) | Hyperbolic coordinate transform | `uvToHybridC`, `hasFDerivAt_uvToHybridC` (`SolutionsC.lean`) | Formalized |
| Unnumbered display (`main.tex:657-660`) | Hyperbolic Lagrangian $L(u, \dot{u}, v, \dot{v})$ | `lagrangianC`, `hybridGaugeLagrangian_uvToHybridC` (`SolutionsC.lean`) | Factor 2 clarified (Note 8) |
| `Eq. (48)` (`main.tex:664-666`) | Separated ODEs, Jacobi & $p = -1$ de Sitter ARS | `separatedOdeC`, `not_hasLeadingOrderBalance_separatedOdeB_neg_two`, `hasLeadingOrderBalance_separatedOdeC_u`, `hasLeadingOrderBalance_separatedOdeC_v`, `isARSConsistentUpTo_separatedOdeC`, `exists_analytic_inv_sol_separatedOdeC` (`SolutionsC.lean`); `erratum_VC_separated_coeff_counterexample`, `erratum_VC_factor_two_and_laurent_counterexample` (`WitnessesAndErrata.lean`) | Repaired (Note 8) |
| Section 4.4 (`main.tex:671-741`) | Potential $V_D(\phi)$ | `SolutionsD.lean` | Formalized |
| `Eq. (49)` (`main.tex:676-678`) | Parabolic coordinate transform | `uvToHybridD`, `hasFDerivAt_uvToHybridD` (`SolutionsD.lean`) | Formalized |
| `Eq. (50)` (`main.tex:680-684`) | Parabolic Lagrangian $L(u, \dot{u}, v, \dot{v})$ | `lagrangianD`, `hybridGaugeLagrangian_uvToHybridD` (`SolutionsD.lean`) | Formalized |
| `Eq. (51)` (`main.tex:690-694`) | Constraint Hamiltonian $H_D$ | `hamiltonianD`, `hamiltonianD_eq_legendre`, `hybridHamiltonian_uvToHybridD` (`SolutionsD.lean`); `erratum_VD_factor_six_counterexample` (`WitnessesAndErrata.lean`) | Repaired (Note 9) |
| `Eq. (52)` (`main.tex:696-701`) | Hamilton–Jacobi equation | `hamiltonianD_eq_zero_of_separatedHJ` (`SolutionsD.lean`) | Repaired (Note 9) |
| `Eq. (53)` (`main.tex:704-707`) | Separated Hamilton–Jacobi action $S(u, v)$ | `actionUD`, `actionVD`, `hasDerivAt_actionU_D`, `hasDerivAt_actionV_D` (`SolutionsD.lean`) | Repaired (Note 9) |
| `Eq. (54)` (`main.tex:712-715`) & `Eq. (55)` (`main.tex:717-720`) | Separated first-order ODEs | `separatedOdeD`, `eulerLagrange_lagrangianD_of_separatedOdeD` (`SolutionsD.lean`) | Repaired (Note 9) |
| `Eq. (56)` (`main.tex:724-727`) | Parametric ODE $du/dv$ | `parametricOdeD_of_separatedOdeD` (`SolutionsD.lean`) | Repaired (Note 9) |
| `Eq. (57)` (`main.tex:731-733`) | $h_1 = 0$ invariant locus & de Sitter solution | `ratioD`, `invariantCurveD_iff_eq_ratioD_mul`, `c0D`, `uSolD`, `vSolD`, `uSolD_vSolD_solves_all`, `uvToHybridD_uSolD_vSolD_deSitter` (`SolutionsD.lean`) | Formalized |
| Section 5 (`sec5`, `main.tex:742-774`) | Conclusion | — | Narrative summary |
