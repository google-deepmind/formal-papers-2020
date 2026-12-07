# Persistent Fluctuations of the Swarm Size of Brownian Bees

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Baruch Meerson and Pavel Sasorov, *Persistent fluctuations of the swarm size of Brownian bees* (`arXiv:2012.12096v3`, Phys. Rev. E 103, 032140, 2021).

## Formalization Notes

- **Source**: Baruch Meerson, Pavel Sasorov, *Persistent fluctuations of the swarm size of Brownian bees*, `arXiv:2012.12096v3` (`BrownianBees_revision_3.tex`), DOI `10.1103/PhysRevE.103.032140`.

### 1. Section I, Eq. (3): Normalization prefactor $4\pi$ instead of $\Omega_d$

- **Location**: `BrownianBees_revision_3.tex`, Section I, lines 117–120, Eq. (3).
- **Compiled statement**: The stationary radial density profile $U(r)$ in $d$ spatial dimensions is printed as
  $$U(r) = \frac{F(r)}{4\pi \ell_0^{d/2} J_{d/2}(\ell_0)}, \qquad r < \ell_0,$$
  where $F(r) = J_{d/2-1}(r)/r^{d/2-1}$ and $\ell_0 = \ell_0(d)$ is the first positive root of $J_{d/2-1}$.
- **Note**: Because $\int_0^{\ell_0} r^{d-1} F(r)\,dr = \ell_0^{d/2} J_{d/2}(\ell_0)$ and the $d$-dimensional radial volume element carries the unit-sphere surface area $\Omega_d = 2\pi^{d/2}/\Gamma(d/2)$ (cf. Eq. (34)), the unit-mass condition $\Omega_d \int_0^{\ell_0} r^{d-1} U(r)\,dr = 1$ (Eq. (1)) requires $\Omega_d$ in place of the $d = 3$ value $\Omega_3 = 4\pi$. In $d = 1$ ($\Omega_1 = 2$, $\ell_0(1) = \pi/2$), the printed formula evaluates to $(4\pi)^{-1}\cos x$ rather than Eq. (6)'s $\frac{1}{2}\cos x$ and integrates to $1/(2\pi) \ne 1$.
- **Formalization**: `Papers/arxiv_2012_12096/SteadyState.lean` defines the normalized density `steadyStateDensity` with prefactor $\Omega_d^{-1}$ (`integral_steadyStateDensity_eq_one`), while `Papers/arxiv_2012_12096/Errata.lean` formalizes the literal formula `paperSteadyStateDensityFormula`, proves its agreement with `steadyStateDensity` at $d = 3$ (`paperSteadyStateDensityFormula_eq_steadyStateDensity_three`), and exhibits the $d = 1$ total-mass counterexample (`integral_paperSteadyStateDensityFormula_one_ne_one`).

### 2. Section III.A–III.B, Eqs. (54), (66), (67): Decimal rounding vs. truncation in $d = 2, 3$

- **Location**: `BrownianBees_revision_3.tex`, Sections III.A–III.B, lines 368, 434–435, Eqs. (54), (66), (67).
- **Note**:
  - In Eq. (54), $p_0^2 \approx 2.21500638\dots$ is printed rounded to 5 decimal places as $2.21501\dots$, rather than truncated ($2.21500\dots$); `NearSteadyAsymptotics.lean` proves both the rigorous enclosure $2.21500 < p_0^2 < 2.21501$ and the rounded proximity bound $|p_0^2 - 2.21501| < 10^{-5}$.
  - In Eqs. (66) and (67), the subleading $1/\ell$ coefficients $2/\sqrt{\alpha_2} \approx 5.17704\dots$ and $2/\sqrt{\alpha_3} = 2\sqrt{\pi[3\,\mathrm{Si}(\pi) - \mathrm{Si}(3\pi)]} \approx 6.98360\dots$ are printed as $5.1771\dots$ and $6.9838\dots$, reflecting substitution of the 5-digit truncated values $\alpha_2 \approx 0.14924$ ($2/\sqrt{0.14924} \approx 5.17711$) and $\alpha_3 \approx 0.08201$ ($2/\sqrt{0.08201} \approx 6.98388$). `SmallRadiusAsymptotics.lean` proves the exact rigorous enclosures $5.1770 < 2/\sqrt{\alpha_2} < 5.1771$ and $6.9836 < 2/\sqrt{\alpha_3} < 6.9837$.

## Source & Attribution

- **Title**: *Persistent fluctuations of the swarm size of Brownian bees*
- **Author(s)**: Baruch Meerson, Pavel Sasorov
- **Copyright**: Copyright © 2020 Baruch Meerson, Pavel Sasorov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.12096 (`arXiv:2012.12096v3`); DOI: https://doi.org/10.1103/PhysRevE.103.032140; Phys. Rev. E 103, 032140 (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- `Papers/arxiv_2012_12096/Defs.lean`: Core definitions for $\Omega_d$, Bessel Helmholtz modes $F(r)$ and $G(r)$, steady-state radius $\ell_0(d)$, steady-state density $U(r)$, OFM Hamiltonian densities $\mathcal{H}_0$ and $\mathcal{H}$, time-dependent and stationary PDE systems in physical $(q, p)$ and Cole–Hopf $(Q, P)$ variables, rate functionals, and asymptotic profiles.
- `Papers/arxiv_2012_12096/SteadyState.lean`: Section I (Eqs. (1)–(7)) unit-sphere surface area formulas, positivity and root properties of $\ell_0(d)$, radial Helmholtz equation $\nabla_r^2 F + F = 0$, unit-mass normalization $\Omega_d \int_0^{\ell_0} r^{d-1} U(r)\,dr = 1$, and explicit $d = 1, 2, 3$ formulas (Eq. (48)).
- `Papers/arxiv_2012_12096/GoverningEquations.lean`: Section II (Eqs. (12)–(37)) spatial reduction of the time-dependent action via Gauss–Green, exact bidirectional Cole–Hopf equivalence $(q, p) \leftrightarrow (Q, P)$, Green's first identity reduction $R_d(\ell) = \lambda$, nonnegativity $\lambda \ge 0$, radial energy–momentum conservation law, and a joint non-vacuity witness in $d = 1$.
- `Papers/arxiv_2012_12096/NumericalBounds.lean`: Self-contained Taylor-remainder and Bessel power-series enclosures for $3\,\mathrm{Si}(\pi) - \mathrm{Si}(3\pi)$, $\ell_0(2) = j_{0,1}$, $\int_0^{\ell_0(2)} r F(r)\,dr$, $\int_0^{\ell_0(2)} r F(r)^3\,dr$, $J_1(\ell_0(2))$, and $Y_0(\ell_0(2))$.
- `Papers/arxiv_2012_12096/NearSteadyAsymptotics.lean`: Section III.A (Eqs. (9), (41)–(58)) formal $\sqrt{\lambda}$-expansion derivation of Eqs. (43)–(46), Wronskian $F G' - F' G = 2/(\pi r^{d-1})$, radial Helmholtz Green's function operator, subleading zero-coincidence equivalence for $p_0^2$, quadratic curvature $\alpha_d$, exact $d = 1, 3$ formulas in terms of $\mathrm{Si}(\pi)$ and $\mathrm{Si}(3\pi)$, and rigorous $d = 2, 3$ decimal enclosures for $p_0^2$ and $\alpha_d$.
- `Papers/arxiv_2012_12096/SmallRadiusAsymptotics.lean`: Section III.B (Eqs. (10), (59)–(68)) radial rescaling duality $\sqrt{\lambda} \leftrightarrow 1/\sqrt{\lambda}$ and $1/\sqrt{\lambda}$-expansion derivation of Eqs. (61)–(64), two-term small-$\ell$ rate asymptotic expansion, explicit $d = 1, 2, 3$ formulas and decimal enclosures, and unit-mass normalization of the rescaled bulk profile.
- `Papers/arxiv_2012_12096/LargeRadiusAndIntegrability.lean`: Section III.C (Eqs. (69)–(77)), Section IV (Eqs. (39), (78)), and Section V 1D Hamiltonian conservation laws ($W$ and $E$), cubic potential discriminant root classification, large-$\ell$ boundary-layer constants ($W = 0$, $E = 0$, $\lambda = 1/3$, $k = 1$), exact $\mathrm{sech}^2$/$\tanh$ homoclinic profile and half-line mass normalization, uniform vanishing of the $d > 1$ curvature drift as $\ell \to \infty$, linear first-order integrating factor for $Q(x)$, translation invariance of the non-symmetric 1D problem, and non-convexity of rate functions approaching $1/3$ at infinity.
- `Papers/arxiv_2012_12096/Errata.lean`: Formal counterexample and scaling relation documenting the Eq. (3) prefactor discrepancy ($4\pi$ vs. $\Omega_d$).

## Scope

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms. The formalization covers every analytical derivation, PDE/ODE equivalence, conservation law, Green's function identity, asymptotic expansion, and exact/numerical $d = 1, 2, 3$ formula in Sections I–V of `arXiv:2012.12096v3`, while numerical shooting plots (Figures 1–5) and formal WKB heuristics from the microscopic stochastic particle process remain outside the formal analytical statements.
