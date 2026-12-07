# Wavefronts for Degenerate Diffusion-Convection Reaction Equations with Sign-Changing Diffusivity (`arXiv:2011.01034v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Diego Berti, Andrea Corli, and Luisa Malaguti, *Wavefronts for degenerate diffusion-convection reaction equations with sign-changing diffusivity* (`arXiv:2011.01034v2`, *Discrete and Continuous Dynamical Systems*, Vol. 41, Issue 12, pp. 6023–6046, 2021).

## Source & Attribution

- **Title**: *Wavefronts for degenerate diffusion-convection reaction equations with sign-changing diffusivity*
- **Author(s)**: Diego Berti, Andrea Corli, Luisa Malaguti
- **Copyright**: Copyright © 2021 Diego Berti, Andrea Corli, Luisa Malaguti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.01034 (`arXiv:2011.01034v2`); DOI: https://doi.org/10.3934/dcds.2021105; *Discrete and Continuous Dynamical Systems* (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, propositions, theorems, remarks, and explicit analytical examples in Sections 1–6 of `BCM2_DCDS_A_rev15.tex` (`arXiv:2011.01034v2`), studying non-increasing traveling-wave profiles $\varphi(\xi)$ of the one-dimensional forward–backward degenerate diffusion–convection–reaction equation
$$
  \rho_t + f(\rho)_x = \bigl(D(\rho)\,\rho_x\bigr)_x + g(\rho),
$$
where $f \in C^1([0, 1])$ with $f(0) = 0$ and $h = f'$, $g \in C^0([0, 1])$ is monostable ($g > 0$ on $(0, 1)$, $g(0) = g(1) = 0$), and $D \in C^1([0, 1])$ changes sign once or twice in $(0, 1)$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms. The reusable domain-agnostic theory of Kirchhoff weak traveling waves, Gilding–Kersner $C^2$ interior regularity, first-order singular flux ODE reductions, comparison and Marcelli–Papalini threshold bounds, gluing jump formulas, endpoint slope asymptotics, and positive-diffusivity semi-wavefronts is developed in `PaperLib.Analysis.ODE.DegenerateWavefront.*`.

## Formalization Notes

1. **Section 2, Definition 2.1, Eq. (2.1) (`BCM2_DCDS_A_rev15.tex:319-326`, Kirchhoff absolute-continuity condition on the weak flux)**:
   - **Clarified hypothesis**: In Definition 2.1, the weak traveling-wave formulation cites Gilding and Kersner ([GK], *Travelling Waves in Nonlinear Diffusion-Convection Reaction*) and states Eq. (2.1) for a continuous profile $\varphi \in C^0(I)$ valued in $[0,1]$ that is differentiable a.e. with $D(\varphi)\varphi' \in L^1_{\mathrm{loc}}(I)$. Under that literal condition alone, the distributional derivative of the Kirchhoff flux $A(\varphi(\xi)) = \int_0^{\varphi(\xi)} D(s)\,ds$ can include a singular continuous component: `Papers.arxiv_2011_01034.cantor_degenerateTWSol_not_kirchhoff` proves under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) that for admissible continuous data $D \equiv 1$, $f \equiv 0$, $g \equiv 0$, $c = 0$, the Cantor staircase profile $\varphi(\xi) = 1 - \mathrm{cantorFunction}(\xi)$ satisfies `ODE.IsDegenerateTWSol` on $\mathbb{R}$ (with $\varphi(-\infty) = 1$, $\varphi(+\infty) = 0$) yet fails `IsPaperTWSol`.
   - **Formalization**: Following the standard Sobolev/Kirchhoff formulation in [GK], `Papers.arxiv_2011_01034.IsPaperTWSol` (defined via `ODE.IsKirchhoffTWSol`) pairs the literal weak integral identity `ODE.IsDegenerateTWSol` with local absolute continuity of the Kirchhoff flux, $A(\varphi(y)) - A(\varphi(x)) = \int_x^y D(\varphi(\xi))\varphi'(\xi)\,d\xi$ on every compact subinterval $[x,y] \subseteq I$. This condition holds automatically for every $C^1$ or piecewise-$C^1$ profile with integrable flux and yields Gilding–Kersner $C^2$ interior regularity wherever $D(\varphi) \ne 0$.

2. **Section 2, Sharpness at Level $\ell$ (`BCM2_DCDS_A_rev15.tex:328`, local punctured neighborhood vs. global punctured domain)**:
   - **Clarified notion**: The prose defines a traveling wave to be *sharp at $\ell$* when there exists $\xi_\ell \in I$ with $\varphi(\xi_\ell) = \ell$ such that $\varphi$ is not differentiable at $\xi_\ell$ and is classical on $I \setminus \{\xi_\ell\}$. For global wavefronts under $(\mathrm{D}_{pn})$ or $(\mathrm{D}_{np})$, however, a single profile can simultaneously fail to be differentiable at more than one point—for example, in Example 5.1, `Papers.arxiv_2011_01034.example_alpha_infinity_not_isSharpAtLiteral` proves under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) that the explicit wavefront `exAlphaInfPhi` fails literal global `ODE.IsSharpAtLiteral` at both $0$ and $1$ because each profile is non-differentiable at the other endpoint too (in addition to $\varphi'(\xi_\alpha^\pm) = -\infty$).
   - **Formalization**: `ODE.IsSharpAt` adopts the standard local punctured-neighborhood convention (non-differentiable at $\xi_\ell$ and classical on $(\xi_\ell - \delta, \xi_\ell)$ and $(\xi_\ell, \xi_\ell + \delta)$ for some $\delta > 0$), while the literal global definition is preserved separately as `ODE.IsSharpAtLiteral` (which implies `ODE.IsSharpAt` and is used directly on single-sign semi-wavefronts in Propositions 4.1–4.2).

3. **Section 2, Theorem 2.2(ii) (`BCM2_DCDS_A_rev15.tex:584-715`, line 694; classicality at $0$ and $1$ extended to the full half-lines)**:
   - **Strengthened statement**: Theorem 2.2(ii) states that under $(\mathrm{D}_{np})$, if $D(0) = 0$ and either $c > h(0)$ or $c = h(0)$ with $\dot{D}(0) < 0$, then $\varphi$ is classical at $0$ (and symmetrically at $1$ when $D(1) = 0$). In `Papers.arxiv_2011_01034.thm_wf_dnp`, the formalized conclusions establish classicality on the entire half-lines $(\xi_\beta, +\infty)$ and $(-\infty, \xi_\beta)$, respectively (`ODE.IsClassicalTWOn 0 1 h D g c (Ioi ξ_β) φ` and `ODE.IsClassicalTWOn 0 1 h D g c (Iio ξ_β) φ`), which is strictly stronger than classicality in a neighborhood of a single level crossing (and remains meaningful when $\varphi$ approaches $0$ or $1$ only asymptotically).

## Source-to-Lean Correspondence

| Source item (`BCM2_DCDS_A_rev15.tex`) | Line span | Lean declaration (`Papers.arxiv_2011_01034.*`) |
|:--- |:--- |:--- |
| Definition 2.1 (Eq. (2.1)) | `319-326` | `IsPaperTWSol` (`Defs.lean`; counterexample `cantor_degenerateTWSol_not_kirchhoff`) |
| Theorem 2.1 (Eq. (2.9)) | `433-475` | `thm_wf_dpn` (`DPN.lean`) |
| Theorem 2.2 (Eq. (2.16)) | `584-715` | `thm_wf_dnp` (`DNP.lean`) |
| Proposition 3.1 (Eqs. (3.1)–(3.3)) | `770-793` | `prop_swf_to_zero` (`DPN.lean`) |
| Remark 3.1 | `835-842` | `remark_xi0` (`DPN.lean`) |
| Proposition 3.2 (Eqs. (3.4)–(3.6)) | `844-867` | `prop_swf_from_one` (`DPN.lean`) |
| Remark 3.2 | `901-907` | `remark_xi1` (`DPN.lean`) |
| Remark 3.3 | `1016-1028` | `remark_c_star_pn_bounds` (`DPN.lean`) |
| Remark 3.4 (Eqs. (3.19)–(3.21)) | `1030-1061` | `remark_swf_choice_jump` (`DPN.lean`) |
| Proposition 4.1 (Eq. (4.1)) | `1072-1103` | `prop_swf_from_one_dnp` (`DNP.lean`) |
| Proposition 4.2 (Eq. (4.2)) | `1144-1175` | `prop_swf_to_zero_dnp` (`DNP.lean`) |
| Remark 4.1 | `1237-1242` | `remark_c_star_np_bounds` (`DNP.lean`) |
| Remark 4.2 | `1244-1260` | `remark_reg_at_beta` (`DNP.lean`) |
| Example 5.1 | `1270-1311` | `example_alpha_infinity_slope`, `example_alpha_infinity_not_isSharpAtLiteral` (`Examples.lean`) |
| Example 5.2 (Eq. (5.1)) | `1314-1374` | `example_essentially_different` (`Examples.lean`) |
| Example 5.3 | `1376-1409` | `example_np_equal_of_convex_concave`, `example_np_equal_explicit`, `example_np_gap`, `example_np_gap_reversed` (`Examples.lean`) |
| Theorem 6.1 | `1462-1465` | `thm_wf_pnp`, `thm_wf_pnp_threshold` (`TwoSign.lean`) |
| Theorem 6.2 | `1467-1470` | `thm_wf_npn`, `thm_wf_npn_threshold` (`TwoSign.lean`) |
| Remark 6.1 | `1585-1593` | `remark_pnp_sharp_at_one`, `remark_pnp_sharp_at_zero_only_if` (`TwoSign.lean`) |
| Remark 6.2 | `1602-1608` | `remark_npn_sharp_at_zero`, `remark_npn_sharp_at_one_only_if` (`TwoSign.lean`) |

## Module Overview

All paper-specific declarations live in `namespace Papers.arxiv_2011_01034` across the five modules under `Papers/arxiv_2011_01034/`:

| Paper section | Mathematical scope | Lean module | Main declarations |
|:--- |:--- |:--- |:--- |
| Sections 1–2, 6 | Hypotheses `(f)`, `(g)`, `(D_pn)`, `(D_np)`, `(D_pnp)`, `(D_npn)`, `(Dg)`; traveling-wave notions; strictness, reflection duality, shift invariance | [`Papers/arxiv_2011_01034/Defs.lean`](Papers/arxiv_2011_01034/Defs.lean) | `IsConvectionFlux`, `IsMonostableReaction`, `IsDiffusivityPN`, `IsDiffusivityNP`, `IsDiffusivityPNP`, `IsDiffusivityNPN`, `HasBoundaryProdGrowth`, `IsPaperTWSol`, `cantor_degenerateTWSol_not_kirchhoff`, `IsWavefront`, `IsSemiWavefrontTo`, `IsSemiWavefrontFrom`, `IsBoundedTW`, `AreShiftEquiv`, `IsSemiWavefrontTo.not_extends`, `IsSemiWavefrontFrom.not_extends`, `IsBoundedTW.not_extends_left`, `IsBoundedTW.not_extends_right`, `isWavefront_reflect_iff` |
| Sections 2–3 | Positive-to-negative thresholds $c^*_{p,r}$, $c^*_{n,l}$, $c^*_{pn}$; semi-wavefronts to $0$ and from $1$, pasting jump, and global `(D_pn)` wavefronts | [`Papers/arxiv_2011_01034/DPN.lean`](Papers/arxiv_2011_01034/DPN.lean) | `thresholdPR`, `thresholdNL`, `thresholdPN`, `thresholdPR_bounds`, `thresholdNL_bounds`, `thresholdPR_gt_left_of_ge`, `thresholdNL_gt_right_of_ge`, `prop_swf_to_zero`, `remark_xi0`, `prop_swf_from_one`, `remark_xi1`, `remark_c_star_pn_bounds`, `remark_swf_choice_jump`, `thm_wf_dpn` |
| Sections 2, 4 | Negative-to-positive thresholds $c^*_{p,l}$, $c^*_{n,r}$, $c^*_{np}$; semi-wavefronts, slope dichotomy at $\beta$, and global `(D_np)` wavefronts | [`Papers/arxiv_2011_01034/DNP.lean`](Papers/arxiv_2011_01034/DNP.lean) | `thresholdPL`, `thresholdNR`, `thresholdNP`, `thresholdPL_bounds`, `thresholdNR_bounds`, `thresholdPL_gt_left_of_ge`, `thresholdNR_gt_right_of_ge`, `remark_c_star_np_bounds`, `prop_swf_from_one_dnp`, `prop_swf_to_zero_dnp`, `thm_wf_dnp`, `remark_reg_at_beta` |
| Section 6 | Middle-region bounded traveling-wave equivalence; global `(D_pnp)` and `(D_npn)` wavefronts and boundary sharpness criteria | [`Papers/arxiv_2011_01034/TwoSign.lean`](Papers/arxiv_2011_01034/TwoSign.lean) | `thresholdAlphaBeta`, `thresholdBetaAlpha`, `thresholdPNP`, `thresholdNPN`, `exists_unique_boundedTW_neg_zero_flux_iff`, `exists_unique_boundedTW_pos_zero_flux_iff`, `thm_wf_pnp`, `thm_wf_pnp_threshold`, `thm_wf_npn`, `thm_wf_npn_threshold`, `remark_pnp_sharp_at_one`, `remark_pnp_sharp_at_zero_only_if`, `remark_npn_sharp_at_zero`, `remark_npn_sharp_at_one_only_if` |
| Sections 5–6 | Analytical counterexamples and explicit polynomial non-vacuity witnesses for two sign changes | [`Papers/arxiv_2011_01034/Examples.lean`](Papers/arxiv_2011_01034/Examples.lean) | `example_alpha_infinity_slope`, `example_alpha_infinity_not_isSharpAtLiteral`, `example_essentially_different`, `example_np_equal_of_convex_concave`, `example_np_equal_explicit`, `example_np_gap`, `example_np_gap_reversed`, `witness_wf_pnp`, `witness_wf_npn` |

## Reusable `PaperLib` Modules

- `PaperLib.Analysis.ODE.DegenerateWavefront.Defs`: distributional, Kirchhoff, classical, $C^2$-classical, and sharp traveling-wave definitions; Gilding–Kersner $C^2$ regularity where $D(\varphi) \ne 0$; difference quotients, characteristic quadratic roots $s_\pm$, and reflection duality.
- `PaperLib.Analysis.ODE.DegenerateWavefront.FirstOrderReduction`: negative/positive first-order flux solutions, inverse-profile calculus, boundary-limit transfer, and forward reduction $\varphi \mapsto z$.
- `PaperLib.Analysis.ODE.DegenerateWavefront.Gluing`: distributional and Kirchhoff gluing jump formulas across interior interfaces and constant tails, and backward quadrature reconstruction $z \mapsto \varphi$.
- `PaperLib.Analysis.ODE.DegenerateWavefront.EndpointSlope`: endpoint slope asymptotics for $z(r) / D(r)$ and $\varphi'(\xi)$ at degenerate diffusivity zeros $D(\gamma) = 0$ with $g(\gamma) \ne 0$.
- `PaperLib.Analysis.ODE.DegenerateWavefront.SingularODE`: Dini-derivative integrability, backward uniqueness, barrier comparison, monotone stability, and global existence (`ODE.singularFlux`) for all $c \in \mathbb{R}$ and $\ell \le 0$.
- `PaperLib.Analysis.ODE.DegenerateWavefront.Threshold`: critical threshold speed $c_*$, sharp lower and Marcelli–Papalini integral-mean upper bounds, supercritical shooting intervals $[\beta(c), 0]$, and critical boundary slopes.
- `PaperLib.Analysis.ODE.DegenerateWavefront.QuadratureEquiv`: strict monotonicity off zeros of $g$, shift uniqueness, tail flux vanishing, classical-versus-sharp constant-tail extensions, finite quadrature under positive boundary reaction, and finite-interval zero-flux traveling-wave thresholds.
- `PaperLib.Analysis.ODE.DegenerateWavefront.TailAsymptotics`: strict lower speed separation $h(p) < c_*$ and zero-reaction boundary flux asymptotics and domain finiteness at $p$ and $q$.
- `PaperLib.Analysis.ODE.DegenerateWavefront.ThresholdSlope`: left-continuity of `ODE.singularFlux` in speed and complete left-endpoint slope dichotomy at $D(p) = 0$, $g(p) > 0$.
- `PaperLib.Analysis.ODE.DegenerateWavefront.SemiWavefrontTo`: positive-diffusivity semi-wavefronts connecting $q$ to $p$ on $(\xi_q, +\infty)$.
- `PaperLib.Analysis.ODE.DegenerateWavefront.SemiWavefrontFrom`: positive-diffusivity semi-wavefronts connecting $q$ to $p$ on $(-\infty, \xi_p)$.
