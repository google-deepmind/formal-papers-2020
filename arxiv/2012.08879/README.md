# Richardson Extrapolation for the Iterated Galerkin Solution of Urysohn Integral Equations with Green's Kernels

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gobinda Rakshit, Akshay S. Rane, and Kshitij Patil, *"Richardson extrapolation for the iterated Galerkin solution of Urysohn integral equations with Green's kernels"* (`arXiv:2012.08879v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2012_08879`.

## Formalization Notes

Mathematical discrepancies identified in the compiled LaTeX source `main.tex` (`arXiv:2012.08879v1`, G. Rakshit, A. S. Rane, and K. Patil, *"Richardson extrapolation for the iterated Galerkin solution of Urysohn integral equations with Green's kernels"*) during formalization:

1. **Missing factor of $\frac{1}{2}$ in Proposition 3.1 (`prop:1`, `main.tex:708, 742, 746, 750`, `arXiv:2012.08879v1`)**
   - **Original statement**: States that
     $$\Bigl(I - \mathcal{K}'(\varphi)\Bigr)^{-1}\bigl[\mathcal{K}(x_n^G) - \mathcal{K}(\varphi) - \mathcal{K}'(\varphi)(x_n^G - \varphi)\bigr](s) = \mathcal{V}_1(\varphi)(s)\,h^{2r} + O(h^{2r+2}).$$
   - **Note**: In the Taylor expansion of $\mathcal{K}(x_n^G) - \mathcal{K}(\varphi) - \mathcal{K}'(\varphi)(x_n^G - \varphi)$ written on `main.tex:736`, the quadratic Fréchet derivative term carries the factor $\frac{1}{2}\mathcal{K}''(\varphi)(x_n^G - \varphi)^2$, which is dropped in `main.tex:742-750` when substituting Lemma 2.2. On the nonlinear Urysohn integral equation $\kappa(s, t, u) = \frac{1}{8} u^2$, $\varphi(t) = t$, $f(s) = s - \frac{1}{24}$, $r = 1$, all hypotheses hold with $\mathcal{V}_1(\varphi)(0) = \frac{1}{42} \neq 0$, giving a counterexample to the un-halved expansion (`Papers.arxiv_2012_08879.erratum_1_missing_half_in_prop_1`).
   - **Formalized statement**: `Papers.arxiv_2012_08879.prop_3_1_nonlinear_taylor_expansion` establishes the sharp bound with $\frac{1}{2}\mathcal{V}_1(\varphi)(s)\,h^{2r}$.

2. **Sign and $\frac{1}{2}$ factor in the leading asymptotic coefficient $\zeta_{2r}$ (Theorem 3.4 proof, `main.tex:906`, `arXiv:2012.08879v1`)**
   - **Original statement**: Defines $\zeta_{2r} = \mathcal{A}_{2r} + \mathcal{V}_1(\varphi)$ in the expansion $x_n^S(t_i) - \varphi(t_i) = -\zeta_{2r}(t_i)\,h^{2r} + O(h^{2r+2})$.
   - **Note**: Substituting the four terms of the exact error identity (Eq. (3.3), `main.tex:899-902`) combines $+\frac{1}{2}\mathcal{V}_1(\varphi)(t_i)\,h^{2r}$ from Proposition 3.1 with $-\mathcal{M}(I - \pi_n)\varphi(t_i) = -(\mathcal{A}_{2r}\varphi)(t_i)\,h^{2r} + O(h^{2r+2})$ from the linear expansion (Eq. (2.10)), giving
     $$x_n^S(t_i) - \varphi(t_i) = -\Bigl((\mathcal{A}_{2r}\varphi)(t_i) - \tfrac{1}{2}\mathcal{V}_1(\varphi)(t_i)\Bigr)\,h^{2r} + O(h^{2r+2}),$$
     so $\zeta_{2r} = \mathcal{A}_{2r}\varphi - \frac{1}{2}\mathcal{V}_1(\varphi)$. On $\kappa(s, t, u) = \frac{1}{8} u^2$, $\varphi(t) = t$, $f(s) = s - \frac{1}{24}$, $r = 1$, $(\mathcal{A}_2\varphi)(0) = \frac{1}{42}$ and $\mathcal{V}_1(\varphi)(0) = \frac{1}{42}$, so the true coefficient $\zeta_2(0) = \frac{1}{84}$ differs from $\frac{1}{42} + \frac{1}{42} = \frac{1}{21}$ (`Papers.arxiv_2012_08879.erratum_2_sign_and_half_in_zeta2r`).
   - **Formalized statement**: `Papers.arxiv_2012_08879.zeta2r` and `Papers.arxiv_2012_08879.thm_3_4_iterated_galerkin_asymptotic_expansion` use $\zeta_{2r}(s) = (\mathcal{A}_{2r}\varphi)(s) - \frac{1}{2}\mathcal{V}_1(\varphi)(s)$.

3. **Richardson extrapolation weight $2^{4r}$ instead of $2^{2r}$ (Eq. (3.17), `main.tex:916`, `arXiv:2012.08879v1`)**
   - **Original statement**: Defines
     $$x_n^{EX} = \frac{2^{4r} x_{2n}^S - x_n^S}{2^{4r} - 1}$$
     to eliminate the $O(h^{2r})$ error term in Theorem 3.4.
   - **Note**: Because $x_{2n}^S(t_i) - \varphi(t_i) = -\zeta_{2r}(t_i)(h/2)^{2r} + O(h^{2r+2}) = -2^{-2r}\zeta_{2r}(t_i)h^{2r} + O(h^{2r+2})$, eliminating the $h^{2r}$ term requires multiplying $x_{2n}^S$ by $2^{2r}$ (as done in Section 4, `main.tex:966`, where $r = 1$ and $x_n^{EX} = (4x_{2n}^S - x_n^S)/3$). With $2^{4r}$ for $r = 1$ on $\kappa(s, t, u) = \frac{1}{8} u^2$, $\varphi(t) = t$, $f(s) = s - \frac{1}{24}$, the $O(h^2)$ term fails to cancel, leaving $-\frac{1}{420} h^2 + O(h^4)$ (`Papers.arxiv_2012_08879.erratum_3_richardson_exponent_2r_vs_4r`).
   - **Formalized statement**: `Papers.arxiv_2012_08879.richardsonExtrap` and `Papers.arxiv_2012_08879.thm_3_5_richardson_extrapolation` use $\frac{2^{2r}x_{2n}^S - x_n^S}{2^{2r} - 1}$.

4. **Regularity order $C^{2r}$ / $\mathscr{G}_4(r, 0)$ vs. $C^{2r+2}$ / $\mathscr{G}_4(2r+2, 0)$ in Theorem 3.4 and Eq. (3.17) (`main.tex:889, 916`, `arXiv:2012.08879v1`)**
   - **Original statement**: States Theorem 3.4 and the resulting $O(h^{2r+2})$ Richardson extrapolation bound (Eq. (3.17)) under $f \in C^{2r}[0, 1]$ and $\kappa \in \mathscr{G}_4(r, 0)$.
   - **Note**: For $r = 1$, taking $\kappa(s, t, u) = \frac{1}{2}|t|^{3/2} u \in \mathscr{G}_4(1, 0)$, $\varphi(t) = t$, and $f(s) = s - \frac{1}{7} \in C^\infty([0, 1])$ satisfies all standing hypotheses under $d = r = 1$, yet the iterated Galerkin error at $t_0 = 0$ has an uncancelled $h^{7/2}$ singular Euler–Maclaurin term, so neither an $O(h^4)$ remainder in Theorem 3.4 nor an $O(h^4)$ Richardson extrapolation error in Eq. (3.17) holds (`Papers.arxiv_2012_08879.erratum_4_insufficient_regularity_G4_r`).
   - **Formalized statement**: `Papers.arxiv_2012_08879.thm_3_4_iterated_galerkin_asymptotic_expansion` and `Papers.arxiv_2012_08879.thm_3_5_richardson_extrapolation` state the sharp regularity hypothesis $d \ge 2r + 2$ ($f \in C^d([0, 1])$ and $\kappa \in \mathscr{G}_4(d, 0)$, from which $\varphi \in C^d([0, 1])$ is derived via `contDiffOn_of_isUrysohnSolution`).

5. **Missing outer minus sign and extraneous $(t)$ factor in the display formula for $\mathcal{A}_{2r}\varphi(s)$ (Eq. (2.10), `main.tex:412-415`, `arXiv:2012.08879v1`)**
   - **Original statement**: After writing $\mathcal{M}\varphi(t_i) - \mathcal{M}(\pi_n\varphi)(t_i) = (\mathcal{A}_{2r}\varphi)(t_i)\,h^{2r} + O(h^{2r+2})$ (Eq. (2.10), `main.tex:408`), displays
     $$\mathcal{A}_{2r}\varphi(s) = \bar{b}_{2r, 2r} \int_0^1 m(s, t)(t)\varphi^{(2r)}(t)\,dt + \sum_{p=1}^{2r-1} \bar{b}_{2r, p}\Bigl\{\bigl[\partial_t^{2r-p-1}(m(s, t)\varphi^{(p)}(t))\bigr]_{t=0}^{t=1} - \bigl[\partial_t^{2r-p-1}(m(s, t)\varphi^{(p)}(t))\bigr]_{t=s^-}^{t=s^+}\Bigr\}.$$
   - **Note**: Because the local Taylor expansion (`main.tex:405-416`) expands $(\pi_n\varphi - \varphi)$ whereas Eq. (2.10) expands $\mathcal{M}(\varphi - \pi_n\varphi) = -\mathcal{M}(\pi_n\varphi - \varphi)$, the display formula omits the overall minus sign; in addition, the volume integrand on `main.tex:412` contains a typographical $(t)$ factor not present in the $p = 2r$ cell-sum integral. Both literal formulas fail Eq. (2.10) (`Papers.arxiv_2012_08879.erratum_5_coeffA2r_sign_and_spurious_factor`).
   - **Formalized statement**: `Papers.arxiv_2012_08879.coeffA2r` includes the outer minus sign and omits the extraneous $(t)$ factor, matching Eq. (2.10) (`Papers.arxiv_2012_08879.asymptotic_M_sub_proj_partition`).

6. **Transposed $s \leftrightarrow t$ integration variables in the $L^\infty([0, 1])$ Fréchet-derivative norm bounds (Eq. (2.9), `main.tex:386, 389`, `arXiv:2012.08879v1`)**
   - **Original statement**: States on $L^\infty[0, 1]$ that
     $$\|\mathcal{K}'(\varphi)\| \le \sup_{0 \le t \le 1} \int_0^1 |\ell(s, t, \varphi(t))|\,ds, \qquad \|\mathcal{K}''(\varphi)\| \le \sup_{0 \le t \le 1} \int_0^1 |q(s, t, \varphi(t))|\,ds.$$
   - **Note**: For an integral operator $(Lv)(s) = \int_0^1 k(s, t) v(t)\,dt$ on $L^\infty([0, 1])$, the induced norm is the row-sum supremum $\sup_{0 \le s \le 1} \int_0^1 |k(s, t)|\,dt$, whereas `main.tex:386, 389` swap $s$ and $t$ (giving the $L^1$ column-sum bound). On $\kappa(s, t, u) = s u + s u^2$ at $\varphi \equiv 0$ with $v_1 \equiv v_2 \equiv 1$, $|\mathcal{K}'(0)v_1(1)| = 1 > \frac{1}{2}$ and $|\mathcal{K}''(0)(v_1, v_2)(1)| = 2 > 1$ (`Papers.arxiv_2012_08879.erratum_6_transposed_operator_norm_bounds`).
   - **Formalized statement**: `Papers.arxiv_2012_08879.GreenUrysohnKernel` bounds Fréchet derivatives on $L^\infty([0, 1])$ via uniform row bounds over $s \in [0, 1]$.

## Source & Attribution

- **Title**: *Richardson extrapolation for the iterated Galerkin solution of Urysohn integral equations with Green's kernels*
- **Authors / Creators**: Gobinda Rakshit, Akshay S. Rane, Kshitij Patil
- **Preprint & Publication**: `arXiv:2012.08879v1` (<https://arxiv.org/abs/2012.08879v1>), published in *International Journal of Computer Mathematics* (2021), DOI `10.1080/00207160.2021.1986215`
- **Copyright**: Copyright © 2020 Gobinda Rakshit, Akshay S. Rane, and Kshitij Patil
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical license deed at <https://creativecommons.org/licenses/by/4.0/> and full legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>
- **Warranty Disclaimer**: Provided without warranties as set forth in Section 5 of the Creative Commons Attribution 4.0 International Public License (<https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Adaptation / Modification Notice**: This directory and its `.lean` files constitute an AI-generated Lean 4 formalization and accompanying documentation adapted from the original LaTeX preprint `arXiv:2012.08879v1` (no prior-modification notices appear in the source archive)
- **Non-Endorsement**: No endorsement of this formalization by the original authors or licensors is implied

## Module Map

- `Papers/arxiv-2012.08879.lean` — top-level public export of all modules in `Papers.arxiv_2012_08879`.
- `Papers/arxiv-2012.08879/Foundations.lean` — Green's kernel classes $\mathscr{G}(r, 0)$ (`GreenKernel2D`) and $\mathscr{G}_4(r, 0)$ (`GreenUrysohnKernel`), Urysohn integral operator $\mathcal{K}$ (`urysohnOp`), Fréchet derivatives $\mathcal{K}'$–$\mathcal{K}^{(4)}$ (`urysohnDeriv1`–`urysohnDeriv4`), and second- and fourth-order Taylor remainders (`urysohnOp_taylor_second`, `urysohnOp_taylor_fourth`).
- `Papers/arxiv-2012.08879/Leibniz.lean` — differentiation across the diagonal $t = s$ for Green's kernels and proof of Lemma 2.1 (`abs_deriv_urysohnDeriv2_le` and `abs_deriv_urysohnDeriv1_le`).
- `Papers/arxiv-2012.08879/Projection.lean` — uniform partition $t_j = j/n$, piecewise Legendre projection $\pi_n$ of degree $\le r - 1$, $L^\infty$ stability and error estimates, and Chatelin–Lebbar Lemma 9 (`abs_integral_greenKernel_mul_sub_proj_le`).
- `Papers/arxiv-2012.08879/Asymptotics.lean` — Bernoulli–Legendre kernel coefficients $\bar{b}_{k, p}$, leading error profile $\chi_r$, parity vanishing (`bernoulliKernelCoeff_eq_zero_of_odd`), and the shifted Euler–Maclaurin formula on partitioned Green's branches (`extendedEulerMaclaurin_partition`).
- `Papers/arxiv-2012.08879/Expansions.lean` — asymptotic coefficient functionals $\mathcal{A}_{2r}$, $\mathcal{V}_1$, and $\mathcal{V}_2$ (`coeffA2r`, `coeffV1`, `coeffV2`) and the linear partition-point asymptotic expansion (`asymptotic_M_sub_proj_partition`).
- `Papers/arxiv-2012.08879/NonlinearExpansions.lean` — quadratic and cubic projection-error asymptotic expansions (`asymptotic_M2_sq`, `asymptotic_M3_cube`, and `asymptotic_M3_cube_r1`).
- `Papers/arxiv-2012.08879/KernelAlgebra.lean` — addition and composition (`GreenKernel2D.add`, `GreenKernel2D.comp`) preserving Green's kernel regularity $\mathscr{G}(d, 0)$.
- `Papers/arxiv-2012.08879/Resolvent.lean` — Fredholm resolvent construction `resolventGreenKernel` for $(I - \mathcal{K}'(\varphi))^{-1} = I + \mathcal{M}$ and composed Green's kernels `composedGreenKernel` ($w_2$, $w_3$).
- `Papers/arxiv-2012.08879/Iterations.lean` — Galerkin and iterated Galerkin equations (`IsUrysohnSolution`, `IsGalerkinSolution`, `IsIteratedGalerkinSolution`), exact error identity (`iteratedGalerkin_error_identity`), Kulkarni superconvergence (`abs_sub_proj_integral_greenKernel_mul_sub_proj_le`), Atkinson–Potra solution regularity (`contDiffOn_of_isUrysohnSolution`), and $C^d([0, 1])$ extensions (`extendUnitIcc`).
- `Papers/arxiv-2012.08879/APrioriRates.lean` — a priori convergence rates $\|x_n^S - \varphi\|_\infty = O(h^{\min(r+2, 2r)})$ (`iteratedGalerkin_supNorm_bound`) and $\|x_n^G - \varphi\|_\infty = O(h^r)$ (`galerkin_supNorm_bound`).
- `Papers/arxiv-2012.08879/QuadraticCubicLemmas.lean` — quadratic and cubic resolvent asymptotic expansions (Lemma 2.2 `lem_2_2_quadratic_resolvent_expansion` and Lemma 2.3 `lem_2_3_cubic_resolvent_expansion_r1`, `lem_2_3_cubic_resolvent_expansion_ge2`).
- `Papers/arxiv-2012.08879/Propositions.lean` — Propositions 3.1–3.2 (`prop_3_1_nonlinear_taylor_expansion`, `prop_3_2_proj_nonlinear_rem_partition`).
- `Papers/arxiv-2012.08879/MainTheorem.lean` — Proposition 3.3 (`prop_3_3_proj_linear_err_partition`), Main Theorem 3.4 (`thm_3_4_iterated_galerkin_asymptotic_expansion`), and Richardson extrapolation Eq. (3.17) (`thm_3_5_richardson_extrapolation`).
- `Papers/arxiv-2012.08879/Witnesses.lean` — non-degenerate Sturm–Liouville / Hammerstein `GreenUrysohnKernel d` witnesses (`hammersteinCubicKernel`, `sturmLiouvilleQuadKernel`), Banach-contraction non-zero joint witness (`sturmLiouvilleQuad_joint_hypotheses_and_main_theorem`), and closed-form nonlinear Urysohn model (`quadraticRankOneKernel`).
- `Papers/arxiv-2012.08879/Validation.lean` — formal integral-equation counterexamples (`erratum_1_missing_half_in_prop_1` through `erratum_6_transposed_operator_norm_bounds`) refuting the six source discrepancies documented in `## Formalization Notes`.

## Scope & Mathematical Notes

- All theoretical results in Sections 1–3 of `arXiv:2012.08879v1` (Lemma 2.1, Lemma 2.2, Lemma 2.3, Propositions 3.1–3.3, Main Theorem 3.4, and Richardson Extrapolation Eq. (3.17)) are formalized and proved under standard Lean axioms.
- Section 4 of `arXiv:2012.08879v1` presents a discrete numerical quadrature experiment (Tables 4.1–4.2) for a Sturm–Liouville Hammerstein equation; continuous Sturm–Liouville Hammerstein models with genuine diagonal derivative jumps are instantiated in `Witnesses.lean`, while floating-point solver tables are outside the scope of symbolic theorem proving.
- Six mathematical/notational discrepancies in `arXiv:2012.08879v1` (a missing $\frac{1}{2}$ factor in Proposition 3.1, the resulting sign and $\frac{1}{2}$ factor in $\zeta_{2r}$ in Theorem 3.4, $2^{4r}$ vs. $2^{2r}$ in the general Richardson formula, $C^{2r+2}$ / $\mathscr{G}_4(2r+2, 0)$ vs. $C^{2r}$ / $\mathscr{G}_4(r, 0)$ regularity in Theorem 3.4 and Eq. (3.17), the missing outer minus sign and extraneous $(t)$ factor in the display formula for $\mathcal{A}_{2r}\varphi(s)$, and transposed $s \leftrightarrow t$ variables in the $L^\infty$ Fréchet-derivative bounds Eq. (2.9)) are documented in `## Formalization Notes` and formally refuted in `Papers/arxiv-2012.08879/Validation.lean`.
