# Inaccuracy Measures for Concomitants of Generalized Order Statistics in the Morgenstern Family

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of S. Daneshi, A. Nezakati, S. Tahmasebi, and M. Longobardi,
*Inaccuracy measures for concomitants of generalized order statistics in Morgenstern family*
(`arXiv:2009.01800v1`).

## Source & Attribution

- **Title**: *Inaccuracy measures for concomitants of GOS in Morgenstern family*
- **Author(s)**: S. Daneshi, A. Nezakati, S. Tahmasebi, M. Longobardi
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2009.01800 (`arXiv:2009.01800v1`); arXiv math.ST (2020)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, remarks, propositions, theorems, and analytical examples in
Sections 1–3 of `arXiv:2009.01800v1` are formalized in Lean 4 under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or `sorry`s.

- **Statement discrepancies and clarified domain guards**: Four mathematical discrepancies in
  `arXiv:2009.01800v1` (Example 2 logistic coefficients, Example 6 GBED upper-record sign,
  Example 9 inverse Weibull missing factor of $2$, and Example 11 uniform-spacing Dirichlet
  covariances) together with clarified domain and boundary conditions (Example 9's integrability
  condition $\beta_2 > 1$ and the strict-sign sample-size guard $n > 1$ in Examples 5, 7, 8,
  and 9) are documented with formal witnesses and exact statements in
  [Formalization Notes](#formalization-notes).
- **Numerical tables**: Tables 1–2 list decimal evaluations of the mean and variance formulas in
  Examples 10–11 at selected parameter values; the underlying exact mean, variance, monotonicity,
  and asymptotic variance-decay theorems are proved analytically, while the rounded decimal
  entries of Tables 1–2 are not separately tabulated.

## Module Structure

All paper declarations live in `namespace Papers.arxiv_2009_01800` across the modules under
`Papers/arxiv_2009_01800/`:

- `Papers/arxiv_2009_01800/Defs.lean`: GOS parameters $\gamma_r$ and $C^*(r, n, m, k)$, FGM
  joint CDF and density (bridged to `ProbabilityTheory.Copula.fgm`), concomitant densities and
  CDFs for GOS, order statistics, upper record values, and INID extremes, density normalization,
  quantile functionals, and empirical CPI definitions.
- `Papers/arxiv_2009_01800/Inaccuracy.lean`: Section 2 Kerridge inaccuracy for GOS, order
  statistics (including the two-sample reduction), Remarks 1–2, Example 5 (INID extremes), upper
  record values, Remark 3 (reverse inaccuracy), and quantile-density representations.
- `Papers/arxiv_2009_01800/InaccuracyExponential.lean`: Examples 1 and 6 (GBED order statistics
  and upper record values, plus counterexample to the sign discrepancy in Example 6).
- `Papers/arxiv_2009_01800/InaccuracyLogistic.lean`: Example 2 (Morgenstern bivariate logistic
  on both $\mathbb{R}$ and $(0, \infty)$, plus counterexample to the rounded coefficients).
- `Papers/arxiv_2009_01800/InaccuracyRayleigh.lean`: Example 3 (Morgenstern bivariate Rayleigh).
- `Papers/arxiv_2009_01800/InaccuracyGeneralizedExp.lean`: Example 4 (MTBGED and strict digamma
  positivity $2 D(\lambda) - (\lambda - 1)/\lambda > 0$).
- `Papers/arxiv_2009_01800/CumulativePastInaccuracy.lean`: Section 2.1 cumulative past inaccuracy
  (CPI), Remark 4 (reverse CPI), and Propositions 1 and 2.
- `Papers/arxiv_2009_01800/CumulativePastInaccuracyExamples.lean`: Examples 7 (MTBUD), 8 (GBED),
  and 9 (inverse Weibull, plus counterexample to the omitted factor of $2$ in
  $D_{\alpha,\theta_2}(n)$).
- `Papers/arxiv_2009_01800/EmpiricalCPI.lean`: Section 3 empirical CPI estimator, Examples 10
  (MTBGED $\lambda = 1$) and 11 (MTBUD $\theta_1 = \theta_2 = 1$, exact Dirichlet variance and
  counterexample to the independent-spacings variance formula), and Theorem 1 (strong
  consistency).
- `Papers/arxiv_2009_01800/EmpiricalCPICLT.lean`: Section 3 Theorem 2 (Lyapunov central limit
  theorem for the standardized empirical CPI under exponential marginals).

Supporting reusable theory in `PaperLib/`:

- `PaperLib/InformationTheory/Entropy/CumulativeEntropy.lean`: Kerridge inaccuracy,
  cumulative entropy, cumulative past inaccuracy, empirical cumulative entropy, and
  Glivenko–Cantelli almost sure consistency.
- `PaperLib/Probability/ExtremeValue/OrderStatisticSpacing/ExponentialSpacings.lean`:
  Rényi representation of i.i.d. exponential order-statistic spacings and exponential third
  central moment.

## Verification

```bash
lake build --no-ansi -q Papers_arxiv_2009_01800
```

## Formalization Notes

This section records mathematical discrepancies and clarified domain/boundary conditions
identified during the Lean 4 formalization of S. Daneshi, A. Nezakati, S. Tahmasebi, and
M. Longobardi, *Inaccuracy measures for concomitants of generalized order statistics in
Morgenstern family* (`arXiv:2009.01800v1`, `nm_instr.tex`). Every statement discrepancy below is
backed by a machine-checked counterexample and a proved exact statement in
`Papers/arxiv_2009_01800/`.

### 1. Section 2, Example 2 (Eq. (10) and following display, lines 166–184)

- **Compiled statement**: For the Morgenstern type bivariate standard logistic distribution with
  marginal CDF $F_Y(y) = (1 + e^{-y})^{-1}$, the paper states
  $$I(f_{Y_{[r:n]}}, f_Y) = 1 - 0.6 \alpha \left(\frac{n - 2r + 1}{n + 1}\right), \qquad
    D_\alpha(n) = 1.2 \alpha \left(\frac{n - 1}{n + 1}\right).$$
- **Discrepancy**:
  1. Over the full support $\mathbb{R}$ of the logistic distribution, the integrand
     $(1 - 2 F_Y(y)) \log f_Y(y)$ is odd under $y \mapsto -y$, so the exact inaccuracy is
     $-\int_{-\infty}^\infty f_{Y_{[r:n]}}(y) \log f_Y(y)\,dy = 2$ (independent of $\alpha, r, n$)
     and $D_\alpha(n) = 0$.
  2. Over the positive half-line $(0, \infty)$ (matching the paper's integral definition
     $-\int_0^\infty$), exact evaluation yields
     $$I(f_{Y_{[r:n]}}, f_Y) = 1 - \left(\frac{1}{4} + \frac{1}{2}\log 2\right) \alpha
         \left(\frac{n - 2r + 1}{n + 1}\right), \qquad
       D_\alpha(n) = \left(\frac{1}{2} + \log 2\right) \alpha
         \left(\frac{n - 1}{n + 1}\right),$$
     where $\frac{1}{4} + \frac{1}{2}\log 2 \approx 0.59657 < 0.6$ and
     $\frac{1}{2} + \log 2 \approx 1.19315 < 1.2$; thus the exact equalities with `0.6` and `1.2`
     do not hold.
- **Formal counterexample**: `Papers.arxiv_2009_01800.logistic_erratum_counterexample`
  (`Papers/arxiv_2009_01800/InaccuracyLogistic.lean`) at $n = 2, r = 1, \alpha = 1$, refuting
  both `0.6` and `1.2` equalities on $(0, \infty)$ and on $\mathbb{R}$.
- **Exact statements**: `logistic_orderStat_inaccuracy`, `logistic_orderStat_diff`,
  `logistic_fullLine_inaccuracy`, and `logistic_fullLine_diff`.

### 2. Section 2, Example 5 (Eqs. (16)–(17) and display for $A_n$, lines 254–272)

- **Compiled statement**: For independent non-identically distributed Morgenstern random vectors,
  the paper derives
  $$A_n = I(f_{[n:n]}, f_Y) - I(f_{[1:n]}, f_Y) = -\frac{2(n - 1)}{n(n + 1)}\Delta$$
  and states: "If $\Delta > 0$ ($\Delta < 0$), then $A_n < 0$ ($A_n > 0$)."
- **Clarified boundary condition**: The strict-sign conclusion requires $n \ge 2$ ($1 < n$). When
  $n = 1$, the factor $n - 1$ vanishes and $A_1 = 0$ identically regardless of the sign of
  $\Delta$ (even when $\Delta \ne 0$).
- **Formalized statements**: `inidConcomitant_inaccuracy_diff` holds for all $n$, while the
  strict-sign theorems `inidConcomitant_inaccuracy_diff_neg_of_pos` and
  `inidConcomitant_inaccuracy_diff_pos_of_neg` (`Papers/arxiv_2009_01800/Inaccuracy.lean`) make
  the boundary guard `2 ≤ n` explicit.

### 3. Section 2, Example 6 (Eq. (20) and following displays, lines 279–303)

- **Compiled statement**: For the Gumbel bivariate exponential distribution (GBED) and upper
  record values, the paper states
  $$I(f_{R_{[r]}}, f_Y) = (1 + \log \theta_2) + \frac{\alpha}{2}(2^{1 - r} - 1), \qquad
    A_\alpha(r) = -\alpha 2^{-r}, \qquad
    B_{\alpha,n}(r) = \frac{\alpha}{2}(2^{1 - r} - 1),$$
  with $A_\alpha(r)$ and $B_{\alpha,n}(r)$ positive for $\alpha < 0, r > 1$ and negative for
  $\alpha > 0, r > 1$.
- **Discrepancy**: Substituting $H(Y) = 1 + \log \theta_2$ and
  $\phi_f = -\frac{3}{4} - \frac{1}{2}\log \theta_2$ into Eq. (18) gives
  $$(1 + \alpha(2^{1 - r} - 1))(1 + \log \theta_2)
      + 2\alpha(2^{1 - r} - 1)\left(-\frac{3}{4} - \frac{1}{2}\log \theta_2\right)
    = (1 + \log \theta_2) - \frac{\alpha}{2}(2^{1 - r} - 1),$$
  with a minus sign rather than a plus sign (consistent with Example 1, where the GOS coefficient
  is $-\frac{\alpha}{2} C^*(r, n, m, k)$). Consequently,
  $$A_\alpha(r) = I(f_{R_{[r]}}, f_Y) - I(f_{R_{[r - 1]}}, f_Y) = \alpha 2^{-r}, \qquad
    B_\alpha(r) = I(f_{R_{[r]}}, f_Y) - H(Y) = -\frac{\alpha}{2}(2^{1 - r} - 1),$$
  which are positive for $\alpha > 0, r > 1$ and negative for $\alpha < 0, r > 1$.
- **Formal counterexample**: `Papers.arxiv_2009_01800.gbed_record_erratum_counterexample`
  (`Papers/arxiv_2009_01800/InaccuracyExponential.lean`) at $\theta_2 = 1, r = 2, \alpha = 1$.
- **Exact statements**: `gbed_record_inaccuracy`, `gbed_record_diff`,
  `gbed_record_diff_pos`/`neg`/`zero`, `gbed_record_sub_entropy`, and
  `gbed_record_sub_entropy_pos`/`neg`/`zero`.

### 4. Section 2.1, Example 7 (Eq. (24) and display for $D_{\alpha,\theta_2}(n)$, lines 353–372)

- **Compiled statement**: From Eq. (24) for MTBUD, the paper states that
  $$D_{\alpha,\theta_2}(n) = I(F_{Y_{[n:n]}}, F_Y) - I(F_{Y_{[1:n]}}, F_Y)
    = \frac{5\alpha\theta_2(-n + 1)}{18(n + 1)}$$
  is positive, negative, or zero whenever $-1 \le \alpha < 0$, $0 < \alpha \le 1$, or
  $\alpha = 0$, respectively.
- **Clarified boundary condition**: Unlike Examples 1–4, the strict-sign classification omits
  the sample-size guard $n > 1$; when $n = 1$, $D_{\alpha,\theta_2}(1) = 0$ identically for all
  $\alpha$.
- **Formalized statements**: `cpi_uniformMeasure_diff` holds for all `1 ≤ n`, the strict-sign
  theorems `cpi_uniformMeasure_diff_pos` and `cpi_uniformMeasure_diff_neg` require `1 < n`, and
  `cpi_uniformMeasure_diff_eq_zero` covers both $n = 1$ and $\alpha = 0$
  (`Papers/arxiv_2009_01800/CumulativePastInaccuracyExamples.lean`).

### 5. Section 2.1, Example 8 (Eq. (25) and display for $Q_{\alpha,\theta_2}(n)$, lines 373–386)

- **Compiled statement**: From Eq. (25) for GBED, the paper states that
  $$Q_{\alpha,\theta_2}(n) = I(F_{Y_{[n:n]}}, F_Y) - I(F_{Y_{[1:n]}}, F_Y)
    = \frac{\alpha\theta_2(-n + 1)}{2(n + 1)}$$
  is positive, negative, or zero whenever $-1 \le \alpha < 0$, $0 < \alpha \le 1$, or
  $\alpha = 0$, respectively.
- **Clarified boundary condition**: As in Example 7, the strict-sign statements omit the guard
  $n > 1$; when $n = 1$, $Q_{\alpha,\theta_2}(1) = 0$ identically for all $\alpha$.
- **Formalized statements**: `cpi_expMeasure_diff` holds for all `1 ≤ n`, the strict-sign
  theorems `cpi_expMeasure_diff_pos` and `cpi_expMeasure_diff_neg` require `1 < n`, and
  `cpi_expMeasure_diff_eq_zero` covers both $n = 1$ and $\alpha = 0$
  (`Papers/arxiv_2009_01800/CumulativePastInaccuracyExamples.lean`).

### 6. Section 2.1, Example 9 (Eq. (26) and display for $D_{\alpha,\theta_2}(n)$, lines 387–406)

- **Compiled statement**: From Eq. (26) for the Morgenstern type bivariate inverse Weibull
  distribution, the paper states
  $$D_{\alpha,\theta_2}(n) = I(F_{Y_{[n:n]}}, F_Y) - I(F_{Y_{[1:n]}}, F_Y)
    = \alpha \frac{\theta_2 (1 - n)}{\beta_2 (n + 1)}
      \Gamma\!\left(\frac{\beta_2 - 1}{\beta_2}\right)\left(1 - 2^{1/\beta_2 - 1}\right),$$
  and classifies $D_{\alpha,\theta_2}(n)$ as positive, negative, or zero whenever
  $-1 \le \alpha < 0$, $0 < \alpha \le 1$, or $\alpha = 0$, respectively.
- **Discrepancy and clarified domain/boundary conditions**:
  1. **Factor of $2$ in $D_{\alpha,\theta_2}(n)$**: Because
     $\frac{n - 2n + 1}{n + 1} - \frac{n - 2 + 1}{n + 1} = \frac{2(1 - n)}{n + 1}$, the displayed
     formula omits a factor of $2$. The exact difference is
     $$D_{\alpha,\theta_2}(n)
       = 2\alpha \frac{\theta_2 (1 - n)}{\beta_2 (n + 1)}
         \Gamma\!\left(\frac{\beta_2 - 1}{\beta_2}\right)\left(1 - 2^{1/\beta_2 - 1}\right).$$
     (The qualitative sign trichotomy in $\alpha$ is unaffected for $n > 1$ and $\beta_2 > 1$.)
  2. **Integrability guard ($\beta_2 > 1$)**: For the inverse Weibull marginal
     $F_Y(y) = \exp(-(\theta_2 / y)^{\beta_2})$ on $(0, \infty)$, the integrand
     $-F_Y(y)\log F_Y(y) = (\theta_2 / y)^{\beta_2}\exp(-(\theta_2 / y)^{\beta_2})$ decays as
     $\theta_2^{\beta_2} y^{-\beta_2}$ for $y \to \infty$, so $\mathcal{CE}(Y)$ converges on
     $(0, \infty)$ if and only if $\beta_2 > 1$ (it diverges for $0 < \beta_2 \le 1$, where
     $(\beta_2 - 1)/\beta_2 \le 0$). The Lean theorems explicitly require `1 < β₂` (together with
     `0 < θ₂`).
  3. **Strict-sign sample-size guard ($n > 1$)**: As in Examples 7–8, the strict-sign
     classification omits the guard $n > 1$; at $n = 1$, $D_{\alpha,\theta_2}(1) = 0$
     identically.
- **Formal counterexample**: `Papers.arxiv_2009_01800.cpi_invWeibullCdf_diff_ne_source_formula`
  and ground instance `Papers.arxiv_2009_01800.cpi_invWeibullCdf_diff_counterexample`
  (`Papers/arxiv_2009_01800/CumulativePastInaccuracyExamples.lean`) at
  $\alpha = 1, \theta_2 = 1, \beta_2 = 2, n = 2$.
- **Exact statements**: `integrableOn_Ioi_invWeibullCdf_mul_log`,
  `cumulativeEntropy_invWeibullCdf`, `cpi_concomitantOrderStatCdf_invWeibullCdf`,
  `cpi_invWeibullCdf_diff`, and `cpi_invWeibullCdf_diff_pos`/`neg`/`eq_zero` (with `1 < n` on
  the strict-sign theorems and `n = 1 ∨ α = 0` on `cpi_invWeibullCdf_diff_eq_zero`).

### 7. Section 3, Example 11 (Eq. (36) and Table 2, lines 470–484 and Table 2)

- **Compiled statement**: For i.i.d. samples from MTBUD with $\theta_1 = \theta_2 = 1$ (marginal
  $\mathrm{Uniform}(0, 1)$), the paper states that the sample spacings $U_j$ are independent
  $\mathrm{Beta}(1, n)$ random variables and deduces Eq. (36):
  $$\mathrm{Var}[\widehat{I}(F_{R_{[r]}}, F_Y)]
    = \frac{n}{(n + 1)^2 (n + 2)} \sum_{j=1}^{n-1} w_j^2,$$
  where $w_j = \frac{j}{n}(-\log \frac{j}{n})[1 + \alpha(2^{1 - r} - 1)(1 - \frac{j}{n})]$.
- **Discrepancy**: While each spacing $U_j$ has marginal $\mathrm{Beta}(1, n)$ distribution, the
  spacing vector $(U_0, \dots, U_n)$ follows $\mathrm{Dirichlet}(1, \dots, 1)$ (summing to $1$)
  and its coordinates are not independent: every distinct pair $(U_i, U_j)$ has strictly
  negative covariance $\mathrm{Cov}(U_i, U_j) = -1 / ((n + 1)^2 (n + 2))$
  (`mtbud_spacings_not_indep`). Including these covariances gives the exact variance
  $$\mathrm{Var}[\widehat{I}(F_{R_{[r]}}, F_Y)]
    = \frac{(n + 1)\sum_{j=1}^{n-1} w_j^2 - \left(\sum_{j=1}^{n-1} w_j\right)^2}
           {(n + 1)^2 (n + 2)},$$
  which is strictly smaller than the independent-spacings formula for every $n \ge 3$, $r \ge 1$,
  and $|\alpha| \le 1$ (`variance_empiricalCPIRecord_uniformMeasure_lt_claimed`). The variance
  column of Table 2 was computed from the independent-spacings formula. (Both the expectation
  formula in Eq. (35) and $\lim_{n \to \infty} \mathrm{Var}[\widehat{I}(F_{R_{[r]}}, F_Y)] = 0$
  remain valid.)
- **Formal counterexample**: `Papers.arxiv_2009_01800.mtbud_variance_formula_counterexample`
  (`Papers/arxiv_2009_01800/EmpiricalCPI.lean`) on the canonical product space of three i.i.d.
  $\mathrm{Uniform}(0, 1)$ random variables at $n = 3, r = 2, \alpha = 0$.
- **Exact statements**: `mtbud_spacings_not_indep`,
  `variance_empiricalCPIRecord_uniformMeasure`,
  `variance_empiricalCPIRecord_uniformMeasure_lt_claimed`, and
  `tendsto_variance_empiricalCPIRecord_uniformMeasure`.
