# Formalization of `arXiv:2011.09147v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Nicola Cufaro Petroni and Piergiacomo
Sabino, *"Tempered stable distributions and finite variation Ornstein-Uhlenbeck processes"*
(`arXiv:2011.09147v1`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) using canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers.

## Formalization Notes

The notes below record mathematical discrepancies found in compiled statements and proofs of
Nicola Cufaro Petroni and Piergiacomo Sabino, *"Tempered stable distributions and finite
variation Ornstein-Uhlenbeck processes"* (`arXiv:2011.09147v1`), together with Lean 4
counterexample theorems and amended formulations verified in `Papers/arxiv_2011_09147/`.

1. **Section 3, Proposition 3.2**:
   - *Printed statement*: Assumes a one-sided tempering function $q$ satisfies
     $q(x) - q(\gamma x) = o(x^\alpha)$ as $x \to 0^+$ for all $\gamma > 0$, and concludes
     $\Lambda_a = \int_0^{+\infty} \nu_2(x)\,dx < +\infty$ (deducing integrability from
     $o(x^{-1})$ near $0^+$).
   - *Discrepancy*: For $0 < \alpha < 1$, a nonnegative $o(x^{-1})$ function near $0^+$ need not
     be Lebesgue integrable.
   - *Counterexample*: `Papers.arxiv_2011_09147.erratumTemperingFn` in
     `TemperedStableOU.lean` is a valid one-sided tempering function
     (`isOneSidedTemperingFunction_erratumTemperingFn`) satisfying $q(x) - q(\gamma x) =
     o(x^\alpha)$ for every $\gamma > 0$ (`erratumTemperingFn_littleO`), yet
     $\nu_2$ fails integrability (`not_integrableOn_erratumRemDensity₂`).
   - *Repair*: `tsSubARemainder_eq_conv_compoundPoisson` assumes `IntegrableOn` of $\nu_2$ on
     $(0, \infty)$ directly (which holds automatically at $\alpha = 0$ via
     `frullani_lintegral_alpha_zero` when $q(0^+) = 1$, and for $0 < \alpha < 1$ under
     $q(x) - q(x/a) = O(x^{\alpha+\varepsilon})$ with $\varepsilon > 0$ via
     `integrableOn_tsSubRemDensity₂_of_isBigO`).

2. **Section 3, Equations (27)–(28)**:
   - *Printed statement*: After deriving $\int_0^{+\infty} \nu_L(x)\,dx = T c b$ and
     $\nu_L(x) = -T c b\,q'(x)$ for the time-$T$ BDLP random variable $L(T)$, Equation (27) writes
     $L(t) = \sum_{k=1}^{N(t)} J_k$ where $N(t)$ has unit-time Poisson rate $\lambda = c b$
     (under the Section 2 convention $\psi_L(u, t) = (t/T)\psi_L(u)$, so $\mathbb{E}[N(T)] =
     T c b$), and Equation (28) writes $f_J(x) = \nu_L(x)/\lambda = -q'(x)$.
   - *Discrepancy*: Because $\nu_L$ is the Lévy density of $L(T)$ (total mass $T c b$) while
     $\lambda = c b$ is the unit-time Poisson rate of $N(t)$, Equation (28) omits the factor $1/T$
     in $f_J(x) = \nu_L(x)/(T\lambda) = -q'(x)$ whenever $T \neq 1$.
   - *Counterexample*: `tsOuAlphaZeroBdlp_printedIntensity_ne_true` in `AlphaZeroBdlp.lean`
     (for $q(x) = e^{-\beta x}$, $\beta, c, b > 0$, $T > 0$, $T \neq 1$).
   - *Repair*: `tsOuAlphaZeroBdlp_eq_compoundPoisson` proves that the time-$T$ BDLP law $L(T)$
     equals the compound Poisson distribution with time-$T$ intensity `tsOuAlphaZeroBdlpIntensity`
     ($T c b$) and jump PDF $f_J(x) = -q'(x)$, matching the unit-time Poisson rate $\lambda = c b$
     of $N(t)$ in `LawranceIdentity.lean` and `prop_ctsou_alpha_zero`.

3. **Section 4, Equation (34)**:
   - *Printed statement*: Writes $f_J(x) = \frac{\alpha}{a^{-\alpha} - 1} \int_1^{1/a}
     \frac{(\beta v)^{1-\alpha} x^{-\alpha} v^{\alpha-1}}{\Gamma(1-\alpha)}\,dv$, omitting
     the factor $e^{-\beta v x}$.
   - *Discrepancy*: Without $e^{-\beta v x}$, the integrand is proportional to $x^{-\alpha}$ on
     $(0, \infty)$, so it is not Lebesgue integrable and cannot define a PDF.
   - *Counterexample*: `not_integrableOn_printedCtsOuJumpPDF` in `CTSOU.lean` at
     $(\alpha, \beta, a) = (1/2, 1, 1/2)$.
   - *Repair*: `ctsOuJumpPDF` includes $e^{-\beta v x}$ (`ctsOuJumpPDF_eq_tsSubRemDensity₂_div`,
     `ctsOuMixRateMeasure_bind_gammaMeasure`).

4. **Section 4, proof of Proposition 4.1 (first auxiliary integral)**:
   - *Printed statement*: Writes $e^{-\beta x} - e^{-\beta x / a} = \int_0^{1/a} \beta x
     e^{-\beta v x}\,dv$.
   - *Discrepancy*: The lower limit should be $1$, not $0$; with lower limit $0$, the integral
     evaluates to $1 - e^{-\beta x / a}$.
   - *Counterexample*: `printedCtsOuExpDiff_ne` in `CTSOU.lean` at $(\beta, a, x) = (1, 1/2, 1)$.
   - *Repair*: `exp_neg_mul_sub_eq_intervalIntegral` uses integration limits `1..(1 / a)`.

5. **Section 4, proof of Proposition 4.1 (final display)**:
   - *Printed statement*: Writes $f_J(x) = \frac{\alpha}{a^{-\alpha} - 1} \int_1^a
     \frac{(\beta v)^{1-\alpha} x^{1-\alpha} v^{\alpha-1}}{\Gamma(1-\alpha)}\,dv$.
   - *Discrepancy*: The upper limit is $a < 1$ rather than $1/a$, the power of $x$ is $1-\alpha$
     rather than $-\alpha$, and $e^{-\beta v x}$ is omitted; this makes the formula negative for
     $0 < a < 1$.
   - *Counterexample*: `printedCtsOuSecondIntegral_ne` in `CTSOU.lean` at
     $(\alpha, \beta, a, x) = (1/2, 1, 1/2, 1)$.
   - *Repair*: `ctsOuJumpPDF` and `ctsOuJumpPDF_eq_tsSubRemDensity₂_div` in `CTSOU.lean`.

6. **Section 4, Remark 1, Equation (36), and Section 6.1, Algorithm 1 (step 7)**:
   - *Printed statement*: Writes $V \stackrel{d}{=} \bigl(1 + \frac{(a^{-\alpha} - 1) U}{\alpha}
     \bigr)^{1/\alpha}$ for $U \sim \mathrm{Unif}(0, 1)$.
   - *Discrepancy*: The extraneous division by $\alpha$ inside the base causes $V$ to take
     values above $1/a$ with positive probability whenever $0 < \alpha < 1$, $0 < a < 1$, whereas
     $f_V$ is supported on $[1, 1/a]$.
   - *Counterexample*: `map_printedCtsOuMixRateInvCDF_ne` in `CTSOU.lean` for all
     $0 < \alpha < 1$, $0 < a < 1$.
   - *Repair*: `ctsOuMixRateInvCDF` uses $(1 + (a^{-\alpha} - 1) U)^{1/\alpha}$
     (`map_ctsOuMixRateInvCDF_uniformMeasure`).

7. **Section 6.2, Algorithm 2 (line 5)**:
   - *Printed statement*: Cites Equation (33) ($\Lambda_a = c \Gamma(1-\alpha) (\beta^\alpha /
     \alpha)(1 - a^\alpha)$) as the Poisson intensity $\Lambda_a$ for an OU-CTS process.
   - *Discrepancy*: Algorithm 2 simulates an OU-CTS process whose compound Poisson intensity is
     given by Equation (38) (`ouCtsRemIntensity`), not the CTS-OU intensity Equation (33)
     (`ctsOuRemIntensity`).
   - *Counterexample*: `ctsOuRemIntensity_ne_ouCtsRemIntensity` in `OUCTSEquivalence.lean` at
     $(T, b, c, \alpha, \beta, a) = (1, 1, 1, 1/2, 1, 1/4)$.
   - *Repair*: `alg_ou_step_eq_ouCtsInnovationMeasure` uses `ouCtsRemIntensity` (Equation (38)).

8. **Section 6.2, piecewise-linear envelope $g_\ell(w)$**:
   - *Printed statement*: Defines $g_\ell(w) = \frac{f_W(w_\ell) - f_W(w_{\ell-1})}{w_\ell -
     w_{\ell-1}} w + f_W(w_{\ell-1})$ on $\mathcal{I}_\ell = [w_{\ell-1}, w_\ell]$.
   - *Discrepancy*: Omitting the horizontal shift $-w_{\ell-1}$ raises $g_\ell(w)$ above the
     secant chord on every subinterval $\ell \ge 2$, giving total area $G_L^{\mathrm{printed}} =
     f_W(1)(1 - \frac{1}{2L}) \to f_W(1) > 2$ rather than $1$ as $L \to \infty$.
   - *Counterexamples*: `printedSecantArea_eq`, `printedSecantArea_ne_ouCtsSecantArea`,
     `not_tendsto_printedSecantArea_one`, `printedSecantArea_exp_neg_two_half_two_ne` in
     `Simulation.lean`.
   - *Repair*: `secantLine` uses $((f(w_\ell) - f(w_{\ell-1})) / (w_\ell - w_{\ell-1})) (w -
     w_{\ell-1}) + f(w_{\ell-1})$, so `ouCtsSecantArea` converges to $1$
     (`tendsto_ouCtsSecantArea_atTop`).

9. **Section 6.2, Algorithm 3 (line 2)**:
   - *Printed statement*: Uses the loop condition `while` $u \le f_W(y) / g_L(y)$.
   - *Discrepancy*: This accepts when $u > f_W(y) / g_L(y)$ rather than when $u \le f_W(y) /
     g_L(y)$, yielding the complementary envelope residual law instead of $f_W$.
   - *Counterexample*: `rejectionAcceptedLaw_inverted_ne` in `Simulation.lean` for all
     $0 < a < 1$, $\alpha > 0$, $L > 0$.
   - *Repair*: `ouCtsAcceptRatio` enforces $u \le f_W(y) / g_L(y)$ for acceptance, yielding
     `rejectionAcceptedLaw_ouCtsSecant`.

10. **Section 6.2, Algorithm 3 (line 6)**:
    - *Printed statement*: Sets $v \leftarrow a^{-\alpha y}$.
    - *Discrepancy*: The change of variable in Section 6.2 is $V = a^{-W}$, not
      $a^{-\alpha W}$; pushing $f_W$ forward by $y \mapsto a^{-\alpha y}$ produces the wrong
      support $[1, a^{-\alpha}]$ and disagrees with $f_V$ whenever $0 < \alpha < 1$.
    - *Counterexample*: `map_wrong_rpow_ouCtsMixExpMeasure_ne` in `Simulation.lean` for all
      $0 < a, \alpha < 1$.
    - *Repair*: `map_rejectionAcceptedLaw_ouCtsSecant` pushes forward by $w \mapsto a^{-w}$.

11. **Section 7.2, Equation (47)**:
    - *Printed statement*: Writes $c_{X, k}(x_0, \Delta t) = x_0 e^{-b \Delta t} \delta_{k, 1} +
      \frac{c(1 - e^{-k \Delta t})}{T b\,k \beta^{k-\alpha}} \Gamma(k - \alpha)$.
    - *Discrepancy*: Omits the mean-reversion rate $b$ inside $e^{-k b \Delta t}$.
    - *Counterexample*: `printedOuCtsCumulant_ne_true` in `OUCTSCumulants.lean` at
      $(T, b, c, \beta, \alpha, \Delta t, k) = (1, 10, 0.8, 1.4, 0.5, 1/365, 1)$.
    - *Repair*: `cumulant_id_ouCtsTransition` proves the exact formula with $1 - e^{-k b \Delta t}$
      and reproduces Tables 3–4 (`benchmark_ou_cts_1_365_ig`, `benchmark_ou_cts_30_365_ig`).

12. **Section 7.2, Approximation 2 vs. Table 4**:
    - *Printed statement*: Describes Approximation 2 as $e^{-k t} L(t)$ with $L(t) \sim
      \mathcal{CTS}(\alpha, \beta/a, c t)$.
    - *Discrepancy*: Aside from the exponential typo $e^{-k t}$ vs. $a = e^{-b t}$, scaling the
      rate to $\beta / a$ in addition to scaling the increment by $a$ yields double-scaled first
      cumulant $100 \kappa_1 < 2.88$ at $(b, c, \beta, \alpha, \Delta t) = (10, 0.8, 1.4, 0.5,
      30/365)$ rather than the tabulated $4.34$ (`35.4%` error in Table 4).
      The tabulated Approximation 2 relative errors for $k = 1, \dots, 4$ (`35.5–35.6%`,
      `60.6–60.7%`, `77.1–77.2%`, `87.2–87.3%`) instead match $a L(\Delta t)$ with unscaled rate
      $L(\Delta t) \sim \mathcal{CTS}(\alpha, \beta, c \Delta t)$.
    - *Counterexample & verification*: `approx2_doubleScaled_cumulant_ne_table` in
      `OUCTSCumulants.lean`.

## Source & Attribution

- **Title**: *Tempered stable distributions and finite variation Ornstein-Uhlenbeck processes*
- **Author(s)**: Nicola Cufaro Petroni, Piergiacomo Sabino
- **Copyright**: Copyright © 2020 Nicola Cufaro Petroni, Piergiacomo Sabino (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.09147 (`arXiv:2011.09147v1`); arXiv math.PR (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and README.md are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

Every compiled definition, proposition, algorithm specification, remark, and analytical
numerical-benchmark bound in `arXiv:2011.09147v1` (plus Tables 1–4) is formalized
without `sorry` under standard Lean axioms (`#print axioms` shows no extra axioms or
megatheorems):

- **Shared Probability Prerequisites (`PaperLib/Probability/LevyProcess/`)**:
  - `SelfDecomposable.lean`: self-decomposable laws, $a$-remainders (`IsARemainder`), Sato
    $k$-functions (`IsSatoKFunction`), Lévy triplets, and finite-variation / subordinator pure-jump
    decompositions.
  - `SubordinatorCumulants.lean`: exponential integrability and exact cumulants of pure-jump
    finite-variation Lévy laws and convolutions.
  - `OUTransition.lean`: Ornstein–Uhlenbeck stationary tail $U$, stationary/transition Lévy
    densities (`ouStationaryLevyDensity`, `ouTransitionLevyDensity`), ODE characterization, and
    OU transition cumulants.
- **Paper Formalization (`Papers/arxiv_2011_09147/`)**:
  - `ClassicalTemperedStable.lean`: one-sided $\mathcal{CTS}(\alpha, \beta, c)$ laws, Lévy
    measures, Sato $k$-functions, self-decomposability, characteristic exponents, and exact
    cumulants (Equation (45)).
  - `OUPreliminaries.lean`: Section 2 OU transition measures (Equations (4), (7)),
    $a$-remainder composition, discrete-time AR(1) recursion (Equation (16)), stationary
    integral (Equations (8)–(9)), BDLP-to-transition identities (Equations (10)–(11)), and
    cumulants (Equations (12)–(15)).
  - `TemperedStableLaws.lean`: bilateral finite-variation TS laws (Equation (17)), bilateral CTS
    subordinator splitting, threshold-rescaled Sato triplet (Proposition 3.1, Equations (18)–(21)),
    OU transition links (Equation (22)), and FV difference of subordinators (Equations (23)–(24)).
  - `TemperedStableOU.lean`: one-sided TS $a$-remainders (Proposition 3.2, Equations (25)–(26)),
    Frullani integrability at $\alpha = 0$, $O(x^{\alpha+\varepsilon})$ integrability repair, and
    the explicit $o(x^\alpha)$ counterexample `erratumTemperingFn`.
  - `AlphaZeroBdlp.lean`: $\alpha = 0$ compound-Poisson BDLP (Equations (27)–(28)) and the
    $T \neq 1$ time-scale discrepancy.
  - `LawranceIdentity.lean`: Lawrance's shot-noise Poisson arrival-time identity (Equations
    (29)–(30)) and exact compound-Poisson transition law.
  - `CTSOU.lean`: Section 4 CTS-OU $a$-remainder decomposition (Proposition 4.1, Equations
    (31)–(36), Remark 1), Section 4 counterexamples, Section 6.1 simulation recursion (Algorithm 1),
    Section 7.1 cumulants (Equation (46)), Tables 1–2 benchmark checks ($\alpha = 0.5$), and
    first-order $\Delta t \to 0^+$ intensity expansion.
  - `Simulation.lean`: Section 6.2 log-transformed mixture density `ouCtsMixExpPDF`
    (Equation (43)), linear envelope $G(a, \alpha)$ and asymptotics, repaired
    piecewise-linear secant rejection sampler (Algorithm 3), and counterexamples to the
    printed envelope/acceptance condition/pushforward.
  - `OUCTS.lean`: Section 5 OU-CTS $a$-remainder decomposition (Proposition 5.1, Equations
    (37)–(39), (41)–(42)), upper incomplete Gamma representation, small-$x$ asymptotic
    $f_J(x) = O(x^{-\alpha})$ (Figure 1), and Gamma rate-mixture equivalence.
  - `OUCTSGammaAndBilateral.lean`: Section 5 Remark 2 ($\alpha \to 0^+$ limits of $\Lambda_a$,
    $f_V$, and $f_J$, plus the full $\alpha = 0$ OU-gamma decomposition `prop_ou_ts_alpha_zero`)
    and Remark 3 (bilateral finite-variation OU-CTS extension).
  - `OUCTSEquivalence.lean`: Section 6.2 Algorithm 2 exactness and Remark 4 BDLP splitting
    (Equation (44)) proving equivalence in distribution of the 3-term and 4-term CTS-OU
    representations.
  - `OUCTSCumulants.lean`: Section 7.2 repaired OU-CTS cumulants (Equation (47)),
    Approximation 2 analysis (Table 4), Tables 3–4 benchmark checks ($\alpha = 0.5$), and
    second-order $\Delta t \to 0^+$ intensity expansion.

## Non-Theorem Artifacts

Monte Carlo sample realizations (`10^6` simulated draws and trajectory plots in Figure 2,
Figure 3, and the `MC` / `err %` columns of Tables 1–4) are empirical simulation outputs
rather than mathematical theorems; the deterministic `true` theoretical cumulant columns
(for $\alpha = 0.5$, together with the Approximation 2 theoretical relative error analysis at
$\Delta t = 30/365$), exact distribution laws of the simulation algorithms, and all analytical
bounds (Figure 1) are formalized and proved. Commented-out source blocks (`lem:oupts0`) and
unused `p`TS-OU tables omitted from the compiled manuscript are excluded as inactive source text.
