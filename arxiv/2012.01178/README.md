# An Elementary Approach to Solve Recursions Relative to the Enumeration of S-Motzkin Paths

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Helmut Prodinger, *"An elementary approach to solve recursions relative to
the enumeration of S-Motzkin paths"* (`arXiv:2012.01178v2`).

## Source & Attribution

- **Title**: *An elementary approach to solve recursions relative to the enumeration of S-Motzkin paths*
- **Author**: Helmut Prodinger (Department of Mathematics, University of Stellenbosch)
- **Source**: [https://arxiv.org/abs/2012.01178](https://arxiv.org/abs/2012.01178) (`arXiv:2012.01178v2`, submitted 2020-12-02, updated 2021-06-13)
- **Copyright**: Copyright © 2020 Helmut Prodinger, retained under the Creative Commons Attribution 4.0 International license
- **Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work is provided "as-is" without warranties or representations of any kind, as set forth in Section 5 of `CC BY 4.0` ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2012_01178.lean` and `Papers/arxiv_2012_01178/*.lean`, together with `README.md`, constitute an AI-generated formalization adapted from the source preprint `arXiv:2012.01178v2`, including explicit formal repairs and counterexample witnesses for six minor algebraic/indexing discrepancies noted in `## Formalization Notes`.
- **Non-Endorsement**: Nothing in this formalization implies endorsement, sponsorship, or review by the original author.

## Formalization Notes

The notes below record six minor typographical and boundary-condition discrepancies noticed while
formalizing Helmut Prodinger, *"An elementary approach to solve recursions relative to the
enumeration of S-Motzkin paths"*, `arXiv:2012.01178v2` (`main.tex`).
None of these affects the main enumerative method or closed-form generating functions; each is
accompanied by a compiling counterexample witness on the paper's canonical carriers in
[`ErrataWitnesses.lean`](Papers/arxiv_2012_01178/ErrataWitnesses.lean) and an amended statement in the corresponding module.

---

### 1. Boundary Case $k = 0$ of the Eliminated Four-Term Recurrence for $f_k$

- **Source location**: Section 2, unnumbered display at `main.tex:207` (`arXiv:2012.01178v2`).
- **Printed statement**:
  $$f_k = z^2 f_{k-1} + 2 z f_{k+1} - z^2 f_{k+2} + [k = 0].$$
- **Note**: Substituting $g_{k-1} = z f_{k-1} + z g_k$ (`main.tex:198` at index $k - 1$)
  into $f_k - z f_{k+1} = z g_{k-1} + [k = 0]$ is valid for $k \ge 1$, where $g_{k-1}$ is governed
  by `main.tex:198`, whereas at $k = 0$ one has $g_{-1} = 0$ while $z f_{-1} + z g_0 = z g_0 \ne 0$.
  Indeed, as reflected immediately below in the first row of the matrix display (`main.tex:212`),
  the $k = 0$ boundary equation is $f_0 - z f_1 = 1$, whereas at $[z^3]$ one has $[z^3] f_0 =
  a_{3,0} = 1$ while $[z^3](2 z f_1 - z^2 f_2 + 1) = 2 a_{2,1} - a_{1,2} = 2$.
- **Counterexample witness**: `Papers.arxiv_2012_01178.erratum_fSeries_fourTerm_at_zero`
  ([`ErrataWitnesses.lean`](Papers/arxiv_2012_01178/ErrataWitnesses.lean)).
- **Amended statements**: `Papers.arxiv_2012_01178.fSeries_zero_eq` ($f_0 = z f_1 + 1$) and
  `Papers.arxiv_2012_01178.fSeries_fourTerm_succ` ($f_{k+1} = z^2 f_k + 2 z f_{k+2} - z^2 f_{k+3}$
  for all $k \ge 0$) in [`GeneratingFunctions.lean`](Papers/arxiv_2012_01178/GeneratingFunctions.lean).

---

### 2. Omitted Leading $+ t$ Term in the Small-$t$ Expansion of $r_{2,3}$

- **Source location**: Section 2, unnumbered display at `main.tex:289` (`arXiv:2012.01178v2`).
- **Printed statement**:
  $$r_{2,3} = -\frac{1}{2} t^2 \pm t^{3/2} \mp \frac{3}{8} t^{5/2} + \cdots$$
- **Note**: From `main.tex:269–272`, $r_{2,3} = \frac{t}{2}(2 - t \pm \sqrt{4 t - 3 t^2}) =
  t - \frac{1}{2} t^2 \pm t^{3/2} \sqrt{1 - \frac{3}{4} t}$, so the leading term as $t \to 0^+$ is
  $+ t$ rather than $\pm t^{3/2}$:
  $$r_{2,3} = t \pm t^{3/2} - \frac{1}{2} t^2 \mp \frac{3}{8} t^{5/2} + \cdots.$$
  The conclusion that $|r_{2,3}| < r_1 = (1 - t)^2$ for small $t > 0$ (used in the $h \to \infty$
  limit) remains valid.
- **Counterexample witnesses**: `Papers.arxiv_2012_01178.erratum_rootR2_expansion_at_nine_div_49`
  (exact rational check at $t = 9 / 49 \in (0, 1 / 3)$) and
  `Papers.arxiv_2012_01178.erratum_rootR2_expansion_not_littleO_id` (asymptotic ratio tending to $1
  \ne 0$ as $t \to 0^+$) in [`ErrataWitnesses.lean`](Papers/arxiv_2012_01178/ErrataWitnesses.lean).
- **Amended statements**: `Papers.arxiv_2012_01178.tendsto_rootR2_div_id`,
  `Papers.arxiv_2012_01178.tendsto_rootR3_div_id`,
  `Papers.arxiv_2012_01178.tendsto_rootR2_sub_t_div_rpow`, and
  `Papers.arxiv_2012_01178.tendsto_rootR3_sub_t_div_rpow` in [`BinetLimits.lean`](Papers/arxiv_2012_01178/BinetLimits.lean).

---

### 3. Factor $z^2$ on the Right-Hand Side of $\mathcal{M} \psi$ and Inline Formula for $\varphi_0$

- **Source location**: Section 3, display at `main.tex:354–364` and prose at `main.tex:366`
  (`arXiv:2012.01178v2`).
- **Printed statements**:
  $$\mathcal{M}(\psi_0, \psi_1, \psi_2, \psi_3)^{\mathsf{T}} = \varphi_0 (1, 0, 0, 0)^{\mathsf{T}}$$
  and inline `"using that` $\varphi_0 = \frac{z^2}{1 - t} = f_0$`"`.
- **Note**: Eliminating $\varphi_1, \varphi_2, \dots$ from $\psi_0 = z \varphi_1$ and
  $\varphi_1 = z \varphi_0 + z \psi_1$ yields $\psi_0 - z^2 \psi_1 = z^2 \varphi_0$, so the first
  row of $\mathcal{M} \psi$ equals $z^2 \varphi_0$ (with constant term $0$) rather than $\varphi_0$
  (whose constant term is $c_{0,0} = 1$). Likewise $\varphi_0 = f_0 = \frac{1}{1 - t}$ (consistent
  with `main.tex:295` at $i = 0$ and `main.tex:421`), while $z^2 \varphi_0 = \frac{z^2}{1 - t}$ is
  the factor by which `main.tex:366` and `main.tex:413` multiply the unit Cramer solution, so the
  resulting formula for $\psi_i$ in `main.tex:413–414` is unaffected.
- **Counterexample witnesses**: `Papers.arxiv_2012_01178.erratum_psiSeries_matrix_rhs_at_four` and
  `Papers.arxiv_2012_01178.erratum_phiSeries_zero_ne_X_sq_div_one_sub_t` in
  [`ErrataWitnesses.lean`](Papers/arxiv_2012_01178/ErrataWitnesses.lean).
- **Amended statements**: `Papers.arxiv_2012_01178.prodingerTransMat_mulVec_psiSeries` and
  `Papers.arxiv_2012_01178.coeff_psiSeries_eq_cramer` in
  [`GeneratingFunctions.lean`](Papers/arxiv_2012_01178/GeneratingFunctions.lean), together with
  `Papers.arxiv_2012_01178.phiSeries_zero_eq_invOneSubTSeriesZ` in
  [`LagrangeSeries.lean`](Papers/arxiv_2012_01178/LagrangeSeries.lean).

---

### 4. Omitted Numerator Factor $w$ in the Generating Function for $\tau_i - t \tau_{i-1}$

- **Source location**: Section 3, second equality of the display at `main.tex:399–400`
  (`arXiv:2012.01178v2`).
- **Printed statement**:
  $$\sum_{i \ge 0} (\tau_i - t \tau_{i-1}) w^i = \frac{w(1 - t w)}{1 - 2 w + w^2 - z^3 w^3} =
    \frac{1}{1 - 2 w + w^2 + t w - 2 t w^2 + t^2 w^2}.$$
- **Note**: Since $z^3 = t(1 - t)^2$, factoring $(1 - t w)$ out of
  $1 - 2 w + w^2 - t(1 - t)^2 w^3 = (1 - t w)(1 - (2 - t) w + (1 - t)^2 w^2)$ cancels $(1 - t w)$
  but retains the numerator factor $w$ (reflecting $\tau_0 = 0$ at $w = 0$). Note that the Binet
  formula $\tau_i - t \tau_{i-1} = (\mu_3^i - \mu_2^i)/W$ in `main.tex:404` already corresponds to
  the numerator $w$.
- **Counterexample witness**: `Papers.arxiv_2012_01178.erratum_tauDiffSeq_gf_numerator` in
  [`ErrataWitnesses.lean`](Papers/arxiv_2012_01178/ErrataWitnesses.lean).
- **Formalized statement**: `Papers.arxiv_2012_01178.tauDiffSeq_gf` in
  [`BinetLimits.lean`](Papers/arxiv_2012_01178/BinetLimits.lean).

---

### 5. Lower Binomial Indices and Support Condition $n \ge 2 k$ for $a_{n,k}$

- **Source location**: Section 4, display at `main.tex:445–446` and condition at `main.tex:448`
  (`arXiv:2012.01178v2`).
- **Printed statements**:
  $$a_{n,k} = [t^{(n-2k)/3}] \frac{1 - 3 t}{(1 - t)^{2(n+k)/3 + 2}}
    = \binom{n+1}{(n-2k)/3 - 1} - 3 \binom{n}{(n-2k)/3 - 2},$$
  followed by `"This works if` $n \equiv 2 k \bmod 3$ `and` $n \ge k$`; other values are zero."`
- **Note**:
  1. Extracting $[t^r] \frac{1 - 3 t}{(1 - t)^{2 m + 2}}$ with $m = (n + k)/3$ and
     $r = m - k = (n - 2 k)/3$ gives $\binom{2 m + 1 + r}{r} - 3 \binom{2 m + r}{r - 1} =
     \binom{n + 1}{(n - 2 k)/3} - 3 \binom{n}{(n - 2 k)/3 - 1}$; the printed line `main.tex:446`
     shifts both lower indices down by $1$. For example, at $(n, k) = (6, 0)$, $a_{6,0} = 3$,
     whereas $\binom{7}{1} - 3 \binom{6}{0} = 4$.
  2. Every partial S-Motzkin path ending at height $k$ whose last non-down step is an up step has at
     least $k$ level steps and $k$ up steps, so $a_{n,k} = 0$ whenever $n < 2 k$; thus the sharp
     non-vanishing support condition is $n \ge 2 k$ (with $3 \mid (n - 2 k)$) rather than $n \ge k$
     (e.g., at $(n, k) = (5, 4)$ one has $5 \equiv 2 \cdot 4 \pmod{3}$ and $5 \ge 4$, while
     $a_{5,4} = 0$).
- **Counterexample witnesses**: `Papers.arxiv_2012_01178.erratum_aSeq_six_zero_binomial_shift` and
  `Papers.arxiv_2012_01178.erratum_aSeq_five_four_domain` in
  [`ErrataWitnesses.lean`](Papers/arxiv_2012_01178/ErrataWitnesses.lean).
- **Amended statements**: `Papers.arxiv_2012_01178.aSeq_eq_choose_sub_choose`,
  `Papers.arxiv_2012_01178.aSeq_eq_nat_choose_sub` ([`Coefficients.lean`](Papers/arxiv_2012_01178/Coefficients.lean)), and
  `Papers.arxiv_2012_01178.aSeq_eq_zero_of_lt_two_mul` ([`Paths.lean`](Papers/arxiv_2012_01178/Paths.lean)).

---

### 6. Upper Binomial Index in the Extraction of $[z^{n+2k+1}] t^{k+1} (t - 1)^M$

- **Source location**: Section 4, display at `main.tex:484–485` (`arXiv:2012.01178v2`).
- **Printed statement**:
  $$(-1)^M [t^{(n-k+1)/3 - 1}] \frac{1 - 3 t}{(1 - t)^{2(n+2k+1)/3 - M + 1}}
    = (-1)^M \biggl[\binom{n + k - M}{(n - k + 1)/3 - 1} -
      3 \binom{n - k - M - 1}{(n - k + 1)/3 - 2}\biggr].$$
- **Note**: With $m = (n + 2 k + 1)/3$ and $r = m - (k + 1) = (n - k + 1)/3 - 1$, the second
  term of $[t^r] (1 - 3 t)(1 - t)^{-(2 m - M + 1)}$ has upper binomial index
  $(2 m - M) + (r - 1) = 3 m - k - M - 2 = n + k - M - 1$, whereas `main.tex:485` prints
  $n - k - M - 1$ (a sign typo on $k$). At $(n, k, M) = (9, 1, 0)$, the true coefficient is
  $[z^{12}] t(z^3)^2 = \binom{10}{2} - 3 \binom{9}{1} = 18$, whereas the printed formula gives
  $\binom{10}{2} - 3 \binom{7}{1} = 24$. Also, since $t(z^3)^{k+1}$ starts at $z^{3 k + 3}$, the
  extraction holds for $n + 2 k + 1 \ge 3 k + 3$, i.e., $n \ge k + 2$ (and vanishes for
  $n < k + 2$).
- **Counterexample witness**: `Papers.arxiv_2012_01178.erratum_coeff_tSeriesZ_nine_one_zero` in
  [`ErrataWitnesses.lean`](Papers/arxiv_2012_01178/ErrataWitnesses.lean).
- **Amended statements**: `Papers.arxiv_2012_01178.coeff_tSeriesZ_pow_mul_sub_one_zpow`,
  `Papers.arxiv_2012_01178.coeff_tSeriesZ_pow_mul_sub_one_zpow_nat`, and
  `Papers.arxiv_2012_01178.dSeq_eq_choose_double_sum` in [`Coefficients.lean`](Papers/arxiv_2012_01178/Coefficients.lean).

## Scope & Foundations

Every mathematical definition, recurrence, determinant identity, Binet formula, asymptotic Cramer
limit, generating-function closed form, open-disc series evaluation, Lagrange–Bürmann and
Girard–Waring coefficient formula, and complex contour-integral change-of-variables derivation in
Sections 1–4 of `arXiv:2012.01178v2` is formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external `megatheorem` axioms, and zero
open-conjecture hypotheses.

Six minor typographical and boundary-index discrepancies in the compiled preprint (`main.tex` lines
`207`, `289`, `359`/`366`, `400`, `446`/`448`, and `485`) are documented in
`## Formalization Notes`, accompanied by compiling counterexamples on canonical carriers in
[`ErrataWitnesses.lean`](Papers/arxiv_2012_01178/ErrataWitnesses.lean) and sharp amended theorems in the main modules.

## Section-to-Module Mapping

| Paper Section (`arXiv:2012.01178v2`) | Mathematical Content | Lean 4 Module(s) |
|:--- |:--- |:--- |
| **Section 1** (`Introduction`, lines 98–172) | S-Motzkin paths ($n$ up, $n$ horizontal, $n$ down steps with alternating $h u \dots h u$ non-down word), partial and reverse partial S-Motzkin paths, sequences $a_{n,k}, b_{n,k}, c_{n,k}, d_{n,k}$, coupled recurrences, path-reversal bijection $a_{n,0} = c_{n,0}$, and $a_{3m,0} = c_{3m,0} = \frac{1}{2m+1}\binom{3m}{m}$ | [`Paths.lean`](Papers/arxiv_2012_01178/Paths.lean), [`Coefficients.lean`](Papers/arxiv_2012_01178/Coefficients.lean) |
| **Section 2** (`The first pair of recursions`, lines 173–305) | Ordinary generating series $f_k(z), g_k(z)$, eliminated recurrence for $f_k$, banded Toeplitz determinants $D_h(z)$ and $D_h^*(z)$, third-order recurrence and characteristic cubic under $z^3 = t(1-t)^2$, Binet formula $D_h = A r_1^h + B r_2^h + C r_3^h$, finite Cramer formulas, $(X)$-adic stabilization, $h \to \infty$ real-analytic Cramer limit, and closed forms $f_k = \frac{t^k}{z^k(1-t)}$ and $g_k = \frac{t^{k+1}}{z^{k+2}}$ | [`Determinants.lean`](Papers/arxiv_2012_01178/Determinants.lean), [`BinetLimits.lean`](Papers/arxiv_2012_01178/BinetLimits.lean), [`GeneratingFunctions.lean`](Papers/arxiv_2012_01178/GeneratingFunctions.lean), [`LagrangeSeries.lean`](Papers/arxiv_2012_01178/LagrangeSeries.lean), [`AnalyticEvaluation.lean`](Papers/arxiv_2012_01178/AnalyticEvaluation.lean) |
| **Section 3** (`The second pair of recursions`, lines 306–422) | Generating series $\varphi_k(z), \psi_k(z)$ for reverse partial S-Motzkin paths, transposed matrix $\mathcal{M}_n(z)$, Cramer numerators $D_{n,i}(z)$, auxiliary sequence $\tau_i(z)$ with rational generating function and binomial sum, difference sequence $\tau_i - t \tau_{i-1}$ with Dickson / Binet formula $(\mu_3^i - \mu_2^i)/W$, $n \to \infty$ Cramer limit, and closed forms for $\psi_k$ and $\varphi_k$ | [`Determinants.lean`](Papers/arxiv_2012_01178/Determinants.lean), [`BinetLimits.lean`](Papers/arxiv_2012_01178/BinetLimits.lean), [`GeneratingFunctions.lean`](Papers/arxiv_2012_01178/GeneratingFunctions.lean), [`LagrangeSeries.lean`](Papers/arxiv_2012_01178/LagrangeSeries.lean), [`AnalyticEvaluation.lean`](Papers/arxiv_2012_01178/AnalyticEvaluation.lean) |
| **Section 4** (`Computing coefficients`, lines 423–489) | Lagrange–Bürmann inversion of $x = t(1-t)^2$, complex Cauchy contour integrals and $x = t(1-t)^2$ residue change of variables on small circles around $0$, explicit binomial difference formulas for $[x^n] t^k$, $a_{n,k}$, and $b_{n,k}$, and Girard–Waring double binomial sum expansion for $d_{n,k}$ | [`BinetLimits.lean`](Papers/arxiv_2012_01178/BinetLimits.lean), [`Coefficients.lean`](Papers/arxiv_2012_01178/Coefficients.lean), [`ContourExtraction.lean`](Papers/arxiv_2012_01178/ContourExtraction.lean) |
| **Source Discrepancies** | Counterexample witnesses on canonical lattice-path, power-series, matrix, and real-analytic carriers for the six items in `## Formalization Notes` | [`ErrataWitnesses.lean`](Papers/arxiv_2012_01178/ErrataWitnesses.lean) |

## Key Formalized Theorems

- **Lattice-path characterization & reversal** ([`Paths.lean`](Papers/arxiv_2012_01178/Paths.lean)):
  `Papers.arxiv_2012_01178.isSMotzkin_iff_counts`,
  `Papers.arxiv_2012_01178.partialSMotzkinEvenZeroEquivRev`,
  `Papers.arxiv_2012_01178.aSeq_zero_eq_cSeq_zero`,
  `Papers.arxiv_2012_01178.aSeq_succ_zero`, `Papers.arxiv_2012_01178.aSeq_succ_succ`,
  `Papers.arxiv_2012_01178.bSeq_succ`, `Papers.arxiv_2012_01178.cSeq_succ_zero`,
  `Papers.arxiv_2012_01178.cSeq_succ_succ`, `Papers.arxiv_2012_01178.dSeq_succ_zero`,
  `Papers.arxiv_2012_01178.dSeq_succ_succ`.
- **Determinants & Cramer numerators** ([`Determinants.lean`](Papers/arxiv_2012_01178/Determinants.lean)):
  `Papers.arxiv_2012_01178.prodingerStarDet_add_two`,
  `Papers.arxiv_2012_01178.prodingerDet_add_three`,
  `Papers.arxiv_2012_01178.cramer_prodingerStarMat_single_zero`,
  `Papers.arxiv_2012_01178.tauSeq_gf`, `Papers.arxiv_2012_01178.tauSeq_eq_sum_choose`,
  `Papers.arxiv_2012_01178.cramer_prodingerTransMat_single_zero`.
- **Cubic Binet formula, Girard–Waring & Cramer limits** ([`BinetLimits.lean`](Papers/arxiv_2012_01178/BinetLimits.lean)):
  `Papers.arxiv_2012_01178.girardWaring_prodinger_div`,
  `Papers.arxiv_2012_01178.charPoly_factor`,
  `Papers.arxiv_2012_01178.prodingerDet_eq_binet`,
  `Papers.arxiv_2012_01178.tauDiffSeq_gf`, `Papers.arxiv_2012_01178.tauDiffSeq_eq_binet`,
  `Papers.arxiv_2012_01178.tendsto_cramer_prodingerStarMat_div`,
  `Papers.arxiv_2012_01178.tendsto_cramer_prodingerTransMat_div`.
- **Formal generating series & closed forms** ([`GeneratingFunctions.lean`](Papers/arxiv_2012_01178/GeneratingFunctions.lean), [`LagrangeSeries.lean`](Papers/arxiv_2012_01178/LagrangeSeries.lean)):
  `Papers.arxiv_2012_01178.fSeries_fourTerm_succ`,
  `Papers.arxiv_2012_01178.coeff_fSeries_eq_cramer`,
  `Papers.arxiv_2012_01178.coeff_psiSeries_eq_cramer`,
  `Papers.arxiv_2012_01178.invOneSubTSeries_eq_raneyCatalanSeries`,
  `Papers.arxiv_2012_01178.fSeries_eq_closed`, `Papers.arxiv_2012_01178.gSeries_eq_closed`,
  `Papers.arxiv_2012_01178.psiSeries_phiSeries_eq_closed`,
  `Papers.arxiv_2012_01178.psiSeries_eq_closed`.
- **Open-disc convergence & real-analytic Cramer bridges** ([`AnalyticEvaluation.lean`](Papers/arxiv_2012_01178/AnalyticEvaluation.lean)):
  `Papers.arxiv_2012_01178.onOpenDisc_series`,
  `Papers.arxiv_2012_01178.tsum_aSeq_mul_pow_eq`,
  `Papers.arxiv_2012_01178.tendsto_cramer_prodingerStarMat_div_eq_tsum_aSeq`,
  `Papers.arxiv_2012_01178.tsum_bSeq_mul_pow_eq`,
  `Papers.arxiv_2012_01178.tsum_dSeq_mul_pow_eq`,
  `Papers.arxiv_2012_01178.tendsto_cramer_prodingerTransMat_div_eq_tsum_dSeq`,
  `Papers.arxiv_2012_01178.tsum_cSeq_mul_pow_zero_eq`,
  `Papers.arxiv_2012_01178.tsum_cSeq_mul_pow_succ_eq`.
- **Explicit binomial extractions & complex contour integrals** ([`Coefficients.lean`](Papers/arxiv_2012_01178/Coefficients.lean), [`ContourExtraction.lean`](Papers/arxiv_2012_01178/ContourExtraction.lean)):
  `Papers.arxiv_2012_01178.card_sMotzkinPath`, `Papers.arxiv_2012_01178.aSeq_three_mul_zero`,
  `Papers.arxiv_2012_01178.cSeq_three_mul_zero`,
  `Papers.arxiv_2012_01178.coeff_tSeries_pow_rat`,
  `Papers.arxiv_2012_01178.coeff_tSeries_pow_eq_choose_sub_choose`,
  `Papers.arxiv_2012_01178.aSeq_eq_nat_choose_sub`,
  `Papers.arxiv_2012_01178.bSeq_eq_nat_choose_sub`,
  `Papers.arxiv_2012_01178.coeff_tSeriesZ_pow_mul_sub_one_zpow_nat`,
  `Papers.arxiv_2012_01178.dSeq_eq_choose_double_sum`,
  `Papers.arxiv_2012_01178.coeff_tSeries_pow_eq_circleIntegral_changeVar`,
  `Papers.arxiv_2012_01178.aSeq_eq_circleIntegral_changeVar`,
  `Papers.arxiv_2012_01178.bSeq_eq_circleIntegral_changeVar`,
  `Papers.arxiv_2012_01178.coeff_tSeriesZ_pow_mul_sub_one_zpow_eq_circleIntegral_changeVar`.
