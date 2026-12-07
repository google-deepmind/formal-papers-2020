# Formalization of *The Gap $g_n$ Between Two Consecutive Primes Satisfies $g_n = \mathcal{O}(p_n^{2/3})$*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Madieyna Diouf, *The Gap $g_n$ Between Two Consecutive Primes Satisfies
$g_n = \mathcal{O}(p_n^{2/3})$* (`arXiv:2004.10528v2`, *Int. J. Contemp. Math. Sci.*, Vol. 15, 2020,
no. 3, 113–120).

## Formalization Notes

The notes below record mathematical discrepancies between the compiled source
`main.tex` (`arXiv:2004.10528v2`, published in *Int. J. Contemp. Math.
Sci.*, Vol. 15, 2020, no. 3, 113–120) and the Lean 4 formalization in `Papers/arxiv_2004_10528/`.

### 1. Proof of Corollary 2.2.2 (`main.tex`, Section 2, lines 182–211)

- **Source statement and argument**: Corollary 2.2.2 asserts that
  $\beta p_{n+1} - \alpha p_n = 2 c_n g_n$. Letting $c_{n+1}'$ denote the paper's $c_{n+1}$
  associated with $p_{n+1}$ in the pair $(p_n, p_{n+1})$ (the number of odd multiples of $p_{n+1}$
  in $(p_n p_{n+1}, m^2]$), its proof observes that $\beta p_{n+1} - \alpha p_n = X_n - X_{n+1}$
  (Lemma 2.2) where the modular expression for $X_n - X_{n+1}$ does not explicitly display $c_n$ or
  $c_{n+1}'$, and concludes from this that one may evaluate
  $\beta p_{n+1} - \alpha p_n = 2 (p_{n+1} c_{n+1}' - p_n c_n)$ by setting $c_{n+1}' = c_n$.
- **Note**: For any natural numbers $p, q$ with $q > 0$, equation (10) gives
  $\beta q - \alpha p = 2 (q c_q - p c_p)$, so $\beta q - \alpha p = 2 c_p (q - p)$ holds if and
  only if $c_q = c_p$ (`betaMul_sub_alphaMul_eq_two_mul_iff` in
  `Papers/arxiv_2004_10528/MainResults.lean`). Whenever $c_q < c_p$, one has the strict inequality
  $\beta q - \alpha p < 2 c_p (q - p)$ (`betaMul_sub_alphaMul_lt_of_count_lt`). That $X_p - X_q$ is
  defined without mentioning $c_p, c_q$ does not allow substituting $c_q = c_p$ when $c_q < c_p$.
- **Lean witness**: Because the modular-remainder argument in lines 110–211 only uses oddness and
  $p < q$ (and $q \nmid (p + q) / 2$), it can be tested directly on odd prime pairs $(p, q)$ where
  $c_q < c_p$. The theorem `not_corollary2_2_odd_primes_three_seventeen` in
  `Papers/arxiv_2004_10528/MainResults.lean` verifies for $(p, q) = (3, 17)$ that both are odd
  primes with $3 < 17$, $c_q = 1 < 8 = c_p$, and
  $\beta q - \alpha p = -14 \ne 224 = 2 c_p (q - p)$. On consecutive odd primes $(p_n, p_{n+1})$,
  $c_{n+1}' = c_n$ holds unconditionally whenever $g_n^2 < 8 p_n$ (since then $c_n = c_{n+1}' = 0$,
  proved in `prime_betaMul_sub_alphaMul_eq_of_gap_sq_lt`), while proving $c_{n+1}' = c_n$ for all
  $n \ge 1$ remains unproved by the paper's argument.

### 2. Downstream Impact on Lemma 2.3, Equation (48), and Section 3

- **Lemma 2.3 (`main.tex`, lines 213–223)**: The deduction $c_n < p_n / g_n$ combines Corollary 2.2.1
  and Corollary 2.2.2. Without $c_{n+1}' = c_n$, the modular argument does not rule out
  $c_n \ge p_n / g_n$ (illustrated on odd primes $(3, 17)$ by `not_lemma3_odd_primes_three_seventeen`,
  where $c_p = 8 \not< 3 / 14$). In `Papers/arxiv_2004_10528/MainResults.lean`, Lemma 2.3 is
  formalized conditionally on $c_q = c_p$ (`oddMulCount_lt_div_of_count_eq`) and unconditionally
  under $g_n^3 < 8 p_n^2$ (`oddMulCount_lt_div_of_gap_cube_lt`).
- **Proof of Theorem 2.1 (`main.tex`, lines 243–254)**:
  1. Line 248 deduces $c_n + 1 < 2 p_n / g_n$ from $c_n < p_n / g_n$, which tacitly uses
     $1 < p_n / g_n$, i.e. $g_n < p_n$ (Bertrand's postulate). In
     `primeGap_cube_lt_of_oddMulCount_lt`, we supply $g_n < p_n$ (`primeGap_lt_nthPrime`, proved
     from Mathlib's Bertrand postulate `Nat.exists_prime_lt_and_le_two_mul`).
  2. Because Lemma 2.3 is unproved without $c_{n+1}' = c_n$, the paper's elementary derivation of
     $g_n^3 < 16 p_n^2$ (equation (48)) is formalized conditionally on Lemma 2.3
     (`primeGap_cube_lt_of_oddMulCount_lt`), while the asymptotic statement
     $g_n = \mathcal{O}(p_n^{2/3})$ (`primeGap_isBigO_nthPrime_two_thirds`) is proved unconditionally
     modulo the registered external analytic number theory pillar
     `PaperLib.Chebyshev.cullyHugill_dudek_theta_lt_add_two_thirds` (Dudek 2016; Cully-Hugill 2023).
- **Section 3 (`main.tex`, lines 256–270)**: The existence of a prime in $(N^3, (N + 1)^3 - 1)$
  for $1 \le N \le 16$ is proved unconditionally under standard Lean axioms
  (`exists_prime_between_cubes_le_sixteen`), and the existence of a prime in
  $(N^3, (N + 1)^3 - 1)$ for $N \ge \exp(\exp(32.892))$ (and $N \ge 2^{2^{50}}$) is proved via
  `PaperLib.Nat.cullyHugill_dudek_exists_prime_Ioc_two_thirds` (`exists_prime_between_cubes_large`).
  The paper's conditional deduction for all $N \ge 1$ under equation (48) is formalized in
  `exists_prime_between_cubes_conditional`, leaving the intermediate range
  $17 \le N < \exp(\exp(32.892))$ conditional on equation (48).

## Axioms

- **Standard Lean axioms**: `propext`, `Classical.choice`, and `Quot.sound`. All setup identities,
  Lemmas 2.1–2.4, Corollaries 2.2.1–2.2.2, conditional derivations of equation (48) and Section 3, and the
  unconditional small-cube verification ($1 \le N \le 16$) depend only on standard Lean axioms.
- **`PaperLib` megatheorem**: `PaperLib.Chebyshev.cullyHugill_dudek_theta_lt_add_two_thirds`
  (declared in `PaperLib.NumberTheory.Prime.ShortIntervalGaps`, citing Dudek 2016 and
  Cully-Hugill 2023; used via `PaperLib.Nat.cullyHugill_dudek_exists_prime_Ioc_two_thirds` in
  `primeGap_isBigO_nthPrime_two_thirds`, `exists_prime_between_cubes_large`, and
  `exists_prime_between_cubes_of_two_pow_two_pow_fifty_le`).

## Source & Attribution

- **Title**: *The gap $g_n$ between two consecutive primes satisfies $g_n=O({p_n}^{2/3})$*
- **Author(s)**: Madieyna Diouf
- **Copyright**: Copyright © 2020 Hikari Ltd. (arXiv LaTeX source dedicated to the public domain
  under CC0 1.0 Universal).
- **Source**: https://arxiv.org/abs/2004.10528v2 (`arXiv:2004.10528v2`); DOI:
  https://doi.org/10.12988/ijcms.2020.91439; International Journal of Contemporary Mathematical
  Sciences, Vol. 15, 2020, no. 3, 113–120.
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All paper-specific definitions and theorems live inside `namespace Papers.arxiv_2004_10528`.

- **Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)**:
  - Midpoint, half-gap, odd-multiple counts $c_p, c_q$, largest odd multiples $\alpha p, \beta q$,
    and modular remainders $X_p, X_q$, together with equations (3)–(10) and (18)–(19)
    (`Defs.lean`).
  - **Lemma 2.1** ($c_q \le c_p$), **Lemma 2.2** ($\beta q - \alpha p = X_p - X_q$), **Corollary 2.2.1**
    ($\beta q - \alpha p < 2 p$ and positivity of $X_q$ for prime $q$), and **Lemma 2.4**
    ($g_n < 2 \sqrt{2 p_n (c_n + 1)}$) (`MainResults.lean`).
  - Exact characterization of **Corollary 2.2.2** ($\beta q - \alpha p = 2 c_p (q - p) \iff c_q =
    c_p$), strict failure when $c_q < c_p$, unconditional validity when $g_n^2 < 8 p_n$, and the
    odd-prime counterexample $(3, 17)$ (`MainResults.lean`).
  - Conditional derivations of **Lemma 2.3** ($c_n < p_n / g_n$), **equation (48)** ($g_n^3 <
    16 p_n^2$, supplying Bertrand's postulate from Mathlib), and **Section 3** ($N^3 < p < (N + 1)^3
    - 1$ for all $N \ge 1$), plus unconditional verification of Section 3 for $1 \le N \le 16$
    (`MainResults.lean`, `Cubes.lean`).
- **Proved using the registered `PaperLib` analytic number theory pillar**:
  - **Theorem 2.1** (`primeGap_isBigO_nthPrime_two_thirds`: $g_n = \mathcal{O}(p_n^{2/3})$) and the
    large-scale cube result (`exists_prime_between_cubes_large` for $N \ge \exp(\exp(32.892))$ and
    `exists_prime_between_cubes_of_two_pow_two_pow_fifty_le` for $N \ge 2^{2^{50}}$, giving
    $N^3 < p < (N + 1)^3 - 1$) are proved from
    `PaperLib.Nat.cullyHugill_dudek_exists_prime_Ioc_two_thirds` in
    `PaperLib.NumberTheory.Prime.ShortIntervalGaps`, which depends on the external
    pillar `PaperLib.Chebyshev.cullyHugill_dudek_theta_lt_add_two_thirds` (Dudek 2016;
    Cully-Hugill 2023).
- **Conditional / unformalized boundary**: As detailed in `## Formalization Notes`, the
  paper's proof of Corollary 2.2.2 does not establish $c_{n+1}' = c_n$ (where $c_{n+1}'$ denotes the
  paper's $c_{n+1}$ associated with $p_{n+1}$ in the pair $(p_n, p_{n+1})$); consequently, Lemma 2.3,
  the explicit inequality $g_n^3 < 16 p_n^2$ (equation (48)), and the intermediate range
  $17 \le N < \exp(\exp(32.892))$ of Section 3 remain conditional in this formalization.

## Module Map

| Source section | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 2 setup, eqs. (3)–(10), (18)–(19) | `Papers/arxiv_2004_10528/Defs.lean` | `nthPrime`, `primeGap`, `midpoint`, `halfGap`, `oddMulCount`, `alphaMul`, `betaMul`, `modOffset` |
| Section 1 eqs. (1)–(2); Section 2 Lemmas 2.1–2.4, Corollaries 2.2.1–2.2.2, Theorem 2.1 | `Papers/arxiv_2004_10528/MainResults.lean` | `oddMulCount_right_le_left`, `betaMul_sub_alphaMul_eq_modOffset_sub`, `betaMul_sub_alphaMul_lt`, `betaMul_sub_alphaMul_eq_two_mul_iff`, `oddMulCount_lt_div_of_count_eq`, `primeGap_lt_two_sqrt`, `primeGap_cube_lt_of_oddMulCount_lt`, `primeGap_isBigO_nthPrime_two_thirds` |
| Section 3, eqs. (50)–(57), $N \le 16$ | `Papers/arxiv_2004_10528/Cubes.lean` | `exists_prime_between_cubes_le_sixteen`, `exists_prime_between_cubes_of_gap_cube_lt`, `exists_prime_between_cubes_conditional`, `exists_prime_between_cubes_large` |
