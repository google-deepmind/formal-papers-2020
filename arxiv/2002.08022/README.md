# Properties of Prime Products and Robin's Inequality (`arXiv:2002.08022v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **William McCann**, *Properties of Prime Products and Robin's Inequality*,
`arXiv:2002.08022v1` (February 2020).

## Formalization Notes

Source: William McCann, *Properties of Prime Products and Robin's Inequality*,
`arXiv:2002.08022v1` (`Properties_of_Prime_Products_and_Robins_Inequality.tex`, February 2020).

### 1. Omitted Threshold $n > 5040$ in Corollary 2.2 (lines 172–174)

- **Source location (`arXiv:2002.08022v1`)**:
  `Properties_of_Prime_Products_and_Robins_Inequality.tex`, Section 2, Corollary 2.2 (lines
  172–174), and proof (lines 175–181).
- **Note**:
  Unlike Theorem 2.1 (line 68) and Corollary 2.1 (line 146), which explicitly assume $n > 5040$,
  the statement of Corollary 2.2 reads *"All numbers of the form $n = p_1^{k_1} p_2^{k_2}
  p_3^{k_3}$ satisfy Robin's inequality"* without stating $n > 5040$. Its proof on line 178 relies
  directly on $e^\gamma \log\log(5040) \approx 3.817 < e^\gamma \log\log(n)$, which requires
  $n > 5040$ (as also noted in Section 3, lines 205 and 238, regarding small counterexamples with
  $n \le 5040$).
- **Counterexample under standing assumptions**:
  For the three distinct primes $p_1 = 2, p_2 = 3, p_3 = 5$ and positive exponents
  $k_1 = k_2 = k_3 = 1$, the product $n = 30 = 2^1 \cdot 3^1 \cdot 5^1$ satisfies
  $\sigma_1(30) = 72$, whereas $e^\gamma \cdot 30 \log(\log 30) \approx 65.41 < 72$. This is
  formalized in `Papers/arxiv_2002_08022/Corollaries.lean` as
  `Papers.arxiv_2002_08022.not_robinsInequality_thirty` and
  `Papers.arxiv_2002_08022.not_forall_mul_prime_pow_three_robinsInequality`.
- **Formalized statement**:
  Restoring the intended threshold $5040 < p_1^{k_1} p_2^{k_2} p_3^{k_3}$ makes the corollary hold
  for all primes $p_1, p_2, p_3$ and exponents $k_1, k_2, k_3 \in \mathbb{N}$, formalized as
  `Papers.arxiv_2002_08022.robinsInequality_mul_prime_pow_three` and
  `Papers.arxiv_2002_08022.robinsInequality_of_card_primeFactors_le_three`.

### 2. Omitted Threshold $n > 5040$ in Corollary 2.3 (lines 185–187)

- **Source location (`arXiv:2002.08022v1`)**:
  `Properties_of_Prime_Products_and_Robins_Inequality.tex`, Section 2, Corollary 2.3 (lines
  185–187), and proof (lines 188–199).
- **Note**:
  The statement of Corollary 2.3 reads *"All numbers of the form $n = p_1 p_2 p_3 \dots p_m$ where
  $m \leq 9$ satisfies Robin's inequality"* without stating $n > 5040$, whereas line 191 of its
  proof uses the lower bound $e^\gamma \log\log(5040) \approx 3.817$ (requiring $n > 5040$, as
  recalled in Section 3, line 205).
- **Counterexample under standing assumptions**:
  For $m = 3 \le 9$ and distinct primes $(p_1, p_2, p_3) = (2, 3, 5)$, the squarefree product
  $n = 30 = 2 \cdot 3 \cdot 5$ fails Robin's inequality (as do $n \in \{2, 3, 5\}$ for $m = 1$ and
  $n \in \{6, 10\}$ for $m = 2$). This is formalized in
  `Papers/arxiv_2002_08022/Corollaries.lean` as
  `Papers.arxiv_2002_08022.not_forall_prod_distinct_primes_le_nine_robinsInequality`.
- **Amended statements**:
  With $5040 < \prod_{j=1}^m p_j$ included, Corollary 2.3 holds for all $m \le 9$ distinct primes
  (`Papers.arxiv_2002_08022.robinsInequality_prod_distinct_primes_le_nine`, and for arbitrary $m$
  in `Papers.arxiv_2002_08022.robinsInequality_prod_distinct_primes`). Moreover, when
  $4 \le m \le 9$, every product of $m$ distinct primes satisfies Robin's inequality without any
  size hypothesis (`Papers.arxiv_2002_08022.robinsInequality_prod_distinct_primes_Icc_four_nine`,
  generalized to all squarefree integers $n > 30$ in
  `Papers.arxiv_2002_08022.robinsInequality_of_squarefree_of_gt_thirty`).

## Source & Attribution

- **Title**: *Properties of Prime Products and Robin's Inequality*
- **Author(s)**: William McCann
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2002.08022 (`arXiv:2002.08022v1`, `arXiv:2002.08022`); arXiv math.NT (2020)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, prime-product identities, derivative calculations, and main theorems and
corollaries of Sections 1–2 — together with an unconditional proof of Conjecture 3.1 (extended to
all squarefree integers $n > 30$) and the Section 3 equivalences between both readings of
Conjecture 3.2 and the validity of Robin's inequality for all $n > 5040$ — are formalized in Lean 4
under standard Lean axioms.

For the background equivalence between `RiemannHypothesis` and Robin's inequality for all
$n > 5040$ cited in Section 1 (lines 37–41) and Section 3 (lines 22 and 234–238), `Conjectures.lean`
formalizes the conditional bridge theorems `riemannHypothesis_iff_primeFactorStepPreservesRobin`
and `riemannHypothesis_iff_primeFactorStepValidAbove5040`, taking Robin's 1984 criterion explicitly
as a hypothesis.

The illustrative plots `Figure_1.png` and `Figure_2.png` referenced in Section 3 (lines 219–230)
are absent from the arXiv source bundle and are not required for any definition or proof; the
primorial inequality they depict (Conjecture 3.1) is established unconditionally in
`Conjectures.lean`.

## Axioms

All declarations in this formalization rely exclusively on Lean's standard foundational axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, no megatheorems, and no
`sorry`s.

## Module Overview

All paper-specific declarations reside in `namespace Papers.arxiv_2002_08022` across the three
modules below:

| Module | Source Coverage | Key Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2002_08022/PrimeProducts.lean` | Section 1 (lines 38–60) & Section 2 through Theorem 2.2 (lines 65–141) | `RobinsInequality` ($\sigma_1(n) < e^\gamma n \log\log n$), failure at $n \in \{0, 1, 2, 5040\}$, prime-power divisor-sum and abundancy-index product formulas, normalized equivalences, certified enclosure $3.816 < e^\gamma \log\log 5040 < 3.817$, Theorem 2.1 (`robinsInequality_prime_pow`), exact derivative and strict antitonicity of `primePowFactor` on $(1, \infty)$, submultiplicativity of `Nat.abundancyIndex`, and Theorem 2.2 (`robinsInequality_prod_prime_pow_of_le` and `robinsInequality_prod_prime_pow_of_le_general`). |
| `Papers/arxiv_2002_08022/Corollaries.lean` | Section 2, Corollaries 2.1–2.3 (lines 143–199) | Corollary 2.1 (`robinsInequality_mul_prime_pow_two`), Corollary 2.2 (`robinsInequality_mul_prime_pow_three`), exact nine-prime Euler ratio $\prod_{j=0}^8 (p_j + 1)/p_j = 3981312/1062347$, Corollary 2.3 (`robinsInequality_prod_distinct_primes_le_nine` and unconditional $4 \le m \le 9$ form `robinsInequality_prod_distinct_primes_Icc_four_nine`), and small-product counterexample $n = 30$ (`not_robinsInequality_thirty`). |
| `Papers/arxiv_2002_08022/Conjectures.lean` | Section 1 (lines 37–41) & Section 3, Conjectures 3.1–3.2 (lines 205–238) | `primorial`, unconditional proof of Conjecture 3.1 (`robinsInequality_primorial_of_gt_5040`, `robinsInequality_primorial_of_four_le`) and all squarefree $n > 30$ (`robinsInequality_of_squarefree_of_gt_thirty`, `robinsInequality_prod_distinct_primes`), Conjecture 3.2 predicates (`PrimeFactorStepPreservesRobin`, `PrimeFactorStepValidAbove5040`), unconditional equivalences with $\forall n > 5040,\, \mathrm{RobinsInequality}(n)$, and conditional `RiemannHypothesis` bridges assuming Robin's 1984 criterion. |
