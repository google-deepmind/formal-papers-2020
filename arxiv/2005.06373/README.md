# Counting Schur Rings over Cyclic Groups of Semiprime Order (`arXiv:2005.06373v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, theorems, corollaries, tables, and
worked enumerations of **Joseph Keller, Andrew Misseldine, and Max Sullivan**, *Counting Schur Rings
over Cyclic Groups of Semiprime Order* (`arXiv:2005.06373v2`).

## Formalization Notes

Source: Joseph Keller, Andrew Misseldine, and Max Sullivan, *Counting Schur Rings over Cyclic Groups
of Semiprime Order*, `arXiv:2005.06373v2` (`main.tex`).

The three notes below record places where a compiled statement or intermediate remark in
`main.tex` requires an adjusted exponent, an explicit prime
exclusion, or a directional specialization to hold as stated. Each discrepancy is accompanied by a
machine-checked counterexample on the genuine `SchurRing (Multiplicative (ZMod n))` carrier proved
solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with the
verified amended statement.

### 1. Corollary 1.2 (`main.tex` lines 167–169): totient exponent $2^{j-1}$ vs. $2^i$

- **Compiled statement**: For distinct primes $p = 2^k a + 1$ and $q = 2^\ell b + 1$ with odd
  coprime integers $a, b$ and divisor counts $x = d(p - 1)$, $y = d(q - 1)$, Corollary 1.2 writes
  $$\Omega(pq) = \left[3(k+1)(\ell+1) +
    \sum_{j=1}^{\min(k,\ell)} 2^i(k-j+1)(\ell-j+1)\right]
    \left(\frac{xy}{(k+1)(\ell+1)}\right) + 1.$$
- **Note**: In addition to the unbound summation variable $i$ (for the summation index $j$),
  specializing Theorem 1.1 to the $2$-primary factor yields Euler's totient
  $\phi(2^j) = 2^{j-1}$ for $j \ge 1$ rather than $2^j$. Evaluating the printed sum with $2^j$ at
  $(p, q) = (3, 5)$ ($k = 1$, $\ell = 2$, $a = b = 1$, $x = 2$, $y = 3$) gives $23$, whereas
  $\Omega(15) = 21$ (matching Table 1.1 and Corollary 1.4).
- **Counterexample & amended theorem**:
  - Counterexample: `Papers.arxiv_2005_06373.cor_main_two_pow_j_counterexample`
    (`Papers/arxiv_2005_06373/SemiprimeCorollaries.lean`).
  - Amended statements (with $2^{j-1}$):
    `Papers.arxiv_2005_06373.schurRingCount_semiprime_odd_coprime_nat` and
    `Papers.arxiv_2005_06373.schurRingCount_semiprime_odd_coprime`
    (`Papers/arxiv_2005_06373/SemiprimeCorollaries.lean`).

### 2. Corollary 1.5 (`main.tex` lines 181–183): omission of $p \neq 2$

- **Compiled statement**: For a prime $p \neq 5$ of the form $p = 2^k a + 1$ with $a$ odd and
  $x = d(p - 1)$, Corollary 1.5 states
  $$\Omega(5p) = \left(\frac{13k+7}{k+1}\right) x + 1.$$
- **Note**: Unlike $p = 3$ in Corollary 1.4 (where $k = 0$ gives $(7 \cdot 0 + 6)/1 = 6$,
  agreeing with $\Omega(6) = 7$ at $p = 2$), the formula in Corollary 1.5 uses
  $\min(k, 2) \ge 1$ and requires $k \ge 1$, i.e., $p \neq 2$. At $p = 2 = 2^0 \cdot 1 + 1$
  ($k = 0$, $a = 1$, $x = d(1) = 1$), the formula evaluates to $7 \cdot 1 + 1 = 8$, whereas
  $\Omega(10) = 10$ (matching Corollary 1.3 and Table 1.1).
- **Counterexample & amended theorem**:
  - Counterexample: `Papers.arxiv_2005_06373.cor_five_mul_prime_two_counterexample`
    (`Papers/arxiv_2005_06373/SemiprimeCorollaries.lean`).
  - Amended statements (adding `p ≠ 2`):
    `Papers.arxiv_2005_06373.schurRingCount_five_mul_prime_nat` and
    `Papers.arxiv_2005_06373.schurRingCount_five_mul_prime`
    (`Papers/arxiv_2005_06373/SemiprimeCorollaries.lean`). (In the second claim of Corollary 1.5,
    $p \equiv 3 \pmod 4$ already implies $p \neq 2$, so `schurRingCount_five_mul_prime_mod_four`
    requires no extra hypothesis.)

### 3. Section 4 (`main.tex` line 317): converse of the cyclotomic subfield remark

- **Compiled remark**: In the proof of Theorem 1.6, line 317 recalls that for
  composite $n$, an automorphic Schur ring $\mathfrak{S}$ over $\mathcal{Z}_n$ is wedge-decomposable
  "if and only if $\omega(\mathfrak{S}) \le \mathbb{Q}(\zeta_d)$ for some proper divisor $d \mid n$"
  under the cyclotomic representation $\omega : \mathbb{Q}[\mathcal{Z}_n] \to \mathbb{Q}(\zeta_n)$.
- **Note**: The forward implication ($\mathfrak{S}$ wedge-decomposable $\implies$
  $\omega(\mathfrak{S}) \le \mathbb{Q}(\zeta_d)$ for some proper divisor $d \mid n$) holds for all
  Schur rings over $\mathcal{Z}_n$ and is the sole direction needed in Section 4 to conclude that
  diagonal automorphic Schur rings over $\mathcal{Z}_{4p}$ are wedge-indecomposable. The converse
  direction fails when $n$ has distinct prime factors: at $n = 12$, the direct-product Schur ring
  $\mathfrak{S} = \mathcal{Z}_4 \times \mathcal{Z}_3^0$ is automorphic and satisfies
  $\omega(\mathfrak{S}) = \mathbb{Q}(\zeta_4)$ (for the proper divisor $4 \mid 12$, since the
  nontrivial class sum on $\mathcal{Z}_3^0$ maps to $\zeta_3 + \zeta_3^2 = -1 \in \mathbb{Q}$), yet
  $\mathcal{Z}_4 \times \mathcal{Z}_3^0$ is wedge-indecomposable (as noted on lines 314 and 331 of
  `main.tex`).
- **Counterexample & proved forward criterion**:
  - Counterexample to the converse at $n = 12$:
    `Papers.arxiv_2005_06373.cyclotomicCriterion_converse_counterexample`
    (`Papers/arxiv_2005_06373/OrderFourPrime.lean`).
  - Forward criterion for all Schur rings over $\mathcal{Z}_n$:
    `Papers.arxiv_2005_06373.exists_dvd_lt_cyclotomicImage_le_of_isWedgeDecomposable`
    (`Papers/arxiv_2005_06373/OrderFourPrimeCyclotomic.lean`), yielding
    `Papers.arxiv_2005_06373.isWedgeIndecomposable_automorphic_of_isDiagonal`.

## Source & Attribution

- **Title**: *Counting Schur Rings over Cyclic Groups of Semiprime Order*
- **Author(s)**: Joseph Keller, Andrew Misseldine, Max Sullivan
- **Copyright**: Copyright © 2020 Joseph Keller, Andrew Misseldine, Max Sullivan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2005.06373 (`arXiv:2005.06373v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, theorem, corollary, numerical table entry, and explicit example
enumeration in `main.tex` is formalized inside `namespace Papers.arxiv_2005_06373` across the
modules under `Papers/arxiv_2005_06373/`.

- **Open conjectures**: Mentioned only in passing prose remarks in Section 1 (finiteness of Fermat
  primes and infinitude of safe primes); no theorem depends on any unproved conjecture.
- **Statement discrepancies**: Three minor statement discrepancies in `main.tex` (the totient power
  $2^{j-1}$ vs. $2^i$ in Corollary 1.2, the $p \neq 2$ hypothesis in Corollary 1.5, and the
  converse direction of the recalled cyclotomic subfield remark in Section 4) are documented with
  machine-checked counterexamples and sharp repaired theorems in `## Formalization Notes`.

## Module Map & Main Results

| Module | Contents & Source Correspondence |
|:--- |:--- |
| `Papers/arxiv_2005_06373/SchurRing.lean` | `invSet`, `SchurRing G` over `MonoidAlgebra ℚ G` (Section 1), `schurRingCount n` ($\Omega(n)$), `SchurRing.IsSubgroup`, `SchurRing.subring`, `SchurRing.IsPrimitive`, and `trivial`, `discrete`, `automorphic`, `conjugateInverse` Schur rings (Sections 1–2). |
| `Papers/arxiv_2005_06373/SubgroupCounting.lean` | Călugăreanu's Lemma (Lemma 2.1, `card_subgroup_prod_zmod_prime_pow`) under standard Lean axioms, plus subgroup counts for $\mathrm{Aut}(\mathcal{Z}_p)$, $\mathrm{Aut}(\mathcal{Z}_{pq})$ (Eq. (3.2)), and $\mathrm{Aut}(\mathcal{Z}_{4p})$. |
| `Papers/arxiv_2005_06373/SchurProducts.lean` | Direct products `SchurRing.prod`, sections `SchurSection`, and quotient Schur rings `SchurRing.quotient` (Section 2). |
| `Papers/arxiv_2005_06373/SchurEquiv.lean` | Equivalence `schurRingEquivSupercharacterTheory : SchurRing G ≃ PaperLib.RepresentationTheory.Rep.Supercharacter.SupercharacterTheory G` for finite commutative groups, injectivity of `SchurRing.automorphic` over cyclic groups, and $\Omega(p) = d(p - 1)$ (`schurRingCount_prime`). |
| `Papers/arxiv_2005_06373/SchurWedge.lean` | Wedge products `SchurRing.wedgeProduct` and `SchurRing.wedgeProductTrivial`, `IsWedgeDecomposable` / `IsWedgeIndecomposable`, and `SchurRing.cyclic_classification_of_ne_trivial` (Section 2). |
| `Papers/arxiv_2005_06373/Semiprime.lean` | Unconditional lower bound (`le_schurRingCount_semiprime_intermediate`), intermediate count Eq. (3.1) (`schurRingCount_semiprime_intermediate`), and **Theorem 1.1** (`schurRingCount_semiprime`, Section 3). |
| `Papers/arxiv_2005_06373/ZMod15Bound.lean` | Unconditional upper bound $\Omega(15) \le 21$ (`schurRingCount_fifteen_le`) proved solely under standard Lean axioms. |
| `Papers/arxiv_2005_06373/SemiprimeCorollaries.lean` | **Corollaries 1.2–1.5**, standard-Lean-axioms counterexamples (`cor_main_two_pow_j_counterexample`, `cor_five_mul_prime_two_counterexample`), safe-prime specializations (`IsSafePrime`, $\Omega(pq)=53$, $\Omega(2p)=13$, $\Omega(3p)=27$, $\Omega(5p)=41$), and all 30 entries of **Table 1.1** (`table_semiprime_values`). |
| `Papers/arxiv_2005_06373/ExampleSemiprime.lean` | **Example 3.1**: complete duplicate-free enumerations over $\mathcal{Z}_3$ ($2$), $\mathcal{Z}_7$ ($4$), and $\mathcal{Z}_{21}$ (`z21SchurRings`, $27$ Schur rings). |
| `Papers/arxiv_2005_06373/OrderFourPrimeSubgroups.lean` | Coset-invariance API (`IsCosetInvariant`), subgroup lattice of $\mathcal{Z}_4 \times \mathcal{Z}_p$, and classifications over $\mathcal{Z}_4$ and $\mathcal{Z}_{2p}$ (Section 4). |
| `Papers/arxiv_2005_06373/OrderFourPrimeWedge.lean` | Wedge-core enumeration over $\mathcal{Z}_4 \times \mathcal{Z}_p$ (`natCard_wedgeDecomposable_four_mul_prime`, $12\Omega(p) + 2$ wedge-decomposable Schur rings, Section 4). |
| `Papers/arxiv_2005_06373/OrderFourPrimeCyclotomic.lean` | Cyclotomic representation $\omega : \mathbb{Q}[\mathcal{Z}_n] \to \mathbb{Q}(\zeta_n)$ (`cyclotomicRep`), Galois fixed-field identification, forward subfield criterion, and wedge-indecomposability of diagonal automorphic Schur rings (`isWedgeIndecomposable_automorphic_of_isDiagonal`, Section 4). |
| `Papers/arxiv_2005_06373/OrderFourPrime.lean` | Wedge-indecomposable classification and count (`natCard_wedgeIndecomposable_four_mul_prime`), converse counterexample (`cyclotomicCriterion_converse_counterexample`), **Theorem 1.6** (`schurRingCount_four_mul_prime`), Fermat/safe-prime specializations ($15k+17$ and $61$), and all 8 entries of **Table 1.2** (`table_four_mul_prime_values`). |
| `Papers/arxiv_2005_06373/ExampleFourPrime.lean` | **Example 4.1** (part 1): complete duplicate-free enumerations over $\mathcal{Z}_4$ (`z4SchurRings`, $3$ rings) and $\mathcal{Z}_6$ (`z6SchurRings`, $7$ rings). |
| `Papers/arxiv_2005_06373/ExampleTwelve.lean` | **Example 4.1** (part 2): complete duplicate-free enumeration over $\mathcal{Z}_{12}$ (`z12SchurRings`, all $32$ Schur rings). |
