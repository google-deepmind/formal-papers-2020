# Counting Restricted Partitions of Integers into Fractions (`arXiv:2011.14502`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source version: Zachary Hoelscher and Eyvindur Ari Palsson, *Counting Restricted Partitions of
Integers into Fractions: Symmetry and Modes of the Generating Function and a Connection to
$\omega(t)$*, `arXiv:2011.14502v1` (`Counting_Restricted_Partitions_of_Integers_into_Fractions_arxiv.tex`),
*PUMP Journal of Undergraduate Research*, 3, 277–307 (2020).

### 1. Boundary Condition $t \ge 2$ in Theorem 0.5 and Supporting Lemmas in Section 6.1

- **Compiled source locations (`arXiv:2011.14502v1`)**:
  - Theorem 0.5 (Section 1, lines 332–335) and its proof conclusion (lines 742–756).
  - Lemma 1.1 in Subsection 6.1 (lines 666–672): *"There exist exactly two integral solutions to
    $t = \frac{x^2 + x}{y}$ that satisfy $0 < x \le t$ and $0 < y \le (t + 1)$ but not
    $0 < y < x < t$."*
  - Lemma 1.3 in Subsection 6.1 (lines 694–706): *"Let $x$ be a positive integer, where
    $x \neq t - 1$ and $x$ is a solution to $\frac{x^2 + x}{y} = t$, subject to the restrictions
    $0 < x \le t$ and $0 < y \le (t + 1)$. $x$ must then be a multiple of at least one prime factor
    of $t$."*
- **Mathematical discrepancy at $t = 1$**:
  Theorem 0.5 quantifies over a positive integer $t$. At $t = 1$, the strict inequality
  $0 < y < x < 1$ admits no integer solutions $(x, y)$, so $F_E(1) = 0$, whereas $\omega(1) = 0$
  gives $2^{\omega(1)} - 2 = 1 - 2 = -1 \neq 0$. This arises in Subsection 6.1 when passing from
  $0 < y < x < t$ to the relaxed box $0 < x \le t$ and $0 < y \le t + 1$: the pair
  $(x, y) = (t - 1, t - 1)$ equals $(0, 0)$ when $t = 1$ and therefore does not satisfy $0 < x$ and
  $0 < y$. Consequently, at $t = 1$:
  1. The relaxed box $0 < x \le 1$, $0 < y \le 2$ contains only the single solution $(x, y) = (1, 2)$
     rather than two solutions (`card_evenBoxSolSet_sdiff_one : (evenBoxSolSet 1 \ evenFracSolSet 1).card = 1`
     and `card_evenBoxSolSet_sdiff_one_ne_two`).
  2. In Lemma 1.3 of Subsection 6.1, $(x, y) = (1, 2)$ satisfies $0 < x \le 1$, $0 < y \le 2$,
     $\frac{x^2 + x}{y} = 1$, and $x = 1 \neq 0 = t - 1$, while $t = 1$ has no prime factors
     (`mem_evenBoxSolSet_one_two`; in the proof on lines 702–705, $t = \frac{x + 1}{A} = \frac{2}{2} = 1 = x$
     at $x = 1$, $A = 2$, so $t < x$ does not hold when $t = 1$).
  3. Over $\mathbb{Z}$, $F_E(1) = 0 \neq -1 = 2^{\omega(1)} - 2$ (`evenFracPartitions_one_int_ne`).
- **Amended statements**:
  Imposing the sharp hypothesis $2 \le t$ resolves all three statements unconditionally:
  `card_evenBoxSolSet_sdiff_evenFracSolSet`, `exists_prime_dvd_of_mem_evenBoxSolSet`,
  `evenFracPartitions_int_eq`, and `evenFracPartitions_eq` in
  `Papers/arxiv_2011_14502/EvenPartitions.lean`. Moreover, because the relaxed box count itself
  satisfies $R(1) = 1 = 2^{\omega(1)}$, the identity $R(t) = 2^{\omega(t)}$
  (`evenBoxPartitions_eq_two_pow_omega`, `psiRootCount_eq_two_pow_omega`) and Corollaries 0.6 and
  0.7 (`omegaComplexExt_natCast`, `tsum_pnat_sum_normSinc_gamma_eq_zeta_sq_div`) hold for all
  positive integers $t \ge 1$.

### 2. Branch-Cut and Positivity Domain for $\omega_{\mathbb{C}}(z)$ and $\omega_{\mathbb{R}}(r)$ in Corollary 0.6

- **Compiled source locations (`arXiv:2011.14502v1`)**:
  - Analyticity remark before Corollary 0.6 (Section 1, lines 337–338): *"This is not analytic
    everywhere, though it is analytic in many places, such as $z \in \mathbb{R}, n < z < n + 1,
    n \in \mathbb{N}$."*
  - Corollary 0.6 (Section 1, lines 339–344) and its proof in Subsection 6.2 (lines 758–840).
- **Mathematical discrepancy inside open strips**:
  On every open vertical strip $n < \operatorname{Re}(z) < n + 1$, the ceiling $\lceil \operatorname{Re}(z) \rceil = n + 1$
  is locally constant, so the inner finite $\operatorname{sinc}$-sum `omegaExpExt` is unconditionally
  complex-analytic (`analyticAt_omegaExpExt_of_mem_strip`). However, $\omega(z) = \log_2(\omega_{\exp}(z))$
  composes `omegaExpExt` with the principal branch of the logarithm, which fails to be analytic on
  zeros and on the branch cut $(-\infty, 0]$ outside `Complex.slitPlane` (and on $(-\infty, 0]$ for
  the real logarithm). Inside the strip $0 < \operatorname{Re}(z) < 1$ ($n = 0$), at $z = \frac{1}{2}$
  we have $\lceil \frac{1}{2} \rceil = 1$ and
  $$\omega_{\exp}\!\left(\frac{1}{2}\right) = \operatorname{sinc}\!\left(\prod_{y=1}^{2}(2 - y \cdot \tfrac{1}{2})\right) = \operatorname{sinc}\!\left(\frac{3}{2}\right) = -\frac{2}{3\pi} < 0,$$
  which lies strictly on the negative real branch cut (`omegaExpExt_one_half_neg`,
  `omegaExpExt_one_half_not_mem_slitPlane`).
- **Amended statements**:
  While `omegaExpExt` is proved unconditionally analytic on every strip
  (`analyticAt_omegaExpExt_of_mem_strip`), `analyticAt_omegaComplexExt_of_mem_strip` includes the
  sharp branch-cut guard `omegaExpExt z ∈ Complex.slitPlane`, and `analyticAt_omegaRealExt_of_mem_Ioo`
  includes `0 < (omegaExpExt (r : ℂ)).re`, together with concrete non-vacuous analyticity witnesses
  at $z = \frac{3}{4}$ (`analyticAt_omegaComplexExt_three_fourths`,
  `analyticAt_omegaRealExt_three_fourths`) in `Papers/arxiv_2011_14502/OmegaContinuation.lean`.

## Source & Attribution

- **Title**: *Counting Restricted Partitions of Integers into Fractions: Symmetry and Modes of the Generating Function and a Connection to $\omega(t)$*
- **Author(s)**: Zachary Hoelscher, Eyvindur Ari Palsson
- **Copyright**: Copyright © 2020 Zachary Hoelscher, Eyvindur Ari Palsson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.14502 (`arXiv:2011.14502v1`); *PUMP Journal of Undergraduate Research*, 3, 277–307 (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes `arXiv:2011.14502v1` in Lean 4 inside `namespace Papers.arxiv_2011_14502`.

- **Proved results**: Every theorem, proposition, lemma, corollary, recurrence, and worked numerical
  example in the paper is formalized and proved under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`), with no imported external axioms. In particular, the
  unimodality of the Gaussian binomial coefficients $\binom{j}{h}_q$ used in Section 5 is proved
  from first principles via an elementary $\mathfrak{sl}_2(\mathbb{Q})$ linear-algebraic argument.
- **Open conjectures**: Conjecture 0.1 (fractional partitionability for the Lazy Caterer sequence
  A000124 and the Cake numbers A000125) and Conjecture 0.4 (every polynomial $r(x)$ is unimodal or
  bimodal) are open problems stated by the authors and are formalized as `Prop` definitions
  (`LazyCatererPartitionConjecture`, `CakeNumberPartitionConjecture`,
  `ROddUnimodalOrBimodalConjecture`) accompanied by verified finite instances (including the bimodal
  example at $j = 6$ and the three-term plateau at $j = 10$).
- **Boundary note**: In Section 6.1 and Theorem 0.5, the formula $F_E(t) = 2^{\omega(t)} - 2$
  requires $t \ge 2$ (at $t = 1$, $F_E(1) = 0$ whereas $2^{\omega(1)} - 2 = -1$); see `## Formalization Notes`
  for details and verified Lean witnesses. The box root count $R(t) = 2^{\omega(t)}$ and
  Corollaries 0.6 and 0.7 hold for all positive integers $t \ge 1$, while strip analyticity of
  $\omega_{\mathbb{C}}(z)$ and $\omega_{\mathbb{R}}(r)$ in Corollary 0.6 requires the inner
  $\operatorname{sinc}$-sum `omegaExpExt` to stay off the logarithm branch cut $(-\infty, 0]$
  (see the $z = \frac{1}{2}$ counterexample and $z = \frac{3}{4}$ analyticity witness in
  `## Formalization Notes`).

## Section-to-Module Mapping

| Paper section | Lean module | Key formalized content |
|:--- |:--- |:--- |
| Section 1 (defs & conjectures), Section 2, Section 4 | `Papers/arxiv_2011_14502/Defs.lean` | Odd-numerator fractional partition counts $f_{O_j}(k)$ and $f_{O_j, h}(k)$, univariate/bivariate generating polynomials, $r(x)$ and $r_h(x)$, Conjectures 0.1 and 0.4, Rascal triangle recurrence and distinct-sum support count, and Proposition 0.8 existence for $j > 2$, $0 < k < j$ (with $j = 2$ sharpness). |
| Section 5.1 (Gaussian binomial prerequisites) | `Papers/arxiv_2011_14502/GaussianBinomial.lean` | Partition generating polynomial $X^{\binom{h+1}{2}} \binom{j}{h}_X$, palindromicity, $\mathfrak{sl}_2(\mathbb{Q})$ proof of unimodality and Lefschetz property of $\binom{j}{h}_X$, and monotone subsampling of unimodal finite sequences. |
| Section 1 (Theorem 0.2, Proposition 0.3) & Section 5 | `Papers/arxiv_2011_14502/OddSymmetryUnimodal.lean` | Odd-part bijection to Gaussian binomial coefficients, unimodality of nonzero terms of $r_h(x)$, reflection symmetry about $k = h$, centered and split-end sums to $h$, parity obstruction, Theorem 0.2 (`rOddCardPoly_unimodal_symm_max`), and Proposition 0.3 (`oddFracPartitions_sub`). |
| Section 3, Section 7, Section 8, Section 10 | `Papers/arxiv_2011_14502/TwoTermsAndDiophantine.lean` | Closed-form formulas and recurrences for $h = 2$ ($k = 1, 2, 3$ and $k > 3$), general vanishing for $k \ge 2h$ ($h \ge 1$), table verifications for $h = 3, \dots, 8$, and Proposition 0.1 (Section 10) on solutions of $2(n_1 + \dots + n_h) - (kj + h) = 0$. |
| Section 1 (Theorem 0.5), Section 6.1, Section 9 | `Papers/arxiv_2011_14502/EvenPartitions.lean` | Even-numerator fractional partitions $F_E(t)$, equivalence with $\frac{x^2 + x}{y} = t$ and $x^2 + x \equiv 0 \pmod t$, Chinese Remainder Theorem multiplicativity, prime-power root counts, $F_E(t) = 2^{\omega(t)} - 2$ for $t \ge 2$ (plus $t = 1$ counterexamples), and Section 9 sub-partition examples. |
| Section 1 (Corollaries 0.6–0.7), Sections 6.2–6.3 | `Papers/arxiv_2011_14502/OmegaContinuation.lean` | Normalized $\mathrm{sinc}$ on $\mathbb{R}$ and $\mathbb{C}$, polynomial $\Psi_t$, unit-circle contour integral representation, complex continuation of $\omega(z)$ and strip analyticity (Corollary 0.6), and Pochhammer, reciprocal Gamma, and Dirichlet series identity for $\zeta(s)^2 / \zeta(2s)$ for $s > 2$ (Corollary 0.7). |

## Compiled Statement Index

All 22 core statements and 1 remark in `Counting_Restricted_Partitions_of_Integers_into_Fractions_arxiv.tex` are mapped below to their primary Lean 4 declarations under `namespace Papers.arxiv_2011_14502`:

| Compiled source statement | Source span | Primary Lean declaration(s) | Module |
|:--- |:--- |:--- |:--- |
| Conjecture 0.1 | `Counting_Restricted_Partitions_of_Integers_into_Fractions_arxiv.tex:200-202` | `LazyCatererPartitionConjecture`, `CakeNumberPartitionConjecture` | `Defs.lean` |
| Theorem 0.2 | `Counting_Restricted_Partitions_of_Integers_into_Fractions_arxiv.tex:289-292` | `rOddCardPoly_unimodal_symm_max` | `OddSymmetryUnimodal.lean` |
| Proposition 0.3 | `Counting_Restricted_Partitions_of_Integers_into_Fractions_arxiv.tex:294-297` | `oddFracPartitions_sub` | `OddSymmetryUnimodal.lean` |
| Conjecture 0.4 | `Counting_Restricted_Partitions_of_Integers_into_Fractions_arxiv.tex:303-305` | `ROddUnimodalOrBimodalConjecture` | `Defs.lean` |
| Theorem 0.5 ($t \ge 2$) | `Counting_Restricted_Partitions_of_Integers_into_Fractions_arxiv.tex:332-335` | `evenFracPartitions_eq`, `evenFracPartitions_int_eq` | `EvenPartitions.lean` |
| Corollary 0.6 | `Counting_Restricted_Partitions_of_Integers_into_Fractions_arxiv.tex:339-344` | `omegaComplexExt_natCast`, `omegaRealExt_natCast`, `analyticAt_omegaComplexExt_of_mem_strip` | `OmegaContinuation.lean` |
| Corollary 0.7 | `Counting_Restricted_Partitions_of_Integers_into_Fractions_arxiv.tex:346-352` | `tsum_pnat_sum_normSinc_gamma_eq_zeta_sq_div` | `OmegaContinuation.lean` |
| Proposition 0.8 | `Counting_Restricted_Partitions_of_Integers_into_Fractions_arxiv.tex:431-434` | `exists_oddFrac_subset_sum_eq` | `Defs.lean` |
| Section 4.2, Remark 2.1 | `Counting_Restricted_Partitions_of_Integers_into_Fractions_arxiv.tex:480-485` | `oddFracPartitions_two_one` | `Defs.lean` |
| Section 5.1, Lemma 1.1 | `Counting_Restricted_Partitions_of_Integers_into_Fractions_arxiv.tex:499-502` | `isUnimodalFin_nonzeroOddCardSeq` | `OddSymmetryUnimodal.lean` |
| Section 5.1, Lemma 1.2 | `Counting_Restricted_Partitions_of_Integers_into_Fractions_arxiv.tex:582-585` | `coeff_rOddCardPoly_two_mul_sub` | `OddSymmetryUnimodal.lean` |
| Section 5.1, Lemma 1.3 | `Counting_Restricted_Partitions_of_Integers_into_Fractions_arxiv.tex:611-614` | `sum_centeredOddIndices_odd_div`, `sum_splitEndOddIndices_odd_div` | `OddSymmetryUnimodal.lean` |
| Section 6.1, Lemma 1.1 ($t \ge 2$) | `Counting_Restricted_Partitions_of_Integers_into_Fractions_arxiv.tex:666-668` | `card_evenBoxSolSet_sdiff_evenFracSolSet` | `EvenPartitions.lean` |
| Section 6.1, Lemma 1.2 | `Counting_Restricted_Partitions_of_Integers_into_Fractions_arxiv.tex:674-676` | `evenBoxPartitions_eq_prod_primeFactors` | `EvenPartitions.lean` |
| Section 6.1, Lemma 1.3 ($t \ge 2$) | `Counting_Restricted_Partitions_of_Integers_into_Fractions_arxiv.tex:694-696` | `exists_prime_dvd_of_mem_evenBoxSolSet` | `EvenPartitions.lean` |
| Section 6.1, Lemma 1.4 | `Counting_Restricted_Partitions_of_Integers_into_Fractions_arxiv.tex:710-712` | `evenBoxPartitions_of_prime` | `EvenPartitions.lean` |
| Section 6.1, Lemma 1.5 | `Counting_Restricted_Partitions_of_Integers_into_Fractions_arxiv.tex:720-722` | `evenBoxPartitions_prime_pow_eq` | `EvenPartitions.lean` |
| Section 7, Lemma 0.1 | `Counting_Restricted_Partitions_of_Integers_into_Fractions_arxiv.tex:898-901` | `oddFracPartitionsCard_two_one_complex` | `TwoTermsAndDiophantine.lean` |
| Section 7, Lemma 0.2 | `Counting_Restricted_Partitions_of_Integers_into_Fractions_arxiv.tex:930-933` | `two_terms_sum_eq_two_iff` | `TwoTermsAndDiophantine.lean` |
| Section 7, Lemma 0.3 | `Counting_Restricted_Partitions_of_Integers_into_Fractions_arxiv.tex:963-966` | `oddFracPartitionsCard_two_two_complex` | `TwoTermsAndDiophantine.lean` |
| Section 7, Lemma 0.4 | `Counting_Restricted_Partitions_of_Integers_into_Fractions_arxiv.tex:975-978` | `oddFracPartitionsCard_two_three_complex` | `TwoTermsAndDiophantine.lean` |
| Section 7, Lemma 0.5 | `Counting_Restricted_Partitions_of_Integers_into_Fractions_arxiv.tex:987-990` | `oddFracPartitionsCard_two_eq_zero_of_three_lt` | `TwoTermsAndDiophantine.lean` |
| Section 10, Proposition 0.1 | `Counting_Restricted_Partitions_of_Integers_into_Fractions_arxiv.tex:1327-1345` | `oddDiophantine_characterization` | `TwoTermsAndDiophantine.lean` |

