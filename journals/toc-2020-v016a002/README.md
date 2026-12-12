# Formalization of *Threshold Secret Sharing Requires a Linear-Size Alphabet*

> This formalization is of the published version of the paper — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title:** Threshold Secret Sharing Requires a Linear-Size Alphabet
- **Authors:** Andrej Bogdanov, Siyao Guo, Ilan Komargodski
- **Venue:** *Theory of Computing*, Volume 16 (2), 2020, pp. 1–18 (`10.4086/toc.2020.v016a002`)
- **Source:** <https://theoryofcomputing.org/articles/v016a002/>
- **License:** Original paper copyright (c) 2020 Andrej Bogdanov, Siyao Guo, and Ilan Komargodski, licensed under `CC-BY-3.0` (<https://creativecommons.org/licenses/by/3.0/>). This Lean 4 formalization is an adapted work licensed under `Apache-2.0`; no endorsement by the original authors is implied.

## Scope

This package formalizes the full main development of Bogdanov, Guo, and Komargodski (2020):

- `Papers.toc_2020_v016a002.AccessStructure`: Monotone access structures (`AccessStructure`), ramp and threshold access structures (`rampAccess`, `thresholdAccess`), 1-bit secret sharing schemes over `ZMod q` (`SecretSharingScheme`), juntas (`IsJunta`), and the forward direction of Lemma 2.4 (`lemma_2_4_forward`).
- `Papers.toc_2020_v016a002.ZeroSumGame`: The zero-sum game `G(A, θ)` (`AliceStrategy`, `BobStrategy`, `AliceWins`, `BobWins`, `not_both_win`), Fourier analysis over product groups `∏ i, ZMod (q i)` (`lemma_3_1`, `lemma_3_2_general`), Bob's winning strategy for `(s, r, n)`-ramp structures (`bob_wins_ramp_succ`), and the alphabet lower bounds (`thm_1_2`, `thm_1_1`, `unequal_shares_ineq`).
- `Papers.toc_2020_v016a002.Limitations`: Limitations of the game relaxation (`thm_1_4` via minterms `minTerms`, and `thm_1_3` via polynomial divisibility for `THR_n^t` when `0 < θ ≤ 1 / t`).
- `Papers.toc_2020_v016a002.OptimalityAndRemarks`: Tightness of Theorem 1.2 for `t = n - 1` via modified Shamir secret sharing (`claim_5_1`) and the symmetric-difference Cauchy–Schwarz bound (`sdiff_prob_le`, `claim_6_1`).
- `Papers.toc_2020_v016a002.NonVacuity`: Concrete unconditional witnesses (`shamir2of3Scheme` and `AliceWins` / `BobWins` examples).

## Main Results

| Source Result | Lean Declaration |
| :--- | :--- |
| Lemma 2.4 (forward) | `Papers.toc_2020_v016a002.lemma_2_4_forward` |
| Lemma 3.1 | `Papers.toc_2020_v016a002.lemma_3_1` |
| Lemma 3.2 (product-group) | `Papers.toc_2020_v016a002.lemma_3_2_general` |
| Theorem 1.2 | `Papers.toc_2020_v016a002.thm_1_2` |
| Theorem 1.1 | `Papers.toc_2020_v016a002.thm_1_1` |
| Equation (3.3) | `Papers.toc_2020_v016a002.unequal_shares_ineq` |
| Theorem 1.3 | `Papers.toc_2020_v016a002.thm_1_3` |
| Theorem 1.4 | `Papers.toc_2020_v016a002.thm_1_4` |
| Claim 5.1 | `Papers.toc_2020_v016a002.claim_5_1` |
| Claim 6.1 | `Papers.toc_2020_v016a002.claim_6_1` |

## Formalization Notes

- `thm_1_3` proves Alice's winning strategy for `THR_n^t` (`0 < θ ≤ 1 / t`) via direct polynomial divisibility of `thresholdPoly` by `charPoly`, avoiding external ODE/characteristic-equation machinery while matching the exact recurrence `seqA`.
- `claim_5_1` parameterizes the random polynomial `r` of degree `< n - 2` by its coefficient vector `Fin (n - 2) → F` over any finite field `F` of cardinality `n ≥ 2`.
