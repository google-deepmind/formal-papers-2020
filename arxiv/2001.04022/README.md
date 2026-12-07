# Formalization of Arslan, "A New Approach to a Theorem of Eng" (`arXiv:2001.04022v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hasan Arslan, *A New Approach to a Theorem of Eng* (`arXiv:2001.04022v1`), proving Eng's `-1`-phenomenon theorem for finite Coxeter groups and all section results in `main.tex`.

## Formalization Notes

Source: Hasan Arslan, *A New Approach to a Theorem of Eng*, `arXiv:2001.04022v1` (`main.tex`).

### 1. Proof Step in Lemma 2.3 (Tan's Lemma, `main.tex:133-135`)

In Section 2 (`main.tex:130-135`), after stating Lemma 2.3 ($I \subseteq J \subseteq S \implies W_J = X_I^J W_I$ and $D_{SI} = D_{SJ} D_{JI}$) and recalling the Bergeron--Bergeron--Howlett--Taylor factorization $x_I = x_J x_I^J$ (`minimalCosetSum_eq_mul_subMinimalCosetSum`), the proof writes:
$$\Phi(x_I) = \Phi(x_J)\Phi(x_I^J).$$

Solomon's homomorphism $\Phi : \Sigma(W) \to \mathbb{Q}\mathrm{Irr}(W)$ is only defined on Solomon's descent algebra $\Sigma(W)$, whereas the relative minimal coset sum $x_I^J = \sum_{w \in X_I^J} w$ does not in general belong to $\Sigma(W)$, and $\Phi$ does not extend to an algebra homomorphism on the full group algebra $\mathbb{Q}[W]$.

- **Compiling counterexample**: `Papers.arxiv_2001_04022.tan_proof_step_counterexample` (supported by `CoxeterSystem.permThree_subMinimalCosetSum_not_mem_descentAlgebra` and `CoxeterSystem.permThree_no_solomonHom_extension`) proves for $W = S_3$ (`TauCeti.permCoxeterSystem 3`) with $I = \emptyset \subseteq J = \{0\}$ that
  $$x_\emptyset^{\{0\}} = 1 + s_0 \notin \Sigma(S_3)$$
  and that no $\mathbb{Q}$-algebra homomorphism $\Psi : \mathbb{Q}[S_3] \to \mathbb{Q}\mathrm{Irr}(S_3)$ agrees with $\Phi$ on $\Sigma(S_3)$.
- **Formalized proof**: Tan's identity $D_{S,I} = D_{S,J} D_{J,I}$ (`Papers.arxiv_2001_04022.tan_signedCount_mul`) remains true as stated and is proved unconditionally under standard Lean axioms by applying the globally defined sign-character algebra homomorphism `cs.signAlgHom ℤ : ℤ[W] →ₐ[ℤ] ℤ` to the factorization $x_I = x_J x_I^J$.

### 2. Positive-Rank Hypothesis in Corollary 2.4 (`main.tex:136-143`)

Corollary 2.4 (`main.tex:136-139`) states that $\sum_{w \in W} (-1)^{l(w)} = 0$ for any finite Coxeter group $W$, and its proof (`main.tex:140-143`) uses $\Phi(x_\emptyset)(w_0) = 0$. At rank $0$ ($B = \emptyset$, $W = \{1\}$), $w_0 = 1$ and the regular character evaluates to $|W| = 1 \neq 0$ (witnessed by `Papers.arxiv_2001_04022.rankZero_signedCount_witness`). Both `Papers.arxiv_2001_04022.sum_neg_one_pow_length_eq_zero` and `Papers.arxiv_2001_04022.fintype_sum_neg_one_pow_length_eq_zero` therefore make the tacit positive-rank assumption `[Nonempty B]` (equivalently `Nontrivial W`) explicit.

## Source & Attribution

- **Title**: *A New Approach to a Theorem of Eng*
- **Author(s)**: Hasan Arslan
- **Copyright**: Copyright © 2020 Hasan Arslan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2001.04022v1 (`arXiv:2001.04022v1`); arXiv math.RT (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers.arxiv_2001_04022` formalize the results of `arXiv:2001.04022v1` under standard Lean axioms (building on `PaperLib/GroupTheory/Coxeter/DescentAlgebraSymmetry.lean`):

- **Theorem 1.1 (Eng's theorem, `main.tex:65-71`, label: `Eng`; Eq. (1.1), `main.tex:67-69`, label: `-1 phnmn`)**: `Papers.arxiv_2001_04022.eng_theorem` (along with `Papers.arxiv_2001_04022.parabolicSignedCount_eq_solomonHom_longestElement` and `Papers.arxiv_2001_04022.parabolicSignedCount_eq_card_fixedMinimalCosetRep`).
- **Tan's relation (`main.tex:72`)**: `Papers.arxiv_2001_04022.parabolicSignedCount_eq_sum`.
- **Eq. (1.2) (`main.tex:82-84`, label: `epsilon`) and Steinberg-character identity (`main.tex:85`)**: `CoxeterSystem.solomonHom_longestElement` and `Papers.arxiv_2001_04022.sum_neg_one_pow_indTrivialCharacter_eq_signCharacter`.
- **Eq. (1.3) (`main.tex:87-89`, label: `symmetry`, Blessenohl--Hohlweg--Schocker symmetry)**: `CoxeterSystem.bhs_solomonHom_symmetry`.
- **Corollary 2.1 (`main.tex:103-105`)**: `Papers.arxiv_2001_04022.parabolicSignedCount_eq_of_isParabolicConj`.
- **Corollary 2.2 (`main.tex:113-117`, label: `sum`)**: `Papers.arxiv_2001_04022.sum_neg_one_pow_card_mul_signedCount`.
- **Type-$B_n$ Example (`main.tex:125-128`)**: `Papers.arxiv_2001_04022.typeB_proper_signedCount_eq_zero` and `Papers.arxiv_2001_04022.typeB_alternating_signedCount_sum` (plus `Papers.arxiv_2001_04022.proper_signedCount_eq_zero_of_longestElement_central` and the `B_2` witness `Papers.arxiv_2001_04022.typeB_two_witness`).
- **Lemma 2.3 (Tan's Lemma, `main.tex:130-132`)**: `Papers.arxiv_2001_04022.tan_parabolic_factorization`, `Papers.arxiv_2001_04022.tan_parabolic_mul_eq`, `Papers.arxiv_2001_04022.minimalCosetSum_eq_mul_subMinimalCosetSum`, and `Papers.arxiv_2001_04022.tan_signedCount_mul` (with proof-step counterexample `Papers.arxiv_2001_04022.tan_proof_step_counterexample`; see `## Formalization Notes`).
- **Corollary 2.4 (`main.tex:136-139`)**: `Papers.arxiv_2001_04022.sum_neg_one_pow_length_eq_zero` and `Papers.arxiv_2001_04022.fintype_sum_neg_one_pow_length_eq_zero` (with explicit `[Nonempty B]` positive-rank hypothesis and rank-0 witness `Papers.arxiv_2001_04022.rankZero_signedCount_witness`; see `## Formalization Notes`).

## Module Map

### Paper Modules (`Papers/arxiv_2001_04022/`)

- `Papers/arxiv_2001_04022/DescentPairing.lean`:
  - `evenMinimalCosetCard` (`P_J`), `oddMinimalCosetCard` (`N_J`), `parabolicSignedCount` (`D_J := P_J - N_J`).
  - `parabolicSignedCount_eq_sum`: Tan's alternating-sum formula `D_J = ∑_{w ∈ X_J} (-1)^{ℓ(w)}`.
  - `sum_neg_one_pow_indTrivialCharacter_eq_signCharacter`: Steinberg-character identity `∑_{J ⊆ S} (-1)^{|J|} Ind_{W_J}^W 1 = ε`.
  - `eng_theorem` (Theorem 1.1, `main.tex:65-71`, label: `Eng`; Eq. (1.1), label: `-1 phnmn`), `parabolicSignedCount_eq_solomonHom_longestElement` (`D_J = Φ(x_J)(w_0)`), and `parabolicSignedCount_eq_card_fixedMinimalCosetRep`.
  - `parabolicSignedCount_eq_of_isParabolicConj` (Corollary 2.1, `main.tex:103-105`): `I ∼_W J → D_I = D_J`.
  - `sum_neg_one_pow_card_mul_signedCount` (Corollary 2.2, `main.tex:113-117`, label: `sum`): `∑_{J ⊆ S} (-1)^{|J|} D_J = (-1)^{|T|}`.
- `Papers/arxiv_2001_04022/Applications.lean`:
  - Type-$B_n$ example (`main.tex:125-128`) on `SignedPerm.coxeterSystem n`: `signedPerm_longestElement_eq`, `signedPerm_longestElement_mem_center`, `proper_signedCount_eq_zero_of_longestElement_central`, `typeB_proper_signedCount_eq_zero`, `typeB_alternating_signedCount_sum`, and the `B_2` witness `typeB_two_witness`.
  - Lemma 2.3 (Tan's lemma, `main.tex:130-132`): `subMinimalCosetSet` (`X_I^J`), `subMinimalCosetFinset`, `subMinimalCosetSum` (`x_I^J`), `tan_parabolic_factorization` (`W_J = X_I^J W_I`), `tan_parabolic_mul_eq`, `minimalCosetSum_eq_mul_subMinimalCosetSum` (`x_I = x_J x_I^J`), `relativeParabolicSignedCount_eq_parabolicSignedCount`, and `tan_signedCount_mul` (`D_{S, I} = D_{S, J} D_{J, I}`).
  - Corollary 2.4 (`main.tex:136-139`): `indTrivialCharacter_empty_eq_ite`, `sum_neg_one_pow_length_eq_zero`, `fintype_sum_neg_one_pow_length_eq_zero`, and `rankZero_signedCount_witness`.
  - `tan_proof_step_counterexample`: explicit counterexample on `Equiv.Perm (Fin 3)` showing `x_∅^{{0}} = 1 + s_0 ∉ Σ(S_3)` and non-extendability of `Φ`.

### Supporting Reusable Modules (`PaperLib/GroupTheory/Coxeter/`)

- `PaperLib/GroupTheory/Coxeter/DescentAlgebra.lean`: Right ascent classes `Y_I`, minimal coset sums `x_J`, Möbius inversion with `y_I`, Solomon's Mackey formula, and `CoxeterSystem.descentAlgebra` `Σ(W)` with bases `{x_J}` and `{y_I}`.
- `PaperLib/GroupTheory/Coxeter/DescentCharacterMap.lean`: `Group.rationalCharacterAlgebra`, `CoxeterSystem.signCharacter`, `CoxeterSystem.signAlgHom`, `CoxeterSystem.indTrivialCharacter`, `CoxeterSystem.solomonHom` (`Φ`), `solomonHom_longestElement` (`Φ(w_0) = ε`), and parabolic-conjugacy invariance `solomonHom_minimalCosetSum_eq_of_isParabolicConj`.
- `PaperLib/GroupTheory/Coxeter/DescentAlgebraSymmetry.lean`: Blessenohl--Hohlweg--Schocker symmetry `bhs_solomonHom_symmetry` and its immediate corollaries, together with base cases (under standard Lean axioms) and `S_3` sharpness counterexamples.
